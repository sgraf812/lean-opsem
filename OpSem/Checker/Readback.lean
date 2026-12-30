import OpSem.LCNF.Lower
open Lean Lean.Compiler.LCNF OpSem.LCNF

namespace OpSem.Checker

instance : LawfulBEq FVarId where
  eq_of_beq {a b} h := by
    cases a; cases b; exact congrArg _ (eq_of_beq (α := Name) h)
  rfl {a} := by cases a; exact beq_self_eq_true (α := Name) _

instance : Decidable (Fresh L ps) := inferInstanceAs (Decidable (_ ∧ _))

def areVars : List FVarId → List LArg → Bool
  | [], [] => true
  | y :: ys, .fvar x :: as => x == y && areVars ys as
  | _, _ => false

theorem areVars_sound (h : areVars ys as = true) : as = ys.map .fvar := by
  induction ys generalizing as with
  | nil => cases as <;> first | rfl | cases h
  | cons y ys ih =>
    rcases as with _ | ⟨_ | x | _, as⟩ <;> simp [areVars] at h
    simp [h.1, ih h.2]

def lookup (x : FVarId) : List LArg → Option Nat
  | [] => none
  | .fvar y :: xs => if x = y then some 0 else (lookup x xs).map (· + 1)
  | _ :: xs => (lookup x xs).map (· + 1)

def rbVar (xs : List LArg) (x : FVarId) : Except String Expr :=
  match lookup x xs with
  | some i => .ok (.bvar i)
  | none => .error "unbound variable"

def rbArg (xs : List LArg) : LArg → Except String Expr
  | .erased | .type _ => .ok ◾
  | .fvar x => rbVar xs x

def rbArgs (xs : List LArg) (f : Expr) : List LArg → Except String Expr
  | [] => .ok f
  | a :: as => match rbArg xs a with
    | .ok a => rbArgs xs (.app f a) as
    | .error m => .error m

def callable : CDecl → Bool
  | .defn .. | .ctor .. | .prim .. => true
  | _ => false

variable (Δ : Name → Option CDecl)

def rbVal (xs : List LArg) : LetValue .pure → Except String Expr
  | .erased => .ok ◾
  | .lit (.nat m) => .ok (.lit (.natVal m))
  | .lit (.str m) => .ok (.lit (.strVal m))
  | .lit _ => .error "literal"
  | .proj S i y => match rbVar xs y with
    | .ok e => .ok (.proj S i e)
    | .error m => .error m
  | .const c us as => match Δ c with
    | some d => if callable d then rbArgs xs (.const c us) as.toList else .error s!"not callable: {c}"
    | none => .error s!"no declaration: {c}"
  | .fvar f as => match rbVar xs f with
    | .ok e => rbArgs xs e as.toList
    | .error m => .error m

/-- The expressions that must evaluate to functions of a number of arguments. -/
abbrev Obls := List (Nat × Expr)

def Obls.Holds (R : Expr → Prop) (os : Obls) : Prop := ∀ o ∈ os, FunValued Δ R o.1 o.2

abbrev Result := Except String (Expr × Obls)

def lamsOf (ps : List FVarId) (b : Expr) : Expr := Model.lams (ps.map fun _ => (`x, ◾, .default)) b

def rbAlts (rb : List FVarId → List LArg → Code .pure → Result) (L : List FVarId) (xs : List LArg) :
    List (Alt .pure) → List (Name × Nat) → Except String (List Expr × Obls)
  | [], [] => .ok ([], [])
  | .alt k ps c :: alts, (k', nf) :: ks =>
    if k = k' ∧ (ids ps).length = nf ∧ Fresh L (ids ps) then
      match rb (ids ps ++ L) (((ids ps).map .fvar).reverse ++ xs) c with
      | .ok (b, os) => match rbAlts rb L xs alts ks with
        | .ok (ms, os') => .ok (lamsOf (ids ps) b :: ms, os ++ os')
        | .error m => .error m
      | .error m => .error m
    else .error "default alternative"
  | .default _ :: _, _ => .error "default alternative"
  | _, _ => .error "alternatives"

/-- Each exit of the code applies its result to `ys`. -/
def exitsApp (ys : List FVarId) : Nat → Code .pure → Bool
  | 0, _ => false
  | n + 1, c => match c with
    | .let d k => match d.value, k with
      | .fvar _ as, .return r => r == d.fvarId && areVars ys as.toList
      | _, _ => exitsApp ys n k
    | .fun _ k => exitsApp ys n k
    | .jp (.mk _ _ _ _ b) k => exitsApp ys n b && exitsApp ys n k
    | .cases (.mk _ _ _ alts) => alts.all fun
      | .alt _ _ c | .default c => exitsApp ys n c
    | .jmp .. | .unreach _ => true
    | .return _ => false

def isCases : Code .pure → Bool
  | .cases _ => true
  | _ => false

def deliver? (xs : List LArg) (J : Cont) (d : LetDecl .pure) (k : Code .pure) : Option (Except String Expr) :=
  match J, d.value, k with
  | .app ys, .fvar x as, .return r =>
    if r = d.fvarId ∧ areVars ys as.toList then some (rbVar xs x) else none
  | _, _, _ => none

def rbCode : Nat → List FVarId → List LArg → Cont → Code .pure → Result
  | 0, _, _, _, _ => .error "fuel"
  | n + 1, L, xs, J, c => match c with
    | .let d k => match deliver? xs J d k with
      | some (.ok e) => .ok (e, [])
      | some (.error m) => .error m
      | none =>
        if d.fvarId ∈ L then .error "shadowing" else
        match rbVal Δ xs d.value with
        | .ok v => match rbCode n (d.fvarId :: L) (.fvar d.fvarId :: xs) J k with
          | .ok (b, os) => .ok (.letE d.binderName ◾ v b false, os)
          | .error m => .error m
        | .error m => .error m
    | .fun (.mk f nm ps _ cb) k =>
      if f ∉ L ∧ Fresh L (ids ps) ∧ ids ps ≠ [] then
        match rbCode n (f :: L) (.fvar f :: xs) J k with
        | .ok (b, os) =>
          if isCases cb && exitsApp (ids ps) n cb then
            match rbCode n (ids ps ++ L) xs (.app (ids ps)) cb with
            | .ok (v, os') => .ok (.letE nm ◾ v b false, ((ids ps).length, v) :: os' ++ os)
            | .error m => .error m
          else
            match rbCode n (ids ps ++ L) ((ids ps).reverse.map .fvar ++ xs) .ret cb with
            | .ok (v, os') => .ok (.letE nm ◾ (lamsOf (ids ps) v) b false, os' ++ os)
            | .error m => .error m
        | .error m => .error m
      else .error "function parameters"
    | .jp (.mk j _ ps _ k) cb => match ps.toList with
      | [⟨y, nm, _, _⟩] =>
        if y ∉ L ∧ j ∉ L then
          match rbCode n (j :: L) xs (.jmp j) cb with
          | .ok (v, os) => match rbCode n (y :: L) (.fvar y :: xs) J k with
            | .ok (b, os') => .ok (.letE nm ◾ v b false, os ++ os')
            | .error m => .error m
          | .error m => .error m
        else .error "shadowing"
      | _ => .error "join point of a shared alternative"
    | .jmp j as => match J, as.toList with
      | .jmp j', [.fvar x] => if j = j' then match rbVar xs x with
          | .ok e => .ok (e, [])
          | .error m => .error m
        else .error "join point of a shared alternative"
      | _, _ => .error "join point of a shared alternative"
    | .cases (.mk T _ x alts) =>
      let co := mkCasesOnName T
      match Δ co with
      | some (.cases np ni ks) => match rbVar xs x with
        | .ok major => match rbAlts (fun L xs => rbCode n L xs J) L xs alts.toList ks with
          | .ok (ms, os) =>
            .ok (Model.mkAppN (.const co []) (List.replicate (np + 1 + ni) ◾ ++ major :: ms), os)
          | .error m => .error m
        | .error m => .error m
      | _ => .error s!"no casesOn: {T}"
    | .return x => match J, rbVar xs x with
      | .ret, .ok e => .ok (e, [])
      | _, _ => .error "return"
    | .unreach _ => match Δ ``lcUnreachable with
      | some (.prim 0 run) => if (run []).isNone then .ok (.const ``lcUnreachable [], []) else .error "unreach"
      | _ => .error "unreach"

variable {Δ} {R : Expr → Prop} {L : List FVarId} {xs : List LArg}

theorem lookup_sound (h : lookup x xs = some i) : xs[i]? = some (.fvar x) := by
  induction xs generalizing i with
  | nil => cases h
  | cons a xs ih =>
    cases a with
    | fvar y =>
      simp only [lookup] at h
      split at h
      · cases h; subst_vars; rfl
      · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h; simpa using ih hj
    | _ =>
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h; simpa using ih hj

theorem rbVar_sound (h : rbVar xs x = .ok e) : TrArg Δ R L xs e (.fvar x) k k := by
  unfold rbVar at h
  split at h <;> cases h
  exact .bvar (lookup_sound ‹_›)

theorem rbArg_sound (h : rbArg xs a = .ok e) : TrArg Δ R L xs e a k k := by
  unfold rbArg at h
  split at h
  · cases h; exact .erased
  · cases h; exact .type
  · exact rbVar_sound h

theorem rbArgs_sound (hf : TrFn Δ R L xs f hd bs k k) (h : rbArgs xs f as = .ok e) :
    TrFn Δ R L xs e hd (bs ++ as) k k := by
  induction as generalizing f bs with
  | nil => cases h; simpa using hf
  | cons a as ih =>
    unfold rbArgs at h
    split at h
    · simpa using ih (.app hf (rbArg_sound ‹_›)) h
    · cases h

theorem callable_sound (h : callable d = true) : Callable d := by
  cases d <;> first | constructor | cases h

theorem rbVal_sound (hx : x ∉ L) (h : rbVal Δ xs v = .ok e) :
    TrArg Δ R L xs e (.fvar x) k (.let ⟨x, n, t, v⟩ k) := by
  unfold rbVal at h
  split at h
  · cases h; exact .erasedVar hx
  · cases h; exact .nat hx
  · cases h; exact .str hx
  · cases h
  · split at h <;> cases h; exact .proj hx (rbVar_sound ‹_›)
  · split at h
    · split at h
      · simpa [Head.value] using TrArg.app hx (rbArgs_sound (.const (us' := _) ‹_› (callable_sound ‹_›)) h)
      · cases h
    · cases h
  · split at h
    · simpa [Head.value] using TrArg.app hx (rbArgs_sound (.fvar (rbVar_sound ‹_›)) h)
    · cases h

theorem Obls.Holds.append (h : Obls.Holds Δ R (os ++ os')) : Obls.Holds Δ R os ∧ Obls.Holds Δ R os' :=
  ⟨fun o ho => h o (by simp [ho]), fun o ho => h o (by simp [ho])⟩

theorem rbAlts_sound {rb : List FVarId → List LArg → Code .pure → Result}
    (hrb : ∀ {L xs c e os}, rb L xs c = .ok (e, os) → Obls.Holds Δ R os → TrCode Δ R L xs e J c)
    (h : rbAlts rb L xs alts ks = .ok (ms, os)) (ho : Obls.Holds Δ R os) :
    TrAlts Δ R L xs J alts ks ms := by
  induction alts generalizing ks ms os with
  | nil => cases ks <;> cases h; exact .nil
  | cons a alts ih =>
    cases a with
    | alt k ps c =>
      cases ks with
      | nil => cases h
      | cons k' ks =>
        simp only [rbAlts] at h
        split at h
        · rename_i hc
          obtain ⟨rfl, hl, hf⟩ := hc
          split at h
          · split at h <;> cases h
            have ho := ho.append
            exact .cons hl hf (.lam (by simp) (hrb ‹_› ho.1)) (ih ‹_› ho.2)
          · cases h
        · cases h
    | default c => cases h
    | ctorAlt _ _ h' => cases h'

theorem deliver?_sound (h : deliver? xs J ⟨x, n, t, v⟩ k = some (.ok e)) :
    TrCode Δ R L xs e J (.let ⟨x, n, t, v⟩ k) := by
  unfold deliver? at h
  split at h
  · split at h
    · rename_i hv hc
      obtain ⟨rfl, has⟩ := hc
      have hv : v = _ := hv
      have has := congrArg List.toArray (areVars_sound has)
      rw [Array.toArray_toList] at has
      subst hv has
      exact .deliver (rbVar_sound (Option.some.inj h)) .app
    · cases h
  · cases h

theorem unreach_sound (hd : Δ ``lcUnreachable = some (.prim 0 run)) (hr : (run []).isNone = true) :
    Unreachable Δ R (.const ``lcUnreachable []) := by
  intro vs v _ h
  change Eval Δ (.const ``lcUnreachable []) v at h
  cases h with
  | constErased h => rw [hd] at h; cases h
  | constValue h h' => rw [hd] at h; cases h; simp at h'
  | const h h' =>
    rw [hd] at h; cases h
    cases h' with
    | delta h => cases h with | prim _ h => simp [Model.getAppArgs] at h; simp [h] at hr
    | iota h => cases h

theorem readback_sound (h : rbCode Δ n L xs J c = .ok (e, os)) (ho : Obls.Holds Δ R os) :
    TrCode Δ R L xs e J c := by
  induction n generalizing L xs J c e os with
  | zero => cases h
  | succ n ih =>
    unfold rbCode at h
    split at h
    · rename_i d k
      obtain ⟨x, nm, t, v⟩ := d
      split at h
      · cases h; exact deliver?_sound ‹_›
      · cases h
      · split at h
        · cases h
        · split at h
          · split at h <;> cases h
            exact .letE (rbVal_sound ‹_› ‹_›) (ih ‹_› ho)
          · cases h
    · split at h
      · rename_i hc
        obtain ⟨hf, hfr, hne⟩ := hc
        split at h
        · split at h
          · split at h <;> cases h
            have ho' := Obls.Holds.append (os := _ :: _) ho
            have hF := ho'.1 _ (List.mem_cons_self ..)
            exact .letE (.casesFun hf hfr hne hF (ih ‹_› fun o h => ho'.1 o (List.mem_cons_of_mem _ h)))
              (ih ‹_› ho'.2)
          · split at h <;> cases h
            have ho' := ho.append
            exact .letE (.lam hf hfr (by simp [ids]) (by simp [hne]) (ih ‹_› ho'.1)) (ih ‹_› ho'.2)
        · cases h
      · cases h
    · split at h
      · rename_i ps _ _ hps
        split at h
        · rename_i hc
          split at h
          · split at h <;> cases h
            have ho' := ho.append
            obtain rfl := Array.toList_inj.1 (hps.trans (List.toList_toArray ..).symm)
            exact .letE (.casesJp hc.1 hc.2 (ih ‹_› ho'.1)) (ih ‹_› ho'.2)
          · cases h
        · cases h
      · cases h
    · split at h
      · rename_i as _ _ has
        split at h
        · split at h <;> cases h
          subst_vars
          obtain rfl := Array.toList_inj.1 (has.trans (List.toList_toArray ..).symm)
          exact .deliver (rbVar_sound ‹_›) .jmp
        · cases h
      · cases h
    · dsimp only at h
      split at h
      · split at h
        · split at h <;> cases h
          exact .cases ‹_› (by simp) (rbVar_sound ‹_›) (rbAlts_sound (fun h ho => ih h ho) ‹_› ho)
        · cases h
      · cases h
    · split at h <;> cases h
      exact .deliver (rbVar_sound ‹_›) .ret
    · split at h
      · split at h <;> cases h
        exact .unreach (unreach_sound ‹_› ‹_›)
      · cases h

end OpSem.Checker
