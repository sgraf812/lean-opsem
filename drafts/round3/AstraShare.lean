import OpSem.LCNF.Sub
open Lean Lean.Compiler.LCNF Relation OpSem.Contextual
namespace OpSem.LCNF
abbrev Memo := List (Expr × LArg)
def shift (m : Memo) (n : Nat) : Memo :=
  m.map fun (e,x) => (Model.liftLooseBVars 0 n e,x)
def Demand (Δ : Name → Option CDecl) (e t : Expr) :=
  ∀ vs v, Eval Δ (Model.instantiate e vs) v →
    (∃ u, Eval Δ (Model.instantiate t vs) u) ∧
    TransGen (Sub Δ) (Model.instantiate t vs) (Model.instantiate e vs)
def ReduceTo (Δ : Name → Option CDecl) (e t : Expr) :=
  ∀ vs v, Eval Δ (Model.instantiate e vs) v →
    Eval Δ (Model.instantiate t vs) v ∧
    TransGen (Sub Δ) (Model.instantiate t vs) (Model.instantiate e vs)
variable (Δ : Name → Option CDecl) (R : Expr → Prop)
mutual
/-- `ShArg A L xs e x k c`: the code `c` computes `e`, stores its value in `x` and continues with `k`.
`xs` holds the LCNF argument for each source variable. `c` binds no variable of `L` before `k`.
`R` holds of the closed terms that the program evaluates. -/
inductive ShArg : Memo → List FVarId → List LArg → Expr → LArg → Code .pure → Code .pure → Prop
  | hit : (e,x) ∈ A → ShArg A L xs e x k k
  | share : Demand Δ e t → ShArg A L xs t y k' c →
      ShArg ((t,y)::A) (y.vars ++ L) xs e x k k' → ShArg A L xs e x k c
  | reduce : ReduceTo Δ e t → ShArg A L xs t x k c → ShArg A L xs e x k c
  | bvar : xs[i]? = some x → ShArg A L xs (.bvar i) x k k
  | erased : ShArg A L xs ◾ .erased k k
  | type : ShArg A L xs ◾ (.type t) k k
  | erasedVar : x ∉ L → ShArg A L xs ◾ (.fvar x) k (.let ⟨x, n, t, .erased⟩ k)
  | nat : x ∉ L → ShArg A L xs (.lit (.natVal m)) (.fvar x) k (.let ⟨x, n, t, .lit (.nat m)⟩ k)
  | str : x ∉ L → ShArg A L xs (.lit (.strVal m)) (.fvar x) k (.let ⟨x, n, t, .lit (.str m)⟩ k)
  | app : x ∉ L → ShFn A L xs e h as (.let ⟨x, n, t, h.value as⟩ k) c → ShArg A L xs e (.fvar x) k c
  | proj : x ∉ L → ShArg A L xs e (.fvar y) (.let ⟨x, n, t, .proj S i y⟩ k) c →
      ShArg A L xs (.proj S i e) (.fvar x) k c
  | lam : x ∉ L → Fresh L (ids ps) → ts.length = ps.size → ts ≠ [] →
      ShCode (shift A (ids ps).length) (ids ps ++ L) ((ids ps).reverse.map .fvar ++ xs) b .ret cb →
      ShArg A L xs (lams ts b) (.fvar x) k (.fun (.mk x n ps t cb) k)
  | letE : ShArg A L xs v y k' c → ShArg (shift A 1) (y.vars ++ L) (y :: xs) b x k k' →
      ShArg A L xs (.letE n t v b nd) x k c
  | mdata : ShArg A L xs e x k c → ShArg A L xs (.mdata m e) x k c
  | casesFun : x ∉ L → Fresh L (ids ps) → ids ps ≠ [] → FunValued Δ R (ids ps).length e →
      ShCode A (ids ps ++ L) xs e (.app (ids ps)) cb →
      ShArg A L xs e (.fvar x) k (.fun (.mk x n ps t cb) k)
  | casesJp : y ∉ L → j ∉ L → ShCode A (j :: L) xs e (.jmp j) cb →
      ShArg A L xs e (.fvar y) k (.jp (.mk j n #[⟨y, m, t, b⟩] t' k) cb)
  | unreach : Unreachable Δ R e → ShArg A L xs e x k (.unreach t)

/-- `ShFn A L xs e h as k c`: the code `c` computes the arguments `as` such that `h` applied to `as`
represents `e`, and continues with `k`. -/
inductive ShFn : Memo → List FVarId → List LArg → Expr → Head → List LArg → Code .pure → Code .pure → Prop
  | const : Δ c = some d → Callable d → ShFn A L xs (.const c us) (.const c us') [] k k
  | fvar : ShArg A L xs f (.fvar y) k c → ShFn A L xs f (.fvar y) [] k c
  | app : ShFn A L xs f h as k' c → ShArg A (h.vars ++ as.flatMap LArg.vars ++ L) xs a x k k' →
      ShFn A L xs (.app f a) h (as ++ [x]) k c

/-- `ShCode A L xs e J c`: the code `c` computes `e` and delivers its value through `J`. -/
inductive ShCode : Memo → List FVarId → List LArg → Expr → Cont → Code .pure → Prop
  | share : Demand Δ e t → ShArg A L xs t y k' c →
      ShCode ((t,y)::A) (y.vars ++ L) xs e J k' → ShCode A L xs e J c
  | reduce : ReduceTo Δ e t → ShCode A L xs t J c → ShCode A L xs e J c
  | deliver : ShArg A L xs e (.fvar x) k c → Deliver J x k → ShCode A L xs e J c
  | letE : ShArg A L xs v y k' c → ShCode (shift A 1) (y.vars ++ L) (y :: xs) b J k' →
      ShCode A L xs (.letE n t v b nd) J c
  | mdata : ShCode A L xs e J c → ShCode A L xs (.mdata m e) J c
  | cases : Δ c = some (.cases np ni ks) → pre.length = np + 1 + ni →
      ShArg A L xs major (.fvar x) (.cases (.mk T ty x alts)) code →
      ShAlts A L xs J alts.toList ks minors →
      ShCode A L xs (Model.mkAppN (.const c us) (pre ++ major :: minors)) J code
  | casesErased : Δ c = some (.cases np ni [(k, nf)]) → pre.length = np + 1 + ni →
      ShMinor A L xs J minor (List.replicate nf .erased) code →
      ShCode A L xs (Model.mkAppN (.const c us) (pre ++ [◾, minor])) J code
  | unreach : Unreachable Δ R e → ShCode A L xs e J (.unreach t)

inductive ShAlts : Memo → List FVarId → List LArg → Cont → List (Alt .pure) → List (Name × Nat) →
    List Expr → Prop
  | nil : ShAlts A L xs J [] [] []
  | cons : (ids ps).length = nf → Fresh L (ids ps) →
      ShMinor A (ids ps ++ L) xs J minor ((ids ps).map .fvar) c → ShAlts A L xs J alts ks minors →
      ShAlts A L xs J (.alt k ps c h :: alts) ((k, nf) :: ks) (minor :: minors)

/-- `ShMinor A L xs J m as c`: the code `c` computes `m` applied to `as`. -/
inductive ShMinor : Memo → List FVarId → List LArg → Cont → Expr → List LArg → Code .pure → Prop
  | lam : ts.length = as.length → ShCode (shift A as.length) L (as.reverse ++ xs) b J c → ShMinor A L xs J (lams ts b) as c
  | eta : ShCode (shift A as.length) L (as.reverse ++ xs)
        (Model.mkAppN (Model.liftLooseBVars 0 as.length m) (bvars as.length)) J c →
      ShMinor A L xs J m as c
end

end OpSem.LCNF
open Lean Lean.Compiler.LCNF

namespace OpSem.LCNF

/-- The closure of `c` receives the arguments `as` that are still missing and then computes what
`w as` computes on `as`. -/
def Delays (Γ : Name → Option LDecl) (σ : Env) (ps : List FVarId) (c : Code .pure) (acc : List LVal)
    (w : List LVal → LVal) : Prop :=
  ∀ as r, acc.length + as.length = ps.length → ApplyL Γ (w as) as r →
    EvalC Γ (Env.bind σ ps (acc ++ as)) c r

mutual
/-- `VRel Δ R Γ v w`: the LCNF value `w` represents the source value `v`. -/
inductive VRel (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) : Expr → LVal → Prop
  | erased : VRel Δ R Γ ◾ .erased
  | nat : VRel Δ R Γ (.lit (.natVal m)) (.lit (.nat m))
  | str : VRel Δ R Γ (.lit (.strVal m)) (.lit (.str m))
  | const : Value Δ v → v.getAppFn = .const c us → Δ c = some d → Callable d →
      VRels Δ R Γ (Model.getAppArgs v) ws → VRel Δ R Γ v (.const c ws)
  | clo : VEnv Δ R Γ (Env.bind σ ps acc) xs vs → ps.drop acc.length = ps' → ps' ≠ [] →
      ts.length = ps'.length → ps'.Nodup → (∀ x ∈ xs, ∀ y ∈ LArg.vars x, y ∉ ps') →
      (∀ x ∈ xs, ∀ y ∈ LArg.vars x, y ∈ L) → (∀ y ∈ ps', y ∈ L) →
      (∀ us : List Expr, us.length = ps'.length → Holds Δ R Γ (Env.bind σ ps acc) (us ++ vs) A) →
      (∀ q ∈ A, ∀ y ∈ LArg.vars q.2, y ∈ L) →
      (∀ q ∈ A, ∀ y ∈ LArg.vars q.2, y ∉ ps') →
      ShCode Δ R A L (ps'.reverse.map .fvar ++ xs) b .ret c →
      VRel Δ R Γ (Model.instantiate (lams ts b) vs) (.clo σ ps c acc)
  | delay : Value Δ v → Funs Δ R (n + 1) v → acc.length + (n + 1) = ps.length →
      (∀ as, as.length = n + 1 → VRel Δ R Γ v (w as)) → Delays Γ σ ps c acc w →
      VRel Δ R Γ v (.clo σ ps c acc)

inductive VRels (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) : List Expr → List LVal → Prop
  | nil : VRels Δ R Γ [] []
  | cons : VRel Δ R Γ v w → VRels Δ R Γ vs ws → VRels Δ R Γ (v :: vs) (w :: ws)

inductive VEnv (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) :
    Env → List LArg → List Expr → Prop
  | nil : VEnv Δ R Γ σ [] []
  | cons : Env.arg σ x = some w → VRel Δ R Γ v w → VEnv Δ R Γ σ xs vs →
      VEnv Δ R Γ σ (x :: xs) (v :: vs)

inductive Holds (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) :
    Env → List Expr → Memo → Prop
  | nil : Holds Δ R Γ σ vs []
  | cons : Eval Δ (Model.instantiate e vs) v → Env.arg σ x = some w → VRel Δ R Γ v w →
      Holds Δ R Γ σ vs A → Holds Δ R Γ σ vs ((e,x)::A)
end

/-- Running `J` on the value `w` gives `r`. -/
inductive Resume (Γ : Name → Option LDecl) (σ : Env) : Cont → LVal → LVal → Prop
  | ret : Resume Γ σ .ret w w
  | jmp : σ j = some (.clo σ' [y] b []) → EvalC Γ (Env.set σ' y w) b r → Resume Γ σ (.jmp j) w r
  | app : ys.map σ = as.map some → ApplyL Γ w as r → Resume Γ σ (.app ys) w r

inductive DRel (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) : CDecl → LDecl → Prop
  | defn : ps'.length = n → ps'.Nodup →
      (∀ us, ∃ ts b, Model.instantiateLevelParams ps us value = lams ts b ∧ ts.length = n ∧
        ShCode Δ R [] ps' (ps'.reverse.map .fvar) b .ret c) →
      DRel Δ R Γ (.defn ps n value) (.code ps' c)
  | ctor : DRel Δ R Γ (.ctor np nf) (.ctor np nf)
  | prim : (∀ vs ws v, VRels Δ R Γ vs ws → run vs = some v → ∃ w, run' ws = some w ∧ VRel Δ R Γ v w) →
      DRel Δ R Γ (.prim n run) (.prim n run')

/-- `Γ` holds a translation of each declaration of `Δ` that LCNF code can call. -/
structure ΔRel (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) : Prop where
  decl : Δ c = some d → Callable d → ∃ d', Γ c = some d' ∧ DRel Δ R Γ d d'
  alts : Δ c = some (.cases np ni ks) → (k, nf) ∈ ks → Δ k = some d →
    d.valueAt (np + nf) = true → d = .ctor np nf
  nat : Δ c = some (.cases np ni ks) → ks.map Prod.fst = [``Nat.zero, ``Nat.succ] →
    ks = [(``Nat.zero, 0), (``Nat.succ, 1)]

end OpSem.LCNF
open Lean Lean.Compiler.LCNF

namespace OpSem.LCNF

variable {Δ : Name → Option CDecl} {R : Expr → Prop}
  {Γ : Name → Option LDecl} {σ σ' : Env}
  {ps ys : List FVarId} {ws acc : List LVal} {x : LArg} {as xs : List LArg} {us vs : List Expr}

theorem Env.bind_nil : Env.bind σ ps [] = σ := by cases ps <;> rfl

theorem Env.bind_notMem (h : y ∉ ps) : Env.bind σ ps ws y = σ y := by
  induction ps generalizing σ ws with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at h
    cases ws with
    | nil => rfl
    | cons w ws => rw [Env.bind, ih h.2]; simp [Env.set, h.1]

theorem Env.bind_snoc (h : ps.drop acc.length = p :: ps') :
    Env.bind σ ps (acc ++ [w]) = Env.set (Env.bind σ ps acc) p w := by
  induction acc generalizing ps σ with
  | nil => cases h; simp [Env.bind, Env.bind_nil]
  | cons a acc ih =>
    cases ps with
    | nil => simp at h
    | cons q ps => exact ih (by simpa using h)

theorem Env.map_bind (hn : ps.Nodup) (hl : ps.length = ws.length) :
    ps.map (Env.bind σ ps ws) = ws.map some := by
  induction ps generalizing σ ws with
  | nil => cases ws <;> simp_all
  | cons p ps ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      rw [List.nodup_cons] at hn
      simp only [List.map_cons, Env.bind, ih hn.2 (by simpa using hl)]
      rw [Env.bind_notMem hn.1]; simp [Env.set]

theorem Env.arg_agree (h : ∀ y ∈ LArg.vars x, σ' y = σ y) : Env.arg σ' x = Env.arg σ x := by
  cases x with
  | fvar x => exact h x (by simp [LArg.vars])
  | _ => rfl

theorem Env.mapM_agree (h : ∀ x ∈ as, ∀ y ∈ LArg.vars x, σ' y = σ y) :
    as.mapM (Env.arg σ') = as.mapM (Env.arg σ) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, Env.arg_agree (h a (by simp)),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem Env.mapM_snoc (h : as.mapM (Env.arg σ) = some ws) (hx : Env.arg σ x = some w) :
    (as ++ [x]).mapM (Env.arg σ) = some (ws ++ [w]) := by
  simp [List.mapM_append, h, hx]

theorem Env.mapM_fvars (h : ys.map σ = ws.map some) :
    (ys.map (Arg.fvar : FVarId → LArg)).mapM (Env.arg σ) = some ws := by
  induction ys generalizing ws with
  | nil => cases ws <;> simp_all
  | cons y ys ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.map_cons, List.mapM_cons, ih h.2, Env.arg, h.1]
      rfl

theorem VRel.value (h : VRel Δ R Γ v w) : Value Δ v := by
  cases h with
  | erased => exact .erased
  | nat | str => exact .lit
  | const hv | delay hv => exact hv
  | clo _ _ hp hl =>
    rename_i ts _ _ _ _ _ _ _ _ _ _
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => exact .lam

theorem VRels.length (h : VRels Δ R Γ vs ws) : vs.length = ws.length := by
  induction vs generalizing ws with
  | nil => cases h; rfl
  | cons v vs ih => cases h with | cons _ h => simp [ih h]

theorem VRels.append (h : VRels Δ R Γ vs ws) (h' : VRels Δ R Γ vs' ws') :
    VRels Δ R Γ (vs ++ vs') (ws ++ ws') := by
  induction vs generalizing ws with
  | nil => cases h; exact h'
  | cons v vs ih => cases h with | cons hv h => exact .cons hv (ih h)

theorem VRels.drop (h : VRels Δ R Γ vs ws) : VRels Δ R Γ (vs.drop n) (ws.drop n) := by
  induction n generalizing vs ws with
  | zero => simpa
  | succ n ih => cases h with
    | nil => simpa using .nil
    | cons _ h => simpa using ih h

theorem VRels.replicate : VRels Δ R Γ (List.replicate n ◾) (List.replicate n .erased) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons .erased ih

theorem VRels.get {i : Nat} (h : VRels Δ R Γ vs ws) (hi : vs[i]? = some v) :
    ∃ w, ws[i]? = some w ∧ VRel Δ R Γ v w := by
  induction vs generalizing ws i with
  | nil => simp at hi
  | cons u vs ih =>
    cases h with
    | cons hv h =>
      cases i with
      | zero => cases hi; exact ⟨_, rfl, hv⟩
      | succ i => have := ih h hi; simpa using this

theorem VRels.value (h : VRels Δ R Γ vs ws) : ∀ v ∈ vs, Value Δ v := by
  intro v hv
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
  obtain ⟨_, _, h⟩ := h.get hi
  exact h.value

theorem VEnv.lookup {i : Nat} (h : VEnv Δ R Γ σ xs vs) (hi : xs[i]? = some x) :
    ∃ v w, vs[i]? = some v ∧ Env.arg σ x = some w ∧ VRel Δ R Γ v w := by
  induction xs generalizing vs i with
  | nil => simp at hi
  | cons y xs ih =>
    cases h with
    | cons hy hv h =>
      cases i with
      | zero => cases hi; exact ⟨_, _, rfl, hy, hv⟩
      | succ i => have := ih h hi; simpa using this

theorem VEnv.agree (h : VEnv Δ R Γ σ xs vs) (ha : ∀ x ∈ xs, ∀ y ∈ LArg.vars x, σ' y = σ y) :
    VEnv Δ R Γ σ' xs vs := by
  induction xs generalizing vs with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    cases h with
    | cons hx hv h =>
      exact .cons ((Env.arg_agree (ha x (by simp))).trans hx) hv
        (ih h fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem VEnv.append (h : VEnv Δ R Γ σ xs vs) (h' : VEnv Δ R Γ σ xs' vs') :
    VEnv Δ R Γ σ (xs ++ xs') (vs ++ vs') := by
  induction xs generalizing vs with
  | nil => cases h; exact h'
  | cons x xs ih => cases h with | cons hx hv h => exact .cons hx hv (ih h)

theorem VEnv.length (h : VEnv Δ R Γ σ xs vs) : xs.length = vs.length := by
  induction xs generalizing vs with
  | nil => cases h; rfl
  | cons x xs ih => cases h with | cons _ _ h => simp [ih h]

theorem VEnv.reverse (h : VEnv Δ R Γ σ xs vs) : VEnv Δ R Γ σ xs.reverse vs.reverse := by
  induction xs generalizing vs with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    cases h with
    | cons hx hv h => simpa using (ih h).append (.cons hx hv .nil)

theorem VEnv.ofBind (hn : ps.Nodup) (hl : ps.length = us.length) (h : VRels Δ R Γ us ws) :
    VEnv Δ R Γ (Env.bind σ ps ws) (ps.map .fvar) us := by
  induction ps generalizing σ us ws with
  | nil => cases us <;> simp_all; exact .nil
  | cons p ps ih =>
    cases h with
    | nil => simp at hl
    | cons hv h =>
      rw [List.nodup_cons] at hn
      refine .cons ?_ hv (ih hn.2 (by simpa using hl) h)
      show Env.bind _ ps _ p = _
      rw [Env.bind_notMem hn.1]; simp [Env.set]

theorem VEnv.erased : VEnv Δ R Γ σ (List.replicate n .erased) (List.replicate n ◾) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons rfl .erased ih

theorem ApplyL.snoc (h : ApplyL Γ w ws w₁) (h' : Apply1 Γ w₁ a r) : ApplyL Γ w (ws ++ [a]) r := by
  induction ws generalizing w with
  | nil => cases h; exact .cons h' .nil
  | cons b ws ih => cases h with | cons h₁ h => exact .cons h₁ (ih h)

theorem Resume.agree (h : Resume Γ σ J w r) (ha : ∀ y ∈ J.vars, σ' y = σ y) :
    Resume Γ σ' J w r := by
  cases h with
  | ret => exact .ret
  | jmp hj h => exact .jmp ((ha _ (by simp [Cont.vars])).trans hj) h
  | app hy h => exact .app ((List.map_congr_left ha).trans hy) h

end OpSem.LCNF
open Lean Lean.Compiler.LCNF Relation OpSem.Contextual

namespace OpSem.LCNF

variable {Δ : Name → Option CDecl} {Γ : Name → Option LDecl} {P : Expr → Prop}

/-- `P` holds of `e` and of each expression that the evaluation of `e` evaluates. -/
def Good (Δ : Name → Option CDecl) (P : Expr → Prop) (e : Expr) : Prop :=
  P e ∧ ∀ y, TransGen (Sub Δ) y e → P y

theorem Good.sub (h : Good Δ P e) (hs : Sub Δ y e) : Good Δ P y :=
  ⟨h.2 _ (.single hs), fun _ hz => h.2 _ (.tail hz hs)⟩

theorem Good.trans (h : ∀ y, Sub Δ y e → Good Δ P y) (hs : TransGen (Sub Δ) z e) :
    Good Δ P z := by
  cases hs with
  | single hs => exact h _ hs
  | tail hz hs => exact ⟨(h _ hs).2 _ hz, fun _ hy => (h _ hs).2 _ (hy.trans hz)⟩

theorem list_snoc_induction {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ as a, motive as → motive (as ++ [a])) (as : List α) : motive as := by
  have : ∀ n (as : List α), as.length = n → motive as := by
    intro n
    induction n with
    | zero => intro as h; cases List.eq_nil_of_length_eq_zero h; exact nil
    | succ n ih =>
      intro as h
      rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
      · exact nil
      · rw [List.concat_eq_append] at h ⊢
        exact snoc _ _ (ih _ (by simpa using h))
  exact this _ as rfl

theorem Eval.lams_beta (hl : ts.length = us.length) (hv : ∀ u ∈ us, Value Δ u)
    (h : Eval Δ (Model.mkAppN (lams ts b) us) v) :
    Eval Δ (Model.instantiate b us.reverse) v ∧
      (Good Δ P (Model.mkAppN (lams ts b) us) → Good Δ P (Model.instantiate b us.reverse)) := by
  induction us using list_snoc_induction generalizing ts b v with
  | nil =>
    cases List.eq_nil_of_length_eq_zero hl
    simpa [lams, Model.mkAppN, Model.instantiate, Model.instantiateAt_nil] using h
  | snoc us u ih =>
    rcases List.eq_nil_or_concat ts with rfl | ⟨ts, ⟨n, t, bi⟩, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at hl h ⊢
      rw [Model.mkAppN_snoc] at h ⊢
      rw [lams_snoc] at h ⊢
      cases h with
      | app hf ha =>
        obtain ⟨hf', _⟩ := ih (by simpa using hl) (fun w hw => hv w (by simp [hw])) hf
        have hu : Value Δ u := hv u (by simp)
        cases hf' with
        | lam =>
          cases ha with
          | beta ha hb =>
            cases Eval.of_value hu ha
            have hs := Sub.beta hf ha
            rw [Model.instantiate1_instantiateAt] at hb hs
            exact ⟨by simpa using hb, fun hG => by simpa using hG.sub hs⟩
          | value hfn | const hfn => simp [Expr.getAppFn] at hfn

theorem Eval.cases_app {F : Expr} (hF : F.getAppFn = .const c us)
    (hd : Δ c = some (.cases np ni ks)) (hf : Eval Δ f F) (h : Apply Δ F a v) :
    ∃ a', Arg Δ ((Model.getAppArgs F).length == np + 1 + ni) a a' ∧
      (((Model.getAppArgs F).length + 1 < np + 1 + ni + 1 + ks.length ∧ v = .app F a') ∨
        ∃ x, Iota (.cases np ni ks) (.app F a') x ∧ Eval Δ x v ∧ Sub Δ x (.app f a)) := by
  cases h with
  | beta => simp [Expr.getAppFn] at hF
  | erased => simp at hF
  | value hfn hd' ha hv =>
    rw [hF] at hfn; cases hfn; rw [hd] at hd'; cases hd'
    exact ⟨_, ha, .inl ⟨by simpa using hv, rfl⟩⟩
  | const hfn hd' ha hc =>
    have hs := fun x => Sub.red (x := x) hf hfn hd' ha
    rw [hF] at hfn; cases hfn; rw [hd] at hd'; cases hd'
    cases hc with
    | delta h => cases h
    | iota h hx => exact ⟨_, ha, .inr ⟨_, h, hx, hs _ (.inr h)⟩⟩

theorem Iota.length (h : Iota (.cases np ni ks) e x) :
    (Model.getAppArgs e).length = np + 1 + ni + 1 + ks.length := by
  cases h <;> assumption

theorem Value.cases_prefix (hd : Δ c = some (.cases np ni ks)) {pre : List Expr}
    (h : pre.length ≤ np + 1 + ni) : Value Δ (Model.mkAppN (.const c us) pre) := by
  induction pre using list_snoc_induction with
  | nil => exact .const hd (by simp; omega)
  | snoc pre a ih =>
    simp only [List.length_append, List.length_singleton] at h
    rw [Model.mkAppN_snoc]
    refine .app (ih (by omega)) (Model.getAppFn_mkAppN.trans rfl) hd ?_ ?_
    · simp [Model.getAppArgs_mkAppN, Model.getAppArgs]; omega
    · simp [Model.getAppArgs_mkAppN, Model.getAppArgs, CDecl.strictAt]; omega

theorem Eval.cases_inv (hd : Δ c = some (.cases np ni ks)) (hp : pre.length = np + 1 + ni)
    (hm : ms.length ≤ ks.length)
    (h : Eval Δ (Model.mkAppN (.const c us) (pre ++ major :: ms)) v) :
    ∃ vm, Eval Δ major vm ∧
      TransGen (Sub Δ) major (Model.mkAppN (.const c us) (pre ++ major :: ms)) ∧
      ((ms.length < ks.length ∧ v = Model.mkAppN (.const c us) (pre ++ vm :: ms)) ∨
        ∃ x, Iota (.cases np ni ks) (Model.mkAppN (.const c us) (pre ++ vm :: ms)) x ∧
          Eval Δ x v ∧ Sub Δ x (Model.mkAppN (.const c us) (pre ++ major :: ms))) := by
  have hfn : ∀ {as}, (Model.mkAppN (.const c us) as).getAppFn = .const c us :=
    Model.getAppFn_mkAppN.trans rfl
  have hargs : ∀ {as}, Model.getAppArgs (Model.mkAppN (.const c us) as) = as := by
    simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
  induction ms using list_snoc_induction generalizing v with
  | nil =>
    rw [Model.mkAppN_snoc] at h ⊢
    cases h with
    | app hf ha =>
      cases Eval.of_value (Value.cases_prefix hd (by omega)) hf
      obtain ⟨a', ha', hr⟩ := Eval.cases_app hfn hd hf ha
      rw [hargs, hp, beq_self_eq_true] at ha'
      cases ha' with
      | strict ha' =>
        refine ⟨_, ha', .single (.argStrict hf hfn hd (by simp [hargs, hp, CDecl.strictAt])), ?_⟩
        rw [Model.mkAppN_snoc]
        rcases hr with ⟨hl, rfl⟩ | hr
        · rw [hargs] at hl; exact .inl ⟨by simp; omega, rfl⟩
        · exact .inr hr
  | snoc ms m ih =>
    simp only [List.length_append, List.length_singleton] at hm
    rw [← List.cons_append, ← List.append_assoc, Model.mkAppN_snoc] at h ⊢
    cases h with
    | app hf ha =>
      obtain ⟨vm, hvm, hs, hr⟩ := ih (by omega) hf
      refine ⟨vm, hvm, .tail hs .fn, ?_⟩
      rcases hr with ⟨_, rfl⟩ | ⟨x, hx, _⟩
      · obtain ⟨a', ha', hr⟩ := Eval.cases_app hfn hd hf ha
        have : ((pre ++ vm :: ms).length == np + 1 + ni) = false := by simp; omega
        rw [hargs, this] at ha'
        cases ha'
        rw [← List.cons_append, ← List.append_assoc, Model.mkAppN_snoc]
        rcases hr with ⟨hl, rfl⟩ | hr
        · rw [hargs] at hl; simp at hl; exact .inl ⟨by simp; omega, rfl⟩
        · exact .inr hr
      · have := Iota.length hx
        rw [hargs] at this; simp at this; omega

end OpSem.LCNF
open Lean Lean.Compiler.LCNF Relation OpSem.Contextual

namespace OpSem.LCNF

variable {Δ : Name → Option CDecl} {R : Expr → Prop} {Γ : Name → Option LDecl} {σ σ' : Env}
  {ps ys L : List FVarId} {ws acc : List LVal} {as xs : List LArg} {us vs : List Expr}

def Vars (L : List FVarId) (xs : List LArg) : Prop := ∀ x ∈ xs, ∀ y ∈ LArg.vars x, y ∈ L

theorem Vars.mono (h : Vars L xs) : Vars (L' ++ L) xs :=
  fun x hx y hy => List.mem_append_right _ (h x hx y hy)

theorem Vars.fvars : Vars (ps ++ L) (ps.map .fvar) := by
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  simp only [LArg.vars, List.mem_singleton] at hy
  exact List.mem_append_left _ (hy ▸ hp)

theorem Vars.append (h : Vars L xs) (h' : Vars L as) : Vars L (xs ++ as) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem Vars.reverse (h : Vars L xs) : Vars L xs.reverse := fun x hx => h x (by simpa using hx)

def Agree (L : List FVarId) (σ σ' : Env) : Prop := ∀ y ∈ L, σ' y = σ y

theorem Agree.venv (h : Agree L σ σ') (hE : VEnv Δ R Γ σ xs vs) (hV : Vars L xs) :
    VEnv Δ R Γ σ' xs vs := hE.agree fun x hx y hy => h y (hV x hx y hy)

theorem Agree.trans (h : Agree L σ σ') (h' : Agree (L' ++ L) σ' σ'') : Agree L σ σ'' :=
  fun y hy => (h' y (List.mem_append_right _ hy)).trans (h y hy)

theorem Agree.set (h : x ∉ L) : Agree L σ (Env.set σ x w) := by
  intro y hy
  have : y ≠ x := fun e => h (e ▸ hy)
  simp [Env.set, this]

theorem Agree.bind (h : Fresh L ps) : Agree L σ (Env.bind σ ps ws) :=
  fun y hy => Env.bind_notMem fun hp => h.2 y hp hy

@[simp] theorem Env.set_self : Env.set σ x w x = some w := by simp [Env.set]

inductive HeadVal (Γ : Name → Option LDecl) (σ : Env) : Head → LVal → Prop
  | const {us : List Level} : Start Γ c w → HeadVal Γ σ (.const c us) w
  | fvar : σ x = some w → HeadVal Γ σ (.fvar x) w

def Live (L : List FVarId) (A : Memo) := ∀ q ∈ A, ∀ y ∈ LArg.vars q.2, y ∈ L
variable {A : Memo}
theorem Live.mono (h : Live L A) : Live (ps ++ L) A :=
  fun q hq y hy => List.mem_append_right _ (h q hq y hy)
theorem Live.shift (h : Live L A) : Live L (shift A n) := by
  intro q hq y hy
  obtain ⟨q,hq2,rfl⟩ := List.mem_map.mp hq
  exact h q hq2 y hy
theorem Holds.agree (h : Holds Δ R Γ σ vs A)
    (ha : ∀ q ∈ A, ∀ y ∈ LArg.vars q.2, σ' y = σ y) : Holds Δ R Γ σ' vs A := by
  induction A with
  | nil => exact .nil
  | cons q A ih =>
    cases h with
    | cons he hx hv ht =>
      exact .cons he ((Env.arg_agree (ha _ List.mem_cons_self)).trans hx) hv
        (ih ht fun q hq => ha q (List.mem_cons_of_mem _ hq))
theorem Holds.move (h : Holds Δ R Γ σ vs A) (ha : Agree L σ σ') (hl : Live L A) :
    Holds Δ R Γ σ' vs A := h.agree fun q hq y hy => ha y (hl q hq y hy)
theorem Holds.shift (h : Holds Δ R Γ σ vs A) (us : List Expr) :
    Holds Δ R Γ σ (us ++ vs) (shift A us.length) := by
  induction A with
  | nil => exact .nil
  | cons q A ih =>
    cases h with
    | cons he hx hv ht =>
      rename_i e v x w
      refine .cons ?_ hx hv (ih ht)
      have hh := Model.instantiateAt_lift (us := us) (vs := vs) (e := e) (s := 0) (d := 0)
      simp [Model.liftLooseBVars_zero] at hh
      unfold Model.instantiate
      rw [hh]
      exact he
theorem Holds.hit (h : Holds Δ R Γ σ vs A) (hi : (e,x) ∈ A) (he : Eval Δ (Model.instantiate e vs) v) :
    ∃ w, Env.arg σ x = some w ∧ VRel Δ R Γ v w := by
  induction A with
  | nil => cases hi
  | cons q A ih =>
    cases h with
    | cons ht hx hv tl =>
      rcases List.mem_cons.mp hi with eq | hi
      · cases eq; cases Eval.det he ht; exact ⟨_,hx,hv⟩
      · exact ih tl hi

theorem HeadVal.agree (h : HeadVal Γ σ hd w) (ha : ∀ y ∈ hd.vars, σ' y = σ y) :
    HeadVal Γ σ' hd w := by
  cases h with
  | const h => exact .const h
  | fvar h => exact .fvar ((ha _ (by simp [Head.vars])).trans h)

theorem HeadVal.eval (h : HeadVal Γ σ hd w₀) (hs : as.mapM (Env.arg σ) = some ws)
    (ha : ApplyL Γ w₀ ws w) : EvalV Γ σ (hd.value as) w := by
  cases h with
  | const h => exact .const (by simpa using hs) h ha
  | fvar h => exact .fvar h (by simpa using hs) ha

def ArgSim (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) (L : List FVarId) (σ : Env)
    (x : LArg) (k c : Code .pure) (v : Expr) : Prop :=
  ∃ σ' w, Agree L σ σ' ∧ Env.arg σ' x = some w ∧ VRel Δ R Γ v w ∧ ∀ r, EvalC Γ σ' k r → EvalC Γ σ c r

def FnSim (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) (L : List FVarId) (σ : Env)
    (h : Head) (as : List LArg) (k c : Code .pure) (v : Expr) : Prop :=
  ∃ σ' w₀ ws w, Agree L σ σ' ∧ HeadVal Γ σ' h w₀ ∧ as.mapM (Env.arg σ') = some ws ∧
    ApplyL Γ w₀ ws w ∧ VRel Δ R Γ v w ∧ ∀ r, EvalC Γ σ' k r → EvalC Γ σ c r

def CodeSim (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) (σ : Env) (J : Cont)
    (c : Code .pure) (v : Expr) : Prop :=
  ∃ w, VRel Δ R Γ v w ∧ ∀ r, Resume Γ σ J w r → EvalC Γ σ c r

/-- Each translation of `E` computes a value that represents the value of `E`. -/
structure Sim (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) (E : Expr) : Prop where
  arg {A L xs σ e vs x k c v} : E = Model.instantiate e vs → Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs → Holds Δ R Γ σ vs A → Live L A →
    ShArg Δ R A L xs e x k c → ArgSim Δ R Γ L σ x k c v
  fn {A L xs σ e vs h as k c v} : E = Model.instantiate e vs → Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs → Holds Δ R Γ σ vs A → Live L A →
    ShFn Δ R A L xs e h as k c → FnSim Δ R Γ L σ h as k c v
  code {A L xs σ e vs J c v} : E = Model.instantiate e vs → Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs → Holds Δ R Γ σ vs A → Live L A →
    (∀ y ∈ J.vars, y ∈ L) → ShCode Δ R A L xs e J c → CodeSim Δ R Γ σ J c v

theorem Callable.strictAt (h : Callable d) : d.strictAt i = true := by cases h <;> rfl

theorem DRel.valueAt (h : DRel Δ R Γ d d') : d'.valueAt n = d.valueAt n := by
  cases h with
  | defn h => simp [LDecl.valueAt, LDecl.arity, h]
  | ctor => rfl
  | prim => rfl

theorem VRel.callable {us : List Level} : ∀ {v w}, VRel Δ R Γ v w → v.getAppFn = .const c us → Δ c = some d →
    Callable d
  | _, _, .erased, hfn, _ | _, _, .nat, hfn, _ | _, _, .str, hfn, _ => by
    simp [Expr.getAppFn] at hfn
  | _, _, .const _ hfn' hd' hc _, hfn, hd => by
    rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'; exact hc
  | _, _, .clo (ts := ts) _ _ hp hl _ _ _ _ _ _ _ _, hfn, _ => by
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => simp [lams, Model.instantiate, Model.instantiateAt, Expr.getAppFn] at hfn
  | _, _, .delay (n := n) _ _ _ hv _, hfn, hd =>
    VRel.callable (hv (List.replicate (n + 1) .erased) (by simp)) hfn hd

theorem Call.sim (hΓ : ΔRel Δ R Γ) (hd : Δ c = some d) (hcl : Callable d)
    (hws : VRels Δ R Γ (Model.getAppArgs e) ws) (hc : Call Δ d e v)
    (hG : ∀ x, Delta d e x → Good Δ (Sim Δ R Γ) x) :
    ∃ d' w, Γ c = some d' ∧ CallC Γ d' ws w ∧ VRel Δ R Γ v w := by
  obtain ⟨d', hd', hr⟩ := hΓ.decl hd hcl
  cases hc with
  | iota h => cases h; all_goals cases hcl
  | delta h hx =>
    have hG := hG _ h
    cases h with
    | defn hn =>
      cases hr with
      | defn hl hnd ht =>
        obtain ⟨ts, b, he, hts, ht⟩ := ht (Model.getAppLevels e)
        rw [he] at hx hG
        obtain ⟨hx, hG'⟩ := Eval.lams_beta (P := Sim Δ R Γ) (hts.trans hn.symm) hws.value hx
        obtain ⟨w, hw, hr⟩ := (hG' hG).1.code (σ := Env.bind (fun _ => none) _ ws) (J := .ret) rfl hx
          (VEnv.ofBind hnd (hl.trans hn.symm) hws).reverse
          (by simpa using (Vars.fvars (L := [])).reverse) .nil (by simp [Live]) (by simp [Cont.vars])
          (by simpa using ht)
        exact ⟨_, w, hd', .code (by rw [← hws.length, hn, hl]) (hr _ .ret), hw⟩
    | prim hn hrun =>
      cases hr with
      | prim h =>
        obtain ⟨w, hw, hv⟩ := h _ _ _ hws hrun
        cases Eval.of_value hv.value hx
        exact ⟨_, w, hd', .prim (by rw [← hws.length, hn]) hw, hv⟩

theorem VRel.apply (hΓ : ΔRel Δ R Γ) (hr : R (.app f a)) (hf : Eval Δ f v)
    (ha : Eval Δ a va) (hwa : VRel Δ R Γ va wa)
    (hG : ∀ y, Sub Δ y (.app f a) → Good Δ (Sim Δ R Γ) y) :
    ∀ {w v'}, VRel Δ R Γ v w → Apply Δ v a v' → ∃ w', Apply1 Γ w wa w' ∧ VRel Δ R Γ v' w'
  | _, _, .erased, h => by
    cases h with
    | erased => exact ⟨_, .erased, .erased⟩
    | value hfn | const hfn => simp at hfn
  | _, _, .nat, h | _, _, .str, h => by
    cases h with
    | value hfn | const hfn => simp [Expr.getAppFn] at hfn
  | _, _, .const (ws := ws) hv hfn hd hc hws, h => by
    cases h with
    | beta => simp [Expr.getAppFn] at hfn
    | erased => simp at hfn
    | value hfn' hd' ha' hv' =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      rw [hc.strictAt] at ha'
      cases ha' with
      | strict ha' =>
        cases Eval.det ha ha'
        obtain ⟨d', hd', hr⟩ := hΓ.decl hd hc
        refine ⟨_, .value hd' (by rw [hr.valueAt, ← hws.length]; exact hv'),
          .const (.app hv hfn hd hv' fun _ => hwa.value) hfn hd hc (hws.append (.cons hwa .nil))⟩
    | const hfn' hd' ha' hc' =>
      have hs := fun x => Sub.red (x := x) hf hfn' hd' ha'
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      rw [hc.strictAt] at ha'
      cases ha' with
      | strict ha' =>
        cases Eval.det ha ha'
        obtain ⟨d', w, hd', hw, hr⟩ := Call.sim hΓ hd hc
          (e := .app v va) (ws := ws ++ [wa]) (hws.append (.cons hwa .nil)) hc' fun x hx => hG _ (hs _ (.inl hx))
        exact ⟨w, .call hd' hw, hr⟩
  | _, _, .clo (ps' := ps') (ts := ts) (acc := acc) (ps := ps) (σ := σ) (b := b) (vs := vs) (xs := xs) (L := L) (c := code) (A := A) hE hdr hp hl hn hx hV hL hcap hlive hfresh ht, h => by
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts =>
    obtain ⟨n, t, bi⟩ := t
    cases ps' with
    | nil => simp at hl
    | cons p ps' =>
    have hlen : acc.length + (ps'.length + 1) = ps.length := by
      have := congrArg List.length hdr
      simp at this; omega
    have hdr' : ps.drop (acc ++ [wa]).length = ps' := by
      rw [List.length_append, ← List.drop_drop, hdr]; rfl
    rw [List.nodup_cons] at hn
    have hE' : VEnv Δ R Γ (Env.bind σ ps (acc ++ [wa])) (.fvar p :: xs) (va :: vs) := by
      rw [Env.bind_snoc hdr]
      refine .cons (by simp [Env.arg]) hwa (hE.agree fun x hx' y hy => ?_)
      have : y ≠ p := fun e => hx x hx' y hy (e ▸ List.mem_cons_self)
      simp [Env.set, this]
    have hV' : Vars L (.fvar p :: xs) := by
      intro x hx' y hy
      rcases List.mem_cons.1 hx' with rfl | hx'
      · simp only [LArg.vars, List.mem_singleton] at hy; exact hL y (by simp [hy])
      · exact hV x hx' y hy
    have hcap' : ∀ us : List Expr, us.length = ps'.length →
        Holds Δ R Γ (Env.bind σ ps (acc ++ [wa])) (us ++ va :: vs) A := by
      intro us hu
      rw [Env.bind_snoc hdr]
      have h := hcap (us ++ [va]) (by simp [hu])
      rw [List.append_assoc] at h
      exact h.agree fun q hq y hy => by
        have hn : y ≠ p := fun e => hfresh q hq y hy (e ▸ List.mem_cons_self)
        simp [Env.set, hn]
    have ht' : ShCode Δ R A L (ps'.reverse.map .fvar ++ .fvar p :: xs) b .ret code := by simpa using ht
    cases h with
    | value hfn | const hfn =>
      simp [lams, Model.instantiate, Model.instantiateAt, Expr.getAppFn] at hfn
    | beta ha' hb =>
      cases Eval.det ha ha'
      have hGb := hG _ (.beta hf ha)
      rw [Model.instantiate1_instantiateAt] at hb hGb
      cases ts with
      | nil =>
        cases ps' with
        | cons => simp at hl
        | nil =>
        obtain ⟨w, hw, hr⟩ := hGb.1.code (J := .ret) rfl hb hE' hV' (hcap' [] rfl) hlive (by simp [Cont.vars])
          (by simpa [lams] using ht')
        exact ⟨w, .cloCall (by simpa using hlen) (hr _ .ret), hw⟩
      | cons t ts =>
        have hv : VRel Δ R Γ (Model.instantiate (lams (t :: ts) b) (va :: vs)) (.clo σ ps code (acc ++ [wa])) :=
          .clo hE' hdr' (by rintro rfl; simp at hl) (by simpa using hl) hn.2
            (fun x hx' y hy => by
              rcases List.mem_cons.1 hx' with rfl | hx'
              · simp only [LArg.vars, List.mem_singleton] at hy; exact hy ▸ hn.1
              · exact fun h => hx x hx' y hy (List.mem_cons_of_mem _ h))
            hV' (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hcap' hlive
            (fun q hq y hy h => hfresh q hq y hy (List.mem_cons_of_mem _ h)) ht'
        cases Eval.of_value hv.value hb
        refine ⟨_, .cloValue ?_, hv⟩
        simp at hl; omega
  | _, v', .delay (n := n) (w := w) (acc := acc) hv hF hl hw hD, h => by
    have step : ∀ as', ∃ w', as'.length = n →
        Apply1 Γ (w (wa :: as')) wa w' ∧ VRel Δ R Γ v' w' := fun as' => by
      by_cases hn : as'.length = n
      · obtain ⟨w', h'⟩ := VRel.apply hΓ hr hf ha hwa hG (hw (wa :: as') (by simp [hn])) h
        exact ⟨w', fun _ => h'⟩
      · exact ⟨.erased, fun h => absurd h hn⟩
    obtain ⟨w', hw'⟩ := Classical.axiomOfChoice step
    cases n with
    | zero =>
      obtain ⟨h₁, h₂⟩ := hw' [] rfl
      exact ⟨_, .cloCall hl (hD [wa] _ hl (.cons h₁ .nil)), h₂⟩
    | succ n =>
      refine ⟨_, .cloValue (by omega), .delay (w := w') ?_ (hF.2 f a _ hr hf (.app hf h))
        (by simp; omega) (fun as' h => (hw' as' h).2) fun as' r hl' hr => ?_⟩
      · exact (hw' (List.replicate (n + 1) .erased) (by simp)).2.value
      · simp only [List.length_append, List.length_singleton] at hl'
        rw [List.append_assoc]
        exact hD (wa :: as') r (by simp; omega) (.cons (hw' as' (by omega)).1 hr)

theorem Apply.arg (hw : VRel Δ R Γ v w) (hf : Eval Δ f v) (h : Apply Δ v a v') :
    ∃ va, Eval Δ a va ∧ Sub Δ a (.app f a) := by
  cases h with
  | beta ha => exact ⟨_, ha, .argLam hf⟩
  | erased ha => exact ⟨_, ha, .argErased hf⟩
  | value hfn hd ha | const hfn hd ha =>
    have hs := (hw.callable hfn hd).strictAt (i := (Model.getAppArgs v).length)
    have := Sub.argStrict (a := a) hf hfn hd hs
    rw [hs] at ha
    cases ha with | strict ha => exact ⟨_, ha, this⟩

theorem ShAlts.length (h : ShAlts Δ R A L xs J alts ks minors) : minors.length = ks.length := by
  induction ks generalizing alts minors with
  | nil => cases h; rfl
  | cons k ks ih => cases h with | cons _ _ _ h => simp [ih h]

theorem ShAlts.get {g : Expr → Expr} (h : ShAlts Δ R A L xs J alts ks minors) {j : Nat}
    (hj : (ks.map Prod.fst).idxOf? k = some j) (hnf : (ks.map Prod.snd)[j]? = some nf)
    (hm : (minors.map g)[j]? = some m) :
    ∃ ps c minor, altFor k alts = some (ps, c) ∧ m = g minor ∧ (k, nf) ∈ ks ∧ ps.length = nf ∧
      Fresh L ps ∧ ShMinor Δ R A (ps ++ L) xs J minor (ps.map .fvar) c := by
  induction ks generalizing alts minors j with
  | nil => simp at hnf
  | cons kn ks ih =>
    cases h with
    | cons hl hf ht h =>
      rename_i ps nf' _ _ _ _ k' _
      by_cases hk : k' = k
      · subst hk
        simp [List.idxOf?_cons] at hj
        subst hj
        simp at hnf hm
        exact ⟨_, _, _, by simp [altFor, ids], hm.symm, by simp [hnf], hl.trans hnf, hf, ht⟩
      · have hk' : (k' == k) = false := by simpa using hk
        simp only [List.map_cons, List.idxOf?_cons, hk', Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hj
        obtain ⟨j, hj, rfl⟩ := hj
        obtain ⟨ps, c, minor, h₁, h₂, h₃, h₄⟩ := ih h (by simpa using hj) (by simpa using hnf) (by simpa using hm)
        exact ⟨ps, c, minor, by simp [altFor, Ne.symm hk, h₁], h₂, List.mem_cons_of_mem _ h₃, h₄⟩

theorem VRel.ctor_inv {ls : List Level} (h : VRel Δ R Γ v w) (hfn : v.getAppFn = .const k ls)
    (hd : Δ k = some (.ctor np nf)) :
    ∃ ws, w = .const k ws ∧ VRels Δ R Γ (Model.getAppArgs v) ws := by
  cases h with
  | erased => simp at hfn
  | nat | str => simp [Expr.getAppFn] at hfn
  | const _ hfn' _ _ hws => rw [hfn] at hfn'; cases hfn'; exact ⟨_, rfl, hws⟩
  | clo _ _ hp hl =>
    rename_i ts _ _ _ _ _ _ _ _ _ _
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => simp [lams, Model.instantiate, Model.instantiateAt, Expr.getAppFn] at hfn
  | delay _ hF =>
    cases hF.1 with
    | lam => simp [Expr.getAppFn] at hfn
    | const hfn' hd' hn =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'; exact absurd rfl (hn _ _)

theorem VRel.erased_inv (h : VRel Δ R Γ v w) (hv : v = ◾) : w = .erased := by
  cases h with
  | erased => rfl
  | nat | str => cases hv
  | const _ hfn => subst hv; simp at hfn
  | clo _ _ hp hl =>
    rename_i ts _ _ _ _ _ _ _ _ _ _
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => cases hv
  | delay _ hF => subst hv; cases hF.1 with | const hfn => simp at hfn

theorem VRel.nat_inv (h : VRel Δ R Γ v w) (hv : v = .lit (.natVal m)) : w = .lit (.nat m) := by
  cases h with
  | erased | str => cases hv
  | nat => cases hv; rfl
  | const _ hfn => subst hv; simp [Expr.getAppFn] at hfn
  | clo _ _ hp hl =>
    rename_i ts _ _ _ _ _ _ _ _ _ _
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => cases hv
  | delay _ hF => subst hv; cases hF.1 with | const hfn => simp [Expr.getAppFn] at hfn

theorem Value.valueAt {ls : List Level} (h : Value Δ v) (hfn : v.getAppFn = .const k ls) :
    ∃ d, Δ k = some d ∧ d.valueAt (Model.getAppArgs v).length = true := by
  cases h with
  | const hd hv => cases hfn; exact ⟨_, hd, hv⟩
  | app _ hfn' hd hv =>
    simp only [Expr.getAppFn] at hfn
    rw [hfn'] at hfn; cases hfn
    exact ⟨_, hd, by simpa [Model.getAppArgs] using hv⟩
  | erased => simp at hfn
  | lit | lam | sort | forallE => simp [Expr.getAppFn] at hfn

theorem select_sim (hΓ : ΔRel Δ R Γ) (hd : Δ c = some (.cases np ni ks)) {pre : List Expr}
    {ls : List Level} (hp : pre.length = np + 1 + ni) (hw : VRel Δ R Γ vm w)
    (h : Iota (.cases np ni ks) (Model.mkAppN (.const c ls) (pre ++ vm :: minors.map g)) x)
    (ht : ShAlts Δ R A L xs J alts ks minors) :
    ∃ ps ws code us minor, Select Γ w alts ps ws code ∧ x = Model.mkAppN (g minor) us ∧
      VRels Δ R Γ us ws ∧ ps.length = us.length ∧ Fresh L ps ∧
      ShMinor Δ R A (ps ++ L) xs J minor (ps.map .fvar) code := by
  have hargs : ∀ {as}, Model.getAppArgs (Model.mkAppN (.const c ls) as) = as := by
    simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
  have hmaj : (pre ++ vm :: minors.map g)[np + 1 + ni]? = some vm := by
    rw [List.getElem?_append_right (by omega)]; simp [hp]
  have hmin : ∀ j, (pre ++ vm :: minors.map g)[np + 2 + ni + j]? = (minors.map g)[j]? := by
    intro j
    rw [List.getElem?_append_right (by omega), show np + 2 + ni + j - pre.length = j + 1 by omega]
    rfl
  cases h with
  | ctor hn hm hk hj hnf hsat hx =>
    rw [hargs, hmaj] at hm; cases hm
    rw [hargs, hmin] at hx
    obtain ⟨ps, code, minor, h₁, rfl, h₃, h₄, h₅, h₆⟩ := ht.get hj hnf hx
    obtain ⟨d, hk', hv⟩ := Value.valueAt hw.value hk
    rw [hsat] at hv
    cases hΓ.alts hd h₃ hk' hv
    obtain ⟨ws, rfl, hws⟩ := hw.ctor_inv hk hk'
    obtain ⟨d', hd', hr⟩ := hΓ.decl hk' .ctor
    cases hr
    exact ⟨ps, _, code, _, minor, .ctor hd' h₁, rfl, hws.drop, by simp [hsat, h₄], h₅, h₆⟩
  | erased hn hm hk hx =>
    rw [hargs, hmaj] at hm; cases hm
    rw [hargs] at hx
    have hx := (hmin 0).symm.trans hx
    subst hk
    cases ht with
    | cons hl hf ht h =>
      cases h
      cases hx
      cases hw.erased_inv rfl
      refine ⟨_, _, _, _, _, .erased rfl, rfl, ?_, by simpa [ids] using hl, hf, ht⟩
      have : (ids _).length = _ := hl
      simp only [ids, List.length_map, Array.length_toList] at this
      rw [this]
      exact .replicate
  | lit hn hm hk hx =>
    rename_i m minor
    rw [hargs, hmaj] at hm; cases hm
    rw [hargs, hmin] at hx
    cases hw.nat_inv rfl
    cases hΓ.nat hd hk
    cases m with
    | zero =>
      obtain ⟨ps, code, minor, h₁, rfl, h₃, h₄, h₅, h₆⟩ :=
        ht.get (k := ``Nat.zero) (j := 0) (nf := 0) (by decide) rfl hx
      cases List.eq_nil_of_length_eq_zero h₄
      exact ⟨[], [], code, [], minor, .zero h₁, rfl, .nil, rfl, h₅, h₆⟩
    | succ m =>
      obtain ⟨ps, code, minor, h₁, rfl, h₃, h₄, h₅, h₆⟩ :=
        ht.get (k := ``Nat.succ) (j := 1) (nf := 1) (by decide) rfl hx
      exact ⟨ps, _, code, [_], minor, .succ h₁, rfl, .cons .nat .nil, h₄, h₅, h₆⟩

theorem ShMinor.sim (h : ShMinor Δ R A L xs J m as c) (hE : VEnv Δ R Γ σ xs vs) (hV : Vars L xs) (hc : Holds Δ R Γ σ vs A) (hlive : Live L A)
    (hEa : VEnv Δ R Γ σ as us) (hVa : Vars L as) (hJ : ∀ y ∈ J.vars, y ∈ L)
    (hv : ∀ u ∈ us, Value Δ u) (hx : Eval Δ (Model.mkAppN (Model.instantiate m vs) us) v)
    (hG : Good Δ (Sim Δ R Γ) (Model.mkAppN (Model.instantiate m vs) us)) :
    CodeSim Δ R Γ σ J c v := by
  have hE' := hEa.reverse.append hE
  have hV' := hVa.reverse.append hV
  have hl := hEa.length
  have hc' := hc.shift us.reverse
  rw [List.length_reverse] at hc'
  cases h with
  | lam hts ht =>
    try rw [← hl] at hc'
    rename_i b ts
    obtain ⟨ts', hts', e⟩ := instantiateAt_lams (vs := vs) (k := 0) (ts := ts) (b := b)
    rw [Model.instantiate, e] at hx hG
    obtain ⟨hx, hG'⟩ := Eval.lams_beta (P := Sim Δ R Γ) (by omega) hv hx
    have e' := Model.instantiateAt_append (us := us.reverse) (vs := vs) (k := 0) (e := b)
    rw [List.length_reverse, show us.length = ts.length by omega] at e'
    have hG := hG' hG
    rw [Model.instantiate, e'] at hx hG
    exact hG.1.code rfl hx hE' hV' hc' hlive.shift hJ (by simpa [hl] using ht)
  | eta ht =>
    rw [hl] at ht
    exact hG.1.code instantiate_eta.symm hx hE' hV' hc' hlive.shift hJ (by simpa [hl] using ht)

section Main

variable (hΓ : ΔRel Δ R Γ) {E : Expr} (hR : R E) (hB : ∀ y, Sub Δ y E → Good Δ (Sim Δ R Γ) y)
include hΓ hR hB

mutual
theorem ShArg.sim : ∀ {A L xs σ e vs x k c v}, ShArg Δ R A L xs e x k c → E = Model.instantiate e vs →
    Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs → Holds Δ R Γ σ vs A → Live L A → ArgSim Δ R Γ L σ x k c v
  | _, _, _, _, _, _, _, _, _, _, .hit hi, he, h, _, _, hcach, _ => by
    obtain ⟨w, hw, hv⟩ := hcach.hit hi (he ▸ h)
    exact ⟨_, w, fun _ _ => rfl, hw, hv, fun _ h => h⟩
  | _, _, _, _, _, vs, _, _, _, _, .reduce hred ht, he, h, hE, hV, hcach, hlive => by
    subst he
    obtain ⟨ht', hs⟩ := hred vs _ h
    exact (Good.trans hB hs).1.arg rfl ht' hE hV hcach hlive ht
  | _, _, _, _, _, vs, _, _, _, _, .share hd hy ht, he, h, hE, hV, hcach, hlive => by
    obtain ⟨⟨u,hu⟩,hs⟩ := hd vs _ (he ▸ h)
    rw [← he] at hs
    obtain ⟨σ',w,hA,hx,hw,hk⟩ := (Good.trans hB hs).1.arg rfl hu hE hV hcach hlive hy
    obtain ⟨σ'',w',hA',hx',hw',hk'⟩ := ht.sim he h (hA.venv hE hV) hV.mono
      (.cons hu hx hw (hcach.move hA hlive)) (by
        intro q hq y hy
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_append_left _ hy
        · exact List.mem_append_right _ (hlive q hq y hy))
    exact ⟨_,w',hA.trans hA',hx',hw',fun r h => hk r (hk' r h)⟩
  | _, _, _, _, _, _, _, _, _, _, .bvar hi, he, h, hE, _, hcach, hlive => by
    obtain ⟨u, w, hu, hx, hw⟩ := hE.lookup hi
    simp [Model.instantiate, Model.instantiateAt, hu, Model.liftLooseBVars_zero] at he
    subst he
    cases Eval.of_value hw.value h
    exact ⟨_, w, fun _ _ => rfl, hx, hw, fun _ h => h⟩
  | _, _, _, _, _, _, _, _, _, _, .erased, he, h, _, _, _, _
  | _, _, _, _, _, _, _, _, _, _, .type, he, h, _, _, _, _ => by
    subst he
    cases Eval.of_value .erased h
    exact ⟨_, _, fun _ _ => rfl, rfl, .erased, fun _ h => h⟩
  | _, _, _, _, _, _, _, _, _, _, .erasedVar hx, he, h, _, _, _, _ => by
    subst he
    cases Eval.of_value .erased h
    exact ⟨_, _, .set hx, Env.set_self, .erased, fun _ h => .let .erased h⟩
  | _, _, _, _, _, _, _, _, _, _, .nat hx, he, h, _, _, _, _ => by
    subst he
    cases Eval.of_value .lit h
    exact ⟨_, _, .set hx, Env.set_self, .nat, fun _ h => .let .lit h⟩
  | _, _, _, _, _, _, _, _, _, _, .str hx, he, h, _, _, _, _ => by
    subst he
    cases Eval.of_value .lit h
    exact ⟨_, _, .set hx, Env.set_self, .str, fun _ h => .let .lit h⟩
  | _, _, _, _, _, _, _, _, _, _, .app hx ht, he, h, hE, hV, hcach, hlive => by
    obtain ⟨σ', w₀, ws, w, hA, hh, hs, ha, hw, hr⟩ := ht.sim he h hE hV hcach hlive
    exact ⟨_, w, fun y hy => (Agree.set hx y hy).trans (hA y hy), Env.set_self, hw,
      fun r h => hr r (.let (hh.eval hs ha) h)⟩
  | _, _, _, _, _, _, _, _, _, _, .proj hx ht, he, h, hE, hV, hcach, hlive => by
    subst he
    have hG := hB _ .proj
    cases h with
    | projErased h =>
      obtain ⟨σ', w, hA, hy, hw, hr⟩ := hG.1.arg rfl h hE hV hcach hlive ht
      cases hw.erased_inv rfl
      exact ⟨_, _, fun y hy => (Agree.set hx y hy).trans (hA y hy), Env.set_self, .erased,
        fun r h => hr r (.let (.projErased hy) h)⟩
    | proj h hfn hd hi =>
      obtain ⟨σ', w, hA, hy, hw, hr⟩ := hG.1.arg rfl h hE hV hcach hlive ht
      obtain ⟨ws, rfl, hws⟩ := hw.ctor_inv hfn hd
      obtain ⟨u, hu, hv⟩ := hws.get hi
      obtain ⟨d', hd', hr'⟩ := hΓ.decl hd .ctor
      cases hr'
      exact ⟨_, _, fun y hy => (Agree.set hx y hy).trans (hA y hy), Env.set_self, hv,
        fun r h => hr r (.let (.proj hy hd' hu) h)⟩
  | _, _, _, _, _, _, _, _, _, _, .lam (ts := ts) hx hf hl hts ht, he, h, hE, hV, hcach, hlive => by
    have hv : VRel Δ R Γ (Model.instantiate (lams ts _) _) (.clo _ (ids _) _ []) :=
      .clo (by rw [Env.bind_nil]; exact hE) rfl
        (fun h => hts (List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length h; simp [ids] at this; simp [hl, this])))
        (by simp [ids, hl]) hf.1 (fun x hx y hy hp => hf.2 y hp (hV x hx y hy)) hV.mono
        (fun y hy => List.mem_append_left _ hy)
        (by intro us hu; simp only [List.length_nil, List.drop_zero] at hu; rw [Env.bind_nil, ← hu]; exact hcach.shift us)
        hlive.shift.mono (fun q hq y hy hp => hf.2 y hp (hlive.shift q hq y hy)) ht
    subst he
    cases Eval.of_value hv.value h
    exact ⟨_, _, .set hx, Env.set_self, hv, fun _ h => .fun h⟩
  | _, _, _, _, _, _, _, _, _, _, .letE hv hb, he, h, hE, hV, hcach, hlive => by
    subst he
    cases h with
    | letE h₁ h₂ =>
      have hG := hB _ (.letB h₁)
      obtain ⟨σ', w, hA, hy, hw, hr⟩ := (hB _ .letV).1.arg rfl h₁ hE hV hcach hlive hv
      rw [Model.instantiate1_instantiateAt] at h₂ hG
      obtain ⟨σ'', w', hA', hy', hw', hr'⟩ := hG.1.arg rfl h₂ (.cons hy hw (hA.venv hE hV))
        (fun x hx z hz => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_append_left _ hz
          · exact hV.mono x hx z hz) ((hcach.move hA hlive).shift [_]) hlive.mono.shift hb
      exact ⟨σ'', w', hA.trans hA', hy', hw', fun r h => hr r (hr' r h)⟩
  | _, _, _, _, _, _, _, _, _, _, .mdata ht, he, h, hE, hV, hcach, hlive => by
    subst he
    cases h with
    | mdata h => exact (hB _ .mdata).1.arg rfl h hE hV hcach hlive ht
  | _, _, _, σ, _, vs, _, _, _, v, .casesFun (ps := ps) (cb := cb) hx hf hne hF ht, he, h, hE, hV, hcach, hlive => by
    have step : ∀ as : List LVal, ∃ w, as.length = (ids ps).length →
        VRel Δ R Γ v w ∧ ∀ r, ApplyL Γ w as r → EvalC Γ (Env.bind σ (ids ps) as) cb r := fun as => by
      by_cases hl : as.length = (ids ps).length
      · obtain ⟨w, hw, hr⟩ := ht.sim (σ := Env.bind σ (ids ps) as) he h
          (Agree.venv (.bind hf) hE hV) hV.mono (hcach.move (.bind hf) hlive) hlive.mono (fun y hy => List.mem_append_left _ hy)
        exact ⟨w, fun _ => ⟨hw, fun r h => hr r (.app (Env.map_bind hf.1 hl.symm) h)⟩⟩
      · exact ⟨.erased, fun h => absurd h hl⟩
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice step
    obtain ⟨n, hn⟩ : ∃ n, (ids ps).length = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => hne (List.eq_nil_of_length_eq_zero h)
    refine ⟨_, .clo σ (ids ps) cb [], .set hx, Env.set_self,
      .delay (n := n) (w := w) (Contextual.Eval.value h) (hn ▸ hF vs v (he ▸ hR) (he ▸ h)) (by simp [hn])
        (fun as hl => (hw as (hl.trans hn.symm)).1) (fun as r hl ha => ?_), fun _ h => .fun h⟩
    exact (hw as (by simpa using hl)).2 r ha
  | _, _, _, σ, _, _, _, k, _, _, .casesJp (y := y) hy hj ht, he, h, hE, hV, hcach, hlive => by
    obtain ⟨w, hw, hr⟩ := ht.sim (σ := Env.set σ _ (.clo σ [y] k [])) he h
      (Agree.venv (.set hj) hE hV) (Vars.mono (L' := [_]) hV) (hcach.move (.set hj) hlive) (Live.mono (ps := [_]) hlive) (by simp [Cont.vars])
    exact ⟨Env.set σ y w, w, .set hy, Env.set_self, hw,
      fun r h => .jp (hr r (.jmp Env.set_self h))⟩
  | _, _, _, _, _, vs, _, _, _, v, .unreach hU, he, h, _, _, _, _ => absurd (he ▸ h) (hU vs v (he ▸ hR))

theorem ShFn.sim : ∀ {A L xs σ e vs hd as k c v}, ShFn Δ R A L xs e hd as k c →
    E = Model.instantiate e vs → Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs → Holds Δ R Γ σ vs A → Live L A →
    FnSim Δ R Γ L σ hd as k c v
  | _, _, _, σ, _, _, _, _, _, _, v, .const (c := c) (us := us) hd hc, he, h, _, _, _, _ => by
    subst he
    have key : ∃ w, Start Γ c w ∧ VRel Δ R Γ v w := by
      cases h with
      | constErased hd' => rw [hd] at hd'; cases hd'; cases hc
      | constValue hd' hv =>
        rw [hd] at hd'; cases hd'
        obtain ⟨d', hΓd, hr⟩ := hΓ.decl hd hc
        exact ⟨_, .value hΓd (by rw [hr.valueAt]; exact hv), .const (.const hd hv) rfl hd hc .nil⟩
      | const hd' h =>
        rw [hd] at hd'; cases hd'
        obtain ⟨d', w, hΓd, hw, hv⟩ := Call.sim hΓ hd hc (ws := []) .nil h
          fun x hx => hB _ (.const hd (.inl hx))
        exact ⟨w, .call hΓd hw, hv⟩
    obtain ⟨w, hs, hw⟩ := key
    exact ⟨σ, w, [], w, fun _ _ => rfl, .const hs, rfl, .nil, hw, fun _ h => h⟩
  | _, _, _, _, _, _, _, _, _, _, _, .fvar ht, he, h, hE, hV, hcach, hlive => by
    obtain ⟨σ', w, hA, hy, hw, hr⟩ := ht.sim he h hE hV hcach hlive
    exact ⟨σ', w, [], w, hA, .fvar hy, rfl, .nil, hw, hr⟩
  | _, _, _, _, _, _, _, _, _, _, _, .app hf ha, he, h, hE, hV, hcach, hlive => by
    subst he
    cases h with
    | app h₁ h₂ =>
      obtain ⟨σ', w₀, ws, w, hA, hh, hs, hap, hw, hr⟩ := (hB _ .fn).1.fn rfl h₁ hE hV hcach hlive hf
      obtain ⟨va, hva, hsub⟩ := Apply.arg hw h₁ h₂
      obtain ⟨σ'', wa, hA', hx, hwa, hr'⟩ := (hB _ hsub).1.arg rfl hva (hA.venv hE hV) hV.mono (hcach.move hA hlive) hlive.mono ha
      obtain ⟨w', hw', hv⟩ := VRel.apply hΓ hR h₁ hva hwa hB hw h₂
      refine ⟨σ'', w₀, ws ++ [wa], w', hA.trans hA',
        hh.agree fun y hy => hA' y (by simp [hy]), Env.mapM_snoc ?_ hx, hap.snoc hw', hv,
        fun r h => hr r (hr' r h)⟩
      rw [Env.mapM_agree fun x hx y hy => hA' y ?_, hs]
      simp only [List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨x, hx, hy⟩)

theorem ShCode.sim : ∀ {A L xs σ e vs J c v}, ShCode Δ R A L xs e J c → E = Model.instantiate e vs →
    Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs → Holds Δ R Γ σ vs A → Live L A → (∀ y ∈ J.vars, y ∈ L) → CodeSim Δ R Γ σ J c v
  | _, _, _, _, _, vs, _, _, _, .reduce hred ht, he, h, hE, hV, hcach, hlive, hJ => by
    subst he
    obtain ⟨ht', hs⟩ := hred vs _ h
    exact (Good.trans hB hs).1.code rfl ht' hE hV hcach hlive hJ ht
  | _, _, _, _, _, vs, _, _, _, .share hd hy ht, he, h, hE, hV, hcach, hlive, hJ => by
    obtain ⟨⟨u,hu⟩,hs⟩ := hd vs _ (he ▸ h)
    rw [← he] at hs
    obtain ⟨σ',w,hA,hx,hw,hk⟩ := (Good.trans hB hs).1.arg rfl hu hE hV hcach hlive hy
    obtain ⟨w',hw',hk'⟩ := ht.sim he h (hA.venv hE hV) hV.mono
      (.cons hu hx hw (hcach.move hA hlive)) (by
        intro q hq y hy
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_append_left _ hy
        · exact List.mem_append_right _ (hlive q hq y hy))
      (fun y hy => List.mem_append_right _ (hJ y hy))
    exact ⟨w',hw',fun r h => hk r (hk' r (h.agree fun y hy => hA y (hJ y hy)))⟩
  | _, _, _, _, _, _, _, _, _, .deliver ht hd, he, h, hE, hV, hcach, hlive, hJ => by
    obtain ⟨σ', w, hA, hx, hw, hr⟩ := ht.sim he h hE hV hcach hlive
    refine ⟨w, hw, fun r hJr => hr r ?_⟩
    have hJr := hJr.agree fun y hy => hA y (hJ y hy)
    cases hd with
    | ret => cases hJr; exact .return hx
    | jmp => cases hJr with | jmp hj h => exact .jmp (ws := [w]) hj (by simp [hx]) rfl h
    | app =>
      cases hJr with
      | app hy h =>
        exact .let (.fvar hx (by simpa using Env.mapM_fvars hy) h) (.return Env.set_self)
  | _, _, _, _, _, _, _, _, _, .letE hv hb, he, h, hE, hV, hcach, hlive, hJ => by
    subst he
    cases h with
    | letE h₁ h₂ =>
      have hG := hB _ (.letB h₁)
      obtain ⟨σ', w, hA, hy, hw, hr⟩ := (hB _ .letV).1.arg rfl h₁ hE hV hcach hlive hv
      rw [Model.instantiate1_instantiateAt] at h₂ hG
      obtain ⟨w', hw', hr'⟩ := hG.1.code rfl h₂ (.cons hy hw (hA.venv hE hV))
        (fun x hx z hz => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_append_left _ hz
          · exact hV.mono x hx z hz) ((hcach.move hA hlive).shift [_]) hlive.mono.shift (fun y hy => List.mem_append_right _ (hJ y hy)) hb
      exact ⟨w', hw', fun r h => hr r (hr' r (h.agree fun y hy => hA y (hJ y hy)))⟩
  | _, _, _, _, _, _, _, _, _, .mdata ht, he, h, hE, hV, hcach, hlive, hJ => by
    subst he
    cases h with
    | mdata h => exact (hB _ .mdata).1.code rfl h hE hV hcach hlive hJ ht
  | _, _, _, _, _, vs, _, _, _, .cases (minors := minors) (pre := pre) (major := major) hd hp hm ha, he, h, hE, hV, hcach, hlive, hJ => by
    rw [Model.instantiate_mkAppN, List.map_append, List.map_cons] at he
    subst he
    obtain ⟨vm, hvm, hs, hr⟩ := Eval.cases_inv hd (by simpa using hp) (by simp [ha.length]) h
    rcases hr with ⟨hl, _⟩ | ⟨x, hi, hx, hsx⟩
    · simp [ha.length] at hl
    · obtain ⟨σ', w, hA, hxw, hw, hr⟩ := (Good.trans hB hs).1.arg rfl hvm hE hV hcach hlive hm
      obtain ⟨ps, ws, code, us, minor, hsel, rfl, hus, hl, hf, ht⟩ :=
        select_sim hΓ hd (by simpa using hp) hw hi ha
      have hA' := hA.trans (L' := []) (Agree.bind (ws := ws) hf)
      obtain ⟨w', hw', hr'⟩ := ht.sim (σ := Env.bind σ' ps ws) (hA'.venv hE hV) hV.mono (hcach.move hA' hlive) hlive.mono
        (.ofBind hf.1 hl hus) .fvars (fun y hy => List.mem_append_right _ (hJ y hy)) hus.value hx
        (hB _ hsx)
      exact ⟨w', hw', fun r h =>
        hr r (.cases hxw hsel (hr' r (h.agree fun y hy => hA' y (hJ y hy))))⟩
  | _, _, _, _, _, vs, _, _, _, .casesErased (np := np) (ni := ni) (nf := nf) (minor := minor) (pre := pre) hd hp ht, he, h, hE, hV, hcach, hlive, hJ => by
    rw [Model.instantiate_mkAppN, List.map_append] at he
    subst he
    obtain ⟨vm, hvm, _, hr⟩ := Eval.cases_inv (major := ◾) (ms := [Model.instantiate minor vs]) hd
      (by simpa using hp) (by simp) h
    cases Eval.of_value .erased hvm
    rcases hr with ⟨hl, _⟩ | ⟨x, hi, hx, hsx⟩
    · simp at hl
    · have hG := hB _ hsx
      have : x = Model.mkAppN (Model.instantiate minor vs) (List.replicate nf ◾) := by
        refine hi.det (.erased ?_ ?_ rfl ?_)
        all_goals simp [Model.getAppArgs_mkAppN, Model.getAppArgs, hp]
        · rw [List.getElem?_append_right (by simp; omega)]
          simp [hp, show np + 2 + ni - (np + 1 + ni) = 1 by omega]
      subst this
      exact ht.sim hE hV hcach hlive .erased (fun x hx y hy => by
        rw [List.eq_of_mem_replicate hx] at hy; simp [LArg.vars] at hy) hJ
        (fun u hu => by rw [List.eq_of_mem_replicate hu]; exact .erased) hx hG
  | _, _, _, _, _, vs, _, _, v, .unreach hU, he, h, _, _, _, _, _ => absurd (he ▸ h) (hU vs v (he ▸ hR))
end

end Main

theorem Good.of_acc (hΓ : ΔRel Δ R Γ) (hS : ∀ {y e}, R e → Sub Δ y e → R y) (h : Acc (Sub Δ) E)
    (hR : R E) : Good Δ (Sim Δ R Γ) E := by
  induction h with
  | intro E _ ih =>
    have ih := fun y hy => ih y hy (hS hR hy)
    exact ⟨⟨fun he h hE hV hcach hlive ht => ht.sim hΓ hR ih he h hE hV hcach hlive,
      fun he h hE hV hcach hlive ht => ht.sim hΓ hR ih he h hE hV hcach hlive,
      fun he h hE hV hcach hlive hJ ht => ht.sim hΓ hR ih he h hE hV hcach hlive hJ⟩, fun _ hy => (Good.trans ih hy).1⟩

theorem Eval.lower (hS : ∀ {y e}, R e → Sub Δ y e → R y) (hΓ : ΔRel Δ R Γ) (hR : R e)
    (h : Eval Δ e v) (ht : ShCode Δ R [] [] [] e .ret c) :
    ∃ w, EvalC Γ (fun _ => none) c w ∧ VRel Δ R Γ v w := by
  obtain ⟨w, hw, hr⟩ := (Good.of_acc hΓ hS h.acc hR).1.code (vs := [])
    Model.instantiateAt_nil.symm h .nil
    (by intro x hx; cases hx) .nil (by simp [Live]) (by intro y hy; cases hy) ht
  exact ⟨w, hr w .ret, hw⟩

theorem Eval.lower_nat (hS : ∀ {y e}, R e → Sub Δ y e → R y) (hΓ : ΔRel Δ R Γ) (hR : R e)
    (h : Eval Δ e (.lit (.natVal n))) (ht : ShCode Δ R [] [] [] e .ret c) :
    EvalC Γ (fun _ => none) c (.lit (.nat n)) := by
  obtain ⟨w, hr, hw⟩ := Eval.lower hS hΓ hR h ht
  cases hw.nat_inv rfl
  exact hr

end OpSem.LCNF

#print axioms OpSem.LCNF.Eval.lower
namespace OpSem.LCNF
variable {Δ : Name → Option CDecl} {R : Expr → Prop}
def idv (n : Nat) : FVarId := ⟨.num `t n⟩
def testT := Expr.app (.bvar 1) (.bvar 0)
def term := Expr.app (.app (.const `Pair []) testT)
  (.lam `z (.sort .zero) (.app (.bvar 2) (.bvar 1)) .default)
def code : Code .pure :=
  .let ⟨idv 3, `m, .sort 0, .fvar (idv 1) #[.fvar (idv 2)]⟩
    (.fun (.mk (idv 4) `f #[⟨idv 5,`z,.sort 0,false⟩] (.sort 0) (.return (idv 3)))
      (.let ⟨idv 6,`pair,.sort 0,.const `Pair [] #[.fvar (idv 3),.fvar (idv 4)]⟩ (.return (idv 6))))

theorem demand_first (hd : Δ `Pair = some (.ctor 0 2)) : Demand Δ term testT := by
  intro vs v h
  cases h with
  | app hf _ =>
    cases hf with
    | app hf ha =>
      cases Eval.of_value (.const hd rfl) hf
      have hs := Sub.argStrict (a := Model.instantiate testT vs) hf rfl hd rfl
      refine ⟨?_, .tail (.single hs) .fn⟩
      cases ha with
      | value hfn hd' ha | const hfn hd' ha =>
        cases hfn
        rw [hd] at hd'
        cases hd'
        cases ha with | strict h => exact ⟨_,h⟩

theorem pair_shared (hd : Δ `Pair = some (.ctor 0 2)) :
  ShCode Δ R [] [idv 1,idv 2] [.fvar (idv 2),.fvar (idv 1)] term .ret code := by
  refine .share (y := .fvar (idv 3)) (demand_first hd)
    (.app (h := .fvar (idv 1)) (as := [.fvar (idv 2)]) (by simp [idv])
      (.app (as := []) (.fvar (.bvar rfl)) (.bvar rfl))) ?_
  refine .deliver (x := idv 6) (.app (n := `pair) (t := .sort 0) (h := .const `Pair []) (as := [.fvar (idv 3),.fvar (idv 4)])
    (by simp [idv,LArg.vars]) (.app (as := [.fvar (idv 3)])
      (.app (as := []) (.const hd .ctor) (.hit List.mem_cons_self)) ?_)) .ret
  refine .lam (ts := [(`z, .sort 0, .default)]) (ps := #[⟨idv 5,`z,.sort 0,false⟩])
    (b := .app (.bvar 2) (.bvar 1)) (by simp [idv,LArg.vars,Head.vars])
    (by simp [idv,LArg.vars,Head.vars,Fresh,ids]) rfl (by simp) ?_
  exact .deliver (x := idv 3) (.hit List.mem_cons_self) .ret

theorem betaExact (hv : ∀ vs, Value Δ (Model.instantiate a vs))
    (hsubst : ∀ vs, Model.instantiate t vs = Model.instantiate b (Model.instantiate a vs :: vs)) :
    ReduceTo Δ (.app (.lam n ty b bi) a) t := by
  intro vs v h
  cases h with
  | app hf ha =>
    cases hf
    cases ha with
    | beta he hb =>
      cases Eval.of_value (hv vs) he
      have hsub := Sub.beta (f := Model.instantiate (.lam n ty b bi) vs) (Eval.lam) he
      rw [Model.instantiate1_instantiateAt] at hb
      rw [hsubst]
      exact ⟨hb,.single (by rw [← Model.instantiate1_instantiateAt]; exact hsub)⟩
    | value hfn | const hfn => simp [Expr.getAppFn] at hfn
end OpSem.LCNF
#print axioms OpSem.LCNF.pair_shared
namespace OpSem.LCNF
def z : Expr := .lit (.natVal 0)
def kon (n : Name) : Expr := .lam n (.sort 0) z .default
def callK (n : Name) := Expr.app (kon n) z
def seen (e : Expr) := e = callK `x ∨ e = kon `x ∨ e = z
def emptyD : Name → Option CDecl := fun _ => none
theorem seenClosed {a e} (h : seen e) (hs : Sub emptyD a e) : seen a := by
  rcases h with rfl | rfl | rfl
  · cases hs with
    | fn => exact .inr (.inl rfl)
    | argLam | argErased | argStrict => exact .inr (.inr rfl)
    | beta hf ha => cases hf; cases ha; exact .inr (.inr rfl)
    | red hf hfn hd => cases hd
  · cases hs
  · cases hs
theorem moveResult (vs : List Expr) (h : Eval emptyD (Model.instantiate (callK `x) vs) v) :
    Eval emptyD (Model.instantiate (callK `y) vs) v := by
  cases Eval.det (Eval.app .lam (.beta .lit .lit) : Eval emptyD (Model.instantiate (callK `x) vs) z) h
  exact .app .lam (.beta .lit .lit)
theorem unseenCode : ShCode emptyD seen [] [] [] (callK `y) .ret (.unreach (.sort 0)) := by
  apply ShCode.unreach
  intro vs v hr _
  change seen (callK `y) at hr
  simp [seen,callK,kon,z] at hr
theorem noCode : ¬ ∃ w, EvalC (fun _ => none) (fun _ => none) (.unreach (.sort 0)) w := by
  rintro ⟨_,h⟩; cases h
end OpSem.LCNF
#print axioms OpSem.LCNF.betaExact
