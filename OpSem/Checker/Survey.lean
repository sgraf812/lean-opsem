import OpSem.Checker.Convert
open Lean Meta Lean.Compiler.LCNF OpSem.LCNF

namespace OpSem.Checker

/-- The declaration of `c`, where the body of a definition is left out. -/
def declKind (c : Name) : MetaM (Option CDecl) := do
  if let some d := prims.lookup c then return some d
  let env ← getEnv
  let some ci := env.find? c | return none
  if isCasesOnRecursor env c then return ← cdeclOf c
  match ci with
  | .ctorInfo cv => return some (.ctor cv.numParams cv.numFields)
  | .quotInfo { kind := .ctor, .. } => return some (.ctor 2 1)
  | .defnInfo _ | .opaqueInfo _ | .recInfo _ | .quotInfo _ | .axiomInfo _ =>
    return some (.defn [] 1 ◾)
  | _ => return none

partial def codeConsts (c : Code .pure) (s : NameSet) : NameSet :=
  match c with
  | .let d k => codeConsts k <| match d.value with
    | .const c _ _ => s.insert c
    | _ => s
  | .fun (.mk _ _ _ _ b) k | .jp (.mk _ _ _ _ b) k => codeConsts k (codeConsts b s)
  | .cases (.mk T _ _ alts) => alts.foldl (init := s.insert (mkCasesOnName T)) fun s a => match a with
    | .alt _ _ c | .default c => codeConsts c s
  | _ => s

def fuel : Nat := 100000

def readbackDecl (d : Decl .pure) (c : Code .pure) : MetaM Result := do
  let mut m : Std.HashMap Name CDecl := {}
  for c in ``lcUnreachable :: (codeConsts c {}).toList do
    if let some d ← declKind c then m := m.insert c d
  let ps := ids d.params
  return rbCode (fun c => m[c]?) fuel ps (ps.reverse.map .fvar) .ret c

/-- The definitions whose hash is `r` modulo `m`. -/
def corpus (env : Environment) (m r : Nat) : Array Name :=
  env.constants.fold (init := #[]) fun ns c ci =>
    if ci matches .defnInfo _ && !c.isInternalDetail && !isExtern env c && c.hash.toNat % m = r then ns.push c else ns

def lcnfOf (c : Name) : CoreM (Option (Decl .pure)) := do
  if (getDeclCore? (← getEnv) baseExt c).isNone then return none
  try return some (← CompilerM.run (toDecl c)) catch _ => return none

inductive Outcome where
  | readback (msg : String)
  | convert (msg : String)
  | ok

structure Checked where
  outcome : Outcome
  rules : NameSet := {}
  obligations : Nat := 0

/-- Checks the LCNF code of `c` against its source. -/
def checkDecl (c : Name) (d : Decl .pure) (code : Code .pure) : MetaM Checked :=
  tryCatchRuntimeEx (withTheReader Core.Context ({ · with maxRecDepth := 4000 }) go) fun ex =>
    return { outcome := .convert (if ex.isRuntime then "recursion depth" else "exception") }
where go : MetaM Checked := do
  match ← readbackDecl d code with
  | .error m => return { outcome := .readback m }
  | .ok (e', os) =>
    let .defn _ _ v ← ownDecl (← getConstInfo c) | return { outcome := .convert "no source" }
    let r ← convert (← erase v) (lamsOf (ids d.params) e')
    return {
      outcome := match r.result with | .ok _ => .ok | .error m => .convert m
      rules := r.rules, obligations := os.length }

end OpSem.Checker
