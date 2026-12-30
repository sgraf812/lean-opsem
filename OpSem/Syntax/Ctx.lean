import Lean.Expr
open Lean

namespace OpSem

inductive Frame where
  | appL (a : Expr)
  | appR (f : Expr)
  | letE (n : Name) (t : Expr) (b : Expr) (nd : Bool)
  | proj (S : Name) (i : Nat)
  | mdata (m : MData)

def Frame.plug : Frame → Expr → Expr
  | .appL a, e => .app e a
  | .appR f, e => .app f e
  | .letE n t b nd, e => .letE n t e b nd
  | .proj S i, e => .proj S i e
  | .mdata m, e => .mdata m e

abbrev Ctx := List Frame

def Ctx.plug (K : Ctx) (e : Expr) : Expr := K.foldl (fun e F => F.plug e) e

theorem Ctx.plug_append (K K' : Ctx) (e : Expr) :
    Ctx.plug (K ++ K') e = Ctx.plug K' (Ctx.plug K e) := List.foldl_append ..

end OpSem
