# lean-opsem

Operational semantics for two languages of the Lean compiler: the core language `Lean.Expr`, and pure
LCNF, the output of the first compiler pass `toLCNF`. The goal is a proof that `toLCNF` is correct.
That proof does not exist yet.

The command `#opsem_eval` compiles a term with `toLCNF` and evaluates the term and its compiled code,
each with the semantics of its language. It prints one outcome if both agree.

```lean
import OpSem

def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
#opsem_eval fib 10          -- 55

partial def spin (n : Nat) : Nat := spin (n + 1)
#opsem_eval spin 0          -- timeout

@[extern "c_function"] opaque unknown : Nat → Nat
#opsem_eval unknown 3       -- stuck
```

## Semantics

Each language has a CEK machine, given as an inductive relation `Step` on states. The machine is the
definition of the language. A state is stuck if it is not final and has no step, and a program is
`Safe` if it never reaches a stuck state. Types and proofs are erased to the value `◾`, and typing
plays no role in the semantics.

Each language also has an interpreter `eval`, whose last argument is the fuel. Its outcome is
`timeout`, `stuck` or `ok v`. Two theorems connect the interpreter for `Expr` to its machine, and the
same theorems hold for LCNF:

```lean
theorem steps_iff : Steps (Step Δ) (.eval e ρ []) (.ret v []) ↔ ∃ n, eval Δ e ρ n = .ok v
theorem safe_iff : Safe (Step Δ) State.isFinal (.eval e ρ []) ↔ ∀ n, eval Δ e ρ n ≠ .stuck
```

`ToLCNF.Refines` states what a correct result of `toLCNF` is: the source program is safe, and if it
returns a value, then the compiled program returns a value with the same data. Every program refines
a diverging source program, and no program refines a stuck one.

## Files

- `OpSem/Expr` and `OpSem/LCNF/Pure` contain one language each. `Val.lean` defines values and
  environments, `Step.lean` the machine, `Eval.lean` the interpreter, and `Adequacy.lean` the two
  theorems.
- `OpSem/Relation`, `OpSem/Run.lean` and `OpSem/Runs.lean` contain the theory that both languages share.
- `OpSem/ToLCNF/Refines.lean` defines refinement.
- `OpSem/Frontend` implements `#opsem_eval`. It is not verified. `Prep.lean` applies the rewrites that
  `toLCNF` performs on its input, such as the unfolding of matchers and the erasure of proofs.
- `OpSem/Examples` contains the tests.

## Limits

An `extern` function without a model is stuck. `prims` in `OpSem/Frontend/Program.lean` lists the
models. There is no model of `ST.Ref` or `IO`.

## Build

`lake build` checks the proofs and runs the tests. The toolchain is a Lean nightly, and there are no
dependencies.
