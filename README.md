# lean-opsem

An operational semantics for `Lean.Expr`, the core language of Lean, as the compiler evaluates it.

The command `#opsem_eval` evaluates a term with this semantics.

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

The definition of the language is a CEK machine, given as an inductive relation `Step` on states.
Evaluation is by value, as in compiled code. Types evaluate to the value `◾`, and `#opsem_eval` replaces
proofs by `◾` before the evaluation. Typing plays no role in the semantics. A state is stuck if it is not final and has no step, and a program is
`Safe` if it never reaches a stuck state.

The interpreter `eval` has the fuel as its last argument. Its outcome is `timeout`, `stuck` or
`ok v`. Two theorems connect the interpreter to the machine:

```lean
theorem steps_iff : Steps (Step Δ) (.eval e ρ []) (.ret v []) ↔ ∃ n, eval Δ e ρ n = .ok v
theorem safe_iff : Safe (Step Δ) State.isFinal (.eval e ρ []) ↔ ∀ n, eval Δ e ρ n ≠ .stuck
```

## Files

- `OpSem/Expr` contains the language. `Val.lean` defines values and environments, `Step.lean` the
  machine, `Eval.lean` the interpreter, and `Adequacy.lean` the two theorems.
- `OpSem/Relation`, `OpSem/Run.lean` and `OpSem/Runs.lean` contain the theory of transition systems and
  outcomes that `Adequacy.lean` uses.
- `OpSem/Frontend` implements `#opsem_eval`. It is not verified. `Prep.lean` applies the rewrites that
  the compiler pass `toLCNF` performs on its input, such as the unfolding of matchers and the erasure
  of proofs.
- `OpSem/Examples` contains the tests.

## Limits

An `extern` function without a model is stuck. `prims` in `OpSem/Frontend/Program.lean` lists the
models. There is no model of `ST.Ref` or `IO`.

## Build

`lake build` checks the proofs and runs the tests. The toolchain is a Lean nightly, and there are no
dependencies.
