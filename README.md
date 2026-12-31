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
definition of the language. Evaluation is by value, as in compiled code. Types evaluate to the value
`◾`. Typing plays no role in the semantics. A state is stuck if it is not final and has no step, and a
program is `Safe` if it never reaches a stuck state.

The machine for `Expr` runs *prepared* terms. The function `prep` turns the output of the elaborator into
a prepared term with the rewrites that the compiler pass `toLCNF` performs on its input: it unfolds
matchers, replaces proofs and types by `◾`, and gives each constructor and each `casesOn` all its
arguments. For example, `@Eq.rec α a C m b h` becomes `m`. `prep` infers types and is not verified, so
the theorems below say nothing about it. In a prepared term, the metavariable without a name stands
for `◾`.

Each language also has an interpreter `eval`, whose last argument is the fuel. Its outcome is
`timeout`, `stuck` or `ok v`. The outcome `timeout` says that the fuel was too low, not that the program
diverges. Two theorems connect the interpreter for `Expr` to its machine, and the same theorems hold for
LCNF:

```lean
theorem steps_iff : Steps (Step Δ) (.eval e ρ []) (.ret v []) ↔ ∃ n, eval Δ e ρ n = .ok v
theorem safe_iff : Safe (Step Δ) State.isFinal (.eval e ρ []) ↔ ∀ n, eval Δ e ρ n ≠ .stuck
```

`ToLCNF.Refines` states what a correct result of `toLCNF` is: the source program is safe, and if it
returns a value, then the compiled program returns a value that agrees with it. Every program refines
a diverging source program, and no program refines a stuck one. Two functions agree if they return
values that agree for arguments that agree. For example, `fun x => x` agrees with its LCNF code, but not
with a function that always returns `5`. `◾` agrees with a function that always returns `◾`. That `toLCNF` satisfies `Refines` is not proved.

## Files

- `OpSem/Expr` and `OpSem/LCNF/Pure` contain one language each. `Val.lean` defines values and
  environments, `Step.lean` the machine, `Eval.lean` the interpreter, and `Adequacy.lean` the two
  theorems.
- `OpSem/Relation`, `OpSem/Run.lean` and `OpSem/Runs.lean` contain the theory that both languages share.
- `OpSem/ToLCNF/Refines.lean` defines refinement.
- `OpSem/Frontend` implements `#opsem_eval`. It is not verified. `Prep.lean` applies the rewrites that
  `toLCNF` performs on its input.
- `OpSem/Examples` contains the tests. `Compiled.lean` compares both semantics with compiled code: it
  applies the functions of `Init` and `Std.Data` to sample arguments. Of 1,434 applications, 975 give
  the same value and 459 are stuck in both semantics. None gives a different value.

## Limits

A program is stuck when it reaches a function without a model. These are:

- `extern` functions, except the operations on `Nat` that `prims` in `OpSem/Frontend/Program.lean` lists.
  Most programs with `Int`, `Char`, `String`, `Array` or fixed-width integers are stuck for this reason.
- constants that `initialize` declares, `ST.Ref` and `IO`
- computed fields
- recursors of recursive types, which the compiler rejects as well
- `unsafeCast` between types with different constructors

Compiled code can return a value although the program is stuck or diverges in the semantics. The known
reasons are:

- The compiler deletes a computation whose result is not used, such as `spin 0` in `let _x := spin 0; 5`
  or in `(3, spin 0).1`. The parameters of a constructor are always unused.
- If a `casesOn` returns a function that is never called, compiled code does not run the chosen
  alternative. An example is `u8` in `Programs.lean`.
- `withPtrEq` compares pointers first.

In one known case, compiled code diverges although the program has a value. The compiler replaces
`fun {x} => f x` by `f`, so it evaluates `f` even if the function is never called. An example is
`ignoreImplicit` in `Programs.lean`.

The semantics evaluates recursors of all types without recursive occurrences, such as `Bool.rec`. The
compiler supports only some of them, such as `And.rec` and `Eq.rec`, and rejects the others.

## Build

`lake build` checks the proofs and runs the tests. The toolchain is a Lean nightly, and there are no
dependencies.
