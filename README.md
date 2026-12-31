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
#opsem_eval unknown 3       -- stuck; the program mentions constants without a model: unknown
```

## Semantics

The definition of the language is a CEK machine, given as an inductive relation `Step` on states.
Evaluation is by value, as in compiled code. Types evaluate to the value `◾`. Typing plays no role in the semantics.
A state is stuck if it is not final and has no step, and a program is `Safe` if it never reaches a
stuck state.

The machine runs *prepared* terms. The function `prep` turns the output of the elaborator into a
prepared term with the rewrites that the compiler pass `toLCNF` performs on its input: it unfolds
matchers, replaces proofs and types by `◾`, and gives each constructor and each `casesOn` all its
arguments. For example, `@Eq.rec α a C m b h` becomes `m`. `prep` infers types and is not verified, so
the theorems below say nothing about it. In a prepared term, the metavariable without a name stands
for `◾`.

The interpreter `eval` has the fuel as its last argument. Its outcome is `timeout`, `stuck` or
`ok v`. The fuel limits the depth of the evaluation, not the number of steps. A program diverges iff
its outcome is `timeout` for every fuel. Two theorems connect the interpreter to the machine:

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
  the compiler pass `toLCNF` performs on its input.
- `OpSem/Examples` contains the tests. `Compiled.lean` compares the semantics with compiled code. It
  applies the functions of `Init` and `Std.Data` to sample arguments and keeps each expression whose
  compiled value it can read back. Of these 1,434 expressions, 980 give the same value and 454 are
  stuck. None gives a different value.

## Limits

A program is stuck when it reaches a function without a model. `#opsem_eval` then prints the
first such functions that the program mentions, even if the program does not call them. These are:

- `extern` functions, except those that `prims` in `OpSem/Frontend/Program.lean` lists, mostly on `Nat`.
  Most programs with `Int`, `Char`, `String`, `Array` or fixed-width integers are stuck for this reason.
- constants that `initialize` declares, `ST.Ref` and `IO`
- recursive computed fields
- recursors of recursive types and of mutual types. The compiler accepts only those with a `@[csimp]`
  lemma, such as `Nat.rec`, or an `@[implemented_by]` attribute, and these have a model.
- axioms, such as `Classical.choice`
- `unsafeCast` between types with different constructors

Compiled code can return a value although the program is stuck or diverges in the semantics. The known
reasons are:

- The compiler deletes a computation whose result is not used, such as `spin 0` in `let _x := spin 0; 5`
  or in `(3, spin 0).1`. The parameters of a constructor are always unused.
- The compiler moves a computation into the only alternative that uses it, such as `spin n` in
  `let x := spin n; if b then x + x else 3`.
- If a `casesOn` returns a function that is never called, compiled code does not run the chosen
  alternative. An example is `u8` in `Programs.lean`.
- `withPtrEq` compares pointers first.

Compiled code can diverge although the program has a value. The known reasons are:

- The compiler replaces `fun {x} => f x` by `f`, so it evaluates `f` even if the function is never
  called. An example is `ignoreImplicit` in `Programs.lean`.
- The compiler can evaluate an instance before the alternative that uses it. An example is `lateInst` in
  `Programs.lean`.
- A constructor of a type with a `@[computed_field]` evaluates that field. The semantics evaluates the
  field when it is selected. An example is `lateField` in `Programs.lean`.
- If a `casesOn` or `Eq.rec` with a `@[macro_inline]` function as alternative has an extra argument,
  the compiler evaluates this argument first. An example is `delayed` in `Programs.lean`.
- A native executable evaluates constants such as `def d := spin 0` when it starts, even if the program
  does not use them. `#eval` does not.

The semantics treats all code as compiled in the current environment. If a function was compiled before
a `@[csimp]` lemma or an `@[implemented_by]` attribute for one of its callees was added, then the
compiled function does not use the replacement, but the semantics does. An example is `callsBefore` in
`Programs.lean`.

The semantics evaluates the recursors of types that are neither recursive nor mutual, such as
`Bool.rec`. The compiler supports only some of them, such as `And.rec` and `Eq.rec`, and rejects the
others.

`set_option opsem.fuel n` changes the fuel of `#opsem_eval`, which is 10,000 by default. A large fuel can
overflow the stack of Lean. A file that starts with `module` cannot import the package.

## Build

`lake build` checks the proofs and runs the tests. The toolchain is a Lean nightly, and there are no
dependencies.
