# Formula Equivalence Checking

C2PO supports equivalence checking between formulas using SMT via the `check_equiv` command. This is
primarily used with `.equiv` input files parsed with `parse_equiv` in REPL/script mode.

`check_equiv` checks formulas **pairwise in order**: `(f0,f1)`, `(f1,f2)`, `(f2,f3)`, etc.
If there are fewer than two formulas, it prints a warning and no result. Otherwise, it prints one
summary result:

- `equiv`: all checked adjacent pairs are equivalent
- `not-equiv`: at least one checked pair is not equivalent
- `unknown`: no pair was proven non-equivalent, but at least one check was inconclusive (e.g., timeout)

## `.equiv` File Format (Brief)

A `.equiv` file contains:

- zero or more optional constraint lines starting with `c:`
- zero or more optional assumption lines starting with `a:`
- one MLTL formula per line

Supported temporal operators are `G`, `F`, `U`, and `R`.  
Atomic signal names are `a0`, `a1`, ... and boolean proposition variables are `p0`, `p1`, ...

Minimal example:

    c: b0 >= 0
    c: b1 >= b0
    G[0,b0] a0
    !F[0,b0] !a0
    (a0 U[0,b1] a1)

Example with an assumption (`equiv` with the `a:` line, `not-equiv` without it):

    a: G[0,5] (a0 -> a1)
    G[0,5] (a0 & a1)
    G[0,5] a0

Notes:

- Only the `quantified` encoding supports constraints, assumptions, and temporal operators in `.equiv` files. `bitvector` and
  `unrolled` report an error, since every interval in a `.equiv` file is treated as symbolic.
- Constraints (`c:`) are arithmetic relations over interval bounds. Assumptions (`a:`) are MLTL
  formulas over atomics and propositions. They may appear in any order, but must all come before the
  first formula.
- Formulas are compared only on traces that satisfy every assumption at time 0. To assume something
  at every time step, wrap it in `G` (e.g., `a: G[0,M] (a0 -> a1)`).
- If the assumptions and constraints contradict each other, every pair is trivially `equiv`.
- `M` is treated like any other symbolic bound, so formulas can look past time `M`. Use an assumption
  to state what holds there (e.g., `a: G[M+1,M+1] (! a0)`).
- `b0`, `b1`, ... are symbolic interval bounds.
- `M` is available as mission time in constraints.
- End each formula with a newline (the parser expects line-based formulas).

## Running Equivalence Checks

Script-mode example, assuming the minimal example above is written to demo.equiv (`run_equiv.cmd`):

    parse_equiv demo.equiv
    type_check
    desugar
    check_equiv quantified --smt-max-time 5 --smt-max-memory 0

Run it with:

    python3 c2po.py --script run_equiv.cmd

You can also emit the SMT encodings used for equivalence by appending the following to `run_equiv.cmd`:

    write_equiv_smt_encoding out/equiv_smt quantified
