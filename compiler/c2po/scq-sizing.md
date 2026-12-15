# SCQ sizing in C2PO

R2U2 can produce several verdict records for one formula during a single input
timestep. If a child overwrites a record while its parent is still using it, the
monitor can report the wrong verdict. C2PO now accounts for these writes when
sizing future-time shared connection queues (SCQs). This replaces the manual
`--scq-constant` option. Past-time queues use the published delay calculation.

## Sizing rule

```text
SCQ(c) = max(max{ s.wpd | s is a sibling of c } - c.bpd, 0) + x(c) + 1
```

The first term reserves slots for the difference between the siblings’ worst-case
propagation delay and the child’s best-case delay. The final 1 holds the first
record. To calculate **x(c)**, count the additional records the child can write
while a parent may still need that first record, subtract the slots already
reserved by the first term, and take the larger of the result and zero.

An AND parent can consume a false record immediately. It may need to read a
true record again while it works through the sibling’s verdicts. OR reverses
these roles. C2PO therefore computes two bounds for each child, one for a
burst starting with true and one for a burst starting with false. Each counts
subsequent changes of truth during one input timestep.

| Child | Bound on additional records |
|---|---|
| Atom or constant | Zero |
| Negation | Exchange the operand’s true and false bounds |
| Eventually `F[a,b] p` | Use the two expressions below |
| Globally `G[a,b] p` | Exchange the two Eventually bounds |
| Other Boolean operators, Until, Release | Use the node’s `wpd - bpd` for either truth |

For Eventually, let `D = p.wpd - p.bpd` and `W = b - a`. A true-to-false
change requires at least `W + 1` child timestamps of separation. A false-to-true
change requires at least one. Each pair therefore needs at least `W + 2`.

```text
Starting true:  floor(D / (W+2)) + floor((D+1) / (W+2))
Starting false: floor(D / (W+2)) + floor((D+W+1) / (W+2))
```

Cap each result by the larger of the operand’s two bounds. AND selects the
true bound and OR selects the false bound. For the right operand, Until
selects false and Release selects true. Their left operands and both operands of
equivalence use the larger bound. Unary consumers consume each record in one
visit. If a child has several parents, take the largest bound any parent selects.

## Regression example

```text
F[0,10] (a0 && F[0,5] (a1 && F[0,5] (a2 && F[0,5] a3)))
```

Only the queue feeding the outer AND (`q8`) grows. Its child delay span is 10,
its interval width is 5, and AND selects the true bound. The published delay
term supplies zero extra slots, so **x(q8) = floor(10/7) + floor(11/7) = 2**.
That takes q8 from one slot to three and the formula from 42 slots to 44.

| Trace | q8 = 1 | q8 = 2 | q8 = 3 |
|---|---|---|---|
| `ft_scq_nested_eventually` | **Fail** | Pass | Pass |
| `ft_scq_three_runs` | Pass | **Fail** | Pass |

On the second trace, q8 writes true through 7, false through 8, then true
through 14 at input timestep 17. With two slots, the third write lands under
the parent’s read pointer. The parent skips the false record for time 8,
and the root incorrectly reports true at times 6–8. With one slot, the
parent sees false through 8 earlier. That happens to give the correct AND
result because `a0` is false at 6 and 7. Three slots preserve all three records.

A separate check exercised `a0 || G[0,5](a1 || G[0,5](a2 || G[0,5] a3))`
on the same two traces with the inputs inverted. The one-slot queue failed
at time 9 on the first trace. The two-slot queue failed at time 8 on the
second. Three slots passed both.

## Verification and scope

All 27 suite fixtures pass. The nested-eventually formula is the only one whose
allocation grows. Its two traces also rule out every allocation that adds zero
or one slot to the published sizes. For arbitrary formulas, an all-trace proof
still needs to account for records retained from an earlier timestep and
whether those records occupy slots already counted by the sibling-delay term.

```sh
python3 test/r2u2test.py all
python3 test/scq_aggregate_bound_check.py
```

<details>
<summary>Per-fixture allocation and verdict comparison</summary>

| Test | Legacy slots | Aggregate slots | Changed queues | Legacy verdicts | Aggregate verdicts |
| --- | ---: | ---: | --- | --- | --- |
| cav/agc | 8 | 8 | — | PASS | PASS |
| cav/cav | 58 | 58 | — | PASS | PASS |
| cav/set_agg | 15 | 15 | — | PASS | PASS |
| cav/sets | 6 | 6 | — | PASS | PASS |
| cav/simple | 13 | 13 | — | PASS | PASS |
| cav/struct | 4 | 4 | — | PASS | PASS |
| cav/enum | 8 | 8 | — | PASS | PASS |
| ft_subset/ft_subset | 95 | 95 | — | PASS | PASS |
| ft_subset/ft_scq_nested_eventually | 42 | 44 | q8: 1 → 3 | FAIL | PASS |
| ft_subset/ft_scq_three_runs | 42 | 44 | q8: 1 → 3 (2 slots fail) | PASS | PASS |
| long_trace/FT | 10 | 10 | — | PASS | PASS |
| long_trace/PT | 23 | 23 | — | PASS | PASS |
| regression/booleanizer_operators | 28 | 28 | — | PASS | PASS |
| regression/0006 | 3 | 3 | — | PASS | PASS |
| regression/0010 | 4 | 4 | — | PASS | PASS |
| regression/0015 | 5 | 5 | — | PASS | PASS |
| regression/0031 | 3 | 3 | — | PASS | PASS |
| regression/0034 | 15 | 15 | — | PASS | PASS |
| regression/0037 | 8 | 8 | — | PASS | PASS |
| regression/0038 | 4 | 4 | — | PASS | PASS |
| regression/0039 | 3 | 3 | — | PASS | PASS |
| regression/0040 | 17 | 17 | — | PASS | PASS |
| regression/0041 | 5 | 5 | — | PASS | PASS |
| regression/0042 | 4 | 4 | — | PASS | PASS |
| regression/0043 | 5 | 5 | — | PASS | PASS |
| regression/timestamp | 4 | 4 | — | PASS | PASS |
| regression/event | 6 | 6 | — | PASS | PASS |

</details>
