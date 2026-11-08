# LEG 2, CLOSED ON PAPER: the state `0 1^(n-1)` is a cut of the `T n` dynamics

**Claim.** In `TwoGoalAll.T n` (`n >= 4`), every plan valid from `Suf 0 = 0^(n-1)1` and ending in a goal
state passes through `z = 0 1^(n-1)` (that is `x 0 = false`, `x i = true` for `i >= 1`), and the prefix
that reaches `z` has length `>= n - 2`.

**Verified by exact BFS for `n = 4..18`** (all states, full family action set):

| n | minLen(T n) | d(1^n,goal) | d(Suf0,z) | d(Suf0,goal) | d(Suf0,goal) with `z` banned | d(z,goal) |
|---|---|---|---|---|---|---|
| 6 | 21 | 15 | 4 | 10 | unreachable | 6 |
| 9 | 45 | 36 | 7 | 28 | unreachable | 21 |
| 12 | 78 | 66 | 10 | 55 | unreachable | 45 |
| 18 | 171 | 153 | 16 | 136 | unreachable | 120 |

i.e. `minLen(T n) = tri n`, `d(1^n,goal) = tri(n-1)`, `d(Suf0,z) = n-2`, `d(Suf0,goal) = tri(n-2)`,
`d(z,goal) = tri(n-3)`, and the four legs `n + (n-1) + (n-2) + tri(n-3) = tri n` are each exact.
Script: `.scratch/leg3.py` (repo root). The `z`-ban making the goal unreachable at EVERY length, not just
at the shortest, is what makes leg 2 a cut statement rather than a distance statement.

## The barrier

Everything lives in `n` variables `x 0 .. x (n-1)`, `n >= 4`. Write the *middle* for the block
`x 1, ..., x (n-2)`.

```
Sbar s  :=  s (x (n-1)) = true,  and the middle has no pattern "0 then 1 to its right":
            for all i k, 1 <= i <= k <= n-2,  s i = false  ->  s k = false
```

Equivalently the middle is `1^j 0^(n-2-j)` for a unique `j` (`j = 0`: all zeros; `j = n-2`: all ones).

* `Suf 0 = 0^(n-1)1` is in `Sbar` (`j = 0`).
* `z = 0 1^(n-1)` is in `Sbar` (`j = n-2`, `x 0 = false`).
* Every goal state is OUTSIDE `Sbar`: it has `x (k-1) = false` and `x k = true` with `1 <= k-1 < k <= n-2`
  (`k = n/2`, `n >= 4`), which is a `0` with a `1` to its right.

### The step lemma (the whole mathematical content)

> **If `s` is in `Sbar` and `s -> t` is a step of one of the family's six action forms, then `t` is in
> `Sbar`, unless `s = z`.**

Case analysis. Let the middle of `s` be `1^j 0^(n-2-j)`. An action writes ONE position `p` to one value.

* **`up i`** (`x i = 1 -> x (i+1) := 1`). `i = 0`: writes `x 1 := 1`, so `j' >= 1`, fine. `i >= 1`: the
  guard gives `i <= j`, so `p = i+1 <= j+1`; writing `1` at `p <= j+1` keeps the form (`j' = max j (i+1)`).
* **`jumpUp r`** (`x (n-r) = 1 -> x r := 1`, side condition `2r <= n-1`). If `r = 1`, `p = 1`, fine. If
  `r >= 2` then `n-r` is in the middle, so `n-r <= j`. Suppose the write exits: `r > j+1`. Then
  `r >= j+2` and `j >= n-r`, so `j >= n-r >= n-(n-1)/2 = (n+1)/2`, while `r <= (n-1)/2` gives
  `j <= r-2 <= (n-1)/2 - 2 < (n+1)/2`. Contradiction.
* **`dn i`** (`x i = 0 -> x (i-1) := 0`). `i = 0`: writes `x 0 := 0`, the middle is untouched. `i >= 1`:
  the guard `x i = 0` gives `i >= j+1`, so `p = i-1 >= j`; writing `0` at `p >= j` keeps the form
  (`j' = min j (i-1)`).
* **`jumpDn r`** (`x (r-1) = 0 -> x (n-2-r) := 0`, side condition `2r <= n-2`).
  * `r = 1`: guard `x 0 = 0`, writes `p = n-3`. This EXITS iff `n-3 <= j-1`, i.e. `j >= n-2`, i.e.
    `j = n-2` — the middle is all ones and, since `x 0 = false`, `s = z`. Otherwise no exit.
  * `r >= 2`: guard `x (r-1) = 0` with `r-1` in the middle gives `r-1 >= j+1`, i.e. `r >= j+2`. Then
    `2(j+2) <= 2r <= n-2` gives `j <= (n-6)/2`, and the written position is `p = n-2-r <= n-4-j`. It
    would exit only if `p <= j-1`, i.e. `j + r >= n-1`; but `j + r <= (n-6)/2 + (n-2)/2 = n-4 < n-1`.
    No exit.
* **`seedUp`** (`x 0 = 0 -> x 0 := 1`): the middle is untouched.
* **`seedDn`** (`x (n-2) = 1 -> x (n-2) := 0`): the guard forces `j = n-2` (middle all ones), and the
  write gives `j' = n-3`. Stays in `Sbar`.

So the unique exit from `Sbar` is `z`, by `jumpDn 1`. (This is also what the brute-force check reports:
over ALL `2(n-1)` states of `Sbar` and all family actions, for `n = 4..14`, zero violations.)

### From the step lemma to leg 2

1. **First exit.** By induction on a plan valid from `s` in `Sbar`: if the final state is outside `Sbar`,
   then some prefix of the plan reaches `z`. (At each step either the step lemma applies and the state
   stays in `Sbar`, or the current state is `z`.)
2. **`Suf 0` is in `Sbar`, no goal state is**, so every solving plan from `Suf 0` reaches `z`.
3. **The prefix that reaches `z` costs `>= n-2`.** At `Suf 0` the positions `1..n-2` are all `false`; at
   `z` they are all `true`; a step changes one position. So at least `n-2` steps of the prefix write
   distinct positions of `1..n-2`.

**Note on the action set.** The case analysis is for the six family forms (`up`, `dn`, `seedUp`,
`seedDn`, `jumpUp`, `jumpDn`), which is a SUPERSET of `(T n).acts`. So a proof for the family action set
implies leg 2 for `T n` (any plan valid in `T n` is valid in the superset). Two ways to formalise:

* (a) prove `a ∈ (T hn).acts -> isFam a = true` (needs membership lemmas for `upChain`, `dnChain`, the
  four rounds and `stages`; `TwoGoalAll.mem_roundA0_acts`/`TwoGoalTail.mem_tailPlan_acts` are the
  pattern), or
* (b) state everything for a task whose `acts` are the `isFam` filter of `Finset.univ`, and transport by
  `Task.Valid` monotonicity in the action set (`TwoGoalTail.valid_acts` is the pattern).

## What is NOT in this file

Leg 3: `d(z, goal) >= tri(n-3)`. `z = 0 1^(n-1)` has `x 0 = false`, `x (n-1) = true`; the remaining task
is the same two-goal shape on the middle block `x 1..x(n-2)` with the two boundary coordinates frozen, so
it is an `(n-2)`-instance and the statement is `tri(n-3) = tri((n-2)-1)`. This is the index shift the
record calls "leg 3, done" — it is NOT yet a theorem in the tree and it is a separate job (a projection
from plans of `T n` to plans of `T (n-2)` plus an induction). Closing legs 2 and 3 plus `suf_chain`
(leg 1) and the all-ones barrier gives `minLen(T n) = tri n` for all `n`.
