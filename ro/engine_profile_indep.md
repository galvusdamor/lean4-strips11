# `engine_profile_indep.py` — independent recomputation of the engine's length and profile

Run: `python3 ro/engine_profile_indep.py` (n = 6..20, ~40 s, no dependencies).

**Why.** Addendum 295(2) asserts "at `n = 8` the class reaches **19** while `4n − 17 = 15`", and
addendum 290(3) asserts the shortest-plan profile maximum is `4n − 13` (`n` odd) / `4n − 17` (`n` even)
for `n = 6..19`. These two cannot both be right, because 19 is what `4n − 13` gives at `n = 8`.

**What the script does.** Reconstructs the engine family *from the tree's own definitions*
(`n = 5 + L`: hub `{0..4}` with the fixed 12 actions of `Strips11/EngCert11.lean`, then a track
`5..n−1` with two actions per cell). It then, for each `n`:

1. builds the full state graph on `2^n` states;
2. BFS from `0^n` to get the eccentricity, taking the goal to be the total assignment of the farthest
   state (the family's definition — so no goal is transcribed by hand, which is where the first draft
   went wrong);
3. DPs over the geodesic DAG for the exact **min and max** write count of every variable over all
   shortest plans.

**Validation built in.** The reconstruction is checked action-for-action against both in-tree
instances: `EngCert11` (n = 11, 24 actions) and `P2nRefute` (n = 7, 16 actions) — actions **and** goal
both match.

**Output (computation, not a theorem).**

* `ecc(0^n) = (n² + 11n − 50)/2` at every `n = 6..20` — matches `EngCert11.T_minLen = 96` (machine-checked)
  and the record's certified ladder.
* the profile is exactly `(n−4, 2n−7, 2n−7, n−4, 4n−13, n−5, n−6, …, 1)` at **every** `n = 6..20`,
  with **no parity split**;
* **`lo = hi` for every variable at every `n`**: the profile is the same in *every* shortest plan, so
  `max_v wcnt = 4n − 13` is forced, not merely attained, and `W(T) = 4n − 13` on this family;
* at `n = 8` the value is **19**, not 15.

So `4n − 17` is not a value of this quantity at even `n`. It is addendum 109's *causal depth*, which
addendum 236 (`HANDOFF.md`:13662) explicitly says not to conflate with `Justify.depth = 4n − 13`.
`Strips11/Rounds.lean`'s own docstring agrees with this script, not with the parity split: it records
`W = 4n − 13` at `n = 6` (11) and `n = 7` (15) and `W ∈ {18,19}` at `n = 8`.

**Not claimed.** `W` is a min over *all* solving plans, so "every shortest plan has max exactly
`4n − 13`" does not by itself give `W = 4n − 13`; the record's product BFS over all solving plans is
what closes that, and it is independent of this script.
