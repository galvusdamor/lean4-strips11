# Černý's functional vs ours: reset threshold against directed diameter

Run: `python3 ro/cerny_reset_vs_diameter.py` (~1 s).

`C_n`: states `0..n−1`; letter `a`: `0 ↦ 1`, `m ↦ m` for `m > 0`; letter `b`: `m ↦ m+1 mod n`.
Reset threshold by BFS on the **subset** automaton from the full set to a singleton; directed
diameter by BFS from every state.

| n | (n−1)² | reset threshold | directed diameter | diametral pair |
|---|---|---|---|---|
| 2 | 1 | 1 | 1 | (0,1) |
| 3 | 4 | 4 | 2 | (0,2) |
| 4 | 9 | 9 | 3 | (0,3) |
| 5 | 16 | 16 | 4 | (0,4) |
| 6 | 25 | 25 | 5 | (0,5) |
| 7 | 36 | 36 | 6 | (0,6) |
| 8 | 49 | 49 | 7 | (0,7) |
| 9 | 64 | 64 | 8 | (0,8) |
| 10 | 81 | 81 | 9 | (0,9) |

**The family that ATTAINS Černý's conjectured bound has directed diameter exactly `n − 1`.**
So it is maximally non-extremal for a diameter question. The two conjectures are about
different functionals, and their extremal families are disjoint.

Two further facts, both easy and both decisive:

* For any `N`-state DFA the directed distance is trivially `≤ N − 1` (a shortest path visits
  distinct states). So a diameter conjecture stated in Černý's parameter `N` is vacuous. Our
  question is non-trivial only because our parameter is `log N`: we ask for `poly(log N)`.
* Černý's hardness lives entirely in the **∀-start** requirement (one word must work from every
  state). That is the same universal-vs-existential theme as `LITERATURE.md` L4's universal-run
  obstruction — it reinforces our obstacle rather than coinciding with our problem.
