# Exact write profiles, and whether the engine is locally optimal for the profile

`profile_exact.py` — exact min **and** max write count of every variable over **all** shortest
plans of a task given as an action list. Convention: `init = 0^n`, goal = the total assignment of the
**farthest** state (what the extremal families use). Sweeps the geodesic DAG of a reverse BFS.

`profile_hillclimb.py` / `profile_hillclimb_restarts.py` — hill-climb on `max_v wcnt` with an
**exhaustive single-action neighbourhood** (replace one action by any of the `4n(n−1)`, add one, drop
one), seeded from the engine family at `n = 7, 8`, then from random action sets.

## Results (computation, not theorems)

1. **`Strips11.Cert8b`** — the tree's longest `n = 8` task, `minLen = 59` (reproduced exactly) — has
   profile `(3, 10, 8, 6, 9, 10, 7, 6)`, sum 59, **max 10**, and `lo = hi` on every variable. So the
   length-maximal task at `n = 8` has a **perfectly balanced** profile: `10 ≪ 4n = 32`.
   **The length maximum and the profile maximum live at different tasks.** At `n = 8`: profile max 19
   (engine, `minLen` 51) vs length max 59 (balanced, profile 10).

2. **The engine is a LOCAL OPTIMUM for the profile.** Seeded with the engine at `n = 7` (`minLen` 38,
   `max_v wcnt` 15) and `n = 8` (51, 19), **no single-action perturbation increases `max_v wcnt`** —
   all ~2.9k (`n = 7`) and ~4.3k (`n = 8`) neighbours were scored exactly, including every
   add-one and drop-one. Nobody had checked this: every recorded profile ratio came from *inspecting*
   length-extremal families, never from optimising the profile.

3. **Random restarts do not get near it** (best `max_v wcnt` 3–4 at `n = 7` over 6 restarts): extremal
   *profile* tasks are isolated, which is why the record only ever had constructed families.

## What this does NOT show
Local optimality is not global optimality: 2-action and structural moves are not searched. This is
evidence for `max_v wcnt ≤ 4n`, not a proof of it, and it says nothing about `PolyPlans`.

## Why the conjecture is fragile (the arithmetic, restated)
`max_v wcnt / (4n) = (4n − 13)/(4n) → 1` from below on the engine, so the conjecture has **no slack**
above the only extremal family: a gadget forcing **more than four writes of one variable per available
coordinate** refutes it. And by the pair bound `2·max_v wcnt ≤ minLen + 1` together with
`M3Rep.profile_four_n_of_minLen`, a refutation needs `minLen > 8n − 1` *and* concentration `> 4n`.

## `pn_profile.py` — `P_n` is the literature's `P_n`, and its profile is maximally spread

`P_n` in `Strips11.PnAll` is **exactly** the paper's `P_n` (arXiv:2602.08708):
`aOP i b` = `(i,b) → (i+1,b)` for `i : Fin (n−1)` (the `2(n−1)` chain actions), `wAct` = the twist
`(n−1,!b) → 0 := b`, `kAct` = the chord `(2,false) → 0 := true` — **`2n+1` actions, matching the
paper's `a0..a12` at `n = 6` action for action.** So the record's `P_n` values are comparable with the
literature's "plans quadratic in the solution length".

Independently computed (init `0^n`, goal `glP n`):

| n | minLen | record | profile max | record `W` |
|---|--------|--------|-------------|-----------|
| 6 | 30 | 30 | 7 | 7 |
| 7 | 35 | 35 | 7 | 7 |
| 8 | 49 | 49 | 9 | 9 |
| 9 | 56 | 56 | 9 | 9 |
| 10 | 72 | 72 | 11 | 11 |
| 11 | 81 | 81 | 11 | 11 |
| 12 | 99 | 99 | 13 | 13 |

All seven `minLen` values reproduced (the tree certifies only `n = 8, 9, 10`, so `n = 6, 11, 12` are new
though still computation), and `W = n+1` (even) / `n` (odd) confirmed. The profile is **strictly
decreasing**: `[n+1, n, n−1, n−1, …]`, e.g. at `n = 12` it is `[13,12,11,11,10,9,8,7,6,5,4,3]` — `P_n`
spreads its length as evenly as a chain allows.

**Calibration this gives.** Three quadratic families, three very different profiles:

| family | minLen | `max_v wcnt` |
|--------|--------|--------------|
| `P_n` | `(n²+5n)/2 − O(1)` | `n+1` / `n` |
| `T n` | `n(n+1)/2` | `≈ n` (balanced) |
| `Cert8b` at `n = 8` | 59 | 10 |
| engine | `(n²+11n−50)/2` | **`4n − 13`** |

So length and profile are genuinely independent objectives, and the engine is the **unique** concentrator
among the known families. That is why 4 is the constant worth proving and why the conjecture has no slack.
