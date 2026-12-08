# The record has TWO "engine" presentations. This computes the discriminator.

`engtask_W.py` — faithful reconstruction of `Strips11.M10Engine.engTask L` from `hubList`, `emitP`,
`emitM`, `trackActs`, `hubGoal`, `trackGoal = patB L i`, plus the exact `minLen` (BFS) and
`W = min over ALL solving plans of (writes of hub cell 4)` by a (state, capped-count) reachability
search. Also `wall.py` computes `W` for the *certified* engine (farthest-state goal).

**The difference.** `engTask`'s track goal is `patB L i = ((L − i) % 2 = 1)`. The certified engines
(`EngCert9..13`, `Rec6`, `P2nRefute`) use the total assignment of the **farthest state**, whose track
goal is `i % 2 = 1`. Those agree when `L` is even and are **complementary** when `L` is odd.

| | `engTask L` (EngineFamily) | certified engine, `n = 5+L` |
|---|---|---|
| `minLen` | `blen L` = 16, 38, 41, 65, 70, 96 at `L=1..6` | `(n²+11n−50)/2` = 26, 38, 51, 65, 80, 96 at `n=6..11` |
| `max_v wcnt` / `W` | `7+8⌊L/2⌋` = **7, 15, 15, 23, 23, 31** | **`4n−13` at every `n`** = 11, 15, 19, 23, 27, 31 |

They coincide at **odd `n` only** (`L` even): both give 38/15 at `n = 7`, 65/23 at `n = 9`, 96/31 at
`n = 11`.

**Machine-checked discriminator:** `Strips11.EngCert10.T_minLen : minLen T = 80` at `n = 10`, while
`blen 5 = 70`. The certified family and `engTask` are therefore *different tasks*, and neither formula
may be quoted as "the engine" without saying which.

**Consequences for the record.** Addendum 139's table `7, 15, 23, 31 = 4n−17` at `n = 6,8,10,12` is
correct **for `engTask`**. Addendum 294's `4n−13` at every `n` is correct **for the certified engine**.
Addendum 290 conflated them by attaching `engTask`'s split to the certified engine's shortest-plan
profile, and addendum 299 (mine) correctly refuted the attribution but wrongly called the formula itself
an arithmetic error. Both laws are true; the parity split is `engTask`'s.
