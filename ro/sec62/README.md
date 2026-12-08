# sec62: search for a two-level (4:1) gear; result: none found (ratio 2 only)

* `mx2.py`: MX solver (same semantics as sec61/mx.py) with DP over the BFS DAG: number of shortest runs and
  min/max moves per token over ALL shortest runs.  sgI check: 15 moves, 64 runs, z/w/v 4 moves forced.
* `hand.py`: upper level = copy of sgI (z',w',v', driver) with extra tooth states on z',w',v' (inserted
  mid-path, end-extensions, leaves) carrying the twins of the lower slots y1,y2,R1,R2 (all injective
  assignments, 5k+ instances, 2 processes).  Best: lower z makes 2 moves (1 traversal); no doubling.
* `search.py`: hill-climbing over random upper gadgets (driver path of 3-6 states + 1-3 random-digraph
  helper tokens of 2-5 states, random twin matching incl. lower free slots; RELAY=1 uses lower slots
  Q1,Q2 of split relays u1,u2 plus R1,R2).  ~100k instances total.  Best lower z moves = 4
  (one level of 2:1), helpers never move; never 8.
* `best_ratio2.json`: smallest ratio-2 instance found: 14 moves, 16 shortest runs, z/w/v 4 moves in every run,
  driver (3 states, 2 moves) twinned d0~R1, d1~y1, d2~R2.

## Coordinator test (mine.py, 2026-11-23)
The derived two-exposure design: upper = sgI copy with w1 on the DIRECTED lap P'1 → D1 → x1 → D2 → P'1,
D_j twinned with the lower relay rests Q_j (u_j: Q_j ↔ Y_j), holder evictor twins enumerated over upper
states.  Every variant: w1 makes ONE lap (4 moves), the upper pair z1 one traversal (2 moves), the lower
pair z0 one traversal — the upper gear breaks.  Mechanism: the doubled token cannot both be held at its
own level's pins (what forces its two traversals) and move through the lower teeth (what drives the
level below).  Consistent with all searches: no 2-level gear in MX at these sizes.
