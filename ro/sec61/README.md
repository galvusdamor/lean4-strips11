# sec61: exact MX solver and a hand-built two-level gear attempt

* `mx.py`: exact BFS MX solver (tokens on own digraphs; may not enter a state whose twin is occupied).
* `sg.py`: reproduces the certified gear `MXGear.sgI` (15 moves; pair z, w make 2 traversals: 4 moves each).
* `stack2.py`: two-level composition — level 1 = sgI, level 0's tooth token replaced by level 1's pair
  token z1 with an extended path carrying level 0's teeth (twin assignments enumerated).  Best: 11 moves,
  level-0 pair 1 traversal, level-1 pair idle.  The one-twin-per-state constraint forces extra states on
  z1's path, which breaks both gears; no doubling.  (The general obstruction analysis is in HANDOFF §50.)
