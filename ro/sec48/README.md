# §48 experiments: worst-case plan length (max over ALL goals), exact TG BFS

`tgecc.c` computes, for a fixed task (action set + start state), the exact token-game distance from
the set of all `P0 <= sI` to **every** configuration, and reports the maximum by token count and
overall.  That overall maximum is the length of the worst-case shortest plan over all goals of the
task (Theorem A: plan length = TG run length).

* `eccfam.py` — the vernier carousel (two rings of length L and L+1 sharing one variable) at
  `n = L+1`, for several token counts, max over all goals:

      n=5:12  6:23  7:30  8:40  9:49  10:61  11:72  12:86      (~1.5 n^2, not cubic)

  The pure-move (no-cloning) version of the same instance is cubic, so cloning collapses the only
  known cubic mechanism all the way to quadratic, even when the goal is chosen adversarially.
* `vern_growth.py` — the same instances with the goal size fixed (`c = n-1, n-2, n-3`): the STRIPS
  and pure-move lengths side by side (e.g. `L=11, k=5`: STRIPS 63 vs pure-move 391).  Goals with a
  single hole are often unreachable (parity), matching the 15-puzzle phenomenon.
* `tgeccanneal.c` — anneals over instances (action set + start state) to maximise the same
  worst-case number; at `n <= 8` it reaches 24, 31, 37, 44 (short runs, weak search) i.e. about
  `n^2`, not more.  The search is too weak to be evidence beyond `n = 8`.
