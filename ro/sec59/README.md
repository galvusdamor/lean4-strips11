# sec59: the generalised first/last property FL_c — scaling, traces, per-window witnesses

need(π) = max over same-value windows (w_k, w_{k+2}) of a variable x of the minimum rank of another
variable's write inside (rank 1 = first or last write of its variable).  FL_c(π) ⇔ need(π) ≤ c.
(Lean: `Strips11.FirstLast`, `wrank < c` ⇔ rank ≤ c.)

* `flc.py`  : need over the ~70 saved instances (ro/sec55/part1.json), 100 plans each: best plan ≤ 3 always.
* `flc2.py` : scaling: P_n (n ≤ 16) best 2–3, engine (n ≤ 14) best 2, two-goal family (n ≤ 14) 1.
* `deep.py` : engine n = 10, good plan (need 2) vs bad (need 7): the bad window is the hub oscillating
  4→1→4→2→4 with no track write in between.
* `trace.py`: the bad plan re-linearised within its dependency partial order (steps dependent iff they
  share a variable written by one of them) reaches need 2 — commutation alone repairs it.
* `trace2.py`: for 6 random shortest plans of every saved instance, the best re-linearisation of its
  trace has need ≤ 3 — **Trace-FL_3 holds on all data (∀ shortest plan ∃ re-linearisation)**.
* `perwin2.py`: per-window lemma PW_3: in every sampled shortest plan, each window (a, d) has a write t of
  another variable with rank ≤ 3 that is schedulable inside (not ≤ a, not ≥ d in the partial order).
  Worst 3 (15 instances), never more.

Structure: windows of x form a chain; a write t can serve exactly the contiguous interval of x-windows
concurrent with it; FL needs a single linearisation giving distinct witnesses to disjoint windows (a
Hall-type condition on intervals), simultaneously for all variables.  PW alone is not sufficient.

* `parity.py`: PARITY LEMMA check.  For a window (a,b,d) of x and C = steps neither <= a nor >= d in
  the dependency order, deleting C keeps the plan valid if every variable y != x has an even number of
  writes in C — so in a shortest plan some y != x is odd.  0 counter-instances (as the proof predicts).
  The odd-parity variables always have a write in C of rank <= 4 (4 on Cert8b, M7Cert, VCP9; else <= 3).
  Trace view: states after two nested downward-closed step sets I ⊊ J of a shortest plan differ
  (else J \ I is deletable); the window version requires a difference outside x.
* `fut.py`: causal-future version (D = steps after b and not after d in the dependency order): an
  odd-parity variable always exists there too (0 failures), and the regions D are pairwise disjoint for
  disjoint windows of x — but the witness rank inside D reaches 9 (worst over all instances).  So the
  low-rank witnesses of PW_3 / FL_3 are CONCURRENT steps, not causal consequences of the window: the
  rank bound has to come from scheduling freedom, not from the window's own causality.
* `rare.py`: rank-free variant (every window concurrent with a write of a rarely written variable) is
  FALSE: two-goal family has every concurrent write on variables written 8 times (n = 10).  The rank
  (first/last writes) is essential.
