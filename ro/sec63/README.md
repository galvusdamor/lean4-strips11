# sec63: can a binary gadget emulate a reverse-demanded 3-state rotor? (Domshlak-Dinitz gear)

Files: `dom3.py` (domain-3 chain BFS, `dom3_out.txt`), `bfs.c`/`libbfs.so` (bitset BFS, ctypes), `tmpl.py` (template chains of
binary gadgets; level 0 reads a constant var T=1 as "previous level"), `hand.py` (hand encodings, `hand_out.txt`,
`hand_results.json`), `inspect_plan.py` (+`inspect_out.txt`), `anneal.py`/`anneal2.py` (template annealing; logs `an*_m*.txt`,
best templates `best*_m*_s*.json`, each with its L(k) list).

## 1. Domain-3 sanity (confirmed)
C^3_k = v_0..v_k, each 3-valued; v_0 free a->b->c->a; v_i's moves a->b, b->c, c->a need v_{i-1} = a, c, b (reverse order).
Shortest plan, k=1..8 (init top=b, goal top=a; v_k needs 2 moves, previous levels all start at a):
`6, 12, 22, 40, 74, 140, 270, 528` (ratio -> 2; exactly m_{i-1} = 2 m_i - 2 moves per level). Other start/goal: 5,9,15,25,43,77,143,273.
(Goal that needs only 2 top moves from all-a gives linear 2k+2: the demand sequence must be long enough, 3+ top moves, to bite.)

## 2. Binary encodings (L(k) = shortest plan, k = 1.. levels; init per-level template, goal = one literal on top level)
All hand variants over every (init state, goal state) pair, k=1..4 (ring k up to 6):
* one-hot x_a,x_b,x_c + 3 handshake vars (hab:=1 pre prev=gate; x_t:=1 pre hab; x_s:=0 pre x_t; hab:=0 pre x_s=0): L = 2,4,6,8 or constant 2. LINEAR.
* one-hot, own-state arms the helper, prev gates the set: 1,2,3,4. LINEAR.
* one-hot direct (x_t:=1 pre prev gate; x_s:=0 pre x_t): 1,2,3,4. LINEAR. Reset gated by prev: constant 1-2.
* ring of 3 or 6 variables (token = position), free / prev-gated set / prev-gated reset: all constant or 1..k (k to 6). LINEAR.
* Gray 2-bit+lock: the single-literal readability forces decoder variables (a state "00" is not one literal), so it reduces to the one-hot
  case with copies; not separately promising (a single attempt in hand.py is a stub, unused).
Simulated annealing over templates (copied to every level; <=12-16 actions, vars m/level, free init + goal; exact BFS),
objective L(4)/L(3)+L(3)/L(2) or L(5)/L(4)+L(4)/L(3) (L(3)>=3):
* m=3: best L(k) = 1,2,4,6,8,10,12 (k<=7);  and 2,4,3,5,7,6,8 (two seeds)
* m=4: 1,6,3,8,5,10 ;  2,5,3,6,9,7   (k<=6; n<=25)
* m=5: 1,8,3,10 (k<=4)
Every optimum is linear (+1 or +2 per level, plus even/odd transients from the special level 0). Best L(k+1)/L(k) at k>=4: <= 1.4
(approaching 1); never a sustained ratio >=2. About 6 runs, ~10^5 template evaluations each; negative result, not a proof.

## 3. Mechanism check and why encodings fail
`inspect_out.txt`: one-hot/handshake, init a, goal x_c, k=2: unique shortest plan of length 4: `T->hbc:=1; hbc->xc:=1; L0.xc->L1.hbc:=1; L1.hbc->L1.xc:=1`.
Level 0 never visits b and each level does 2 actions, i.e. a state is reached WITHOUT passing through the intermediate state.

Precise reason (heuristic argument, supported by all runs, not formalised):
1. A rotor move s->t must be enabled by (own state = s) AND (previous level = gate(s)); one precondition checks only one.
2. Checking only the previous level (direct): the set x_t:=1 does not check x_s, so any literal needed (goal or next-level demand)
   is set directly from one visit of the prev level to its gate state: no sequence of intermediate states is enforced. Positive demands
   on DISTINCT variables never conflict, because binary variables have no exclusion: x_a and x_c can both be 1.
3. Checking own state first and prev second via a helper h (arm h by prev, fire by h): h is a stale memory bit. All three helpers can
   be armed during ONE lap of the previous level (it passes a, c, b once), then the own level does its whole lap with no further
   prev movement: gain 1:1. Clearing h is possible only by an action conditioned on own state, and every action is voluntary,
   so a clear is never forced; only a NEGATIVE demand (literal w=0) forces a rewrite, and a negative demand lives on a single
   binary variable, which alternates 0/1 with cost 1 write per demand (the 2-cycle, same as the binary chain bound).
4. Ring (token) encodings: the move y_p -> y_{p+1} is naturally own-gated (pre y_p), leaving no precondition for the prev gate;
   moving the gate to the set action drops the own check (then two tokens, shortcuts, as in 2), moving it to the reset leaves the set free.
In the domain-3 chain exclusion is automatic (a variable has one value, so reaching c from a FORCES a pass through b and each
demand costs 2 moves of the predecessor). The binary emulation needs that exclusion enforced by a single-literal condition; the
lemma suggested: "forced re-writing of a readable literal only arises from negative demands on single variables, so each demand costs
the demanded variable at most 1 write, and gain <= 1 per level (additive/polynomial growth)".

Caveats: template annealing with fixed gadget size (m<=5, <=16 actions) and k<=7; level 0 uses constant-true driver; goals are single
literals and init per-level uniform. Larger gadgets (m>=6) not searched. No claim of impossibility beyond this evidence.
