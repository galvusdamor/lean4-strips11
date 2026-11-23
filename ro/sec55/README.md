# sec55: PA* estimates on all stored instances + adversarial search

PA*(T) estimate = min over {R52 plan, R2 plan, 200 random shortest plans} of max_{z,w,v} g(z,w,v) (pab.py definition,
faster re-implementation in lib55.py). Upper bound on the true min over shortest plans.
Files: lib55.py, part1.py (-> part1.json/part1.out, 69 distinct instances, n<=12), deep.py (-> deep.out, 3000 random + 1000
random-rule plans on the PA>=3 instances), adv.py (annealing; adv_pa_n*.json, adv_walk_n*.json, adv_pa.out, adv_walk.out;
seeded runs seed_pa7.out, seed_pa8.out), 
Lean tasks: parsed `actL/goalL` (+ init, normalised to all-zero by polarity flips); ro/**/*.txt `actions:` files (goal recomputed as
farthest state from 0^n; the `far=` header string was not the farthest state). Skipped: 9 with self-actions (A7Ladder x2, Cert6Two, cm_*, lc_12, ls_10, ls_12), unsolvable ones.
Key result: TwoGoal10 has a UNIQUE shortest plan (L=55) with PA = 4, so PA*(TwoGoal10) = 4 exactly (token semantics of tok.py).
