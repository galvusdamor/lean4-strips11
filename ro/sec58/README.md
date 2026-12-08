# sec58: adversarial search for large C* (min over shortest plans of need)
Files: cstar.py (needc, greedy-rule plans, suffix-resampling local search, estimate), anneal.py (annealing over NoSelf tasks),
baseline.py/.out/.json (all 69 sec55 instances), annA/annB.out (anneal logs; JSON only for finished jobs), flc_ref.py (reference).
Estimate = min of need over 100-500 random plans + 20-50 random-feature greedy plans + local search (suffix resampling) from best 3-5.
Result: no estimated C* >= 4 anywhere. Records of 3 only on seeds (ClassMax5 L=24, A7Ladder7, Path7/8, Cert8b, Excess8, M3Rec9).
Random-start annealing (n=5..9, 3 min each) never exceeded 1 (flat landscape); seeded runs drift down to 1 at T=0.3.
Caveat: annealing was cut at ~55 min (M7Cert, SCC8, M8/9/10Cert seeds not run; baseline gives 3 for them).
