# sec54: canonical tie-breaking rules for low pair alternation

Walk the shortest-path DAG from init; at each state choose among geodesic actions by a key
(smaller preferred, final tie = smallest action index). Rules use the FORWARD notion lw[v] = index of the
last step of the prefix writing v (-1 if none); tokens are not recomputed on prefixes.
R1 key -lw[pre]; R2 lw[pre]; R3 index; R4 -index; R5 lw[eff]; R6 -lw[eff]; R7 random (50 runs).
Combos (keys2.py): R52 = key (lw[eff], lw[pre], idx): R5 with tie-break R2.
Files: rules.py (R1-R7, out_rules.txt), keys2.py/out_rules2.txt (combos, up to n=14), exact.py/out_exact.txt
(exhaustive min), struct.py/out_struct.txt (engine n=12 structure).

max g / max walk length (R1..R6); R7 = min/med/max g:
see out_rules.txt. Exhaustive minima: engine6 2, engine7 2, Path6 2, Path7 3.
Best: R52 (effect var written least recently, ties by precondition var written longest ago, then index)
attains the minimum on every task (engine 6..14: 2; P_6..12: 1; Path6/7/8: 2/3/1; Refute5: 1).

## Summary (coordinator, 2026-11-23)
R52 = key (lw[effect var], lw[precondition var], action index): among shortest-path actions prefer
the one whose EFFECT variable was written least recently, tie-break by the PRECONDITION variable
written least recently.  It attains the minimum max-pair-alternation on every task tested
(engine n=6..14: 2; P_n: 1; Path6/7/8: 2/3/1; Refute5: 1).  R2 alone (least-recently-moved
precondition) is optimal except Path6 (3 vs 2).  R1 (continue the mover) is worst (engine n−4).
Data-fitted, not a theorem; numbering-dependent ties untested.
