# sec53: pair alternation on extremal shortest plans

`python3 ro/sec53/pab2.py` (~10 min, 1 process).  g(z,w,v) = number of gaps between consecutive
visits of token z to variable v during which token w occupies the twin literal of z's literal.
Reported: max over (z,w,v) per plan; min over plans and the histogram.

| task | plans | min over plans | histogram (value: #plans) |
|---|---|---|---|
| engine n=6 | all 320 | 2 | 2:320 |
| engine n=8 | 400 samples | 2 | 2:101 3:197 4:102 |
| engine n=10 | 400 samples | 2 | 2:24 3:158 4:142 5:50 6:26 |
| engine n=12 | 400 samples | 2 | 2:12 3:140 4:139 5:63 6:31 7:11 8:4 |
| P_6..P_12 | all / 400 | 1 | 1 only |
| Path6 | all 486 | 2 | 2:162 3:324 |
| Path7 | 400 samples | 3 | 3:400 |
| Path8 | 400 samples | 1 | 1 only |
| Refute5 | all 4 | 1 | 1 only |

So "some shortest plan has pair alternation <= 3" holds on all data; "every shortest plan" fails
(engine: grows ~ n/2).  See AGENDA.md "Third decision".
