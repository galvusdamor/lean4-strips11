# sec50: consumer switches Sw vs laps / cyclic writes on extremal tasks

Reproduce (single process each, a few minutes in total):

    python3 ro/sec50/run1.py 10     # task 1: engine n=6..10, P_n 6..12, engTask L1..6, Path6/7/8, Refute5 -> task1.json
    python3 ro/sec50/run1b.py       # engine n=11..14 (5000 sampled plans)                      -> task1b.json
    python3 ro/sec50/run2.py        # task 2a: random NoSelf n=3..6 + hill-climb on L/((Sw+1)n)  -> best_n*.json
    python3 ro/sec50/run2b.py       # task 2b: anneal on plan length, then min Sw of long tasks  -> long_*_n*.json, run2b.out

Definitions (lib.py): consumer of step i = first later step reading the written variable before it is
rewritten (reads precede the write inside a step); Sw per literal as in AGENDA §3; "sum laps" = sum over
chain HEADS (steps that are nobody's consumer) of (chain length - #distinct variables), as in M11Sum;
cyclic writes = steps writing a variable on a cycle of Dep' (no self loops). Plans = all geodesics of
the state graph to the nearest goal state, enumerated if <= 100000 (exhaustive), else 20000 (5000 for
n>=11) uniform samples (uniform via path counting). Distinct actions with the same state effect are
distinct plans (Path6 has 486 such plans; the 216 in HANDOFF counts state paths).
"engine_cert" = certified engine (farthest-state goal), `engTask` = M10Engine presentation.
Path6 has no-op self actions (never used by shortest plans).

## Task 1 table (Sw min-max over the enumerated/sampled shortest plans)

| task | n | L | #shortest plans | mode | Sw min-max | max wcnt | sum laps (heads) min-max | cyc writes | L/(Swmin+1)/n | L/(Swmin+1)/n^2 |
|---|---|---|---|---|---|---|---|---|---|---|
| engine_cert_n6 | 6 | 26 | 320 | exhaustive | 12-12 | 11 | 10-12 | 25 | 0.333 | 0.056 |
| engine_cert_n7 | 7 | 38 | 140800 | sample1865 | 19-19 | 15 | 15-19 | 35 | 0.271 | 0.039 |
| engine_cert_n8 | 8 | 51 | 742272000 | sample1999 | 26-26 | 19 | 20-26 | 45 | 0.236 | 0.030 |
| engine_cert_n9 | 9 | 65 | 5.1e+13 | sample2000 | 33-33 | 23 | 25-33 | 55 | 0.212 | 0.024 |
| engine_cert_n10 | 10 | 80 | 4.7e+19 | sample2000 | 40-40 | 27 | 30-40 | 65 | 0.195 | 0.020 |
| P_6 | 6 | 30 | 136 | exhaustive | 5-6 | 7 | 10-12 | 30 | 0.833 | 0.139 |
| P_7 | 7 | 35 | 1783600 | sample1988 | 5-6 | 7 | 8-13 | 35 | 0.833 | 0.119 |
| P_8 | 8 | 49 | 5386640 | sample1995 | 7-9 | 9 | 12-17 | 49 | 0.766 | 0.096 |
| P_9 | 9 | 56 | 3.9e+13 | sample2000 | 7-9 | 9 | 10-18 | 56 | 0.778 | 0.086 |
| P_10 | 10 | 72 | 4.6e+14 | sample2000 | 9-12 | 11 | 14-22 | 72 | 0.720 | 0.072 |
| P_11 | 11 | 81 | 3.0e+24 | sample2000 | 9-12 | 11 | 12-23 | 81 | 0.736 | 0.067 |
| P_12 | 12 | 99 | 2.2e+26 | sample2000 | 11-15 | 13 | 16-27 | 99 | 0.688 | 0.057 |
| engTask_L1 | 6 | 16 | 44 | exhaustive | 6-6 | 7 | 5-6 | 15 | 0.381 | 0.063 |
| engTask_L2 | 7 | 38 | 140800 | sample1865 | 19-19 | 15 | 15-19 | 35 | 0.271 | 0.039 |
| engTask_L3 | 8 | 41 | 105283200 | sample2000 | 19-19 | 15 | 15-19 | 35 | 0.256 | 0.032 |
| engTask_L4 | 9 | 65 | 5.1e+13 | sample2000 | 33-33 | 23 | 25-33 | 55 | 0.212 | 0.024 |
| engTask_L5 | 10 | 70 | 6.8e+18 | sample2000 | 33-33 | 23 | 25-33 | 55 | 0.206 | 0.021 |
| engTask_L6 | 11 | 96 | 6.6e+26 | sample2000 | 47-47 | 31 | 35-47 | 75 | 0.182 | 0.017 |
| Path6 | 6 | 39 | 486 | exhaustive | 12-13 | 10 | 22-23 | 39 | 0.500 | 0.083 |
| Path7 | 7 | 49 | 29760 | exhaustive | 13-14 | 10 | 29-29 | 49 | 0.500 | 0.071 |
| Path8 | 8 | 52 | 9092160 | sample1998 | 8-8 | 9 | 16-20 | 52 | 0.722 | 0.090 |
| Refute5 | 5 | 12 | 4 | exhaustive | 4-4 | 5 | 3-3 | 11 | 0.480 | 0.096 |
| engine_cert_n11 | 11 | 96 | 6.6e+26 | sample5000 | 47-47 | 31 | 35-47 | 75 | 0.182 | 0.017 |
| engine_cert_n12 | 12 | 113 | 1.4e+35 | sample5000 | 54-54 | 35 | 40-54 | 85 | 0.171 | 0.014 |
| engine_cert_n13 | 13 | 131 | 5.1e+44 | sample5000 | 61-61 | 39 | 45-61 | 95 | 0.163 | 0.013 |
| engine_cert_n14 | 14 | 150 | 3.2e+55 | sample5000 | 68-68 | 43 | 50-68 | 105 | 0.155 | 0.011 |

Fits: engine_cert Sw = 7n-30 (all sampled plans, n=7..14; n=6: 12), sum laps in [5n-20, 7n-30], max wcnt = 4n-13,
cyclic writes = 10n-35, L = (n^2+11n-50)/2. P_n: Sw ~ n..1.2n, max wcnt = n+1 or n.

## Task 2 (small NoSelf tasks; init 0^n, goal = a farthest state, sometimes partially deleted)

Random sampling is weak (max L only 7/9/11/13 for n=3..6 vs record 29 at n=5); annealing on L reaches 7/13/24/17.
All n=3..6 results are exhaustive over shortest plans except one n=6 task (sampled).

| n | max L/((Swmin+1)n) | max L/((Swmin+1)n^2) | note |
|---|---|---|---|
| 3 | 1.667 | 0.556 | L=5, Sw=0 |
| 4 | 1.750 (random), 1.250 (long tasks) | 0.438 / 0.312 | Sw=0 plans have L<=2n+1 |
| 5 | 1.800 / 1.200 | 0.360 / 0.240 | longest found L=24, Swmin=3 |
| 6 | 1.833 / 1.167 | 0.306 / 0.194 | |

The maxima over the trivial (Sw=0) tasks are L=2n-1 plans; instances: best_n{3..6}.json (random/hill-climb),
long_{longest,ratio_n,ratio_n2}_n{3..6}.json (annealed). Each file: acts as (pre var, pre val, eff var, eff val),
goal dict, init 0^n, evaluation. Caveat: the searches did not reach the true extremal L at n=5,6, so the
small-n ratio maxima are lower bounds from weak search; the stored extremals (task 1) are the strong data
(max over all task-1 rows: L/((Swmin+1)n) = 0.833 at P_6/P_7, L/((Swmin+1)n^2) = 0.139 at P_6).
