/-
  **ADVERSARIAL AUDIT OF THE FIVE FRONTIER CLAIMS AT HEAD** (swarm smw9moj3f, member m7,
  direction 10).  Machine-checked part; the report `audit.md` carries the numbered findings.

  §0  Full signatures (`#check @name`) of the five claims, so every hypothesis count quoted in
      the report is machine-checkable, plus `#print axioms` where a claim is strengthened.
  §1  `M5Gate.minLen_le_sq_add_cycle_writes_noGate` carries a hypothesis `NoIdle T.init π`
      that its proof never uses: `no_idle_droppable` is the same statement with the
      hypothesis REMOVED (8 explicit inputs -> 7), so the strengthening is proved, not
      asserted.
  §2  `M3TG.Sharp6` really is an instance of `minLen_le_two_gate_runs`: the arc split
      `[1] | [2,3,4,5,0]` is a pair of functional runs covering the ring and the exhibited
      shortest plan satisfies `c2` per run (`m1 = m2 = 2`), so the conditional two-gate law
      APPLIES at the sharp instance and returns exactly the certified optimum 22.  The tree
      certified `minLen = n(n+1)/2 + 1` there but never checked that the hypotheses of the
      law hold, i.e. that its sharpness is sharpness OF THIS THEOREM.
  §3  `SCCRed.RunBoundFor` bounds intervals `Icc k k'` of constant chain label; `chap_eq_of_between`
      shows a label is constant on every position between two equal labels (`chap_mono` +
      `card_image_chap_le`), i.e. the interval form IS the "maximal set of positions carrying
      one D-SCC label" form of the reduction.  Also the arithmetic of `M7Sharp.stepsTo`
      (`n(n-1)/2`) at `n = 2,3,4,5`.
  §4  `VCPLine` (unjudged, never accepted): what is proved and what is only computation.

  Axioms of every declaration below: exactly `[propext, Classical.choice, Quot.sound]`.
-/
import Strips11.CoreRank
import Strips11.GateFree
import Strips11.TwoGate
import Strips11.SharpChain
import Strips11.SCCReduction
import Strips11.VCPLine
import Strips11.DetEffect
import Strips11.GateExact
import Strips11.VCP78

set_option maxHeartbeats 1000000

namespace Strips11
namespace M7Audit

/-! ### §0  The five claims, with full signatures -/

/-! #### §0.1  `CoreRank` (directions 1-2, the surviving obstruction) -/

#check @CoreRank.minLen_le_of_unipolar_core
#check @CoreRank.minLen_le_cubic
#check @CoreRank.minLen_le_of_one_unipolar
#check @Bip.Unipolar
#check @CoreRank.rho
#check @CoreRank.coreTask
#check @CoreRank.exT
#check @CoreRank.exT_cyclic
#check @CoreRank.exT_minLen_le

/-! #### §0.2  `GateFree` -/

#check @M5Gate.minLen_le_sq_add_cycle_writes_noGate
#check @M5Gate.noBadPair_of_minLen
#check @M5Gate.sum_transient_le
#check @M5Gate.sum_cycle_le

/-! #### §0.3  `TwoGate` -/

#check @M3TG.minLen_le_two_gate_runs
#check @M3TG.minLen_le_two_runs
#check @M3TG.Sharp6.T
#check @M3TG.Sharp6.T_minLen_eq_bound
#check @M3TG.Sharp6.closedTrack_T
#check @M3TG.sum_le_lip

/-! #### §0.4  `SharpChain` -/

#check @M7Sharp.length_le_sharp_at
#check @M7Sharp.length_le_sharp
#check @M7Sharp.minLen_le_sharp_at
#check @M7Sharp.length_le_sharp_two
#check @M7Sharp.minLen_le_sharp_of_all_two

/-! #### §0.5  `SCCReduction` -/

#check @SCCRed.polyPlans_iff_shortRunBound
#check @SCCRed.minLen_le_of_shortRunBound
#check @SCCRed.justDepth_le_of_shortRunBound
#check @SCCRed.ShortRunBound
#check @SCCRed.RunBoundFor
#check @SCCRed.IntraClassBound
#check @@Witness.PolyPlans

/-! ### §1  `NoIdle` is droppable from `GateFree`'s no-gate bound -/

/-- **The no-gate bound of `M5Gate.minLen_le_sq_add_cycle_writes_noGate` with the unused
hypothesis `NoIdle T.init π` REMOVED.**  That statement has 8 explicit inputs
(`hsrc hself π hsol hno hlen B hB`); this one has 7.  The proof is the same proof — `hno`
does not occur in it, and none of the lemmas it calls (`mem_acts_of_valid`,
`noBadPair_of_minLen`, `sum_transient_le`, `sum_cycle_le`, `sum_wcnt`) takes it either. -/
theorem no_idle_droppable {T : Task (Fin n)} {g : Fin n → Fin n}
    (hsrc : M2Delta.SrcMap T g) (hself : M2Delta.NoSelf T) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (B : ℕ)
    (hB : ∀ v : Fin n, M2Delta.IsCyclePoint g v → M2Delta.wcnt π v ≤ B) :
    Witness.minLen T ≤ n * n + n * B := by
  classical
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => M5Gate.mem_acts_of_valid hsol.1 a ha
  have hnb : ∀ v : Fin n, ¬ M5Gate.BadPair v π :=
    fun v => M5Gate.noBadPair_of_minLen hself hsol hlen v
  have h1 : (∑ v ∈ M5Gate.Tr g, M2Delta.wcnt π v) ≤ n * n :=
    M5Gate.sum_transient_le hsrc hmem hnb
  have h2 : (∑ v ∈ M5Gate.Cyc g, M2Delta.wcnt π v) ≤ n * B := M5Gate.sum_cycle_le hB
  have hsplit : (∑ v : Fin n, M2Delta.wcnt π v)
      = (∑ v ∈ M5Gate.Cyc g, M2Delta.wcnt π v) + ∑ v ∈ M5Gate.Tr g, M2Delta.wcnt π v := by
    classical
    rw [M5Gate.Cyc, M5Gate.Tr]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.univ)
      (fun v : Fin n => M2Delta.IsCyclePoint g v) (fun v => M2Delta.wcnt π v)).symm
  have hlen' : (∑ v : Fin n, M2Delta.wcnt π v) = π.length := M2Delta.sum_wcnt π
  omega

#print axioms no_idle_droppable

/-! ### §2  `Sharp6.T` is an instance of the two-gate law, and the law is tight there -/

/-- Consecutive pairs of an appended list: `(x,y)` is a consecutive pair of `s ++ x :: y :: t`. -/
theorem pair_of_append {α : Type} : ∀ (s : List α) (x y : α) (t : List α),
    (x, y) ∈ (s ++ x :: y :: t).zip (s ++ x :: y :: t).tail
  | [], x, y, t => by simp
  | [_], x, y, t => by simp
  | c :: d :: s'', x, y, t => by
      have ih := pair_of_append (d :: s'') x y t
      simp only [List.cons_append, List.zip_cons_cons, List.tail_cons, List.mem_cons]
      exact Or.inr ih

#print axioms pair_of_append

/-- Every edge of `Sharp6` except the two gate edges `0 -> 1` and `1 -> 2` is functional. -/
theorem functional_actL : ∀ u : Fin 6, u ≠ 0 → u ≠ 1 → M3TG.Functional M3TG.Sharp6.T u := by
  intro u hu0 hu1
  fin_cases u
  · exact absurd rfl hu0
  · exact absurd rfl hu1
  all_goals
    (intro a ha b hb h1 h2 h3
     have ha' : a ∈ M3TG.Sharp6.actL := by simpa [M3TG.Sharp6.T] using ha
     have hb' : b ∈ M3TG.Sharp6.actL := by simpa [M3TG.Sharp6.T] using hb
     simp only [M3TG.Sharp6.actL, List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
     rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     all_goals (rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all))

#print axioms functional_actL

/-- The gate arc `[1]` has one position, so its arc condition is vacuous. -/
theorem sharp6_arc_gate : ∀ (s : List (Fin 6)) (x y : Fin 6) (t : List (Fin 6)),
    ([⟨1, by decide⟩] : List (Fin 6)) = s ++ x :: y :: t →
      M7Profile.succ x = y ∧ M3TG.Functional M3TG.Sharp6.T x := by
  intro s x y t h
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  omega

#print axioms sharp6_arc_gate

/-- The arc `[2,3,4,5,0]` is a genuine run of functional edges. -/
theorem sharp6_arc_run : ∀ (s : List (Fin 6)) (x y : Fin 6) (t : List (Fin 6)),
    ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩] :
        List (Fin 6)) = s ++ x :: y :: t →
      M7Profile.succ x = y ∧ M3TG.Functional M3TG.Sharp6.T x := by
  intro s x y t h
  have hmem : (x, y) ∈ (([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
      ⟨0, by decide⟩] : List (Fin 6)).zip
      [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩]) := by
    have h' := pair_of_append s x y t
    rw [← h] at h'
    simpa using h'
  have hall : ∀ p ∈ (([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
      ⟨0, by decide⟩] : List (Fin 6)).zip
      [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩]),
      M7Profile.succ p.1 = p.2 ∧ M3TG.Functional M3TG.Sharp6.T p.1 := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with hp | hp | hp | hp
    · rw [hp]; exact ⟨rfl, functional_actL _ (by decide) (by decide)⟩
    · rw [hp]; exact ⟨rfl, functional_actL _ (by decide) (by decide)⟩
    · rw [hp]; exact ⟨rfl, functional_actL _ (by decide) (by decide)⟩
    · rw [hp]; exact ⟨rfl, functional_actL _ (by decide) (by decide)⟩
  exact hall (x, y) hmem

#print axioms sharp6_arc_run

/-- **`Sharp6.T` really is an instance of `minLen_le_two_gate_runs`.**  The arc split is
`[1] | [2,3,4,5,0]` (the two gate edges `0 -> 1` and `1 -> 2` cut the ring there), and the
exhibited shortest plan writes position 1 exactly twice and position 0 exactly twice, so
`c2` holds on both runs with `m1 = m2 = 2`.  The conclusion is `minLen <= 6*7/2+1 = 22`,
which is the certified optimum: the conditional law is ATTAINED at `n = 6`. -/
theorem sharp6_two_gate_runs_apply :
    Witness.minLen M3TG.Sharp6.T ≤ 6 * (6 + 1) / 2 + 1 := by
  have hlen : M3TG.Sharp6.plan.length = Witness.minLen M3TG.Sharp6.T := by
    rw [M3TG.Sharp6.plan_len, M3TG.Sharp6.T_minLen]
  have hnoop : NoOpFree M3TG.Sharp6.T.init M3TG.Sharp6.plan :=
    DetEffect.noOpFree_of_shortest M3TG.Sharp6.plan_solves hlen
  have hchain : ∀ u : Fin 6,
      M7Profile.wcnt M3TG.Sharp6.plan u ≤
        M7Profile.wcnt M3TG.Sharp6.plan (M7Profile.succ u) + 1 := by
    decide
  refine M3TG.minLen_le_two_gate_runs (n := 6) (T := M3TG.Sharp6.T) (π := M3TG.Sharp6.plan)
    (by decide) M3TG.Sharp6.closedTrack_T M3TG.Sharp6.plan_valid hnoop hlen hchain
    ([⟨1, by decide⟩] : List (Fin 6))
    [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩]
    2 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    sharp6_arc_gate sharp6_arc_run

#print axioms sharp6_two_gate_runs_apply

/-- The sharp constant of `TwoGate` is ATTAINED through the law itself: `minLen = 22` and
`minLen <= 6(6+1)/2 + 1`. -/
theorem sharp6_attained :
    Witness.minLen M3TG.Sharp6.T = 22 ∧ Witness.minLen M3TG.Sharp6.T ≤ 6 * (6 + 1) / 2 + 1 :=
  ⟨M3TG.Sharp6.T_minLen, sharp6_two_gate_runs_apply⟩

#print axioms sharp6_attained

/-- The full write profile of `Sharp6.plan`: `[2,2,6,5,4,3]` at positions `0..5`. -/
theorem sharp6_profile :
    (([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
        ⟨5, by decide⟩] : List (Fin 6)).map (M7Profile.wcnt M3TG.Sharp6.plan))
      = [2, 2, 6, 5, 4, 3] := by
  decide

#print axioms sharp6_profile

/-! ### §3  The interval form of the run bound, and the `n(n-1)/2` arithmetic -/

/-- **A chain label is constant between two equal labels**, so the interval form `Icc k k'` of
`SCCRed.RunBoundFor` is exactly the "maximal set of positions carrying one `D`-SCC label" form
of the reduction.  From `chap_mono` (labels grow along a chain) and `card_image_chap_le`
(distinct labels have distinct cardinalities). -/
theorem chap_eq_of_between {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) (i : Fin π.length) {k k' m : Fin (Justify.lev π i)}
    (hk : k ≤ m) (hm : m ≤ k') (h : SCCRed.chap T π i k = SCCRed.chap T π i k') :
    SCCRed.chap T π i m = SCCRed.chap T π i k := by
  have h1 : SCCRed.chap T π i k ⊆ SCCRed.chap T π i m := SCCRed.chap_mono hval i hk
  have h2 : SCCRed.chap T π i m ⊆ SCCRed.chap T π i k' := SCCRed.chap_mono hval i hm
  rw [← h] at h2
  exact Finset.Subset.antisymm h2 h1

#print axioms chap_eq_of_between

/-- `Σ_u stepsTo u₀ u = n(n-1)/2` at `n = 2` (COMPUTATION, `decide`). -/
theorem stepsTo_two : ∀ u₀ : Fin 2, ∑ u : Fin 2, M7Sharp.stepsTo u₀ u = 2 * (2 - 1) / 2 := by
  decide

/-- `Σ_u stepsTo u₀ u = n(n-1)/2` at `n = 3` (COMPUTATION, `decide`). -/
theorem stepsTo_three : ∀ u₀ : Fin 3, ∑ u : Fin 3, M7Sharp.stepsTo u₀ u = 3 * (3 - 1) / 2 := by
  decide

/-- `Σ_u stepsTo u₀ u = n(n-1)/2` at `n = 4` (COMPUTATION, `decide`). -/
theorem stepsTo_four : ∀ u₀ : Fin 4, ∑ u : Fin 4, M7Sharp.stepsTo u₀ u = 4 * (4 - 1) / 2 := by
  decide

/-- `Σ_u stepsTo u₀ u = n(n-1)/2` at `n = 5` (COMPUTATION, `decide`). -/
theorem stepsTo_five : ∀ u₀ : Fin 5, ∑ u : Fin 5, M7Sharp.stepsTo u₀ u = 5 * (5 - 1) / 2 := by
  decide

#print axioms stepsTo_two
#print axioms stepsTo_three
#print axioms stepsTo_four
#print axioms stepsTo_five

/-! ### §4  `VCPLine` (unjudged file): the statement and its gap

The file proves, with the standard three axioms:
* `bpos_step_le` / `bpos_run_le` — the displacement potential grows by at most one per step;
* `bpos_le` — `bpos s <= (n-1)(n-2)/2`;
* `lineT_length_ge : (lineT k m).Solves π → k*m <= π.length` — an all-`k,m` LOWER bound;
* `lineT_sq` — the `k = m` form (constant `1/4`).

It does NOT prove that `lineT k m` is solvable, so `k*m <= π.length` holds for every solving
plan vacuously if it is not; the value `minLen (lineT k m) = k*m` is COMPUTATION (`BFS`,
`k,m <= 5`) in the file's own header.  The class is rightward-copy, hence ACYCLIC `D`, hence
already covered by `ACap`'s `tri` cap — the file says so itself. -/

#check @M3Line.bpos_step_le
#check @M3Line.bpos_run_le
#check @M3Line.bpos_le
#check @M3Line.lineT_length_ge
#check @M3Line.lineT_sq
#check @M3Line.lineT

#print axioms M3Line.bpos_step_le
#print axioms M3Line.bpos_run_le
#print axioms M3Line.bpos_le
#print axioms M3Line.lineT_length_ge
#print axioms M3Line.lineT_sq

/-! ### §5  `M3TG.minLen_le_one_arc`: its hypotheses vs the extremal instance's own profile

`minLen_le_one_arc` asks for a list `l` of naturals with `l.length = n`, `l.sum = π.length`,
`l.head? = some m`, `m <= 2` and the FORWARD step condition `b <= a+1` on consecutive pairs.
For the extremal closed track `Closed14` (`n = 4`, `minLen = 14 = n(n+3)/2`), the unique
functional run is `3 -> 0 -> 1 -> 2` (the gate is the edge `2 -> 3`), and the actual write
profile in that order is `[5,4,3,2]`: the forward step condition HOLDS but the head is 5, so
`hm` fails.  In the other cyclic order `[2,3,0,1]` the profile is `[2,5,4,3]`: the head is 2
but the step condition fails at the first pair.  So the one-gate constant is NOT attained at
`Closed14` *through `minLen_le_one_arc` with the plan's own profile*; the machine-checked
attainment route is `M7Sharp.minLen_eq_sharp_two_four` (which needs no arc and no `NoOpFree`),
and `minLen_le_sharp_of_all_two` dominates `minLen_le_one_arc` in hypotheses. -/

/-- The write profile of `Closed14`'s shortest plan in the forward functional-run order. -/
theorem closed14_profile_run :
    (([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] :
        List (Fin 4)).map (M7Profile.wcnt Closed14.plan)) = [5, 4, 3, 2] := by
  decide

/-- The same profile in the other cyclic order (min first). -/
theorem closed14_profile_run_other :
    (([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] :
        List (Fin 4)).map (M7Profile.wcnt Closed14.plan)) = [2, 5, 4, 3] := by
  decide

/-- In the run order, the head is `5`, so the hypothesis `m <= 2` of `minLen_le_one_arc` fails. -/
theorem closed14_head_gt_two : ∀ m : ℕ, (([5, 4, 3, 2] : List ℕ).head? = some m) → ¬ m ≤ 2 := by
  intro m hm
  simp at hm
  omega

/-- In the other order the forward step condition fails at the first pair. -/
theorem closed14_step_fails :
    ¬ (∀ (s : List ℕ) (a b : ℕ) (t : List ℕ),
        ([2, 5, 4, 3] : List ℕ) = s ++ a :: b :: t → b ≤ a + 1) := by
  intro h
  have := h [] 2 5 [4, 3] rfl
  omega

/-- `Closed14`'s value, via the sharp chain bound (the correct attainment route). -/
theorem closed14_via_sharp : Witness.minLen Closed14.T = 4 * (4 + 3) / 2 :=
  M7Sharp.minLen_eq_sharp_two_four

#print axioms closed14_profile_run
#print axioms closed14_profile_run_other
#print axioms closed14_head_gt_two
#print axioms closed14_step_fails
#print axioms closed14_via_sharp

/-! ### §6  `gateT` is NOT the value `TwoGate`'s `check_one_gate` prints

`M5Gate.gateT_minLen_exact` (the exact law for `gateT`, `n = L+1` variables) gives
`minLen (gateT 5) = 25` at `n = 6`, while `M3TG.check_one_gate` prints `6*9/2 = 27` at `n = 6`
and calls it the one-gate value.  Both numbers are correct for what they are — `27` is the
one-gate CEILING `n(n+3)/2` (attained by the certifier at `n = 4`: `Closed14`, 14) — but they
are NOT the same law, and the record's table (`gateT = n(n+3)/2 - 2 + [n odd]`) must not be
read off `check_one_gate`.  Values: `gateT` gives `25, 34, 42, 53, 63` at `n = 6..10`, the
ceiling gives `27, 34, 44, 53, 65` — they agree exactly at odd `n`. -/

/-- `gateT` at `n = 6` is `25`. -/
theorem gateT_six : Witness.minLen (M4Gate.gateT 5) = 25 := by
  have h := M5Gate.gateT_minLen_exact 5 (by norm_num)
  norm_num at h
  omega

/-- `gateT` at `n = 6` is NOT the one-gate ceiling `n(n+3)/2 = 27`. -/
theorem gateT_six_ne_ceiling : Witness.minLen (M4Gate.gateT 5) ≠ 6 * (6 + 3) / 2 := by
  have h := M5Gate.gateT_minLen_exact 5 (by norm_num)
  norm_num at h
  omega

#print axioms gateT_six
#print axioms gateT_six_ne_ceiling

/-! ### §7  `chain_L_le_one` (addendum 178): absent at HEAD, and its class reading is FALSE

Addendum 178 lists, under the value-conserving class, "no copy chain has length `>= 2`
(`chain_L_le_one`)".  At HEAD that declaration does **not** exist in `lean/Strips11/` (it lives
only in the member file `.ultramath/smw5haei1/m10/lean/VCP8.lean`).  The tree's integrated
`M4VCP.V8` module — the one that certifies the n = 8 extremal — has no such statement.  Below:
(1) the instance-level statement, restored and machine-checked for the tree's own `V8` task;
(2) the CLASS-LEVEL reading is FALSE, with a machine-checked three-variable counterexample
    (a solvable, value-conserving task with a copy pair `0 -> 1` and a copy pair `1 -> 2`).
So the sentence is at best an instance-level statement, and the record must not carry it as a
class law. -/

abbrev CopyPairV8 (x y : Fin 8) : Prop :=
  ∀ a ∈ M4VCP.V8.T.acts, a.eff.var = y → a.pre.var = x ∧ a.pre.val = a.eff.val

/-- No two consecutive copy pairs exist in the tree's `M4VCP.V8` task. -/
theorem no_chain_two_V8 : ∀ x y z : Fin 8, CopyPairV8 x y → CopyPairV8 y z → False := by
  decide

/-- **`chain_L_le_one`, restored for the tree's `V8` task**: no copy chain of length `>= 2`. -/
theorem chain_le_one_V8 (L : ℕ) (hL : 2 ≤ L) (c : Fin (L + 1) → Fin 8)
    (h : ∀ i : Fin L, CopyPairV8 (c i.castSucc) (c i.succ)) : False := by
  have h1 : CopyPairV8 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) := by
    have h0 := h ⟨0, by omega⟩
    simpa using h0
  have h2 : CopyPairV8 (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) := by
    have h0 := h ⟨1, by omega⟩
    simpa using h0
  exact no_chain_two_V8 _ _ _ h1 h2

#print axioms no_chain_two_V8
#print axioms chain_le_one_V8

/-- Two copies on three variables, both value-preserving. -/
def CP : Task (Fin 3) where
  init := fun _ => false
  goal := {(⟨2, false⟩ : Lit (Fin 3))}
  acts := {(⟨⟨0, false⟩, ⟨1, false⟩⟩ : Action (Fin 3)),
           (⟨⟨1, false⟩, ⟨2, false⟩⟩ : Action (Fin 3))}

abbrev CopyPairCP (x y : Fin 3) : Prop :=
  ∀ a ∈ CP.acts, a.eff.var = y → a.pre.var = x ∧ a.pre.val = a.eff.val

theorem CP_value_conserving : ∀ a ∈ CP.acts, a.eff.val = a.pre.val := by decide

theorem CP_solvable : CP.Solvable := ⟨[], by decide⟩

theorem CP_copyPair_01 : CopyPairCP ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide

theorem CP_copyPair_12 : CopyPairCP ⟨1, by decide⟩ ⟨2, by decide⟩ := by decide

/-- **The CLASS-LEVEL reading of "no copy chain has length `>= 2`" is FALSE**: a solvable
value-conserving task on three variables carrying a copy pair `0 -> 1` and a copy pair `1 -> 2`. -/
theorem class_chain_claim_false :
    ∃ (T : Task (Fin 3)) (C : Fin 3 → Fin 3 → Prop),
      (∀ a ∈ T.acts, a.eff.val = a.pre.val) ∧ T.Solvable ∧
        C ⟨0, by decide⟩ ⟨1, by decide⟩ ∧ C ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
        (∀ x y : Fin 3, C x y →
          ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.pre.val = a.eff.val) :=
  ⟨CP, CopyPairCP, CP_value_conserving, CP_solvable, CP_copyPair_01, CP_copyPair_12,
    fun _ _ h => h⟩

#print axioms CP_value_conserving
#print axioms CP_solvable
#print axioms class_chain_claim_false

end M7Audit
end Strips11
