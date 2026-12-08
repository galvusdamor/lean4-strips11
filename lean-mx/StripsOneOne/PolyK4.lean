import StripsOneOne.PolyK3

/-!
# Corollary K4: one successor inside each strongly connected component

**K4** (`K4`): every literal has at most one successor in its own strongly connected component of
the literal graph; any number of arcs may *leave* the component.  This generalises K1
(deterministic literal graphs) and contains carousels on simple cycles with exits; nothing is
assumed about twins.

* `reachPot T x`: the number of literals reachable from `x`.  It never grows along an arc and drops
  along an *exit* (an arc whose head cannot reach back).  As in K3, a run makes at most `4n²` exit
  moves (`exitDeps_total`).
* Under K4 every literal-level choice change at `l` involves an exit: the change itself or the
  previous move out of `l`.  Both charging maps are injective (`exitAt_latest`), so
  `choiceChanges ≤ 8n²` (`choiceChanges_le_K4`) and plans are polynomial (`plan_bound_K4`).
* **K5** (`K5`): if a literal has two different successors inside its own component, its twin lies
  on no cycle.  It contains K3 and K4.  Changes that involve an exit are charged as in K4, the others
  to moves out of the acyclic twin as in K3: `choiceChanges ≤ 12n²` (`choiceChanges_le_K5`,
  `plan_bound_K5`).
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- **K4**: every literal has at most one successor in its own strongly connected component. -/
def K4 (T : Task n) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → LReach T a.eff a.pre → LReach T b.eff b.pre →
    a.eff = b.eff

open Classical in
/-- The number of literals reachable from `x`. -/
noncomputable def reachPot (T : Task n) (x : Lit n) : ℕ :=
  (Finset.univ.filter (fun z => LReach T x z)).card

lemma reachPot_le (T : Task n) (x : Lit n) : reachPot T x ≤ 2 * n := by
  classical
  unfold reachPot
  calc _ ≤ (Finset.univ : Finset (Lit n)).card := Finset.card_filter_le _ _
    _ = 2 * n := by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

lemma reachPot_mono {T : Task n} {x y : Lit n} (h : Edge T x y) : reachPot T y ≤ reachPot T x := by
  classical
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact Relation.ReflTransGen.head h hz

lemma reachPot_lt {T : Task n} {x y : Lit n} (h : Edge T x y) (hx : ¬ LReach T y x) :
    reachPot T y < reachPot T x := by
  classical
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact Relation.ReflTransGen.head h hz
  · have hxm : x ∈ Finset.univ.filter (fun z => LReach T x z) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.refl
    have := hsub hxm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hx this

/-- The potential of a configuration. -/
noncomputable def rconfPot (T : Task n) (C : Finset (Lit n)) : ℕ := ∑ x ∈ C, reachPot T x

open Classical in
/-- The number of exit moves among the first `k` steps. -/
noncomputable def exitDeps (T : Task n) (ss : List (Step n)) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => ∃ hj : j < ss.length, ss[j].split = false ∧
    ¬ LReach T ss[j].act.eff ss[j].act.pre)).card

open Classical in
/-- The number of splits among the first `k` steps. -/
noncomputable def numSplitsK4 (ss : List (Step n)) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => ∃ hj : j < ss.length, ss[j].split = true)).card

/-- Potential accounting: exit moves are paid by the initial potential and by splits. -/
theorem exitDeps_le {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (hrun : TGRun T P ss Q) :
    ∀ k ≤ ss.length, rconfPot T (conf P ss k) + exitDeps T ss k ≤
      rconfPot T P + 2 * n * numSplitsK4 ss k := by
  classical
  intro k hk
  induction k with
  | zero => simp [exitDeps, numSplitsK4]
  | succ k ih =>
    have hkL : k < ss.length := by omega
    have ih : ∑ x ∈ conf P ss k, reachPot T x + exitDeps T ss k ≤
        ∑ x ∈ P, reachPot T x + 2 * n * numSplitsK4 ss k := ih (by omega)
    have hval := (valid_conf hrun k hkL).2
    have hact := (valid_conf hrun k hkL).1
    have hedge : Edge T ss[k].act.pre ss[k].act.eff := ⟨_, hact, rfl, rfl⟩
    have hnot := Step.eff_notMem_base hval
    have hcs : exitDeps T ss (k + 1) = exitDeps T ss k +
        (if ss[k].split = false ∧ ¬ LReach T ss[k].act.eff ss[k].act.pre then 1 else 0) := by
      unfold exitDeps
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hc : ss[k].split = false ∧ ¬ LReach T ss[k].act.eff ss[k].act.pre
      · rw [if_pos ⟨hkL, hc⟩, if_pos hc, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg (by rintro ⟨_, h'⟩; exact hc h'), if_neg hc, Nat.add_zero]
    have hns : numSplitsK4 ss (k + 1) = numSplitsK4 ss k + (if ss[k].split = true then 1 else 0) := by
      unfold numSplitsK4
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hc : ss[k].split = true
      · rw [if_pos ⟨hkL, hc⟩, if_pos hc, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg (by rintro ⟨_, h'⟩; exact hc h'), if_neg hc, Nat.add_zero]
    rw [hcs, hns, conf_succ P ss k hkL]
    unfold rconfPot at ih ⊢
    rw [Step.next, Finset.sum_insert hnot]
    by_cases hs : ss[k].split = true
    · have hb : ss[k].base (conf P ss k) = conf P ss k := by simp [Step.base, hs]
      have hc : ¬ (ss[k].split = false ∧ ¬ LReach T ss[k].act.eff ss[k].act.pre) := by
        rintro ⟨h', _⟩; rw [hs] at h'; cases h'
      rw [hb, if_neg hc, if_pos hs]
      have := reachPot_le T ss[k].act.eff
      rw [Nat.mul_add]
      omega
    · have hs' : ss[k].split = false := by simpa using hs
      have hb : ss[k].base (conf P ss k) = (conf P ss k).erase ss[k].act.pre := by
        simp [Step.base, hs']
      rw [hb, if_neg hs, Nat.add_zero]
      have hsum : reachPot T ss[k].act.pre + ∑ x ∈ (conf P ss k).erase ss[k].act.pre, reachPot T x =
          ∑ x ∈ conf P ss k, reachPot T x := Finset.add_sum_erase _ _ hval.1
      by_cases hac : ¬ LReach T ss[k].act.eff ss[k].act.pre
      · have := reachPot_lt hedge hac
        rw [if_pos ⟨hs', hac⟩]
        omega
      · have := reachPot_mono hedge
        rw [if_neg (fun h' => hac h'.2)]
        omega

/-- At most `4n²` exit moves. -/
theorem exitDeps_total {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) : exitDeps T ss ss.length ≤ 4 * n * n := by
  classical
  have hrun := h.1.2
  have h1 := exitDeps_le hrun ss.length le_rfl
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  have hP : rconfPot T P₀ ≤ n * (2 * n) := by
    unfold rconfPot
    calc ∑ x ∈ P₀, reachPot T x ≤ ∑ _x ∈ P₀, 2 * n := Finset.sum_le_sum (fun x _ => reachPot_le T x)
      _ = P₀.card * (2 * n) := by simp
      _ ≤ n * (2 * n) := Nat.mul_le_mul_right _ (by simpa using card_le_of_consistent (hcons 0 (by omega)))
  have hsp : numSplitsK4 ss ss.length ≤ n := by
    have := card_conf hrun ss.length le_rfl
    have := card_le_of_consistent (hcons ss.length le_rfl)
    unfold numSplitsK4; omega
  have : 2 * n * numSplitsK4 ss ss.length ≤ 2 * n * n := Nat.mul_le_mul_left _ hsp
  nlinarith

/-- The exit before time `k` is the effect of the latest move out of `l` before `k`. -/
lemma exitAt_latest {ss : List (Step n)} {l : Lit n} {j : ℕ} (hj : j < ss.length)
    (hs : ss[j].split = false) (hp : ss[j].act.pre = l) :
    ∀ k, j < k → (∀ i (hi : i < ss.length), j < i → i < k → ¬ (ss[i].split = false ∧ ss[i].act.pre = l)) →
      exitAt ss k l = some ss[j].act.eff := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => intro _; rw [exitAt_succ hj, if_pos ⟨hs, hp⟩]
  | succ k hk ih =>
    intro hno
    by_cases hkL : k < ss.length
    · rw [exitAt_succ hkL, if_neg (hno k hkL (by omega) (by omega))]
      exact ih (fun i hi h1 h2 => hno i hi h1 (by omega))
    · have hnone : ss[k]? = none := List.getElem?_eq_none (by omega)
      unfold exitAt
      rw [hnone]
      exact ih (fun i hi h1 h2 => hno i hi h1 (by omega))

/-- **Corollary K4 (count).**  Under K4 a shortest solution has at most `8n²` literal-level choice
changes. -/
theorem choiceChanges_le_K4 {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (hK4 : K4 T) : choiceChanges ss ≤ 8 * n * n := by
  classical
  have hrun := h.1.2
  set Ch := (Finset.range ss.length).filter (fun k => isChange ss k = true) with hCh
  set Ex := (Finset.range ss.length).filter (fun j => ∃ hj : j < ss.length, ss[j].split = false ∧
    ¬ LReach T ss[j].act.eff ss[j].act.pre) with hEx
  have hEx_le : Ex.card ≤ 4 * n * n := by
    have := exitDeps_total h
    unfold exitDeps at this; exact this
  -- changes that are exits themselves
  set A := Ch.filter (fun k => ∃ hk : k < ss.length, ¬ LReach T ss[k].act.eff ss[k].act.pre) with hA
  set B := Ch.filter (fun k => ¬ ∃ hk : k < ss.length, ¬ LReach T ss[k].act.eff ss[k].act.pre) with hB
  have hAB : Ch.card = A.card + B.card := (Finset.card_filter_add_card_filter_not _).symm
  have hAle : A.card ≤ Ex.card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hkCh, hkL, hex⟩ := Finset.mem_filter.1 hk
    obtain ⟨_, hc⟩ := Finset.mem_filter.1 hkCh
    obtain ⟨_, hs, _⟩ := isChange_iff.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hkL, hkL, hs, hex⟩
  -- the other changes are charged to the latest move out of their literal, which is an exit
  have hw : ∀ k ∈ B, ∃ j, ∃ hj : j < ss.length, j < k ∧ ss[j].split = false ∧
      (∃ hk : k < ss.length, ss[j].act.pre = ss[k].act.pre ∧
        ¬ LReach T ss[j].act.eff ss[j].act.pre ∧
        ∀ i (hi : i < ss.length), j < i → i < k → ¬ (ss[i].split = false ∧ ss[i].act.pre = ss[k].act.pre)) := by
    intro k hk
    obtain ⟨hkCh, hnex⟩ := Finset.mem_filter.1 hk
    obtain ⟨_, hc⟩ := Finset.mem_filter.1 hkCh
    obtain ⟨hkL, hs, e, he, hne⟩ := isChange_iff.1 hc
    set l := ss[k].act.pre with hl
    obtain ⟨j₀, hj₀, hj₀k, hsj₀, hprej₀, _⟩ := exitAt_witness k l e he
    let Pj : ℕ → Prop := fun j => j < k ∧ ∃ hj : j < ss.length, ss[j].split = false ∧ ss[j].act.pre = l
    obtain ⟨hjk, hjL, hsj, hprej⟩ : Pj (Nat.findGreatest Pj k) :=
      Nat.findGreatest_spec (m := j₀) (by omega) ⟨hj₀k, hj₀, hsj₀, hprej₀⟩
    set j := Nat.findGreatest Pj k with hjdef
    have hlatest : ∀ i (hi : i < ss.length), j < i → i < k → ¬ (ss[i].split = false ∧ ss[i].act.pre = l) := by
      intro i hi h1 h2 hc'
      have := Nat.le_findGreatest (P := Pj) (m := i) (n := k) (by omega) ⟨h2, hi, hc'.1, hc'.2⟩
      rw [← hjdef] at this
      omega
    have hexj : exitAt ss k l = some ss[j].act.eff := exitAt_latest hjL hsj hprej k hjk hlatest
    rw [he] at hexj
    have hej : ss[j].act.eff = e := (Option.some_inj.1 hexj).symm
    -- the current move stays in the component, so the previous one cannot
    have hstay : LReach T ss[k].act.eff ss[k].act.pre := by
      by_contra hc'; exact hnex ⟨hkL, hc'⟩
    refine ⟨j, hjL, hjk, hsj, hkL, hprej, fun hback => hne ?_, hlatest⟩
    have := hK4 _ (valid_conf hrun j hjL).1 _ (valid_conf hrun k hkL).1 (by rw [hprej]) hback hstay
    rw [← hej, this]
  choose! f hf using hw
  have hBle : B.card ≤ Ex.card := by
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      obtain ⟨hjL, -, hsj, -, hpre, hexit, -⟩ := hf k hk
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range, hEx]
      exact ⟨hjL, hjL, hsj, hexit⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      replace hk₁ := Finset.mem_coe.1 hk₁
      replace hk₂ := Finset.mem_coe.1 hk₂
      obtain ⟨hjL₁, hj₁, -, hkL₁, hpre₁, -, hlat₁⟩ := hf k₁ hk₁
      obtain ⟨hjL₂, hj₂, -, hkL₂, hpre₂, -, hlat₂⟩ := hf k₂ hk₂
      have hc₁ := isChange_iff.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hk₁).1).2
      have hc₂ := isChange_iff.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hk₂).1).2
      obtain ⟨_, hs₁, _⟩ := hc₁
      obtain ⟨_, hs₂, _⟩ := hc₂
      have hpre : ss[k₁].act.pre = ss[k₂].act.pre := by
        have : ss[f k₁].act.pre = ss[f k₂].act.pre := by simp only [heq]
        rw [hpre₁, hpre₂] at this; exact this
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hlat₂ k₁ hkL₁ (by rw [← heq]; exact hj₁) hlt ⟨hs₁, hpre⟩
      · exact hlat₁ k₂ hkL₂ (by rw [heq]; exact hj₂) hlt ⟨hs₂, hpre.symm⟩
  have h8 : 8 * n * n = 2 * (4 * n * n) := by ring
  have hgoal : choiceChanges ss = Ch.card := rfl
  omega

/-- **Corollary K4 for plans.**  If every literal has at most one successor in its own strongly
connected component (and there are no self-flips), every solvable task has a plan of length
`≤ (3n + 8n² + 1)·(Q n + 1)`. -/
theorem plan_bound_K4 {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π)
    (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) (hK4 : K4 T) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (3 * n + 8 * n * n + 1) * (Q n + 1) := by
  obtain ⟨P₀, ss, h, hplan, hlen⟩ := plan_bound hπ hflip
  have := choiceChanges_le_K4 h hK4
  refine ⟨_, hplan, ?_⟩
  simp only [List.length_map]
  calc ss.length ≤ (3 * n + choiceChanges ss + 1) * (Q n + 1) := hlen
    _ ≤ (3 * n + 8 * n * n + 1) * (Q n + 1) := Nat.mul_le_mul_right _ (by omega)

/-! ### Corollary K5: K3 and K4 combined -/

/-- **K5**: if a literal has two different successors inside its own strongly connected component,
its twin lies on no cycle.  K3 and K4 are special cases. -/
def K5 (T : Task n) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → LReach T a.eff a.pre → LReach T b.eff b.pre →
    a.eff ≠ b.eff → Acyclic T a.pre.neg

/-- **Corollary K5 (count).**  Under K5 a shortest solution has at most `12n²` literal-level choice
changes: changes involving an exit are charged to exit moves (twice), the others to moves out of
the acyclic twin (convoy lemma, as in K3). -/
theorem choiceChanges_le_K5 {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) (hK5 : K5 T) :
    choiceChanges ss ≤ 12 * n * n := by
  classical
  have hrun := h.1.2
  set Ch := (Finset.range ss.length).filter (fun k => isChange ss k = true) with hCh
  set Ex := (Finset.range ss.length).filter (fun j => ∃ hj : j < ss.length, ss[j].split = false ∧
    ¬ LReach T ss[j].act.eff ss[j].act.pre) with hEx
  have hEx_le : Ex.card ≤ 4 * n * n := by
    have := exitDeps_total h
    unfold exitDeps at this; exact this
  have hAc_le := acycDeps_total h
  -- the latest previous move out of the literal of a change
  have hprev : ∀ k ∈ Ch, ∃ j, ∃ hj : j < ss.length, j < k ∧ ss[j].split = false ∧
      (∃ hk : k < ss.length, ss[j].act.pre = ss[k].act.pre ∧ ss[j].act.eff ≠ ss[k].act.eff ∧
        ∀ i (hi : i < ss.length), j < i → i < k → ¬ (ss[i].split = false ∧ ss[i].act.pre = ss[k].act.pre)) := by
    intro k hk
    obtain ⟨_, hc⟩ := Finset.mem_filter.1 hk
    obtain ⟨hkL, hs, e, he, hne⟩ := isChange_iff.1 hc
    set l := ss[k].act.pre with hl
    obtain ⟨j₀, hj₀, hj₀k, hsj₀, hprej₀, _⟩ := exitAt_witness k l e he
    let Pj : ℕ → Prop := fun j => j < k ∧ ∃ hj : j < ss.length, ss[j].split = false ∧ ss[j].act.pre = l
    obtain ⟨hjk, hjL, hsj, hprej⟩ : Pj (Nat.findGreatest Pj k) :=
      Nat.findGreatest_spec (m := j₀) (by omega) ⟨hj₀k, hj₀, hsj₀, hprej₀⟩
    set j := Nat.findGreatest Pj k with hjdef
    have hlatest : ∀ i (hi : i < ss.length), j < i → i < k → ¬ (ss[i].split = false ∧ ss[i].act.pre = l) := by
      intro i hi h1 h2 hc'
      have := Nat.le_findGreatest (P := Pj) (m := i) (n := k) (by omega) ⟨h2, hi, hc'.1, hc'.2⟩
      rw [← hjdef] at this
      omega
    have hexj : exitAt ss k l = some ss[j].act.eff := exitAt_latest hjL hsj hprej k hjk hlatest
    rw [he] at hexj
    have hej : ss[j].act.eff = e := (Option.some_inj.1 hexj).symm
    exact ⟨j, hjL, hjk, hsj, hkL, hprej, by rw [hej]; exact hne, hlatest⟩
  choose! f hf using hprev
  -- three kinds of changes
  set A := Ch.filter (fun k => ∃ hk : k < ss.length, ¬ LReach T ss[k].act.eff ss[k].act.pre) with hA
  set R := Ch.filter (fun k => ¬ ∃ hk : k < ss.length, ¬ LReach T ss[k].act.eff ss[k].act.pre) with hR
  set B := R.filter (fun k => ∃ hj : f k < ss.length, ¬ LReach T ss[f k].act.eff ss[f k].act.pre) with hB
  set C := R.filter (fun k => ¬ ∃ hj : f k < ss.length, ¬ LReach T ss[f k].act.eff ss[f k].act.pre) with hC
  have h1 : Ch.card = A.card + R.card := (Finset.card_filter_add_card_filter_not _).symm
  have h2 : R.card = B.card + C.card := (Finset.card_filter_add_card_filter_not _).symm
  have hAle : A.card ≤ Ex.card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hkCh, hkL, hex⟩ := Finset.mem_filter.1 hk
    obtain ⟨_, hc⟩ := Finset.mem_filter.1 hkCh
    obtain ⟨_, hs, _⟩ := isChange_iff.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hkL, hkL, hs, hex⟩
  -- `f` is injective on changes
  have hinj : Set.InjOn f Ch := by
    intro k₁ hk₁ k₂ hk₂ heq
    replace hk₁ := Finset.mem_coe.1 hk₁
    replace hk₂ := Finset.mem_coe.1 hk₂
    obtain ⟨hjL₁, hj₁, -, hkL₁, hpre₁, -, hlat₁⟩ := hf k₁ hk₁
    obtain ⟨hjL₂, hj₂, -, hkL₂, hpre₂, -, hlat₂⟩ := hf k₂ hk₂
    obtain ⟨_, hs₁, _⟩ := isChange_iff.1 (Finset.mem_filter.1 hk₁).2
    obtain ⟨_, hs₂, _⟩ := isChange_iff.1 (Finset.mem_filter.1 hk₂).2
    have hpre : ss[k₁].act.pre = ss[k₂].act.pre := by
      have : ss[f k₁].act.pre = ss[f k₂].act.pre := by simp only [heq]
      rw [hpre₁, hpre₂] at this; exact this
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hlat₂ k₁ hkL₁ (by rw [← heq]; exact hj₁) hlt ⟨hs₁, hpre⟩
    · exact hlat₁ k₂ hkL₂ (by rw [heq]; exact hj₂) hlt ⟨hs₂, hpre.symm⟩
  have hBle : B.card ≤ Ex.card := by
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      obtain ⟨hkR, hjL, hexit⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
      obtain ⟨_, -, hsj, -⟩ := hf k (Finset.mem_filter.1 hkR).1
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range, hEx]
      exact ⟨hjL, hjL, hsj, hexit⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      exact hinj (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hk₁)).1).1)
        (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hk₂)).1).1) heq
  -- the internal changes: the twin is acyclic, charge them as in K3
  have hCle : C.card ≤ acycDeps T ss ss.length := by
    unfold acycDeps
    have hw : ∀ k ∈ C, ∃ d, ∃ hd : d < ss.length, d < k ∧ ss[d].split = false ∧
        (∃ hk : k < ss.length, ss[d].act.pre = ss[k].act.pre.neg ∧ Acyclic T ss[k].act.pre.neg ∧
          ∀ j (hj : j < ss.length), j < k → ss[j].split = false → ss[j].act.pre = ss[k].act.pre → j < d) := by
      intro k hk
      obtain ⟨hkR, hnexj⟩ := Finset.mem_filter.1 hk
      obtain ⟨hkCh, hnexk⟩ := Finset.mem_filter.1 hkR
      obtain ⟨_, hc⟩ := Finset.mem_filter.1 hkCh
      obtain ⟨hkL, hs, e, he, hne⟩ := isChange_iff.1 hc
      obtain ⟨d, hdL, hdk, hsd, hpred, hlat⟩ := change_witness h hflip hkL hs he
      obtain ⟨hjL, _, _, _, hprej, hnej, _⟩ := hf k hkCh
      have hstk : LReach T ss[k].act.eff ss[k].act.pre := by
        by_contra hc'; exact hnexk ⟨hkL, hc'⟩
      have hstj : LReach T ss[f k].act.eff ss[f k].act.pre := by
        by_contra hc'; exact hnexj ⟨hjL, hc'⟩
      have hacyc := hK5 _ (valid_conf hrun (f k) hjL).1 _ (valid_conf hrun k hkL).1 hprej hstj hstk hnej
      rw [hprej] at hacyc
      exact ⟨d, hdL, hdk, hsd, hkL, hpred, hacyc, hlat⟩
    choose! g hg using hw
    apply Finset.card_le_card_of_injOn g
    · intro k hk
      obtain ⟨hdL, -, hsd, hkL, hpred, hacyc, -⟩ := hg k (Finset.mem_coe.1 hk)
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range]
      exact ⟨hdL, hdL, hsd, by rw [hpred]; exact hacyc⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      replace hk₁ := Finset.mem_coe.1 hk₁
      replace hk₂ := Finset.mem_coe.1 hk₂
      obtain ⟨hdL₁, hd₁, hs₁, hkL₁, hpre₁, -, hlat₁⟩ := hg k₁ hk₁
      obtain ⟨hdL₂, hd₂, hs₂, hkL₂, hpre₂, -, hlat₂⟩ := hg k₂ hk₂
      have hc₁ := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hk₁).1).1).2
      have hc₂ := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hk₂).1).1).2
      obtain ⟨_, hsplit₁, _⟩ := isChange_iff.1 hc₁
      obtain ⟨_, hsplit₂, _⟩ := isChange_iff.1 hc₂
      have hpre : ss[k₁].act.pre = ss[k₂].act.pre := by
        have h1 : ss[g k₁].act.pre = ss[g k₂].act.pre := by simp only [heq]
        rw [hpre₁, hpre₂] at h1
        simpa using congrArg Lit.neg h1
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := hlat₂ k₁ hkL₁ hlt hsplit₁ hpre
        rw [heq] at hd₁; omega
      · have := hlat₁ k₂ hkL₂ hlt hsplit₂ hpre.symm
        rw [← heq] at hd₂; omega
  have h12 : 12 * n * n = 4 * n * n + 4 * n * n + 4 * n * n := by ring
  have hgoal : choiceChanges ss = Ch.card := rfl
  omega

/-- **Corollary K5 for plans.** -/
theorem plan_bound_K5 {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π)
    (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) (hK5 : K5 T) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (3 * n + 12 * n * n + 1) * (Q n + 1) := by
  obtain ⟨P₀, ss, h, hplan, hlen⟩ := plan_bound hπ hflip
  have := choiceChanges_le_K5 h hflip hK5
  refine ⟨_, hplan, ?_⟩
  simp only [List.length_map]
  calc ss.length ≤ (3 * n + choiceChanges ss + 1) * (Q n + 1) := hlen
    _ ≤ (3 * n + 12 * n * n + 1) * (Q n + 1) := Nat.mul_le_mul_right _ (by omega)

end STRIPS.OneOne
