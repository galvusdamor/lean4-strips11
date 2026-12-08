import StripsOneOne.PolyClasses

/-!
# Corollary K3: twins of branching literals off cycles

`Edge T x y`: some action `x → y`.  A literal is *acyclic* if it lies on no cycle of this graph.
`acycPot T x` is the number of acyclic literals reachable from `x`.  Along a move it never grows
and it drops when an acyclic literal is left; a split adds at most `2n`.  Hence a run makes at
most `4n²` moves out of acyclic literals (`card_acyclic_departures_le`).

If the twin of every branching literal is acyclic, every literal-level choice change at `l` is
preceded (after the previous departure from `l`) by a departure from the acyclic literal `¬l`
(convoy lemma), injectively.  Hence `choiceChanges ≤ 4n²` and plans are polynomial.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- An edge of the literal graph. -/
def Edge (T : Task n) (x y : Lit n) : Prop := ∃ a ∈ T.acts, a.pre = x ∧ a.eff = y

/-- Reachability in the literal graph. -/
def LReach (T : Task n) : Lit n → Lit n → Prop := Relation.ReflTransGen (Edge T)

/-- A literal on no cycle of the literal graph. -/
def Acyclic (T : Task n) (x : Lit n) : Prop := ∀ y, Edge T x y → ¬ LReach T y x

open Classical in
/-- The number of acyclic literals reachable from `x`. -/
noncomputable def acycPot (T : Task n) (x : Lit n) : ℕ :=
  (Finset.univ.filter (fun z => LReach T x z ∧ Acyclic T z)).card

lemma acycPot_le (T : Task n) (x : Lit n) : acycPot T x ≤ 2 * n := by
  classical
  unfold acycPot
  calc _ ≤ (Finset.univ : Finset (Lit n)).card := Finset.card_filter_le _ _
    _ = 2 * n := by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

lemma acycPot_mono {T : Task n} {x y : Lit n} (h : Edge T x y) : acycPot T y ≤ acycPot T x := by
  classical
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact ⟨Relation.ReflTransGen.head h hz.1, hz.2⟩

lemma acycPot_lt {T : Task n} {x y : Lit n} (h : Edge T x y) (hx : Acyclic T x) :
    acycPot T y < acycPot T x := by
  classical
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨Relation.ReflTransGen.head h hz.1, hz.2⟩
  · have hxm : x ∈ Finset.univ.filter (fun z => LReach T x z ∧ Acyclic T z) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Relation.ReflTransGen.refl, hx⟩
    have := hsub hxm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hx y h this.1

/-- The potential of a configuration. -/
noncomputable def confPot (T : Task n) (C : Finset (Lit n)) : ℕ := ∑ x ∈ C, acycPot T x

open Classical in
/-- The number of moves out of acyclic literals among the first `k` steps. -/
noncomputable def acycDeps (T : Task n) (ss : List (Step n)) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => ∃ hj : j < ss.length, ss[j].split = false ∧
    Acyclic T ss[j].act.pre)).card

open Classical in
/-- The number of splits among the first `k` steps. -/
noncomputable def numSplits (ss : List (Step n)) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => ∃ hj : j < ss.length, ss[j].split = true)).card

/-- Potential accounting: departures from acyclic literals are paid by the initial potential
and by splits. -/
theorem acycDeps_le {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (hrun : TGRun T P ss Q) :
    ∀ k ≤ ss.length, confPot T (conf P ss k) + acycDeps T ss k ≤
      confPot T P + 2 * n * numSplits ss k := by
  classical
  intro k hk
  induction k with
  | zero => simp [acycDeps, numSplits]
  | succ k ih =>
    have hkL : k < ss.length := by omega
    have ih : ∑ x ∈ conf P ss k, acycPot T x + acycDeps T ss k ≤
        ∑ x ∈ P, acycPot T x + 2 * n * numSplits ss k := ih (by omega)
    have hval := (valid_conf hrun k hkL).2
    have hact := (valid_conf hrun k hkL).1
    have hedge : Edge T ss[k].act.pre ss[k].act.eff := ⟨_, hact, rfl, rfl⟩
    have hnot := Step.eff_notMem_base hval
    have hcs : acycDeps T ss (k + 1) = acycDeps T ss k +
        (if ss[k].split = false ∧ Acyclic T ss[k].act.pre then 1 else 0) := by
      unfold acycDeps
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hc : ss[k].split = false ∧ Acyclic T ss[k].act.pre
      · rw [if_pos ⟨hkL, hc⟩, if_pos hc, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg (by rintro ⟨_, h'⟩; exact hc h'), if_neg hc, Nat.add_zero]
    have hns : numSplits ss (k + 1) = numSplits ss k + (if ss[k].split = true then 1 else 0) := by
      unfold numSplits
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hc : ss[k].split = true
      · rw [if_pos ⟨hkL, hc⟩, if_pos hc, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg (by rintro ⟨_, h'⟩; exact hc h'), if_neg hc, Nat.add_zero]
    rw [hcs, hns, conf_succ P ss k hkL]
    unfold confPot at ih ⊢
    rw [Step.next, Finset.sum_insert hnot]
    by_cases hs : ss[k].split = true
    · have hb : ss[k].base (conf P ss k) = conf P ss k := by simp [Step.base, hs]
      have hc : ¬ (ss[k].split = false ∧ Acyclic T ss[k].act.pre) := by
        rintro ⟨h', _⟩; rw [hs] at h'; cases h'
      rw [hb, if_neg hc, if_pos hs]
      have := acycPot_le T ss[k].act.eff
      rw [Nat.mul_add]
      omega
    · have hs' : ss[k].split = false := by simpa using hs
      have hb : ss[k].base (conf P ss k) = (conf P ss k).erase ss[k].act.pre := by
        simp [Step.base, hs']
      rw [hb, if_neg hs, Nat.add_zero]
      have hsum : acycPot T ss[k].act.pre + ∑ x ∈ (conf P ss k).erase ss[k].act.pre, acycPot T x =
          ∑ x ∈ conf P ss k, acycPot T x := Finset.add_sum_erase _ _ hval.1
      by_cases hac : Acyclic T ss[k].act.pre
      · have := acycPot_lt hedge hac
        rw [if_pos ⟨hs', hac⟩]
        omega
      · have := acycPot_mono hedge
        rw [if_neg (fun h' => hac h'.2)]
        omega

/-- At most `4n²` moves out of acyclic literals. -/
theorem acycDeps_total {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss) :
    acycDeps T ss ss.length ≤ 4 * n * n := by
  classical
  have hrun := h.1.2
  have h1 := acycDeps_le hrun ss.length le_rfl
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  have hP : confPot T P₀ ≤ n * (2 * n) := by
    unfold confPot
    calc ∑ x ∈ P₀, acycPot T x ≤ ∑ _x ∈ P₀, 2 * n := Finset.sum_le_sum (fun x _ => acycPot_le T x)
      _ = P₀.card * (2 * n) := by simp
      _ ≤ n * (2 * n) := Nat.mul_le_mul_right _ (by simpa using card_le_of_consistent (hcons 0 (by omega)))
  have hsp : numSplits ss ss.length ≤ n := by
    have := card_conf hrun ss.length le_rfl
    have := card_le_of_consistent (hcons ss.length le_rfl)
    unfold numSplits; omega
  have : 2 * n * numSplits ss ss.length ≤ 2 * n * n := Nat.mul_le_mul_left _ hsp
  nlinarith

/-- A literal that disappears was left by a move. -/
lemma left_of_mem {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (hrun : TGRun T P ss Q)
    {x : Lit n} : ∀ a b, a ≤ b → b ≤ ss.length → x ∈ conf P ss a → x ∉ conf P ss b →
      ∃ d, ∃ hd : d < ss.length, a ≤ d ∧ d < b ∧ ss[d].split = false ∧ ss[d].act.pre = x := by
  intro a b hab hb hxa hxb
  induction b, hab using Nat.le_induction with
  | base => exact absurd hxa hxb
  | succ b hab ih =>
    have hbL : b < ss.length := by omega
    by_cases hx : x ∈ conf P ss b
    · rw [conf_succ P ss b hbL, Step.next, Finset.mem_insert, not_or] at hxb
      have hnb := hxb.2
      by_cases hs : ss[b].split = true
      · simp only [Step.base, hs, if_true] at hnb; exact absurd hx hnb
      · have hs' : ss[b].split = false := by simpa using hs
        simp only [Step.base, hs', Bool.false_eq_true, if_false, Finset.mem_erase, not_and] at hnb
        have hpre : ss[b].act.pre = x := by
          by_contra hne; exact hnb (Ne.symm hne) hx
        exact ⟨b, hbL, hab, by omega, hs', hpre⟩
    · obtain ⟨d, hd, h1, h2, h3⟩ := ih (by omega) hx
      exact ⟨d, hd, h1, by omega, h3⟩

/-- **The witness of a choice change.**  A literal-level choice change at `l` (step `k`) is
preceded by a move out of `¬l` that comes after every earlier move out of `l`. -/
lemma change_witness {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) {k : ℕ} (hk : k < ss.length)
    (hs : ss[k].split = false) {e : Lit n} (he : exitAt ss k ss[k].act.pre = some e) :
    ∃ d, ∃ hd : d < ss.length, d < k ∧ ss[d].split = false ∧ ss[d].act.pre = ss[k].act.pre.neg ∧
      ∀ j (hj : j < ss.length), j < k → ss[j].split = false → ss[j].act.pre = ss[k].act.pre → j < d := by
  classical
  have hrun := h.1.2
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  set l := ss[k].act.pre with hl
  obtain ⟨j₀, hj₀, hj₀k, hsj₀, hprej₀, _⟩ := exitAt_witness k l e he
  -- the latest move out of `l` before `k`
  let Pj : ℕ → Prop := fun j => j < k ∧ ∃ hj : j < ss.length, ss[j].split = false ∧ ss[j].act.pre = l
  have hPj₀ : Pj j₀ := ⟨hj₀k, hj₀, hsj₀, hprej₀⟩
  set j := Nat.findGreatest Pj k with hjdef
  obtain ⟨hjk, hjL, hsj, hprej⟩ : Pj j := Nat.findGreatest_spec (m := j₀) (by omega) hPj₀
  have hlatest : ∀ j' (hj' : j' < ss.length), j' < k → ss[j'].split = false → ss[j'].act.pre = l → j' ≤ j :=
    fun j' hj' h1 h2 h3 => Nat.le_findGreatest (by omega) ⟨h1, hj', h2, h3⟩
  -- `l` is left at `j` and occupied again at `k`
  have hvj : ss[j].act.pre.var ≠ ss[j].act.eff.var := hflip _ (valid_conf hrun j hjL).1
  have hlj : l ∈ conf P₀ ss j := hprej ▸ (valid_conf hrun j hjL).2.1
  have hlj1 : l ∉ conf P₀ ss (j + 1) := by
    rw [conf_succ P₀ ss j hjL, Step.next, Finset.mem_insert, not_or]
    refine ⟨fun h' => hvj (by rw [hprej, h']), ?_⟩
    simp [Step.base, hsj, hprej]
  have hlk : l ∈ conf P₀ ss k := (valid_conf hrun k hk).2.1
  -- the first entry into the variable of `l` after `j`
  have hex : ∃ i, j + 1 ≤ i ∧ i < k ∧ ∃ hi : i < ss.length, ss[i].act.eff.var = l.var := by
    obtain ⟨r, hr, h1, h2, h3⟩ := entered_of_mem hrun (j + 1) k (by omega) (by omega) hlj1 hlk
    exact ⟨r, h1, h2, hr, by rw [h3]⟩
  obtain ⟨hi1, hik, hiL, hiv⟩ := Nat.find_spec hex
  set i := Nat.find hex with hidef
  -- by the convoy lemma it enters `¬l`
  have hine : ss[i].act.eff ≠ l := by
    intro heq
    apply convoy h (a := j) (j := i) (by omega) hiL hlj _ heq
    intro i' hi' h1 h2 hv
    rcases Nat.lt_or_ge j i' with h3 | h3
    · exact Nat.find_min hex (show i' < i by omega) ⟨h3, by omega, hi', hv⟩
    · have : i' = j := by omega
      subst this; exact hvj (by rw [hprej, hv])
  have hineg : ss[i].act.eff = l.neg := by
    rcases Lit.eq_or_eq_neg_of_var_eq hiv.symm with h1 | h1
    · exact absurd h1 hine
    · exact h1
  have hneg1 : l.neg ∈ conf P₀ ss (i + 1) := by
    rw [conf_succ P₀ ss i hiL, Step.next, hineg]; exact Finset.mem_insert_self _ _
  have hl1 : l ∉ conf P₀ ss (i + 1) := fun hm =>
    Lit.neg_ne l (hcons (i + 1) (by omega) _ hneg1 _ hm rfl)
  -- `l` is entered again at `r`, before which `¬l` must have been left
  obtain ⟨r, hrL, hir, hrk, hre⟩ := entered_of_mem hrun (i + 1) k (by omega) (by omega) hl1 hlk
  have hnegr : l.neg ∉ conf P₀ ss r := by
    intro hm
    have hv := (valid_conf hrun r hrL).2
    have hvr : ss[r].act.pre.var ≠ ss[r].act.eff.var := hflip _ (valid_conf hrun r hrL).1
    have hpr : ss[r].act.pre ≠ l.neg := fun h' => hvr (by rw [h', hre]; rfl)
    have hb : l.neg ∈ ss[r].base (conf P₀ ss r) := by
      unfold Step.base; split
      · exact hm
      · exact Finset.mem_erase.2 ⟨Ne.symm hpr, hm⟩
    exact hv.2 _ hb (by rw [hre]; rfl)
  obtain ⟨d, hdL, hd1, hd2, hsd, hpred⟩ := left_of_mem hrun (i + 1) r (by omega) (by omega) hneg1 hnegr
  refine ⟨d, hdL, by omega, hsd, hpred, fun j' hj' h1 h2 h3 => ?_⟩
  have := hlatest j' hj' h1 h2 h3
  omega

/-- **Corollary K3 (count).**  If the twin of every branching literal is acyclic, a shortest
solution has at most `4n²` literal-level choice changes. -/
theorem choiceChanges_le_K3 {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    (hK3 : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → Acyclic T a.pre.neg) :
    choiceChanges ss ≤ 4 * n * n := by
  classical
  have hrun := h.1.2
  refine le_trans ?_ (acycDeps_total h)
  unfold choiceChanges acycDeps
  have hw : ∀ k ∈ (Finset.range ss.length).filter (fun k => isChange ss k = true),
      ∃ d, ∃ hd : d < ss.length, d < k ∧ ss[d].split = false ∧
        (∃ hk : k < ss.length, ss[d].act.pre = ss[k].act.pre.neg ∧ Acyclic T ss[k].act.pre.neg ∧
          ∀ j (hj : j < ss.length), j < k → ss[j].split = false → ss[j].act.pre = ss[k].act.pre → j < d) := by
    intro k hk
    obtain ⟨-, hc⟩ := Finset.mem_filter.1 hk
    obtain ⟨hkL, hs, e, he, hne⟩ := isChange_iff.1 hc
    obtain ⟨d, hdL, hdk, hsd, hpred, hlat⟩ := change_witness h hflip hkL hs he
    obtain ⟨j₀, hj₀, _, _, hprej₀, heffj₀⟩ := exitAt_witness k _ e he
    have hacyc : Acyclic T ss[k].act.pre.neg := by
      have := hK3 _ (valid_conf hrun j₀ hj₀).1 _ (valid_conf hrun k hkL).1 hprej₀
        (fun h' => hne (by rw [← heffj₀, h']))
      rwa [hprej₀] at this
    exact ⟨d, hdL, hdk, hsd, hkL, hpred, hacyc, hlat⟩
  choose! f hf using hw
  apply Finset.card_le_card_of_injOn f
  · intro k hk
    obtain ⟨hdL, -, hsd, hkL, hpred, hacyc, -⟩ := hf k hk
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range]
    exact ⟨hdL, hdL, hsd, by rw [hpred]; exact hacyc⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    replace hk₁ := Finset.mem_coe.1 hk₁
    replace hk₂ := Finset.mem_coe.1 hk₂
    obtain ⟨hdL₁, hd₁, hs₁, hkL₁, hpre₁, -, hlat₁⟩ := hf k₁ hk₁
    obtain ⟨hdL₂, hd₂, hs₂, hkL₂, hpre₂, -, hlat₂⟩ := hf k₂ hk₂
    have hsk₁ := (isChange_iff.1 (Finset.mem_filter.1 hk₁).2)
    have hsk₂ := (isChange_iff.1 (Finset.mem_filter.1 hk₂).2)
    obtain ⟨_, hsplit₁, _⟩ := hsk₁
    obtain ⟨_, hsplit₂, _⟩ := hsk₂
    have hpre : ss[k₁].act.pre = ss[k₂].act.pre := by
      have h1 : ss[f k₁].act.pre = ss[f k₂].act.pre := by simp only [heq]
      rw [hpre₁, hpre₂] at h1
      simpa using congrArg Lit.neg h1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hlat₂ k₁ hkL₁ hlt hsplit₁ hpre
      rw [heq] at hd₁; omega
    · have := hlat₁ k₂ hkL₂ hlt hsplit₂ hpre.symm
      rw [← heq] at hd₂; omega

/-- **Corollary K3 for plans.**  If the twin of every branching literal lies on no cycle of the
literal graph (and there are no self-flips), every solvable task has a plan of length
`≤ (3n + 4n² + 1)·(Q n + 1)`. -/
theorem plan_bound_K3 {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π)
    (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    (hK3 : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → Acyclic T a.pre.neg) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (3 * n + 4 * n * n + 1) * (Q n + 1) := by
  obtain ⟨P₀, ss, h, hplan, hlen⟩ := plan_bound hπ hflip
  have := choiceChanges_le_K3 h hflip hK3
  refine ⟨_, hplan, ?_⟩
  simp only [List.length_map]
  calc ss.length ≤ (3 * n + choiceChanges ss + 1) * (Q n + 1) := hlen
    _ ≤ (3 * n + 4 * n * n + 1) * (Q n + 1) := Nat.mul_le_mul_right _ (by omega)

end STRIPS.OneOne
