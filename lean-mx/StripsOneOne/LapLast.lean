import StripsOneOne.Lap
import StripsOneOne.Restrict
import StripsOneOne.ConjD

/-!
# LapStar reduces to windows that end the run (HANDOFF.md §30, core reduction ★★)

A LapStar window `(a, g)` only looks at the steps up to `g`: token names (`tokAt`), novelty
(`IsNov`) and the causal order (`CLe`) below `g` do not change when the run is cut after `g`
(`tokAt_take`, `isNov_take`, `cLe_take`).  The cut run is Φ-minimal for its own end configuration
(`phiMin_prefix`).  So LapStar for every Φ-minimal solution follows from LapStar for the windows
whose second departure is the **last** step of a Φ-minimal solution (`lapStar_of_last`).
-/

namespace STRIPS.OneOne

variable {n : ℕ} {r : Bool}

/-- LapStar for the windows that end with the last step of the run. -/
def LapStarLast (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ a g (ha : a < ss.length) (hg : g < ss.length), g + 1 = ss.length → a < g →
    ss[a].split = false → ss[g].split = false → ss[a].act.pre = ss[g].act.pre →
    tokAt r P₀ ss a ss[a].act.pre = tokAt r P₀ ss g ss[g].act.pre →
    (∀ j (hj : j < ss.length), a < j → j < g → ss[j].split = false →
      ss[j].act.pre = ss[g].act.pre → tokAt r P₀ ss j ss[j].act.pre ≠ tokAt r P₀ ss g ss[g].act.pre) →
    ∃ f, IsNov r P₀ ss f ∧ CLe ss f g ∧
      ∀ j (hj : j < ss.length), j < a → ss[j].Touches ss[a].act.pre.var → ¬ CLe ss f j

lemma tokAt_take (P₀ : Finset (Lit n)) (ss : List (Step n)) {m : ℕ} :
    ∀ k, k ≤ m → ∀ l, tokAt r P₀ (ss.take m) k l = tokAt r P₀ ss k l
  | 0, _, l => rfl
  | k + 1, hk, l => by
    have ih := tokAt_take (m := m) P₀ ss k (by omega)
    by_cases hkL : k < ss.length
    · have hkT : k < (ss.take m).length := by simp; omega
      have he : (ss.take m)[k] = ss[k] := List.getElem_take
      simp only [tokAt, hkT, hkL, dite_true, he, ih]
    · have hkT : ¬ k < (ss.take m).length := by simp; omega
      simp only [tokAt, hkT, hkL, dite_false, ih]

lemma isNov_take (P₀ : Finset (Lit n)) (ss : List (Step n)) {m f : ℕ} (hf : f < m) :
    IsNov r P₀ (ss.take m) f ↔ IsNov r P₀ ss f := by
  have hT : ∀ j, j < m → ((ss.take m).length > j ↔ ss.length > j) := by
    intro j hj; simp; omega
  constructor
  · rintro (⟨hk, hs, hfd⟩ | ⟨hk, hs⟩)
    · have hkL : f < ss.length := (hT f hf).1 hk
      refine Or.inl ⟨hkL, by rwa [List.getElem_take] at hs, fun j hj hjf hjs hpre => ?_⟩
      have hjT : j < (ss.take m).length := (hT j (by omega)).2 hj
      have := hfd j hjT hjf (by rwa [List.getElem_take]) (by simpa [List.getElem_take] using hpre)
      simpa [List.getElem_take, tokAt_take (m := m) P₀ ss j (by omega),
        tokAt_take (m := m) P₀ ss f (by omega)] using this
    · exact Or.inr ⟨(hT f hf).1 hk, by rwa [List.getElem_take] at hs⟩
  · rintro (⟨hk, hs, hfd⟩ | ⟨hk, hs⟩)
    · have hkT : f < (ss.take m).length := (hT f hf).2 hk
      refine Or.inl ⟨hkT, by rwa [List.getElem_take], fun j hj hjf hjs hpre => ?_⟩
      have hjL : j < ss.length := (hT j (by omega)).1 hj
      have := hfd j hjL hjf (by rwa [List.getElem_take] at hjs)
        (by simpa [List.getElem_take] using hpre)
      simpa [List.getElem_take, tokAt_take (m := m) P₀ ss j (by omega),
        tokAt_take (m := m) P₀ ss f (by omega)] using this
    · exact Or.inr ⟨(hT f hf).2 hk, by rwa [List.getElem_take]⟩

lemma dep_take {ss : List (Step n)} {m i j : ℕ} (hj : j < m) : Dep (ss.take m) i j ↔ Dep ss i j := by
  constructor
  · rintro ⟨hij, hi, hj', h⟩
    refine ⟨hij, by simp at hi; omega, by simp at hj'; omega, ?_⟩
    simpa [List.getElem_take] using h
  · rintro ⟨hij, hi, hj', h⟩
    refine ⟨hij, by simp; omega, by simp; omega, ?_⟩
    simpa [List.getElem_take] using h

lemma cLe_take {ss : List (Step n)} {m i j : ℕ} (hj : j < m) : CLe (ss.take m) i j ↔ CLe ss i j := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail h₁ h₂ ih =>
      have hc : _ := h₂.1
      exact (ih (by omega)).tail ((dep_take hj).1 h₂)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail h₁ h₂ ih =>
      have hc : _ := h₂.1
      exact (ih (by omega)).tail ((dep_take hj).2 h₂)

/-- **LapStar reduces to windows that end the run.** -/
theorem lapStar_of_last
    (hL : ∀ (T' : Task n) P ss', (∀ a ∈ T'.acts, a.pre.var ≠ a.eff.var) → PhiMin T' P ss' →
      LapStarLast r P ss')
    {T : Task n} (hnf : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) {P₀ : Finset (Lit n)}
    {ss : List (Step n)} (h : PhiMin T P₀ ss) :
    LapStar r P₀ ss := by
  classical
  intro a g ha hg hag hsa hsg hpre htok hcons
  set m := g + 1 with hm
  have hsplit : ss = ss.take m ++ ss.drop m := (List.take_append_drop m ss).symm
  obtain ⟨R, hR, -⟩ := tgRun_append.1 (hsplit ▸ h.1.1.2)
  have hlen : (ss.take m).length = m := by simp; omega
  have hcR : Consistent R := by
    have := consistent_conf hR (consistent_of_subset_lits h.1.1.1) _ le_rfl
    rwa [conf_length hR] at this
  have hQ : ∀ l ∈ R, l.neg ∉ R := fun l hl hn => Lit.neg_ne l (hcR _ hn _ hl rfl)
  have hΦ := phiMin_prefix (l₂ := ss.drop m) (by rw [← hsplit]; exact h) hR hQ
  have hgT : g < (ss.take m).length := by omega
  have haT : a < (ss.take m).length := by omega
  have e : ∀ j (hj : j < ss.length), j < m → ∀ hj' : j < (ss.take m).length,
      (ss.take m)[j] = ss[j] := fun j _ _ _ => List.getElem_take
  have tk : ∀ j, j ≤ m → ∀ l, tokAt r P₀ (ss.take m) j l = tokAt r P₀ ss j l :=
    tokAt_take P₀ ss
  obtain ⟨f, hf, hfg, hfa⟩ := hL (T.withGoal R hQ) _ _ hnf hΦ a g haT hgT (by omega) hag
    (by rw [e a ha (by omega)]; exact hsa) (by rw [e g hg (by omega)]; exact hsg)
    (by rw [e a ha (by omega), e g hg (by omega)]; exact hpre)
    (by rw [e a ha (by omega), e g hg (by omega), tk a (by omega), tk g (by omega)]; exact htok)
    (fun j hj h1 h2 hs hp => by
      have hjL : j < ss.length := by omega
      rw [e j hjL (by omega), e g hg (by omega), tk j (by omega), tk g (by omega)]
      rw [e j hjL (by omega)] at hs
      rw [e j hjL (by omega), e g hg (by omega)] at hp
      exact hcons j hjL h1 h2 hs hp)
  have hfm : f < m := by have := (cLe_take (by omega : g < m)).1 hfg |>.le; omega
  refine ⟨f, (isNov_take P₀ ss hfm).1 hf, (cLe_take (by omega)).1 hfg, fun j hj hja ht hc => ?_⟩
  have hjT : j < (ss.take m).length := by omega
  refine hfa j hjT hja (by rw [e j hj (by omega), e a ha (by omega)]; exact ht)
    ((cLe_take (by omega)).2 hc)

/-- **LapStar for the windows ending a Φ-minimal solution gives polynomial plans.** -/
theorem plan_bound_of_lapStarLast
    (hL : ∀ m (T : Task m) P ss, (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → PhiMin T P ss →
      LapStarLast r P ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (1 + 2 * (2 * (3 * n) * (2 * (3 * n) + 1))) * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n) :=
  plan_bound_of_lapStar (r := r) (fun m T' π' hnf hπ' => by
    obtain ⟨P₀, ss, h⟩ := exists_phiMin hπ'
    exact ⟨P₀, ss, h.1, lapStar_of_last (hL m) hnf h⟩) hπ

end STRIPS.OneOne
