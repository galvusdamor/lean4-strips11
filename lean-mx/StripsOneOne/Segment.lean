import StripsOneOne.Convoy
import StripsOneOne.MarkedGraph

/-!
# Segments along disjoint cycles are marked-graph runs (the core of Theorem K)

Let `A` be a set of actions forming disjoint cycles (preconditions pairwise distinct, effects
pairwise distinct, every effect is a precondition) without self-flips.  We build the marked graph
whose transitions are the actions of `A` and whose places are

* `occ l` and `free l` for every literal `l` on the cycles, and
* `turn l` ("the variable of `l` is empty and `l` is entered next") whenever both `l` and `¬l`
  lie on the cycles.

This file contains the construction and its basic properties.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- A set of actions forming disjoint cycles, without self-flips. -/
structure Cyclic (A : Finset (Act n)) : Prop where
  pre_inj : ∀ a ∈ A, ∀ b ∈ A, a.pre = b.pre → a = b
  eff_inj : ∀ a ∈ A, ∀ b ∈ A, a.eff = b.eff → a = b
  eff_pre : ∀ a ∈ A, ∃ b ∈ A, b.pre = a.eff
  noflip : ∀ a ∈ A, a.pre.var ≠ a.eff.var

/-- The literals on the cycles. -/
def cycLits (A : Finset (Act n)) : Finset (Lit n) := A.image Act.pre

namespace Cyclic

variable {A : Finset (Act n)} (hA : Cyclic A)
include hA

lemma exists_pre {l : Lit n} (hl : l ∈ cycLits A) : ∃ a ∈ A, a.pre = l := by
  simpa [cycLits] using hl

lemma eff_mem {a : Act n} (ha : a ∈ A) : a.eff ∈ cycLits A := by
  obtain ⟨b, hb, hbe⟩ := hA.eff_pre a ha
  exact Finset.mem_image.2 ⟨b, hb, hbe⟩

lemma exists_eff {l : Lit n} (hl : l ∈ cycLits A) : ∃ a ∈ A, a.eff = l := by
  classical
  -- `eff` maps `A` injectively into `cycLits A`, which has at most `|A|` elements
  have hinj : Set.InjOn Act.eff A := fun a ha b hb h => hA.eff_inj a ha b hb h
  have hcard : (cycLits A).card ≤ A.card := Finset.card_image_le
  have hsub : A.image Act.eff ⊆ cycLits A := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact hA.eff_mem ha
  have hcard' : (A.image Act.eff).card = A.card := Finset.card_image_of_injOn hinj
  have heq : A.image Act.eff = cycLits A :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq] at hl
  obtain ⟨a, ha, h⟩ := Finset.mem_image.1 hl
  exact ⟨a, ha, h⟩

end Cyclic

/-- The transitions: the actions of `A`. -/
abbrev Tr (A : Finset (Act n)) := {a : Act n // a ∈ A}

/-- The kinds of places. -/
inductive PK
  | occ | free | turn
  deriving DecidableEq

/-- A place is relevant if its literal is on the cycles (and, for `turn`, its twin as well). -/
abbrev Relevant (A : Finset (Act n)) : PK × Lit n → Prop
  | (.occ, l) => l ∈ cycLits A
  | (.free, l) => l ∈ cycLits A
  | (.turn, l) => l ∈ cycLits A ∧ l.neg ∈ cycLits A

/-- The places. -/
abbrev Pl (A : Finset (Act n)) := {p : PK × Lit n // Relevant A p}

namespace Cyclic

variable {A : Finset (Act n)} (hA : Cyclic A)

open Classical in
/-- The action leaving `l`. -/
noncomputable def preAct {l : Lit n} (hl : l ∈ cycLits A) : Tr A :=
  ⟨Classical.choose (hA.exists_pre hl), (Classical.choose_spec (hA.exists_pre hl)).1⟩

open Classical in
/-- The action entering `l`. -/
noncomputable def effAct {l : Lit n} (hl : l ∈ cycLits A) : Tr A :=
  ⟨Classical.choose (hA.exists_eff hl), (Classical.choose_spec (hA.exists_eff hl)).1⟩

lemma preAct_pre {l : Lit n} (hl : l ∈ cycLits A) : (hA.preAct hl).1.pre = l :=
  (Classical.choose_spec (hA.exists_pre hl)).2

lemma effAct_eff {l : Lit n} (hl : l ∈ cycLits A) : (hA.effAct hl).1.eff = l :=
  (Classical.choose_spec (hA.exists_eff hl)).2

lemma preAct_eq_iff {l : Lit n} (hl : l ∈ cycLits A) (t : Tr A) : hA.preAct hl = t ↔ t.1.pre = l := by
  constructor
  · rintro rfl; exact hA.preAct_pre hl
  · intro h
    apply Subtype.ext
    exact hA.pre_inj _ (hA.preAct hl).2 _ t.2 (by rw [hA.preAct_pre hl, h])

lemma effAct_eq_iff {l : Lit n} (hl : l ∈ cycLits A) (t : Tr A) : hA.effAct hl = t ↔ t.1.eff = l := by
  constructor
  · rintro rfl; exact hA.effAct_eff hl
  · intro h
    apply Subtype.ext
    exact hA.eff_inj _ (hA.effAct hl).2 _ t.2 (by rw [hA.effAct_eff hl, h])

/-- The marked graph of a cyclic action set. -/
noncomputable def net : MarkedGraph.Net (Tr A) (Pl A) where
  inT p := match p with
    | ⟨(.occ, _), h⟩ => hA.effAct h
    | ⟨(.free, _), h⟩ => hA.preAct h
    | ⟨(.turn, _), h⟩ => hA.preAct h.2
  outT p := match p with
    | ⟨(.occ, _), h⟩ => hA.preAct h
    | ⟨(.free, _), h⟩ => hA.effAct h
    | ⟨(.turn, _), h⟩ => hA.effAct h.1

open Classical in
/-- The marking of a configuration `C`; `θ x` is the polarity entered next on an empty variable. -/
noncomputable def mark (C : Finset (Lit n)) (θ : Fin n → Bool) : Pl A → ℕ
  | ⟨(.occ, l), _⟩ => if l ∈ C then 1 else 0
  | ⟨(.free, l), _⟩ => if l ∈ C then 0 else 1
  | ⟨(.turn, l), _⟩ => if l ∉ C ∧ l.neg ∉ C ∧ θ l.var = l.2 then 1 else 0

lemma lit_ext {l m : Lit n} (h1 : l.var = m.var) (h2 : l.2 = m.2) : l = m := Prod.ext h1 h2

lemma neg_snd (l : Lit n) : l.neg.2 = !l.2 := rfl

/-- **Forward step.**  A valid move along an action of `A` is an enabled firing of the marked
graph, and it produces the marking of the new configuration (for any polarity function that is
updated on the variable left and agrees elsewhere, except on the variable entered). -/
theorem fire_mark {C : Finset (Lit n)} (hC : Consistent C) {θ θ' : Fin n → Bool} (a : Tr A)
    (hpre : a.1.pre ∈ C) (hfree : Free (C.erase a.1.pre) a.1.eff.var)
    (hθ : θ a.1.eff.var = a.1.eff.2) (hθ' : θ' a.1.pre.var = !a.1.pre.2)
    (hθo : ∀ x, x ≠ a.1.pre.var → x ≠ a.1.eff.var → θ' x = θ x) :
    hA.net.Enabled (mark (A := A) C θ) a ∧
      hA.net.fire (mark (A := A) C θ) a = mark (A := A) (insert a.1.eff (C.erase a.1.pre)) θ' := by
  classical
  have hvar : a.1.pre.var ≠ a.1.eff.var := hA.noflip a.1 a.2
  have hne : a.1.eff ≠ a.1.pre := fun h => hvar (by rw [h])
  have heC : a.1.eff ∉ C := fun h => hfree a.1.eff (Finset.mem_erase.2 ⟨hne, h⟩) rfl
  have hneC : a.1.eff.neg ∉ C := by
    intro h
    have hne' : a.1.eff.neg ≠ a.1.pre := fun h' => hvar (by rw [← h']; rfl)
    exact hfree a.1.eff.neg (Finset.mem_erase.2 ⟨hne', h⟩) rfl
  have hnpC : a.1.pre.neg ∉ C := by
    intro h
    exact Lit.neg_ne a.1.pre (hC _ h _ hpre rfl)
  constructor
  · rintro ⟨⟨k, x⟩, hx⟩ hout
    cases k <;> simp only [net, mark] at hout ⊢
    · rw [hA.preAct_eq_iff] at hout; simp [← hout, hpre]
    · rw [hA.effAct_eq_iff] at hout; simp [← hout, heC]
    · rw [hA.effAct_eq_iff] at hout
      subst hout
      simp [heC, hneC, hθ]
  · funext ⟨⟨k, x⟩, hx⟩
    cases k <;> simp only [MarkedGraph.Net.fire, net, mark, hA.preAct_eq_iff, hA.effAct_eq_iff]
    · -- occ x
      by_cases h1 : x = a.1.pre
      · subst h1; simp [hpre, Finset.mem_insert, hne.symm, hne]
      · by_cases h2 : x = a.1.eff
        · subst h2; simp [heC, Ne.symm h1, hne]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2, Finset.mem_insert, Finset.mem_erase]
    · -- free x
      by_cases h1 : x = a.1.pre
      · subst h1; simp [hpre, Finset.mem_insert, hne.symm, hne]
      · by_cases h2 : x = a.1.eff
        · subst h2; simp [heC, Ne.symm h1, hne]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2, Finset.mem_insert, Finset.mem_erase]
    · -- turn x
      by_cases hx1 : x.var = a.1.eff.var
      · rcases Lit.eq_or_eq_neg_of_var_eq hx1.symm with h | h
        · subst h
          have : a.1.pre ≠ a.1.eff.neg := fun h' => hvar (by rw [h']; rfl)
          simp [heC, hneC, hθ, this]
        · subst h
          have h3 : a.1.pre ≠ a.1.eff.neg.neg := by simpa using hne.symm
          have h4 : a.1.eff ≠ a.1.eff.neg := (Lit.neg_ne _).symm
          simp [heC, hneC, h3, h4, Finset.mem_insert, hθ, neg_snd, hne.symm]
      · by_cases hx2 : x.var = a.1.pre.var
        · rcases Lit.eq_or_eq_neg_of_var_eq hx2.symm with h | h
          · subst h
            have h3 : a.1.eff ≠ a.1.pre := hne
            have h4 : a.1.pre ≠ a.1.pre.neg := (Lit.neg_ne _).symm
            simp [hpre, h3, h4, hθ', Finset.mem_insert]
          · subst h
            have h3 : a.1.eff ≠ a.1.pre.neg := fun h' => hvar (by rw [h']; rfl)
            simp [hpre, hnpC, h3, h3.symm, hθ', Finset.mem_insert, neg_snd, hne.symm]
        · -- the variable of `x` is untouched
          have hxe : x ≠ a.1.eff := fun h => hx1 (by rw [h])
          have hxp : x ≠ a.1.pre := fun h => hx2 (by rw [h])
          have hxe' : x.neg ≠ a.1.eff := fun h => hx1 (by rw [← h]; rfl)
          have hxp' : x.neg ≠ a.1.pre := fun h => hx2 (by rw [← h]; rfl)
          have hxe'' : a.1.eff ≠ x := Ne.symm hxe
          have hpx : a.1.pre ≠ x.neg := Ne.symm hxp'
          simp [Finset.mem_insert, Finset.mem_erase, hxe, hxp, hxe', hxp', hxe'', hpx,
            hθo x.var hx2 hx1]

/-! ### Backward direction: firings are token-game moves -/

/-- The place invariants: each literal is occupied or free, and each variable with both literals on
the cycles carries exactly one token on its turn circuit. -/
def Inv (M : Pl A → ℕ) : Prop :=
  (∀ l (h : l ∈ cycLits A), M ⟨(.occ, l), h⟩ + M ⟨(.free, l), h⟩ = 1) ∧
  (∀ l (h : l ∈ cycLits A ∧ l.neg ∈ cycLits A),
    M ⟨(.occ, l), h.1⟩ + M ⟨(.occ, l.neg), h.2⟩ + M ⟨(.turn, l), h⟩ +
      M ⟨(.turn, l.neg), ⟨h.2, by simpa using h.1⟩⟩ = 1)

open Classical in
/-- The configuration of a marking, with static tokens `S`. -/
noncomputable def cfg (S : Finset (Lit n)) (M : Pl A → ℕ) : Finset (Lit n) :=
  S ∪ (cycLits A).filter (fun l => ∃ h : l ∈ cycLits A, M ⟨(.occ, l), h⟩ = 1)

lemma mem_cfg {S : Finset (Lit n)} {M : Pl A → ℕ} (hS : Disjoint S (cycLits A)) {l : Lit n}
    (hl : l ∈ cycLits A) : l ∈ cfg (A := A) S M ↔ M ⟨(.occ, l), hl⟩ = 1 := by
  simp only [cfg, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | ⟨_, _, h⟩)
    · exact absurd hl (Finset.disjoint_left.1 hS h)
    · exact h
  · intro h; exact Or.inr ⟨hl, hl, h⟩

lemma mem_cfg_of_not {S : Finset (Lit n)} {M : Pl A → ℕ} {l : Lit n} (hl : l ∉ cycLits A) :
    l ∈ cfg (A := A) S M ↔ l ∈ S := by
  simp only [cfg, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact absurd h hl
  · exact Or.inl

/-- **Backward step.**  On markings satisfying the invariants, an enabled firing is a valid
token-game move between the corresponding configurations, and it keeps the invariants. -/
theorem step_of_fire {S : Finset (Lit n)} (hS : Disjoint S (cycLits A)) {M : Pl A → ℕ}
    (hinv : Inv M) (a : Tr A) (hen : hA.net.Enabled M a) (hS' : a.1.eff.neg ∉ S) :
    Inv (hA.net.fire M a) ∧ (⟨a.1, false⟩ : Step n).Valid (cfg (A := A) S M) ∧
      cfg (A := A) S (hA.net.fire M a) = (⟨a.1, false⟩ : Step n).next (cfg (A := A) S M) := by
  classical
  have hvar : a.1.pre.var ≠ a.1.eff.var := hA.noflip a.1 a.2
  have hne : a.1.eff ≠ a.1.pre := fun h => hvar (by rw [h])
  have hpL : a.1.pre ∈ cycLits A := Finset.mem_image.2 ⟨a.1, a.2, rfl⟩
  have heL : a.1.eff ∈ cycLits A := hA.eff_mem a.2
  -- values of the marking at the places around `a`
  have hocc_pre : M ⟨(.occ, a.1.pre), hpL⟩ = 1 := by
    have h1 := hen ⟨(.occ, a.1.pre), hpL⟩ (by simp [net, hA.preAct_eq_iff])
    have h2 := hinv.1 _ hpL; omega
  have hocc_eff : M ⟨(.occ, a.1.eff), heL⟩ = 0 := by
    have h1 := hen ⟨(.free, a.1.eff), heL⟩ (by simp [net, hA.effAct_eq_iff])
    have h2 := hinv.1 _ heL; omega
  have hocc_neg : ∀ h : a.1.eff.neg ∈ cycLits A, M ⟨(.occ, a.1.eff.neg), h⟩ = 0 := by
    intro h
    have h1 := hen ⟨(.turn, a.1.eff), ⟨heL, h⟩⟩ (by simp [net, hA.effAct_eq_iff])
    have h2 := hinv.2 _ ⟨heL, h⟩; omega
  -- the firing changes `occ x` by `-[x = pre] + [x = eff]` and `free x` the other way round
  have hfire_occ : ∀ x (hx : x ∈ cycLits A), hA.net.fire M a ⟨(.occ, x), hx⟩ =
      M ⟨(.occ, x), hx⟩ - (if x = a.1.pre then 1 else 0) + (if x = a.1.eff then 1 else 0) := by
    intro x hx
    simp only [MarkedGraph.Net.fire, net, hA.preAct_eq_iff, hA.effAct_eq_iff, eq_comm]
  have hfire_free : ∀ x (hx : x ∈ cycLits A), hA.net.fire M a ⟨(.free, x), hx⟩ =
      M ⟨(.free, x), hx⟩ - (if x = a.1.eff then 1 else 0) + (if x = a.1.pre then 1 else 0) := by
    intro x hx
    simp only [MarkedGraph.Net.fire, net, hA.preAct_eq_iff, hA.effAct_eq_iff, eq_comm]
  have hfire_turn : ∀ x (hx : x ∈ cycLits A ∧ x.neg ∈ cycLits A), hA.net.fire M a ⟨(.turn, x), hx⟩ =
      M ⟨(.turn, x), hx⟩ - (if x = a.1.eff then 1 else 0) + (if x.neg = a.1.pre then 1 else 0) := by
    intro x hx
    simp only [MarkedGraph.Net.fire, net, hA.preAct_eq_iff, hA.effAct_eq_iff, eq_comm]
  have htwin : ∀ x, x.neg = a.1.pre ↔ x = a.1.pre.neg := by
    intro x; constructor
    · intro h; rw [← h, Lit.neg_neg]
    · intro h; rw [h, Lit.neg_neg]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- invariant 1
    intro x hx
    rw [hfire_occ x hx, hfire_free x hx]
    have h1 := hinv.1 x hx
    by_cases h2 : x = a.1.pre
    · subst h2; simp [hne.symm]; omega
    · by_cases h3 : x = a.1.eff
      · subst h3; simp [hne]; omega
      · simp [h2, h3]; omega
  · -- invariant 2
    intro x hx
    rw [hfire_occ x hx.1, hfire_occ x.neg hx.2, hfire_turn x hx, hfire_turn x.neg _]
    have h1 := hinv.2 x hx
    simp only [Lit.neg_neg, htwin]
    by_cases hx1 : x.var = a.1.eff.var
    · rcases Lit.eq_or_eq_neg_of_var_eq hx1.symm with h | h
      · subst h
        have h4 : a.1.eff ≠ a.1.pre.neg := fun h' => hvar (by rw [h']; rfl)
        have h5 := hocc_neg hx.2
        have h6 := hen ⟨(.turn, a.1.eff), hx⟩ (by simp [net, hA.effAct_eq_iff])
        simp only [hocc_eff, h5] at h1 h6 ⊢
        simp [hne, h4, Lit.neg_ne] at h1 ⊢
        omega
      · subst h
        have h4 : a.1.eff.neg ≠ a.1.pre := fun h' => hvar (by rw [← h']; rfl)
        have h6 : a.1.eff.neg ≠ a.1.pre.neg := fun h' => hvar (by
          have := congrArg Lit.var h'; simpa using this.symm)
        have h5 := hocc_neg hx.1
        have h7 := hen ⟨(.turn, a.1.eff), ⟨heL, hx.1⟩⟩ (by simp [net, hA.effAct_eq_iff])
        simp only [Lit.neg_neg] at h1 ⊢
        simp only [hocc_eff, h5] at h1 h7 ⊢
        simp [h4, h6, hne, Lit.neg_ne] at h1 ⊢
        omega
    · by_cases hx2 : x.var = a.1.pre.var
      · rcases Lit.eq_or_eq_neg_of_var_eq hx2.symm with h | h
        · subst h
          have h4 : a.1.pre ≠ a.1.eff := hne.symm
          have h7 : a.1.pre.neg ≠ a.1.eff := fun h' => hvar (by rw [← h']; rfl)
          simp [h4, h7, Lit.neg_ne, (Lit.neg_ne _).symm] at h1 ⊢
          omega
        · subst h
          have h4 : a.1.pre.neg ≠ a.1.eff := fun h' => hvar (by rw [← h']; rfl)
          simp [h4, hne.symm, Lit.neg_ne, (Lit.neg_ne _).symm] at h1 ⊢
          omega
      · have h8 : x ≠ a.1.pre := fun h => hx2 (by rw [h])
        have h9 : x ≠ a.1.eff := fun h => hx1 (by rw [h])
        have h10 : x.neg ≠ a.1.pre := fun h => hx2 (by rw [← h]; rfl)
        have h11 : x.neg ≠ a.1.eff := fun h => hx1 (by rw [← h]; rfl)
        have h12 : x ≠ a.1.pre.neg := fun h => hx2 (by rw [h]; rfl)
        simp [h8, h9, h10, h11, h12]
        omega
  · -- the precondition carries a token
    exact (mem_cfg hS hpL).2 hocc_pre
  · -- the variable of the effect is free
    intro z hz hzv
    have hz' := Finset.mem_of_mem_erase hz
    rcases Lit.eq_or_eq_neg_of_var_eq hzv.symm with h | h
    · subst h
      rw [mem_cfg hS heL] at hz'; omega
    · subst h
      by_cases hL : a.1.eff.neg ∈ cycLits A
      · rw [mem_cfg hS hL] at hz'; have := hocc_neg hL; omega
      · rw [mem_cfg_of_not hL] at hz'; exact hS' hz'
  · -- the new configuration
    ext z
    simp only [Step.next, Step.base, Bool.false_eq_true, ite_false, Finset.mem_insert,
      Finset.mem_erase]
    by_cases hz : z ∈ cycLits A
    · rw [mem_cfg hS hz, mem_cfg hS hz, hfire_occ z hz]
      have h1 := hinv.1 z hz
      by_cases h2 : z = a.1.pre
      · subst h2; simp [hne.symm, hocc_pre]
      · by_cases h3 : z = a.1.eff
        · subst h3; simp [hne, hocc_eff]
        · simp [h2, h3]
    · rw [mem_cfg_of_not hz, mem_cfg_of_not hz]
      have h2 : z ≠ a.1.pre := fun h => hz (h ▸ hpL)
      have h3 : z ≠ a.1.eff := fun h => hz (h ▸ heL)
      simp [h2, h3]

end Cyclic

end STRIPS.OneOne
