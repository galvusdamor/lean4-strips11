import StripsOneOne.MXCycleSt

/-!
# One choice token over cycle tokens (MX-1C generalised; HANDOFF.md §32, §39)

Let `X` have a dominating state `p` (`OnAllCycles`), and let `B` be a set of cycle tokens with
`X ∉ B` that contains the owner of `twin p` and is closed under twins up to `X`.  Then in a cheapest
run `X` enters `p` at most `m·(2D + 4) + 2D + 3` times, where `D` bounds distances inside `B`.

* `nEnt_within_rel`: relative Lipschitz inside a set of cycle tokens.
* `dom_between`: between two entries of `X` into a state `a ≠ p`, `X` enters `p`.
* *Laps* are the intervals between consecutive entries into `p`.  For every state `a` of `X` whose
  twin lies in `B`, the laps avoiding `a` number at most `2D + 4` (`card_avoid_le`).
* **`one_choice_bound`**: at the start of the first lap that passes all such states, `anchor_vis`
  applies to `B ∪ {X}`; the anchor lies in `B`, and Lipschitz bounds the later laps.

This is the first class with cycles of the top map (`X → owner(twin p) → … → X` through `B`) in which
the deletion half of the anchor argument suffices.
-/

namespace MX

variable {k m : ℕ}

lemma within_mem {I : Inst k m} {St : Fin k → Set (Fin m)} {B : Finset (Fin k)} {a z : Fin k}
    {d : ℕ} (hw : Within I St B a z d) (ha : a ∈ B) : z ∈ B := by
  induction hw with
  | base => exact ha
  | step _ hz _ _ => exact hz

/-- Cycle tokens enter all their states equally often, up to one. -/
lemma nEnt_unif {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {z : Fin k}
    {nxt : Fin m → Fin m} (hz : I.CycleTok z nxt) {s₁ s₂ : Fin m} (h1 : I.owner s₁ = z)
    (h2 : I.owner s₂ = z) (a b : ℕ) (hb : b ≤ L) : nEnt o z s₁ a b ≤ nEnt o z s₂ a b + 1 := by
  by_cases he : s₁ = s₂
  · subst he; omega
  · exact nEnt_cycle_le h hz.1 (hown · z) (Ne.symm he) (hz.2 s₂ s₁ h2 h1 (Ne.symm he)) a b hb

/-- **Relative Lipschitz inside a set of cycle tokens.** -/
theorem nEnt_within_rel {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {B : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m}
    (hS : ∀ z ∈ B, I.CycleTok z (nxt z)) (T₀ : ℕ) {a : Fin k} (ha : a ∈ B) {s' : Fin m}
    (hs' : I.owner s' = a) :
    ∀ z d, Within I (ownStates I) B a z d → ∀ s, I.owner s = z →
      nEnt o z s T₀ L ≤ nEnt o a s' T₀ L + 2 * d + 1 := by
  intro z d hw
  induction hw with
  | base => intro s hs; have := nEnt_unif h.1 hown (hS a ha) hs hs' T₀ L le_rfl; omega
  | @step z z' d hw hz' hadj ih =>
    intro s hs
    obtain ⟨s₁, hs₁, s₁', hs₁', htw, hz₁, hz₁', hne⟩ := hadj
    have e1 := nEnt_twin_le hI h htw hz₁ hne T₀ L le_rfl
    have e2 := ih s₁ hz₁
    have e3 := nEnt_unif h.1 hown (hS z' hz') hs hz₁' T₀ L le_rfl
    omega

/-- **Between two entries into `a ≠ p`, `X` enters its dominating state `p`.** -/
lemma dom_between {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hown0 : ∀ j, I.owner (conf 0 j) = j) {X : Fin k} {p : Fin m}
    {ρ : Fin m → ℕ} (hcyc : OnAllCycles I X p ρ) {a : Fin m} (hap : a ≠ p) {t t' : ℕ}
    (htt : t < t') (ht' : t' < L) (h1 : o t = some (X, a)) (h2 : o t' = some (X, a)) :
    ∃ u, t < u ∧ u < t' ∧ o u = some (X, p) := by
  by_contra hno
  push Not at hno
  have howt := owner_conf h hown0
  have hs1 : conf (t + 1) X = a := by
    have := h t (by omega); rw [h1] at this; rw [this.2, Function.update_self]
  obtain ⟨hr1, hr2⟩ := rank_mono h hown0 hcyc (a := t + 1) (b := t') (by omega)
    (by rw [hs1]; exact hap) (fun u hu1 hu2 => hno u (by omega) hu2) t' (by omega) le_rfl
  have hst := h t' ht'
  rw [h2] at hst
  have hlt := hcyc _ _ (howt t' (by omega) X) hst.1.1 hr2 hap
  rw [hs1] at hr1
  omega

/-! ### Lap bookkeeping -/

section Laps

variable (o : ℕ → Option (Fin k × Fin m)) (X : Fin k) (p : Fin m) (L : ℕ)

/-- The entries into `p`. -/
noncomputable abbrev Ep : Finset ℕ := entSet o X p 0 L

open Classical in
/-- The entries into `p` that end a lap (they have a predecessor) in which `X` entered `a`. -/
noncomputable def passes (a : Fin m) : Finset ℕ :=
  (Ep o X p L).filter (fun t' => ∃ t ∈ Ep o X p L, ∃ s, t < s ∧ s < t' ∧ o s = some (X, a) ∧
    ∀ u ∈ Ep o X p L, ¬ (t < u ∧ u < t'))

open Classical in
/-- The entries into `p` that end a lap in which `X` did not enter `a`. -/
noncomputable def avoids (a : Fin m) : Finset ℕ :=
  (Ep o X p L).filter (fun t' => (∃ t ∈ Ep o X p L, t < t') ∧ t' ∉ passes o X p L a)

end Laps

lemma mem_Ep {o : ℕ → Option (Fin k × Fin m)} {X : Fin k} {p : Fin m} {L t : ℕ} :
    t ∈ Ep o X p L ↔ t < L ∧ o t = some (X, p) := by
  simp [Ep, entSet]

/-- Entries into `a` are at most two more than the laps that pass `a`. -/
lemma card_ent_le_passes {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hown0 : ∀ j, I.owner (conf 0 j) = j) {X : Fin k} {p : Fin m}
    {ρ : Fin m → ℕ} (hcyc : OnAllCycles I X p ρ) {a : Fin m} (hap : a ≠ p) :
    nEnt o X a 0 L ≤ (passes o X p L a).card + 2 := by
  classical
  set E := Ep o X p L
  set Ea := entSet o X a 0 L
  have memEa : ∀ s, s ∈ Ea ↔ s < L ∧ o s = some (X, a) := by intro s; simp [Ea, entSet]
  -- exceptions: no entry into `p` after, or none before
  set S1 := Ea.filter (fun s => ∀ u ∈ E, u ≤ s)
  set S2 := Ea.filter (fun s => ∀ u ∈ E, s ≤ u)
  have hS1 : S1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s₁ h1 s₂ h2
    by_contra hne
    obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
    obtain ⟨h2a, h2b⟩ := Finset.mem_filter.1 h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨u, hu1, hu2, hu3⟩ := dom_between h hown0 hcyc hap hlt ((memEa _).1 h2a).1
        ((memEa _).1 h1a).2 ((memEa _).1 h2a).2
      have := h1b u (mem_Ep.2 ⟨by have := ((memEa _).1 h2a).1; omega, hu3⟩); omega
    · obtain ⟨u, hu1, hu2, hu3⟩ := dom_between h hown0 hcyc hap hlt ((memEa _).1 h1a).1
        ((memEa _).1 h2a).2 ((memEa _).1 h1a).2
      have := h2b u (mem_Ep.2 ⟨by have := ((memEa _).1 h1a).1; omega, hu3⟩); omega
  have hS2 : S2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s₁ h1 s₂ h2
    by_contra hne
    obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
    obtain ⟨h2a, h2b⟩ := Finset.mem_filter.1 h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨u, hu1, hu2, hu3⟩ := dom_between h hown0 hcyc hap hlt ((memEa _).1 h2a).1
        ((memEa _).1 h1a).2 ((memEa _).1 h2a).2
      have := h2b u (mem_Ep.2 ⟨by have := ((memEa _).1 h2a).1; omega, hu3⟩); omega
    · obtain ⟨u, hu1, hu2, hu3⟩ := dom_between h hown0 hcyc hap hlt ((memEa _).1 h1a).1
        ((memEa _).1 h2a).2 ((memEa _).1 h1a).2
      have := h1b u (mem_Ep.2 ⟨by have := ((memEa _).1 h1a).1; omega, hu3⟩); omega
  -- the others map injectively to the next entry into `p`
  set R := (Ea \ S1) \ S2
  have hR : Ea.card ≤ R.card + 2 := by
    have e1 : ((Ea \ S1) \ S2).card + ((Ea \ S1) ∩ S2).card = (Ea \ S1).card :=
      Finset.card_sdiff_add_card_inter _ _
    have e2 : (Ea \ S1).card + (Ea ∩ S1).card = Ea.card := Finset.card_sdiff_add_card_inter _ _
    have h3 : ((Ea \ S1) ∩ S2).card ≤ S2.card := Finset.card_le_card Finset.inter_subset_right
    have h4 : (Ea ∩ S1).card ≤ S1.card := Finset.card_le_card Finset.inter_subset_right
    have hRdef : R.card = ((Ea \ S1) \ S2).card := rfl
    omega
  have hnext : ∀ s ∈ R, (E.filter (fun u => s < u)).Nonempty ∧ (E.filter (fun u => u < s)).Nonempty := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨hs0, hs1⟩ := Finset.mem_sdiff.1 hs1
    constructor
    · by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
      exact hs1 (Finset.mem_filter.2 ⟨hs0, fun u hu => by have := hc hu; omega⟩)
    · by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
      exact hs2 (Finset.mem_filter.2 ⟨hs0, fun u hu => by have := hc hu; omega⟩)
  let f : ℕ → ℕ := fun s => if hs : (E.filter (fun u => s < u)).Nonempty then
    (E.filter (fun u => s < u)).min' hs else 0
  have hf : ∀ s ∈ R, f s ∈ E ∧ s < f s ∧ ∀ u ∈ E, s < u → f s ≤ u := by
    intro s hs
    have hn := (hnext s hs).1
    have hfs : f s = (E.filter (fun u => s < u)).min' hn := by simp only [f, hn, dite_true]
    have hm := Finset.min'_mem _ hn
    rw [hfs]
    refine ⟨(Finset.mem_filter.1 hm).1, (Finset.mem_filter.1 hm).2, fun u hu hsu => ?_⟩
    exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hu, hsu⟩)
  calc nEnt o X a 0 L = Ea.card := rfl
    _ ≤ R.card + 2 := hR
    _ ≤ (passes o X p L a).card + 2 := by
      apply Nat.add_le_add_right
      apply Finset.card_le_card_of_injOn f
      · intro s hs
        have hs' := Finset.mem_coe.1 hs
        obtain ⟨hfE, hsf, hmin⟩ := hf s hs'
        have hsEa : s ∈ Ea := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hs').1).1
        obtain ⟨_, hsa⟩ := (memEa s).1 hsEa
        -- the previous entry into `p`
        have hpn := (hnext s hs').2
        set t := (E.filter (fun u => u < s)).max' hpn
        have htm := Finset.max'_mem _ hpn
        have htE : t ∈ E := (Finset.mem_filter.1 htm).1
        have hts : t < s := (Finset.mem_filter.1 htm).2
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hfE, t, htE, s, hts, hsf, hsa, ?_⟩)
        rintro u hu ⟨h1, h2⟩
        rcases lt_trichotomy u s with hus | hus | hus
        · have := Finset.le_max' (E.filter (fun u => u < s)) u (Finset.mem_filter.2 ⟨hu, hus⟩); omega
        · subst hus
          have := (mem_Ep.1 hu).2; rw [hsa] at this
          exact hap (Prod.mk.inj (Option.some.inj this)).2
        · have := hmin u hu hus; omega
      · intro s₁ h1 s₂ h2 heq
        have h1' := Finset.mem_coe.1 h1
        have h2' := Finset.mem_coe.1 h2
        obtain ⟨_, hsf₁, hmin₁⟩ := hf s₁ h1'
        obtain ⟨_, hsf₂, hmin₂⟩ := hf s₂ h2'
        have he1 := (memEa s₁).1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h1').1).1
        have he2 := (memEa s₂).1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h2').1).1
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨u, hu1, hu2, hu3⟩ := dom_between h hown0 hcyc hap hlt he2.1 he1.2 he2.2
          have := hmin₁ u (mem_Ep.2 ⟨by omega, hu3⟩) hu1
          rw [heq] at this; omega
        · obtain ⟨u, hu1, hu2, hu3⟩ := dom_between h hown0 hcyc hap hlt he1.1 he2.2 he1.2
          have := hmin₂ u (mem_Ep.2 ⟨by omega, hu3⟩) hu1
          rw [← heq] at this; omega

/-- Entries into `p` split into the first one, the laps passing `a`, and the laps avoiding it. -/
lemma card_Ep_le {o : ℕ → Option (Fin k × Fin m)} {X : Fin k} {p : Fin m} {L : ℕ} (a : Fin m) :
    (Ep o X p L).card ≤ (passes o X p L a).card + (avoids o X p L a).card + 1 := by
  classical
  set E := Ep o X p L
  by_cases hE : E.Nonempty
  · set t₀ := E.min' hE
    have hsub : E ⊆ insert t₀ (passes o X p L a ∪ avoids o X p L a) := by
      intro t ht
      by_cases h0 : t = t₀
      · rw [h0]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        by_cases hp : t ∈ passes o X p L a
        · exact Finset.mem_union_left _ hp
        · apply Finset.mem_union_right
          refine Finset.mem_filter.2 ⟨ht, ⟨t₀, E.min'_mem hE, ?_⟩, hp⟩
          have := E.min'_le t ht
          omega
    calc E.card ≤ (insert t₀ (passes o X p L a ∪ avoids o X p L a)).card := Finset.card_le_card hsub
      _ ≤ (passes o X p L a ∪ avoids o X p L a).card + 1 := Finset.card_insert_le _ _
      _ ≤ _ := by have := Finset.card_union_le (passes o X p L a) (avoids o X p L a); omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE]; simp

lemma passes_disj_avoids {o : ℕ → Option (Fin k × Fin m)} {X : Fin k} {p : Fin m} {L : ℕ}
    (a : Fin m) : (passes o X p L a).card + (avoids o X p L a).card + 1 ≤ (Ep o X p L).card + 1 := by
  classical
  have hd : Disjoint (passes o X p L a) (avoids o X p L a) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact (Finset.mem_filter.1 h2).2.2 h1
  have hsub : passes o X p L a ∪ avoids o X p L a ⊆ Ep o X p L := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact (Finset.mem_filter.1 h).1
    · exact (Finset.mem_filter.1 h).1
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at this
  omega

/-- **Few laps avoid a state attached to `B`.** -/
theorem card_avoid_le {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {X : Fin k} {p : Fin m} {ρ : Fin m → ℕ}
    (hcyc : OnAllCycles I X p ρ) (B : Finset (Fin k)) (hXB : X ∉ B) (nxt : Fin k → Fin m → Fin m)
    (hS : ∀ z ∈ B, I.CycleTok z (nxt z)) {q : Fin m} (hq : I.twin p = some q)
    (hqB : I.owner q ∈ B) {D : ℕ}
    (hconn : ∀ a ∈ B, ∀ z ∈ B, ∃ d ≤ D, Within I (ownStates I) B a z d)
    {a b : Fin m} (haX : I.owner a = X) (hap : a ≠ p) (hab : I.twin a = some b) (hbB : I.owner b ∈ B) :
    (avoids o X p L a).card ≤ 2 * D + 5 := by
  have hown0 : ∀ j, I.owner (conf 0 j) = j := hown 0
  have hZX : I.owner q ≠ X := fun e => hXB (e ▸ hqB)
  have hbX : I.owner b ≠ X := fun e => hXB (e ▸ hbB)
  have e1 := nEnt_twin_le hI h hq rfl hZX 0 L le_rfl
  obtain ⟨d, hdD, hw⟩ := hconn _ hbB _ hqB
  have e2 := nEnt_within_rel hI h hown hS 0 hbB (s' := b) rfl _ d hw q rfl
  have e3 := nEnt_twin_le hI h (hI _ _ hab) haX (Ne.symm hbX) 0 L le_rfl
  have e4 := card_ent_le_passes h.1 hown0 hcyc hap (L := L)
  have e5 := passes_disj_avoids (o := o) (X := X) (p := p) (L := L) a
  have e6 : (Ep o X p L).card = nEnt o X p 0 L := rfl
  omega

/-- **One choice token over cycle tokens.**  See the module docstring. -/
theorem one_choice_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X : Fin k} {p : Fin m} {ρ : Fin m → ℕ} (hpX : I.owner p = X) (hcyc : OnAllCycles I X p ρ)
    (B : Finset (Fin k)) (hXB : X ∉ B) (nxt : Fin k → Fin m → Fin m)
    (hS : ∀ z ∈ B, I.CycleTok z (nxt z))
    (hcl : ∀ z ∈ B, ∀ s s', I.owner s = z → I.twin s = some s' → I.owner s' ∈ B ∨ I.owner s' = X)
    {q : Fin m} (hq : I.twin p = some q) (hqB : I.owner q ∈ B) {D : ℕ}
    (hconn : ∀ a ∈ B, ∀ z ∈ B, ∃ d ≤ D, Within I (ownStates I) B a z d) :
    nEnt o X p 0 L ≤ m * (2 * D + 5) + 2 * D + 3 := by
  classical
  have hown0 : ∀ j, I.owner (conf 0 j) = j := hown 0
  set E := Ep o X p L with hE
  -- the attached states of `X`
  set A := Finset.univ.filter (fun a => I.owner a = X ∧ a ≠ p ∧ ∃ b, I.twin a = some b ∧ I.owner b ∈ B)
  have hAcard : A.card ≤ m := by
    calc A.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  have havoid : ∀ a ∈ A, (avoids o X p L a).card ≤ 2 * D + 5 := by
    intro a ha
    obtain ⟨haX, hap, b, hab, hbB⟩ := (Finset.mem_filter.1 ha).2
    exact card_avoid_le hI h hown hcyc B hXB nxt hS hq hqB hconn haX hap hab hbB
  have hsumA : ∑ a ∈ A, (avoids o X p L a).card ≤ m * (2 * D + 5) :=
    le_trans (Finset.sum_le_sum havoid) (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hAcard)
  -- the entries without a predecessor: at most one
  set First := E.filter (fun u => ∀ t ∈ E, ¬ t < u)
  have hFirst : First.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u₁ h1 u₂ h2
    by_contra hne
    obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
    obtain ⟨h2a, h2b⟩ := Finset.mem_filter.1 h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h2b u₁ h1a hlt
    · exact h1b u₂ h2a hlt
  -- a lap passing all attached states
  set Good := E.filter (fun t' => (∃ t ∈ E, t < t') ∧ ∀ a ∈ A, t' ∈ passes o X p L a)
  by_cases hG : Good.Nonempty
  · set t' := Good.min' hG
    have ht'G := Good.min'_mem hG
    obtain ⟨ht'E, ⟨t₀, ht₀E, ht₀⟩, hall⟩ := Finset.mem_filter.1 ht'G
    -- the predecessor of `t'`
    have hpn : (E.filter (fun u => u < t')).Nonempty := ⟨t₀, Finset.mem_filter.2 ⟨ht₀E, ht₀⟩⟩
    set t := (E.filter (fun u => u < t')).max' hpn
    have htm := Finset.max'_mem _ hpn
    have htE : t ∈ E := (Finset.mem_filter.1 htm).1
    have htt' : t < t' := (Finset.mem_filter.1 htm).2
    have hnone : ∀ u ∈ E, ¬ (t < u ∧ u < t') := by
      rintro u hu ⟨h1, h2⟩
      have := Finset.le_max' (E.filter (fun u => u < t')) u (Finset.mem_filter.2 ⟨hu, h2⟩); omega
    obtain ⟨htL, hot⟩ := mem_Ep.1 htE
    obtain ⟨ht'L, hot'⟩ := mem_Ep.1 ht'E
    set T₀ := t + 1
    have hXT₀ : conf T₀ X = p := by
      have := h.1 t htL; rw [hot] at this; rw [this.2, Function.update_self]
    -- the first return of `X` to `p` after `T₀` is `t'`
    have hfirstX : ∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (X, p) → t' ≤ t₂ := by
      intro t₂ h1 h2 h3
      by_contra hlt
      exact hnone t₂ (mem_Ep.2 ⟨h2, h3⟩) ⟨by omega, by omega⟩
    -- visibility of the attached states on the lap `(t, t')`
    have hvisA : ∀ a ∈ A, ∃ s, t < s ∧ s < t' ∧ o s = some (X, a) := by
      intro a ha
      obtain ⟨_, t₁, ht₁E, s, h1, h2, h3, h4⟩ := Finset.mem_filter.1 (hall a ha)
      have : t₁ = t := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact h4 t htE ⟨hlt, htt'⟩
        · exact hnone t₁ ht₁E ⟨hlt, by omega⟩
      subst this
      exact ⟨s, h1, h2, h3⟩
    -- cycle tokens see every state before they return
    have hcycvis : ∀ u ∈ B, ∀ s', I.owner s' = u → s' ≠ conf T₀ u → ∀ t₂, T₀ ≤ t₂ → t₂ < L →
        o t₂ = some (u, conf T₀ u) → ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (u, s') := by
      intro u hu s' hs' hne t₂ h1 h2 h3
      exact cycle_from h.1 (hS u hu).1 (hown · u) hne
        ((hS u hu).2 s' (conf T₀ u) hs' (hown T₀ u) hne) h1 h2 rfl h3
    obtain ⟨y, hyK, hy⟩ := anchor_vis hI h hown (insert X B) ⟨X, Finset.mem_insert_self _ _⟩ (T₀ := T₀)
      (by
        intro z hz s' hs' hne
        left
        rcases Finset.mem_insert.1 hz with rfl | hzB
        · -- `X` on `p`: the twin is `q`, owned in `B`
          rw [hXT₀, hq] at hs'
          cases (Option.some_inj.1 hs')
          refine ⟨Finset.mem_insert_of_mem hqB, hcycvis _ hqB q rfl ?_⟩
          intro he
          apply hval T₀ z (I.owner q) (Ne.symm hne)
          rw [hXT₀, hq]; exact congrArg some he
        · rcases hcl z hzB _ s' (hown T₀ z) hs' with hB | hX
          · refine ⟨Finset.mem_insert_of_mem hB, hcycvis _ hB s' rfl ?_⟩
            intro he; apply hval T₀ z (I.owner s') (Ne.symm hne); rw [hs']; exact congrArg some he
          · refine ⟨by rw [hX]; exact Finset.mem_insert_self _ _, ?_⟩
            intro t₂ h1 h2 h3
            rw [hX] at h3 ⊢
            rw [hXT₀] at h3
            have hsp : s' ≠ p := by
              intro he
              apply hval T₀ X z (fun e => hXB (e ▸ hzB))
              rw [hXT₀, ← he]; exact hI _ _ hs'
            have hsA : s' ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hX, hsp,
              conf T₀ z, hI _ _ hs', by rw [hown]; exact hzB⟩
            obtain ⟨s, hs1, hs2, hs3⟩ := hvisA s' hsA
            exact ⟨s, by omega, by have := hfirstX t₂ h1 h2 h3; omega, hs3⟩)
    -- the anchor is not `X`, since `X` returns at `t'`
    have hyB : y ∈ B := by
      rcases Finset.mem_insert.1 hyK with rfl | hyB
      · exact absurd (by rw [hXT₀]; exact hot') (hy t' (by omega) ht'L)
      · exact hyB
    -- Lipschitz from the anchor to the owner of `q`
    have hzero : nEnt o y (conf T₀ y) T₀ L = 0 := by
      unfold nEnt entSet
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu; rw [Finset.mem_Ico] at hu; exact hy u hu.1 hu.2
    obtain ⟨d, hdD, hw⟩ := hconn y hyB _ hqB
    have l1 := nEnt_within_rel hI h hown hS T₀ hyB (s' := conf T₀ y) (hown T₀ y) _ d hw q rfl
    have hZX : I.owner q ≠ X := fun e => hXB (e ▸ hqB)
    have l2 := nEnt_twin_le hI h hq rfl hZX T₀ L le_rfl
    have hafter : nEnt o X p T₀ L ≤ 2 * D + 2 := by omega
    -- count: entries before `t'` are first or avoid some attached state
    have hbefore : (E.filter (fun u => u < t')).card ≤ 1 + m * (2 * D + 5) := by
      have hsub : E.filter (fun u => u < t') ⊆ First ∪ A.biUnion (fun a => avoids o X p L a) := by
        intro u hu
        obtain ⟨huE, hut⟩ := Finset.mem_filter.1 hu
        by_cases hpred : ∃ t₁ ∈ E, t₁ < u
        · apply Finset.mem_union_right
          have hnotgood : u ∉ Good := fun hg => by
            have := Good.min'_le u hg; omega
          have : ¬ ∀ a ∈ A, u ∈ passes o X p L a := fun hall' =>
            hnotgood (Finset.mem_filter.2 ⟨huE, hpred, hall'⟩)
          push Not at this
          obtain ⟨a, ha, hna⟩ := this
          exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨huE, hpred, hna⟩⟩
        · apply Finset.mem_union_left
          push Not at hpred
          exact Finset.mem_filter.2 ⟨huE, fun t₁ ht₁ hlt => by have := hpred t₁ ht₁; omega⟩
      calc (E.filter (fun u => u < t')).card ≤ (First ∪ A.biUnion (fun a => avoids o X p L a)).card :=
            Finset.card_le_card hsub
        _ ≤ First.card + (A.biUnion (fun a => avoids o X p L a)).card := Finset.card_union_le _ _
        _ ≤ 1 + ∑ a ∈ A, (avoids o X p L a).card := Nat.add_le_add hFirst Finset.card_biUnion_le
        _ ≤ 1 + m * (2 * D + 5) := by omega
    have hafter' : (E.filter (fun u => ¬ u < t')).card ≤ nEnt o X p T₀ L := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨huE, hut⟩ := Finset.mem_filter.1 hu
      obtain ⟨huL, hou⟩ := mem_Ep.1 huE
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, huL⟩, hou⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := E) (fun u => u < t')
    have : nEnt o X p 0 L = E.card := rfl
    omega
  · -- no lap passes all attached states
    have hsub : E ⊆ First ∪ A.biUnion (fun a => avoids o X p L a) := by
      intro u huE
      by_cases hpred : ∃ t₁ ∈ E, t₁ < u
      · apply Finset.mem_union_right
        have : ¬ ∀ a ∈ A, u ∈ passes o X p L a := fun hall' =>
          hG ⟨u, Finset.mem_filter.2 ⟨huE, hpred, hall'⟩⟩
        push Not at this
        obtain ⟨a, ha, hna⟩ := this
        exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨huE, hpred, hna⟩⟩
      · apply Finset.mem_union_left
        push Not at hpred
        exact Finset.mem_filter.2 ⟨huE, fun t₁ ht₁ hlt => by have := hpred t₁ ht₁; omega⟩
    have : nEnt o X p 0 L = E.card := rfl
    calc nEnt o X p 0 L = E.card := this
      _ ≤ (First ∪ A.biUnion (fun a => avoids o X p L a)).card := Finset.card_le_card hsub
      _ ≤ First.card + (A.biUnion (fun a => avoids o X p L a)).card := Finset.card_union_le _ _
      _ ≤ 1 + ∑ a ∈ A, (avoids o X p L a).card := Nat.add_le_add hFirst Finset.card_biUnion_le
      _ ≤ m * (2 * D + 5) + 2 * D + 3 := by omega

end MX
