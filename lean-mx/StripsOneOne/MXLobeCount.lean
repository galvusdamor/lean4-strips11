import StripsOneOne.MXRigid

/-!
# Lobe counts in mutual tops over a rigid component (HANDOFF.md §45)

Take a mutual top of flowers `X`, `Y` (dominating hubs `x`, `y` with `twin x = y`).  Give each a
set of lobe states, `A` for `X` and `B` for `Y`, with these properties:
* one state per lobe, the lobes told apart by a labelling `κ` that arcs avoiding the hub preserve;
* the states meet every cycle (`OnAllCyclesSet`);
* all of them are twinned into one set `C` of cycle tokens joined within `δ`.

Rigidity makes all these states equally frequent up to `2δ + 3`.  Every lap enters exactly one of
them, so the hub counts are `|A|·Λ` and `|B|·Λ` up to bounded errors.  Twin alternation between
the hubs then forces `|A| = |B|` unless `Λ`, and with it everything, is bounded
(`lobe_count_bound`).

* `hub_between_same`, `hub_between_diff`: between two entries into states of one lobe, or of two
  different lobes, the token passes its hub.
* `ent_set_le`: the entries into states of pairwise different lobes are at most the hub entries
  plus one.
* **`lobe_count_bound`**: if `|A| ≠ |B|`, `X` enters its hub at most
  `m(2m(2δ + 3) + 3) + m(2δ + 3) + 1` times.

So the minimal open core of HANDOFF §45 has equally many lobes on both sides.

Windows (HANDOFF §45, alignment step 2):
* `nEnt_within_win`: relative Lipschitz inside a set of cycle tokens holds on every window.
* **`nEnt_rigid_win`**: two states owned outside such a set `C` and twinned into it are entered
  equally often up to `2δ + 3` on every window.  So lobe blocks have length `O(δ)`.
* **`lock_win_le`** / `block_le`: if two states `a`, `b` of `X` are twinned to one cycle token, then
  on every window `#a ≤ #b + 3`; a block of `X` that avoids `b` enters `a` at most three times.
  So misaligned blocks need lobes locked to different tokens of `C`.
-/

namespace MX

variable {k m : ℕ}

section Hub

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {X : Fin k} {x : Fin m} {κ : Fin m → ℕ}

/-- Between two entries into one state other than the hub, the token passes its hub. -/
lemma hub_between_same (h : IsRun I conf o L) (hown0 : ∀ j, I.owner (conf 0 j) = j)
    {ρ : Fin m → ℕ} (hcyc : OnAllCycles I X x ρ) {s : Fin m} (hsx : s ≠ x) {t t' : ℕ}
    (htt : t < t') (ht'L : t' < L) (h1 : o t = some (X, s)) (h2 : o t' = some (X, s)) :
    ∃ u, t < u ∧ u < t' ∧ o u = some (X, x) :=
  dom_between h hown0 hcyc hsx htt ht'L h1 h2

/-- Between entries into two different lobes, the token passes its hub. -/
lemma hub_between_diff (h : IsRun I conf o L) (hown0 : ∀ j, I.owner (conf 0 j) = j)
    (hκ : ∀ s s', I.owner s = X → I.edge s s' → s ≠ x → s' ≠ x → κ s = κ s') {s s' : Fin m}
    (hsx : s ≠ x) (hs'x : s' ≠ x) (hss : κ s ≠ κ s') {t t' : ℕ} (htt : t < t') (ht'L : t' < L)
    (h1 : o t = some (X, s)) (h2 : o t' = some (X, s')) :
    ∃ u, t < u ∧ u < t' ∧ o u = some (X, x) := by
  by_contra hno
  push Not at hno
  have hno' : ∀ u, t + 1 ≤ u → u < t' → o u ≠ some (X, x) := fun u h1 h2 => hno u (by omega) h2
  have hc1 : conf (t + 1) X = s := by
    have := h t (by omega); rw [h1] at this; rw [this.2, Function.update_self]
  obtain ⟨hk, hnx⟩ := label_const h hown0 hκ (a := t + 1) (b := t') (by omega)
    (by rw [hc1]; exact hsx) hno' t' (by omega) le_rfl
  have hst := h t' ht'L
  rw [h2] at hst
  have howt := owner_conf h hown0
  have := hκ _ _ (howt t' (by omega) X) hst.1.1 hnx hs'x
  rw [hc1] at hk
  exact hss (hk.symm.trans this)

/-- **Entries into states of pairwise different lobes are at most the hub entries plus one.** -/
lemma ent_set_le (h : IsRun I conf o L) (hown0 : ∀ j, I.owner (conf 0 j) = j)
    {ρ : Fin m → ℕ} (hcyc : OnAllCycles I X x ρ)
    (hκ : ∀ s s', I.owner s = X → I.edge s s' → s ≠ x → s' ≠ x → κ s = κ s')
    {A : Finset (Fin m)} (hAx : ∀ a ∈ A, a ≠ x)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → κ a ≠ κ b) :
    ∑ a ∈ A, nEnt o X a 0 L ≤ nEnt o X x 0 L + 1 := by
  classical
  have hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (entSet o X a 0 L) (entSet o X b 0 L) := by
    intro a _ b _ hne
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [entSet, Finset.mem_filter] at h1 h2
    exact hne (Prod.mk.inj (Option.some_inj.1 (h1.2.symm.trans h2.2))).2
  have hsum : ∑ a ∈ A, nEnt o X a 0 L = (A.biUnion (fun a => entSet o X a 0 L)).card := by
    rw [Finset.card_biUnion hdisj]; rfl
  rw [hsum]
  apply card_le_of_between
  intro t ht t' ht' htt
  obtain ⟨a, ha, hta⟩ := Finset.mem_biUnion.1 ht
  obtain ⟨b, hb, htb⟩ := Finset.mem_biUnion.1 ht'
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hta htb
  have hx : ∀ u, t < u → u < t' → o u = some (X, x) →
      ∃ c ∈ entSet o X x 0 L, t ≤ c ∧ c < t' := by
    intro u h1 h2 hu
    refine ⟨u, ?_, by omega, h2⟩
    simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨Nat.zero_le _, by omega⟩, hu⟩
  by_cases hab : a = b
  · subst hab
    obtain ⟨u, h1, h2, h3⟩ := hub_between_same h hown0 hcyc (hAx a ha) htt htb.1.2 hta.2 htb.2
    exact hx u h1 h2 h3
  · obtain ⟨u, h1, h2, h3⟩ := hub_between_diff h hown0 hκ (hAx a ha) (hAx b hb)
      (hinj a ha b hb hab) htt htb.1.2 hta.2 htb.2
    exact hx u h1 h2 h3

end Hub

/-- **Lobe counts must agree.**  See the module docstring. -/
theorem lobe_count_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {X Y : Fin k} (hXY : X ≠ Y) {x y : Fin m}
    (hxo : I.owner x = X) (hxy : I.twin x = some y) (hyo : I.owner y = Y)
    {ρX ρY : Fin m → ℕ} (hcX : OnAllCycles I X x ρX) (hcY : OnAllCycles I Y y ρY)
    {κX κY : Fin m → ℕ}
    (hκX : ∀ s s', I.owner s = X → I.edge s s' → s ≠ x → s' ≠ x → κX s = κX s')
    (hκY : ∀ s s', I.owner s = Y → I.edge s s' → s ≠ y → s' ≠ y → κY s = κY s')
    {A B : Finset (Fin m)} (hA : A.Nonempty) (hAo : ∀ a ∈ A, I.owner a = X)
    (hBo : ∀ b ∈ B, I.owner b = Y) (hAx : ∀ a ∈ A, a ≠ x) (hBy : ∀ b ∈ B, b ≠ y)
    (hAinj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → κX a ≠ κX b)
    (hBinj : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → κY a ≠ κY b)
    {σA σB : Fin m → ℕ} (hfA : OnAllCyclesSet I X A σA) (hfB : OnAllCyclesSet I Y B σB)
    {C : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m} (hS : ∀ z ∈ C, I.CycleTok z (nxt z))
    {δ : ℕ} (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    (hXC : X ∉ C) (hYC : Y ∉ C)
    (htwA : ∀ a ∈ A, ∃ a', I.twin a = some a' ∧ I.owner a' ∈ C)
    (htwB : ∀ b ∈ B, ∃ b', I.twin b = some b' ∧ I.owner b' ∈ C)
    (hcard : A.card ≠ B.card) :
    nEnt o X x 0 L ≤ m * (2 * m * (2 * δ + 3) + 3) + m * (2 * δ + 3) + 1 := by
  classical
  have hown0 : ∀ j, I.owner (conf 0 j) = j := hown 0
  set D := 2 * δ + 3 with hD
  -- states twinned into `C`, owned outside `C`, are equally frequent up to `D`
  have hrel : ∀ s₁ s₂ : Fin m, ∀ O₁ O₂ : Fin k, I.owner s₁ = O₁ → O₁ ∉ C → I.owner s₂ = O₂ →
      O₂ ∉ C → (∃ s₁', I.twin s₁ = some s₁' ∧ I.owner s₁' ∈ C) →
      (∃ s₂', I.twin s₂ = some s₂' ∧ I.owner s₂' ∈ C) →
      nEnt o O₁ s₁ 0 L ≤ nEnt o O₂ s₂ 0 L + D := by
    intro s₁ s₂ O₁ O₂ ho₁ hO₁ ho₂ hO₂ ⟨s₁', h1, h1C⟩ ⟨s₂', h2, h2C⟩
    have e1 := nEnt_twin_le hI h h1 rfl (fun e => hO₁ (e ▸ h1C)) 0 L le_rfl (u := O₁)
    obtain ⟨d, hd, hw⟩ := hconn _ h2C _ h1C
    have e2 := nEnt_within_rel hI h hown hS 0 h2C (s' := s₂') rfl _ d hw s₁' rfl
    have e3 := nEnt_twin_le hI h (hI _ _ h2) ho₂ (fun e => hO₂ (e ▸ h2C)) 0 L le_rfl
    omega
  obtain ⟨a₀, ha₀⟩ := hA
  set R := nEnt o X a₀ 0 L with hR
  have hup : ∀ s O, I.owner s = O → O ∉ C → (∃ s', I.twin s = some s' ∧ I.owner s' ∈ C) →
      nEnt o O s 0 L ≤ R + D := fun s O h1 h2 h3 =>
    hrel s a₀ O X h1 h2 (hAo a₀ ha₀) hXC h3 (htwA a₀ ha₀)
  have hlo : ∀ s O, I.owner s = O → O ∉ C → (∃ s', I.twin s = some s' ∧ I.owner s' ∈ C) →
      R ≤ nEnt o O s 0 L + D := fun s O h1 h2 h3 =>
    hrel a₀ s X O (hAo a₀ ha₀) hXC h1 h2 (htwA a₀ ha₀) h3
  -- sums over the lobe states
  have sA1 : ∑ a ∈ A, nEnt o X a 0 L ≤ A.card * R + A.card * D := by
    have := Finset.sum_le_sum (fun a ha => hup a X (hAo a ha) hXC (htwA a ha))
    simp only [Finset.sum_const, smul_eq_mul] at this
    linarith [mul_add A.card R D]
  have sA2 : A.card * R ≤ ∑ a ∈ A, nEnt o X a 0 L + A.card * D := by
    have := Finset.sum_le_sum (fun a ha => hlo a X (hAo a ha) hXC (htwA a ha))
    simpa only [Finset.sum_const, Finset.sum_add_distrib, smul_eq_mul] using this
  have sB1 : ∑ b ∈ B, nEnt o Y b 0 L ≤ B.card * R + B.card * D := by
    have := Finset.sum_le_sum (fun b hb => hup b Y (hBo b hb) hYC (htwB b hb))
    simp only [Finset.sum_const, smul_eq_mul] at this
    linarith [mul_add B.card R D]
  have sB2 : B.card * R ≤ ∑ b ∈ B, nEnt o Y b 0 L + B.card * D := by
    have := Finset.sum_le_sum (fun b hb => hlo b Y (hBo b hb) hYC (htwB b hb))
    simpa only [Finset.sum_const, Finset.sum_add_distrib, smul_eq_mul] using this
  -- each lap enters exactly one lobe state; the hubs alternate
  have dA := nEnt_le_domset h.1 hown0 hfA (s := x) (fun hx => hAx x hx rfl) (a := 0) (b := L) le_rfl
  have dB := nEnt_le_domset h.1 hown0 hfB (s := y) (fun hy => hBy y hy rfl) (a := 0) (b := L) le_rfl
  have eA := ent_set_le h.1 hown0 hcX hκX hAx hAinj (L := L) (o := o)
  have eB := ent_set_le h.1 hown0 hcY hκY hBy hBinj (L := L) (o := o)
  have t1 := nEnt_twin_le hI h (hI _ _ hxy) hxo hXY 0 L le_rfl
  have t2 := nEnt_twin_le hI h hxy hyo (Ne.symm hXY) 0 L le_rfl
  -- different lobe counts bound the lobe frequency
  have hRb : R ≤ A.card * D + B.card * D + 3 := by
    rcases Nat.lt_or_gt_of_ne hcard with hlt | hlt
    · have h1 := Nat.mul_le_mul_right R (show A.card + 1 ≤ B.card from hlt)
      rw [add_mul, one_mul] at h1
      linarith
    · have h1 := Nat.mul_le_mul_right R (show B.card + 1 ≤ A.card from hlt)
      rw [add_mul, one_mul] at h1
      linarith
  have hAm : A.card ≤ m := by simpa using Finset.card_le_univ A
  have hBm : B.card ≤ m := by simpa using Finset.card_le_univ B
  have hAD := Nat.mul_le_mul_right D hAm
  have hBD := Nat.mul_le_mul_right D hBm
  have hR2 : R ≤ 2 * m * D + 3 := by linarith
  have hAR := Nat.mul_le_mul hAm hR2
  linarith

section Window

/-- **Relative Lipschitz on windows.**  `nEnt_within_rel` for an arbitrary window `[a, b)`. -/
theorem nEnt_within_win {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {B : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m}
    (hS : ∀ z ∈ B, I.CycleTok z (nxt z)) {a b : ℕ} (hb : b ≤ L) {c : Fin k} (hc : c ∈ B)
    {s' : Fin m} (hs' : I.owner s' = c) :
    ∀ z d, Within I (ownStates I) B c z d → ∀ s, I.owner s = z →
      nEnt o z s a b ≤ nEnt o c s' a b + 2 * d + 1 := by
  intro z d hw
  induction hw with
  | base => intro s hs; have := nEnt_unif h.1 hown (hS c hc) hs hs' a b hb; omega
  | @step z z' d hw hz' hadj ih =>
    intro s hs
    obtain ⟨s₁, hs₁, s₁', hs₁', htw, hz₁, hz₁', hne⟩ := hadj
    have e1 := nEnt_twin_le hI h htw hz₁ hne a b hb
    have e2 := ih s₁ hz₁
    have e3 := nEnt_unif h.1 hown (hS z' hz') hs hz₁' a b hb
    omega

/-- **Rigidity on windows.**  Two states owned outside a set `C` of cycle tokens joined within `δ`,
both twinned into `C`, are entered equally often up to `2δ + 3` on every window. -/
theorem nEnt_rigid_win {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {C : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m}
    (hS : ∀ z ∈ C, I.CycleTok z (nxt z)) {δ : ℕ}
    (hconn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d)
    {s₁ s₂ s₁' s₂' : Fin m} {O₁ O₂ : Fin k} (hO₁ : O₁ ∉ C)
    (ho₂ : I.owner s₂ = O₂) (hO₂ : O₂ ∉ C) (h1 : I.twin s₁ = some s₁')
    (h1C : I.owner s₁' ∈ C)
    (h2 : I.twin s₂ = some s₂') (h2C : I.owner s₂' ∈ C) {a b : ℕ} (hb : b ≤ L) :
    nEnt o O₁ s₁ a b ≤ nEnt o O₂ s₂ a b + (2 * δ + 3) := by
  have e1 := nEnt_twin_le hI h h1 rfl (fun e => hO₁ (e ▸ h1C)) a b hb (u := O₁)
  obtain ⟨d, hd, hw⟩ := hconn _ h2C _ h1C
  have e2 := nEnt_within_win hI h hown hS (a := a) hb h2C (s' := s₂') rfl _ d hw s₁' rfl
  have e3 := nEnt_twin_le hI h (hI _ _ h2) ho₂ (fun e => hO₂ (e ▸ h2C)) a b hb
  omega

/-- **Short repeats through one cycle token.**  If `a` and `b` (owned by `X`) are twinned to two
different states of one cycle token `c ≠ X`, then on every window `X` enters `a` at most three times
more often than `b`.  So a block of `X` that avoids `b` enters `a` at most three times. -/
theorem lock_win_le {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {X c : Fin k} (hXc : X ≠ c) {nxt : Fin m → Fin m}
    (hc : I.CycleTok c nxt) {a b a' b' : Fin m} (hob : I.owner b = X)
    (ha : I.twin a = some a') (hb' : I.twin b = some b') (hoa' : I.owner a' = c)
    (hob' : I.owner b' = c) {t₁ t₂ : ℕ} (ht₂ : t₂ ≤ L) :
    nEnt o X a t₁ t₂ ≤ nEnt o X b t₁ t₂ + 3 := by
  have e1 := nEnt_twin_le hI h ha hoa' (Ne.symm hXc) t₁ t₂ ht₂ (u := X)
  have e2 := nEnt_unif h.1 hown hc hoa' hob' t₁ t₂ ht₂
  have e3 := nEnt_twin_le hI h (hI _ _ hb') hob hXc t₁ t₂ ht₂
  omega

/-- A window in which `X` never enters `b` contains at most three entries into `a`. -/
theorem block_le {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {X c : Fin k} (hXc : X ≠ c) {nxt : Fin m → Fin m}
    (hc : I.CycleTok c nxt) {a b a' b' : Fin m} (hob : I.owner b = X)
    (ha : I.twin a = some a') (hb' : I.twin b = some b') (hoa' : I.owner a' = c)
    (hob' : I.owner b' = c) {t₁ t₂ : ℕ} (ht₂ : t₂ ≤ L)
    (hno : ∀ t, t₁ ≤ t → t < t₂ → o t ≠ some (X, b)) :
    nEnt o X a t₁ t₂ ≤ 3 := by
  have e := lock_win_le hI h hown hXc hc hob ha hb' hoa' hob' ht₂ (t₁ := t₁)
  have h0 : nEnt o X b t₁ t₂ = 0 := by
    unfold nEnt entSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht
    rw [Finset.mem_Ico] at ht
    exact hno t ht.1 ht.2
  omega

end Window

end MX
