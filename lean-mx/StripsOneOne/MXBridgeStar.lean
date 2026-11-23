import StripsOneOne.MXPhase

/-!
# Mutual tops over bridge stars are polynomial (HANDOFF.md §43)

**The class (`BridgeStar`).**
* Two tokens `X ≠ Y` are bidirectional stars with hubs `hx`, `hy`, and `twin hx = hy`.
* All other tokens are cycle tokens.  A labelling `cmp` puts twinned cycle tokens into the same
  component.
* Every leaf of `X` or `Y` is untwinned or twinned into a cycle token.
* Each component is attached to at most one leaf of `X` and at most one leaf of `Y`.

**Theorem (`bridgeStar_reach`).**  If `c₁` is reachable from a valid `c₀`, it is reachable in at
most `m² · (6E + 9)` moves, `E = m · (2k − 1)`.  So cheapest runs are polynomial
(`bridgeStar_shortest`).

The proof is constructive and works for an arbitrary run `ρ`.
* *Mixed configurations* (`mix`): `X`, `Y` sit on given states, and every component `d` sits at its
  position at its own time `κ d` of `ρ`.
* *Steps*:
  * single hub moves (`moveX_out`, `moveX_in`, `moveY_out`, `moveY_in`);
  * *advances* of components that `X`, `Y` do not block (`adv`, from `advance_bound`);
  * segments of `ρ` in which `X` and `Y` use at most one leaf each (`seg`, from `segment_bound`).
* **Teleport lemma** (`teleport`): if `X` and `Y` are in the same places at times `t ≤ t′`, then
  `conf t′` is reachable from `conf t` in `≤ 6E + 8` moves.  The cases are
  * `X` on its hub: `tpA1`, `tpA2`, or a segment;
  * `Y` on its hub: by symmetry;
  * both on leaves: `tpC1`, `tpC2`, or a segment.
* **Loop erasure** (`erase`): jump from each time to the last time with the same positions of `X`
  and `Y`.  There are at most `m²` distinct position pairs.
-/

open Classical

namespace MX

variable {k m : ℕ}

/-- A star top: two stars with twinned hubs whose leaves are untwinned or twinned into components.
Nothing is assumed about the components. -/
structure StarTop (I : Inst k m) (X Y : Fin k) (hx hy : Fin m) (cmp : Fin k → ℕ) : Prop where
  ne : X ≠ Y
  hxo : I.owner hx = X
  hyo : I.owner hy = Y
  htw : I.twin hx = some hy
  starX : ∀ s s', I.owner s = X →
    (I.edge s s' ↔ (s = hx ∧ I.owner s' = X ∧ s' ≠ hx) ∨ (s ≠ hx ∧ s' = hx))
  starY : ∀ s s', I.owner s = Y →
    (I.edge s s' ↔ (s = hy ∧ I.owner s' = Y ∧ s' ≠ hy) ∨ (s ≠ hy ∧ s' = hy))
  comp : ∀ s s', I.twin s = some s' → I.owner s ≠ X → I.owner s ≠ Y → I.owner s' ≠ X →
    I.owner s' ≠ Y → cmp (I.owner s) = cmp (I.owner s')
  leafX : ∀ ℓ s', I.owner ℓ = X → ℓ ≠ hx → I.twin ℓ = some s' → I.owner s' ≠ X ∧ I.owner s' ≠ Y
  leafY : ∀ ℓ s', I.owner ℓ = Y → ℓ ≠ hy → I.twin ℓ = some s' → I.owner s' ≠ X ∧ I.owner s' ≠ Y

/-- The bridge-star top: a star top in which each component is attached to at most one leaf of each
star. -/
structure BridgeTop (I : Inst k m) (X Y : Fin k) (hx hy : Fin m) (cmp : Fin k → ℕ) : Prop
    extends StarTop I X Y hx hy cmp where
  oneX : ∀ ℓ ℓ' s s', I.owner ℓ = X → ℓ ≠ hx → I.owner ℓ' = X → ℓ' ≠ hx → I.twin ℓ = some s →
    I.twin ℓ' = some s' → cmp (I.owner s) = cmp (I.owner s') → ℓ = ℓ'
  oneY : ∀ ℓ ℓ' s s', I.owner ℓ = Y → ℓ ≠ hy → I.owner ℓ' = Y → ℓ' ≠ hy → I.twin ℓ = some s →
    I.twin ℓ' = some s' → cmp (I.owner s) = cmp (I.owner s') → ℓ = ℓ'

/-- The bridge-star class: a bridge-star top whose components consist of cycle tokens. -/
structure BridgeStar (I : Inst k m) (X Y : Fin k) (hx hy : Fin m) (cmp : Fin k → ℕ)
    (nxt : Fin k → Fin m → Fin m) : Prop extends BridgeTop I X Y hx hy cmp where
  cyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z)

variable {I : Inst k m} {X Y : Fin k} {hx hy : Fin m} {cmp : Fin k → ℕ}
  {nxt : Fin k → Fin m → Fin m}

/-- A star top is symmetric in `X` and `Y`. -/
theorem StarTop.swap (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin) :
    StarTop I Y X hy hx cmp where
  ne := hB.ne.symm
  hxo := hB.hyo
  hyo := hB.hxo
  htw := hI _ _ hB.htw
  starX := hB.starY
  starY := hB.starX
  comp := fun s s' h a b c d => hB.comp s s' h b a d c
  leafX := fun ℓ s' a b c => (hB.leafY ℓ s' a b c).symm
  leafY := fun ℓ s' a b c => (hB.leafX ℓ s' a b c).symm

/-- The top is symmetric in `X` and `Y`. -/
theorem BridgeTop.swap (hB : BridgeTop I X Y hx hy cmp) (hI : I.SymmTwin) :
    BridgeTop I Y X hy hx cmp where
  toStarTop := hB.toStarTop.swap hI
  oneX := hB.oneY
  oneY := hB.oneX

/-- The class is symmetric in `X` and `Y`. -/
theorem BridgeStar.swap (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin) :
    BridgeStar I Y X hy hx cmp nxt where
  toBridgeTop := hB.toBridgeTop.swap hI
  cyc := fun z h1 h2 => hB.cyc z h2 h1

/-- A state is attached to component `d`: its twin belongs to a token of `d`. -/
def attached (I : Inst k m) (cmp : Fin k → ℕ) (ℓ : Fin m) (d : ℕ) : Prop :=
  ∃ s, I.twin ℓ = some s ∧ cmp (I.owner s) = d

lemma attached_unique {ℓ : Fin m} {d d' : ℕ} (h : attached I cmp ℓ d)
    (h' : attached I cmp ℓ d') : d = d' := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', rfl⟩ := h'
  rw [hs] at hs'; cases hs'; rfl

lemma attached_of_twin {ℓ s : Fin m} (h : I.twin ℓ = some s) :
    attached I cmp ℓ (cmp (I.owner s)) := ⟨s, h, rfl⟩

/-! ### Mixed configurations and bounded reachability -/

/-- `X` on `px`, `Y` on `py`, every other token at its position at time `κ (cmp z)` of the run. -/
def mix (conf : ℕ → Conf k m) (X Y : Fin k) (cmp : Fin k → ℕ) (px py : Fin m) (κ : ℕ → ℕ) :
    Conf k m :=
  fun z => if z = X then px else if z = Y then py else conf (κ (cmp z)) z

/-- Update of the clocks on a set of components. -/
noncomputable def upd (P : ℕ → Prop) (τ : ℕ) (κ : ℕ → ℕ) : ℕ → ℕ := fun d => if P d then τ else κ d

lemma mix_swap {conf : ℕ → Conf k m} (hne : X ≠ Y) (px py : Fin m) (κ : ℕ → ℕ) :
    mix conf Y X cmp py px κ = mix conf X Y cmp px py κ := by
  funext z
  simp only [mix]
  by_cases hX : z = X
  · subst hX; simp [hne]
  · by_cases hY : z = Y
    · subst hY; simp [hX]
    · simp [hX, hY]

lemma mix_congr {conf : ℕ → Conf k m} {px py : Fin m} {κ κ' : ℕ → ℕ}
    (h : ∀ z, z ≠ X → z ≠ Y → κ (cmp z) = κ' (cmp z)) :
    mix conf X Y cmp px py κ = mix conf X Y cmp px py κ' := by
  funext z
  simp only [mix]
  split_ifs with h1 h2
  · rfl
  · rfl
  · rw [h z h1 h2]

lemma mix_eq_conf {conf : ℕ → Conf k m} {t : ℕ} {px py : Fin m} {κ : ℕ → ℕ}
    (hX : conf t X = px) (hY : conf t Y = py) (h : ∀ z, z ≠ X → z ≠ Y → κ (cmp z) = t) :
    mix conf X Y cmp px py κ = conf t := by
  funext z
  simp only [mix]
  split_ifs with h1 h2
  · rw [h1, hX]
  · rw [h2, hY]
  · rw [h z h1 h2]

/-- Owners and validity. -/
def Inv (I : Inst k m) (c : Conf k m) : Prop := (∀ z, I.owner (c z) = z) ∧ Valid I c

lemma reach_inv (hI : I.SymmTwin) {c c' : Conf k m} {N : ℕ} (h : Reach I c c' N)
    (hv : Inv I c) : Inv I c' := by
  obtain ⟨conf, o, L, hr, h0, hL, _⟩ := h
  rw [← hL]
  exact ⟨owner_conf hr (by rw [h0]; exact hv.1) L le_rfl,
    valid_run hI hr (by rw [h0]; exact hv.2) L le_rfl⟩

/-- Reachability in at most `B` moves. -/
def RB (I : Inst k m) (c c' : Conf k m) (B : ℕ) : Prop := ∃ N ≤ B, Reach I c c' N

lemma RB.mono {c c' : Conf k m} {B B' : ℕ} (h : RB I c c' B) (hB : B ≤ B') : RB I c c' B' := by
  obtain ⟨N, hN, hr⟩ := h; exact ⟨N, le_trans hN hB, hr⟩

lemma RB.bind (hI : I.SymmTwin) {c c' c'' : Conf k m} {B₁ B₂ : ℕ} (hv : Inv I c)
    (h₁ : RB I c c' B₁) (h₂ : Inv I c' → RB I c' c'' B₂) : RB I c c'' (B₁ + B₂) := by
  obtain ⟨N₁, hN₁, hr₁⟩ := h₁
  obtain ⟨N₂, hN₂, hr₂⟩ := h₂ (reach_inv hI hr₁ hv)
  exact ⟨N₁ + N₂, by omega, reach_trans hr₁ hr₂⟩

lemma RB.trans {c c' c'' : Conf k m} {B₁ B₂ : ℕ} (h₁ : RB I c c' B₁) (h₂ : RB I c' c'' B₂) :
    RB I c c'' (B₁ + B₂) := by
  obtain ⟨N₁, hN₁, hr₁⟩ := h₁
  obtain ⟨N₂, hN₂, hr₂⟩ := h₂
  exact ⟨N₁ + N₂, by omega, reach_trans hr₁ hr₂⟩

lemma RB.cast {c c' d d' : Conf k m} {B : ℕ} (h : RB I c c' B) (e₁ : c = d) (e₂ : c' = d') :
    RB I d d' B := by
  subst e₁; subst e₂; exact h

lemma RB.refl (c : Conf k m) (B : ℕ) : RB I c c B :=
  ⟨0, Nat.zero_le _, fun _ => c, fun _ => none, 0, fun t ht => absurd ht (by omega), rfl, rfl,
    by simp [nMoves]⟩

lemma reach_one {c c' : Conf k m} {i : Fin k} {s : Fin m} (hc : I.CanMove c i s)
    (he : c' = Function.update c i s) : RB I c c' 1 := by
  refine ⟨1, le_rfl, fun t => if t = 0 then c else c',
    fun t => if t = 0 then some (i, s) else none, 1, ?_, by simp, by simp, ?_⟩
  · intro t ht
    have : t = 0 := by omega
    subst this
    simp only [ite_true, show (0 : ℕ) + 1 ≠ 0 by omega, ite_false]
    exact ⟨hc, he⟩
  · unfold nMoves; simp

/-- A step of the run. -/
lemma reach_step {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {r : ℕ} (hr : r < L) : RB I (conf r) (conf (r + 1)) 1 := by
  refine ⟨nMoves (fun t => o (r + t)) 1, ?_, fun t => conf (r + t), fun t => o (r + t), 1, ?_,
    by simp, by simp, rfl⟩
  · unfold nMoves
    calc _ ≤ (Finset.range 1).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  · intro t ht
    have : t = 0 := by omega
    subst this
    simpa using h r hr

/-! ### Basic facts -/

section Basic

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Who moved. -/
lemma moved_of_ne (h : IsRun I conf o L) {r : ℕ} (hr : r < L) {z : Fin k}
    (hne : conf (r + 1) z ≠ conf r z) : o r = some (z, conf (r + 1) z) := by
  have hs := h r hr
  cases hot : o r with
  | none => rw [hot] at hs; rw [hs] at hne; exact absurd rfl hne
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at hs
    by_cases hzi : z = i
    · subst hzi; rw [hs.2, Function.update_self]
    · rw [hs.2, Function.update_of_ne hzi] at hne; exact absurd rfl hne

lemma others_stay (h : IsRun I conf o L) {r : ℕ} (hr : r < L) {i w : Fin k} {s : Fin m}
    (hot : o r = some (i, s)) (hw : w ≠ i) : conf (r + 1) w = conf r w := by
  have hs := h r hr
  rw [hot] at hs
  rw [hs.2, Function.update_of_ne hw]

/-- The twin of a leaf entered by a move is free before the move. -/
lemma free_of_move (h : IsRun I conf o L) {r : ℕ} (hr : r < L) {i : Fin k} {s : Fin m}
    (hot : o r = some (i, s)) : ∀ j, j ≠ i → I.twin s ≠ some (conf r j) := by
  have hs := h r hr
  rw [hot] at hs
  exact hs.1.2.2

lemma free_of_valid (hval : ∀ t, Valid I (conf t)) {σ : ℕ} {i : Fin k} :
    ∀ j, j ≠ i → I.twin (conf σ i) ≠ some (conf σ j) :=
  fun j hj => hval σ i j (Ne.symm hj)

lemma free_of_clock (hown : ∀ t z, I.owner (conf t z) = z) {W : Fin k} {ℓ : Fin m}
    {κ : ℕ → ℕ} {σ : ℕ} (hσ : ∀ j, j ≠ W → I.twin ℓ ≠ some (conf σ j))
    (hκ : ∀ s', I.twin ℓ = some s' → κ (cmp (I.owner s')) = σ) :
    ∀ j, j ≠ W → I.twin ℓ ≠ some (conf (κ (cmp j)) j) := by
  intro j hjW e
  have := hκ _ e
  rw [hown] at this
  rw [this] at e
  exact hσ j hjW e

end Basic

/-! ### Steps -/

section Steps

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

theorem StarTop.moveX_out (hB : StarTop I X Y hx hy cmp)
    (hown : ∀ t z, I.owner (conf t z) = z) {ℓ py : Fin m} (κ : ℕ → ℕ) (hℓ : I.owner ℓ = X)
    (hℓx : ℓ ≠ hx) (hpy : py ≠ hy) :
    RB I (mix conf X Y cmp ℓ py κ) (mix conf X Y cmp hx py κ) 1 := by
  refine reach_one (i := X) (s := hx) ⟨?_, hB.hxo, ?_⟩ ?_
  · simp only [mix, ite_true]
    exact (hB.starX ℓ hx hℓ).2 (Or.inr ⟨hℓx, rfl⟩)
  · intro j hj e
    rw [hB.htw] at e
    have e' := (Option.some_inj.1 e).symm
    simp only [mix, hj, ite_false] at e'
    split_ifs at e' with hjY
    · exact hpy e'
    · have := hown (κ (cmp j)) j
      rw [e', hB.hyo] at this
      exact hjY this.symm
  · funext z
    by_cases hz : z = X
    · subst hz; simp [mix]
    · rw [Function.update_of_ne hz]; simp only [mix, hz, ite_false]

theorem StarTop.moveX_in (hB : StarTop I X Y hx hy cmp) {ℓ py : Fin m} (κ : ℕ → ℕ)
    (hℓ : I.owner ℓ = X) (hℓx : ℓ ≠ hx) (hpy : I.owner py = Y)
    (hfree : ∀ j, j ≠ X → j ≠ Y → I.twin ℓ ≠ some (conf (κ (cmp j)) j)) :
    RB I (mix conf X Y cmp hx py κ) (mix conf X Y cmp ℓ py κ) 1 := by
  refine reach_one (i := X) (s := ℓ) ⟨?_, hℓ, ?_⟩ ?_
  · simp only [mix, ite_true]
    exact (hB.starX hx ℓ hB.hxo).2 (Or.inl ⟨rfl, hℓ, hℓx⟩)
  · intro j hj e
    simp only [mix, hj, ite_false] at e
    split_ifs at e with hjY
    · have := (hB.leafX ℓ py hℓ hℓx e).2
      exact this hpy
    · exact hfree j hj hjY e
  · funext z
    by_cases hz : z = X
    · subst hz; simp [mix]
    · rw [Function.update_of_ne hz]; simp only [mix, hz, ite_false]

theorem StarTop.moveY_out (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (hown : ∀ t z, I.owner (conf t z) = z) {ℓ px : Fin m} (κ : ℕ → ℕ) (hℓ : I.owner ℓ = Y)
    (hℓy : ℓ ≠ hy) (hpx : px ≠ hx) :
    RB I (mix conf X Y cmp px ℓ κ) (mix conf X Y cmp px hy κ) 1 := by
  have := (hB.swap hI).moveX_out (conf := conf) hown κ hℓ hℓy hpx
  rwa [mix_swap hB.ne, mix_swap hB.ne] at this

theorem StarTop.moveY_in (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    {ℓ px : Fin m} (κ : ℕ → ℕ) (hℓ : I.owner ℓ = Y) (hℓy : ℓ ≠ hy) (hpx : I.owner px = X)
    (hfree : ∀ j, j ≠ X → j ≠ Y → I.twin ℓ ≠ some (conf (κ (cmp j)) j)) :
    RB I (mix conf X Y cmp px hy κ) (mix conf X Y cmp px ℓ κ) 1 := by
  have := (hB.swap hI).moveX_in (conf := conf) κ hℓ hℓy hpx
    (fun j h1 h2 => hfree j h2 h1)
  rwa [mix_swap hB.ne, mix_swap hB.ne] at this

/-- **Advance** of the components in `P`. -/
theorem BridgeStar.adv (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) (P : ℕ → Prop)
    {τ τ' : ℕ} (hττ : τ ≤ τ') (hτ' : τ' ≤ L) {px py : Fin m} {κ : ℕ → ℕ}
    (hinv : Inv I (mix conf X Y cmp px py κ))
    (hκ : ∀ z, z ≠ X → z ≠ Y → P (cmp z) → κ (cmp z) = τ)
    (hnbX : ∀ r, τ ≤ r → r < τ' → ∀ i s, o r = some (i, s) → i ≠ X → i ≠ Y → P (cmp i) →
      I.twin s ≠ some px)
    (hnbY : ∀ r, τ ≤ r → r < τ' → ∀ i s, o r = some (i, s) → i ≠ X → i ≠ Y → P (cmp i) →
      I.twin s ≠ some py) :
    RB I (mix conf X Y cmp px py κ) (mix conf X Y cmp px py (upd P τ' κ))
      (m * (2 * k - 1)) := by
  set Q : Fin k → Prop := fun z => z ≠ X ∧ z ≠ Y ∧ P (cmp z) with hQ
  obtain ⟨N, hN, hr⟩ := advance_bound hI h (fun t _ z => hown t z) Q nxt
    (fun z hz => hB.cyc z hz.1 hz.2.1) _ hinv.1 hinv.2 hττ hτ'
    (by
      intro z hz
      simp only [mix, hz.1, hz.2.1, ite_false]
      rw [hκ z hz.1 hz.2.1 hz.2.2])
    (by
      intro r h1 h2 i s hot hQi w hQw e
      have hmv := h r (by omega)
      rw [hot] at hmv
      have hos : I.owner s = i := hmv.1.2.1
      by_cases hwX : w = X
      · subst hwX
        simp only [mix, ite_true] at e
        exact hnbX r h1 h2 i s hot hQi.1 hQi.2.1 hQi.2.2 e
      · by_cases hwY : w = Y
        · subst hwY
          simp only [mix, hwX, ite_false, ite_true] at e
          exact hnbY r h1 h2 i s hot hQi.1 hQi.2.1 hQi.2.2 e
        · simp only [mix, hwX, hwY, ite_false] at e
          have hw : I.owner (conf (κ (cmp w)) w) = w := hown _ w
          have := hB.comp s _ e (by rw [hos]; exact hQi.1) (by rw [hos]; exact hQi.2.1)
            (by rw [hw]; exact hwX) (by rw [hw]; exact hwY)
          rw [hos, hw] at this
          exact hQw ⟨hwX, hwY, this ▸ hQi.2.2⟩)
  refine ⟨N, hN, ?_⟩
  convert hr using 1
  funext z
  simp only [mix, upd, hQ]
  by_cases hzX : z = X
  · simp [hzX]
  · by_cases hzY : z = Y
    · simp [hzY]
    · simp only [hzX, hzY, ite_false, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> rfl

/-- A resting state that is not attached to `P` never blocks a move of `P`. -/
lemma nb_det (hI : I.SymmTwin) (h : IsRun I conf o L) {P : ℕ → Prop} {p : Fin m}
    (hdet : ∀ s', I.twin p = some s' → I.owner s' ≠ X → I.owner s' ≠ Y →
      ¬ P (cmp (I.owner s'))) {τ τ' : ℕ} (hτ' : τ' ≤ L) :
    ∀ r, τ ≤ r → r < τ' → ∀ i s, o r = some (i, s) → i ≠ X → i ≠ Y → P (cmp i) →
      I.twin s ≠ some p := by
  intro r _ h2 i s hot hX hY hP e
  have hmv := h r (by omega)
  rw [hot] at hmv
  have hos : I.owner s = i := hmv.1.2.1
  exact hdet s (hI _ _ e) (by rw [hos]; exact hX) (by rw [hos]; exact hY) (by rw [hos]; exact hP)

lemma StarTop.det_hx (hB : StarTop I X Y hx hy cmp) (P : ℕ → Prop) :
    ∀ s', I.twin hx = some s' → I.owner s' ≠ X → I.owner s' ≠ Y → ¬ P (cmp (I.owner s')) := by
  intro s' e _ hY
  rw [hB.htw] at e; cases e
  exact absurd hB.hyo hY

lemma StarTop.det_hy (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (P : ℕ → Prop) :
    ∀ s', I.twin hy = some s' → I.owner s' ≠ X → I.owner s' ≠ Y → ¬ P (cmp (I.owner s')) := by
  intro s' e hX _
  rw [hI _ _ hB.htw] at e; cases e
  exact absurd hB.hxo hX

lemma det_leaf {P : ℕ → Prop} {ℓ : Fin m} (hP : ∀ d, attached I cmp ℓ d → ¬ P d) :
    ∀ s', I.twin ℓ = some s' → I.owner s' ≠ X → I.owner s' ≠ Y → ¬ P (cmp (I.owner s')) :=
  fun s' e _ _ => hP _ (attached_of_twin e)

/-- A token that rests on `p` in the run never sees `p`'s twin entered. -/
lemma nb_stay (h : IsRun I conf o L) {W : Fin k} {p : Fin m} {τ τ' : ℕ} (hτ' : τ' ≤ L)
    (hst : ∀ r, τ ≤ r → r < τ' → conf r W = p) :
    ∀ r, τ ≤ r → r < τ' → ∀ i s, o r = some (i, s) → i ≠ X → i ≠ Y → i ≠ W →
      I.twin s ≠ some p := by
  intro r h1 h2 i s hot _ _ hW e
  rw [← hst r h1 h2] at e
  exact free_of_move h (by omega) hot W (Ne.symm hW) e

lemma onEveryReturn_two {f : Fin m → Fin m} {a b : Fin m} (hab : a ≠ b) (hf : f a = b) :
    OnEveryReturn f a b := by
  intro j hj hfix
  refine ⟨1, one_pos, ?_, by simpa using hf⟩
  by_contra hj1
  have : j = 1 := by omega
  subst this
  simp only [Function.iterate_one] at hfix
  exact hab (hf ▸ hfix).symm

/-- **Segments** in which `X` uses at most the leaf `aX` and `Y` at most the leaf `cY`. -/
theorem BridgeStar.seg (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L) {aX cY : Fin m}
    (haX : I.owner aX = X) (hcY : I.owner cY = Y)
    (hin : ∀ r, t ≤ r → r ≤ t' → (conf r X = hx ∨ conf r X = aX) ∧
      (conf r Y = hy ∨ conf r Y = cY)) :
    RB I (conf t) (conf t') (m * (2 * k - 1)) := by
  set St : Fin k → Set (Fin m) := fun z =>
    if z = X then {s | s = hx ∨ s = aX} else if z = Y then {s | s = hy ∨ s = cY}
    else {s | I.owner s = z} with hSt
  set nx : Fin k → Fin m → Fin m := fun z =>
    if z = X then (fun s => if s = hx then aX else hx)
    else if z = Y then (fun s => if s = hy then cY else hy) else nxt z with hnx
  have hXY := hB.ne
  refine segment_bound hI h (fun t _ z => hown t z) (fun t _ => hval t) St nx ?_ ?_ ?_ htt ht' ?_
  · intro z s hs
    simp only [hSt] at hs
    split_ifs at hs with h1 h2
    · rcases hs with rfl | rfl
      · rw [hB.hxo, h1]
      · rw [haX, h1]
    · rcases hs with rfl | rfl
      · rw [hB.hyo, h2]
      · rw [hcY, h2]
    · exact hs
  · intro z s s' hs hs' he ho
    simp only [hSt] at hs hs'
    simp only [hnx]
    split_ifs at hs hs' ⊢ with h1 h2
    · subst h1
      have hst := (hB.starX s s' ho).1 he
      dsimp only
      by_cases hsx : s = hx
      · rw [ite_eq_left hsx]
        rcases hst with ⟨_, _, hne⟩ | ⟨hne, _⟩
        · rcases hs' with rfl | rfl
          · exact absurd rfl hne
          · rfl
        · exact absurd hsx hne
      · rw [ite_eq_right hsx]
        rcases hst with ⟨e, _⟩ | ⟨_, e⟩
        · exact absurd e hsx
        · exact e
    · subst h2
      have hst := (hB.starY s s' ho).1 he
      dsimp only
      by_cases hsy : s = hy
      · rw [ite_eq_left hsy]
        rcases hst with ⟨_, _, hne⟩ | ⟨hne, _⟩
        · rcases hs' with rfl | rfl
          · exact absurd rfl hne
          · rfl
        · exact absurd hsy hne
      · rw [ite_eq_right hsy]
        rcases hst with ⟨e, _⟩ | ⟨_, e⟩
        · exact absurd e hsy
        · exact e
    · exact (hB.cyc z h1 h2).1 s s' ho he
  · intro z s hs s' hs' hne
    simp only [hSt] at hs hs'
    simp only [hnx]
    split_ifs at hs hs' ⊢ with h1 h2
    · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
      · exact absurd rfl hne
      · exact onEveryReturn_two (Ne.symm hne) (by simp [Ne.symm hne])
      · exact onEveryReturn_two (Ne.symm hne) (by simp)
      · exact absurd rfl hne
    · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
      · exact absurd rfl hne
      · exact onEveryReturn_two (Ne.symm hne) (by simp [Ne.symm hne])
      · exact onEveryReturn_two (Ne.symm hne) (by simp)
      · exact absurd rfl hne
    · exact (hB.cyc z h1 h2).2 s s' hs hs' hne
  · intro r h1 h2 z
    simp only [hSt]
    split_ifs with hzX hzY
    · subst hzX; exact (hin r h1 h2).1
    · subst hzY; exact (hin r h1 h2).2
    · exact hown r z

/-- While `X` sits on its hub, `Y` cannot move. -/
theorem StarTop.Y_stays (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t₁ t₂ : ℕ} (ht₂ : t₂ ≤ L)
    (hX : ∀ r, t₁ ≤ r → r ≤ t₂ → conf r X = hx) :
    ∀ r, t₁ ≤ r → r ≤ t₂ → conf r Y = conf t₁ Y := by
  intro r h1 h2
  induction r with
  | zero => have : t₁ = 0 := by omega
            subst this; rfl
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le h1 with e | hlt
    · rw [← e]
    · have ih' := ih (by omega) (by omega)
      rw [← ih']
      by_contra hne
      have hot := moved_of_ne h (by omega) hne
      have hmv := h r (by omega)
      rw [hot] at hmv
      have hXr := hX r (by omega) (by omega)
      have hYne : conf r Y ≠ hy := by
        intro e
        have := hval r X Y hB.ne
        rw [hXr, e, hB.htw] at this
        exact this rfl
      have hs : conf (r + 1) Y = hy := by
        rcases (hB.starY _ _ (hown r Y)).1 hmv.1.1 with ⟨e, _⟩ | ⟨_, e⟩
        · exact absurd e hYne
        · exact e
      have := hmv.1.2.2 X hB.ne
      rw [hs, hI _ _ hB.htw, hXr] at this
      exact this rfl

end Steps

/-! ### Teleports -/

section Teleport

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Teleport, case A1**: `X` on its hub at both ends, `Y` on the leaf `c`; in between `X` visits a
leaf `a` (at time `s`) of a component not attached to `c`. -/
theorem BridgeStar.tpA1 (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' s : ℕ} (hts : t ≤ s) (hst' : s ≤ t') (ht' : t' ≤ L)
    (hX : conf t X = hx) (hX' : conf t' X = hx) (hY' : conf t' Y = conf t Y)
    (hsX : conf s X ≠ hx)
    (hsep : ∀ d, attached I cmp (conf s X) d → ¬ attached I cmp (conf t Y) d) :
    RB I (conf t) (conf t') (4 * (m * (2 * k - 1)) + 4) := by
  set E := m * (2 * k - 1) with hE
  set c := conf t Y with hc
  set a := conf s X with ha
  have hcY : I.owner c = Y := hown t Y
  have haX : I.owner a = X := hown s X
  have hchy : c ≠ hy := by
    intro e; have := hval t X Y hB.ne; rw [hX, ← hc, e, hB.htw] at this; exact this rfl
  have htt' : t ≤ t' := le_trans hts hst'
  have hsL : s ≤ L := le_trans hst' ht'
  set κ0 : ℕ → ℕ := fun _ => t with hκ0
  have e0 : mix conf X Y cmp hx c κ0 = conf t := mix_eq_conf hX rfl (fun _ _ _ => rfl)
  have hv0 : Inv I (mix conf X Y cmp hx c κ0) := by rw [e0]; exact ⟨hown t, hval t⟩
  set P1 : ℕ → Prop := fun d => ¬ attached I cmp c d ∧ ¬ attached I cmp a d with hP1
  set P2 : ℕ → Prop := fun d => attached I cmp a d with hP2
  set P5 : ℕ → Prop := fun d => attached I cmp c d with hP5
  set κ1 := upd P1 t' κ0 with hκ1
  set κ2 := upd P2 s κ1 with hκ2
  set κ5 := upd P5 t' κ2 with hκ5
  set κ8 := upd P2 t' κ5 with hκ8
  have efin : mix conf X Y cmp hx c κ8 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ8, hκ5, hκ2, hκ1, upd, hP1, hP2, hP5]
    split_ifs <;> first | rfl | (exfalso; tauto))
  have k2 : ∀ d, P2 d → κ2 d = s := fun d hd => by simp only [hκ2, upd, ite_eq_left hd]
  have k5c : ∀ d, P5 d → κ5 d = t' := fun d hd => by simp only [hκ5, upd, ite_eq_left hd]
  refine RB.cast (RB.mono (RB.bind hI hv0
    (hB.adv hI h hown P1 htt' ht' hv0 (fun _ _ _ _ => rfl)
      (nb_det hI h (hB.det_hx P1) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht')) fun v1 =>
    RB.bind hI v1
    (hB.adv hI h hown P2 hts hsL v1
      (fun z _ _ hz => by
        simp only [hκ1, upd, hP1, hP2] at hz ⊢
        rw [ite_eq_right (fun hh => hh.2 hz)])
      (nb_det hI h (hB.det_hx P2) hsL)
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hP hd)) hsL)) fun v2 =>
    RB.bind hI v2
    (hB.moveX_in κ2 haX hsX hcY (fun j hj _ => free_of_clock hown (W := X)
      (free_of_valid hval (i := X)) (fun s' e => k2 _ (attached_of_twin e)) j hj)) fun v3 =>
    RB.bind hI v3 (hB.moveY_out hI hown κ2 hcY hchy hsX) fun v4 =>
    RB.bind hI v4
    (hB.adv hI h hown P5 htt' ht' v4
      (fun z _ _ hz => by
        simp only [hκ2, hκ1, upd, hP1, hP2, hP5] at hz ⊢
        rw [ite_eq_right (fun hh => hsep _ hh hz), ite_eq_right (fun hh => hh.1 hz)])
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hd hP)) ht')
      (nb_det hI h (hB.det_hy hI P5) ht')) fun v5 =>
    RB.bind hI v5
    (hB.moveY_in hI κ5 hcY hchy haX (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hY']; exact free_of_valid hval (i := Y))
      (fun s' e => k5c _ (attached_of_twin e)) j hj)) fun v6 =>
    RB.bind hI v6 (hB.moveX_out hown κ5 haX hsX hchy) fun v7 =>
    hB.adv hI h hown P2 hst' ht' v7
      (fun z _ _ hz => by
        simp only [hκ5, upd, hP5]
        rw [ite_eq_right (fun hh => hsep _ hz hh)]; exact k2 _ hz)
      (nb_det hI h (hB.det_hx P2) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hP hd)) ht'))
    (by omega)) e0 efin

/-- **Teleport, case A2**: `X` on its hub at both ends and `Y` on the leaf `c`; every leaf visited by
`X` is attached to `c`'s component; `Y` visits another leaf `c'` at time `s'`. -/
theorem BridgeStar.tpA2 (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (ht' : t' ≤ L)
    (hX : conf t X = hx) (hX' : conf t' X = hx) (hY' : conf t' Y = conf t Y)
    {s₁ : ℕ} (hs₁ : t ≤ s₁) (hs₁' : s₁ ≤ t') (hs₁X : conf s₁ X ≠ hx)
    (hall : ∀ s, t ≤ s → s ≤ t' → conf s X ≠ hx →
      ∃ d, attached I cmp (conf s X) d ∧ attached I cmp (conf t Y) d)
    {s' : ℕ} (hs't : t ≤ s') (hs't' : s' ≤ t') (hs'1 : conf s' Y ≠ hy)
    (hs'2 : conf s' Y ≠ conf t Y) :
    RB I (conf t) (conf t') (6 * (m * (2 * k - 1)) + 8) := by
  set E := m * (2 * k - 1) with hE
  set c := conf t Y with hc
  set c' := conf s' Y with hc'
  have hcY : I.owner c = Y := hown t Y
  have hc'Y : I.owner c' = Y := hown s' Y
  have hchy : c ≠ hy := by
    intro e; have := hval t X Y hB.ne; rw [hX, ← hc, e, hB.htw] at this; exact this rfl
  -- the first move of `X`
  have hp : ∃ r, t ≤ r ∧ conf (r + 1) X ≠ hx := by
    refine ⟨s₁ - 1, ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · omega
    · rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · rw [show s₁ - 1 + 1 = s₁ by omega]; exact hs₁X
  set r₀ := Nat.find hp with hr₀
  obtain ⟨hr₀t, hr₀X⟩ := Nat.find_spec hp
  have hr₀s : r₀ < t' := by
    have : r₀ ≤ s₁ - 1 := Nat.find_min' hp ⟨by
      rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · omega, by
      rcases Nat.eq_or_lt_of_le hs₁ with e | e
      · subst e; exact absurd hX hs₁X
      · rw [show s₁ - 1 + 1 = s₁ by omega]; exact hs₁X⟩
    have : s₁ ≠ t := fun e => hs₁X (e ▸ hX)
    omega
  have hXr₀ : ∀ r, t ≤ r → r ≤ r₀ → conf r X = hx := by
    intro r h1 h2
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · rw [← e]; exact hX
    · have := Nat.find_min hp (m := r - 1) (by omega)
      push Not at this
      have h3 := this (by omega)
      rwa [show r - 1 + 1 = r by omega] at h3
  set a := conf (r₀ + 1) X with ha
  have haX : I.owner a = X := hown _ X
  have hoa : o r₀ = some (X, a) := moved_of_ne h (by omega) (by rw [hXr₀ r₀ hr₀t le_rfl]; exact hr₀X)
  -- the last return of `X`
  have hr₂ex : ∃ r, r ≤ t' ∧ conf r X ≠ hx := ⟨r₀ + 1, by omega, hr₀X⟩
  set r₂ := Nat.findGreatest (fun r => conf r X ≠ hx) t' with hr₂
  have hr₂X : conf r₂ X ≠ hx := by
    obtain ⟨r, h1, h2⟩ := hr₂ex
    exact Nat.findGreatest_spec (P := fun r => conf r X ≠ hx) h1 h2
  have hr₂le : r₀ + 1 ≤ r₂ := Nat.le_findGreatest (P := fun r => conf r X ≠ hx) (by omega) hr₀X
  have hr₂t' : r₂ ≤ t' := Nat.findGreatest_le t'
  have hr₂lt : r₂ < t' := by
    rcases Nat.eq_or_lt_of_le hr₂t' with e | e
    · rw [e] at hr₂X; exact absurd hX' hr₂X
    · exact e
  have hXafter : ∀ r, r₂ < r → r ≤ t' → conf r X = hx := by
    intro r h1 h2
    by_contra hne
    exact Nat.findGreatest_is_greatest (P := fun r => conf r X ≠ hx) h1 h2 hne
  have hor₂ : o r₂ = some (X, hx) := by
    have := moved_of_ne h (r := r₂) (by omega) (z := X)
      (by rw [hXafter (r₂ + 1) (by omega) (by omega)]; exact fun e => hr₂X e.symm)
    rwa [hXafter (r₂ + 1) (by omega) (by omega)] at this
  -- the components
  obtain ⟨dD, hDa, hDc⟩ := hall (r₀ + 1) (by omega) (by omega) hr₀X
  have hr₂a : conf r₂ X = a := by
    obtain ⟨d₂, h2a, h2c⟩ := hall r₂ (by omega) hr₂t' hr₂X
    have hd := attached_unique h2c hDc
    obtain ⟨u, hu, rfl⟩ := hDa
    obtain ⟨u₂, hu₂, hu₂d⟩ := h2a
    exact hB.oneX _ _ _ _ (hown r₂ X) hr₂X haX hr₀X hu₂ hu (by rw [hu₂d, hd])
  have hca : ∀ d, attached I cmp a d ↔ attached I cmp c d := by
    intro d; constructor
    · intro hd; rw [attached_unique hd hDa]; exact hDc
    · intro hd; rw [attached_unique hd hDc]; exact hDa
  have hcc' : ∀ d, attached I cmp c d → ¬ attached I cmp c' d := by
    intro d h1 h2
    obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨u', hu', hu'd⟩ := h2
    exact hs'2 (hB.oneY _ _ _ _ hc'Y hs'1 hcY hchy hu' hu hu'd)
  -- `Y` rests on `c` while `X` is on its hub
  have hYr₀ : ∀ r, t ≤ r → r ≤ r₀ → conf r Y = c :=
    hB.Y_stays hI h hown hval (by omega) hXr₀
  have hYend : ∀ r, r₂ + 1 ≤ r → r ≤ t' → conf r Y = c := by
    have := hB.Y_stays hI h hown hval ht' (t₁ := r₂ + 1) (fun r h1 h2 => hXafter r (by omega) h2)
    intro r h1 h2
    rw [this r h1 h2, ← this t' (by omega) le_rfl, hY']
  have hYr₂ : conf r₂ Y = c := by
    rw [← others_stay h (by omega) hor₂ hB.ne.symm]; exact hYend (r₂ + 1) le_rfl (by omega)
  have hr₀s' : r₀ ≤ s' := by
    by_contra hlt
    exact hs'2 (hYr₀ s' hs't (by omega))
  -- clocks
  set κ1 : ℕ → ℕ := fun _ => r₀ with hκ1
  set P2 : ℕ → Prop := fun d => attached I cmp c' d with hP2
  set P7 : ℕ → Prop := fun d => attached I cmp c d with hP7
  set P14 : ℕ → Prop := fun d => ¬ attached I cmp c d ∧ ¬ attached I cmp c' d with hP14
  set κ2 := upd P2 s' κ1 with hκ2
  set κ7 := upd P7 r₂ κ2 with hκ7
  set κ7' := upd P7 (r₂ + 1) κ2 with hκ7'
  set κ12 := upd P7 t' κ7' with hκ12
  set κ13 := upd P2 t' κ12 with hκ13
  set κ14 := upd P14 t' κ13 with hκ14
  have e1 : mix conf X Y cmp hx c κ1 = conf r₀ :=
    mix_eq_conf (hXr₀ r₀ hr₀t le_rfl) (hYr₀ r₀ hr₀t le_rfl) (fun _ _ _ => rfl)
  have e7 : mix conf X Y cmp hx c κ7 = mix conf X Y cmp hx c κ7' := by
    funext z
    simp only [mix, hκ7, hκ7', upd]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · exact (others_stay h (by omega) hor₂ h1).symm
    · rfl
  have efin : mix conf X Y cmp hx c κ14 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ14, hκ13, hκ12, hκ7', hκ2, upd, hP2, hP7, hP14]
    split_ifs <;> first | rfl | (exfalso; tauto))
  have k2c : ∀ d, attached I cmp c d → κ2 d = r₀ := fun d hd => by
    simp only [hκ2, upd, hP2]; rw [ite_eq_right (hcc' d hd)]
  have k7c : ∀ d, attached I cmp c d → κ7 d = r₂ := fun d hd => by
    simp only [hκ7, upd, hP7]; rw [ite_eq_left hd]
  have hv1 : Inv I (mix conf X Y cmp hx c κ1) := by rw [e1]; exact ⟨hown _, hval _⟩
  have S1 : RB I (conf t) (mix conf X Y cmp hx c κ1) E := by
    rw [e1]
    exact hB.seg hI h hown hval hr₀t (by omega) hB.hxo hcY
      (fun r h1 h2 => ⟨Or.inl (hXr₀ r h1 h2), Or.inr (hYr₀ r h1 h2)⟩)
  refine RB.cast (RB.mono (RB.bind hI ⟨hown t, hval t⟩ S1 fun _ =>
    RB.bind hI hv1
    (hB.adv hI h hown P2 hr₀s' (le_trans hs't' ht') hv1 (fun _ _ _ _ => rfl)
      (nb_det hI h (hB.det_hx P2) (le_trans hs't' ht'))
      (nb_det hI h (det_leaf (fun d hd hP => hcc' d hd hP)) (le_trans hs't' ht'))) fun v2 =>
    RB.bind hI v2
    (hB.moveX_in κ2 haX hr₀X hcY (fun j hj _ => free_of_clock hown (W := X)
      (free_of_move h (by omega) hoa)
      (fun s'' e => k2c _ ((hca _).1 (attached_of_twin e))) j hj)) fun v3 =>
    RB.bind hI v3 (hB.moveY_out hI hown κ2 hcY hchy hr₀X) fun v4 =>
    RB.bind hI v4
    (hB.moveY_in hI κ2 hc'Y hs'1 haX (fun j _ hj => free_of_clock hown (W := Y)
      (free_of_valid hval (i := Y))
      (fun s'' e => by simp only [hκ2, upd, hP2]; rw [ite_eq_left (attached_of_twin e)]) j hj))
      fun v5 =>
    RB.bind hI v5 (hB.moveX_out hown κ2 haX hr₀X hs'1) fun v6 =>
    RB.bind hI v6
    (hB.adv hI h hown P7 (τ := r₀) (τ' := r₂) (by omega) (by omega) v6 (fun z _ _ hz => k2c _ hz)
      (nb_det hI h (hB.det_hx P7) (by omega))
      (nb_det hI h (det_leaf (fun d hd hP => hcc' d hP hd)) (by omega))) fun v7 =>
    RB.bind hI v7
    (hB.moveX_in κ7 haX hr₀X hc'Y (fun j hj _ => free_of_clock hown (W := X)
      (by rw [← hr₂a]; exact free_of_valid hval (i := X))
      (fun s'' e => k7c _ ((hca _).1 (attached_of_twin e))) j hj)) fun v8 =>
    RB.bind hI v8 (hB.moveY_out hI hown κ7 hc'Y hs'1 hr₀X) fun v9 =>
    RB.bind hI v9
    (hB.moveY_in hI κ7 hcY hchy haX (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hYr₂]; exact free_of_valid hval (i := Y))
      (fun s'' e => k7c _ (attached_of_twin e)) j hj)) fun v10 =>
    RB.bind hI v10 (hB.moveX_out hown κ7 haX hr₀X hchy) fun v11 =>
    RB.bind hI v11
    (RB.cast (hB.adv hI h hown P7 (τ := r₂ + 1) (by omega) ht' (e7 ▸ v11)
      (fun z _ _ hz => by simp only [hκ7', upd, hP7] at hz ⊢; rw [ite_eq_left hz])
      (nb_det hI h (hB.det_hx P7) ht')
      (fun r h1 h2 i s hot hiX hiY _ => nb_stay h ht' (W := Y)
        (fun r h1 h2 => hYend r h1 (by omega)) r h1 h2 i s hot hiX hiY hiY))
      e7.symm rfl) fun v12 =>
    RB.bind hI v12
    (hB.adv hI h hown P2 (τ := s') hs't' ht' v12
      (fun z _ _ hz => by
        simp only [hP2] at hz
        have hnc : ¬ attached I cmp c (cmp z) := fun hh => hcc' _ hh hz
        simp [hκ12, hκ7', hκ2, upd, hP7, hP2, hnc, hz])
      (nb_det hI h (hB.det_hx P2) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hcc' d hd hP)) ht')) fun v13 =>
    hB.adv hI h hown P14 (τ := r₀) (by omega) ht' v13
      (fun z _ _ hz => by
        simp only [hP14] at hz
        simp [hκ13, hκ12, hκ7', hκ2, hκ1, upd, hP7, hP2, hz.1, hz.2])
      (nb_det hI h (hB.det_hx P14) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht'))
    (by omega)) rfl efin

/-- **Teleport, case C1**: `X` and `Y` on leaves of different components at both ends. -/
theorem BridgeStar.tpC1 (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y) (hXa : conf t X ≠ hx)
    (hYc : conf t Y ≠ hy)
    (hsep : ∀ d, attached I cmp (conf t X) d → ¬ attached I cmp (conf t Y) d) :
    RB I (conf t) (conf t') (3 * (m * (2 * k - 1)) + 4) := by
  set E := m * (2 * k - 1) with hE
  set a := conf t X with ha
  set c := conf t Y with hc
  have haX : I.owner a = X := hown t X
  have hcY : I.owner c = Y := hown t Y
  set κ0 : ℕ → ℕ := fun _ => t with hκ0
  have e0 : mix conf X Y cmp a c κ0 = conf t := mix_eq_conf rfl rfl (fun _ _ _ => rfl)
  have hv0 : Inv I (mix conf X Y cmp a c κ0) := by rw [e0]; exact ⟨hown t, hval t⟩
  set P1 : ℕ → Prop := fun d => ¬ attached I cmp c d ∧ ¬ attached I cmp a d with hP1
  set PA : ℕ → Prop := fun d => attached I cmp a d with hPA
  set PC : ℕ → Prop := fun d => attached I cmp c d with hPC
  set κ1 := upd P1 t' κ0 with hκ1
  set κ3 := upd PA t' κ1 with hκ3
  set κ6 := upd PC t' κ3 with hκ6
  have efin : mix conf X Y cmp a c κ6 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ6, hκ3, hκ1, upd, hP1, hPA, hPC]
    split_ifs <;> first | rfl | (exfalso; tauto))
  refine RB.cast (RB.mono (RB.bind hI hv0
    (hB.adv hI h hown P1 htt ht' hv0 (fun _ _ _ _ => rfl)
      (nb_det hI h (det_leaf (fun d hd hP => hP.2 hd)) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht')) fun v1 =>
    RB.bind hI v1 (hB.moveX_out hown κ1 haX hXa hYc) fun v2 =>
    RB.bind hI v2
    (hB.adv hI h hown PA (τ := t) htt ht' v2
      (fun z _ _ hz => by
        simp only [hPA] at hz
        simp [hκ1, hκ0, upd, hP1, hz])
      (nb_det hI h (hB.det_hx PA) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hP hd)) ht')) fun v3 =>
    RB.bind hI v3
    (hB.moveX_in κ3 haX hXa hcY (fun j hj _ => free_of_clock hown (W := X)
      (by rw [← hX']; exact free_of_valid hval (i := X))
      (fun s'' e => by simp [hκ3, upd, hPA, attached_of_twin e]) j hj)) fun v4 =>
    RB.bind hI v4 (hB.moveY_out hI hown κ3 hcY hYc hXa) fun v5 =>
    RB.bind hI v5
    (hB.adv hI h hown PC (τ := t) htt ht' v5
      (fun z _ _ hz => by
        simp only [hPC] at hz
        have hna : ¬ attached I cmp a (cmp z) := fun hh => hsep _ hh hz
        simp [hκ3, hκ1, hκ0, upd, hPA, hP1, hz, hna])
      (nb_det hI h (det_leaf (fun d hd hP => hsep d hd hP)) ht')
      (nb_det hI h (hB.det_hy hI PC) ht')) fun v6 =>
    hB.moveY_in hI κ6 hcY hYc haX (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hY']; exact free_of_valid hval (i := Y))
      (fun s'' e => by simp [hκ6, upd, hPC, attached_of_twin e]) j hj))
    (by omega)) e0 efin

/-- **Teleport, case C2**: `X` and `Y` on leaves of a common component at both ends; in between `X`
visits another leaf `a'` at time `s`. -/
theorem BridgeStar.tpC2 (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (ht' : t' ≤ L)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y) (hXa : conf t X ≠ hx)
    (hYc : conf t Y ≠ hy)
    (hsame : ∃ d, attached I cmp (conf t X) d ∧ attached I cmp (conf t Y) d)
    {s : ℕ} (hts : t ≤ s) (hst' : s ≤ t') (hs1 : conf s X ≠ hx) (hs2 : conf s X ≠ conf t X) :
    RB I (conf t) (conf t') (4 * (m * (2 * k - 1)) + 6) := by
  set E := m * (2 * k - 1) with hE
  set a := conf t X with ha
  set c := conf t Y with hc
  set a' := conf s X with ha'
  have haX : I.owner a = X := hown t X
  have hcY : I.owner c = Y := hown t Y
  have ha'X : I.owner a' = X := hown s X
  have htt : t ≤ t' := le_trans hts hst'
  have hsL : s ≤ L := le_trans hst' ht'
  obtain ⟨dD, hDa, hDc⟩ := hsame
  have hca : ∀ d, attached I cmp c d → attached I cmp a d := by
    intro d hd; rw [attached_unique hd hDc]; exact hDa
  have haa' : ∀ d, attached I cmp a' d → ¬ attached I cmp a d := by
    intro d h1 h2
    obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨u', hu', hu'd⟩ := h2
    exact hs2 (hB.oneX _ _ _ _ ha'X hs1 haX hXa hu hu' hu'd.symm)
  set κ0 : ℕ → ℕ := fun _ => t with hκ0
  have e0 : mix conf X Y cmp a c κ0 = conf t := mix_eq_conf rfl rfl (fun _ _ _ => rfl)
  have hv0 : Inv I (mix conf X Y cmp a c κ0) := by rw [e0]; exact ⟨hown t, hval t⟩
  set P1 : ℕ → Prop := fun d => ¬ attached I cmp a d ∧ ¬ attached I cmp a' d with hP1
  set P2 : ℕ → Prop := fun d => attached I cmp a' d with hP2
  set PA : ℕ → Prop := fun d => attached I cmp a d with hPA
  set κ1 := upd P1 t' κ0 with hκ1
  set κ2 := upd P2 s κ1 with hκ2
  set κ6 := upd PA t' κ2 with hκ6
  set κ10 := upd P2 t' κ6 with hκ10
  have efin : mix conf X Y cmp a c κ10 = conf t' := mix_eq_conf hX' hY' (by
    intro z _ _
    simp only [hκ10, hκ6, hκ2, hκ1, upd, hP1, hP2, hPA]
    split_ifs <;> first | rfl | (exfalso; tauto))
  refine RB.cast (RB.mono (RB.bind hI hv0
    (hB.adv hI h hown P1 htt ht' hv0 (fun _ _ _ _ => rfl)
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 hd)) ht')
      (nb_det hI h (det_leaf (fun d hd hP => hP.1 (hca d hd))) ht')) fun v1 =>
    RB.bind hI v1
    (hB.adv hI h hown P2 (τ := t) hts hsL v1
      (fun z _ _ hz => by
        simp only [hP2] at hz
        simp [hκ1, hκ0, upd, hP1, hz])
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP hd)) hsL)
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP (hca d hd))) hsL)) fun v2 =>
    RB.bind hI v2 (hB.moveX_out hown κ2 haX hXa hYc) fun v3 =>
    RB.bind hI v3
    (hB.moveX_in κ2 ha'X hs1 hcY (fun j hj _ => free_of_clock hown (W := X)
      (free_of_valid hval (i := X))
      (fun s'' e => by
        have he : attached I cmp a' (cmp (I.owner s'')) := attached_of_twin e
        simp [hκ2, upd, hP2, he]) j hj)) fun v4 =>
    RB.bind hI v4 (hB.moveY_out hI hown κ2 hcY hYc hs1) fun v5 =>
    RB.bind hI v5
    (hB.adv hI h hown PA (τ := t) htt ht' v5
      (fun z _ _ hz => by
        simp only [hPA] at hz
        have hna : ¬ attached I cmp a' (cmp z) := fun hh => haa' _ hh hz
        simp [hκ2, hκ1, hκ0, upd, hP2, hP1, hz, hna])
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hd hP)) ht')
      (nb_det hI h (hB.det_hy hI PA) ht')) fun v6 =>
    RB.bind hI v6
    (hB.moveY_in hI κ6 hcY hYc ha'X (fun j _ hj => free_of_clock hown (W := Y)
      (by rw [← hY']; exact free_of_valid hval (i := Y))
      (fun s'' e => by simp [hκ6, upd, hPA, hca _ (attached_of_twin e)]) j hj)) fun v7 =>
    RB.bind hI v7 (hB.moveX_out hown κ6 ha'X hs1 hYc) fun v8 =>
    RB.bind hI v8
    (hB.moveX_in κ6 haX hXa hcY (fun j hj _ => free_of_clock hown (W := X)
      (by rw [← hX']; exact free_of_valid hval (i := X))
      (fun s'' e => by simp [hκ6, upd, hPA, attached_of_twin e]) j hj)) fun v9 =>
    hB.adv hI h hown P2 (τ := s) hst' ht' v9
      (fun z _ _ hz => by
        simp only [hP2] at hz
        have hna : ¬ attached I cmp a (cmp z) := haa' _ hz
        simp [hκ6, hκ2, upd, hPA, hP2, hz, hna])
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP hd)) ht')
      (nb_det hI h (det_leaf (fun d hd hP => haa' d hP (hca d hd))) ht'))
    (by omega)) e0 efin

/-- **Teleport with `X` on its hub.** -/
theorem BridgeStar.teleportHubX (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L)
    (hX : conf t X = hx) (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y) :
    RB I (conf t) (conf t') (6 * (m * (2 * k - 1)) + 8) := by
  have hX'' : conf t' X = hx := by rw [hX', hX]
  by_cases hA1 : ∃ s, t ≤ s ∧ s ≤ t' ∧ conf s X ≠ hx ∧
      ∀ d, attached I cmp (conf s X) d → ¬ attached I cmp (conf t Y) d
  · obtain ⟨s, h1, h2, h3, h4⟩ := hA1
    exact (hB.tpA1 hI h hown hval h1 h2 ht' hX hX'' hY' h3 h4).mono (by omega)
  push Not at hA1
  by_cases hleaf : ∃ s₁, t ≤ s₁ ∧ s₁ ≤ t' ∧ conf s₁ X ≠ hx
  · obtain ⟨s₁, h1, h2, h3⟩ := hleaf
    by_cases hA2 : ∃ s', t ≤ s' ∧ s' ≤ t' ∧ conf s' Y ≠ hy ∧ conf s' Y ≠ conf t Y
    · obtain ⟨s', g1, g2, g3, g4⟩ := hA2
      exact hB.tpA2 hI h hown hval ht' hX hX'' hY' h1 h2 h3 hA1 g1 g2 g3 g4
    · push Not at hA2
      refine (hB.seg hI h hown hval htt ht' (aX := conf s₁ X) (cY := conf t Y) (hown s₁ X)
        (hown t Y) ?_).mono (by omega)
      intro r r1 r2
      refine ⟨?_, ?_⟩
      · by_cases hr : conf r X = hx
        · exact Or.inl hr
        · right
          obtain ⟨d, hd1, hd2⟩ := hA1 r r1 r2 hr
          obtain ⟨d', he1, he2⟩ := hA1 s₁ h1 h2 h3
          have hdd := attached_unique hd2 he2
          obtain ⟨u, hu, rfl⟩ := hd1
          obtain ⟨u', hu', hu'd⟩ := he1
          exact hB.oneX _ _ _ _ (hown r X) hr (hown s₁ X) h3 hu hu' (by rw [hu'd, hdd])
      · by_cases hr : conf r Y = hy
        · exact Or.inl hr
        · exact Or.inr (hA2 r r1 r2 hr)
  · push Not at hleaf
    have hYs := hB.Y_stays hI h hown hval ht' (t₁ := t) (t₂ := t') (fun r r1 r2 => hleaf r r1 r2)
    refine (hB.seg hI h hown hval htt ht' (aX := hx) (cY := conf t Y) hB.hxo (hown t Y)
      ?_).mono (by omega)
    intro r r1 r2
    exact ⟨Or.inl (hleaf r r1 r2), Or.inr (hYs r r1 r2)⟩

/-- **Teleport lemma.** -/
theorem BridgeStar.teleport (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L)
    (hX' : conf t' X = conf t X) (hY' : conf t' Y = conf t Y) :
    RB I (conf t) (conf t') (6 * (m * (2 * k - 1)) + 8) := by
  by_cases hXh : conf t X = hx
  · exact hB.teleportHubX hI h hown hval htt ht' hXh hX' hY'
  by_cases hYh : conf t Y = hy
  · exact (hB.swap hI).teleportHubX hI h hown hval htt ht' hYh hY' hX'
  by_cases hsame : ∃ d, attached I cmp (conf t X) d ∧ attached I cmp (conf t Y) d
  · by_cases hXv : ∃ s, t ≤ s ∧ s ≤ t' ∧ conf s X ≠ hx ∧ conf s X ≠ conf t X
    · obtain ⟨s, h1, h2, h3, h4⟩ := hXv
      exact (hB.tpC2 hI h hown hval ht' hX' hY' hXh hYh hsame h1 h2 h3 h4).mono (by omega)
    by_cases hYv : ∃ s, t ≤ s ∧ s ≤ t' ∧ conf s Y ≠ hy ∧ conf s Y ≠ conf t Y
    · obtain ⟨s, h1, h2, h3, h4⟩ := hYv
      obtain ⟨d, hd1, hd2⟩ := hsame
      exact ((hB.swap hI).tpC2 hI h hown hval ht' hY' hX' hYh hXh ⟨d, hd2, hd1⟩
        h1 h2 h3 h4).mono (by omega)
    push Not at hXv hYv
    refine (hB.seg hI h hown hval htt ht' (aX := conf t X) (cY := conf t Y) (hown t X)
      (hown t Y) ?_).mono (by omega)
    intro r r1 r2
    refine ⟨?_, ?_⟩
    · by_cases hr : conf r X = hx
      · exact Or.inl hr
      · exact Or.inr (hXv r r1 r2 hr)
    · by_cases hr : conf r Y = hy
      · exact Or.inl hr
      · exact Or.inr (hYv r r1 r2 hr)
  · push Not at hsame
    exact (hB.tpC1 hI h hown hval htt ht' hX' hY' hXh hYh hsame).mono (by omega)

/-- **Loop erasure.** -/
theorem BridgeStar.erase (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t, Valid I (conf t)) :
    ∀ n a, a ≤ L → ((Finset.Icc a L).image (fun r => (conf r X, conf r Y))).card ≤ n →
      RB I (conf a) (conf L) (n * (6 * (m * (2 * k - 1)) + 9)) := by
  set E := m * (2 * k - 1) with hE
  intro n
  induction n with
  | zero =>
    intro a ha hc
    exfalso
    have hmem : (conf a X, conf a Y) ∈ (Finset.Icc a L).image (fun r => (conf r X, conf r Y)) :=
      Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨le_rfl, ha⟩, rfl⟩
    have := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  | succ n ih =>
    intro a ha hc
    set P : ℕ → Prop := fun r => conf r X = conf a X ∧ conf r Y = conf a Y with hP
    set b := Nat.findGreatest P L with hb
    have hPb : P b := Nat.findGreatest_spec (P := P) ha ⟨rfl, rfl⟩
    have hab : a ≤ b := Nat.le_findGreatest ha ⟨rfl, rfl⟩
    have hbL : b ≤ L := Nat.findGreatest_le L
    have T1 := hB.teleport hI h hown hval hab hbL hPb.1 hPb.2
    set B := 6 * E + 9 with hB'
    rw [Nat.succ_mul]
    rcases Nat.eq_or_lt_of_le hbL with e | e
    · rw [← e]
      exact T1.mono (by omega)
    · have T2 := reach_step h e
      have hsub : (Finset.Icc (b + 1) L).image (fun r => (conf r X, conf r Y)) ⊆
          ((Finset.Icc a L).image (fun r => (conf r X, conf r Y))).erase (conf a X, conf a Y) := by
        intro p hp
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_image.2 ⟨r, Finset.mem_Icc.2 ⟨by omega, hr2⟩, rfl⟩⟩
        intro heq
        have hnP := Nat.findGreatest_is_greatest (P := P) (show b < r by omega) hr2
        exact hnP ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
      have hmem : (conf a X, conf a Y) ∈ (Finset.Icc a L).image (fun r => (conf r X, conf r Y)) :=
        Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨le_rfl, ha⟩, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at hcard
      have T3 := ih (b + 1) e (by omega)
      set NB := n * B with hNB
      exact (T1.trans (T2.trans T3)).mono (by omega)

end Teleport

/-- **Mutual tops over bridge stars: polynomial reachability.** -/
theorem bridgeStar_reach (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    {c₀ c₁ : Conf k m} (hown : ∀ z, I.owner (c₀ z) = z) (hval : Valid I c₀) {N : ℕ}
    (hr : Reach I c₀ c₁ N) : RB I c₀ c₁ (m * m * (6 * (m * (2 * k - 1)) + 9)) := by
  obtain ⟨conf, o, L, hrun, h0, hL, _⟩ := hr
  set conf' : ℕ → Conf k m := fun t => conf (min t L) with hconf'
  have hrun' : IsRun I conf' o L := by
    intro t ht
    have := hrun t ht
    simp only [hconf', min_eq_left (show t ≤ L by omega), min_eq_left (show t + 1 ≤ L by omega)]
    exact this
  have hown' : ∀ t z, I.owner (conf' t z) = z := fun t z =>
    owner_conf hrun (by rw [h0]; exact hown) _ (min_le_right _ _) z
  have hval' : ∀ t, Valid I (conf' t) := fun t =>
    valid_run hI hrun (by rw [h0]; exact hval) _ (min_le_right _ _)
  have hcard : ((Finset.Icc 0 L).image (fun r => (conf' r X, conf' r Y))).card ≤ m * m := by
    calc _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_le_univ _
      _ = m * m := by simp
  have := hB.erase hI hrun' hown' hval' (m * m) 0 (Nat.zero_le _) hcard
  refine this.cast ?_ ?_
  · simp only [hconf', Nat.zero_min]; exact h0
  · simp only [hconf', min_self]; exact hL

/-- **Cheapest runs of mutual tops over bridge stars are polynomial.** -/
theorem bridgeStar_shortest (hB : BridgeStar I X Y hx hy cmp nxt) (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) :
    nMoves o L ≤ m * m * (6 * (m * (2 * k - 1)) + 9) := by
  obtain ⟨N, hN, hr⟩ := bridgeStar_reach hB hI hown hval ⟨conf, o, L, h.1, rfl, rfl, rfl⟩
  exact le_trans (h.2 N hr) hN

end MX
