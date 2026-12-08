import StripsOneOne.MXCycle

/-!
# Cycles of the top map: classification (PLAN.md WP3a)

Give every token `X` a dominating state `d X` (`MXDom.lean`); the top map sends `X` to the owner of
`twin (d X)`.  A *top cycle* is a cycle of the top map.

* `TopPath`, **`nEnt_dom_path`**: along `j` steps of the top map the dominating-state counts grow
  by at most `2j`.  On a top cycle of length `r` all counts are therefore within `2r` of each other,
  so a bound on one token of the cycle bounds all of them (`nEnt_dom_cycle`).
* **Classification** (`twin_dom_symm`, `twin_dom_private`, `ring_lobe`):
  * the dominating state of a token on a top cycle is twinned with a state of the next token, and
    with no other state, so tokens outside the cycle never see dominating states of the cycle:
    the regions hanging below a top cycle only see its non-dominating (*lobe*) states;
  * a 2-cycle is either a *mutual top* (`twin (d X) = d Y`, one lock) or a *two-lock 2-cycle*
    (`twin (d X) = s_Y`, `twin (d Y) = s_X`, both non-dominating);
  * on a top cycle of length `≥ 3`, every dominating state is twinned with a non-dominating state
    of the next token (`ring_lobe`): rings have dominating-to-lobe twins only.
-/

namespace MX

variable {k m : ℕ}

/-- `X` reaches `Y` in `j` steps of the top map. -/
inductive TopPath (I : Inst k m) (d : Fin k → Fin m) : Fin k → Fin k → ℕ → Prop
  | refl (X : Fin k) : TopPath I d X X 0
  | step {X Y : Fin k} {s : Fin m} {j : ℕ} : I.twin (d X) = some s → I.owner s ≠ X →
      TopPath I d (I.owner s) Y j → TopPath I d X Y (j + 1)

/-- **Counts along the top map.**  `X` enters `d X` at most `2j` times more than `Y` enters
`d Y`, if `X` reaches `Y` in `j` steps of the top map. -/
theorem nEnt_dom_path {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (d : Fin k → Fin m) (ρ : Fin k → Fin m → ℕ)
    (hcyc : ∀ X, OnAllCycles I X (d X) (ρ X)) {X Y : Fin k} {j : ℕ}
    (hp : TopPath I d X Y j) : nEnt o X (d X) 0 L ≤ nEnt o Y (d Y) 0 L + 2 * j := by
  induction hp with
  | refl => omega
  | step htw hne _ ih =>
    have := nEnt_dom_step hI h hown d ρ hcyc htw hne
    omega

/-- **Counts on a top cycle.**  If every token of a set `C` reaches every other within `r` steps of
the top map, their dominating-state counts differ by at most `2r`. -/
theorem nEnt_dom_cycle {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (d : Fin k → Fin m) (ρ : Fin k → Fin m → ℕ)
    (hcyc : ∀ X, OnAllCycles I X (d X) (ρ X)) (C : Finset (Fin k)) (r : ℕ)
    (hC : ∀ X ∈ C, ∀ Y ∈ C, ∃ j ≤ r, TopPath I d X Y j) {X Y : Fin k} (hX : X ∈ C) (hY : Y ∈ C) :
    nEnt o X (d X) 0 L ≤ nEnt o Y (d Y) 0 L + 2 * r := by
  obtain ⟨j, hj, hp⟩ := hC X hX Y hY
  have := nEnt_dom_path hI h hown d ρ hcyc hp
  omega

/-- A dominating state twinned with a dominating state: the pair is a mutual top. -/
theorem twin_dom_symm {I : Inst k m} (hI : I.SymmTwin) (d : Fin k → Fin m) {Z W : Fin k}
    (h : I.twin (d Z) = some (d W)) : I.twin (d W) = some (d Z) := hI _ _ h

/-- **Dominating states of a top cycle are private.**  If `twin (d X) = s`, then `s` is the only
state twinned with `d X`.  So a token whose dominating state is twinned into a top cycle sees a
non-dominating state of it, unless it is the predecessor of that token on the cycle. -/
theorem twin_dom_private {I : Inst k m} (hI : I.SymmTwin) (d : Fin k → Fin m) {X : Fin k}
    {s u : Fin m} (hs : I.twin (d X) = some s) (hu : I.twin u = some (d X)) : u = s := by
  have := hI _ _ hu; rw [hs] at this; exact (Option.some_inj.1 this).symm

/-- A token `Z` whose dominating state is twinned with a state of `W`, where `W`'s dominating state
is twinned into a token other than `Z`, sees a non-dominating state of `W`. -/
theorem twin_dom_ne {I : Inst k m} (hI : I.SymmTwin) (d : Fin k → Fin m)
    (hdown : ∀ X, I.owner (d X) = X) {Z W : Fin k} {s : Fin m} (hW : I.twin (d W) = some s)
    (hsZ : I.owner s ≠ Z) : I.twin (d Z) ≠ some (d W) := by
  intro h
  have := twin_dom_private hI d hW h
  rw [← this, hdown] at hsZ
  exact hsZ rfl

/-- **Rings have dominating-to-lobe twins.**  On a top cycle `X → Y → Z` with `Z ≠ X` (length
`≥ 3` locally), the twin of `d X` is a non-dominating state of `Y`. -/
theorem ring_lobe {I : Inst k m} (hI : I.SymmTwin) (d : Fin k → Fin m)
    (hdown : ∀ X, I.owner (d X) = X) {X : Fin k} {s t : Fin m} (hs : I.twin (d X) = some s)
    (ht : I.twin (d (I.owner s)) = some t) (hZX : I.owner t ≠ X) : s ≠ d (I.owner s) := by
  intro he
  rw [he] at hs
  exact twin_dom_ne hI d hdown ht hZX hs

end MX

/-! ### The anchor lemma with visibility -/

namespace MX

variable {k m : ℕ}

/-- **Anchor lemma with visibility.**  In a cheapest run, let `K` be a nonempty set of tokens and
`T₀` a time.  Suppose that for every `z ∈ K`, the twin `s'` of `z`'s time-`T₀` state (if owned by
another token `u`) is either never entered by `u` after `T₀`, or owned in `K` and *visible*:
whenever `u` re-enters its time-`T₀` state at some time `t₂ ≥ T₀`, it has entered `s'` at some time
in `[T₀, t₂)`.  Then some token of `K` never re-enters its time-`T₀` state.  (Owners that never
enter the twin again, e.g. tokens sitting still, need not belong to `K`.)

Proof: otherwise park every token of `K` from `T₀` to its first return.  A blocked move enters the
twin `s` of a parked state of `z` and is made by its owner `u ∈ K` after `u`'s own first return.
By visibility `u` entered `s` before that return, so by twin alternation `z` re-entered its state
in between, before its first return: a contradiction. -/
theorem anchor_vis {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) (K : Finset (Fin k)) (hK : K.Nonempty) {T₀ : ℕ}
    (hvis : ∀ z ∈ K, ∀ s', I.twin (conf T₀ z) = some s' → I.owner s' ≠ z →
      (I.owner s' ∈ K ∧ ∀ t₂, T₀ ≤ t₂ → t₂ < L →
        o t₂ = some (I.owner s', conf T₀ (I.owner s')) →
        ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (I.owner s', s')) ∨
      ∀ t, T₀ ≤ t → t < L → o t ≠ some (I.owner s', s')) :
    ∃ z ∈ K, ∀ t, T₀ ≤ t → t < L → o t ≠ some (z, conf T₀ z) := by
  classical
  by_contra hno
  push Not at hno
  have hret : ∀ z ∈ K, ∃ t, T₀ ≤ t ∧ t < L ∧ o t = some (z, conf T₀ z) := by
    intro z hz; obtain ⟨t, h1, h2, h3⟩ := hno z hz; exact ⟨t, h1, h2, h3⟩
  have hwin : ∀ z ∈ K, firstRet conf o T₀ L z + 1 ≤ L ∧
      conf (firstRet conf o T₀ L z + 1) z = conf T₀ z := by
    intro z hz
    obtain ⟨_, h2, h3, _⟩ := firstRet_spec (hret z hz)
    refine ⟨by omega, ?_⟩
    have := h.1 (firstRet conf o T₀ L z) h2
    rw [h3] at this
    rw [this.2, Function.update_self]
  obtain ⟨x, hx⟩ := hK
  obtain ⟨hx1, hx2, hx3, _⟩ := firstRet_spec (hret x hx)
  obtain ⟨t, htL, i, s, hot, hnd, z, hzK, hzi, h1, h2, htw⟩ :=
    blocked_of_shortest h K (fun _ => T₀) (fun z => firstRet conf o T₀ L z + 1) hwin hx2 hx3
      ⟨hx, hx1, by omega⟩
  have hmv := h.1 t htL
  rw [hot] at hmv
  have hown_s : I.owner s = i := hmv.1.2.1
  have htw' : I.twin (conf T₀ z) = some s := hI _ _ htw
  obtain ⟨hiK, hv⟩ := (hvis z hzK s htw' (by rw [hown_s]; exact Ne.symm hzi)).resolve_right
    (fun hn => hn t (by omega) htL (by rw [hown_s]; exact hot))
  rw [hown_s] at hiK hv
  obtain ⟨r1, r2, r3, r4⟩ := firstRet_spec (hret i hiK)
  have hti : firstRet conf o T₀ L i + 1 ≤ t := by
    by_contra hlt; exact hnd ⟨hiK, h1, by omega⟩
  obtain ⟨t₁, a1, a2, a3⟩ := hv _ r1 r2 r3
  obtain ⟨t'', b1, b2, b3⟩ := twin_between hI h (s := conf T₀ z) (s' := s) htw (hown T₀ z) hzi
    (by omega) htL a3 hot
  obtain ⟨_, _, _, zmin⟩ := firstRet_spec (hret z hzK)
  have : t'' < firstRet conf o T₀ L z := by
    have : t ≠ firstRet conf o T₀ L z := by
      intro he
      obtain ⟨_, _, e3, _⟩ := firstRet_spec (hret z hzK)
      rw [← he, hot] at e3
      exact hzi (Prod.mk.inj (Option.some.inj e3)).1.symm
    omega
  exact zmin t'' (by omega) this b3

/-- **A return passes the dominating state.**  If `X` sits at `m ≠ d X` at time `T₀` and re-enters
`m` at time `t₂ ≥ T₀`, then it enters `d X` at some time in `[T₀, t₂)`. -/
theorem enters_dom_before_return {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) {X : Fin k} {d : Fin m} {ρ : Fin m → ℕ}
    (hcyc : OnAllCycles I X d ρ) {T₀ t₂ : ℕ} (hT : T₀ ≤ t₂) (ht₂ : t₂ < L)
    (hm : conf T₀ X ≠ d) (hret : o t₂ = some (X, conf T₀ X)) :
    ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (X, d) := by
  by_contra hno
  push Not at hno
  have howt := owner_conf h hown
  obtain ⟨hr1, hr2⟩ := rank_mono h hown hcyc (a := T₀) (b := t₂) (by omega) hm
    (fun t h1 h2 => hno t h1 h2) t₂ hT le_rfl
  have hst := h t₂ ht₂
  rw [hret] at hst
  have := hcyc _ _ (howt t₂ (by omega) X) hst.1.1 hr2 hm
  omega

end MX
