import StripsOneOne.MXCount

/-!
# The closed-top anchor lemma (HANDOFF.md §32)

Setting: a cheapest MX run, a token `X` on state `p` at time `T₀`, and a set `B` of *cycle tokens*
(each follows a successor function, and all its states lie on every return).  `B` is *closed*: the
twin of every state of a `B` token is owned by a `B` token, or it is a state that `X` enters before
it re-enters `p` (its *visible* states); the twin of `p` is owned by a `B` token.

**Anchor lemma** (`anchor_of_closed`): if `X` re-enters `p` after `T₀`, some token of `B` never
returns to its state at time `T₀`.

Proof: otherwise park every token of `B ∪ {X}` from `T₀` to its first return (window-deletion
lemma).  A move into the twin of a parked state `h_z` is made by its owner `u`, the twin
alternation (`twin_between`) shows it is `u`'s first entry after `T₀`, and that entry comes before
`u`'s own first return: for a cycle token by `cycle_from`, for `X` by visibility.  So it is deleted,
and the shorter run contradicts minimality.

With the counting lemmas of `MXCount.lean` this bounds `X`'s laps after `T₀` by the distance from
the anchor (the Lipschitz step), which is the MX-1C theorem of HANDOFF §32.
-/

namespace MX

variable {k m : ℕ}

/-- Pointwise twin alternation: between two entries of `u` into `s'` there is an entry of the
owner `z ≠ u` of its twin `s`. -/
theorem twin_between {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {s s' : Fin m}
    (hss : I.twin s' = some s) {z u : Fin k} (hz : I.owner s = z) (hzu : z ≠ u) {t₁ t₂ : ℕ}
    (hlt : t₁ < t₂) (ht₂ : t₂ < L) (h₁ : o t₁ = some (u, s')) (h₂ : o t₂ = some (u, s')) :
    ∃ t, t₁ < t ∧ t < t₂ ∧ o t = some (z, s) := by
  have hmv₁ := h.1 t₁ (by omega)
  rw [h₁] at hmv₁
  have hmv₂ := h.1 t₂ ht₂
  rw [h₂] at hmv₂
  have hc₁ : conf (t₁ + 1) u = s' := by rw [hmv₁.2, Function.update_self]
  have hc₂ : conf (t₂ + 1) u = s' := by rw [hmv₂.2, Function.update_self]
  obtain ⟨t, h1, h2, i, s₂, hot, htw⟩ := return_lemma h (z := u) (T := t₁ + 1) (R := t₂ + 1)
    (by omega) (by rw [hc₁, hc₂]) (t₀ := t₂) (by omega) (by omega) h₂
  rw [hc₁] at htw
  have hs₂ : s₂ = s := by
    have := hI _ _ htw; rw [hss] at this; exact (Option.some_inj.1 this).symm
  subst hs₂
  have hmv := h.1 t (by omega)
  rw [hot] at hmv
  have hi : i = z := by rw [← hmv.1.2.1, hz]
  subst hi
  refine ⟨t, by omega, ?_, hot⟩
  by_contra hge
  have : t = t₂ := by omega
  subst this
  rw [h₂] at hot
  exact hzu (Prod.ext_iff.1 (Option.some_inj.1 hot)).1.symm

open Classical in
/-- The first entry of `z` into its state at time `T₀`, at a time in `[T₀, L)` (if any). -/
noncomputable def firstRet (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (T₀ L : ℕ)
    (z : Fin k) : ℕ :=
  if hz : ∃ t, T₀ ≤ t ∧ t < L ∧ o t = some (z, conf T₀ z) then Nat.find hz else 0

lemma firstRet_spec {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {T₀ L : ℕ}
    {z : Fin k} (hz : ∃ t, T₀ ≤ t ∧ t < L ∧ o t = some (z, conf T₀ z)) :
    T₀ ≤ firstRet conf o T₀ L z ∧ firstRet conf o T₀ L z < L ∧
      o (firstRet conf o T₀ L z) = some (z, conf T₀ z) ∧
      ∀ t, T₀ ≤ t → t < firstRet conf o T₀ L z → o t ≠ some (z, conf T₀ z) := by
  classical
  unfold firstRet
  rw [dite_eq_left_of_eq_true (eq_true hz)]
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hz
  exact ⟨h1, h2, h3, fun t ht htlt hot => Nat.find_min hz htlt ⟨ht, by omega, hot⟩⟩

/-- **Closed-top anchor lemma.**  See the module docstring.  `Pv` are the visible states of `X`:
those it enters before re-entering `p`. -/
theorem anchor_of_closed {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X : Fin k} {p : Fin m} {T₀ t₂ : ℕ} (hp : conf T₀ X = p) (hT₀ : T₀ ≤ t₂) (ht₂ : t₂ < L)
    (hent : o t₂ = some (X, p)) (hfirst : ∀ t, T₀ ≤ t → t < t₂ → o t ≠ some (X, p))
    (B : Finset (Fin k)) (hXB : X ∉ B) (nxt : Fin k → Fin m → Fin m) (St : Fin k → Set (Fin m))
    (hfol : ∀ z ∈ B, I.Follows z (nxt z)) (hSt : ∀ z ∈ B, ∀ t, conf t z ∈ St z)
    (hcyc : ∀ z ∈ B, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (Pv : Set (Fin m)) (hvis : ∀ v ∈ Pv, ∃ t, T₀ ≤ t ∧ t < t₂ ∧ o t = some (X, v))
    (hpB : ∀ s', I.twin p = some s' → I.owner s' ∈ B)
    (hclosed : ∀ z ∈ B, ∀ s', I.twin (conf T₀ z) = some s' →
      I.owner s' ∈ B ∨ (I.owner s' = X ∧ s' ∈ Pv)) :
    ∃ z ∈ B, ∀ t, T₀ ≤ t → t < L → o t ≠ some (z, conf T₀ z) := by
  classical
  by_contra hno
  push Not at hno
  have hretB : ∀ z ∈ B, ∃ t, T₀ ≤ t ∧ t < L ∧ o t = some (z, conf T₀ z) := by
    intro z hz; obtain ⟨t, h1, h2, h3⟩ := hno z hz; exact ⟨t, h1, h2, h3⟩
  have hretX : ∃ t, T₀ ≤ t ∧ t < L ∧ o t = some (X, conf T₀ X) := ⟨t₂, hT₀, ht₂, by rw [hp]; exact hent⟩
  have heX : firstRet conf o T₀ L X = t₂ := by
    obtain ⟨h1, h2, h3, h4⟩ := firstRet_spec hretX
    rw [hp] at h3 h4
    rcases lt_trichotomy (firstRet conf o T₀ L X) t₂ with hlt | heq | hgt
    · exact absurd h3 (hfirst _ h1 hlt)
    · exact heq
    · exact absurd hent (h4 t₂ hT₀ hgt)
  set K := insert X B with hK
  have hret : ∀ z ∈ K, ∃ t, T₀ ≤ t ∧ t < L ∧ o t = some (z, conf T₀ z) := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hretX
    · exact hretB z hz
  have hwin : ∀ z ∈ K, firstRet conf o T₀ L z + 1 ≤ L ∧ conf (firstRet conf o T₀ L z + 1) z = conf T₀ z := by
    intro z hz
    obtain ⟨_, h2, h3, _⟩ := firstRet_spec (hret z hz)
    refine ⟨by omega, ?_⟩
    have := h.1 (firstRet conf o T₀ L z) h2
    rw [h3] at this
    rw [this.2, Function.update_self]
  obtain ⟨t, htL, i, s, hot, hnd, z, hzK, hzi, h1, h2, htw⟩ :=
    blocked_of_shortest h K (fun _ => T₀) (fun z => firstRet conf o T₀ L z + 1) hwin ht₂ hent
      ⟨Finset.mem_insert_self X B, hT₀, by rw [heX]; omega⟩
  -- the mover owns `s`, the twin of `z`'s parked state
  have hmv := h.1 t htL
  rw [hot] at hmv
  have hown_s : I.owner s = i := hmv.1.2.1
  have htw' : I.twin (conf T₀ z) = some s := hI _ _ htw
  -- the mover is in `K`
  have hiK : i ∈ K ∧ (i = X → s ∈ Pv) := by
    rcases Finset.mem_insert.1 hzK with rfl | hzB
    · rw [hp] at htw'
      have := hpB s htw'
      rw [hown_s] at this
      exact ⟨Finset.mem_insert_of_mem this, fun hiX => absurd (hiX ▸ this) hXB⟩
    · rcases hclosed z hzB s htw' with hB | ⟨hX, hv⟩
      · rw [hown_s] at hB
        exact ⟨Finset.mem_insert_of_mem hB, fun hiX => absurd (hiX ▸ hB) hXB⟩
      · rw [hown_s] at hX; subst hX; exact ⟨Finset.mem_insert_self _ _, fun _ => hv⟩
  have hti : firstRet conf o T₀ L i + 1 ≤ t := by
    by_contra hlt; exact hnd ⟨hiK.1, h1, by omega⟩
  -- no earlier entry of `i` into `s` inside `z`'s window
  have hnoearly : ∀ t', T₀ ≤ t' → t' < t → o t' ≠ some (i, s) := by
    intro t' h1' h2' hot'
    obtain ⟨t'', ha, hb, hc⟩ := twin_between hI h (s := conf T₀ z) (s' := s) htw (hown T₀ z)
      hzi h2' htL hot' hot
    obtain ⟨_, _, _, hmin⟩ := firstRet_spec (hret z hzK)
    exact hmin t'' (by omega) (by omega) hc
  -- but `i` enters `s` before its own first return
  have hs_ne : s ≠ conf T₀ i := by
    intro hs; apply hval T₀ z i hzi; rw [← hs]; exact htw'
  obtain ⟨t', h1', h2', hot'⟩ : ∃ t', T₀ ≤ t' ∧ t' < firstRet conf o T₀ L i ∧ o t' = some (i, s) := by
    by_cases hiX : i = X
    · subst hiX
      obtain ⟨t', a1, a2, a3⟩ := hvis s (hiK.2 rfl)
      exact ⟨t', a1, by rw [heX]; exact a2, a3⟩
    · have hiB : i ∈ B := by
        rcases Finset.mem_insert.1 hiK.1 with h' | h'
        · exact absurd h' hiX
        · exact h'
      obtain ⟨a1, a2, a3, _⟩ := firstRet_spec (hret i hiK.1)
      have hsSt : s ∈ St i := by
        have := hSt i hiB (t + 1); rw [hmv.2, Function.update_self] at this; exact this
      exact cycle_from h.1 (hfol i hiB) (hown · i) hs_ne
        (hcyc i hiB s hsSt _ (hSt i hiB T₀) hs_ne) a1 a2 rfl a3
  exact hnoearly t' h1' (by omega) hot'

/-! ### Lipschitz step and the laps bound -/

/-- Twin adjacency of two tokens through states in their state sets. -/
def TwinAdj (I : Inst k m) (St : Fin k → Set (Fin m)) (z z' : Fin k) : Prop :=
  ∃ s ∈ St z, ∃ s' ∈ St z', I.twin s' = some s ∧ I.owner s = z ∧ I.owner s' = z' ∧ z ≠ z'

/-- `z` is reached from `a` inside `B` by `d` twin adjacencies. -/
inductive Within (I : Inst k m) (St : Fin k → Set (Fin m)) (B : Finset (Fin k)) (a : Fin k) :
    Fin k → ℕ → Prop
  | base : Within I St B a a 0
  | step {z z' : Fin k} {d : ℕ} : Within I St B a z d → z' ∈ B → TwinAdj I St z z' →
      Within I St B a z' (d + 1)

/-- **Lipschitz step.**  If the cycle token `a ∈ B` never re-enters its state at `T₀`, a token at
distance `d` from it enters each of its states at most `2d + 1` times after `T₀`. -/
theorem nEnt_le_of_within {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {B : Finset (Fin k)}
    {nxt : Fin k → Fin m → Fin m} {St : Fin k → Set (Fin m)}
    (hfol : ∀ z ∈ B, I.Follows z (nxt z)) (hSt : ∀ z ∈ B, ∀ t, conf t z ∈ St z)
    (hcyc : ∀ z ∈ B, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    {T₀ : ℕ} {a : Fin k} (haB : a ∈ B) (hanc : ∀ t, T₀ ≤ t → t < L → o t ≠ some (a, conf T₀ a)) :
    ∀ z d, Within I St B a z d → ∀ s ∈ St z, nEnt o z s T₀ L ≤ 2 * d + 1 := by
  -- every token of `B` enters each state at most once more than any other of its states
  have hcyc_le : ∀ z ∈ B, ∀ s ∈ St z, ∀ s' ∈ St z, nEnt o z s T₀ L ≤ nEnt o z s' T₀ L + 1 := by
    intro z hz s hs s' hs'
    by_cases hne : s' = s
    · subst hne; omega
    · exact nEnt_cycle_le h.1 (hfol z hz) (hown · z) hne (hcyc z hz s' hs' s hs hne) T₀ L le_rfl
  have hzero : nEnt o a (conf T₀ a) T₀ L = 0 := by
    unfold nEnt entSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht; rw [Finset.mem_Ico] at ht; exact hanc t ht.1 ht.2
  intro z d hw
  induction hw with
  | base =>
    intro s hs
    have := hcyc_le a haB s hs _ (hSt a haB T₀)
    omega
  | @step z z' d hw hz' hadj ih =>
    obtain ⟨s, hs, s', hs', htw, hzs, _, hne⟩ := hadj
    have h1 := nEnt_twin_le hI h htw hzs hne T₀ L le_rfl
    have h2 := ih s hs
    intro s'' hs''
    have h3 := hcyc_le z' hz' s'' hs'' s' hs'
    omega

/-- **Laps bound (the MX-1C core).**  In a cheapest run, let `X` be on `p` at `T₀`, let the twin
`q` of `p` belong to `Z ∈ B`, and let `B` be a closed set of cycle tokens (as in
`anchor_of_closed`, with the visible states `Pv` entered in every lap of `X` from `p`) in which
every token reaches `Z` within `D` twin adjacencies.  Then `X` enters `p` at most `2D + 2` times
after `T₀`. -/
theorem laps_le_of_closed {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X : Fin k} {p q : Fin m} {T₀ : ℕ} (hp : conf T₀ X = p)
    (B : Finset (Fin k)) (hXB : X ∉ B) (nxt : Fin k → Fin m → Fin m) (St : Fin k → Set (Fin m))
    (hfol : ∀ z ∈ B, I.Follows z (nxt z)) (hSt : ∀ z ∈ B, ∀ t, conf t z ∈ St z)
    (hcyc : ∀ z ∈ B, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (Pv : Set (Fin m))
    (hvis : ∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (X, p) →
      (∀ t, T₀ ≤ t → t < t₂ → o t ≠ some (X, p)) →
      ∀ v ∈ Pv, ∃ t, T₀ ≤ t ∧ t < t₂ ∧ o t = some (X, v))
    (hq : I.twin p = some q) (hZB : I.owner q ∈ B)
    (hclosed : ∀ z ∈ B, ∀ s', I.twin (conf T₀ z) = some s' →
      I.owner s' ∈ B ∨ (I.owner s' = X ∧ s' ∈ Pv))
    {D : ℕ} (hdiam : ∀ a ∈ B, ∃ d ≤ D, Within I St B a (I.owner q) d) :
    nEnt o X p T₀ L ≤ 2 * D + 2 := by
  classical
  by_cases hex : ∃ t, T₀ ≤ t ∧ t < L ∧ o t = some (X, p)
  · set t₂ := Nat.find hex
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    have hfirst : ∀ t, T₀ ≤ t → t < t₂ → o t ≠ some (X, p) :=
      fun t ht htlt hot => Nat.find_min hex htlt ⟨ht, by omega, hot⟩
    obtain ⟨a, haB, hanc⟩ := anchor_of_closed hI h hown hval hp h1 h2 h3 hfirst B hXB nxt St hfol
      hSt hcyc Pv (hvis t₂ h1 h2 h3 hfirst)
      (fun s' hs' => by rw [hq] at hs'; rw [← Option.some_inj.1 hs']; exact hZB) hclosed
    obtain ⟨d, hdD, hw⟩ := hdiam a haB
    have hZX : I.owner q ≠ X := fun he => hXB (he ▸ hZB)
    have hqZ : nEnt o (I.owner q) q T₀ L ≤ 2 * d + 1 := by
      by_cases hqS : q ∈ St (I.owner q)
      · exact nEnt_le_of_within hI h hown hfol hSt hcyc haB hanc _ _ hw q hqS
      · have : nEnt o (I.owner q) q T₀ L = 0 := by
          unfold nEnt entSet
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t ht hot
          rw [Finset.mem_Ico] at ht
          have := h.1 t ht.2
          rw [hot] at this
          have hm := hSt _ hZB (t + 1)
          rw [this.2, Function.update_self] at hm
          exact hqS hm
        omega
    have := nEnt_twin_le hI h hq rfl hZX T₀ L le_rfl
    omega
  · have : nEnt o X p T₀ L = 0 := by
      unfold nEnt entSet
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht hot
      rw [Finset.mem_Ico] at ht
      exact hex ⟨t, ht.1, ht.2, hot⟩
    omega

end MX
