import StripsOneOne.MXDomSet

/-!
# Theorem E for live states (generalising `MXCycle.lean`)

`theoremE` requires every *owned* state of a token to lie on its cycle.  Encodings such as
`mxInst` (`PrivateTrack.lean`) give tokens states they never occupy.  Here every token `z` comes with
a set `St z` of *live* states: it stays in `St z`, follows `nxt z`, and all live states lie on every
return.  Twins of live states may be dead states of other tokens, which are never entered, so the
refined `anchor_vis` applies.

* `anchor_cycles_st`: some token of a set `S` of such tokens never re-enters its time-`T₀` state,
  provided the twins of the time-`T₀` states are owned in `S` or never entered.
* `theoremE_st`: if `S` is closed under live twins and any two of its tokens are joined within
  distance `D`, every token of `S` enters each live state at most `2D + 1` times.
* `theoremE_live`: if every token is a cycle token on its live states and all tokens are joined
  within distance `D`, a cheapest run has at most `m·(2D + 1)` moves.
-/

namespace MX

variable {k m : ℕ}

/-- **Anchor for cycle tokens on live states.** -/
theorem anchor_cycles_st {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) (S : Finset (Fin k)) (hSne : S.Nonempty)
    (nxt : Fin k → Fin m → Fin m) (St : Fin k → Set (Fin m))
    (hfol : ∀ z ∈ S, I.Follows z (nxt z)) (hSt : ∀ z ∈ S, ∀ t, conf t z ∈ St z)
    (hcyc : ∀ z ∈ S, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) {T₀ : ℕ}
    (hclosed : ∀ z ∈ S, ∀ s', I.twin (conf T₀ z) = some s' → I.owner s' ≠ z →
      I.owner s' ∈ S ∨ ∀ t, T₀ ≤ t → t < L → o t ≠ some (I.owner s', s')) :
    ∃ a ∈ S, ∀ t, T₀ ≤ t → t < L → o t ≠ some (a, conf T₀ a) := by
  apply anchor_vis hI h hown S hSne
  intro z hz s' hs' hne
  rcases hclosed z hz s' hs' hne with hu | hnever
  · by_cases hlive : s' ∈ St (I.owner s')
    · left
      refine ⟨hu, fun t₂ h1 h2 hret => ?_⟩
      have hne' : s' ≠ conf T₀ (I.owner s') := by
        intro he; apply hval T₀ z (I.owner s') (Ne.symm hne); rw [← he]; exact hs'
      exact cycle_from h.1 (hfol _ hu) (hown · _) hne'
        (hcyc _ hu s' hlive _ (hSt _ hu T₀) hne') h1 h2 rfl hret
    · right
      intro t h1 h2 hot
      have hmv := h.1 t h2
      rw [hot] at hmv
      have := hSt _ hu (t + 1)
      rw [hmv.2, Function.update_self] at this
      exact hlive this
  · right; exact hnever

/-- **Theorem E on live states, per closed set.**  Every token stays in its live states; the tokens
of `S` are cycle tokens there; twins of live states of `S`-tokens are owned in `S` or dead.  If any
two tokens of `S` are joined within `D` live-twin adjacencies inside `S`, each of them enters each of
its live states at most `2D + 1` times after any time `T₀`. -/
theorem theoremE_st {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (S : Finset (Fin k)) (nxt : Fin k → Fin m → Fin m) (St : Fin k → Set (Fin m))
    (hSt : ∀ z t, conf t z ∈ St z)
    (hfol : ∀ z ∈ S, I.Follows z (nxt z))
    (hcyc : ∀ z ∈ S, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hcl : ∀ z ∈ S, ∀ s ∈ St z, ∀ s', I.twin s = some s' → I.owner s' ≠ z →
      I.owner s' ∈ S ∨ s' ∉ St (I.owner s'))
    {D : ℕ} (hconn : ∀ a ∈ S, ∀ z ∈ S, ∃ d ≤ D, Within I St S a z d) (T₀ : ℕ) :
    ∀ z ∈ S, ∀ s ∈ St z, nEnt o z s T₀ L ≤ 2 * D + 1 := by
  intro z hz s hs
  obtain ⟨a, haS, hanc⟩ := anchor_cycles_st hI h hown S ⟨z, hz⟩ nxt St hfol
    (fun y _ t => hSt y t) hcyc hval (T₀ := T₀) (by
      intro y hy s' hs' hne
      rcases hcl y hy _ (hSt y T₀) s' hs' hne with hin | hdead
      · left; exact hin
      · right
        intro t _ h2 hot
        have hmv := h.1 t h2
        rw [hot] at hmv
        have := hSt (I.owner s') (t + 1)
        rw [hmv.2, Function.update_self] at this
        exact hdead this)
  obtain ⟨d, hdD, hw⟩ := hconn a haS z hz
  have := nEnt_le_of_within hI h hown hfol (fun y _ t => hSt y t) hcyc haS hanc z d hw s hs
  omega

/-- **Theorem E on live states.**  If every token is a cycle token on its live states, twins of
live states are owned by tokens whose live states contain them or are dead, and the live-twin graph
connects all tokens within distance `D`, a cheapest run has at most `m · (2D + 1)` moves. -/
theorem theoremE_live {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (nxt : Fin k → Fin m → Fin m) (St : Fin k → Set (Fin m)) (hSt : ∀ z t, conf t z ∈ St z)
    (hfol : ∀ z, I.Follows z (nxt z))
    (hcyc : ∀ z, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    {D : ℕ} (hconn : ∀ a z, ∃ d ≤ D, Within I St Finset.univ a z d) :
    nMoves o L ≤ m * (2 * D + 1) := by
  classical
  rw [nMoves_eq_sum_nEnt h.1]
  have hle : ∀ s, nEnt o (I.owner s) s 0 L ≤ 2 * D + 1 := by
    intro s
    by_cases hs : s ∈ St (I.owner s)
    · exact theoremE_st hI h hown hval Finset.univ nxt St hSt (fun z _ => hfol z)
        (fun z _ => hcyc z) (fun _ _ _ _ _ _ _ => Or.inl (Finset.mem_univ _))
        (fun a _ z _ => hconn a z) 0 _ (Finset.mem_univ _) s hs
    · -- a dead state is never entered
      have : nEnt o (I.owner s) s 0 L = 0 := by
        unfold nEnt entSet
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht hot
        rw [Finset.mem_Ico] at ht
        have hmv := h.1 t ht.2
        rw [hot] at hmv
        have := hSt (I.owner s) (t + 1)
        rw [hmv.2, Function.update_self] at this
        exact hs this
      omega
  calc ∑ s, nEnt o (I.owner s) s 0 L ≤ ∑ _s : Fin m, (2 * D + 1) :=
        Finset.sum_le_sum (fun s _ => hle s)
    _ = m * (2 * D + 1) := by simp

/-! ### Components of the live-twin graph -/

/-- The live-twin graph. -/
def twinGraphSt (I : Inst k m) (St : Fin k → Set (Fin m)) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel (TwinAdj I St)

open Classical in
/-- The component of `X` in the live-twin graph. -/
noncomputable def compSt (I : Inst k m) (St : Fin k → Set (Fin m)) (X : Fin k) : Finset (Fin k) :=
  Finset.univ.filter ((twinGraphSt I St).Reachable X)

lemma mem_compSt {I : Inst k m} {St : Fin k → Set (Fin m)} {X z : Fin k} :
    z ∈ compSt I St X ↔ (twinGraphSt I St).Reachable X z := by
  classical
  simp [compSt]

lemma twinAdj_of_adj_st {I : Inst k m} (hI : I.SymmTwin) {St : Fin k → Set (Fin m)} {u v : Fin k}
    (huv : (twinGraphSt I St).Adj u v) : TwinAdj I St u v := by
  rcases (SimpleGraph.fromRel_adj _ u v).1 huv with ⟨_, h | h⟩
  · exact h
  · obtain ⟨s, hs, s', hs', htw, ho, ho', hne⟩ := h
    exact ⟨s', hs', s, hs, hI _ _ htw, ho', ho, Ne.symm hne⟩

lemma within_of_walk_st {I : Inst k m} (hI : I.SymmTwin) {St : Fin k → Set (Fin m)}
    {B : Finset (Fin k)} (hB : ∀ u v, u ∈ B → (twinGraphSt I St).Adj u v → v ∈ B) :
    ∀ {u w : Fin k} (p : (twinGraphSt I St).Walk u w), u ∈ B → Within I St B u w p.length
  | _, _, .nil, _ => Within.base
  | _, _, .cons huv p, hu => by
    rw [SimpleGraph.Walk.length_cons]
    exact within_cons (twinAdj_of_adj_st hI huv) (hB _ _ hu huv)
      (within_of_walk_st hI hB p (hB _ _ hu huv))

theorem compSt_within {I : Inst k m} (hI : I.SymmTwin) (St : Fin k → Set (Fin m)) (X : Fin k) :
    ∀ a ∈ compSt I St X, ∀ z ∈ compSt I St X, ∃ d ≤ k - 1, Within I St (compSt I St X) a z d := by
  intro a ha z hz
  have hB : ∀ u v, u ∈ compSt I St X → (twinGraphSt I St).Adj u v → v ∈ compSt I St X :=
    fun u v hu huv => mem_compSt.2 ((mem_compSt.1 hu).trans huv.reachable)
  have hr : (twinGraphSt I St).Reachable a z := (mem_compSt.1 ha).symm.trans (mem_compSt.1 hz)
  refine hr.elim_path (fun q => ⟨q.1.length, ?_, within_of_walk_st hI hB q.1 ha⟩)
  have := q.2.length_lt
  simp only [Fintype.card_fin] at this
  omega

/-- Components are closed under live twins: a twin of a live state is owned in the component or
dead. -/
theorem compSt_closed {I : Inst k m} (hI : I.SymmTwin) (St : Fin k → Set (Fin m)) (X : Fin k) :
    ∀ z ∈ compSt I St X, ∀ s ∈ St z, ∀ s', I.twin s = some s' → I.owner s = z →
      I.owner s' ≠ z → I.owner s' ∈ compSt I St X ∨ s' ∉ St (I.owner s') := by
  intro z hz s hs s' htw hos hne
  by_cases hl : s' ∈ St (I.owner s')
  · left
    have hadj : (twinGraphSt I St).Adj z (I.owner s') :=
      (SimpleGraph.fromRel_adj _ _ _).2
        ⟨Ne.symm hne, Or.inl ⟨s, hs, s', hl, hI _ _ htw, hos, rfl, Ne.symm hne⟩⟩
    exact mem_compSt.2 ((mem_compSt.1 hz).trans hadj.reachable)
  · right; exact hl

lemma self_mem_compSt (I : Inst k m) (St : Fin k → Set (Fin m)) (X : Fin k) : X ∈ compSt I St X :=
  mem_compSt.2 (SimpleGraph.Reachable.refl X)

/-- **Theorem E on live states, unconditional form.**  If every token stays in its live states,
follows `nxt` there, and has all its live states on every return, a cheapest run has at most
`m · (2k − 1)` moves. -/
theorem theoremE_live' {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (nxt : Fin k → Fin m → Fin m) (St : Fin k → Set (Fin m)) (hSt : ∀ z t, conf t z ∈ St z)
    (hstO : ∀ z, ∀ s ∈ St z, I.owner s = z)
    (hfol : ∀ z, I.Follows z (nxt z))
    (hcyc : ∀ z, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s) :
    nMoves o L ≤ m * (2 * k - 1) := by
  classical
  rw [nMoves_eq_sum_nEnt h.1]
  have hle : ∀ s, nEnt o (I.owner s) s 0 L ≤ 2 * k - 1 := by
    intro s
    have hk := (I.owner s).isLt
    by_cases hs : s ∈ St (I.owner s)
    · have := theoremE_st hI h hown hval (compSt I St (I.owner s)) nxt St hSt (fun z _ => hfol z)
        (fun z _ => hcyc z)
        (fun z hz s₁ hs₁ s' htw hne => compSt_closed hI St _ z hz s₁ hs₁ s' htw (hstO z s₁ hs₁) hne)
        (compSt_within hI St _) 0 _ (self_mem_compSt I St _) s hs
      omega
    · have : nEnt o (I.owner s) s 0 L = 0 := by
        unfold nEnt entSet
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht hot
        rw [Finset.mem_Ico] at ht
        have hmv := h.1 t ht.2
        rw [hot] at hmv
        have := hSt (I.owner s) (t + 1)
        rw [hmv.2, Function.update_self] at this
        exact hs this
      omega
  calc ∑ s, nEnt o (I.owner s) s 0 L ≤ ∑ _s : Fin m, (2 * k - 1) :=
        Finset.sum_le_sum (fun s _ => hle s)
    _ = m * (2 * k - 1) := by simp

end MX
