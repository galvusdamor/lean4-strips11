import StripsOneOne.MXLive

/-!
# Anchors on forward chains (HANDOFF.md §45, alignment step 1)

`anchor_vis` puts a condition on every token `z ∈ K` and the twin `s'` of its time-`T₀` state.  If `K`
is *forward closed*, i.e. the owner of `s'` always lies in `K`, then cycle tokens need no condition,
because they see every state before they return.  So visibility is only needed where the chain
`z ↦ owner (twin (conf T₀ z))` enters a token that is not a cycle token (`anchor_fwd`).

The smallest forward-closed set containing a token is its *forward chain* (`fwd`), the reflexive
transitive closure of the pointer relation (`fwd_closed`).  `anchor_chain` is the anchor lemma for
it: cycle tokens on the chain need nothing, every other token on the chain needs visibility of the
states it is watched at.
-/

namespace MX

variable {k m : ℕ}

/-- `u` is the owner of the twin of `z`'s time-`T₀` state (and differs from `z`). -/
def Ptr (I : Inst k m) (c : Conf k m) (z u : Fin k) : Prop :=
  ∃ s', I.twin (c z) = some s' ∧ I.owner s' = u ∧ u ≠ z

open Classical in
/-- The forward chain of `z₀` at configuration `c`. -/
noncomputable def fwd (I : Inst k m) (c : Conf k m) (z₀ : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun z => Relation.ReflTransGen (Ptr I c) z₀ z)

lemma mem_fwd {I : Inst k m} {c : Conf k m} {z₀ z : Fin k} :
    z ∈ fwd I c z₀ ↔ Relation.ReflTransGen (Ptr I c) z₀ z := by
  classical
  simp [fwd]

lemma self_mem_fwd (I : Inst k m) (c : Conf k m) (z₀ : Fin k) : z₀ ∈ fwd I c z₀ :=
  mem_fwd.2 Relation.ReflTransGen.refl

/-- The forward chain is forward closed. -/
lemma fwd_closed {I : Inst k m} {c : Conf k m} {z₀ : Fin k} :
    ∀ z ∈ fwd I c z₀, ∀ s', I.twin (c z) = some s' → I.owner s' ≠ z →
      I.owner s' ∈ fwd I c z₀ := by
  intro z hz s' hs' hne
  exact mem_fwd.2 ((mem_fwd.1 hz).tail ⟨s', hs', rfl, hne⟩)

/-- **Anchor on a forward-closed set.**  Every token of `K` that is watched (owns the twin of the
time-`T₀` state of a token of `K`) must either be a cycle token or see the watched state before it
returns. -/
theorem anchor_fwd {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) (K : Finset (Fin k))
    (hK : K.Nonempty) {T₀ : ℕ}
    (hclosed : ∀ z ∈ K, ∀ s', I.twin (conf T₀ z) = some s' → I.owner s' ≠ z → I.owner s' ∈ K)
    {nxt : Fin k → Fin m → Fin m}
    (hvis : ∀ z ∈ K, ∀ s', I.twin (conf T₀ z) = some s' → I.owner s' ≠ z →
      I.CycleTok (I.owner s') (nxt (I.owner s')) ∨
      (∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (I.owner s', conf T₀ (I.owner s')) →
        ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (I.owner s', s')) ∨
      ∀ t, T₀ ≤ t → t < L → o t ≠ some (I.owner s', s')) :
    ∃ z ∈ K, ∀ t, T₀ ≤ t → t < L → o t ≠ some (z, conf T₀ z) := by
  apply anchor_vis hI h hown K hK
  intro z hz s' hs' hne
  have hne' : s' ≠ conf T₀ (I.owner s') := fun e =>
    hval T₀ z (I.owner s') (Ne.symm hne) (hs'.trans (congrArg some e))
  rcases hvis z hz s' hs' hne with hc | hv | hn
  · exact Or.inl ⟨hclosed z hz s' hs' hne,
      cycle_vis h.1 hown hc rfl hne'⟩
  · exact Or.inl ⟨hclosed z hz s' hs' hne, hv⟩
  · exact Or.inr hn

/-- **Anchor on a forward chain.**  The anchor lemma for the forward chain of `z₀` at time `T₀`: only
the non-cycle tokens on the chain need visibility, and only for the states they are watched at. -/
theorem anchor_chain {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) (z₀ : Fin k) {T₀ : ℕ}
    {nxt : Fin k → Fin m → Fin m}
    (hvis : ∀ z ∈ fwd I (conf T₀) z₀, ∀ s', I.twin (conf T₀ z) = some s' → I.owner s' ≠ z →
      I.CycleTok (I.owner s') (nxt (I.owner s')) ∨
      (∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (I.owner s', conf T₀ (I.owner s')) →
        ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (I.owner s', s')) ∨
      ∀ t, T₀ ≤ t → t < L → o t ≠ some (I.owner s', s')) :
    ∃ z ∈ fwd I (conf T₀) z₀, ∀ t, T₀ ≤ t → t < L → o t ≠ some (z, conf T₀ z) :=
  anchor_fwd hI h hown hval _ ⟨z₀, self_mem_fwd _ _ _⟩ (fun z hz s' hs' hne =>
    fwd_closed z hz s' hs' hne) hvis

end MX
