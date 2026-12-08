import StripsOneOne.MXStarCycle

/-!
# Closed windows: tokens on live cycles twinned among themselves (HANDOFF.md §42)

Let a set `S` of tokens, during a window `[t, t′]` of a cheapest run, stay in live states `St z` on
which each token moves along a successor `nxt z`, with every live state on every return to every
other.  Let the live states of `S`-tokens be twinned only into states owned in `S`.  Then the
`S`-tokens make at most `m · (2k − 1)` moves in the window (`closed_window_bound`).

* The other tokens never enter the twin of an `S`-token's live state: by symmetry of twins that
  state would be twinned into a state of the other token.  So `qMoves_le_of_splice` reduces the
  claim to reaching the configuration with `S` at its time-`t′` states and the rest at its time-`t`
  states.
* For the same reason the `S`-tokens never enter the twin of a token outside `S`.  So the `S`-moves
  of the window, the rest frozen at time `t`, form a run (`proj_isRun`).
* This run stays in live states: `St z` for `S`-tokens, `{conf t z}` for the others.  The phase
  lemma (`phase_bound`) joins its ends by `≤ m · (2k − 1)` moves.

**Flowers (the single-lobe stretch lemma).**  Let `X ~ Y` be a mutual top of flowers (lobes are
simple cycles through the hubs `x`, `y`, with `twin x = y`) over cycle-token components.  Take a
window in which `X` uses only the lobe `λ` and `Y` only the lobe `μ`.  Apply the theorem to
`S = {X, Y} ∪ C(λ) ∪ C(μ)`, the components attached to the two lobes:
* `St X = λ ∪ {x}` and `St Y = μ ∪ {y}` are single cycles, with `nxt` the successor on the lobe;
* a component token lives on all its states, along its cycle;
* `x` and `y` are twinned to each other, the states of `λ` and `μ` into `C(λ)` and `C(μ)`, and the
  component tokens only into their component or `{X, Y}`.
So such a window has at most `m · (2k − 1)` moves of `X`, hence at most that many trips
(`closed_window_zMoves`).
-/

namespace MX

variable {k m : ℕ}

/-- The moves of one token of `S` are among the moves of `S`. -/
lemma zMoves_le_qMoves (o : ℕ → Option (Fin k × Fin m)) (S : Fin k → Prop) [DecidablePred S]
    {z : Fin k} (hz : S z) (a b : ℕ) : zMoves o z a b ≤ qMoves o S a b := by
  classical
  unfold zMoves qMoves
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  obtain ⟨h1, s, hs⟩ := hr
  exact ⟨h1, z, s, hs, hz⟩

/-- **Closed windows.**  Tokens of `S` that, during `[t, t′]`, stay on live cycles twinned only
into `S` make at most `m · (2k − 1)` moves in `[t, t′)`.  See the module docstring. -/
theorem closed_window_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    (S : Fin k → Prop) [DecidablePred S] (St : Fin k → Set (Fin m)) (nxt : Fin k → Fin m → Fin m)
    (hstO : ∀ z, S z → ∀ s ∈ St z, I.owner s = z)
    (hfol : ∀ z, S z → ∀ s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z →
      s' = nxt z s)
    (hcyc : ∀ z, S z → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hclosed : ∀ z, S z → ∀ s ∈ St z, ∀ s', I.twin s = some s' → S (I.owner s'))
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L)
    (hin : ∀ r, t ≤ r → r ≤ t' → ∀ z, S z → conf r z ∈ St z) :
    qMoves o S t t' ≤ m * (2 * k - 1) := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  have hos : ∀ r, r < L → ∀ i s, o r = some (i, s) → I.owner s = i := fun r hr i s hot => by
    have := h.1 r hr; rw [hot] at this; exact this.1.2.1
  have hcs : ∀ r, r < L → ∀ i s, o r = some (i, s) → conf (r + 1) i = s := fun r hr i s hot => by
    have := h.1 r hr; rw [hot] at this; rw [this.2, Function.update_self]
  -- the other tokens never enter the twin of a live `S`-state
  have hnb : ∀ r, t ≤ r → r < t' → ∀ i s, o r = some (i, s) → ¬ S i → ∀ w, S w →
      I.twin s ≠ some (conf t' w) := by
    intro r h1 h2 i s hot hSi w hSw htw
    have htw' : I.twin (conf t' w) = some s := hI _ _ htw
    have := hclosed w hSw (conf t' w) (hin t' htt le_rfl w hSw) s htw'
    rw [hos r (by omega) i s hot] at this
    exact hSi this
  -- the `S`-tokens never enter the twin of a resting token
  have hnbS : ∀ r, t ≤ r → r < t + (t' - t) → ∀ i s, o r = some (i, s) → S i → ∀ w, ¬ S w →
      I.twin s ≠ some (conf t w) := by
    intro r h1 h2 i s hot hSi w hSw htw
    have hsi : s ∈ St i := by
      rw [← hcs r (by omega) i s hot]; exact hin (r + 1) (by omega) (by omega) i hSi
    have := hclosed i hSi s hsi (conf t w) htw
    rw [hownt t (by omega) w] at this
    exact hSw this
  have hrun := proj_isRun h.1 S (conf t) (τ := t) (n := t' - t) (by omega) hnbS
  have h0 : projConf S conf (conf t) t 0 = conf t := by
    funext z; simp only [projConf, Nat.add_zero]; split_ifs <;> rfl
  have hend : projConf S conf (conf t) t (t' - t) =
      fun z => if S z then conf t' z else conf t z := by
    funext z; simp only [projConf, show t + (t' - t) = t' by omega]
  -- live states of the projected run
  set St' : Fin k → Set (Fin m) := fun z => if S z then St z else {conf t z} with hSt'
  set nxt' : Fin k → Fin m → Fin m := fun z => if S z then nxt z else id with hnxt'
  obtain ⟨N, hN, hR⟩ := phase_bound hI St' nxt'
    (by
      intro z s hs
      simp only [hSt'] at hs
      split_ifs at hs with hS
      · exact hstO z hS s hs
      · rw [Set.mem_singleton_iff.1 hs]; exact hownt t (by omega) z)
    (by
      intro z s s' hs hs' he ho
      simp only [hSt'] at hs hs'
      simp only [hnxt']
      split_ifs at hs hs' ⊢ with hS
      · exact hfol z hS s s' hs hs' he ho
      · rw [Set.mem_singleton_iff.1 hs, Set.mem_singleton_iff.1 hs']; rfl)
    (by
      intro z s hs s' hs' hne
      simp only [hSt'] at hs hs'
      simp only [hnxt']
      split_ifs at hs hs' ⊢ with hS
      · exact hcyc z hS s hs s' hs' hne
      · exact absurd ((Set.mem_singleton_iff.1 hs).trans (Set.mem_singleton_iff.1 hs').symm) hne)
    hrun (by rw [h0]; exact hownt t (by omega)) (by rw [h0]; exact hvalt t (by omega))
    (by
      intro r hr z
      simp only [hSt', projConf]
      split_ifs with hS
      · exact hin (t + r) (by omega) (by omega) z hS
      · rfl)
  rw [h0, hend] at hR
  exact (qMoves_le_of_splice h S htt ht' hnb hR).trans hN

/-- **Single tokens in a closed window.**  In particular each token of `S` (e.g. a flower `X` on
one lobe, see the module docstring) moves at most `m · (2k − 1)` times in the window. -/
theorem closed_window_zMoves {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    (S : Fin k → Prop) [DecidablePred S] (St : Fin k → Set (Fin m)) (nxt : Fin k → Fin m → Fin m)
    (hstO : ∀ z, S z → ∀ s ∈ St z, I.owner s = z)
    (hfol : ∀ z, S z → ∀ s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z →
      s' = nxt z s)
    (hcyc : ∀ z, S z → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hclosed : ∀ z, S z → ∀ s ∈ St z, ∀ s', I.twin s = some s' → S (I.owner s'))
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L)
    (hin : ∀ r, t ≤ r → r ≤ t' → ∀ z, S z → conf r z ∈ St z) {z : Fin k} (hz : S z) :
    zMoves o z t t' ≤ m * (2 * k - 1) :=
  (zMoves_le_qMoves o S hz t t').trans
    (closed_window_bound hI h hown hval S St nxt hstO hfol hcyc hclosed htt ht' hin)

end MX
