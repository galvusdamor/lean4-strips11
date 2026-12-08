import StripsOneOne.MXCycleSt
import StripsOneOne.MXSep
import StripsOneOne.MXSmall

/-!
# Phases: shortening runs that stay in cyclic live states (HANDOFF.md §43)

* **`phase_bound`**: Theorem E on live states as a *reachability* statement.  Suppose a run keeps
  every token inside a set of live states on which the token moves along a successor function, with
  every live state on every return to every other.  Then its end points are joined by a run of at
  most `m · (2k − 1)` moves.  Proof: restrict the arcs to live states (`Inst.restrict`), take a
  cheapest run of the restricted instance, and apply `theoremE_live'`.
* **`proj_isRun`**: the tokens of a set `Q` follow a run on a time interval while all other tokens
  stay where they are.  This is a run provided no `Q`-move enters the twin of a resting token.
* **`advance_bound`**: the two together.  Cycle tokens of `Q` can be brought from their positions at
  time `τ` of a run to their positions at time `τ'`, the others resting, in `≤ m · (2k − 1)` moves.
* **`segment_bound`**: a segment of a run that stays in cyclic live states can be replaced by
  `≤ m · (2k − 1)` moves.
-/

namespace MX

variable {k m : ℕ}

/-- Arcs restricted to live states. -/
def Inst.restrict (I : Inst k m) (St : Fin k → Set (Fin m)) : Inst k m :=
  { owner := I.owner, twin := I.twin,
    edge := fun s s' => I.edge s s' ∧ s ∈ St (I.owner s) ∧ s' ∈ St (I.owner s) }

lemma isRun_of_restrict {I : Inst k m} {St : Fin k → Set (Fin m)} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun (I.restrict St) conf o L) :
    IsRun I conf o L := by
  intro t ht
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    exact ⟨⟨this.1.1.1, this.1.2.1, this.1.2.2⟩, this.2⟩

lemma isRun_restrict {I : Inst k m} {St : Fin k → Set (Fin m)} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) (hin : ∀ t ≤ L, ∀ z, conf t z ∈ St z) :
    IsRun (I.restrict St) conf o L := by
  intro t ht
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    obtain ⟨⟨he, ho, htw⟩, hnext⟩ := this
    have hs : conf (t + 1) i = s := by rw [hnext, Function.update_self]
    refine ⟨⟨⟨he, ?_, ?_⟩, ho, htw⟩, hnext⟩
    · show conf t i ∈ St (I.owner (conf t i))
      rw [hown t (by omega) i]; exact hin t (by omega) i
    · show s ∈ St (I.owner (conf t i))
      rw [hown t (by omega) i, ← hs]; exact hin (t + 1) (by omega) i

/-- A run of the restricted instance stays in live states. -/
lemma restrict_stays {I : Inst k m} {St : Fin k → Set (Fin m)} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun (I.restrict St) conf o L)
    (h0 : ∀ z, conf 0 z ∈ St z) (hown0 : ∀ z, I.owner (conf 0 z) = z) :
    ∀ t ≤ L, ∀ z, conf t z ∈ St z := by
  have hown := owner_conf h hown0
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht z
    have hs := h t (by omega)
    cases hot : o t with
    | none => rw [hot] at hs; rw [hs]; exact ih (by omega) z
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hs
      rw [hs.2]
      by_cases hzi : z = i
      · subst hzi
        rw [Function.update_self]
        have := hs.1.1.2.2
        have ho : I.owner (conf t z) = z := hown t (by omega) z
        rwa [ho] at this
      · rw [Function.update_of_ne hzi]; exact ih (by omega) z

/-- **Phase lemma.**  See the module docstring. -/
theorem phase_bound {I : Inst k m} (hI : I.SymmTwin) (St : Fin k → Set (Fin m))
    (nxt : Fin k → Fin m → Fin m) (hstO : ∀ z, ∀ s ∈ St z, I.owner s = z)
    (hfol : ∀ z s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z → s' = nxt z s)
    (hcyc : ∀ z, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (hrun : IsRun I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    (hin : ∀ t ≤ L, ∀ z, conf t z ∈ St z) :
    ∃ N ≤ m * (2 * k - 1), Reach I (conf 0) (conf L) N := by
  classical
  have hown' := owner_conf hrun hown
  have hr' := isRun_restrict hrun hown' hin
  have hex : ∃ N, Reach (I.restrict St) (conf 0) (conf L) N := ⟨_, conf, o, L, hr', rfl, rfl, rfl⟩
  obtain ⟨cf, of, Lf, hrf, h0f, hLf, hNf⟩ := Nat.find_spec hex
  have hshort : IsShortest (I.restrict St) cf of Lf := by
    refine ⟨hrf, fun N hN => ?_⟩
    rw [h0f, hLf] at hN
    rw [hNf]; exact Nat.find_min' hex hN
  have hIr : (I.restrict St).SymmTwin := hI
  have hownf : ∀ j, (I.restrict St).owner (cf 0 j) = j := by rw [h0f]; exact hown
  have hvalf : Valid (I.restrict St) (cf 0) := by rw [h0f]; exact hval
  have hstay := restrict_stays hrf (by rw [h0f]; exact fun z => hin 0 (Nat.zero_le _) z) hownf
  have hfolr : ∀ z, (I.restrict St).Follows z (nxt z) := by
    intro z s s' hs he
    obtain ⟨he, h1, h2⟩ := he
    have hs' : I.owner s = z := hs
    rw [hs'] at h1 h2
    exact hfol z s s' h1 h2 he hs'
  have hb := theoremE_live' hIr (isShortest_trunc hshort)
    (fun t z => owner_conf hrf hownf (min t Lf) (min_le_right _ _) z)
    (fun t z z' hzz => valid_run hIr hrf hvalf (min t Lf) (min_le_right _ _) z z' hzz)
    nxt St (fun z t => hstay (min t Lf) (min_le_right _ _) z) hstO hfolr hcyc
  refine ⟨nMoves of Lf, hb, cf, of, Lf, isRun_of_restrict hrf, h0f, hLf, rfl⟩

/-! ### Projection -/

section Proj

variable (Q : Fin k → Prop) [DecidablePred Q]

/-- The configurations of the projection: `Q`-tokens follow the run from time `τ`. -/
def projConf (conf : ℕ → Conf k m) (c : Conf k m) (τ : ℕ) (t : ℕ) : Conf k m :=
  fun z => if Q z then conf (τ + t) z else c z

/-- The steps of the projection: moves of `Q`-tokens are kept, all other steps become stutters. -/
def projStep (o : ℕ → Option (Fin k × Fin m)) (τ : ℕ) (t : ℕ) : Option (Fin k × Fin m) :=
  match o (τ + t) with
  | none => none
  | some (i, s) => if Q i then some (i, s) else none

end Proj

/-- **Projection of a run.** -/
theorem proj_isRun {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (Q : Fin k → Prop) [DecidablePred Q] (c : Conf k m) {τ n : ℕ}
    (hn : τ + n ≤ L)
    (hnb : ∀ r, τ ≤ r → r < τ + n → ∀ i s, o r = some (i, s) → Q i → ∀ w, ¬ Q w →
      I.twin s ≠ some (c w)) :
    IsRun I (projConf Q conf c τ) (projStep Q o τ) n := by
  intro t ht
  have hst := h (τ + t) (by omega)
  unfold projStep
  cases hot : o (τ + t) with
  | none =>
    rw [hot] at hst
    funext z
    simp only [projConf, show τ + (t + 1) = τ + t + 1 by omega, hst]
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at hst
    obtain ⟨hcan, hnext⟩ := hst
    by_cases hQ : Q i
    · simp only [hQ, ite_true]
      refine ⟨⟨?_, hcan.2.1, ?_⟩, ?_⟩
      · simp only [projConf, hQ, ite_true]; exact hcan.1
      · intro j hji
        simp only [projConf]
        split_ifs with hQj
        · exact hcan.2.2 j hji
        · exact hnb (τ + t) (by omega) (by omega) i s hot hQ j hQj
      · funext z
        simp only [projConf, show τ + (t + 1) = τ + t + 1 by omega, hnext]
        by_cases hzi : z = i
        · subst hzi; simp [hQ]
        · rw [Function.update_of_ne hzi, Function.update_of_ne hzi]; rfl
    · simp only [hQ, ite_false]
      funext z
      simp only [projConf, show τ + (t + 1) = τ + t + 1 by omega, hnext]
      split_ifs with hQz
      · have hzi : z ≠ i := fun e => hQ (e ▸ hQz)
        rw [Function.update_of_ne hzi]
      · rfl

/-- **Advance.**  See the module docstring. -/
theorem advance_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hownρ : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (Q : Fin k → Prop) [DecidablePred Q] (nxt : Fin k → Fin m → Fin m)
    (hcycQ : ∀ z, Q z → I.CycleTok z (nxt z))
    (c : Conf k m) (hown : ∀ z, I.owner (c z) = z) (hval : Valid I c) {τ τ' : ℕ}
    (hττ : τ ≤ τ') (hτ' : τ' ≤ L) (hc : ∀ z, Q z → c z = conf τ z)
    (hnb : ∀ r, τ ≤ r → r < τ' → ∀ i s, o r = some (i, s) → Q i → ∀ w, ¬ Q w →
      I.twin s ≠ some (c w)) :
    ∃ N ≤ m * (2 * k - 1), Reach I c (fun z => if Q z then conf τ' z else c z) N := by
  classical
  have hrun := proj_isRun h Q c (τ := τ) (n := τ' - τ) (by omega)
    (fun r h1 h2 i s hot hQ w hw => hnb r h1 (by omega) i s hot hQ w hw)
  have h0 : projConf Q conf c τ 0 = c := by
    funext z; simp only [projConf, Nat.add_zero]
    split_ifs with hQ
    · exact (hc z hQ).symm
    · rfl
  have hend : projConf Q conf c τ (τ' - τ) = fun z => if Q z then conf τ' z else c z := by
    funext z; simp only [projConf, show τ + (τ' - τ) = τ' by omega]
  set St : Fin k → Set (Fin m) := fun z => if Q z then {s | I.owner s = z} else {c z} with hSt
  set nxt' : Fin k → Fin m → Fin m := fun z => if Q z then nxt z else id with hnxt'
  obtain ⟨N, hN, hr⟩ := phase_bound hI St nxt'
    (by
      intro z s hs
      simp only [hSt] at hs
      split_ifs at hs with hQ
      · exact hs
      · rw [Set.mem_singleton_iff.1 hs]; exact hown z)
    (by
      intro z s s' hs hs' he ho
      simp only [hSt] at hs hs'
      simp only [hnxt']
      split_ifs at hs hs' ⊢ with hQ
      · exact (hcycQ z hQ).1 s s' ho he
      · rw [Set.mem_singleton_iff.1 hs, Set.mem_singleton_iff.1 hs']; rfl)
    (by
      intro z s hs s' hs' hne
      simp only [hSt] at hs hs'
      simp only [hnxt']
      split_ifs at hs hs' ⊢ with hQ
      · exact (hcycQ z hQ).2 s s' hs hs' hne
      · exact absurd ((Set.mem_singleton_iff.1 hs).trans (Set.mem_singleton_iff.1 hs').symm) hne)
    hrun (by rw [h0]; exact hown) (by rw [h0]; exact hval)
    (by
      intro t ht z
      simp only [hSt, projConf]
      split_ifs with hQ
      · exact hownρ (τ + t) (by omega) z
      · rfl)
  rw [h0, hend] at hr
  exact ⟨N, hN, hr⟩

/-- **Segments.**  See the module docstring. -/
theorem segment_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) (hval : ∀ t ≤ L, Valid I (conf t))
    (St : Fin k → Set (Fin m)) (nxt : Fin k → Fin m → Fin m)
    (hstO : ∀ z, ∀ s ∈ St z, I.owner s = z)
    (hfol : ∀ z s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z → s' = nxt z s)
    (hcyc : ∀ z, ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L)
    (hin : ∀ r, t ≤ r → r ≤ t' → ∀ z, conf r z ∈ St z) :
    ∃ N ≤ m * (2 * k - 1), Reach I (conf t) (conf t') N := by
  have hrun : IsRun I (fun r => conf (t + r)) (fun r => o (t + r)) (t' - t) := by
    intro r hr
    have := h (t + r) (by omega)
    simp only [show t + (r + 1) = t + r + 1 by omega]
    exact this
  obtain ⟨N, hN, hr⟩ := phase_bound hI St nxt hstO hfol hcyc hrun
    (by simpa using hown t (by omega)) (by simpa using hval t (by omega))
    (fun r hr z => hin (t + r) (by omega) (by omega) z)
  simp only [Nat.add_zero, show t + (t' - t) = t' by omega] at hr
  exact ⟨N, hN, hr⟩

end MX
