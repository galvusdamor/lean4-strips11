import StripsOneOne.MXResched
import StripsOneOne.MXSmall
import StripsOneOne.MXCount
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Time reversal (HANDOFF.md §42)

A run read backwards is a run of the instance with all arcs reversed (`Inst.rev`).  A move of `i`
into `s` from `q` becomes a move of `i` into `q` from `s`.  It is allowed because the configuration
before the original move is valid: no other token sits on the twin of `q`.  Reversal preserves the
number of moves.  Since `I.rev.rev = I`, it maps cheapest runs to cheapest runs (`isShortest_rev`).

Every lemma about cheapest runs therefore has a mirror image.  Examples:
* an anchor lemma about the past (a token that never *left* its state before a time);
* preponement of a stay from postponement (`resched` cannot reverse an original lock order
  directly, but it can in the reversed run).
-/

namespace MX

variable {k m : ℕ}

/-- The reversed instance: all arcs reversed. -/
def Inst.rev (I : Inst k m) : Inst k m :=
  { owner := I.owner, twin := I.twin, edge := fun a b => I.edge b a }

@[simp] lemma Inst.rev_rev (I : Inst k m) : I.rev.rev = I := by cases I; rfl

lemma Inst.rev_symm {I : Inst k m} (hI : I.SymmTwin) : I.rev.SymmTwin := hI

/-- The reversed steps: the step at time `t` undoes the original step at time `L - 1 - t`. -/
def revStep (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (t : ℕ) :
    Option (Fin k × Fin m) :=
  match o (L - 1 - t) with
  | none => none
  | some (i, _) => some (i, conf (L - 1 - t) i)

lemma revStep_eq_none {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L t : ℕ} :
    revStep conf o L t = none ↔ o (L - 1 - t) = none := by
  unfold revStep
  cases o (L - 1 - t) with
  | none => simp
  | some p => obtain ⟨i, s⟩ := p; simp

/-- **A run read backwards is a run of the reversed instance.** -/
theorem isRun_rev {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hval : ∀ t ≤ L, Valid I (conf t)) :
    IsRun I.rev (fun t => conf (L - t)) (revStep conf o L) L := by
  intro t ht
  set u := L - 1 - t with hu
  have hstep := h u (by omega)
  have e1 : L - t = u + 1 := by omega
  have e2 : L - (t + 1) = u := by omega
  show match revStep conf o L t with
    | none => conf (L - (t + 1)) = conf (L - t)
    | some (i, s) => I.rev.CanMove (conf (L - t)) i s ∧
        conf (L - (t + 1)) = Function.update (conf (L - t)) i s
  rw [e1, e2]
  unfold revStep
  rw [← hu]
  cases hot : o u with
  | none => rw [hot] at hstep; exact hstep.symm
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at hstep
    obtain ⟨hcan, hnext⟩ := hstep
    have hsi : conf (u + 1) i = s := by rw [hnext, Function.update_self]
    refine ⟨⟨?_, hown u (by omega) i, ?_⟩, ?_⟩
    · show I.edge (conf u i) (conf (u + 1) i)
      rw [hsi]; exact hcan.1
    · intro j hji htw
      rw [hnext, Function.update_of_ne hji] at htw
      exact hval u (by omega) i j (Ne.symm hji) htw
    · rw [hnext, Function.update_idem, Function.update_eq_self]

lemma nMoves_rev (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    nMoves (revStep conf o L) L = nMoves o L := by
  rw [nMoves_eq_sum, nMoves_eq_sum,
    ← Finset.sum_range_reflect (fun t => if o t ≠ none then 1 else 0) L]
  apply Finset.sum_congr rfl
  intro t _
  simp only [ne_eq, revStep_eq_none]

/-- Reversal of reachability between valid configurations. -/
lemma reach_rev {I : Inst k m} (hI : I.SymmTwin) {c₀ c₁ : Conf k m} {N : ℕ}
    (hr : Reach I c₀ c₁ N) (hown : ∀ z, I.owner (c₀ z) = z) (hval : Valid I c₀) :
    Reach I.rev c₁ c₀ N := by
  obtain ⟨conf, o, L, hrun, h0, hL, hN⟩ := hr
  have hown' := owner_conf hrun (by rw [h0]; exact hown)
  have hval' := valid_run hI hrun (by rw [h0]; exact hval)
  refine ⟨_, _, L, isRun_rev hrun hown' hval', by simp [hL], by simp [h0], ?_⟩
  rw [nMoves_rev, hN]

/-- **Reversal preserves cheapest runs.** -/
theorem isShortest_rev {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) :
    IsShortest I.rev (fun t => conf (L - t)) (revStep conf o L) L := by
  have hown' := owner_conf h.1 hown
  have hval' := valid_run hI h.1 hval
  refine ⟨isRun_rev h.1 hown' hval', fun N hN => ?_⟩
  simp only [Nat.sub_zero, Nat.sub_self] at hN
  have := reach_rev (Inst.rev_symm hI) hN (hown' L le_rfl) (hval' L le_rfl)
  rw [Inst.rev_rev] at this
  rw [nMoves_rev]
  exact h.2 N this

end MX
