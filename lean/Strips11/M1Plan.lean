/-
  Upper side of the engine profile law: the engine's explicit `plan` writes hub cell 4 exactly
  `7 + 8*(L/2)` times, for every `L` (swarm smw9w3cld, member m1).
-/
import Mathlib
import Strips11.EngineFamily

set_option maxRecDepth 100000

namespace Strips11
namespace M1Plan

open M10Engine

variable {L : ℕ}

/-- Hub-4 write indicator of a plan action. -/
def wtA (a : Action (V L)) : ℕ := if a.eff.var = Sum.inl (4 : Fin 5) then 1 else 0

def costA (l : List (Action (V L))) : ℕ := (l.map wtA).sum

theorem costA_append (l₁ l₂ : List (Action (V L))) :
    costA (l₁ ++ l₂) = costA l₁ + costA l₂ := by
  simp [costA, List.map_append, List.sum_append]

theorem costA_W0 : costA (W0.map (fun p => hAct (L := L) p)) = 7 := by
  simp [costA, wtA, W0, hAct, hb]

theorem costA_H1 : costA (H1.map (fun p => hAct (L := L) p)) = 4 := by
  simp [costA, wtA, H1, hAct, hb]

theorem costA_H2 : costA (H2.map (fun p => hAct (L := L) p)) = 4 := by
  simp [costA, wtA, H2, hAct, hb]

theorem costA_emitP (hL : 0 < L) : costA [emitP (L := L) hL] = 0 := by
  simp [costA, wtA, emitP, htAct, tb]

theorem costA_emitM (hL : 0 < L) : costA [emitM (L := L) hL] = 0 := by
  simp [costA, wtA, emitM, htAct, tb]

theorem costA_shiftW (f : ℕ → Bool) : ∀ (k : ℕ) (hk : k ≤ L), costA (shiftW (L := L) f k hk) = 0
  | 0, _ => rfl
  | 1, _ => rfl
  | (k + 2), hk => by
      rw [shiftW]
      have h0 : wtA (tAct (L := L) ⟨k, by omega⟩ (f k) ⟨k + 1, by omega⟩ (f k)) = 0 := by
        simp [wtA, tAct, tb]
      simp only [costA, List.map_cons, List.sum_cons, h0, Nat.zero_add]
      exact costA_shiftW f (k + 1) (by omega)

/-- Cost of block `j`. -/
def blk (j : ℕ) : ℕ := if j = 1 then 7 else if j % 2 = 0 then 8 else 0

theorem costA_blockAt (hL : 0 < L) (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) :
    costA (blockAt hL j hj hjL) = blk j := by
  unfold blockAt blk
  by_cases h1 : j = 1
  · rw [if_pos h1]
    subst h1
    unfold block1
    rw [costA_append, costA_W0, costA_emitP hL]
    simp
  · rw [if_neg h1]
    by_cases h2 : j % 2 = 0
    · rw [if_pos h2]
      unfold blockEven
      rw [costA_append, costA_append, costA_append, costA_H1, costA_H2, costA_emitM hL,
        show costA (shiftW (L := L) (patB (j - 1)) j hjL) = 0 from costA_shiftW _ _ _]
      simp [h1, h2]
    · rw [if_neg h2]
      unfold blockOdd
      rw [costA_append, costA_emitP hL,
        show costA (shiftW (L := L) (patB (j - 1)) j hjL) = 0 from costA_shiftW _ _ _]
      simp [h1, h2]

/-- Cost of the first `k` blocks, computed by the recursion of `planFrom`. -/
def costP (hL : 0 < L) : (k : ℕ) → k ≤ L → ℕ
  | 0, _ => 0
  | (k + 1), hk => costP hL k (by omega) + blk (k + 1)

theorem costP_succ (hL : 0 < L) (k : ℕ) (hk : k + 1 ≤ L) :
    costP hL (k + 1) hk = costP hL k (by omega) + blk (k + 1) := rfl

theorem costA_planFrom (hL : 0 < L) : ∀ (k : ℕ) (hk : k ≤ L),
    costA (planFrom hL k hk) = costP hL k hk
  | 0, hk => by
      rw [planFrom]
      rfl
  | (k + 1), hk => by
      rw [planFrom, costA_append, costA_planFrom hL k (by omega),
        show costA (blockAt hL (k + 1) (by omega) hk) = blk (k + 1) from
          costA_blockAt hL (k + 1) (by omega) hk]
      rfl

theorem costP_closed (hL : 0 < L) : ∀ (k : ℕ) (hk : k ≤ L),
    costP hL k hk = 7 * (if k = 0 then 0 else 1) + 8 * (k / 2) := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
      intro hk
      rw [costP_succ hL k hk, ih (by omega)]
      by_cases h1 : k = 0
      · subst h1
        simp [blk]
      · have hk1 : k + 1 ≠ 1 := by omega
        have hk0 : ¬ (k + 1 = 0) := by omega
        rw [if_neg h1, if_neg hk0]
        show 7 * 1 + 8 * (k / 2) + blk (k + 1) = 7 * 1 + 8 * ((k + 1) / 2)
        have hb : blk (k + 1) = (if (k + 1) % 2 = 0 then 8 else 0) := by
          unfold blk
          rw [if_neg hk1]
        rw [hb]
        by_cases h2 : (k + 1) % 2 = 0
        · rw [if_pos h2]; try omega
        · rw [if_neg h2]; try omega

/-- **Upper side**: the engine's explicit plan writes hub cell 4 exactly `7 + 8*(L/2)` times. -/
theorem plan_cost (hL : 0 < L) : costA (plan hL) = 7 + 8 * (L / 2) := by
  rw [show plan hL = planFrom hL L le_rfl from rfl, costA_planFrom hL L le_rfl,
    costP_closed hL L le_rfl, if_neg (by omega : ¬ L = 0)]
  try ring

#print axioms M1Plan.costA_blockAt
#print axioms M1Plan.costA_planFrom
#print axioms M1Plan.costP_closed
#print axioms M1Plan.plan_cost

end M1Plan
end Strips11
