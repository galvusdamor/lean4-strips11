/-
The chain family: `minLen (chainTask m) = m+1` on `m+1` variables, so the sharp single-goal
bound `minLen ≤ n` of `Strips11/SingleGoal.lean` is **attained for every `n`**.

All variables start `true`; the goal is `v₀ = false`; the actions are
`v₀ = 1 → v₁ = 0`, `vᵢ = 0 → vᵢ₊₁ = 0` for `1 ≤ i ≤ m-1`, and `v_m = 0 → v₀ = 0`.

Upper bound: the single-goal theorem (`minLen ≤ n = m+1`).
Lower bound: the literal potential of `Strips11/LitPotential.lean`
(`ρ (vⱼ, true) = 0`, `ρ (vⱼ, false) = j` for `j ≥ 1`, `ρ (v₀, false) = m+1`), which grows by at
most one along every action and vanishes on the initial literals, so any plan ending at the goal
has length at least `ρ (v₀, false) = m+1`.

No `sorry`; standard axioms only.
-/
import Strips11.LitPotential
import Strips11.SingleGoal
import Strips11.DetEffect

namespace Strips11

namespace Witness

/-! ### The chain task -/

/-- Successor on `Fin (m+1)`: `i+1` for `i < m`, and `0` for `i = m`. -/
def nxt (m : ℕ) (i : Fin (m+1)) : Fin (m+1) :=
  if h : i.val = m then ⟨0, Nat.succ_pos m⟩ else ⟨i.val + 1, by have := i.isLt; omega⟩

theorem nxt_val_of_ne {m : ℕ} {i : Fin (m+1)} (h : i.val ≠ m) : (nxt m i).val = i.val + 1 := by
  simp only [nxt, h, dif_neg, not_false_iff]

theorem nxt_val_of_eq {m : ℕ} {i : Fin (m+1)} (h : i.val = m) : (nxt m i).val = 0 := by
  simp only [nxt, h, dif_pos]

/-- The `i`-th action of the chain task. -/
def chainAct (m : ℕ) (i : Fin (m+1)) : Action (Fin (m+1)) :=
  ⟨(⟨⟨i.val, i.isLt⟩, decide (i.val = 0)⟩ : Lit (Fin (m+1))),
    (⟨nxt m i, false⟩ : Lit (Fin (m+1)))⟩

/-- The chain task on `m+1` variables. -/
def chainTask (m : ℕ) : Task (Fin (m+1)) where
  init := fun _ => true
  goal := ({(⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1)))} : Finset (Lit (Fin (m+1))))
  acts := Finset.univ.image (chainAct m)

theorem mem_chainTask_acts {m : ℕ} {a : Action (Fin (m+1))} :
    a ∈ (chainTask m).acts ↔ ∃ i : Fin (m+1), chainAct m i = a := by
  simp only [chainTask, Finset.mem_image, Finset.mem_univ, true_and]

/-- `chainAct` unfolded through its parts. -/
theorem chainAct_apply (m : ℕ) (i : Fin (m+1)) :
    chainAct m i = ⟨(⟨⟨i.val, i.isLt⟩, decide (i.val = 0)⟩ : Lit (Fin (m+1))),
      (⟨nxt m i, false⟩ : Lit (Fin (m+1)))⟩ :=
  rfl

/-- Equality of `false`-literals from equality of their variables. -/
theorem lit_false_eq {v w : Fin (m+1)} (h : v = w) :
    (⟨v, false⟩ : Lit (Fin (m+1))) = ⟨w, false⟩ := by rw [h]

/-- The level-`0` seed: `v₀ = true` is true initially. -/
theorem chainTask_seed (m : ℕ) :
    (⟨⟨0, Nat.succ_pos m⟩, true⟩ : Lit (Fin (m+1)))
      ∈ reachSet (chainTask m) (chainTask m).init 0 := by
  rw [reachSet_zero]
  show (chainTask m).init ⟨0, Nat.succ_pos m⟩ = true
  rfl

/-- The chain reaches `vⱼ = 0` at round `j`, for `1 ≤ j ≤ m`. -/
theorem chainTask_reach_aux (m : ℕ) :
    ∀ (j : ℕ) (_h1 : 1 ≤ j) (hj : j ≤ m),
      (⟨⟨j, Nat.lt_succ_of_le hj⟩, false⟩ : Lit (Fin (m+1)))
        ∈ reachSet (chainTask m) (chainTask m).init j := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ k ih =>
    intro h1 hk
    have hkm : k < m := by omega
    have hseed : (⟨(⟨⟨k, Nat.lt_succ_of_le (by omega)⟩, decide (k = 0)⟩ : Lit (Fin (m+1))),
        (⟨nxt m ⟨k, Nat.lt_succ_of_le (by omega)⟩, false⟩ : Lit (Fin (m+1)))⟩ : Action (Fin (m+1)))
        ∈ (chainTask m).acts := by
      rw [mem_chainTask_acts]
      exact ⟨⟨k, by omega⟩, rfl⟩
    have hpre : (⟨⟨k, Nat.lt_succ_of_le (by omega)⟩, decide (k = 0)⟩ : Lit (Fin (m+1)))
        ∈ reachSet (chainTask m) (chainTask m).init k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        have hdec : decide ((0 : ℕ) = 0) = true := rfl
        rw [hdec]
        exact chainTask_seed m
      · have hdec : decide (k = 0) = false := decide_eq_false_iff_not.2 (by omega)
        rw [hdec]
        exact ih (by omega) (by omega)
    have hstep := writesTo_step (chainTask m) (chainTask m).init hpre hseed
    have hne : (⟨k, Nat.lt_succ_of_le (by omega)⟩ : Fin (m+1)).val ≠ m := by
      show k ≠ m
      omega
    have hval : (nxt m ⟨k, Nat.lt_succ_of_le (by omega)⟩).val = k + 1 := nxt_val_of_ne hne
    have heq : (⟨nxt m ⟨k, Nat.lt_succ_of_le (by omega)⟩, false⟩ : Lit (Fin (m+1)))
        = (⟨⟨k + 1, Nat.lt_succ_of_le (by omega)⟩, false⟩ : Lit (Fin (m+1))) :=
      lit_false_eq (Fin.ext hval)
    rw [heq] at hstep
    exact hstep

/-- The chain reaches the goal `v₀ = 0` at round `m+1`. -/
theorem chainTask_reach_goal (m : ℕ) :
    (⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1)))
      ∈ reachSet (chainTask m) (chainTask m).init (m + 1) := by
  have hseed : chainAct m ⟨m, Nat.lt_succ_of_le (le_refl m)⟩ ∈ (chainTask m).acts := by
    rw [mem_chainTask_acts]; exact ⟨_, rfl⟩
  have hpre : (⟨⟨m, Nat.lt_succ_of_le (le_refl m)⟩, decide (m = 0)⟩ : Lit (Fin (m+1)))
      ∈ reachSet (chainTask m) (chainTask m).init m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have hdec : decide ((0 : ℕ) = 0) = true := rfl
      rw [hdec]
      exact chainTask_seed 0
    · have hdec : decide (m = 0) = false := decide_eq_false_iff_not.2 (by omega)
      rw [hdec]
      exact chainTask_reach_aux m m hpos (le_refl m)
  have hstep := writesTo_step (chainTask m) (chainTask m).init hpre hseed
  have hv : (nxt m ⟨m, Nat.lt_succ_of_le (le_refl m)⟩).val = 0 := nxt_val_of_eq rfl
  have heff : (⟨nxt m ⟨m, Nat.lt_succ_of_le (le_refl m)⟩, false⟩ : Lit (Fin (m+1)))
      = (⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1))) := lit_false_eq (Fin.ext hv)
  rwa [heff] at hstep

/-- **The chain family is solvable.** -/
theorem chainTask_solvable (m : ℕ) : (chainTask m).Solvable := by
  obtain ⟨π, hv, hs, -⟩ := plan_of_reach (chainTask m) (chainTask m).init (m + 1)
    (⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1))) (chainTask_reach_goal m)
  refine ⟨π, hv, fun l hl => ?_⟩
  have hgl : (chainTask m).goal = ({(⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1)))}
      : Finset (Lit (Fin (m+1)))) := rfl
  rw [hgl] at hl
  have hl' : l = (⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1))) := Finset.mem_singleton.1 hl
  subst hl'
  exact hs

/-! ### The literal potential of the chain family -/

/-- `(vⱼ, true)` costs `0`, `(vⱼ, false)` costs `j`, and the goal `(v₀, false)` costs `m+1`. -/
def chainRho (m : ℕ) (l : Lit (Fin (m+1))) : ℕ :=
  if l.val then 0 else if l.var.val = 0 then m + 1 else l.var.val

theorem chainRho_true (m : ℕ) (v : Fin (m+1)) : chainRho m (⟨v, true⟩ : Lit (Fin (m+1))) = 0 :=
  rfl

theorem chainRho_goal (m : ℕ) :
    chainRho m (⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1))) = m + 1 := by
  simp [chainRho]

theorem chainRho_false (m : ℕ) (v : Fin (m+1)) :
    chainRho m (⟨v, false⟩ : Lit (Fin (m+1))) = if v.val = 0 then m + 1 else v.val := rfl

theorem chainRho_init (m : ℕ) :
    ∀ l : Lit (Fin (m+1)), (chainTask m).init.Sat l → chainRho m l = 0 := by
  intro l h
  have hl : l.val = true := h.symm
  rw [chainRho, hl]
  rfl

/-- The potential condition `ρ a.eff ≤ ρ a.pre + 1` for the chain family. -/
theorem chainRho_step (m : ℕ) :
    ∀ a ∈ (chainTask m).acts, chainRho m a.eff ≤ chainRho m a.pre + 1 := by
  intro a ha
  rw [mem_chainTask_acts] at ha
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨iv, ih⟩ := i
  rw [chainAct_apply]
  have hpre0 : chainRho m (⟨⟨iv, ih⟩, decide (iv = 0)⟩ : Lit (Fin (m+1)))
      = if iv = 0 then 0 else iv := by
    by_cases h0 : iv = 0
    · subst h0
      have hdec : decide ((0 : ℕ) = 0) = true := rfl
      rw [hdec]
      exact chainRho_true m _
    · have hdec : decide (iv = 0) = false := decide_eq_false_iff_not.2 h0
      rw [hdec, chainRho_false]
      simp [h0]
  rw [hpre0, chainRho_false]
  by_cases h0 : iv = 0
  · subst h0
    by_cases hm : m = 0
    · have hv : (nxt m ⟨0, ih⟩).val = 0 := nxt_val_of_eq hm.symm
      rw [hv, if_pos rfl]
      try omega
    · have hne : ((⟨0, ih⟩ : Fin (m+1))).val ≠ m := by simp only [Fin.val_mk]; omega
      have hv : (nxt m ⟨0, ih⟩).val = 1 := by rw [nxt_val_of_ne hne]
      rw [hv, if_neg (by omega : ¬ (1 : ℕ) = 0)]
      omega
  · by_cases hm : iv = m
    · have hv : (nxt m ⟨iv, ih⟩).val = 0 := nxt_val_of_eq hm
      rw [hv, if_pos rfl, if_neg h0, hm]
    · have hne : ((⟨iv, ih⟩ : Fin (m+1))).val ≠ m := hm
      have hv : (nxt m ⟨iv, ih⟩).val = iv + 1 := nxt_val_of_ne hne
      rw [hv]
      simp only [if_neg (by omega : ¬ (iv + 1 = 0)), if_neg h0]
      omega

/-- **The sharp single-goal bound is attained at every `n = m+1`.** -/
theorem chainTask_minLen (m : ℕ) : minLen (chainTask m) = m + 1 := by
  have hsol := chainTask_solvable m
  have hupper : minLen (chainTask m) ≤ m + 1 := by
    have h := minLen_le_card_of_goal_card_le_one (n := m + 1) hsol ?_
    · simpa using h
    · have hgl : (chainTask m).goal = ({(⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1)))}
          : Finset (Lit (Fin (m+1)))) := rfl
      rw [hgl]
      simp
  have hlower : m + 1 ≤ minLen (chainTask m) := by
    obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
    have hmem : (⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1))) ∈ (chainTask m).goal := by
      have hgl : (chainTask m).goal = ({(⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1)))}
          : Finset (Lit (Fin (m+1)))) := rfl
      rw [hgl]
      exact Finset.mem_singleton_self _
    have h1 : chainRho m (⟨⟨0, Nat.succ_pos m⟩, false⟩ : Lit (Fin (m+1))) ≤ π.length :=
      litPotential_le_length (chainRho m) (chainTask m) (chainRho_init m) (chainRho_step m)
        π hπ.1 _ (hπ.2 _ hmem)
    rw [chainRho_goal] at h1
    omega
  omega

#print axioms le_psi
#print axioms litPotential_le_length
#print axioms chainTask_solvable
#print axioms chainRho_step
#print axioms chainTask_minLen

/-! ### The determined-effects class is sharp for every `n` -/

/-- Every action of the chain task writes the value `false`, so the effects are determined by
their variable. -/
theorem chainTask_effectsDetermined (m : ℕ) : DetEffect.EffectsDetermined (chainTask m) := by
  intro a ha b hb _
  have ha' : a.eff.val = false := by
    rw [mem_chainTask_acts] at ha
    obtain ⟨i, rfl⟩ := ha
    rw [chainAct_apply]
  have hb' : b.eff.val = false := by
    rw [mem_chainTask_acts] at hb
    obtain ⟨i, rfl⟩ := hb
    rw [chainAct_apply]
  rw [ha', hb']

/-- The determined-effects bound `minLen ≤ n` applied to the chain task. -/
theorem chainTask_detEffect (m : ℕ) : minLen (chainTask m) ≤ m + 1 :=
  DetEffect.minLen_le_card (chainTask_effectsDetermined m) (chainTask_solvable m)

#print axioms chainTask_effectsDetermined
#print axioms chainTask_detEffect


end Witness

end Strips11
