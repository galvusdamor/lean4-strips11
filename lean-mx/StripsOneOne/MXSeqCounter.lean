import StripsOneOne.MXCount
import Mathlib.Data.Fin.VecNotation

/-!
# Sequentialization fails for flower mutual tops (HANDOFF.md §45)

For star tops the virtual token of `MXSharedGear.lean` needs only reachability.  A real run is
replaced by a run of one virtual token, which `choice_bound` bounds.  For flowers the analogue would
be: every real run between *sequential* configurations can be replaced by a sequential one, of any
length.  Here *sequential* means that at most one of the mutual tokens `X`, `Y` is strictly inside a
lobe.  This file refutes that.

**The instance** (`ex_inst`).  Three tokens `X = 0`, `Y = 1`, `d = 2`, each on one cycle:
* `X`: `x → a₁ → a₂ → x` (states `0, 1, 2`);
* `Y`: `y → c₁ → c₂ → y` (states `3, 4, 5`);
* `d`: `d₁ → d₂ → d₁` (states `6, 7`).

The twins are `x ~ y`, `a₁ ~ d₁` and `c₂ ~ d₂`.  So `X`, `Y` are one-lobe flowers with twinned
centres, and `d` is a component shared by both lobes.

**The phenomenon.**  Write configurations as triples `(X, Y, d)`.
* `ex_reach`: `T = (a₂, y, d₂)` is reachable from `S = (x, c₁, d₂)` with six moves.  Both are
  sequential.
* `ex_deadlock`: in `D = (x, c₂, d₁)` no token can move.  `Y` needs `x` free to enter `y`, `X` needs
  `d₁` free to enter `a₁`, and `d` needs `c₂` free to enter `d₂`.
* `ex_seq_fails`: every run from `S` to `T` passes a configuration with `X ∈ {a₁, a₂}` and
  `Y ∈ {c₁, c₂}`.  Proof: the set `{S, (x, c₁, d₁), D}` is closed under moves to sequential
  configurations (`ex_closed`), and a run stays in it until it leaves the sequential ones
  (`run_mem_of_closed`).  In words: `X` must enter `a₁` before `d` reaches `d₁`, and then `Y` is
  still inside its lobe.
* `ex_leave_x`: the same holds for every run from `S` in which `X` leaves `x`, for example the full
  lobe trip of `X` back to `S`.
* `ex2_seq_fails`: with lobes of length three the same holds with both tokens *strictly* inside,
  away from lobe starts and ends (the transient handoffs).  Every run from `(x, c₂, d₂)` to
  `(a₂, y, d₂)` passes `X = a₂`, `Y = c₂`.

Hence flower mutual tops over a shared component are a genuine two-token problem.  The reduction to
one virtual token, which worked for stars, does not carry over.
-/

namespace MX

variable {k m : ℕ}

/-- A run that starts in `R` stays in `R` until it meets `Q`, if every move from `R` leads into `R`
or into `Q`. -/
theorem run_mem_of_closed {I : Inst k m} (R Q : Conf k m → Prop)
    (hcl : ∀ c, R c → ∀ i s, I.CanMove c i s →
      R (Function.update c i s) ∨ Q (Function.update c i s))
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (hrun : IsRun I conf o L)
    (h0 : R (conf 0)) : ∀ t ≤ L, (∀ t' ≤ t, ¬ Q (conf t')) → R (conf t) := by
  intro t
  induction t with
  | zero => intro _ _; exact h0
  | succ t ih =>
    intro htL hQ
    have hR := ih (by omega) (fun t' ht' => hQ t' (by omega))
    have hstep := hrun t (by omega)
    rcases ho : o t with _ | ⟨i, s⟩ <;> simp only [ho] at hstep
    · rw [hstep]; exact hR
    · obtain ⟨hcm, heq⟩ := hstep
      have hQ' := hQ (t + 1) le_rfl
      rw [heq] at hQ' ⊢
      exact (hcl _ hR i s hcm).resolve_right hQ'

/-! ### The instance -/

/-- The owners: `X = 0` owns `x, a₁, a₂ = 0, 1, 2`; `Y = 1` owns `y, c₁, c₂ = 3, 4, 5`; `d = 2`
owns `d₁, d₂ = 6, 7`. -/
def ex_owner : Fin 8 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2]

/-- The twins: `x ~ y`, `a₁ ~ d₁`, `c₂ ~ d₂`. -/
def ex_twin : Fin 8 → Option (Fin 8) :=
  ![some 3, some 6, none, some 0, none, some 7, some 1, some 5]

/-- The next state on the token's cycle. -/
def ex_next : Fin 8 → Fin 8 := ![1, 2, 0, 4, 5, 3, 7, 6]

/-- The counterexample instance. -/
def ex_inst : Inst 3 8 where
  owner := ex_owner
  twin := ex_twin
  edge s s' := ex_next s = s'

instance ex_canMove_dec (c : Conf 3 8) (i : Fin 3) (s : Fin 8) :
    Decidable (ex_inst.CanMove c i s) :=
  inferInstanceAs
    (Decidable (ex_next (c i) = s ∧ ex_owner s = i ∧ ∀ j, j ≠ i → ex_twin s ≠ some (c j)))

theorem ex_symm : ex_inst.SymmTwin := by
  unfold Inst.SymmTwin; decide

/-- The start `S = (x, c₁, d₂)`. -/
def ex_S : Conf 3 8 := ![0, 4, 7]

/-- The target `T = (a₂, y, d₂)`. -/
def ex_T : Conf 3 8 := ![2, 3, 7]

/-- The intermediate configuration `(x, c₁, d₁)`. -/
def ex_P : Conf 3 8 := ![0, 4, 6]

/-- The deadlock `D = (x, c₂, d₁)`. -/
def ex_D : Conf 3 8 := ![0, 5, 6]

/-- Non-sequential: `X ∈ {a₁, a₂}` and `Y ∈ {c₁, c₂}`. -/
def ex_NonSeq (c : Conf 3 8) : Prop := (c 0 = 1 ∨ c 0 = 2) ∧ (c 1 = 4 ∨ c 1 = 5)

instance : DecidablePred ex_NonSeq := fun c =>
  inferInstanceAs (Decidable ((c 0 = 1 ∨ c 0 = 2) ∧ (c 1 = 4 ∨ c 1 = 5)))

/-! ### Reachability and the deadlock -/

/-- The configurations of the run from `S` to `T`. -/
def ex_path : List (Conf 3 8) :=
  [![0, 4, 7], ![1, 4, 7], ![2, 4, 7], ![2, 4, 6], ![2, 5, 6], ![2, 3, 6], ![2, 3, 7]]

/-- The moves of the run from `S` to `T`. -/
def ex_moves : List (Fin 3 × Fin 8) := [(0, 1), (0, 2), (2, 6), (1, 5), (1, 3), (2, 7)]

/-- `T` is reachable from `S` with six moves:
`S → (a₁,c₁,d₂) → (a₂,c₁,d₂) → (a₂,c₁,d₁) → (a₂,c₂,d₁) → (a₂,y,d₁) → (a₂,y,d₂) = T`. -/
theorem ex_reach : Reach ex_inst ex_S ex_T 6 := by
  refine ⟨fun t => ex_path.getD t ex_T, fun t => ex_moves[t]?, 6, ?_, rfl, rfl, ?_⟩
  · intro t ht
    rcases t with _ | _ | _ | _ | _ | _ | t
    all_goals first | omega | exact (show _ ∧ _ from ⟨by decide, by decide⟩)
  · unfold nMoves
    rw [Finset.filter_true_of_mem, Finset.card_range]
    intro t ht
    rw [Finset.mem_range] at ht
    rcases t with _ | _ | _ | _ | _ | _ | t
    all_goals first | omega | simp [ex_moves]

/-- In `D = (x, c₂, d₁)` no token can move. -/
theorem ex_deadlock : ∀ i s, ¬ ex_inst.CanMove ex_D i s := by decide

/-! ### Every run from `S` to `T` is non-sequential somewhere -/

/-- The configurations reachable from `S` through sequential ones: `S`, `(x, c₁, d₁)`, `D`. -/
def ex_R (c : Conf 3 8) : Prop := c = ex_S ∨ c = ex_P ∨ c = ex_D

instance : DecidablePred ex_R := fun c =>
  inferInstanceAs (Decidable (c = ex_S ∨ c = ex_P ∨ c = ex_D))

/-- Every move from `S`, `(x, c₁, d₁)` or `D` stays among them or is non-sequential. -/
theorem ex_closed : ∀ c, ex_R c → ∀ i s, ex_inst.CanMove c i s →
    ex_R (Function.update c i s) ∨ ex_NonSeq (Function.update c i s) := by
  rintro c (rfl | rfl | rfl) <;> decide

/-- **Sequentialization fails.**  Every run from `S = (x, c₁, d₂)` to `T = (a₂, y, d₂)` passes a
configuration in which both `X` and `Y` are inside their lobes. -/
theorem ex_seq_fails {conf : ℕ → Conf 3 8} {o : ℕ → Option (Fin 3 × Fin 8)} {L : ℕ}
    (hrun : IsRun ex_inst conf o L) (h0 : conf 0 = ex_S) (hL : conf L = ex_T) :
    ∃ t ≤ L, ex_NonSeq (conf t) := by
  by_contra h
  push Not at h
  have hR := run_mem_of_closed ex_R ex_NonSeq ex_closed hrun (by rw [h0]; decide) L le_rfl h
  rw [hL] at hR
  revert hR; decide

/-- The same for every run from `S` in which `X` leaves `x`, for example the full lobe trip of `X`
back to `S`. -/
theorem ex_leave_x {conf : ℕ → Conf 3 8} {o : ℕ → Option (Fin 3 × Fin 8)} {L : ℕ}
    (hrun : IsRun ex_inst conf o L) (h0 : conf 0 = ex_S) {t : ℕ} (ht : t ≤ L)
    (hx : conf t 0 ≠ 0) : ∃ t' ≤ t, ex_NonSeq (conf t') := by
  by_contra h
  push Not at h
  have hR := run_mem_of_closed ex_R ex_NonSeq ex_closed (fun t' ht' => hrun t' (by omega))
    (by rw [h0]; decide) t le_rfl h
  revert hx; generalize conf t = c at hR
  rcases hR with rfl | rfl | rfl <;> decide

/-! ### Longer lobes: both tokens strictly inside -/

/-- Owners with lobes of length three: `X` owns `x, a₁, a₂, a₃ = 0, 1, 2, 3`; `Y` owns
`y, c₁, c₂, c₃ = 4, 5, 6, 7`; `d` owns `d₁, d₂ = 8, 9`. -/
def ex2_owner : Fin 10 → Fin 3 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2]

/-- The twins: `x ~ y`, `a₁ ~ d₁`, `c₃ ~ d₂`. -/
def ex2_twin : Fin 10 → Option (Fin 10) :=
  ![some 4, some 8, none, none, some 0, none, none, some 9, some 1, some 7]

/-- The next state on the token's cycle. -/
def ex2_next : Fin 10 → Fin 10 := ![1, 2, 3, 0, 5, 6, 7, 4, 9, 8]

/-- The instance with lobes of length three. -/
def ex2_inst : Inst 3 10 where
  owner := ex2_owner
  twin := ex2_twin
  edge s s' := ex2_next s = s'

instance ex2_canMove_dec (c : Conf 3 10) (i : Fin 3) (s : Fin 10) :
    Decidable (ex2_inst.CanMove c i s) :=
  inferInstanceAs
    (Decidable (ex2_next (c i) = s ∧ ex2_owner s = i ∧ ∀ j, j ≠ i → ex2_twin s ≠ some (c j)))

theorem ex2_symm : ex2_inst.SymmTwin := by
  unfold Inst.SymmTwin; decide

/-- The start `(x, c₂, d₂)`. -/
def ex2_S : Conf 3 10 := ![0, 6, 9]

/-- The target `(a₂, y, d₂)`. -/
def ex2_T : Conf 3 10 := ![2, 4, 9]

/-- The deadlock `(x, c₃, d₁)`. -/
def ex2_D : Conf 3 10 := ![0, 7, 8]

/-- Strictly non-sequential: `X = a₂` and `Y = c₂`, both away from lobe starts and ends. -/
def ex2_NonSeq (c : Conf 3 10) : Prop := c 0 = 2 ∧ c 1 = 6

instance : DecidablePred ex2_NonSeq := fun c => inferInstanceAs (Decidable (c 0 = 2 ∧ c 1 = 6))

/-- The configurations of the run from `(x, c₂, d₂)` to `(a₂, y, d₂)`. -/
def ex2_path : List (Conf 3 10) :=
  [![0, 6, 9], ![1, 6, 9], ![2, 6, 9], ![2, 6, 8], ![2, 7, 8], ![2, 4, 8], ![2, 4, 9]]

/-- The moves of that run. -/
def ex2_moves : List (Fin 3 × Fin 10) := [(0, 1), (0, 2), (2, 8), (1, 7), (1, 4), (2, 9)]

/-- `(a₂, y, d₂)` is reachable from `(x, c₂, d₂)` with six moves. -/
theorem ex2_reach : Reach ex2_inst ex2_S ex2_T 6 := by
  refine ⟨fun t => ex2_path.getD t ex2_T, fun t => ex2_moves[t]?, 6, ?_, rfl, rfl, ?_⟩
  · intro t ht
    rcases t with _ | _ | _ | _ | _ | _ | t
    all_goals first | omega | exact (show _ ∧ _ from ⟨by decide, by decide⟩)
  · unfold nMoves
    rw [Finset.filter_true_of_mem, Finset.card_range]
    intro t ht
    rw [Finset.mem_range] at ht
    rcases t with _ | _ | _ | _ | _ | _ | t
    all_goals first | omega | simp [ex2_moves]

/-- In `(x, c₃, d₁)` no token can move. -/
theorem ex2_deadlock : ∀ i s, ¬ ex2_inst.CanMove ex2_D i s := by decide

/-- The configurations reachable from `(x, c₂, d₂)` through sequential ones. -/
def ex2_R (c : Conf 3 10) : Prop := c = ex2_S ∨ c = ![0, 6, 8] ∨ c = ex2_D ∨ c = ![1, 6, 9]

instance : DecidablePred ex2_R := fun c =>
  inferInstanceAs (Decidable (c = ex2_S ∨ c = ![0, 6, 8] ∨ c = ex2_D ∨ c = ![1, 6, 9]))

theorem ex2_closed : ∀ c, ex2_R c → ∀ i s, ex2_inst.CanMove c i s →
    ex2_R (Function.update c i s) ∨ ex2_NonSeq (Function.update c i s) := by
  rintro c (rfl | rfl | rfl | rfl) <;> decide

/-- **Sequentialization fails, strict form.**  Every run from `(x, c₂, d₂)` to `(a₂, y, d₂)`
passes a configuration with `X = a₂` and `Y = c₂`, both strictly inside their lobes. -/
theorem ex2_seq_fails {conf : ℕ → Conf 3 10} {o : ℕ → Option (Fin 3 × Fin 10)} {L : ℕ}
    (hrun : IsRun ex2_inst conf o L) (h0 : conf 0 = ex2_S) (hL : conf L = ex2_T) :
    ∃ t ≤ L, ex2_NonSeq (conf t) := by
  by_contra h
  push Not at h
  have hR := run_mem_of_closed ex2_R ex2_NonSeq ex2_closed hrun (by rw [h0]; decide) L le_rfl h
  rw [hL] at hR
  revert hR; decide

end MX
