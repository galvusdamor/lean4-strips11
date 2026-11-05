/-
The Φ-calculus, and the repair reduction (Job 1, form (c) of the statement).

`Φ T s` is the number of goal literals that the *total* state `s` gets wrong; for a consistent
goal it is the number of wrong goal variables.  This file proves, with no `sorry`:

**The Φ-calculus** (HANDOFF §48 addendum 21, previously paper only):

* `phi_step_le_succ` / `phi_le_step_succ`: one step changes `Φ` by at most one
  (`sat_step_of_ne`: only the effect's variable can change value, and a consistent goal has at
  most one literal on it);
* `phi_identity`: every action list of length `l` whose result satisfies the goal satisfies

      l = Φ(s) + 2 · breaks + neutral,

  i.e. `fixes_eq`: `fixes = Φ(s) + breaks` — only *breaks* (steps that spoil a correct goal
  literal) can be many, and every plan is at least `Φ(s)` steps long (`phi_le_length`);
* `phi_le_minLen`: consequently `Φ(init) ≤ L(T)` for every solvable task.

**The repair reduction** (form (c) of the problem statement):

    RepairBound T M :  from every state reachable from the initial state that has a wrong goal
                       literal, some applicable action list of length ≤ M reaches a state with
                       strictly fewer wrong goal literals.

`exists_solve_of_repair` builds a solving plan of length `≤ Φ(init) · M` by iterating repairs
(induction on `Φ`), and `polyPlans_of_repairBound` / `inNP_of_repairBound` conclude

    (∃ C, ∀ solvable T, M ≤ C·n)  →  PolyPlans  →  InNP.

`RepairBound T M` is the machine-checkable form of `M = max over live Φ ≥ 1 states of the
live-to-live repair length` in Job 1(c): "live" = reachable from `init`, and the repairs here may
pass through *any* state, which makes the hypothesis weaker (hence the theorem stronger) than the
live-to-live version.  What is *not* proved here — the open part — is `M = O(n)`; this file is the
missing machine-checked bridge from that bound to NP membership, mirroring `Residual.lean`'s
bridge for the deletion increment `GR C`.
-/
import Strips11.Residual

namespace Strips11

namespace Witness

variable {n : ℕ}

/-! ### The number of wrong goal literals -/

/-- `Φ`: the number of goal literals the state gets wrong. -/
def phi (T : Task (Fin n)) (s : State (Fin n)) : ℕ :=
  (T.goal.filter (fun l => ¬ s.Sat l)).card

/-- The goal is consistent: at most one literal per variable. -/
def Cons (T : Task (Fin n)) : Prop := ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l'

theorem mem_wrong {T : Task (Fin n)} {s : State (Fin n)} {l : Lit (Fin n)} :
    l ∈ T.goal.filter (fun l => ¬ s.Sat l) ↔ l ∈ T.goal ∧ ¬ s.Sat l :=
  Finset.mem_filter

theorem phi_eq_zero_iff (T : Task (Fin n)) (s : State (Fin n)) :
    phi T s = 0 ↔ ∀ l ∈ T.goal, s.Sat l := by
  constructor
  · intro h l hl
    by_contra hbad
    have hmem : l ∈ T.goal.filter (fun l => ¬ s.Sat l) := mem_wrong.2 ⟨hl, hbad⟩
    have hpos : 0 < (T.goal.filter (fun l => ¬ s.Sat l)).card := Finset.card_pos.2 ⟨l, hmem⟩
    unfold phi at h
    omega
  · intro h
    have hemp : T.goal.filter (fun l => ¬ s.Sat l) = ∅ := by
      apply Finset.filter_false_of_mem
      intro l hl
      exact fun hc => hc (h l hl)
    unfold phi
    rw [hemp]
    simp

theorem phi_eq_zero_of_sat (T : Task (Fin n)) (s : State (Fin n))
    (h : ∀ l ∈ T.goal, s.Sat l) : phi T s = 0 :=
  (phi_eq_zero_iff T s).2 h

theorem sat_of_phi_eq_zero (T : Task (Fin n)) (s : State (Fin n)) (h : phi T s = 0) :
    ∀ l ∈ T.goal, s.Sat l :=
  (phi_eq_zero_iff T s).1 h

theorem phi_le_goal_card (T : Task (Fin n)) (s : State (Fin n)) : phi T s ≤ T.goal.card :=
  Finset.card_filter_le _ _

/-! ### One step changes `Φ` by at most one -/

theorem sat_step_of_ne (s : State (Fin n)) (a : Action (Fin n)) {l : Lit (Fin n)}
    (h : l.var ≠ a.eff.var) : (step s a).Sat l ↔ s.Sat l := by
  rw [step, State.Sat, State.Sat, State.set_other s a.eff h]

/-- At most one goal literal sits on any variable of a consistent goal. -/
theorem card_filter_var_le_one (T : Task (Fin n)) (hcons : Cons T) (v : Fin n) :
    (T.goal.filter (fun l => l.var = v)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro l hl l' hl'
  simp only [Finset.mem_filter] at hl hl'
  exact hcons l hl.1 l' hl'.1 (hl.2.trans hl'.2.symm)

theorem phi_step_le_succ (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n))
    (hcons : Cons T) : phi T (step s a) ≤ phi T s + 1 := by
  have hA := card_filter_var_le_one T hcons a.eff.var
  have hsub : T.goal.filter (fun l => ¬ (step s a).Sat l) ⊆
      T.goal.filter (fun l => ¬ s.Sat l) ∪ T.goal.filter (fun l => l.var = a.eff.var) := by
    intro l hl
    rw [mem_wrong] at hl
    rw [Finset.mem_union, mem_wrong, Finset.mem_filter]
    by_cases h : l.var = a.eff.var
    · exact Or.inr ⟨hl.1, h⟩
    · exact Or.inl ⟨hl.1, fun hc => hl.2 ((sat_step_of_ne s a h).2 hc)⟩
  have h1 : phi T (step s a) ≤
      (T.goal.filter (fun l => ¬ s.Sat l) ∪
        T.goal.filter (fun l => l.var = a.eff.var)).card := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (T.goal.filter (fun l => ¬ s.Sat l))
    (T.goal.filter (fun l => l.var = a.eff.var))
  unfold phi at *
  omega

theorem phi_le_step_succ (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n))
    (hcons : Cons T) : phi T s ≤ phi T (step s a) + 1 := by
  have hA := card_filter_var_le_one T hcons a.eff.var
  have hsub : T.goal.filter (fun l => ¬ s.Sat l) ⊆
      T.goal.filter (fun l => ¬ (step s a).Sat l) ∪ T.goal.filter (fun l => l.var = a.eff.var) := by
    intro l hl
    rw [mem_wrong] at hl
    rw [Finset.mem_union, mem_wrong, Finset.mem_filter]
    by_cases h : l.var = a.eff.var
    · exact Or.inr ⟨hl.1, h⟩
    · exact Or.inl ⟨hl.1, fun hc => hl.2 ((sat_step_of_ne s a h).1 hc)⟩
  have h1 : phi T s ≤
      (T.goal.filter (fun l => ¬ (step s a).Sat l) ∪
        T.goal.filter (fun l => l.var = a.eff.var)).card := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (T.goal.filter (fun l => ¬ (step s a).Sat l))
    (T.goal.filter (fun l => l.var = a.eff.var))
  unfold phi at *
  omega

/-! ### Counting fixes, breaks and neutral steps -/

/-- One step that decreases `Φ` (fixes a goal literal). -/
def decr (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n)) : ℕ :=
  if phi T (step s a) < phi T s then 1 else 0

/-- One step that increases `Φ` (breaks a goal literal). -/
def incr (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n)) : ℕ :=
  if phi T s < phi T (step s a) then 1 else 0

/-- One step that leaves `Φ` unchanged. -/
def same (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n)) : ℕ :=
  if phi T (step s a) = phi T s then 1 else 0

theorem decr_add_incr_add_same (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n)) :
    decr T s a + incr T s a + same T s a = 1 := by
  unfold decr incr same
  split <;> split <;> split <;> omega

/-- The exact balance of one step: `Φ(s) + increases = Φ(step) + decreases`. -/
theorem phi_step_balance (T : Task (Fin n)) (s : State (Fin n)) (a : Action (Fin n))
    (hcons : Cons T) :
    phi T s + incr T s a = phi T (step s a) + decr T s a := by
  have hle := phi_le_step_succ T s a hcons
  have hge := phi_step_le_succ T s a hcons
  unfold decr incr
  split <;> split <;> omega

/-- Counts along an action list: (fixes, breaks, neutral). -/
def phiCounts (T : Task (Fin n)) : State (Fin n) → List (Action (Fin n)) → ℕ × ℕ × ℕ
  | _, [] => (0, 0, 0)
  | s, a :: t =>
      let r := phiCounts T (step s a) t
      (r.1 + decr T s a, r.2.1 + incr T s a, r.2.2 + same T s a)

theorem phiCounts_sum (T : Task (Fin n)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))),
      (phiCounts T s π).1 + (phiCounts T s π).2.1 + (phiCounts T s π).2.2 = π.length := by
  intro s π
  induction π generalizing s with
  | nil => simp [phiCounts]
  | cons a t ih =>
      simp only [phiCounts, List.length_cons]
      have h := decr_add_incr_add_same T s a
      have h2 := ih (step s a)
      omega

theorem phiCounts_balance (T : Task (Fin n)) (hcons : Cons T) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))),
      phi T s + (phiCounts T s π).2.1 = phi T (run s π) + (phiCounts T s π).1 := by
  intro s π
  induction π generalizing s with
  | nil => simp [phiCounts, run]
  | cons a t ih =>
      simp only [phiCounts, run]
      have hstep := phi_step_balance T s a hcons
      have hih := ih (step s a)
      omega

/-- **The Φ-identity.**  An action list whose result satisfies the goal has length
`Φ(s) + 2 · breaks + neutral`: every step fixes a goal literal, breaks one, or is neutral, and the
net number of fixes is exactly `Φ(s)`. -/
theorem phi_identity (T : Task (Fin n)) (hcons : Cons T) (s : State (Fin n))
    (π : List (Action (Fin n))) (hgoal : ∀ l ∈ T.goal, (run s π).Sat l) :
    π.length = phi T s + 2 * (phiCounts T s π).2.1 + (phiCounts T s π).2.2 := by
  have hsum := phiCounts_sum T s π
  have hbal := phiCounts_balance T hcons s π
  have hzero : phi T (run s π) = 0 := phi_eq_zero_of_sat T _ hgoal
  omega

/-- The number of fixes equals `Φ(s)` plus the number of breaks. -/
theorem fixes_eq (T : Task (Fin n)) (hcons : Cons T) (s : State (Fin n))
    (π : List (Action (Fin n))) (hgoal : ∀ l ∈ T.goal, (run s π).Sat l) :
    (phiCounts T s π).1 = phi T s + (phiCounts T s π).2.1 := by
  have hbal := phiCounts_balance T hcons s π
  have hzero : phi T (run s π) = 0 := phi_eq_zero_of_sat T _ hgoal
  omega

/-- Every plan that reaches the goal is at least `Φ(s)` steps long. -/
theorem phi_le_length (T : Task (Fin n)) (hcons : Cons T) (s : State (Fin n))
    (π : List (Action (Fin n))) (hgoal : ∀ l ∈ T.goal, (run s π).Sat l) :
    phi T s ≤ π.length := by
  have h := phi_identity T hcons s π hgoal
  omega

/-! ### Composing plans and reachability -/

theorem run_append (s : State (Fin n)) :
    ∀ π σ : List (Action (Fin n)), run s (π ++ σ) = run (run s π) σ := by
  intro π
  induction π generalizing s with
  | nil => intro σ; simp [run]
  | cons a t ih => intro σ; simp only [List.cons_append, run]; exact ih (step s a) σ

theorem valid_append (T : Task (Fin n)) (π σ : List (Action (Fin n))) (s : State (Fin n)) :
    T.Valid s (π ++ σ) ↔ T.Valid s π ∧ T.Valid (run s π) σ := by
  induction π generalizing s with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons a t ih =>
      simp only [List.cons_append, Task.Valid, run]
      rw [ih (step s a)]
      tauto

/-- `s` is reachable from the initial state by applicable actions: "live". -/
def Reach (T : Task (Fin n)) (s : State (Fin n)) : Prop :=
  ∃ π : List (Action (Fin n)), T.Valid T.init π ∧ run T.init π = s

theorem reach_init (T : Task (Fin n)) : Reach T T.init := ⟨[], trivial, rfl⟩

theorem reach_after {T : Task (Fin n)} {s : State (Fin n)} (hs : Reach T s)
    {σ : List (Action (Fin n))} (hσ : T.Valid s σ) : Reach T (run s σ) := by
  obtain ⟨π, hv, rfl⟩ := hs
  exact ⟨π ++ σ, (valid_append T π σ T.init).2 ⟨hv, hσ⟩, run_append T.init π σ⟩

/-! ### The repair reduction -/

/-- **The repair hypothesis** (Job 1(c)): from every reachable state with a wrong goal literal
there is an applicable action list of length at most `M` that strictly lowers `Φ`. -/
def RepairBound (T : Task (Fin n)) (M : ℕ) : Prop :=
  ∀ s : State (Fin n), Reach T s → 0 < phi T s →
    ∃ σ : List (Action (Fin n)), T.Valid s σ ∧ phi T (run s σ) < phi T s ∧ σ.length ≤ M

/-- **Iterating repairs.**  From any reachable state, a plan reaching the goal of length
`≤ Φ(s) · M`. -/
theorem exists_solve_of_repair (T : Task (Fin n)) {M : ℕ}
    (hM : RepairBound T M) :
    ∀ (k : ℕ) (s : State (Fin n)), Reach T s → phi T s ≤ k →
      ∃ π : List (Action (Fin n)), T.Valid s π ∧ (∀ l ∈ T.goal, (run s π).Sat l) ∧
        π.length ≤ phi T s * M := by
  intro k
  induction k with
  | zero =>
      intro s hs hk
      have hz : phi T s = 0 := by omega
      refine ⟨[], trivial, ?_, ?_⟩
      · intro l hl
        simpa [run] using (phi_eq_zero_iff T s).1 hz l hl
      · simp
  | succ k ih =>
      intro s hs hk
      by_cases hz : phi T s = 0
      · refine ⟨[], trivial, ?_, ?_⟩
        · intro l hl
          simpa [run] using (phi_eq_zero_iff T s).1 hz l hl
        · simp
      · obtain ⟨σ, hσ, hdrop, hlen⟩ := hM s hs (by omega)
        obtain ⟨π, hπ, hgoal, hplen⟩ := ih (run s σ) (reach_after hs hσ) (by omega)
        refine ⟨σ ++ π, (valid_append T σ π s).2 ⟨hσ, hπ⟩, ?_, ?_⟩
        · intro l hl
          rw [run_append]
          exact hgoal l hl
        · rw [List.length_append]
          have hkey : phi T (run s σ) + 1 ≤ phi T s := by omega
          calc σ.length + π.length ≤ M + phi T (run s σ) * M := by omega
            _ = (phi T (run s σ) + 1) * M := by ring
            _ ≤ phi T s * M := Nat.mul_le_mul_right M hkey

/-- **Form (c) implies linear repairs**: with repairs of length `≤ M`, a shortest plan of a
solvable task is at most `Φ(init) · M`. -/
theorem minLen_le_of_repair (T : Task (Fin n)) {M : ℕ}
    (hM : RepairBound T M) : minLen T ≤ phi T T.init * M := by
  obtain ⟨π, hπ, hgoal, hlen⟩ := exists_solve_of_repair T hM (phi T T.init) T.init
    (reach_init T) (le_refl _)
  exact le_trans (minLen_le ⟨hπ, hgoal⟩) hlen

theorem repairBound_mono {T : Task (Fin n)} {M M' : ℕ} (h : RepairBound T M) (hle : M ≤ M') :
    RepairBound T M' := by
  intro s hs hpos
  obtain ⟨σ, hσ, hdrop, hlen⟩ := h s hs hpos
  exact ⟨σ, hσ, hdrop, le_trans hlen hle⟩

/-- **The sandwich**: `Φ(init) ≤ L(T) ≤ Φ(init) · M ≤ n · M`. -/
theorem minLen_le_repair_card (T : Task (Fin n)) (hcons : Cons T) {M : ℕ}
    (hM : RepairBound T M) : minLen T ≤ n * M := by
  have h1 : minLen T ≤ phi T T.init * M := minLen_le_of_repair T hM
  have h2 : phi T T.init ≤ T.goal.card := phi_le_goal_card T T.init
  have h3 : T.goal.card ≤ n := goal_card_le_of_consistent T hcons
  calc minLen T ≤ phi T T.init * M := h1
    _ ≤ n * M := Nat.mul_le_mul_right M (le_trans h2 h3)

/-- **Every plan is at least the number of wrong goal literals long.** -/
theorem phi_le_minLen (T : Task (Fin n)) (hcons : Cons T) (hT : T.Solvable) :
    phi T T.init ≤ minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  rw [← hlen]
  exact phi_le_length T hcons T.init π hπ.2

theorem cons_of_solvable {T : Task (Fin n)} (hT : T.Solvable) : Cons T := by
  intro l hl l' hl' hvar
  obtain ⟨σ, hσ⟩ := hT
  have e1 : (run T.init σ) l.var = l.val := hσ.2 l hl
  have e2 : (run T.init σ) l'.var = l'.val := hσ.2 l' hl'
  rw [← hvar] at e2
  rw [e1] at e2
  cases l; cases l'
  simp_all

/-- **Form (c) implies the small-solution hypothesis.**  If repairs are linearly bounded on every
solvable task, every solvable task has a plan of quadratic length. -/
theorem polyPlans_of_repairBound (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ M : ℕ, M ≤ C * n ∧ RepairBound T M) :
    PolyPlans := by
  refine ⟨fun m => C * m * m, ⟨C, 2, fun m => ?_⟩, fun n T hT => ?_⟩
  · have h1 : m * m ≤ (m + 1) ^ 2 := by nlinarith
    calc C * m * m = C * (m * m) := by ring
      _ ≤ C * (m + 1) ^ 2 := Nat.mul_le_mul_left C h1
  · obtain ⟨M, hM, hb⟩ := h n T hT
    have hcons := cons_of_solvable hT
    have hle : minLen T ≤ phi T T.init * M := minLen_le_of_repair T hb
    obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    rw [hlen]
    have hphi : phi T T.init ≤ n := by
      have h1 : phi T T.init ≤ T.goal.card := phi_le_goal_card T T.init
      have h2 : T.goal.card ≤ n := goal_card_le_of_consistent T hcons
      omega
    calc minLen T ≤ phi T T.init * M := hle
      _ ≤ n * (C * n) := Nat.mul_le_mul hphi hM
      _ = C * n * n := by ring

/-- **Form (c) implies NP membership.** -/
theorem inNP_of_repairBound (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ M : ℕ, M ≤ C * n ∧ RepairBound T M) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_repairBound C h)

end Witness

/-! ### A worked instance: `Φ` attained exactly

Two variables, initial state `(0,0)`, goal `x₀ ∧ x₁`, actions `¬x₁ → x₀` and `x₀ → x₁`.  The
shortest plan has length `2 = Φ(0,0)`, so the lower bound `phi_le_minLen` is attained. -/

namespace PhiExample

open Witness

/-- The action `¬x₁ → x₀`. -/
def a0 : Action (Fin 2) := ⟨⟨1, false⟩, ⟨0, true⟩⟩

/-- The action `x₀ → x₁`. -/
def a1 : Action (Fin 2) := ⟨⟨0, true⟩, ⟨1, true⟩⟩

/-- The worked task. -/
def T2 : Task (Fin 2) :=
  { init := fun _ => false
    goal := {⟨0, true⟩, ⟨1, true⟩}
    acts := {a0, a1} }

theorem T2_cons : Cons T2 := by
  intro l hl l' hl' hvar
  simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hl hl'
  rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl <;> simp_all

theorem T2_phi : phi T2 T2.init = 2 := by decide

theorem T2_solves : T2.Solves [a0, a1] := by
  refine ⟨⟨?_, ?_, ?_, ?_, trivial⟩, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · intro l hl
    simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> decide

theorem T2_minLen : minLen T2 = 2 := by
  refine le_antisymm ?_ ?_
  · have h := minLen_le T2_solves
    simpa using h
  · have h := phi_le_minLen T2 T2_cons ⟨[a0, a1], T2_solves⟩
    rw [T2_phi] at h
    exact h

end PhiExample

namespace PhiExample

open Witness

/-! ### A second instance: `Φ` is a strict lower bound

Three variables, initial state `000`, goal `x₀ = 1`, actions `¬x₀ → x₁` and `x₁ → x₀`.  The goal
variable cannot be written directly: the auxiliary variable `x₁` must be set first, so `L = 2`
while `Φ(init) = 1`.  The extra factor of `two` is exactly what the repair iteration pays for. -/

/-- The action `¬x₀ → x₁`. -/
def b0 : Action (Fin 3) := ⟨⟨0, false⟩, ⟨1, true⟩⟩

/-- The action `x₁ → x₀`. -/
def b1 : Action (Fin 3) := ⟨⟨1, true⟩, ⟨0, true⟩⟩

/-- The worked task: one goal literal, but a two-step plan. -/
def T3 : Task (Fin 3) :=
  { init := fun _ => false
    goal := {⟨0, true⟩}
    acts := {b0, b1} }

theorem T3_cons : Cons T3 := by
  intro l hl l' hl' hvar
  simp only [T3, Finset.mem_singleton] at hl hl'
  rw [hl, hl']

theorem T3_phi : phi T3 T3.init = 1 := by decide

theorem T3_solves : T3.Solves [b0, b1] := by
  refine ⟨⟨?_, ?_, ?_, ?_, trivial⟩, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · intro l hl
    simp only [T3, Finset.mem_singleton] at hl
    rw [hl]
    decide

theorem T3_not_init : ¬ T3.init.Sat (⟨0, true⟩ : Lit (Fin 3)) := by decide

theorem T3_no_one : ∀ a ∈ T3.acts,
    ¬ (T3.Valid T3.init [a] ∧ (run T3.init [a]).Sat (⟨0, true⟩ : Lit (Fin 3))) := by
  intro a ha
  simp only [T3, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · intro h
    have hsat : (run T3.init [b0]).Sat (⟨0, true⟩ : Lit (Fin 3)) := h.2
    revert hsat
    decide
  · intro h
    have hpre : T3.init.Sat (⟨1, true⟩ : Lit (Fin 3)) := h.1.2.1
    revert hpre
    decide

/-- No plan of `T3` is shorter than two steps. -/
theorem T3_length_ge_two : ∀ π : List (Action (Fin 3)), T3.Solves π → 2 ≤ π.length := by
  intro π hπ
  cases π with
  | nil =>
    exfalso
    have hsat := hπ.2 (⟨0, true⟩ : Lit (Fin 3)) (by decide)
    exact T3_not_init (by simpa [run] using hsat)
  | cons a t =>
    cases t with
    | nil =>
      exfalso
      have ha : a ∈ T3.acts := hπ.1.1
      have hsat := hπ.2 (⟨0, true⟩ : Lit (Fin 3)) (by decide)
      exact T3_no_one a ha ⟨hπ.1, hsat⟩
    | cons b t => simp

/-- **`Φ(init)` is not attained**: the shortest plan has length 2, the number of wrong goal
literals is 1. -/
theorem T3_minLen : minLen T3 = 2 := by
  have hle : minLen T3 ≤ 2 := minLen_le T3_solves
  obtain ⟨π, hπ, hlen⟩ := minLen_spec ⟨[b0, b1], T3_solves⟩
  have hge : 2 ≤ minLen T3 := by
    rw [← hlen]
    exact T3_length_ge_two π hπ
  omega

end PhiExample

/-! ### Axiom check -/

#print axioms Strips11.Witness.phi_step_le_succ
#print axioms Strips11.Witness.phi_step_balance
#print axioms Strips11.Witness.phi_identity
#print axioms Strips11.Witness.fixes_eq
#print axioms Strips11.Witness.valid_append
#print axioms Strips11.Witness.exists_solve_of_repair
#print axioms Strips11.Witness.minLen_le_of_repair
#print axioms Strips11.Witness.phi_le_minLen
#print axioms Strips11.Witness.polyPlans_of_repairBound
#print axioms Strips11.Witness.inNP_of_repairBound
#print axioms Strips11.Witness.minLen_le_repair_card
#print axioms Strips11.PhiExample.T2_minLen
#print axioms Strips11.PhiExample.T3_minLen

end Strips11
