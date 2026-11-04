/-
The witness framework: plans as certificates, and NP membership.

The question for STRIPS-1-1 is whether plan existence has *small witnesses*: either

* **short plans** -- every solvable task has a plan of length bounded by a polynomial in
  the number of variables, or
* at least **small certificates** -- every solvable task has a polynomial-size object that
  a polynomial-time checker accepts, which is exactly membership in NP.

This file fixes both notions and proves the trivial implication: a polynomial bound on
plan length gives polynomial-size certificates (the plan itself is the certificate), with
an explicit verifier whose work is counted.

The verifier is a straight-line simulation of the plan with unit cost for each simulated
action and for each goal literal inspected; `verify_cost_le` bounds its work by
`(|plan| + 1) * (2n + 2)`.  This is the standard "guess and check" step: the checker runs
in time linear in the plan.
-/
import Strips11.TG

namespace Strips11

namespace Witness

/-! ### Polynomial bounds -/

/-- `f` is bounded by a polynomial with natural coefficients. -/
def IsPoly (f : ℕ → ℕ) : Prop := ∃ C k : ℕ, ∀ m : ℕ, f m ≤ C * (m + 1) ^ k

theorem IsPoly.const (C : ℕ) : IsPoly (fun _ => C) := ⟨C, 0, by intro m; simp⟩

theorem IsPoly.add {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (f + g) := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, k₁ + k₂, fun m => ?_⟩
  have hk₁ : (m + 1) ^ k₁ ≤ (m + 1) ^ (k₁ + k₂) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hk₂ : (m + 1) ^ k₂ ≤ (m + 1) ^ (k₁ + k₂) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc f m + g m ≤ C₁ * (m + 1) ^ k₁ + C₂ * (m + 1) ^ k₂ := Nat.add_le_add (h₁ m) (h₂ m)
    _ ≤ C₁ * (m + 1) ^ (k₁ + k₂) + C₂ * (m + 1) ^ (k₁ + k₂) := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hk₁) (Nat.mul_le_mul_left _ hk₂)
    _ = (C₁ + C₂) * (m + 1) ^ (k₁ + k₂) := by ring

theorem IsPoly.mul_linear {f : ℕ → ℕ} (hf : IsPoly f) :
    IsPoly (fun m => (f m + 1) * (2 * m + 2) + 1) := by
  obtain ⟨C, k, hC⟩ := hf
  refine ⟨2 * C + 3, k + 1, fun m => ?_⟩
  have hm : 1 ≤ m + 1 := by omega
  have h1 : f m ≤ C * (m + 1) ^ k := hC m
  have hk : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ hm
  have h2 : f m + 1 ≤ (C + 1) * (m + 1) ^ k := by
    have h3 : (C + 1) * (m + 1) ^ k = C * (m + 1) ^ k + (m + 1) ^ k := by ring
    rw [h3]
    exact Nat.add_le_add h1 hk
  have h3 : (2 * m + 2) ≤ 2 * (m + 1) := by omega
  have h4 : ((C + 1) * (m + 1) ^ k) * (2 * m + 2) ≤
      ((C + 1) * (m + 1) ^ k) * (2 * (m + 1)) :=
    Nat.mul_le_mul_left _ h3
  have h5 : ((C + 1) * (m + 1) ^ k) * (2 * (m + 1)) = (2 * (C + 1)) * (m + 1) ^ (k + 1) := by
    rw [Nat.pow_succ]; ring
  have h6 : (2 * C + 3) * (m + 1) ^ (k + 1) = (2 * (C + 1)) * (m + 1) ^ (k + 1) + (m + 1) ^ (k + 1) := by
    ring
  have h7 : 1 ≤ (m + 1) ^ (k + 1) := Nat.one_le_pow _ _ hm
  calc (f m + 1) * (2 * m + 2) + 1 ≤ ((C + 1) * (m + 1) ^ k) * (2 * m + 2) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) 1
    _ ≤ ((C + 1) * (m + 1) ^ k) * (2 * (m + 1)) + 1 := Nat.add_le_add_right h4 1
    _ = (2 * (C + 1)) * (m + 1) ^ (k + 1) + 1 := by rw [h5]
    _ ≤ (2 * (C + 1)) * (m + 1) ^ (k + 1) + (m + 1) ^ (k + 1) :=
        Nat.add_le_add_left h7 _
    _ = (2 * C + 3) * (m + 1) ^ (k + 1) := h6.symm

/-- **The plan-length hypothesis.**  Some polynomial bounds the length of a shortest plan
of every solvable task on `n` variables.  This is the "small solution hypothesis" of
Edelkamp et al. for STRIPS-1-1; it is open. -/
def PolyPlans : Prop :=
  ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ p n

/-- **Theorem A transfer.**  The plan-length hypothesis is equivalent to the same statement
for token-game runs (the reformulation on which the combinatorics is done). -/
theorem polyPlans_iff_polyRuns :
    PolyPlans ↔
      ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
        ∃ (π : List (Action (Fin n))) (P₀ Pf : Cfg (Fin n)),
          P₀.agrees T.init ∧ TGRun T P₀ π Pf ∧ IsGoal T Pf ∧ π.length ≤ p n := by
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, fun n T hT => ?_⟩
    obtain ⟨π, hπ, hlen⟩ := h n T hT
    obtain ⟨hv, hgoal⟩ := hπ
    obtain ⟨π', P₀, hag, hrun, hlen'⟩ := exists_tgRun_of_solves ⟨hv, hgoal⟩
    exact ⟨π', P₀, goalCfg T, hag, hrun, isGoal_goalCfg T (Task.goal_consistent hgoal),
      le_trans hlen' hlen⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, fun n T hT => ?_⟩
    obtain ⟨π, P₀, Pf, hag, hrun, hgoal, hlen⟩ := h n T hT
    exact ⟨π, solves_of_tgRun hag hrun hgoal, hlen⟩

/-! ### The verifier -/

/-- Literals of an `n`-variable task number at most `2n`. -/
theorem goal_card_le (n : ℕ) (T : Task (Fin n)) : T.goal.card ≤ 2 * n := by
  have hcard : Fintype.card (Lit (Fin n)) = 2 * n := by
    have e : Lit (Fin n) ≃ Fin n × Bool :=
      { toFun := fun l => (l.var, l.val)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun l => by cases l; rfl
        right_inv := fun p => by cases p; rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  calc T.goal.card ≤ Fintype.card (Lit (Fin n)) := Finset.card_le_univ T.goal
    _ = 2 * n := hcard

/-- Simulate the plan from `s`, returning whether the goal is met and the number of
elementary steps used (one per action simulated, one per goal literal inspected). -/
def verifyFrom (n : ℕ) (T : Task (Fin n)) (s : State (Fin n)) :
    List (Action (Fin n)) → Bool × ℕ
  | [] => (decide (∀ l ∈ T.goal, s.Sat l), T.goal.card + 1)
  | a :: t =>
      if a ∈ T.acts ∧ s.Sat a.pre then
        ((verifyFrom n T (step s a) t).1, (verifyFrom n T (step s a) t).2 + 1)
      else (false, 1)

/-- The verifier for a plan of a task on `n` variables. -/
def verify (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) : Bool × ℕ :=
  verifyFrom n T T.init π

/-- **Correctness of the verifier.**  It accepts exactly the plans. -/
theorem verifyFrom_spec (n : ℕ) (T : Task (Fin n)) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      (verifyFrom n T s π).1 = true ↔ T.Valid s π ∧ ∀ l ∈ T.goal, (run s π).Sat l := by
  intro π
  induction π with
  | nil =>
      intro s
      simp only [verifyFrom]
      exact ⟨fun h => ⟨trivial, fun l hl => of_decide_eq_true h l hl⟩, fun h => decide_eq_true h.2⟩
  | cons a t ih =>
      intro s
      simp only [verifyFrom]
      by_cases h : a ∈ T.acts ∧ s.Sat a.pre
      · rw [if_pos h]
        rw [show T.Valid s (a :: t) ↔ a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t from Iff.rfl]
        rw [ih (step s a)]
        exact ⟨fun ⟨hv, hg⟩ => ⟨⟨h.1, h.2, hv⟩, hg⟩, fun ⟨⟨_, _, hv⟩, hg⟩ => ⟨hv, hg⟩⟩
      · rw [if_neg h]
        rw [show T.Valid s (a :: t) ↔ a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t from Iff.rfl]
        exact ⟨fun hf => absurd hf (by simp), fun ⟨⟨ha, hp, _⟩, _⟩ => absurd ⟨ha, hp⟩ h⟩

/-- **Correctness of the verifier.** -/
theorem verify_spec (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) :
    (verify n T π).1 = true ↔ T.Solves π :=
  verifyFrom_spec n T π T.init

/-- **The verifier runs in linear time.** -/
theorem verifyFrom_cost (n : ℕ) (T : Task (Fin n)) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      (verifyFrom n T s π).2 ≤ (π.length + 1) * (2 * n + 2) := by
  intro π
  induction π with
  | nil =>
      intro s
      simp only [verifyFrom, List.length_nil]
      have h := goal_card_le n T
      omega
  | cons a t ih =>
      intro s
      simp only [verifyFrom, List.length_cons]
      have hpos : 1 ≤ 2 * n + 2 := by omega
      by_cases h : a ∈ T.acts ∧ s.Sat a.pre
      · rw [if_pos h]
        have h1 := ih (step s a)
        have h2 : (t.length + 1) * (2 * n + 2) + 1 ≤ ((t.length + 1) + 1) * (2 * n + 2) := by
          have : ((t.length + 1) + 1) * (2 * n + 2)
              = (t.length + 1) * (2 * n + 2) + (2 * n + 2) := by ring
          omega
        omega
      · rw [if_neg h]
        have : 1 ≤ ((t.length + 1) + 1) * (2 * n + 2) := by
          have h2 : 1 ≤ (t.length + 1) + 1 := by omega
          have h3 := Nat.mul_le_mul h2 hpos
          simpa using h3
        exact this

/-- **The verifier runs in linear time.** -/
theorem verify_cost (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) :
    (verify n T π).2 ≤ (π.length + 1) * (2 * n + 2) :=
  verifyFrom_cost n T π T.init

/-! ### NP membership -/

/-- A decision problem on `n`-variable tasks is in NP if there is a polynomial `q` such that
every yes-instance has a certificate of size at most `q n` that the verifier accepts within
`q n` steps. -/
def InNP (L : (n : ℕ) → Set (Task (Fin n))) : Prop :=
  ∃ q : ℕ → ℕ, IsPoly q ∧ ∀ (n : ℕ) (T : Task (Fin n)),
    T ∈ L n ↔ ∃ π : List (Action (Fin n)),
      π.length ≤ q n ∧ (verify n T π).2 ≤ q n ∧ (verify n T π).1 = true

/-- **The small-solution hypothesis implies NP membership.**  If some polynomial bounds the
shortest plan length, the plan itself is a polynomial-size certificate and the verifier
accepts it in polynomial time. -/
theorem inNP_of_polyPlans (h : PolyPlans) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) := by
  obtain ⟨p, hp, hbound⟩ := h
  refine ⟨fun m => (p m + 1) * (2 * m + 2) + 1, IsPoly.mul_linear hp, fun n T => ?_⟩
  constructor
  · intro hT
    obtain ⟨π, hπ, hlen⟩ := hbound n T hT
    have hcost : (verify n T π).2 ≤ (p n + 1) * (2 * n + 2) + 1 := by
      have h1 := verify_cost n T π
      have h2 : (π.length + 1) * (2 * n + 2) ≤ (p n + 1) * (2 * n + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hplan : π.length ≤ (p n + 1) * (2 * n + 2) + 1 := by
      have : π.length ≤ p n := hlen
      have : p n ≤ (p n + 1) * (2 * n + 2) + 1 := by
        have h0 : (1 : ℕ) ≤ (2 * n + 2) := by omega
        calc p n ≤ (p n + 1) * 1 := by omega
          _ ≤ (p n + 1) * (2 * n + 2) := Nat.mul_le_mul_left _ h0
          _ ≤ (p n + 1) * (2 * n + 2) + 1 := Nat.le_succ _
      omega
    exact ⟨π, hplan, hcost, (verify_spec n T π).2 hπ⟩
  · rintro ⟨π, _, _, hok⟩
    exact ⟨π, (verify_spec n T π).1 hok⟩

/-! ### What remains

The converse -- that plan existence is *not* in NP -- would need a super-polynomial lower
bound on certificates (or PSPACE-hardness).  Neither `PolyPlans` nor its negation is
proved here: the statements below record the two open possibilities, so that a future
proof can be dropped into the development. -/

/-- The open core, in the language of the notes: some shortest token-game run of every
solvable task is polynomial. -/
def ShortRuns : Prop :=
  ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)) (P₀ Pf : Cfg (Fin n))
      (π : List (Action (Fin n))),
    P₀.agrees T.init → TGRun T P₀ π Pf → IsGoal T Pf →
    ∃ (π' : List (Action (Fin n))) (P₀' Pf' : Cfg (Fin n)),
      P₀'.agrees T.init ∧ TGRun T P₀' π' Pf' ∧ IsGoal T Pf' ∧ π'.length ≤ p n

end Witness

end Strips11
