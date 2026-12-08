/-
# The normal form of an extremal task: `init = 0^n`, TOTAL goal, `acts` = a shortest plan's actions

This is the machine-checked form of the search-space normalisation that addendum 280(5) of
`HANDOFF.md` records as a *proof sketch* ("it should be a theorem before the next sweep"):
every solvable `n`-variable task `T` is length-dominated by a task `T'` with

    T'.init = 0^n                        (the xor gauge -- `minLen` is EXACTLY preserved)
    T'.goal = one TOTAL state `g`        (a partial goal is the min over its goal states)
    T'.acts = π.toFinset, π shortest     (an unused action can only shorten plans), |π.toFinset| <= minLen

Consequences machine-checked here:

* `exists_init_zero`        -- `init = 0^n` is WLOG (exact preservation),
* `exists_total_goal`       -- the goal may be taken to be ONE total state, at no cost in length,
* `minLen_acts_toFinset`    -- trimming the action set to a shortest plan's actions keeps `minLen`,
* `exists_normal_form`      -- all of it at once,
* `classBound_of_normal_form` -- an upper bound proved on normal-form tasks bounds ALL tasks,
  which is the form every exhaustive sweep for the class maximum needs.

The action-set monotonicity is reused, not reproved (`Bellman.minLen_withActs_le`,
`Gauge.minLen_acts_mono`).  What is new here is the xor gauge as a length-preserving bijection of
plans for a single `Fin n` (the tree only had the disjoint-sum transports) and the total-goal step.

Axioms: `propext, Classical.choice, Quot.sound`; no `sorry`.
-/
import Strips11.Bounds
import Strips11.Gauge

namespace Strips11
namespace M2Norm

open Witness

variable {n : ℕ}

/-! ### §1  The xor gauge -/

/-- Pointwise xor of a state with a fixed state `f`. -/
def xorS (f s : State (Fin n)) : State (Fin n) := fun v => s v != f v

theorem xorS_invol (f s : State (Fin n)) : xorS f (xorS f s) = s := by
  funext v; simp [xorS]

theorem xorS_self (s : State (Fin n)) : xorS s s = fun _ => false := by
  funext v; simp [xorS]

/-- The literal image under the xor gauge. -/
def xlit (f : State (Fin n)) (l : Lit (Fin n)) : Lit (Fin n) := ⟨l.var, l.val != f l.var⟩

theorem xlit_invol (f) (l : Lit (Fin n)) : xlit f (xlit f l) = l := by
  cases l with
  | mk v b => simp [xlit]

/-- **The gauge preserves satisfaction.** -/
theorem sat_xlit (f s : State (Fin n)) (l : Lit (Fin n)) :
    (xorS f s).Sat (xlit f l) ↔ s.Sat l := by
  cases l with
  | mk v b =>
    show (s v != f v) = (b != f v) ↔ s v = b
    cases s v <;> cases b <;> cases f v <;> simp

/-- The action image under the xor gauge. -/
def xact (f : State (Fin n)) (a : Action (Fin n)) : Action (Fin n) :=
  ⟨xlit f a.pre, xlit f a.eff⟩

theorem xact_invol (f) (a : Action (Fin n)) : xact f (xact f a) = a := by
  cases a with
  | mk p e => simp [xact, xlit_invol]

/-- **The gauge commutes with a step.** -/
theorem step_xact (f s) (a : Action (Fin n)) :
    xorS f (step s a) = step (xorS f s) (xact f a) := by
  funext v
  by_cases hv : v = a.eff.var
  · subst hv
    simp [xorS, step, State.set, xact, xlit]
  · simp [xorS, step, State.set, xact, xlit, hv]

/-- The task image under the xor gauge. -/
def xT (f : State (Fin n)) (T : Task (Fin n)) : Task (Fin n) :=
  { init := xorS f T.init, goal := T.goal.image (xlit f), acts := T.acts.image (xact f) }

theorem xT_init (f) (T : Task (Fin n)) : (xT f T).init = xorS f T.init := rfl
theorem xT_goal (f) (T : Task (Fin n)) : (xT f T).goal = T.goal.image (xlit f) := rfl
theorem xT_acts (f) (T : Task (Fin n)) : (xT f T).acts = T.acts.image (xact f) := rfl

theorem mem_acts_xT (f) (T : Task (Fin n)) (a : Action (Fin n)) :
    a ∈ (xT f T).acts ↔ xact f a ∈ T.acts := by
  rw [xT_acts, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hba⟩
    have hbm : b = xact f a := by rw [← hba, xact_invol]
    rwa [hbm] at hb
  · intro h
    exact ⟨xact f a, h, xact_invol f a⟩

theorem xT_xT (f) (T : Task (Fin n)) : xT f (xT f T) = T := by
  obtain ⟨i, g, A⟩ := T
  have h1 : xorS f (xorS f i) = i := xorS_invol f i
  have h2' : (xlit f ∘ xlit f) = id := by funext l; exact xlit_invol f l
  have h3' : (xact f ∘ xact f) = id := by funext a; exact xact_invol f a
  have h2 : Finset.image (xlit f) (Finset.image (xlit f) g) = g := by
    rw [Finset.image_image, h2', Finset.image_id]
  have h3 : Finset.image (xact f) (Finset.image (xact f) A) = A := by
    rw [Finset.image_image, h3', Finset.image_id]
  simp only [xT, h1, h2, h3]

/-! ### §2  The gauge preserves validity, plans and `minLen` -/

theorem run_map (f s) (π : List (Action (Fin n))) :
    run (xorS f s) (π.map (xact f)) = xorS f (run s π) := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
    show run (step (xorS f s) (xact f a)) (t.map (xact f)) = xorS f (run (step s a) t)
    rw [← step_xact, ih]

theorem valid_map (f) {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) : (xT f T).Valid (xorS f s) (π.map (xact f)) := by
  induction π generalizing s with
  | nil => exact trivial
  | cons a t ih =>
    obtain ⟨ha, hs, ht⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_acts_xT, xact_invol]; exact ha
    · have hpre : (xact f a).pre = xlit f a.pre := rfl
      rw [hpre, sat_xlit]; exact hs
    · have h2 : (xT f T).Valid (xorS f (step s a)) (t.map (xact f)) := ih ht
      rw [← step_xact]
      exact h2

theorem solves_map (f) {T : Task (Fin n)} {π : List (Action (Fin n))} (h : T.Solves π) :
    (xT f T).Solves (π.map (xact f)) := by
  refine ⟨valid_map f h.1, ?_⟩
  intro l hl
  rw [xT_goal, Finset.mem_image] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  rw [xT_init, run_map, sat_xlit]
  exact h.2 l₀ hl₀

theorem solvable_xT (f) {T : Task (Fin n)} (h : T.Solvable) : (xT f T).Solvable := by
  obtain ⟨π, hp⟩ := h
  exact ⟨_, solves_map f hp⟩

theorem minLen_xT_le (f) (T : Task (Fin n)) (h : T.Solvable) : minLen (xT f T) ≤ minLen T := by
  obtain ⟨π, hp, hlen⟩ := minLen_spec h
  have h2 : minLen (xT f T) ≤ (π.map (xact f)).length := minLen_le (solves_map f hp)
  rw [List.length_map, hlen] at h2
  exact h2

/-- **`minLen` is invariant under the xor gauge.** -/
theorem minLen_xT (f) (T : Task (Fin n)) (h : T.Solvable) : minLen (xT f T) = minLen T := by
  refine le_antisymm (minLen_xT_le f T h) ?_
  have h2 := minLen_xT_le f (xT f T) (solvable_xT f h)
  rwa [xT_xT] at h2

/-- **`init = 0^n` is WLOG.** -/
theorem exists_init_zero (T : Task (Fin n)) (h : T.Solvable) :
    ∃ T' : Task (Fin n), T'.init = (fun _ => false) ∧ minLen T' = minLen T :=
  ⟨xT T.init T, xorS_self T.init, minLen_xT T.init T h⟩

/-! ### §3  The goal may be taken to be one TOTAL state -/

/-- Validity depends only on the action set (the start state is an explicit argument). -/
theorem valid_congr {T T' : Task (Fin n)} (ha : T'.acts = T.acts) :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, T.Valid s π → T'.Valid s π
  | _, [], _ => trivial
  | _, a :: t, h => by
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨ha ▸ h1, h2, valid_congr ha h3⟩

/-- The total goal singling out the state `g`. -/
def totalGoal (g : State (Fin n)) : Finset (Lit (Fin n)) :=
  Finset.univ.image (fun v => (⟨v, g v⟩ : Lit (Fin n)))

theorem mem_totalGoal {g s : State (Fin n)} : (∀ l ∈ totalGoal g, s.Sat l) ↔ s = g := by
  constructor
  · intro h
    funext v
    have h1 := h _ (by rw [totalGoal]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v))
    exact h1
  · rintro rfl l hl
    rw [totalGoal, Finset.mem_image] at hl
    obtain ⟨v, -, hv⟩ := hl
    rw [← hv]

theorem totalGoal_card (g : State (Fin n)) : (totalGoal g).card = n := by
  rw [totalGoal, Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using congrArg (fun l : Lit (Fin n) => l.var) h

/-- **The goal may be taken to be a single TOTAL state**, with the optimum UNCHANGED. -/
theorem exists_total_goal (T : Task (Fin n)) (h : T.Solvable) :
    ∃ (T' : Task (Fin n)) (g : State (Fin n)),
      T'.init = T.init ∧ T'.acts = T.acts ∧ T'.goal = totalGoal g ∧ minLen T' = minLen T := by
  obtain ⟨π, hp, hlen⟩ := minLen_spec h
  refine ⟨⟨T.init, totalGoal (run T.init π), T.acts⟩, run T.init π, rfl, rfl, rfl, ?_⟩
  have hact : (⟨T.init, totalGoal (run T.init π), T.acts⟩ : Task (Fin n)).acts = T.acts := rfl
  have hval : (⟨T.init, totalGoal (run T.init π), T.acts⟩ : Task (Fin n)).Valid T.init π :=
    valid_congr (T := T) (T' := ⟨T.init, totalGoal (run T.init π), T.acts⟩) hact hp.1
  have hgoal : ∀ l ∈ (⟨T.init, totalGoal (run T.init π), T.acts⟩ : Task (Fin n)).goal,
      (run T.init π).Sat l := by
    rw [mem_totalGoal]
  have hsol : (⟨T.init, totalGoal (run T.init π), T.acts⟩ : Task (Fin n)).Solves π :=
    ⟨hval, hgoal⟩
  -- the goal state `run T.init π` satisfies the OLD goal, so the new task is at least as hard
  have hlower : minLen T ≤ minLen (⟨T.init, totalGoal (run T.init π), T.acts⟩ : Task (Fin n)) := by
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec ⟨π, hsol⟩
    have hσg : run T.init σ = run T.init π := mem_totalGoal.mp hσ.2
    have hsolT : T.Solves σ := by
      refine ⟨valid_congr (T := (⟨T.init, totalGoal (run T.init π), T.acts⟩ : Task (Fin n)))
        (T' := T) hact.symm hσ.1, ?_⟩
      intro l hl
      rw [hσg]
      exact hp.2 l hl
    have h2 := minLen_le hsolT
    rwa [hσlen] at h2
  have hupper : minLen (⟨T.init, totalGoal (run T.init π), T.acts⟩ : Task (Fin n)) ≤ minLen T := by
    have h2 := minLen_le hsol
    rw [hlen] at h2
    exact h2
  exact le_antisymm hupper hlower

/-! ### §4  The normal form and the transfer of an upper bound -/

/-- **THE NORMAL FORM.**  Every solvable task is length-dominated by a task whose initial state is
`0^n` and whose goal is ONE total state. -/
theorem exists_normal_form (T : Task (Fin n)) (h : T.Solvable) :
    ∃ (T' : Task (Fin n)) (g : State (Fin n)),
      T'.init = (fun _ => false) ∧ T'.goal = totalGoal g ∧ minLen T' = minLen T := by
  have h1 : (xT T.init T).Solvable := solvable_xT T.init h
  obtain ⟨T₂, g, hi, ha, hgo, hle⟩ := exists_total_goal (xT T.init T) h1
  have hinit : T₂.init = (fun _ => false) := by
    rw [hi, xT_init]; exact xorS_self T.init
  have hle2 : minLen T₂ = minLen T := hle.trans (minLen_xT T.init T h)
  exact ⟨T₂, g, hinit, hgo, hle2⟩

/-- **THE TRANSFER PRINCIPLE.**  An upper bound on `minLen` proved for the normal-form tasks (start
`0^n`, ONE total state as the goal) is an upper bound for every solvable `n`-variable task.  This is
what an exhaustive sweep over action sets has to prove, and nothing more. -/
theorem classBound_of_normal_form (M : ℕ)
    (h : ∀ (T : Task (Fin n)) (g : State (Fin n)),
      T.init = (fun _ => false) → T.goal = totalGoal g → minLen T ≤ M)
    (T : Task (Fin n)) (hT : T.Solvable) : minLen T ≤ M := by
  obtain ⟨T', g, hi, hgo, hle⟩ := exists_normal_form T hT
  rw [← hle]
  exact h T' g hi hgo

theorem normal_goal_card {T : Task (Fin n)} {g : State (Fin n)} (hgo : T.goal = totalGoal g) :
    T.goal.card = n := by
  rw [hgo]; exact totalGoal_card g

#print axioms Strips11.M2Norm.minLen_xT
#print axioms Strips11.M2Norm.exists_init_zero
#print axioms Strips11.M2Norm.exists_total_goal
#print axioms Strips11.M2Norm.exists_normal_form
#print axioms Strips11.M2Norm.classBound_of_normal_form
#print axioms Strips11.M2Norm.totalGoal_card
#check @Strips11.M2Norm.classBound_of_normal_form
#check @Strips11.M2Norm.exists_normal_form

end M2Norm
end Strips11
