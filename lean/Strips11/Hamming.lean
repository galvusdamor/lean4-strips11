/-
Corrections and additions for the machine-checked reduction chain (Residual / Dichotomy).

**Part 0 — the residual as formalised is vacuous, and its repair.**
`Witness.GR C` quantifies over *every* solvable task and demands a goal literal to delete.  A task
with empty goal is solvable (the empty plan) and has no goal literal, so `GR C` is **false for every
`C`**, and the machine-checked chain `minLen_le_of_GR → polyPlans_of_GR → inNP_of_GR` rests on an
unsatisfiable hypothesis.  The mathematically intended statement is the same bound restricted to
tasks with non-empty goal (the deletion chain only ever applies it at levels with `|G| ≥ 1`); that is
`GRne` below, and the chain is re-proved for it: `minLen_le_of_GRne`, `polyPlans_of_GRne`,
`inNP_of_GRne`.

**Part 1 — what the constant of the corrected residual must satisfy.**
For a total state `x` and a start `y` agreeing with `x` off one variable `v`, the task with *full*
goal `x` has deletion increment exactly `minLen T` at the literal `(v, x v)` (the reduced task is
solved by the empty plan), i.e. the increment is the distance from `y` to `x`.  Hence the *universal*
increment bound `GRU C` (every goal literal cheap, not just some one) forces every Hamming-1
distance to be at most `C * n` — the constant mechanism of HANDOFF §48 addenda 33/36,
machine-checked.  The existential form is constrained much less: with a one-literal goal the
increment is again the whole `minLen`, so `GRne C` bounds every *unary* distance by `C * n`.

**Part 2 — the spawn-in-order class.**  If a list of actions writes goal literals of distinct
variables, every precondition holds in the initial state, and no action writes the variable of a
precondition of a later action, then the list is a valid plan of length at most `|goal|`; so
`L ≤ |goal| ≤ n` for this class, sharper than the acyclic class's `2n²`.  The class is non-empty and
not contained in the acyclic class (`exTask_spawnCert`, `exTask_solves`, `exTask_not_rankable`: two
opposite actions defeat every rank while a one-step spawn plan exists).

**Part 5 — the supply class** (`applyW`, `PreOk`, `SupplyCert`, `solves_of_supplyCert`,
`exists_plan_le_card_of_supplyCert`): a precondition may be *supplied by an earlier write* instead of
holding in the initial state, which removes the spawning class's "no later precondition is touched"
side condition entirely (the write map supplies what it has written) and reaches tasks with a cyclic
literal digraph (`supTask_solves`, `supTask_not_rankable`).

**Part 3 — the trap dichotomy of `Strips11/Dichotomy.lean` is unsatisfiable too.**
`Dichotomy c₁ c₂` quantifies over *arbitrary* `TrapData` pairs, not over pairs arising from a task, so
the pair `(n+1, n+1)` satisfies neither disjunct and `Dichotomy c₁ c₂` is false for every `c₁, c₂`
(`not_Dichotomy`); `dichotomy_product_bound` therefore also has an unsatisfiable hypothesis.  The
repair `DichotomyOn Realises c₁ c₂` restricts the statement to trap data a task realises, and the
product bound transfers (`dichotomy_product_bound_on`); an instance shows the repaired form is
satisfiable (`dichotomyOn_nonvacuous`).

**Part 4 — sharpness of the two repaired statements.**  The spawn-in-order bound is attained:
`exTask_minLen` shows `minLen exTask = 1 = |goal|` on the non-rankable example.  The repaired residual
is falsifiable but sharp: `not_GRne_zero` shows `GRne 0` fails already at one variable (deleting the
only goal literal leaves the empty goal, `minLen = 0`, while `minLen exTask = 1`).

-/
import Strips11.Acyclic
import Strips11.Dichotomy

namespace Strips11

open Strips11.Witness

namespace Increment

variable {n : ℕ}

/-! ### Part 0: the residual needs a non-empty goal -/

/-- **The corrected residual statement**: at a solvable task with non-empty goal, some goal literal
is cheap to delete.  This is `Witness.GR` with the empty goal excluded. -/
def GRne (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + C * n

/-- **The residual statement as formalised in `Strips11/Residual.lean` is unsatisfiable.**  The task
with empty goal on one variable is solvable and has no goal literal, so `GR C` fails for every `C`;
consequently `polyPlans_of_GR` and `inNP_of_GR` have an unsatisfiable hypothesis. -/
theorem not_GR (C : ℕ) : ¬ GR C := by
  intro h
  have hsol : (⟨(fun _ : Fin 1 => false), (∅ : Finset (Lit (Fin 1))), ∅⟩ : Task (Fin 1)).Solvable := by
    refine ⟨[], trivial, ?_⟩
    intro l hl
    simp at hl
  obtain ⟨l, hl, -⟩ :=
    h 1 ⟨(fun _ : Fin 1 => false), (∅ : Finset (Lit (Fin 1))), ∅⟩ hsol
  simp at hl

/-- **The deletion chain for the corrected residual.** -/
theorem minLen_le_of_GRne (C : ℕ) (hGR : GRne C) (n : ℕ) :
    ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k → minLen T ≤ C * n * T.goal.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk
    by_cases hsol : T.Solvable
    · by_cases hemp : T.goal = ∅
      · have h0 : T.Solves [] := by
          refine ⟨trivial, ?_⟩
          intro l hl
          rw [hemp] at hl
          exact absurd hl (by simp)
        have h1 : minLen T ≤ 0 := by simpa using minLen_le h0
        rw [hemp]
        simp
        omega
      · obtain ⟨l, hl, hstep⟩ := hGR n T hsol (Finset.nonempty_iff_ne_empty.mpr hemp)
        have hcardeq : (restrictTask T l).goal.card = T.goal.card - 1 := by
          show (T.goal.erase l).card = T.goal.card - 1
          rw [Finset.card_erase_of_mem hl]
        have hpos : 1 ≤ T.goal.card := Finset.card_pos.mpr ⟨l, hl⟩
        have hlt : (restrictTask T l).goal.card < k := by omega
        have hT' : (restrictTask T l).Solvable := by
          obtain ⟨π, hπ, _⟩ := minLen_spec hsol
          exact ⟨π, restrict_solves hπ⟩
        have hih := ih _ hlt (restrictTask T l) rfl
        have hexp : C * n * T.goal.card = C * n * ((restrictTask T l).goal.card + 1) := by
          rw [hcardeq]
          have hone : T.goal.card - 1 + 1 = T.goal.card := by omega
          rw [hone]
        calc minLen T ≤ minLen (restrictTask T l) + C * n := hstep
          _ ≤ C * n * (restrictTask T l).goal.card + C * n := Nat.add_le_add_right hih (C * n)
          _ = C * n * ((restrictTask T l).goal.card + 1) := by ring
          _ = C * n * T.goal.card := hexp.symm
    · rw [minLen_eq_zero_of_not_solvable hsol]
      simp

/-- **The corrected residual implies the small-solution hypothesis** (same proof as
`polyPlans_of_GR`, with the non-empty-goal hypothesis). -/
theorem polyPlans_of_GRne (C : ℕ) (hGR : GRne C) : PolyPlans := by
  refine ⟨fun m => C * m * m, ⟨C, 2, fun m => ?_⟩, fun n T hT => ?_⟩
  · have h1 : m * m ≤ (m + 1) ^ 2 := by nlinarith
    calc C * m * m = C * (m * m) := by ring
      _ ≤ C * (m + 1) ^ 2 := Nat.mul_le_mul_left C h1
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    have h1 : minLen T ≤ C * n * T.goal.card :=
      minLen_le_of_GRne C hGR n T.goal.card T rfl
    have hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l' := by
      intro l hl l' hl' h
      obtain ⟨σ, hσ, _⟩ := minLen_spec hT
      have hsat := hσ.2
      have e1 : (run T.init σ) l.var = l.val := hsat l hl
      have e2 : (run T.init σ) l'.var = l'.val := hsat l' hl'
      rw [← h] at e2
      rw [e1] at e2
      cases l; cases l'
      simp_all
    have h2 : T.goal.card ≤ n := goal_card_le_of_consistent T hcons
    rw [hlen]
    calc minLen T ≤ C * n * T.goal.card := h1
      _ ≤ C * n * n := Nat.mul_le_mul_left (C * n) h2

/-- **The corrected residual implies NP membership.** -/
theorem inNP_of_GRne (C : ℕ) (hGR : GRne C) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_GRne C hGR)

/-! ### Part 1: Hamming-1 distances and the constant in the increment bound -/

/-- **The universal increment bound**: at *every* goal literal, deleting it costs at most `C * n`.

This is strictly stronger than `GRne C`, which only asks for one cheap literal. -/
def GRU (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)) (l : Lit (Fin n)), T.Solvable → l ∈ T.goal →
    minLen T ≤ minLen (restrictTask T l) + C * n

/-- The universal form implies the corrected existential form. -/
theorem GRne_of_GRU {C : ℕ} (h : GRU C) : GRne C := by
  intro n T hsol hne
  obtain ⟨l, hl⟩ := hne
  exact ⟨l, hl, h n T l hsol hl⟩

/-- The goal consisting of all literals of a total state. -/
def fullGoal (x : State (Fin n)) : Finset (Lit (Fin n)) :=
  Finset.univ.image (fun v => (⟨v, x v⟩ : Lit (Fin n)))

theorem mem_fullGoal {x : State (Fin n)} {l : Lit (Fin n)} (h : l ∈ fullGoal x) : x.Sat l := by
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h
  rw [← hv]

theorem fullGoal_sat_iff {x s : State (Fin n)} :
    (∀ l ∈ fullGoal x, s.Sat l) ↔ s = x := by
  constructor
  · intro h
    funext v
    exact h ⟨v, x v⟩ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  · rintro rfl l hl
    exact mem_fullGoal hl

/-- The task with start `y`, actions `A` and full goal `x`. -/
def fullTask (A : Finset (Action (Fin n))) (y x : State (Fin n)) : Task (Fin n) :=
  { init := y, goal := fullGoal x, acts := A }

/-- The length of a shortest valid plan from `y` to `x` in the state graph of `A`
(`0` if `x` is unreachable, matching `minLen`). -/
noncomputable def dist (A : Finset (Action (Fin n))) (y x : State (Fin n)) : ℕ :=
  minLen (fullTask A y x)

/-- A plan of the full-goal task is a valid plan that ends at `x`. -/
theorem solves_fullTask_iff {A : Finset (Action (Fin n))} {y x : State (Fin n)}
    {π : List (Action (Fin n))} :
    (fullTask A y x).Solves π ↔ (fullTask A y x).Valid y π ∧ run y π = x := by
  constructor
  · rintro ⟨hv, hg⟩
    exact ⟨hv, fullGoal_sat_iff.mp hg⟩
  · rintro ⟨hv, hx⟩
    exact ⟨hv, fullGoal_sat_iff.mpr hx⟩

/-- **The reduced task is solved by the empty plan.**  If `y` agrees with `x` off the variable `v`,
then deleting the goal literal `(v, x v)` from the full goal `x` leaves a task solved by `[]`. -/
theorem minLen_restrict_fullTask_eq_zero {A : Finset (Action (Fin n))} {x y : State (Fin n)}
    {v : Fin n} (hoff : ∀ w : Fin n, w ≠ v → y w = x w) :
    minLen (restrictTask (fullTask A y x) (⟨v, x v⟩ : Lit (Fin n))) = 0 := by
  have h0 : (restrictTask (fullTask A y x) (⟨v, x v⟩ : Lit (Fin n))).Solves [] := by
    refine ⟨trivial, ?_⟩
    intro l hl
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hl
    have hx : x.Sat l := mem_fullGoal hmem
    obtain ⟨w, b⟩ := l
    simp only [State.Sat] at hx
    show y w = b
    by_cases hwv : w = v
    · exfalso
      apply hne
      subst hwv
      rw [hx]
    · rw [hoff w hwv]
      exact hx
  have hle : minLen (restrictTask (fullTask A y x) (⟨v, x v⟩ : Lit (Fin n))) ≤ 0 :=
    minLen_le h0
  omega

/-- **The increment at a Hamming-1 goal literal is the whole plan length.** -/
theorem dist_eq_increment {A : Finset (Action (Fin n))} {x y : State (Fin n)} {v : Fin n}
    (hoff : ∀ w : Fin n, w ≠ v → y w = x w) :
    minLen (fullTask A y x) - minLen (restrictTask (fullTask A y x) (⟨v, x v⟩ : Lit (Fin n)))
      = dist A y x := by
  rw [minLen_restrict_fullTask_eq_zero hoff, Nat.sub_zero]
  rfl

/-- **The Hamming-1 consequence of the universal increment bound.**  If `y` and `x` differ only at
the variable `v`, then `GRU C` bounds the distance from `y` to `x` by `C * n`. -/
theorem minLen_fullTask_le_of_GRU {C : ℕ} (h : GRU C) {A : Finset (Action (Fin n))}
    {x y : State (Fin n)} {v : Fin n} (hoff : ∀ w : Fin n, w ≠ v → y w = x w)
    (hsol : (fullTask A y x).Solvable) :
    minLen (fullTask A y x) ≤ C * n := by
  have hmem : (⟨v, x v⟩ : Lit (Fin n)) ∈ (fullTask A y x).goal :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  have h1 := h n (fullTask A y x) (⟨v, x v⟩ : Lit (Fin n)) hsol hmem
  have h2 := minLen_restrict_fullTask_eq_zero (A := A) (x := x) (y := y) (v := v) hoff
  omega

/-- The same statement for the distance function. -/
theorem dist_le_of_GRU {C : ℕ} (h : GRU C) {A : Finset (Action (Fin n))}
    {x y : State (Fin n)} {v : Fin n} (hoff : ∀ w : Fin n, w ≠ v → y w = x w)
    (hsol : (fullTask A y x).Solvable) :
    dist A y x ≤ C * n :=
  minLen_fullTask_le_of_GRU h hoff hsol

/-- **A certified lower bound on the constant**: a reachable Hamming-1 pair at distance more than
`C * n` refutes the universal increment bound with constant `C`. -/
theorem not_GRU_of_dist_gt {C : ℕ} {A : Finset (Action (Fin n))} {x y : State (Fin n)} {v : Fin n}
    (hoff : ∀ w : Fin n, w ≠ v → y w = x w) (hsol : (fullTask A y x).Solvable)
    (hgt : C * n < dist A y x) : ¬ GRU C :=
  fun h => absurd (dist_le_of_GRU h hoff hsol) (by omega)

/-- **What the existential form does constrain.**  With a one-literal goal the deletion increment is
`minLen T` itself (the reduced task has no goal), so `GRne C` bounds every *unary* distance by
`C * n`.  This is far weaker than the Hamming-1 consequence above: the Hamming-1 argument applies to
`GRU`, not to `GRne`. -/
theorem minLen_le_of_singleton_goal {C : ℕ} (h : GRne C) {T : Task (Fin n)} {l : Lit (Fin n)}
    (hgoal : T.goal = {l}) (hsol : T.Solvable) : minLen T ≤ C * n := by
  have hne : T.goal.Nonempty := hgoal ▸ ⟨l, Finset.mem_singleton_self l⟩
  obtain ⟨l', hl', hineq⟩ := h n T hsol hne
  have hl'' : l' = l := by
    rw [hgoal] at hl'
    exact Finset.mem_singleton.mp hl'
  rw [hl''] at hineq
  have hzero : minLen (restrictTask T l) = 0 := by
    have h0 : (restrictTask T l).Solves [] := by
      refine ⟨trivial, ?_⟩
      intro x hx
      rw [show (restrictTask T l).goal = T.goal.erase l from rfl] at hx
      rw [hgoal] at hx
      exact absurd hx (by simp)
    have hle : minLen (restrictTask T l) ≤ 0 := minLen_le h0
    omega
  omega

/-! ### Part 2: the spawn-in-order class -/

/-- No action of the list writes the variable of a precondition of a later action. -/
def NoBreak : List (Action (Fin n)) → Prop
  | [] => True
  | a :: t => (∀ b ∈ t, b.pre.var ≠ a.eff.var) ∧ NoBreak t

/-- **Validity from unbroken preconditions.**  If every precondition holds in `s` and no action
writes the variable of a later precondition, then the list is valid from `s`. -/
theorem valid_of_noBreak {T : Task (Fin n)} :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))}, NoBreak π →
      (∀ a ∈ π, a ∈ T.acts) → (∀ a ∈ π, s.Sat a.pre) → T.Valid s π := by
  intro s π
  induction π generalizing s with
  | nil => intro _ _ _; exact trivial
  | cons a t ih =>
      intro hnb hacts hpre
      obtain ⟨h1, h2⟩ := hnb
      refine ⟨hacts a (by simp), hpre a (by simp), ?_⟩
      show T.Valid (step s a) t
      apply ih h2
      · intro b hb
        exact hacts b (List.mem_cons_of_mem a hb)
      · intro b hb
        have hne : b.pre.var ≠ a.eff.var := h1 b hb
        have hpb := hpre b (List.mem_cons_of_mem a hb)
        simp only [State.Sat] at hpb ⊢
        rw [step, State.set_other s a.eff hne]
        exact hpb

/-- If every action writing the variable of `l` writes `l` itself, then the last write of that
variable (if any) is `l`, so `l` holds at the end exactly when it is written or already held. -/
theorem run_sat_iff {l : Lit (Fin n)} :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      (∀ a ∈ π, a.eff.var = l.var → a.eff = l) →
      ((run s π).Sat l ↔ ((∃ a ∈ π, a.eff = l) ∨ s.Sat l)) := by
  intro π
  induction π with
  | nil =>
      intro s _
      exact ⟨fun h => Or.inr h, fun h => h.elim (by rintro ⟨a, ha, -⟩; simp at ha) id⟩
  | cons a t ih =>
      intro s h
      have h' : ∀ b ∈ t, b.eff.var = l.var → b.eff = l :=
        fun b hb => h b (List.mem_cons_of_mem a hb)
      have hstep : (step s a).Sat l ↔ (a.eff = l ∨ s.Sat l) := by
        by_cases hvar : a.eff.var = l.var
        · have heff : a.eff = l := h a (by simp) hvar
          rw [step, heff]
          exact ⟨fun _ => Or.inl rfl, fun _ => State.sat_set s l⟩
        · have hne : l.var ≠ a.eff.var := fun hh => hvar hh.symm
          rw [step]
          constructor
          · intro hs
            simp only [State.Sat] at hs ⊢
            rw [State.set_other s a.eff hne] at hs
            exact Or.inr hs
          · rintro (he | hs)
            · exact absurd (he ▸ rfl : a.eff.var = l.var) hvar
            · simp only [State.Sat] at hs ⊢
              rw [State.set_other s a.eff hne]
              exact hs
      rw [run, ih (step s a) h', hstep]
      constructor
      · rintro (⟨b, hb, hbe⟩ | he | hs)
        · exact Or.inl ⟨b, List.mem_cons_of_mem a hb, hbe⟩
        · exact Or.inl ⟨a, by simp, he⟩
        · exact Or.inr hs
      · rintro (⟨b, hb, hbe⟩ | hs)
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inr (Or.inl hbe)
          · exact Or.inl ⟨b, hb', hbe⟩
        · exact Or.inr (Or.inr hs)

/-- **A spawn certificate.**  The list writes goal literals of pairwise distinct variables, every
precondition holds in the initial state, no action breaks a later precondition, and every goal
literal is either written or already true. -/
structure SpawnCert (T : Task (Fin n)) (π : List (Action (Fin n))) : Prop where
  /-- every action belongs to the task -/
  acts : ∀ a ∈ π, a ∈ T.acts
  /-- every precondition holds in the initial state -/
  pre : ∀ a ∈ π, T.init.Sat a.pre
  /-- no action breaks a later precondition -/
  noBreak : NoBreak π
  /-- every effect is a goal literal -/
  effGoal : ∀ a ∈ π, a.eff ∈ T.goal
  /-- no two actions write the same literal -/
  effNodup : (π.map (fun a => a.eff)).Nodup
  /-- every goal literal is written or already true -/
  rest : ∀ l ∈ T.goal, (∃ a ∈ π, a.eff = l) ∨ T.init.Sat l

/-- **Goal consistency** (a goal set that some state satisfies). -/
def Cons (T : Task (Fin n)) : Prop :=
  ∀ v b b', (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal → (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b'

/-- Two goal literals on the same variable of a consistent goal are equal. -/
theorem eq_of_mem_goal {T : Task (Fin n)} (hcons : Cons T) {l l' : Lit (Fin n)}
    (h : l ∈ T.goal) (h' : l' ∈ T.goal) (hvar : l.var = l'.var) : l = l' := by
  obtain ⟨v, b⟩ := l
  obtain ⟨v', b'⟩ := l'
  have hvv : v = v' := hvar
  simp only [Lit.mk.injEq]
  exact ⟨hvv, hcons v b b' h (hvv.symm ▸ h')⟩

/-- **Every goal literal of a spawn certificate holds at the end.** -/
theorem goal_of_spawnCert {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : SpawnCert T π) (hcons : Cons T) :
    ∀ l ∈ T.goal, (run T.init π).Sat l := by
  intro l hl
  have hw : ∀ a ∈ π, a.eff.var = l.var → a.eff = l :=
    fun a ha hvar => eq_of_mem_goal hcons (h.effGoal a ha) hl hvar
  exact (run_sat_iff π T.init hw).mpr (h.rest l hl)

/-- **The spawn-in-order class is solvable with one write per goal literal.** -/
theorem solves_of_spawnCert {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : SpawnCert T π) (hcons : Cons T) : T.Solves π :=
  ⟨valid_of_noBreak h.noBreak h.acts h.pre, goal_of_spawnCert h hcons⟩

/-- A list with distinct effects in `G` has length at most `|G|`. -/
theorem length_le_card_of_nodup {G : Finset (Lit (Fin n))} {π : List (Action (Fin n))}
    (hnd : (π.map (fun a => a.eff)).Nodup) (hsub : ∀ a ∈ π, a.eff ∈ G) :
    π.length ≤ G.card := by
  have h1 : (π.map (fun a => a.eff)).toFinset.card = π.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have h2 : (π.map (fun a => a.eff)).toFinset ⊆ G := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hsub a ha
  calc π.length = (π.map (fun a => a.eff)).toFinset.card := h1.symm
    _ ≤ G.card := Finset.card_le_card h2

/-- **The bound of the class**: a spawn certificate gives a plan of length at most `|goal|`. -/
theorem exists_plan_le_card {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : SpawnCert T π) (hcons : Cons T) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length ≤ T.goal.card :=
  ⟨π, solves_of_spawnCert h hcons, length_le_card_of_nodup h.effNodup h.effGoal⟩

/-- Solvability of a task carrying a spawn certificate. -/
theorem solvable_of_spawnCert {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : SpawnCert T π) (hcons : Cons T) : T.Solvable :=
  ⟨π, solves_of_spawnCert h hcons⟩


/-! ### Part 3: the trap dichotomy as formalised is also unsatisfiable -/

/-- **The dichotomy of `Strips11/Dichotomy.lean` quantifies over arbitrary pairs**, not over pairs
that arise from a task, so it is false for every `c₁ c₂`: the pair `(n+1, n+1)` satisfies neither
disjunct.  Hence `dichotomy_product_bound` has an unsatisfiable hypothesis. -/
theorem not_Dichotomy (c₁ c₂ : ℕ) : ¬ Dichotomy c₁ c₂ := by
  intro h
  let d : TrapData := ⟨c₁ + c₂ + 3, c₁ + c₂ + 3⟩
  have h' := h (c₁ + c₂ + 2) d
  have hk : d.kappa = c₁ + c₂ + 3 := rfl
  have hs : d.sigma = c₁ + c₂ + 3 := rfl
  omega

/-- **The repaired dichotomy**: the same shape, but only for the trap data that a task actually
realises (the predicate `Realises` is the interface the trap analysis has to fill in). -/
def DichotomyOn (Realises : ℕ → TrapData → Prop) (c₁ c₂ : ℕ) : Prop :=
  ∀ (n : ℕ) (d : TrapData), Realises n d →
    (d.kappa ≤ n ∧ d.sigma ≤ c₁) ∨ (d.kappa ≤ c₂ ∧ d.sigma ≤ n)

/-- **The arithmetic consequence, for the repaired form**: on realised trap data the dichotomy
makes the product linear. -/
theorem dichotomy_product_bound_on {Realises : ℕ → TrapData → Prop}
    {c₁ c₂ : ℕ} (h : DichotomyOn Realises c₁ c₂) {n : ℕ} {d : TrapData}
    (hr : Realises n d) : d.kappa * d.sigma ≤ max c₁ c₂ * n := by
  rcases h n d hr with ⟨hk, hs⟩ | ⟨hk, hs⟩
  · calc d.kappa * d.sigma ≤ n * c₁ := Nat.mul_le_mul hk hs
      _ = c₁ * n := by rw [mul_comm]
      _ ≤ max c₁ c₂ * n := Nat.mul_le_mul_right n (le_max_left c₁ c₂)
  · calc d.kappa * d.sigma ≤ c₂ * n := Nat.mul_le_mul hk hs
      _ ≤ max c₁ c₂ * n := Nat.mul_le_mul_right n (le_max_right c₁ c₂)

/-- The repaired form is satisfiable, so the reduction it carries is not vacuous. -/
theorem dichotomyOn_nonvacuous :
    DichotomyOn (fun n d => d.kappa ≤ n ∧ d.sigma = 0) 0 0 := by
  intro n d hd
  obtain ⟨h1, h2⟩ := hd
  left
  exact ⟨h1, by omega⟩


/-! ### Non-vacuity of the spawn class

One variable, `s₀ = false`, goal `{x₀}`, actions `(¬x₀ → x₀)` and `(x₀ → ¬x₀)`.  The list
`[(¬x₀ → x₀)]` is a spawn certificate, so the task is solved in `|G| = 1` step.  The task is *not*
rankable in the sense of `Strips11/Acyclic.lean`: the two actions force both `rk (x₀,1) < rk (x₀,0)`
and `rk (x₀,0) < rk (x₀,1)`.  So the class is non-empty and not contained in the acyclic class. -/

/-- The one-variable example task. -/
def exTask : Task (Fin 1) :=
  { init := fun _ => false
    goal := {(⟨0, true⟩ : Lit (Fin 1))}
    acts := {(⟨⟨0, false⟩, ⟨0, true⟩⟩ : Action (Fin 1)), ⟨⟨0, true⟩, ⟨0, false⟩⟩} }

/-- The spawn plan of the example: write the goal literal. -/
def exPlan : List (Action (Fin 1)) := [⟨⟨0, false⟩, ⟨0, true⟩⟩]

theorem exTask_spawnCert : SpawnCert exTask exPlan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [exPlan, List.mem_singleton] at ha
    subst ha
    decide
  · intro a ha
    simp only [exPlan, List.mem_singleton] at ha
    subst ha
    decide
  · simp [NoBreak, exPlan]
  · intro a ha
    simp only [exPlan, List.mem_singleton] at ha
    subst ha
    decide
  · decide
  · intro l hl
    left
    refine ⟨⟨⟨0, false⟩, ⟨0, true⟩⟩, ?_, ?_⟩
    · simp [exPlan]
    · simp only [exTask, Finset.mem_singleton] at hl
      rw [hl]

theorem exTask_cons : Cons exTask := by
  intro v b b' h h'
  simp only [exTask, Finset.mem_singleton, Lit.mk.injEq] at h h'
  rw [h.2, h'.2]

/-- The class is non-empty, and the plan has length `|G| = 1`. -/
theorem exTask_solves : ∃ π : List (Action (Fin 1)), exTask.Solves π ∧ π.length ≤ exTask.goal.card :=
  exists_plan_le_card exTask_spawnCert exTask_cons

/-- The example is outside the acyclic class: no rank strictly decreases along both actions. -/
theorem exTask_not_rankable (rk : Lit (Fin 1) → ℕ) : ¬ IsRank exTask rk := by
  intro h
  have h1 : rk (⟨0, true⟩ : Lit (Fin 1)) < rk ⟨0, false⟩ :=
    h ⟨⟨0, false⟩, ⟨0, true⟩⟩ (by decide)
  have h2 : rk (⟨0, false⟩ : Lit (Fin 1)) < rk ⟨0, true⟩ :=
    h ⟨⟨0, true⟩, ⟨0, false⟩⟩ (by decide)
  omega


/-- The example attains the bound: `minLen = 1 = |goal|`. -/
theorem exTask_minLen : minLen exTask = 1 := by
  have hsol : exTask.Solvable := ⟨exPlan, solves_of_spawnCert exTask_spawnCert exTask_cons⟩
  have hup : minLen exTask ≤ 1 := by
    have h := minLen_le (solves_of_spawnCert exTask_spawnCert exTask_cons)
    simpa [exPlan] using h
  have hlow : 1 ≤ minLen exTask := by
    rcases Nat.eq_zero_or_pos (minLen exTask) with h0 | hpos
    · exfalso
      obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
      rw [h0] at hlen
      have hnil : π = [] := List.length_eq_zero_iff.mp hlen
      subst hnil
      have hg := hπ.2 (⟨0, true⟩ : Lit (Fin 1)) (by simp [exTask])
      simp [run, State.Sat, exTask] at hg
    · omega
  omega

/-- **The repaired residual is sharp**: `GRne 0` fails already at one variable, because deleting the
only goal literal leaves the empty goal (`minLen = 0`) while `minLen exTask = 1`. -/
theorem not_GRne_zero : ¬ GRne 0 := by
  intro h
  have hsol : exTask.Solvable := ⟨exPlan, solves_of_spawnCert exTask_spawnCert exTask_cons⟩
  have hne : exTask.goal.Nonempty := ⟨⟨0, true⟩, by simp [exTask]⟩
  obtain ⟨l, hl, hineq⟩ := h 1 exTask hsol hne
  have hl' : l = (⟨0, true⟩ : Lit (Fin 1)) := by simpa [exTask] using hl
  rw [hl'] at hineq
  have hzero : minLen (restrictTask exTask (⟨0, true⟩ : Lit (Fin 1))) ≤ 0 := by
    refine minLen_le (π := []) ?_
    refine ⟨trivial, ?_⟩
    intro x hx
    rw [show (restrictTask exTask (⟨0, true⟩ : Lit (Fin 1))).goal
      = exTask.goal.erase (⟨0, true⟩ : Lit (Fin 1)) from rfl] at hx
    simp [exTask] at hx
  rw [exTask_minLen] at hineq
  omega


/-! ### Part 5: the supply class — preconditions may be *written* by earlier steps

The spawn-in-order class requires every precondition to hold in the initial state.  Since a write map
`w : Cfg V` records the values written so far, a precondition is available either because `w` already
holds it, or because nothing has written its variable yet and the initial state holds it.  Tracking
`w` removes the side condition "no action writes a later precondition" entirely: writing a
precondition's variable *supplies* it, and re-writing it simply updates the record.  This reaches
tasks whose literal digraph has a cycle, hence no rank. -/

/-- The state obtained by applying the write map `w` to `s`. -/
def applyW (w : Cfg (Fin n)) (s : State (Fin n)) : State (Fin n) := fun v => (w v).getD (s v)

theorem applyW_bot (s : State (Fin n)) : applyW (fun _ => none) s = s := by
  funext v
  rfl

theorem applyW_set (w : Cfg (Fin n)) (s : State (Fin n)) (l : Lit (Fin n)) :
    applyW (w.set l) s = (applyW w s).set l := by
  funext v
  by_cases hv : v = l.var
  · subst hv
    simp [applyW, Cfg.set, State.set]
  · simp [applyW, Cfg.set, State.set, hv]

/-- **Preconditions are available**: at every step either the write map holds the precondition, or
nothing has written its variable and the initial state holds it. -/
def PreOk (T : Task (Fin n)) : Cfg (Fin n) → List (Action (Fin n)) → Prop
  | _, [] => True
  | w, a :: t => (w.holds a.pre ∨ (w a.pre.var = none ∧ T.init.Sat a.pre)) ∧ PreOk T (w.set a.eff) t

/-- **Availability implies validity.** -/
theorem valid_of_preOk (T : Task (Fin n)) :
    ∀ {w : Cfg (Fin n)} {π : List (Action (Fin n))}, PreOk T w π →
      (∀ a ∈ π, a ∈ T.acts) → T.Valid (applyW w T.init) π := by
  intro w π
  induction π generalizing w with
  | nil => intro _ _; exact trivial
  | cons a t ih =>
      intro hpre hacts
      obtain ⟨h1, h2⟩ := hpre
      have hsat : (applyW w T.init).Sat a.pre := by
        rcases h1 with hv | ⟨hnone, hinit⟩
        · simp only [State.Sat, applyW] at hv ⊢
          rw [hv]
          rfl
        · simp only [State.Sat, applyW] at hinit ⊢
          rw [hnone, hinit]
          rfl
      refine ⟨hacts a (by simp), hsat, ?_⟩
      have hstate : applyW (w.set a.eff) T.init = step (applyW w T.init) a := by
        rw [applyW_set]
        rfl
      rw [← hstate]
      exact ih h2 (fun b hb => hacts b (List.mem_cons_of_mem a hb))

/-- **A supply certificate**: the write map supplies every precondition in turn, every effect is a
goal literal, no literal is written twice, and every goal literal is written or already true. -/
structure SupplyCert (T : Task (Fin n)) (π : List (Action (Fin n))) : Prop where
  /-- every action belongs to the task -/
  acts : ∀ a ∈ π, a ∈ T.acts
  /-- the write map supplies every precondition -/
  preOk : PreOk T (fun _ => none) π
  /-- every effect is a goal literal -/
  effGoal : ∀ a ∈ π, a.eff ∈ T.goal
  /-- no goal literal is written twice -/
  effNodup : (π.map (fun a => a.eff)).Nodup
  /-- every goal literal is written or already true -/
  rest : ∀ l ∈ T.goal, (∃ a ∈ π, a.eff = l) ∨ T.init.Sat l

/-- **The supply class is solvable with at most one write per goal literal.** -/
theorem solves_of_supplyCert {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : SupplyCert T π) (hcons : Cons T) : T.Solves π := by
  refine ⟨?_, ?_⟩
  · have := valid_of_preOk T h.preOk h.acts
    simpa [applyW_bot] using this
  · intro l hl
    have hw : ∀ a ∈ π, a.eff.var = l.var → a.eff = l :=
      fun a ha hvar => eq_of_mem_goal hcons (h.effGoal a ha) hl hvar
    exact (run_sat_iff π T.init hw).mpr (h.rest l hl)

/-- **The bound of the supply class**: `L ≤ |goal|`. -/
theorem exists_plan_le_card_of_supplyCert {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : SupplyCert T π) (hcons : Cons T) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length ≤ T.goal.card :=
  ⟨π, solves_of_supplyCert h hcons, length_le_card_of_nodup h.effNodup h.effGoal⟩

/-! #### A separating example: supply without rank

Two variables, `s₀ = (false, false)`, goal `{x₀, x₁}`, and three actions

    b₁ = (¬x₁ → x₀),   b₂ = (x₀ → x₁),   b₃ = (x₀ → ¬x₁).

`b₂`'s precondition is produced by `b₁`, so `[b₁, b₂]` is not a spawn-in-order certificate, and
`b₁`/`b₃` force `rk (x₁,0) < rk (x₀,1) < rk (x₁,0)`, so no rank exists either
(`supTask_not_rankable`).  The two-step plan `[b₁, b₂]` is a supply certificate, so this task has
`L ≤ |goal| = 2` (`supTask_solves`) although it is not acyclic. -/

/-- The two-variable supply example. -/
def supTask : Task (Fin 2) :=
  { init := fun _ => false
    goal := {(⟨0, true⟩ : Lit (Fin 2)), ⟨1, true⟩}
    acts := {(⟨⟨1, false⟩, ⟨0, true⟩⟩ : Action (Fin 2)), ⟨⟨0, true⟩, ⟨1, true⟩⟩,
      ⟨⟨0, true⟩, ⟨1, false⟩⟩} }

/-- The supply plan: first `b₁ = (¬x₁ → x₀)`, then `b₂ = (x₀ → x₁)`. -/
def supPlan : List (Action (Fin 2)) := [⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩]

theorem supTask_cons : Cons supTask := by
  intro v b b' h h'
  simp only [supTask, Finset.mem_insert, Finset.mem_singleton, Lit.mk.injEq] at h h'
  rcases h with ⟨-, hb⟩ | ⟨-, hb⟩ <;> rcases h' with ⟨-, hb'⟩ | ⟨-, hb'⟩ <;> rw [hb, hb']

theorem supTask_supplyCert : SupplyCert supTask supPlan := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [supPlan, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> decide
  · -- the availability chain: `b₁` reads `¬x₁` from the initial state, `b₂` reads `x₀` from `b₁`
    simp [supPlan, PreOk, Cfg.holds, Cfg.set, State.Sat, supTask]
  · intro a ha
    simp only [supPlan, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> decide
  · decide
  · intro l hl
    left
    simp only [supTask, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact ⟨⟨⟨1, false⟩, ⟨0, true⟩⟩, by simp [supPlan], rfl⟩
    · exact ⟨⟨⟨0, true⟩, ⟨1, true⟩⟩, by simp [supPlan], rfl⟩

/-- The supply class is non-empty outside both earlier classes. -/
theorem supTask_solves : ∃ π : List (Action (Fin 2)), supTask.Solves π ∧ π.length ≤ supTask.goal.card :=
  exists_plan_le_card_of_supplyCert supTask_supplyCert supTask_cons

/-- The separating example has no rank: `b₁` and `b₃` force a strict cycle. -/
theorem supTask_not_rankable (rk : Lit (Fin 2) → ℕ) : ¬ IsRank supTask rk := by
  intro h
  have h1 : rk (⟨0, true⟩ : Lit (Fin 2)) < rk ⟨1, false⟩ :=
    h ⟨⟨1, false⟩, ⟨0, true⟩⟩ (by decide)
  have h2 : rk (⟨1, false⟩ : Lit (Fin 2)) < rk ⟨0, true⟩ :=
    h ⟨⟨0, true⟩, ⟨1, false⟩⟩ (by decide)
  omega


/-- **The spawn class is contained in the supply class**: if no action writes a later precondition's
variable and every precondition holds initially, then the write map is empty at every use. -/
theorem preOk_of_noBreak {T : Task (Fin n)} :
    ∀ (π : List (Action (Fin n))) (w : Cfg (Fin n)),
      (∀ a ∈ π, w a.pre.var = none) → (∀ a ∈ π, T.init.Sat a.pre) → NoBreak π → PreOk T w π := by
  intro π
  induction π with
  | nil => intro w _ _ _; exact trivial
  | cons a t ih =>
      intro w hnone hpre hnb
      obtain ⟨h1, h2⟩ := hnb
      refine ⟨Or.inr ⟨hnone a (by simp), hpre a (by simp)⟩, ?_⟩
      refine ih (w.set a.eff) ?_ ?_ h2
      · intro b hb
        rw [Cfg.set_apply_of_ne _ _ (h1 b hb)]
        exact hnone b (List.mem_cons_of_mem a hb)
      · intro b hb
        exact hpre b (List.mem_cons_of_mem a hb)

/-- Every spawn-in-order certificate is a supply certificate. -/
theorem supplyCert_of_spawnCert {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : SpawnCert T π) : SupplyCert T π where
  acts := h.acts
  preOk := preOk_of_noBreak π (fun _ => none) (fun _ _ => rfl) h.pre h.noBreak
  effGoal := h.effGoal
  effNodup := h.effNodup
  rest := h.rest

end Increment

end Strips11
