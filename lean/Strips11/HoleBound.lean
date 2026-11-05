/-
The hole regime: why the open question is decided by goals that leave one variable free.

At a *total* goal (one goal literal per variable) deleting the literal of the variable
written last by a shortest plan costs exactly one extra step -- so the deletion chain
`GR C` is free at the top level.  What remains is the **hole regime**: goals that occupy
at most `n - 1` variables, i.e. tasks whose goal configuration leaves at least one
variable free.  This file machine-checks that reduction:

* `run_concat_last`, `valid_concat_last`: the append toolkit;
* `goal_var_surj`: a consistent total goal names every variable;
* `minLen_le_succ_of_total_goal`: at a total goal some goal literal is deleted at
  increment at most one;
* `holeBound_of_HoleGRne`: the hole regime is *implied* by the non-empty-goal deletion
  residual (so it is the weaker hypothesis; `HoleGRne` is the same proposition as
  `Increment.GRne` of `Strips11/Hamming.lean`, under a local name);
* `polyPlans_of_holeBound`, `inNP_of_holeBound`: an unconditional quadratic bound in the
  hole regime alone already gives the small-solution hypothesis and NP membership.

Nothing here assumes the open statement; every item is proved outright.
-/
import Strips11.Residual

namespace Strips11

namespace Witness

open Classical

variable {n : ℕ}

/-! ### The append toolkit -/

/-- Running a run and then one more action sets the action's effect. -/
theorem run_concat_last (s : State (Fin n)) (π : List (Action (Fin n)))
    (a : Action (Fin n)) :
    run s (π ++ [a]) = (run s π).set a.eff := by
  induction π generalizing s with
  | nil => rfl
  | cons b t ih => exact ih (step s b)

/-- A run is valid for an appended action exactly when the run is valid, the action belongs
to the task, and its precondition holds in the state the run reaches. -/
theorem valid_concat_last (T : Task (Fin n)) (s : State (Fin n))
    (π : List (Action (Fin n))) (a : Action (Fin n)) :
    T.Valid s (π ++ [a]) ↔ T.Valid s π ∧ a ∈ T.acts ∧ (run s π).Sat a.pre := by
  induction π generalizing s with
  | nil => simp [Task.Valid, run]
  | cons b t ih =>
    have h1 : T.Valid s (b :: (t ++ [a])) ↔
        (b ∈ T.acts ∧ s.Sat b.pre ∧ T.Valid (step s b) (t ++ [a])) := Iff.rfl
    have h2 : T.Valid s (b :: t) ↔
        (b ∈ T.acts ∧ s.Sat b.pre ∧ T.Valid (step s b) t) := Iff.rfl
    rw [show (b :: t) ++ [a] = b :: (t ++ [a]) from rfl, h1, h2, ih (step s b)]
    tauto

/-- The task with one goal literal deleted has the same actions, hence the same validity
predicate. -/
theorem valid_restrictTask (T : Task (Fin n)) (l : Lit (Fin n)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))),
      (restrictTask T l).Valid s π ↔ T.Valid s π
  | _, [] => Iff.rfl
  | s, a :: t => and_congr Iff.rfl (and_congr Iff.rfl (valid_restrictTask T l (step s a) t))

/-! ### States -/

/-- Two states that agree off a literal's variable and both assign that variable the
literal's value coincide. -/
theorem eq_set_of_agree {s y : State (Fin n)} {l : Lit (Fin n)}
    (h : ∀ v : Fin n, v ≠ l.var → y v = s v) (hv : y l.var = l.val) : y = s.set l := by
  funext v
  by_cases hvl : v = l.var
  · subst hvl
    rw [State.set_same]; exact hv
  · rw [State.set_other s l hvl]
    exact h v hvl

/-- Two states that agree off a literal's variable stay equal after setting that literal. -/
theorem set_congr_of_agree {s y : State (Fin n)} {l : Lit (Fin n)}
    (h : ∀ v : Fin n, v ≠ l.var → y v = s v) : y.set l = s.set l := by
  funext v
  by_cases hvl : v = l.var
  · subst hvl; rw [State.set_same, State.set_same]
  · rw [State.set_other y l hvl, State.set_other s l hvl]
    exact h v hvl

/-- Literals on the same variable with the same value are equal. -/
theorem lit_eq_of_var_val {l l' : Lit (Fin n)} (hv : l.var = l'.var) (hval : l.val = l'.val) :
    l = l' := by
  cases l; cases l'; simp_all

/-! ### Total goals name every variable -/

/-- A consistent goal with `n` literals has exactly one literal on every variable. -/
theorem goal_var_surj {T : Task (Fin n)} (hcard : T.goal.card = n)
    (hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l') :
    ∀ v : Fin n, ∃ l ∈ T.goal, l.var = v := by
  have hinj : ∀ x ∈ T.goal, ∀ y ∈ T.goal, Lit.var x = Lit.var y → x = y := hcons
  have hcard' : (T.goal.image Lit.var).card = T.goal.card := Finset.card_image_of_injOn hinj
  have h1 : (T.goal.image Lit.var).card = Fintype.card (Fin n) := by
    rw [hcard', hcard]; simp
  have h2 : T.goal.image Lit.var = Finset.univ := Finset.eq_univ_of_card _ h1
  intro v
  have hv : v ∈ T.goal.image Lit.var := by rw [h2]; exact Finset.mem_univ v
  obtain ⟨l, hl, hlv⟩ := Finset.mem_image.mp hv
  exact ⟨l, hl, hlv⟩

/-- The goal literals of a consistent total goal are jointly equivalent to equality with any
state that satisfies them. -/
theorem eq_of_total_goal_sat {T : Task (Fin n)} {t y : State (Fin n)}
    (hcard : T.goal.card = n)
    (hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l')
    (ht : ∀ l ∈ T.goal, t.Sat l) (hy : ∀ l ∈ T.goal, y.Sat l) : y = t := by
  funext v
  obtain ⟨l, hl, hlv⟩ := goal_var_surj hcard hcons v
  have h1 : y.Sat l := hy l hl
  have h2 : t.Sat l := ht l hl
  simp only [State.Sat] at h1 h2
  rw [← hlv, h1, h2]

/-! ### The total-goal step -/

/-- **Increment at most one at a total goal.**  If `T` is solvable and its goal names every
variable, then some goal literal has deletion increment at most one:
`minLen T ≤ minLen (T - l) + 1`. -/
theorem minLen_le_succ_of_total_goal {T : Task (Fin n)} (hsol : T.Solvable)
    (hcard : T.goal.card = n) (hn : 0 < n) :
    ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + 1 := by
  have hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l' := by
    intro l hl l' hl' h
    obtain ⟨σ, hσ, _⟩ := minLen_spec hsol
    have hsat := hσ.2
    have e1 : (run T.init σ) l.var = l.val := hsat l hl
    have e2 : (run T.init σ) l'.var = l'.val := hsat l' hl'
    rw [← h] at e2
    rw [e1] at e2
    cases l; cases l'; simp_all
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  rcases List.eq_nil_or_concat π with hnil | ⟨π', a, hcon⟩
  · have hne : T.goal.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h] at hcard
      simp at hcard
      omega
    obtain ⟨l, hl⟩ := hne
    exact ⟨l, hl, by rw [← hlen]; simp [hnil]⟩
  · rw [List.concat_eq_append] at hcon
    subst hcon
    obtain ⟨hvalid, hgoal⟩ := hπ
    obtain ⟨hv', hamem, happ⟩ := (valid_concat_last T T.init π' a).1 hvalid
    set x : State (Fin n) := run T.init π' with hx
    set t : State (Fin n) := run T.init (π' ++ [a]) with ht
    have ht' : t = x.set a.eff := run_concat_last T.init π' a
    -- the last action's effect is a goal literal
    have hEff : a.eff ∈ T.goal := by
      by_contra hcon'
      have hsolves' : T.Solves π' := by
        refine ⟨hv', fun l hl => ?_⟩
        have hsatl : t.Sat l := hgoal l hl
        have hvar : l.var ≠ a.eff.var := by
          intro hv
          apply hcon'
          have h1 : t l.var = l.val := hsatl
          have h2 : t l.var = a.eff.val := by rw [ht', hv, State.set_same]
          have : l.val = a.eff.val := by rw [← h1, h2]
          have hl_eq : l = a.eff := lit_eq_of_var_val hv this
          rwa [hl_eq] at hl
        have h3 : t.Sat l := hsatl
        simp only [State.Sat] at h3 ⊢
        rw [ht'] at h3
        rwa [State.set_other x a.eff hvar] at h3
      have hlt : π'.length < minLen T := by
        rw [← hlen]
        show π'.length < (π' ++ [a]).length
        simp
      have := minLen_le hsolves'
      omega
    refine ⟨a.eff, hEff, ?_⟩
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec (T := restrictTask T a.eff)
      (show (restrictTask T a.eff).Solvable from ⟨π' ++ [a], restrict_solves ⟨hvalid, hgoal⟩⟩)
    obtain ⟨hσv, hσg⟩ := hσ
    have hval : T.Valid T.init σ := (valid_restrictTask T a.eff T.init σ).1 hσv
    set y : State (Fin n) := run T.init σ with hy
    -- `y` and `x` agree off the last written variable
    have hyx : ∀ v : Fin n, v ≠ a.eff.var → y v = x v := by
      intro v hv
      obtain ⟨lv, hlv, hlvv⟩ := goal_var_surj hcard hcons v
      have hlvne : lv ≠ a.eff := by
        intro h
        rw [h] at hlvv
        exact hv hlvv.symm
      have hmem : lv ∈ (restrictTask T a.eff).goal := by
        show lv ∈ T.goal.erase a.eff
        exact Finset.mem_erase.2 ⟨hlvne, hlv⟩
      have hy1 : y.Sat lv := hσg lv hmem
      have ht1 : t.Sat lv := hgoal lv hlv
      simp only [State.Sat] at hy1 ht1
      rw [ht'] at ht1
      rw [State.set_other x a.eff (by rw [hlvv]; exact hv)] at ht1
      rw [← hlvv]
      rw [hy1, ht1]
    by_cases hyw : y a.eff.var = a.eff.val
    · -- the reduced plan already solves `T`
      have hyeq : y = t := by
        rw [ht']
        exact eq_set_of_agree hyx hyw
      have hsolves : T.Solves σ := by
        refine ⟨hval, fun l hl => ?_⟩
        by_cases hla : l = a.eff
        · subst hla
          show y.Sat a.eff
          rw [hyeq]
          exact hgoal a.eff hl
        · exact hσg l (by
            show l ∈ T.goal.erase a.eff
            exact Finset.mem_erase.2 ⟨hla, hl⟩)
      have hfin := minLen_le hsolves
      rw [← hσlen]
      omega
    · -- append the last action
      have hyw' : y a.eff.var = !a.eff.val := by
        cases h : a.eff.val <;> simp_all
      have happ' : y.Sat a.pre := by
        by_cases hpw : a.pre.var = a.eff.var
        · by_cases hpe : a.pre = a.eff
          · -- a self loop would make the plan one step shorter
            exfalso
            have hxsat : x.Sat a.eff := by simpa [hpe] using happ
            have hxe : x = t := by
              rw [ht']
              exact (State.set_eq_self hxsat).symm
            have hsolves' : T.Solves π' := by
              refine ⟨hv', fun l hl => ?_⟩
              show x.Sat l
              rw [hxe]
              exact hgoal l hl
            have hlt : π'.length < minLen T := by
              rw [← hlen]
              show π'.length < (π' ++ [a]).length
              simp
            have := minLen_le hsolves'
            omega
          · have hne : a.pre.val ≠ a.eff.val := by
              intro h
              exact hpe (lit_eq_of_var_val hpw h)
            have hval' : a.pre.val = !a.eff.val := by
              cases h1 : a.pre.val <;> cases h2 : a.eff.val <;> simp_all
            simp only [State.Sat]
            rw [hpw, hyw', hval']
        · simp only [State.Sat] at happ ⊢
          rw [hyx a.pre.var hpw]
          exact happ
      have hpre : (run T.init σ).Sat a.pre := happ'
      have hvalid' : T.Valid T.init (σ ++ [a]) :=
        (valid_concat_last T T.init σ a).2 ⟨hval, hamem, hpre⟩
      have hfinal : run T.init (σ ++ [a]) = t := by
        rw [run_concat_last, ht']
        exact set_congr_of_agree hyx
      have hsolves : T.Solves (σ ++ [a]) := by
        refine ⟨hvalid', fun l hl => ?_⟩
        rw [hfinal]
        exact hgoal l hl
      have hfin := minLen_le hsolves
      rw [← hσlen]
      simp only [List.length_append, List.length_singleton] at hfin
      omega

/-! ### The hole regime as a residual hypothesis -/

/-- **The hole-regime hypothesis**: every solvable task whose goal occupies at most `n - 1`
variables has a plan of length at most `C n²`.  This is the statement that the reduction below
leaves open; it is *strictly weaker* than `GR C`. -/
def HoleBound (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ n - 1 → minLen T ≤ C * n * n

/-- The deletion-increment residual with a **nonempty** goal.  The plain `Witness.GR C` of
`Residual.lean` is false for every `C`, because a solvable task with empty goal has no goal
literal to quantify over (m8's finding f6); the nonempty form below is the meaningful one and is
what the hole regime is implied by. -/
def HoleGRne (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + C * n

/-- The deletion chain for the nonempty form. -/
theorem minLen_le_of_HoleGRne (C : ℕ) (h : HoleGRne C) (n : ℕ) :
    ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k → minLen T ≤ C * n * T.goal.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk
    by_cases hsol : T.Solvable
    · by_cases hemp : T.goal = ∅
      · have h0 : minLen T ≤ 0 := by
          have hz : T.Solves [] := by
            refine ⟨trivial, fun l hl => ?_⟩
            rw [hemp] at hl
            exact absurd hl (by simp)
          simpa using minLen_le hz
        rw [hemp]
        simp
        omega
      · have hne : T.goal.Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
        obtain ⟨l, hl, hstep⟩ := h n T hsol hne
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
          _ ≤ C * n * (restrictTask T l).goal.card + C * n := by linarith
          _ = C * n * ((restrictTask T l).goal.card + 1) := by ring
          _ = C * n * T.goal.card := hexp.symm
    · rw [minLen_eq_zero_of_not_solvable hsol]
      simp

/-- The (nonempty-goal) residual implies the hole-regime bound: a goal with at most `n - 1`
literals costs at most `C n` per deletion and there are at most `n - 1` of them. -/
theorem holeBound_of_HoleGRne (C : ℕ) (h : HoleGRne C) : HoleBound C := by
  intro n T hsol hcard
  by_cases hemp : T.goal = ∅
  · have h0 : minLen T ≤ 0 := by
      have hz : T.Solves [] := by
        refine ⟨trivial, fun l hl => ?_⟩
        rw [hemp] at hl
        exact absurd hl (by simp)
      simpa using minLen_le hz
    omega
  · have h1 : minLen T ≤ C * n * T.goal.card := minLen_le_of_HoleGRne C h n T.goal.card T rfl
    calc minLen T ≤ C * n * T.goal.card := h1
      _ ≤ C * n * n := Nat.mul_le_mul_left (C * n) (by omega)

/-- **The universal bound obtained from the hole regime.**  A quadratic hole-regime bound at
constant `C` gives the universal bound `C n² + 1` for every solvable task: only the total-goal
level needs the extra step, and there it costs exactly one. -/
theorem minLen_le_of_holeBound (C : ℕ) (h : HoleBound C) (n : ℕ) (T : Task (Fin n))
    (hT : T.Solvable) : minLen T ≤ C * n * n + 1 := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  -- consistency of the goal
  have hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l' := by
    intro l hl l' hl' hv
    have hsat := hπ.2
    have e1 : (run T.init π) l.var = l.val := hsat l hl
    have e2 : (run T.init π) l'.var = l'.val := hsat l' hl'
    rw [← hv] at e2
    rw [e1] at e2
    cases l; cases l'; simp_all
  have hcard : T.goal.card ≤ n := goal_card_le_of_consistent T hcons
  have hchain : minLen T ≤ C * n * n + 1 := by
    by_cases hsmall : T.goal.card ≤ n - 1
    · have h1 := h n T hT hsmall
      omega
    · have hcardn : T.goal.card = n := by omega
      have hn : 0 < n := by omega
      obtain ⟨l, hl, hstep⟩ := minLen_le_succ_of_total_goal hT hcardn hn
      have hsub : (restrictTask T l).Solvable := ⟨π, restrict_solves hπ⟩
      have hc' : (restrictTask T l).goal.card ≤ n - 1 := by
        show (T.goal.erase l).card ≤ n - 1
        rw [Finset.card_erase_of_mem hl, hcardn]
      have h2 := h n (restrictTask T l) hsub hc'
      omega
  exact hchain

/-- **The reduction.**  A quadratic bound on plan length in the hole regime alone already
gives the small-solution hypothesis: the total-goal levels of the deletion chain are free. -/
theorem polyPlans_of_holeBound (C : ℕ) (h : HoleBound C) : PolyPlans := by
  refine ⟨fun m => C * m * m + 1, ⟨C + 1, 2, fun m => by nlinarith⟩, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  exact ⟨π, hπ, by rw [hlen]; exact minLen_le_of_holeBound C h n T hT⟩

/-- **The residual implies NP membership through the hole regime.** -/
theorem inNP_of_holeBound (C : ℕ) (h : HoleBound C) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_holeBound C h)

/-! ### Axiom check -/

#print axioms goal_var_surj
#print axioms minLen_le_succ_of_total_goal
#print axioms holeBound_of_HoleGRne
#print axioms minLen_le_of_holeBound
#print axioms polyPlans_of_holeBound
#print axioms inNP_of_holeBound

end Witness

end Strips11

/-!
### The other extreme of the hole regime: goals with at most one literal

The hole regime (`|G| ≤ n-1`) is free at `|G| = n` (the total-goal step above) and provable at
`|G| ≤ 1`: a task whose goal has at most one literal has a plan of length at most `2n`.  The
argument is the support calculus.  A literal `l` can be *written* from a literal `p` if the action
`(p, l)` belongs to the task; a plan that establishes `l` must support `l` by a chain of such
steps ending at a literal true in the initial state (each step is supported by an earlier write,
so the chain exists and is finite).  Chains give valid plans, and among all chains one of length
at most `2n` exists, because there are only `2n` literals: the iterative closure of the literals
true initially stabilises within `2n` rounds.
-/
namespace Strips11

namespace Witness

open Classical

variable {n : ℕ}

/-- `p` writes `l`: some action of the task has precondition `p` and effect `l`. -/
def WritesTo (T : Task (Fin n)) (p l : Lit (Fin n)) : Prop := (⟨p, l⟩ : Action (Fin n)) ∈ T.acts

theorem writesTo_self {T : Task (Fin n)} {a : Action (Fin n)} (ha : a ∈ T.acts) :
    WritesTo T a.pre a.eff := ha

/-- The literals reachable from the literals true in `s` in at most `m` support steps. -/
noncomputable def reachSet (T : Task (Fin n)) (s : State (Fin n)) : ℕ → Finset (Lit (Fin n))
  | 0 => Finset.univ.filter (fun l => s.Sat l)
  | m + 1 => reachSet T s m ∪
      Finset.univ.filter (fun l => ∃ p ∈ reachSet T s m, WritesTo T p l)

theorem reachSet_zero (T : Task (Fin n)) (s : State (Fin n)) (l : Lit (Fin n)) :
    l ∈ reachSet T s 0 ↔ s.Sat l := by
  simp [reachSet]

theorem reachSet_succ (T : Task (Fin n)) (s : State (Fin n)) (m : ℕ) (l : Lit (Fin n)) :
    l ∈ reachSet T s (m + 1) ↔
      l ∈ reachSet T s m ∨ ∃ p ∈ reachSet T s m, WritesTo T p l := by
  simp [reachSet]

theorem reachSet_mono (T : Task (Fin n)) (s : State (Fin n)) :
    ∀ m : ℕ, reachSet T s m ⊆ reachSet T s (m + 1) := by
  intro m l hl
  rw [reachSet_succ]
  exact Or.inl hl

theorem reachSet_mono_le (T : Task (Fin n)) (s : State (Fin n)) :
    ∀ {m m' : ℕ}, m ≤ m' → reachSet T s m ⊆ reachSet T s m' := by
  intro m m' h
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact subset_trans ih (reachSet_mono T s _)

theorem writesTo_step (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ} {p l : Lit (Fin n)}
    (hp : p ∈ reachSet T s m) (hw : WritesTo T p l) : l ∈ reachSet T s (m + 1) := by
  rw [reachSet_succ]
  exact Or.inr ⟨p, hp, hw⟩

/-- The closure operator is monotone in the seed set. -/
theorem clo_mono (T : Task (Fin n)) {A B : Finset (Lit (Fin n))} (h : A ⊆ B) :
    (Finset.univ.filter (fun l => ∃ p ∈ A, WritesTo T p l)) ⊆
      (Finset.univ.filter (fun l => ∃ p ∈ B, WritesTo T p l)) := by
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  obtain ⟨p, hp, hw⟩ := hl
  exact ⟨p, h hp, hw⟩

/-- Two states that agree off a literal's variable and both assign that variable the
literal's value coincide (state-level form used for support steps). -/
theorem lit_eq_of_sat_set {s : State (Fin n)} {a : Action (Fin n)} {l : Lit (Fin n)}
    (h : (s.set a.eff).Sat l) (hv : l.var = a.eff.var) : l = a.eff := by
  have h1 : (s.set a.eff) l.var = l.val := h
  rw [hv, State.set_same] at h1
  exact lit_eq_of_var_val hv h1.symm

/-- A chain of support steps gives a valid plan of the same length establishing `l`. -/
theorem plan_of_reach (T : Task (Fin n)) (s : State (Fin n)) :
    ∀ (m : ℕ) (l : Lit (Fin n)), l ∈ reachSet T s m →
      ∃ π : List (Action (Fin n)), T.Valid s π ∧ (run s π).Sat l ∧ π.length ≤ m := by
  intro m
  induction m with
  | zero =>
    intro l hl
    refine ⟨[], trivial, ?_, by simp⟩
    rw [reachSet_zero] at hl
    exact hl
  | succ m ih =>
    intro l hl
    rw [reachSet_succ] at hl
    rcases hl with hl | ⟨p, hp, hw⟩
    · obtain ⟨π, hv, hs, hlen⟩ := ih l hl
      exact ⟨π, hv, hs, by omega⟩
    · obtain ⟨π, hv, hs, hlen⟩ := ih p hp
      have hamem : (⟨p, l⟩ : Action (Fin n)) ∈ T.acts := hw
      have hpre : (run s π).Sat (⟨p, l⟩ : Action (Fin n)).pre := hs
      refine ⟨π ++ [⟨p, l⟩], (valid_concat_last T s π _).2 ⟨hv, hamem, hpre⟩, ?_, ?_⟩
      · rw [run_concat_last]
        exact State.sat_set (run s π) (⟨p, l⟩ : Action (Fin n)).eff
      · simp only [List.length_append, List.length_singleton]
        omega

/-- A valid plan that establishes `l` supports `l` by a chain from a literal true at the start. -/
theorem reach_of_plan (T : Task (Fin n)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))) (l : Lit (Fin n)),
      T.Valid s π → (run s π).Sat l → ∃ m, l ∈ reachSet T s m := by
  intro s π
  induction π generalizing s with
  | nil =>
    intro l _ hs
    exact ⟨0, by rw [reachSet_zero]; simpa [run] using hs⟩
  | cons a rest ih =>
    intro l hv hs
    obtain ⟨hamem, hpre, hvrest⟩ := hv
    have hs' : (run (step s a) rest).Sat l := hs
    obtain ⟨m, hm⟩ := ih (step s a) l hvrest hs'
    -- every literal true after the first step is in round one from `s`
    have hseed : ∀ l' : Lit (Fin n), (step s a).Sat l' → l' ∈ reachSet T s 1 := by
      intro l' hl'
      by_cases hvar : l'.var = a.eff.var
      · have hl'eq : l' = a.eff := lit_eq_of_sat_set hl' hvar
        subst hl'eq
        exact writesTo_step T s (m := 0) (by rw [reachSet_zero]; exact hpre)
          (writesTo_self hamem)
      · have h2 : s.Sat l' := by
          have h3 : (step s a) l'.var = l'.val := hl'
          simp only [step] at h3
          simp only [State.Sat]
          rwa [State.set_other s a.eff hvar] at h3
        rw [reachSet_succ]
        exact Or.inl (by rw [reachSet_zero]; exact h2)
    -- monotone transfer: round `m` from the new state is inside round `m+1` from `s`
    have htransfer : ∀ m, reachSet T (step s a) m ⊆ reachSet T s (m + 1) := by
      intro m
      induction m with
      | zero =>
        intro l' hl'
        exact hseed l' ((reachSet_zero T (step s a) l').1 hl')
      | succ k ihk =>
        intro l' hl'
        rw [reachSet_succ] at hl' ⊢
        rcases hl' with hl' | ⟨p, hp, hw⟩
        · exact Or.inl (ihk hl')
        · exact Or.inr ⟨p, ihk hp, hw⟩
    exact ⟨m + 1, htransfer m hm⟩

/-- The number of literals is `2n`. -/
theorem card_lit (n : ℕ) : Fintype.card (Lit (Fin n)) = 2 * n := by
  have e : Lit (Fin n) ≃ Fin n × Bool :=
    { toFun := fun l => (l.var, l.val)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun l => by cases l; rfl
      right_inv := fun p => by cases p; rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem reachSet_card_le (T : Task (Fin n)) (s : State (Fin n)) (m : ℕ) :
    (reachSet T s m).card ≤ 2 * n := by
  calc (reachSet T s m).card ≤ Fintype.card (Lit (Fin n)) := Finset.card_le_univ _
    _ = 2 * n := card_lit n

/-- The closure stabilises within `2n` rounds. -/
theorem reachSet_stabilises (T : Task (Fin n)) (s : State (Fin n)) :
    reachSet T s (2 * n) = reachSet T s (2 * n + 1) := by
  by_contra hne
  -- if the closure is not stable at round `2n`, every earlier round was strictly larger
  have hstrict : ∀ k ≤ 2 * n, reachSet T s k ≠ reachSet T s (k + 1) := by
    intro k hk
    by_contra heq
    apply hne
    -- stability at `k` propagates
    have hprop : ∀ j, k ≤ j → j ≤ 2 * n + 1 → reachSet T s j = reachSet T s k := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; rfl
      | succ i hi ih =>
        intro _
        have hii : reachSet T s i = reachSet T s k := ih (by omega)
        have hstep : reachSet T s (i + 1) = reachSet T s i := by
          apply Finset.ext
          intro l
          rw [reachSet_succ, hii]
          exact (reachSet_succ T s k l).symm.trans (by rw [heq])
        rw [hstep, hii]
    rw [hprop (2 * n) (by omega) (by omega), hprop (2 * n + 1) (by omega) (by omega)]
  -- strict monotonicity forces the cardinality above `2n`
  have hcard : ∀ k ≤ 2 * n + 1, k ≤ (reachSet T s k).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ i ih =>
      intro _
      have h1 : (reachSet T s i).card < (reachSet T s (i + 1)).card := by
        have hsub : reachSet T s i ⊆ reachSet T s (i + 1) := reachSet_mono T s i
        have hne' : reachSet T s i ≠ reachSet T s (i + 1) := hstrict i (by omega)
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne'⟩)
      have h2 := ih (by omega)
      omega
  have := hcard (2 * n + 1) (by omega)
  have := reachSet_card_le T s (2 * n + 1)
  omega

/-- Every reachable literal is reached within `2n` rounds. -/
theorem reachSet_le_two_n (T : Task (Fin n)) (s : State (Fin n)) {m : ℕ} {l : Lit (Fin n)}
    (hl : l ∈ reachSet T s m) : l ∈ reachSet T s (2 * n) := by
  by_cases h : m ≤ 2 * n
  · exact reachSet_mono_le T s h hl
  · -- beyond `2n` the sequence is constant
    have hconst : ∀ j, 2 * n ≤ j → reachSet T s j = reachSet T s (2 * n) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ i hi ih =>
        have hstep : reachSet T s (i + 1) = reachSet T s i := by
          apply Finset.ext
          intro l
          rw [reachSet_succ, ih]
          exact (reachSet_succ T s (2 * n) l).symm.trans (by rw [reachSet_stabilises])
        rw [hstep, ih]
    rw [hconst m (by omega)] at hl
    exact hl

/-- **A goal with at most one literal costs at most `2n` steps.** -/
theorem minLen_le_two_n_of_goal_card_le_one {T : Task (Fin n)} (hsol : T.Solvable)
    (hgoal : T.goal.card ≤ 1) : minLen T ≤ 2 * n := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
  have hsub : ∀ a ∈ T.goal, ∀ b ∈ T.goal, a = b := Finset.card_le_one.1 hgoal
  rcases Finset.eq_empty_or_nonempty T.goal with hemp | ⟨l, hl⟩
  · -- empty goal: the empty plan solves
    have hz : T.Solves [] := by
      refine ⟨trivial, fun x hx => ?_⟩
      rw [hemp] at hx
      exact absurd hx (by simp)
    have h0 : minLen T ≤ 0 := by simpa using minLen_le hz
    omega
  · -- one goal literal
    have hsingle : T.goal = {l} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hl, ?_⟩
      intro x hx
      exact hsub x hx l hl
    obtain ⟨m, hm⟩ := reach_of_plan T T.init π l hπ.1 (hπ.2 l hl)
    have hm' : l ∈ reachSet T T.init (2 * n) := reachSet_le_two_n T T.init hm
    obtain ⟨π', hv', hs', hlen'⟩ := plan_of_reach T T.init (2 * n) l hm'
    have hsolves : T.Solves π' := by
      refine ⟨hv', fun x hx => ?_⟩
      rw [hsingle] at hx
      rw [Finset.mem_singleton] at hx
      rwa [hx]
    have := minLen_le hsolves
    omega

#print axioms minLen_le_two_n_of_goal_card_le_one

end Witness

end Strips11
