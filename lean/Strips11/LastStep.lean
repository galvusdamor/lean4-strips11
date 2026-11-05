/-
The last step of a shortest plan: where the deletion-increment residual lives.

The machine-checked residual `GRne C` (deletion chain) asks: for every solvable task with a
nonempty goal, is there a goal literal `l` with  `minLen T <= minLen (T - l) + C * n`?
Two cheap cases are already machine-checked (`Bounds.minLen_le_succ_of_usable_producer`):
a goal literal whose producer reads *another goal literal* costs one step, and (this file)
one whose producer reads its own twin (a flip arc) costs one step.

This file proves that these two cases are the *only* ones that can be cheap along the last step
of a shortest plan, and that the remaining case has a shape:

* `last_eff_mem_goal`   the last action of a shortest plan writes a goal literal;
* `last_pre_trichotomy` its precondition is a goal literal, or its own twin, or a literal on a
                        variable that carries no goal literal at all (the *helper* case);
* `increment_le_one_or_helper`
      for every solvable task with nonempty goal, EITHER some goal literal is deleted at
      increment at most one, OR some shortest plan ends with an action whose precondition
      variable is not a goal variable.  So the residual `GRne C` is exactly the statement that
      the helper case is cheap.

Also, a reduction that pins the extremal regime:

* `polyPlans_iff_totalGoal`: the small-solution hypothesis is *equivalent* to its restriction to
  total goals (goals naming every variable).  So a polynomial bound may be proved under
  `forall v, exists b, (v,b) in goal`, which is where every known extremal family lives.

No `sorry`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Strips11.Bounds
import Strips11.HoleBound

namespace Strips11

open Strips11.Witness
open Classical

namespace LastStep

variable {n : ℕ}

/-! ### Toolbook: appending a single action -/

theorem run_concat (s : State (Fin n)) (σ : List (Action (Fin n))) (a : Action (Fin n)) :
    run s (σ ++ [a]) = step (run s σ) a := by
  rw [Bounds.run_append]
  rfl

theorem valid_concat (T : Task (Fin n)) (s : State (Fin n)) (σ : List (Action (Fin n)))
    (a : Action (Fin n)) :
    T.Valid s (σ ++ [a]) ↔ T.Valid s σ ∧ a ∈ T.acts ∧ (run s σ).Sat a.pre := by
  rw [Bounds.valid_append]
  simp [Task.Valid]

/-- Every nonempty list is an append of a singleton. -/
theorem exists_append_singleton : ∀ (l : List (Action (Fin n))), l ≠ [] →
    ∃ (σ : List (Action (Fin n))) (a : Action (Fin n)), l = σ ++ [a]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: t, _ => by
      obtain ⟨σ, x, hσ⟩ := exists_append_singleton (b :: t) (by simp)
      exact ⟨a :: σ, x, by rw [hσ]; rfl⟩

/-- A literal is the complement of another on the same variable exactly when they differ. -/
theorem val_eq_not_of_ne {l₁ l₂ : Lit (Fin n)} (h : l₁.var = l₂.var) (hne : l₁ ≠ l₂) :
    l₁.val = !l₂.val := by
  obtain ⟨v₁, b₁⟩ := l₁
  obtain ⟨v₂, b₂⟩ := l₂
  simp only at h hne
  subst h
  cases b₁ <;> cases b₂ <;> simp_all

/-- A state that does not satisfy `l` satisfies the twin of `l`. -/
theorem sat_twin_of_not_sat {z : State (Fin n)} {l : Lit (Fin n)} (h : ¬ z.Sat l) :
    z l.var = !l.val := by
  have h1 : z l.var ≠ l.val := h
  cases hv : l.val <;> cases hz : z l.var <;> simp_all

/-- Literals are determined by their variable and value. -/
theorem lit_eq_of_var_val {l₁ l₂ : Lit (Fin n)} (h1 : l₁.var = l₂.var) (h2 : l₁.val = l₂.val) :
    l₁ = l₂ := by
  obtain ⟨v₁, b₁⟩ := l₁
  obtain ⟨v₂, b₂⟩ := l₂
  simp_all

/-! ### The last action of a shortest plan -/

/-- **The last action of a shortest plan writes a goal literal.**  Otherwise the prefix already
solves the task and the plan is not shortest. -/
theorem last_eff_mem_goal {T : Task (Fin n)} {σ : List (Action (Fin n))} {a : Action (Fin n)}
    (hπ : T.Solves (σ ++ [a])) (hmin : (σ ++ [a]).length = minLen T) :
    a.eff ∈ T.goal := by
  by_contra hnot
  have hval : T.Valid T.init σ := ((valid_concat T T.init σ a).1 hπ.1).1
  have hgoal : ∀ m ∈ T.goal, (run T.init σ).Sat m := by
    intro m hm
    have h1 : (step (run T.init σ) a) m.var = m.val := by
      have := hπ.2 m hm
      rwa [run_concat] at this
    by_cases hvar : m.var = a.eff.var
    · exfalso
      apply hnot
      have h2 : (step (run T.init σ) a) a.eff.var = a.eff.val := State.sat_set _ _
      rw [hvar] at h1
      have hmeq : m = a.eff := lit_eq_of_var_val hvar (by rw [← h1, h2])
      exact hmeq ▸ hm
    · rw [step, State.set_other _ _ hvar] at h1
      exact h1
  have hle := minLen_le (⟨hval, hgoal⟩ : T.Solves σ)
  have hlen : (σ ++ [a]).length = σ.length + 1 := by simp
  omega

/-- **The last action of a shortest plan is not a no-op.** -/
theorem last_pre_ne_eff {T : Task (Fin n)} {σ : List (Action (Fin n))} {a : Action (Fin n)}
    (hπ : T.Solves (σ ++ [a])) (hmin : (σ ++ [a]).length = minLen T) :
    a.pre ≠ a.eff := by
  intro h
  have hpre : (run T.init σ).Sat a.pre := ((valid_concat T T.init σ a).1 hπ.1).2.2
  have hrun : run T.init (σ ++ [a]) = run T.init σ := by
    rw [run_concat, step, ← h, State.set_eq_self hpre]
  have hval : T.Valid T.init σ := ((valid_concat T T.init σ a).1 hπ.1).1
  have hgoal : ∀ m ∈ T.goal, (run T.init σ).Sat m := by
    intro m hm
    have h1 : (run T.init (σ ++ [a])).Sat m := hπ.2 m hm
    rwa [hrun] at h1
  have hle := minLen_le (⟨hval, hgoal⟩ : T.Solves σ)
  have hlen : (σ ++ [a]).length = σ.length + 1 := by simp
  omega

/-- **Trichotomy for the precondition of the last action.**  It is a goal literal, or it is the
twin of the effect (a flip arc), or its variable carries no goal literal at all (the helper
case).  The fourth combinatorial possibility — the *wrong value* of another goal variable — is
excluded, because that variable would still be wrong in the final state. -/
theorem last_pre_trichotomy {T : Task (Fin n)} {σ : List (Action (Fin n))} {a : Action (Fin n)}
    (hπ : T.Solves (σ ++ [a])) (_hmin : (σ ++ [a]).length = minLen T) :
    a.pre ∈ T.goal ∨ a.pre.var = a.eff.var ∨ ∀ m ∈ T.goal, m.var ≠ a.pre.var := by
  by_cases hhelp : ∀ m ∈ T.goal, m.var ≠ a.pre.var
  · exact Or.inr (Or.inr hhelp)
  · have hex : ∃ m, m ∈ T.goal ∧ m.var = a.pre.var := by
      by_contra hc
      exact hhelp (fun m hm hme => hc ⟨m, hm, hme⟩)
    obtain ⟨m, hm, hvar⟩ := hex
    by_cases hmeq : m = a.pre
    · exact Or.inl (hmeq ▸ hm)
    · by_cases hveq : m.var = a.eff.var
      · exact Or.inr (Or.inl (by rw [← hvar, hveq]))
      · exfalso
        have hpre : (run T.init σ) a.pre.var = a.pre.val :=
          ((valid_concat T T.init σ a).1 hπ.1).2.2
        have hm' : (step (run T.init σ) a) m.var = m.val := by
          have := hπ.2 m hm
          rwa [run_concat] at this
        rw [step, State.set_other _ _ hveq] at hm'
        rw [hvar, hpre] at hm'
        have hvalne : m.val ≠ a.pre.val := by
          intro hv
          exact hmeq (lit_eq_of_var_val hvar hv)
        exact hvalne hm'.symm

/-! ### The flip case costs one step -/

/-- **A flip arc costs one step.**  If some action reads the twin of `l` and writes `l`, then
deleting `l` from the goal shortens a shortest plan by at most one: any state satisfying the
other goal literals either already satisfies `l`, or has `l`'s variable wrong, in which case the
flip arc applies and only ever writes `l`'s variable. -/
theorem minLen_le_succ_of_flip {T : Task (Fin n)} {l : Lit (Fin n)} (hl : l ∈ T.goal)
    {a : Action (Fin n)} (ha : a ∈ T.acts) (heff : a.eff = l) (hvar : a.pre.var = l.var)
    (hne : a.pre ≠ l) (hcons : ∀ m ∈ T.goal, m.var = l.var → m = l) :
    minLen T ≤ minLen (restrictTask T l) + 1 := by
  refine Bounds.minLen_le_of_repair T l hl 1 (fun z hz => ?_)
  by_cases hsat : z.Sat l
  · refine ⟨[], trivial, by simp, hsat, ?_⟩
    intro m hm hml
    change z.Sat m
    exact hz m hm hml
  · have hpre : z.Sat a.pre := by
      have h1 : a.pre.val = !l.val := val_eq_not_of_ne hvar hne
      have h2 : z l.var = !l.val := sat_twin_of_not_sat hsat
      show z a.pre.var = a.pre.val
      rw [hvar, h2, h1]
    have hstep : run z [a] = z.set l := by
      rw [show run z [a] = step z a from rfl, step, heff]
    refine ⟨[a], ⟨ha, hpre, trivial⟩, by simp, ?_, ?_⟩
    · rw [hstep]
      exact State.sat_set z l
    · intro m hm hml
      rw [hstep]
      have hvarne : m.var ≠ l.var := by
        intro h
        exact hml (hcons m hm h)
      show (z.set l) m.var = m.val
      rw [State.set_other _ _ hvarne]
      exact hz m hm hml

/-! ### The dichotomy -/

/-- **The residual, localised to the last step.**  For every solvable task with nonempty goal,
either some goal literal is deleted at increment at most one, or there is a shortest plan whose
last action reads a literal on a variable that carries no goal literal.  So `GRne C` is exactly
the statement that the helper case is cheap. -/
theorem increment_le_one_or_helper (T : Task (Fin n)) (hT : T.Solvable) (hne : T.goal.Nonempty) :
    (∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + 1) ∨
      (∃ (σ : List (Action (Fin n))) (a : Action (Fin n)),
        T.Solves (σ ++ [a]) ∧ (σ ++ [a]).length = minLen T ∧
          ∀ m ∈ T.goal, m.var ≠ a.pre.var) := by
  rcases Nat.eq_zero_or_pos (minLen T) with h0 | hpos
  · obtain ⟨l, hl⟩ := hne
    exact Or.inl ⟨l, hl, by omega⟩
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    have hne' : π ≠ [] := by rintro rfl; simp at hlen; omega
    obtain ⟨σ, a, rfl⟩ := exists_append_singleton π hne'
    have heff : a.eff ∈ T.goal := last_eff_mem_goal hπ hlen
    have hnoop : a.pre ≠ a.eff := last_pre_ne_eff hπ hlen
    have hcons : ∀ m ∈ T.goal, m.var = a.eff.var → m = a.eff := by
      intro m hm hv
      have h1 : (run T.init (σ ++ [a])) m.var = m.val := hπ.2 m hm
      have h2 : (run T.init (σ ++ [a])) a.eff.var = a.eff.val := by
        have h3 : (step (run T.init σ) a) a.eff.var = a.eff.val := State.sat_set _ _
        rwa [run_concat]
      exact lit_eq_of_var_val hv (by rw [← h1, hv, h2])
    rcases last_pre_trichotomy hπ hlen with hpre | hflip | hhelp
    · have hvarne : a.pre.var ≠ a.eff.var := by
        intro h
        exact hnoop (hcons a.pre hpre h)
      exact Or.inl ⟨a.eff, heff,
        Bounds.minLen_le_succ_of_usable_producer T a.eff heff a
          ((valid_concat T T.init σ a).1 hπ.1).2.1 rfl hpre hvarne hcons⟩
    · exact Or.inl ⟨a.eff, heff, minLen_le_succ_of_flip heff
        ((valid_concat T T.init σ a).1 hπ.1).2.1 rfl hflip hnoop hcons⟩
    · exact Or.inr ⟨σ, a, hπ, hlen, hhelp⟩

/-- **No helper producer => some literal is cheap.**  If every action that produces a goal
literal reads a variable that itself carries a goal literal, then some goal literal is deleted at
increment at most one.  (The helper corner of `increment_le_one_or_helper` is empty.) -/
theorem exists_increment_le_one_of_no_helper (T : Task (Fin n)) (hT : T.Solvable)
    (hne : T.goal.Nonempty)
    (hno : ∀ l ∈ T.goal, ∀ a ∈ T.acts, a.eff = l →
      ∃ b : Bool, (⟨a.pre.var, b⟩ : Lit (Fin n)) ∈ T.goal) :
    ∃ l ∈ T.goal, minLen T ≤ minLen (restrictTask T l) + 1 := by
  rcases increment_le_one_or_helper T hT hne with h | ⟨σ, a, hsol, hmin, hhelp⟩
  · exact h
  · exfalso
    have heff : a.eff ∈ T.goal := last_eff_mem_goal hsol hmin
    have ha : a ∈ T.acts := ((valid_concat T T.init σ a).1 hsol.1).2.1
    obtain ⟨b, hb⟩ := hno a.eff heff a ha rfl
    exact hhelp ⟨a.pre.var, b⟩ hb rfl

/-! ### Where the extremal regime is: total goals suffice -/

/-- A goal is *total* when every variable carries a goal literal. -/
def TotalGoal (T : Task (Fin n)) : Prop := ∀ v : Fin n, ∃ b : Bool, (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal

/-- The task whose goal is the total state `z` (one literal per variable). -/
def fullGoal (T : Task (Fin n)) (z : State (Fin n)) : Task (Fin n) :=
  { T with goal := Finset.univ.image (fun v => (⟨v, z v⟩ : Lit (Fin n))) }

/-- Validity only depends on the action set. -/
theorem valid_of_acts_eq {T T' : Task (Fin n)} (h : T'.acts = T.acts) :
    ∀ {s : State (Fin n)} {l : List (Action (Fin n))}, T.Valid s l → T'.Valid s l := by
  intro s l
  induction l generalizing s with
  | nil => intro _; trivial
  | cons a t ih =>
      intro hv
      exact ⟨by rw [h]; exact hv.1, hv.2.1, ih hv.2.2⟩

/-- **The small-solution hypothesis is equivalent to its restriction to total goals.**  For a
solvable task, the end state of a shortest plan is itself a consistent total goal solved by the
same plan, so every task has a total-goal sibling with the same `minLen`.  Hence a polynomial
bound may be proved assuming the goal names every variable — which is where all known extremal
families live. -/
theorem polyPlans_iff_totalGoal :
    PolyPlans ↔
      ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → TotalGoal T →
        ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ p n := by
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, fun n T hT _ => h n T hT⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, fun n T hT => ?_⟩
    obtain ⟨π, hπ, _hlen⟩ := minLen_spec hT
    set z : State (Fin n) := run T.init π with hz
    set T' : Task (Fin n) := fullGoal T z with hT'
    have hacts : T'.acts = T.acts := rfl
    have hvalid : T'.Valid T.init π := valid_of_acts_eq hacts hπ.1
    have hsolves : T'.Solves π := by
      refine ⟨hvalid, ?_⟩
      intro m hm
      have hm' : m ∈ (Finset.univ.image (fun v => (⟨v, z v⟩ : Lit (Fin n)))) := hm
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hm'
      rw [← hv]
      show (run T.init π) v = z v
      rw [hz]
    have htotal : TotalGoal T' := by
      intro v
      exact ⟨z v, Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩⟩
    obtain ⟨π', hπ', hlen'⟩ := h n T' ⟨π, hsolves⟩ htotal
    have hsub : T.goal ⊆ T'.goal := by
      intro m hm
      refine Finset.mem_image.2 ⟨m.var, Finset.mem_univ _, ?_⟩
      have h1 : z m.var = m.val := hπ.2 m hm
      show (⟨m.var, z m.var⟩ : Lit (Fin n)) = m
      rw [h1]
    have hT' : T.Solves π' := by
      refine ⟨valid_of_acts_eq (T := T') (T' := T) hacts.symm hπ'.1, ?_⟩
      intro m hm
      exact hπ'.2 m (hsub hm)
    have hmin' : minLen T ≤ π'.length := minLen_le hT'
    exact ⟨π', hT', by omega⟩

/-! ### The extreme goals: the maximum over `|G| <= k` is attained at `|G| = k` -/

/-- **Goal-size saturation.**  For every solvable task and every `k` between `|G|` and `n` there is
a task with the *same* initial state, the *same* actions and a goal of exactly `k` literals,
containing the old goal, with the same `minLen`.  Proof: the end state of a shortest plan carries
one literal per variable, so the goal can be extended by literals that the plan already makes
true; extending a goal only makes the task harder, and the same plan still solves it. -/
theorem exists_sibling_of_card (T : Task (Fin n)) (hT : T.Solvable) (k : ℕ)
    (hlo : T.goal.card ≤ k) (hhi : k ≤ n) :
    ∃ T' : Task (Fin n), T'.init = T.init ∧ T'.acts = T.acts ∧ T'.Solvable ∧
      T.goal ⊆ T'.goal ∧ T'.goal.card = k ∧ minLen T' = minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  set z : State (Fin n) := run T.init π with hz
  set S : Finset (Lit (Fin n)) := Finset.univ.image (fun v => (⟨v, z v⟩ : Lit (Fin n))) with hS
  have hScard : S.card = n := by
    rw [hS, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simpa using congrArg Lit.var hab
  have hGS : T.goal ⊆ S := by
    intro m hm
    refine Finset.mem_image.2 ⟨m.var, Finset.mem_univ _, ?_⟩
    have h1 : z m.var = m.val := hπ.2 m hm
    show (⟨m.var, z m.var⟩ : Lit (Fin n)) = m
    rw [h1]
  have hSdiff : (S \ T.goal).card = n - T.goal.card := by
    rw [Finset.card_sdiff_of_subset hGS, hScard]
  have hle : k - T.goal.card ≤ (S \ T.goal).card := by omega
  obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq hle
  have hdisj : Disjoint T.goal t :=
    Finset.disjoint_of_subset_right ht (Finset.sdiff_disjoint).symm
  have hsub : T.goal ∪ t ⊆ S := Finset.union_subset hGS (ht.trans (Finset.sdiff_subset))
  have hcardU : (T.goal ∪ t).card = k := by
    rw [Finset.card_union_of_disjoint hdisj, htcard]
    omega
  -- every literal of `S` is satisfied by `z`, hence by the end state of `π`
  have hsatS : ∀ m ∈ S, (run T.init π).Sat m := by
    intro m hm
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hm
    rw [← hv]
  set T' : Task (Fin n) := { T with goal := T.goal ∪ t } with hT'def
  have hacts : T'.acts = T.acts := rfl
  have hsolveT' : T'.Solves π :=
    ⟨valid_of_acts_eq (T := T) (T' := T') hacts hπ.1, fun m hm => hsatS m (hsub hm)⟩
  have hcardT' : T'.goal.card = k := hcardU
  have hle1 : minLen T ≤ minLen T' := by
    obtain ⟨π', hπ', hlen'⟩ := minLen_spec ⟨π, hsolveT'⟩
    have hT : T.Solves π' :=
      ⟨valid_of_acts_eq (T := T') (T' := T) hacts.symm hπ'.1,
        fun m hm => hπ'.2 m (Finset.subset_union_left hm)⟩
    have h1 := minLen_le hT
    omega
  have hle2 : minLen T' ≤ minLen T := by
    have h1 := minLen_le hsolveT'
    omega
  exact ⟨T', rfl, rfl, ⟨π, hsolveT'⟩, Finset.subset_union_left, hcardT', by omega⟩

/-- **General form of the hole-regime transfer.**  Any function bounding `minLen` at goal size
exactly `n - 1` bounds it at every goal size `≤ n - 1`. -/
theorem minLen_le_of_goalCard_pred_bound (f : ℕ → ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card = n - 1 → minLen T ≤ f n) :
    ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ n - 1 → minLen T ≤ f n := by
  intro n T hT hcard
  obtain ⟨T', hinit, hacts, hsol, _hsub, hcard', hmin⟩ :=
    exists_sibling_of_card T hT (n - 1) hcard (by omega)
  rw [← hmin]
  exact h n T' hsol hcard'

/-- **The hole regime is decided at `|G| = n - 1`.**  A quadratic bound for goals of exactly
`n - 1` literals gives `HoleBound C` for *all* goals with at most `n - 1` literals: by
`exists_sibling_of_card` every such task has a sibling with `n - 1` goal literals and the same
`minLen`.  So the measured constant only has to be established on the top partial-goal level. -/
theorem holeBound_of_goalCard_pred (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card = n - 1 → minLen T ≤ C * n * n) :
    HoleBound C := by
  intro n T hT hcard
  obtain ⟨T', hinit, hacts, hsol, _hsub, hcard', hmin⟩ :=
    exists_sibling_of_card T hT (n - 1) hcard (by omega)
  rw [← hmin]
  exact h n T' hsol hcard'

/-- **Any bound valid at total goals transfers to all tasks.**  A bound `f n` on `minLen` for
solvable tasks whose goal names every variable is a bound `f n` for *every* solvable task: the end
state `z` of a shortest plan is itself a total goal, and the same plan solves `fullGoal T z`.
So a proof of the small-solution hypothesis may assume `|G| = n` without loss. -/
theorem minLen_le_of_totalGoal_bound (f : ℕ → ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → TotalGoal T → minLen T ≤ f n) :
    ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → minLen T ≤ f n := by
  intro n T hT
  obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
  set z : State (Fin n) := run T.init π with hz
  set T' : Task (Fin n) := fullGoal T z with hT'def
  have hacts : T'.acts = T.acts := rfl
  have hsatS : ∀ m ∈ T'.goal, (run T.init π).Sat m := by
    intro m hm
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hm
    rw [← hv]
  have hsolves : T'.Solves π :=
    ⟨valid_of_acts_eq (T := T) (T' := T') hacts hπ.1, hsatS⟩
  have htot : TotalGoal T' := fun v =>
    ⟨z v, Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hbound : minLen T' ≤ f n := h n T' ⟨π, hsolves⟩ htot
  have hle : minLen T ≤ minLen T' := by
    obtain ⟨π', hπ', hlen'⟩ := minLen_spec ⟨π, hsolves⟩
    have hT' : T.Solves π' :=
      ⟨valid_of_acts_eq (T := T') (T' := T) hacts.symm hπ'.1,
        fun m hm => hπ'.2 m (by
          refine Finset.mem_image.2 ⟨m.var, Finset.mem_univ _, ?_⟩
          have h1 : z m.var = m.val := hπ.2 m hm
          show (⟨m.var, z m.var⟩ : Lit (Fin n)) = m
          rw [h1])⟩
    have h1 := minLen_le hT'
    omega
  omega

end LastStep

end Strips11
