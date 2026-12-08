/-
  COMPOSITION AT A READ-ONLY INTERFACE, AND UNSOLVABILITY CERTIFICATES
  (swarm smw53onkt, member m12; addendum 160).

      Interface.minLen_add_of_readOnly :
        every action's literals lie inside X or inside Y, no action WRITES `X ∩ Y`, goal on `X ∪ Y`,
        T solvable  ==>  minLen T = minLen (T|X) + minLen (T|Y),
      with `|X ∩ Y|` ARBITRARY.  This generalises `SumTask.minLen_sum` (the `X ∩ Y = empty` case):
      a shared interface is harmless as long as nothing writes it, because the two sides' actions
      commute.  `Interface.minLen_le_add_of_plans` is the explicit upper half.

  The companion `NoTruth` block gives three reusable unsolvability certificates:
        not_solvable_of_needsTrue : all-false start + no action turns a false guard into a true
                                    effect  ==>  no positive goal literal is ever reachable;
        not_solvable_of_fixed     : an unwritten variable keeps its start value;
        laneTask_not_solvable     : the engine's token lane is unsolvable at every length.

  LIMITS, stated because they are what make this a route closure rather than a bound:
  * only the SUFFICES direction of "a shared interface is harmless iff nothing writes it" is
    proved; the converse is not.
  * The theorem says nothing about a WRITTEN interface, and that is the case the extremal families
    are in.  Exhaustive censuses (m12, independently reproduced by the assistant with its own
    enumerator and projected-task construction) find 6 faithful non-trivial splits of `Path6` with
    `|I| <= 3` and 14/30/52 of the engine at `n = 7/8/9` with `|I| <= 2`, and **0** of them have
    both halves solvable -- but "faithful" means no action straddles `X` and `Y`, which is exactly
    the restriction the open case removes.
  * The statements are about `SumTask.minLen` on an arbitrary variable type `V`, not the tree's
    `Witness.minLen` on `Fin n`; transporting them is not done here (same status as `minLen_sum`).

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Sum2

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Strips11
namespace Interface

open Classical

variable {V : Type u} [DecidableEq V]

/-! ## Agreement of states on a variable set -/

/-- Two states agree on the variables of `S`. -/
def Agree (s t : State V) (S : Finset V) : Prop := ∀ v ∈ S, s v = t v

theorem agree_refl (s : State V) (S : Finset V) : Agree s s S := fun _ _ => rfl

theorem Agree.symm {s t : State V} {S : Finset V} (h : Agree s t S) : Agree t s S :=
  fun v hv => (h v hv).symm

theorem Agree.trans {s t r : State V} {S : Finset V} (h₁ : Agree s t S) (h₂ : Agree t r S) :
    Agree s r S := fun v hv => (h₁ v hv).trans (h₂ v hv)

/-- Satisfying a literal only depends on the value of its variable. -/
theorem sat_congr {s t : State V} {S : Finset V} (h : Agree s t S) {l : Lit V}
    (hl : l.var ∈ S) : (s.Sat l ↔ t.Sat l) := by
  show s l.var = l.val ↔ t l.var = l.val
  rw [h l.var hl]

/-- One step never changes the values of the variables outside its effect variable. -/
theorem agree_step_self {s : State V} {S : Finset V} {a : Action V} (he : a.eff.var ∉ S) :
    Agree s (step s a) S := by
  intro v hv
  have hne : v ≠ a.eff.var := fun h' => he (h' ▸ hv)
  show s v = (step s a) v
  simp only [step, State.set, hne, if_false]

theorem agree_step_in {s t : State V} {S : Finset V} (h : Agree s t S) {a : Action V}
    (he : a.eff.var ∈ S) : Agree (step s a) (step t a) S := by
  intro v hv
  by_cases h1 : v = a.eff.var
  · subst h1
    simp [step, State.set]
  · have h2 : v ≠ a.eff.var := h1
    show (if v = a.eff.var then a.eff.val else s v) = (if v = a.eff.var then a.eff.val else t v)
    rw [if_neg h1, if_neg h1]
    exact h v hv

theorem agree_step_out {s t : State V} {S : Finset V} (h : Agree s t S) {a : Action V}
    (he : a.eff.var ∉ S) : Agree (step s a) (step t a) S := by
  intro v hv
  have h1 : v ≠ a.eff.var := fun h' => he (h' ▸ hv)
  show (if v = a.eff.var then a.eff.val else s v) = (if v = a.eff.var then a.eff.val else t v)
  rw [if_neg h1, if_neg h1]
  exact h v hv

/-- Agreement on `S` survives a run whose actions never write `S`. -/
theorem agree_run_of_noWrite {s t : State V} {S : Finset V} (h : Agree s t S) :
    ∀ π : List (Action V), (∀ a ∈ π, a.eff.var ∉ S) → Agree (run s π) (run t π) S
  | [], _ => h
  | a :: tl, hw => by
      have hw' : ∀ b ∈ tl, b.eff.var ∉ S := fun b hb => hw b (List.mem_cons_of_mem _ hb)
      exact agree_run_of_noWrite (agree_step_out h (hw a (List.mem_cons_self ..))) tl hw'

/-- Running actions that never write `S` leaves the `S`-values untouched. -/
theorem agree_run_nil {s : State V} {S : Finset V} :
    ∀ (π : List (Action V)), (∀ a ∈ π, a.eff.var ∉ S) → Agree (run s π) s S
  | [], _ => agree_refl s S
  | a :: tl, h => by
      have h' : ∀ b ∈ tl, b.eff.var ∉ S := fun b hb => h b (List.mem_cons_of_mem _ hb)
      exact (agree_run_nil tl h').trans (agree_step_self (h a (List.mem_cons_self ..))).symm

/-- Agreement on `S` survives a run all of whose actions live inside `S`. -/
theorem agree_run {s t : State V} {S : Finset V} :
    ∀ (π : List (Action V)), (∀ a ∈ π, a.pre.var ∈ S ∧ a.eff.var ∈ S) → Agree s t S →
      Agree (run s π) (run t π) S
  | [], _, h => h
  | a :: tl, hl, h => by
      have hl' : ∀ b ∈ tl, b.pre.var ∈ S ∧ b.eff.var ∈ S :=
        fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have ha := hl a (List.mem_cons_self ..)
      exact (agree_run tl hl' (agree_step_in h ha.2)).trans
        (agree_run tl hl' (agree_step_in (agree_refl t S) ha.2))

/-- Validity depends only on the values of the variables the actions touch. -/
theorem valid_of_agree {T : Task V} {s t : State V} {S : Finset V} :
    ∀ (π : List (Action V)), (∀ a ∈ π, a.pre.var ∈ S ∧ a.eff.var ∈ S) → Agree s t S →
      (T.Valid s π ↔ T.Valid t π)
  | [], _, _ => Iff.rfl
  | a :: tl, hl, h => by
      have hl' : ∀ b ∈ tl, b.pre.var ∈ S ∧ b.eff.var ∈ S :=
        fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have ha := hl a (List.mem_cons_self ..)
      have hstep : Agree (step s a) (step t a) S := agree_step_in h ha.2
      have ih := valid_of_agree (T := T) tl hl' hstep
      have hpre := sat_congr h ha.1
      show (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) tl) ↔
        (a ∈ T.acts ∧ t.Sat a.pre ∧ T.Valid (step t a) tl)
      rw [hpre, ih]

/-- Agreement on the projection survives filtering a plan down to the actions inside `S`. -/
theorem agree_run_filter {S : Finset V} (p : Action V → Bool) :
    ∀ (π : List (Action V)) (s : State V),
      (∀ a ∈ π, p a = true → a.pre.var ∈ S ∧ a.eff.var ∈ S) →
      (∀ a ∈ π, p a = false → a.eff.var ∉ S) →
      Agree (run s π) (run s (π.filter p)) S
  | [], s, _, _ => agree_refl s S
  | a :: tl, s, ht, hf => by
      have ht' : ∀ b ∈ tl, p b = true → b.pre.var ∈ S ∧ b.eff.var ∈ S :=
        fun b hb => ht b (List.mem_cons_of_mem _ hb)
      have hf' : ∀ b ∈ tl, p b = false → b.eff.var ∉ S :=
        fun b hb => hf b (List.mem_cons_of_mem _ hb)
      by_cases h : p a = true
      · simp only [List.filter_cons_of_pos h]
        exact agree_run_filter p tl (step s a) ht' hf'
      · have hfalse : p a = false := by simpa using h
        have haeff : a.eff.var ∉ S := hf a (List.mem_cons_self ..) hfalse
        simp only [List.filter_cons_of_neg h]
        have ih := agree_run_filter p tl (step s a) ht' hf'
        have hback : Agree (run (step s a) (tl.filter p)) (run s (tl.filter p)) S := by
          refine agree_run (tl.filter p) ?_ (agree_step_self haeff).symm
          intro b hb
          exact ht b (List.mem_cons_of_mem a (List.mem_of_mem_filter (p := p) (l := tl) hb))
            (List.of_mem_filter hb)
        exact ih.trans hback

end Interface
end Strips11

namespace Strips11
namespace Interface

open Classical

variable {V : Type u} [DecidableEq V]

/-! ## The subtask carried by a variable set -/

/-- The subtask of `T` on the variable set `S`: the actions whose two literals lie inside `S`
and the goal literals on `S`; the initial state is unchanged. -/
def sub (T : Task V) (S : Finset V) : Task V where
  init := T.init
  goal := T.goal.filter (fun l => l.var ∈ S)
  acts := T.acts.filter (fun a => a.pre.var ∈ S ∧ a.eff.var ∈ S)

theorem mem_sub_acts {T : Task V} {S : Finset V} {a : Action V} :
    a ∈ (sub T S).acts ↔ a ∈ T.acts ∧ a.pre.var ∈ S ∧ a.eff.var ∈ S := by
  simp [sub]

theorem mem_sub_goal {T : Task V} {S : Finset V} {l : Lit V} :
    l ∈ (sub T S).goal ↔ l ∈ T.goal ∧ l.var ∈ S := by
  simp [sub]

theorem sub_acts_subset (T : Task V) (S : Finset V) : (sub T S).acts ⊆ T.acts :=
  fun _ ha => (mem_sub_acts.mp ha).1

theorem sub_init (T : Task V) (S : Finset V) : (sub T S).init = T.init := rfl

/-- Validity only gets easier when the action set grows. -/
theorem valid_mono {T T' : Task V} (h : T'.acts ⊆ T.acts) :
    ∀ {s : State V} {π : List (Action V)}, T'.Valid s π → T.Valid s π
  | _, [], _ => trivial
  | s, a :: tl, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      exact ⟨h ha, hp, valid_mono h ht⟩

/-- Validity of the same plan in a subtask, when all its actions live inside the subtask. -/
theorem valid_sub {T : Task V} {S : Finset V} :
    ∀ {s : State V} {π : List (Action V)}, (∀ a ∈ π, a.pre.var ∈ S ∧ a.eff.var ∈ S) →
      T.Valid s π → (sub T S).Valid s π
  | _, [], _, _ => trivial
  | s, a :: tl, hl, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      have ha' := hl a (List.mem_cons_self ..)
      have hl' : ∀ b ∈ tl, b.pre.var ∈ S ∧ b.eff.var ∈ S :=
        fun b hb => hl b (List.mem_cons_of_mem _ hb)
      exact ⟨mem_sub_acts.mpr ⟨ha, ha'⟩, hp, valid_sub hl' ht⟩

/-- Validity survives filtering a plan down to the actions inside `S`, provided the dropped
actions never write `S`. -/
theorem valid_filter {T : Task V} {S : Finset V} (p : Action V → Bool) :
    ∀ {s : State V} {π : List (Action V)},
      (∀ a ∈ π, p a = true → a.pre.var ∈ S ∧ a.eff.var ∈ S) →
      (∀ a ∈ π, p a = false → a.eff.var ∉ S) →
      T.Valid s π → T.Valid s (π.filter p)
  | _, [], _, _, _ => trivial
  | s, a :: tl, ht, hf, hv => by
      obtain ⟨ha, hp, htl⟩ := hv
      have ht' : ∀ b ∈ tl, p b = true → b.pre.var ∈ S ∧ b.eff.var ∈ S :=
        fun b hb => ht b (List.mem_cons_of_mem _ hb)
      have hf' : ∀ b ∈ tl, p b = false → b.eff.var ∉ S :=
        fun b hb => hf b (List.mem_cons_of_mem _ hb)
      by_cases h : p a = true
      · simp only [List.filter_cons_of_pos h]
        exact ⟨ha, hp, valid_filter p ht' hf' htl⟩
      · have hfalse : p a = false := by simpa using h
        have haeff : a.eff.var ∉ S := hf a (List.mem_cons_self ..) hfalse
        simp only [List.filter_cons_of_neg h]
        refine (valid_of_agree (T := T) (tl.filter p) ?_ (agree_step_self haeff)).mpr
          (valid_filter p ht' hf' htl)
        intro b hb
        exact ht b (List.mem_cons_of_mem a (List.mem_of_mem_filter (p := p) (l := tl) hb))
          (List.of_mem_filter hb)

/-- The lengths of the two sides of a filter add up. -/
theorem length_filter_add (p : Action V → Bool) :
    ∀ π : List (Action V), (π.filter p).length + (π.filter (fun a => !p a)).length = π.length
  | [] => rfl
  | a :: tl => by
      have ih := length_filter_add p tl
      by_cases h : p a = true
      · have hneg : (a :: tl).filter (fun b => !p b) = tl.filter (fun b => !p b) := by
          refine List.filter_cons_of_neg (p := fun b => !p b) ?_
          simp [h]
        rw [List.filter_cons_of_pos (p := p) h, hneg, List.length_cons, List.length_cons]
        omega
      · have hfalse : p a = false := by simpa using h
        have hpos : (a :: tl).filter (fun b => !p b) = a :: tl.filter (fun b => !p b) := by
          refine List.filter_cons_of_pos (p := fun b => !p b) ?_
          simp [hfalse]
        rw [List.filter_cons_of_neg (p := p) h, hpos, List.length_cons, List.length_cons]
        omega

/-! ## The read-only interface: the optimum is exactly additive -/

variable {T : Task V} {X Y : Finset V}

/-- Filtering a plan of `T` down to the actions inside `S` gives a plan of the subtask. -/
theorem filter_solves_sub {S : Finset V} (p : Action V → Bool)
    (htrue : ∀ a ∈ T.acts, p a = true → a.pre.var ∈ S ∧ a.eff.var ∈ S)
    (hfalse : ∀ a ∈ T.acts, p a = false → a.eff.var ∉ S)
    {π : List (Action V)} (hπ : T.Solves π) : (sub T S).Solves (π.filter p) := by
  obtain ⟨hv, hg⟩ := hπ
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => SumTask.valid_mem hv a ha
  have ht : ∀ a ∈ π, p a = true → a.pre.var ∈ S ∧ a.eff.var ∈ S :=
    fun a ha => htrue a (hmem a ha)
  have hf : ∀ a ∈ π, p a = false → a.eff.var ∉ S := fun a ha => hfalse a (hmem a ha)
  refine ⟨?_, ?_⟩
  · exact valid_sub (fun a ha => ht a (List.mem_of_mem_filter (p := p) ha)
      (List.of_mem_filter ha)) (valid_filter p ht hf hv)
  · intro l hl
    obtain ⟨hlT, hlS⟩ := mem_sub_goal.mp hl
    have hag := agree_run_filter (S := S) p π T.init ht hf
    exact (sat_congr hag hlS).mp (hg l hlT)

/-- **Upper bound.**  Two plans, one for each half, concatenate into a plan of the whole task,
provided no action crosses between the halves and no action writes the interface. -/
theorem minLen_le_add_of_plans
    (hact : ∀ a ∈ T.acts, (a.pre.var ∈ X ∧ a.eff.var ∈ X) ∨ (a.pre.var ∈ Y ∧ a.eff.var ∈ Y))
    (hI : ∀ a ∈ T.acts, a.eff.var ∉ X ∩ Y)
    (hgoal : ∀ l ∈ T.goal, l.var ∈ X ∨ l.var ∈ Y)
    {π₁ π₂ : List (Action V)} (h₁ : (sub T X).Solves π₁) (h₂ : (sub T Y).Solves π₂) :
    SumTask.minLen T ≤ π₁.length + π₂.length := by
  obtain ⟨hv₁, hg₁⟩ := h₁
  obtain ⟨hv₂, hg₂⟩ := h₂
  have hact₁ : ∀ a ∈ π₁, a ∈ (sub T X).acts := fun a ha => SumTask.valid_mem hv₁ a ha
  have hact₂ : ∀ a ∈ π₂, a ∈ (sub T Y).acts := fun a ha => SumTask.valid_mem hv₂ a ha
  have hmem₁ : ∀ a ∈ π₁, a ∈ T.acts := fun a ha => (mem_sub_acts.mp (hact₁ a ha)).1
  have hmem₂ : ∀ a ∈ π₂, a ∈ T.acts := fun a ha => (mem_sub_acts.mp (hact₂ a ha)).1
  have hl₁ : ∀ a ∈ π₁, a.pre.var ∈ X ∧ a.eff.var ∈ X :=
    fun a ha => (mem_sub_acts.mp (hact₁ a ha)).2
  have hl₂ : ∀ a ∈ π₂, a.pre.var ∈ Y ∧ a.eff.var ∈ Y :=
    fun a ha => (mem_sub_acts.mp (hact₂ a ha)).2
  have hw₁ : ∀ a ∈ π₁, a.eff.var ∉ Y := fun a ha hy =>
    hI a (hmem₁ a ha) (Finset.mem_inter.mpr ⟨(hl₁ a ha).2, hy⟩)
  have hw₂ : ∀ a ∈ π₂, a.eff.var ∉ X := fun a ha hx =>
    hI a (hmem₂ a ha) (Finset.mem_inter.mpr ⟨hx, (hl₂ a ha).2⟩)
  have hvT₁ : T.Valid T.init π₁ := valid_mono (sub_acts_subset T X) hv₁
  have hvT₂ : T.Valid T.init π₂ := valid_mono (sub_acts_subset T Y) hv₂
  have hag₁ : Agree (run T.init π₁) T.init Y := agree_run_nil π₁ hw₁
  have hvT₂' : T.Valid (run T.init π₁) π₂ :=
    (valid_of_agree (T := T) π₂ hl₂ hag₁).mpr hvT₂
  have hplan : T.Solves (π₁ ++ π₂) := by
    refine ⟨(SumTask.valid_append T T.init π₁ π₂).mpr ⟨hvT₁, hvT₂'⟩, ?_⟩
    intro l hl
    rw [SumTask.run_append]
    rcases hgoal l hl with hx | hy
    · have hagX : Agree (run (run T.init π₁) π₂) (run T.init π₁) X := agree_run_nil π₂ hw₂
      exact (sat_congr hagX hx).mpr (hg₁ l (mem_sub_goal.mpr ⟨hl, hx⟩))
    · have hagY : Agree (run (run T.init π₁) π₂) (run T.init π₂) Y := agree_run π₂ hl₂ hag₁
      exact (sat_congr hagY hy).mpr (hg₂ l (mem_sub_goal.mpr ⟨hl, hy⟩))
  simpa [List.length_append] using SumTask.minLen_le hplan

/-- **Lower bound.**  A plan of the whole task splits into a plan of each half, so the two
optima add up to at most the optimum of the whole. -/
theorem le_minLen_add
    (hT : T.Solvable)
    (hact : ∀ a ∈ T.acts, (a.pre.var ∈ X ∧ a.eff.var ∈ X) ∨ (a.pre.var ∈ Y ∧ a.eff.var ∈ Y))
    (hI : ∀ a ∈ T.acts, a.eff.var ∉ X ∩ Y)
    (hgoal : ∀ l ∈ T.goal, l.var ∈ X ∨ l.var ∈ Y) :
    SumTask.minLen (sub T X) + SumTask.minLen (sub T Y) ≤ SumTask.minLen T := by
  obtain ⟨π, hπ, hlen⟩ := SumTask.minLen_spec hT
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => SumTask.valid_mem hπ.1 a ha
  set pX : Action V → Bool := fun a => decide (a.eff.var ∈ X) with hpX
  have hXtrue : ∀ a ∈ T.acts, pX a = true → a.pre.var ∈ X ∧ a.eff.var ∈ X := by
    intro a ha h
    have heffX : a.eff.var ∈ X := of_decide_eq_true h
    rcases hact a ha with ⟨hp, he⟩ | ⟨hp, he⟩
    · exact ⟨hp, he⟩
    · exact absurd (Finset.mem_inter.mpr ⟨heffX, he⟩) (hI a ha)
  have hXfalse : ∀ a ∈ T.acts, pX a = false → a.eff.var ∉ X :=
    fun a _ h => of_decide_eq_false h
  have hYtrue : ∀ a ∈ T.acts, (!pX a) = true → a.pre.var ∈ Y ∧ a.eff.var ∈ Y := by
    intro a ha h
    have h' : pX a = false := by simpa using h
    have heffX : a.eff.var ∉ X := of_decide_eq_false h'
    rcases hact a ha with ⟨hp, he⟩ | ⟨hp, he⟩
    · exact absurd he heffX
    · exact ⟨hp, he⟩
  have hYfalse : ∀ a ∈ T.acts, (!pX a) = false → a.eff.var ∉ Y := by
    intro a ha h hy
    have h' : pX a = true := by simpa using h
    exact hI a ha (Finset.mem_inter.mpr ⟨of_decide_eq_true h', hy⟩)
  have hsolX : (sub T X).Solves (π.filter pX) := filter_solves_sub pX hXtrue hXfalse hπ
  have hsolY : (sub T Y).Solves (π.filter (fun a => !pX a)) :=
    filter_solves_sub (fun a => !pX a) hYtrue hYfalse hπ
  have h₁ := SumTask.minLen_le hsolX
  have h₂ := SumTask.minLen_le hsolY
  have hlen' : (π.filter pX).length + (π.filter (fun a => !pX a)).length = π.length :=
    length_filter_add pX π
  omega

/-- **Read-only interfaces are harmless.**  If every action lies inside one half and no action
writes an interface variable, then the optimum is exactly the sum of the two half-optima — for
an interface of *any* size.  This generalises `SumTask.minLen_sum` (interface empty). -/
theorem minLen_add_of_readOnly
    (hT : T.Solvable)
    (hact : ∀ a ∈ T.acts, (a.pre.var ∈ X ∧ a.eff.var ∈ X) ∨ (a.pre.var ∈ Y ∧ a.eff.var ∈ Y))
    (hI : ∀ a ∈ T.acts, a.eff.var ∉ X ∩ Y)
    (hgoal : ∀ l ∈ T.goal, l.var ∈ X ∨ l.var ∈ Y) :
    SumTask.minLen T = SumTask.minLen (sub T X) + SumTask.minLen (sub T Y) := by
  have hlow := le_minLen_add hT hact hI hgoal
  obtain ⟨π, hπ, hlen⟩ := SumTask.minLen_spec hT
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => SumTask.valid_mem hπ.1 a ha
  set pX : Action V → Bool := fun a => decide (a.eff.var ∈ X) with hpX
  have hXtrue : ∀ a ∈ T.acts, pX a = true → a.pre.var ∈ X ∧ a.eff.var ∈ X := by
    intro a ha h
    have heffX : a.eff.var ∈ X := of_decide_eq_true h
    rcases hact a ha with ⟨hp, he⟩ | ⟨hp, he⟩
    · exact ⟨hp, he⟩
    · exact absurd (Finset.mem_inter.mpr ⟨heffX, he⟩) (hI a ha)
  have hXfalse : ∀ a ∈ T.acts, pX a = false → a.eff.var ∉ X :=
    fun a _ h => of_decide_eq_false h
  have hYtrue : ∀ a ∈ T.acts, (!pX a) = true → a.pre.var ∈ Y ∧ a.eff.var ∈ Y := by
    intro a ha h
    have h' : pX a = false := by simpa using h
    have heffX : a.eff.var ∉ X := of_decide_eq_false h'
    rcases hact a ha with ⟨hp, he⟩ | ⟨hp, he⟩
    · exact absurd he heffX
    · exact ⟨hp, he⟩
  have hYfalse : ∀ a ∈ T.acts, (!pX a) = false → a.eff.var ∉ Y := by
    intro a ha h hy
    have h' : pX a = true := by simpa using h
    exact hI a ha (Finset.mem_inter.mpr ⟨of_decide_eq_true h', hy⟩)
  obtain ⟨π₁, h₁, hl₁⟩ := SumTask.minLen_spec
    ⟨_, filter_solves_sub pX hXtrue hXfalse hπ⟩
  obtain ⟨π₂, h₂, hl₂⟩ := SumTask.minLen_spec
    ⟨_, filter_solves_sub (fun a => !pX a) hYtrue hYfalse hπ⟩
  have hupper := minLen_le_add_of_plans hact hI hgoal h₁ h₂
  rw [hl₁, hl₂] at hupper
  exact le_antisymm hupper hlow

end Interface

/-! ## The interface cannot be written: a copy lane needs a truth to copy -/

/-- The all-false state. -/
def allFalse (V : Type u) : State V := fun _ => false

namespace NoTruth

variable {V : Type u} [DecidableEq V]

/-- An action whose false guards only write false never leaves the all-false state. -/
theorem step_allFalse {a : Action V} (hp : a.pre.val = false → a.eff.val = false)
    (happ : (allFalse V).Sat a.pre) : step (allFalse V) a = allFalse V := by
  have hpre : a.pre.val = false := by
    have h : (allFalse V) a.pre.var = a.pre.val := happ
    have h' : (allFalse V) a.pre.var = false := rfl
    rw [h'] at h
    exact h.symm
  refine State.set_eq_self ?_
  show (allFalse V) a.eff.var = a.eff.val
  rw [hp hpre]
  rfl

/-- From the all-false state, a task with no truth creation only ever reaches the all-false state. -/
theorem run_allFalse {T : Task V} (hinit : T.init = allFalse V)
    (hA : ∀ a ∈ T.acts, a.pre.val = false → a.eff.val = false) :
    ∀ π, T.Valid T.init π → run T.init π = T.init
  | [], _ => rfl
  | a :: tl, hv => by
      obtain ⟨ha, hp, ht⟩ := hv
      have hp' : (allFalse V).Sat a.pre := by rw [← hinit]; exact hp
      have hstep : step T.init a = T.init := by
        rw [hinit]
        exact step_allFalse (hA a ha) hp'
      rw [hstep] at ht
      show run (step T.init a) tl = T.init
      rw [hstep]
      exact run_allFalse hinit hA tl ht

/-- **No truth creation.**  If every action's false guards only write false, then from the
all-false start no goal literal can become true: the task is unsolvable. -/
theorem not_solvable_of_needsTrue {T : Task V} (hinit : T.init = allFalse V)
    (hA : ∀ a ∈ T.acts, a.pre.val = false → a.eff.val = false) {v : V}
    (hg : (⟨v, true⟩ : Lit V) ∈ T.goal) : ¬ T.Solvable := by
  rintro ⟨π, hv, hgoal⟩
  have hrun := run_allFalse hinit hA π hv
  have hsat := hgoal ⟨v, true⟩ hg
  rw [hrun, hinit] at hsat
  exact absurd hsat (by simp [allFalse])

end NoTruth

namespace NoTruth

variable {V : Type u} [DecidableEq V]

/-- **A fixed variable.**  If no action writes `v`, the value of `v` never changes, so a goal
literal on `v` that contradicts the start state is unreachable. -/
theorem not_solvable_of_fixed {T : Task V} {v : V} {b : Bool}
    (hfixed : ∀ a ∈ T.acts, a.eff.var ≠ v) (hg : (⟨v, b⟩ : Lit V) ∈ T.goal)
    (hne : T.init v ≠ b) : ¬ T.Solvable := by
  rintro ⟨π, hv, hgoal⟩
  have hkeep : ∀ (s : State V) (π : List (Action V)), T.Valid s π →
      (∀ a ∈ π, a.eff.var ≠ v) → run s π v = s v := by
    intro s π
    induction π generalizing s with
    | nil => intro _ _; rfl
    | cons a tl ih =>
        intro hval hw
        obtain ⟨ha, hp, ht⟩ := hval
        have hw' : ∀ c ∈ tl, c.eff.var ≠ v := fun c hc => hw c (List.mem_cons_of_mem _ hc)
        have hne' : v ≠ a.eff.var := fun h' => hw a (List.mem_cons_self ..) h'.symm
        show run (step s a) tl v = s v
        rw [ih (step s a) ht hw']
        show (if v = a.eff.var then a.eff.val else s v) = s v
        rw [if_neg hne']
  have hw : ∀ a ∈ π, a.eff.var ≠ v := fun a ha => hfixed a (SumTask.valid_mem hv a ha)
  have hsat : run T.init π v = b := hgoal ⟨v, b⟩ hg
  rw [hkeep T.init π hv hw] at hsat
  exact hne hsat

/-- The engine's token lane of length `L` as a task of its own: cell `i` can copy itself to cell
`i + 1`, the start is all-false, and the goal is that the last cell becomes true. -/
def laneTask (L : ℕ) : Task (Fin (L + 1)) where
  init := fun _ => false
  goal := {(⟨⟨L, Nat.lt_succ_self L⟩, true⟩ : Lit (Fin (L + 1)))}
  acts := ((Finset.univ : Finset (Lit (Fin (L + 1)) × Lit (Fin (L + 1)))).filter
    (fun p => p.1.val = p.2.val ∧ p.1.var.val + 1 = p.2.var.val)).image
    (fun p => (⟨p.1, p.2⟩ : Action (Fin (L + 1))))

/-- **The lane half of the engine's natural cut is unsolvable, at every length.** -/
theorem laneTask_not_solvable (L : ℕ) : ¬ (laneTask L).Solvable := by
  refine not_solvable_of_needsTrue (V := Fin (L + 1)) (T := laneTask L) rfl ?_
    (v := ⟨L, Nat.lt_succ_self L⟩) ?_
  · intro a ha hpre
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hp).2.1 ▸ hpre
  · exact Finset.mem_singleton_self _

end NoTruth

end Strips11

#print axioms Strips11.Interface.minLen_add_of_readOnly
#print axioms Strips11.Interface.minLen_le_add_of_plans
#print axioms Strips11.NoTruth.not_solvable_of_needsTrue
#print axioms Strips11.NoTruth.laneTask_not_solvable
#print axioms Strips11.NoTruth.not_solvable_of_fixed
