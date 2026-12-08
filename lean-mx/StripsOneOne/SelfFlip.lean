import StripsOneOne.PolyK3

/-!
# Removing self-flips

Theorem K assumes that no action has precondition and effect on the same variable.  This is
without loss of generality.  Given a task `T` on `n` variables, `T.sf` is a task on `3n`
variables: the original ones, and a fresh variable `z_x` for every literal `x`, initially false.
* An action `x → y` with `var x ≠ var y` is kept.
* A self-flip `x → ¬x` is replaced by `x → z_x` and `z_x → ¬x`.
* A no-op `x → x` is dropped.

Plans of `T` give plans of `T.sf` (`IsPlan.sf`).  Conversely, plans of `T.sf` project to plans of
`T` that are no longer (`IsPlan.of_sf`): the moves into `z_x` are dropped, and the move `z_x → ¬x`
becomes `x → ¬x` if `x` holds and is dropped otherwise.  `T.sf` has no self-flips (`sf_noflip`).

Consequences:
* `plan_bound_sf`: Theorem K for arbitrary tasks;
* `plan_bound_of_choice_bound`: a polynomial bound on the literal-level choice changes of
  shortest solutions of self-flip-free tasks gives polynomial plans for every STRIPS-1-1 task;
* `plan_bound_K1'`, `plan_bound_K2'`, `plan_bound_K3'`: Corollaries K1–K3 without the self-flip
  hypothesis.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

namespace Lit

/-- An original literal as a literal of the extended task. -/
def emb (l : Lit n) : Lit (3 * n) := (⟨l.1.val, by omega⟩, l.2)

/-- The fresh variable `z_l` of a literal (as its positive literal). -/
def zl (l : Lit n) : Lit (3 * n) := (⟨(if l.2 then n else 2 * n) + l.1.val, by split <;> omega⟩, true)

lemma emb_injective : Function.Injective (emb : Lit n → Lit (3 * n)) := by
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  rw [Fin.ext h1]

lemma zl_injective : Function.Injective (zl : Lit n → Lit (3 * n)) := by
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  simp only [zl, Prod.mk.injEq, Fin.mk.injEq, and_true] at h
  have hv := v.isLt; have hw := w.isLt
  cases b <;> cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  all_goals first
    | omega
    | (rw [Fin.ext (by omega : v.val = w.val)])

lemma emb_var_val (l : Lit n) : (emb l).var.val = l.var.val := rfl

lemma zl_var_val_ge (l : Lit n) : n ≤ (zl l).var.val := by
  unfold zl var; split <;> simp <;> omega

lemma emb_var_val_lt (l : Lit n) : (emb l).var.val < n := l.1.isLt

lemma emb_ne_zl (l l' : Lit n) : emb l ≠ zl l' := fun h => by
  have h1 := emb_var_val_lt l; have h2 := zl_var_val_ge l'
  rw [h] at h1; omega

lemma emb_var_ne_zl_var (l l' : Lit n) : (emb l).var ≠ (zl l').var := fun h => by
  have h1 := emb_var_val_lt l; have h2 := zl_var_val_ge l'
  rw [h] at h1; omega

@[simp] lemma emb_neg (l : Lit n) : (emb l).neg = emb l.neg := rfl

end Lit

open Lit

/-- The projection of an extended state to the original variables. -/
def proj (s : State (3 * n)) : State n := { v | (⟨v.val, by omega⟩ : Fin (3 * n)) ∈ s }

lemma holds_emb {s : State (3 * n)} {l : Lit n} : (emb l).Holds s ↔ l.Holds (proj s) := by
  rcases l with ⟨v, b⟩; simp [emb, Holds, proj]

lemma proj_apply_emb {a : Act n} {a' : Act (3 * n)} (h : a'.eff = emb a.eff) (s : State (3 * n)) :
    proj (a'.apply s) = a.apply (proj s) := by
  rcases a with ⟨p, ⟨v, b⟩⟩; rcases a' with ⟨p', e'⟩
  simp only [emb] at h; subst h
  ext w
  cases b <;> simp [Act.apply, proj, Fin.ext_iff]

lemma proj_apply_zl {a' : Act (3 * n)} {l : Lit n} (h : a'.eff = zl l) (s : State (3 * n)) :
    proj (a'.apply s) = proj s := by
  rcases a' with ⟨p', e'⟩
  simp only at h; subst h
  ext w
  have := w.isLt
  simp only [proj, Act.apply, zl, ite_true, Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]
  constructor
  · rintro (h | h)
    · split at h <;> omega
    · exact h
  · exact Or.inr

/-- Applying an action whose effect already holds does nothing. -/
lemma Act.apply_of_holds {a : Act n} {s : State n} (h : a.eff.Holds s) : a.apply s = s := by
  rcases a with ⟨p, ⟨v, b⟩⟩
  simp only [Holds] at h
  cases b <;> simp_all [Act.apply]

namespace Task

/-- The self-flip-free version of a task. -/
def sf (T : Task n) : Task (3 * n) where
  acts := { a' | ∃ a ∈ T.acts,
    (a.pre.var ≠ a.eff.var ∧ a' = ⟨emb a.pre, emb a.eff⟩) ∨
    (a.eff = a.pre.neg ∧ (a' = ⟨emb a.pre, zl a.pre⟩ ∨ a' = ⟨zl a.pre, emb a.eff⟩)) }
  init := { w | ∃ h : w.val < n, (⟨w.val, h⟩ : Fin n) ∈ T.init }
  goal := T.goal.map ⟨emb, emb_injective⟩
  goal_consistent := by
    intro l hl
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hl ⊢
    rintro ⟨l', hl', he⟩
    obtain ⟨l₀, hl₀, rfl⟩ := hl
    rw [emb_neg] at he
    exact T.goal_consistent l₀ hl₀ (emb_injective he ▸ hl')

lemma proj_init (T : Task n) : proj T.sf.init = T.init := by
  ext v; simp [proj, sf, v.isLt]

/-- `T.sf` has no self-flips. -/
theorem sf_noflip (T : Task n) : ∀ a ∈ T.sf.acts, a.pre.var ≠ a.eff.var := by
  rintro a' ⟨a, -, ⟨hv, rfl⟩ | ⟨-, rfl | rfl⟩⟩
  · intro h; exact hv (Fin.ext (by have := congrArg Fin.val h; simpa [emb, var] using this))
  · exact emb_var_ne_zl_var _ _
  · exact fun h => emb_var_ne_zl_var _ _ h.symm

/-- Executions of `T` lift to executions of `T.sf`. -/
lemma exec_sf {T : Task n} {s t : State n} {π : List (Act n)} (h : T.Exec s π t) :
    ∀ s' : State (3 * n), proj s' = s → ∃ π' t', T.sf.Exec s' π' t' ∧ proj t' = t := by
  induction h with
  | nil s => exact fun s' hs => ⟨[], s', .nil _, hs⟩
  | @cons a s as t ha hpre _ ih =>
    intro s' hs
    by_cases hv : a.pre.var ≠ a.eff.var
    · obtain ⟨π', t', hex, ht⟩ := ih ((⟨emb a.pre, emb a.eff⟩ : Act (3 * n)).apply s')
        (by rw [proj_apply_emb rfl, hs])
      exact ⟨_, t', .cons ⟨a, ha, Or.inl ⟨hv, rfl⟩⟩ (holds_emb.2 (hs ▸ hpre)) hex, ht⟩
    · rcases eq_or_eq_neg_of_var_eq (not_not.1 hv) with he | he
      · -- a no-op
        exact ih s' (by rw [hs, Act.apply_of_holds (he ▸ hpre)])
      · let a₁ : Act (3 * n) := ⟨emb a.pre, zl a.pre⟩
        let a₂ : Act (3 * n) := ⟨zl a.pre, emb a.eff⟩
        have h1 : proj (a₁.apply s') = s := by rw [proj_apply_zl rfl, hs]
        obtain ⟨π', t', hex, ht⟩ := ih (a₂.apply (a₁.apply s')) (by rw [proj_apply_emb rfl, h1])
        refine ⟨a₁ :: a₂ :: π', t', .cons ⟨a, ha, Or.inr ⟨he, Or.inl rfl⟩⟩
          (holds_emb.2 (hs ▸ hpre)) (.cons ⟨a, ha, Or.inr ⟨he, Or.inr rfl⟩⟩
          (Act.eff_holds_apply a₁ s') hex), ht⟩

/-- Executions of `T.sf` project to executions of `T` that are no longer. -/
lemma exec_of_sf {T : Task n} {s' t' : State (3 * n)} {π' : List (Act (3 * n))}
    (h : T.sf.Exec s' π' t') : ∃ π, T.Exec (proj s') π (proj t') ∧ π.length ≤ π'.length := by
  induction h with
  | nil s => exact ⟨[], .nil _, le_refl _⟩
  | @cons a' s' as t' ha hpre _ ih =>
    obtain ⟨π, hex, hlen⟩ := ih
    obtain ⟨a, ha, ⟨-, rfl⟩ | ⟨he, rfl | rfl⟩⟩ := ha
    · rw [proj_apply_emb rfl] at hex
      exact ⟨a :: π, .cons ha (holds_emb.1 hpre) hex, by simp [hlen]⟩
    · rw [proj_apply_zl rfl] at hex
      exact ⟨π, hex, by simp; omega⟩
    · rw [proj_apply_emb rfl] at hex
      by_cases hp : a.pre.Holds (proj s')
      · exact ⟨a :: π, .cons ha hp hex, by simp [hlen]⟩
      · have : a.eff.Holds (proj s') := he ▸ holds_neg_iff.2 hp
        rw [Act.apply_of_holds this] at hex
        exact ⟨π, hex, by simp; omega⟩

lemma goal_sf {T : Task n} {t' : State (3 * n)} :
    (∀ l ∈ T.sf.goal, l.Holds t') ↔ ∀ l ∈ T.goal, l.Holds (proj t') := by
  simp only [sf, Finset.mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, holds_emb]

theorem IsPlan.sf {T : Task n} {π : List (Act n)} (h : T.IsPlan π) : ∃ π', T.sf.IsPlan π' := by
  obtain ⟨t, hex, hg⟩ := h
  obtain ⟨π', t', hex', ht⟩ := exec_sf hex _ T.proj_init
  exact ⟨π', t', hex', goal_sf.2 (ht ▸ hg)⟩

theorem IsPlan.of_sf {T : Task n} {π' : List (Act (3 * n))} (h : T.sf.IsPlan π') :
    ∃ π, T.IsPlan π ∧ π.length ≤ π'.length := by
  obtain ⟨t', hex, hg⟩ := h
  obtain ⟨π, hex', hlen⟩ := exec_of_sf hex
  rw [T.proj_init] at hex'
  exact ⟨π, ⟨_, hex', goal_sf.1 hg⟩, hlen⟩

end Task

/-- **Theorem K for arbitrary tasks.**  A solvable task has a plan of length at most
`(9n + C + 1)·(Q (3n) + 1)`, where `C` is the number of literal-level choice changes of a shortest
solution of the self-flip-free task `T.sf`. -/
theorem plan_bound_sf {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ P₀ ss, IsShortest T.sf P₀ ss ∧ ∃ π', T.IsPlan π' ∧
      π'.length ≤ (3 * (3 * n) + choiceChanges ss + 1) * (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨P₀, ss, h, hplan, hlen⟩ := plan_bound h₁ T.sf_noflip
  obtain ⟨π', hπ', hlen'⟩ := hplan.of_sf
  exact ⟨P₀, ss, h, π', hπ', by simp only [List.length_map] at hlen'; omega⟩

/-- **STRIPS-1-1 ∈ NP reduces to the choice-change bound.**  If the shortest solutions of
self-flip-free tasks have at most `p m` literal-level choice changes (`m` variables), every
solvable task on `n` variables has a plan of length `≤ (9n + p (3n) + 1)·(Q (3n) + 1)`. -/
theorem plan_bound_of_choice_bound (p : ℕ → ℕ)
    (hp : ∀ m (T : Task m) P₀ ss, (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) →
      IsShortest T P₀ ss → choiceChanges ss ≤ p m)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (9 * n + p (3 * n) + 1) * (Q (3 * n) + 1) := by
  obtain ⟨P₀, ss, h, π', hπ', hlen⟩ := plan_bound_sf hπ
  have := hp _ _ P₀ ss T.sf_noflip h
  refine ⟨π', hπ', le_trans hlen (Nat.mul_le_mul_right _ ?_)⟩
  omega

/-- The K1 condition transfers to `T.sf`. -/
lemma sf_det {T : Task n} (hdet : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a = b) :
    ∀ a ∈ T.sf.acts, ∀ b ∈ T.sf.acts, a.pre = b.pre → a = b := by
  rintro a' ⟨a, ha, ha'⟩ b' ⟨b, hb, hb'⟩ hpre
  rcases ha' with ⟨hva, rfl⟩ | ⟨hea, rfl | rfl⟩ <;> rcases hb' with ⟨hvb, rfl⟩ | ⟨heb, rfl | rfl⟩
  all_goals simp only at hpre
  all_goals first
    | exact absurd hpre (emb_ne_zl _ _)
    | exact absurd hpre.symm (emb_ne_zl _ _)
    | skip
  · rw [hdet a ha b hb (emb_injective hpre)]
  · exact absurd (hdet a ha b hb (emb_injective hpre) ▸ hva) (by rw [heb, neg_var]; exact not_not.2 rfl)
  · exact absurd (hdet a ha b hb (emb_injective hpre) ▸ hea) (by
      intro h; apply hvb; rw [h, neg_var])
  · rw [hdet a ha b hb (emb_injective hpre)]
  · have := zl_injective hpre
    rw [hea, heb, this]

/-- Branching in `T.sf` happens only at original literals, and comes from branching in `T`. -/
lemma sf_branch {T : Task n} : ∀ a' ∈ T.sf.acts, ∀ b' ∈ T.sf.acts, a'.pre = b'.pre → a' ≠ b' →
    ∃ a ∈ T.acts, ∃ b ∈ T.acts, a.pre = b.pre ∧ a ≠ b ∧ a'.pre = emb a.pre := by
  rintro a' ⟨a, ha, ha'⟩ b' ⟨b, hb, hb'⟩ hpre hne
  rcases ha' with ⟨hva, rfl⟩ | ⟨hea, rfl | rfl⟩ <;> rcases hb' with ⟨hvb, rfl⟩ | ⟨heb, rfl | rfl⟩
  all_goals simp only at hpre
  all_goals first
    | exact absurd hpre (emb_ne_zl _ _)
    | exact absurd hpre.symm (emb_ne_zl _ _)
    | skip
  · exact ⟨a, ha, b, hb, emb_injective hpre, fun h => hne (by rw [h]), rfl⟩
  · exact ⟨a, ha, b, hb, emb_injective hpre, fun h => hva (by rw [h, heb, neg_var]), rfl⟩
  · exact ⟨a, ha, b, hb, emb_injective hpre, fun h => hvb (by rw [← h, hea, neg_var]), rfl⟩
  · exact ⟨a, ha, b, hb, emb_injective hpre, fun h => hne (by rw [h]), rfl⟩
  · have hp := zl_injective hpre
    exact (hne (by rw [hea, heb, hp])).elim

/-- The K2 condition transfers to `T.sf`. -/
lemma sf_twin {T : Task n}
    (htwin : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → ∀ c ∈ T.acts, c.eff ≠ a.pre.neg) :
    ∀ a ∈ T.sf.acts, ∀ b ∈ T.sf.acts, a.pre = b.pre → a ≠ b → ∀ c ∈ T.sf.acts, c.eff ≠ a.pre.neg := by
  intro a' ha' b' hb' hpre hne c' ⟨c, hc, hc'⟩ heq
  obtain ⟨a, ha, b, hb, hab, hne', hpa⟩ := sf_branch a' ha' b' hb' hpre hne
  rw [hpa, emb_neg] at heq
  rcases hc' with ⟨-, rfl⟩ | ⟨hec, rfl | rfl⟩
  · exact htwin a ha b hb hab hne' c hc (emb_injective heq)
  · exact emb_ne_zl _ _ heq.symm
  · exact htwin a ha b hb hab hne' c hc (emb_injective heq)

/-- Literals of `T.sf` mapped back: `z_x` stands for `¬x`, the literal it leads to. -/
noncomputable def back (T : Task n) (u : Lit (3 * n)) : Lit n :=
  open Classical in
  if h : ∃ l, u = zl l then (Classical.choose h).neg
  else if h' : ∃ l, u = emb l then Classical.choose h' else u.map (fun _ => ⟨0, by
    rcases n with _ | n
    · exact absurd u.1.isLt (by simp)
    · omega⟩) id

lemma back_emb (T : Task n) (l : Lit n) : back T (emb l) = l := by
  have h1 : ¬ ∃ l', emb l = zl l' := fun ⟨l', h⟩ => emb_ne_zl _ _ h
  have h2 : ∃ l', emb l = emb l' := ⟨l, rfl⟩
  simp only [back, h1, h2, dite_false, dite_true]
  exact (emb_injective (Classical.choose_spec h2)).symm

lemma back_zl (T : Task n) (l : Lit n) : back T (zl l) = l.neg := by
  have h1 : ∃ l', zl l = zl l' := ⟨l, rfl⟩
  simp only [back, h1, dite_true]
  rw [← zl_injective (Classical.choose_spec h1)]

lemma reach_back {T : Task n} {u w : Lit (3 * n)} (h : LReach T.sf u w) :
    LReach T (back T u) (back T w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih =>
    refine ih.trans ?_
    obtain ⟨a', ⟨a, ha, ha'⟩, rfl, rfl⟩ := he
    rcases ha' with ⟨-, rfl⟩ | ⟨hea, rfl | rfl⟩
    · simp only [back_emb]; exact Relation.ReflTransGen.single ⟨a, ha, rfl, rfl⟩
    · simp only [back_emb, back_zl]; exact Relation.ReflTransGen.single ⟨a, ha, rfl, hea⟩
    · simp only [back_emb, back_zl, hea]; exact Relation.ReflTransGen.refl

lemma acyclic_sf {T : Task n} {l : Lit n} (h : Acyclic T l) : Acyclic T.sf (emb l) := by
  rintro w ⟨a', ⟨a, ha, ha'⟩, hpre, rfl⟩ hr
  have hr' := reach_back hr
  rw [back_emb] at hr'
  rcases ha' with ⟨-, rfl⟩ | ⟨hea, rfl | rfl⟩
  · simp only at hpre
    simp only [back_emb] at hr'
    exact h _ ⟨a, ha, emb_injective hpre, rfl⟩ hr'
  · simp only at hpre
    rw [back_zl] at hr'
    exact h _ ⟨a, ha, emb_injective hpre, by rw [hea, emb_injective hpre]⟩ hr'
  · exact absurd hpre.symm (emb_ne_zl _ _)

/-- The K3 condition transfers to `T.sf`. -/
lemma sf_K3 {T : Task n}
    (hK3 : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → Acyclic T a.pre.neg) :
    ∀ a ∈ T.sf.acts, ∀ b ∈ T.sf.acts, a.pre = b.pre → a ≠ b → Acyclic T.sf a.pre.neg := by
  intro a' ha' b' hb' hpre hne
  obtain ⟨a, ha, b, hb, hab, hne', hpa⟩ := sf_branch a' ha' b' hb' hpre hne
  rw [hpa, emb_neg]
  exact acyclic_sf (hK3 a ha b hb hab hne')

/-- **Corollary K1**, without the self-flip hypothesis. -/
theorem plan_bound_K1' {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π)
    (hdet : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a = b) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (9 * n + 1) * (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨π₂, h₂, hlen₂⟩ := plan_bound_K1 h₁ T.sf_noflip (sf_det hdet)
  obtain ⟨π', hπ', hlen'⟩ := h₂.of_sf
  exact ⟨π', hπ', by rw [show 9 * n = 3 * (3 * n) by omega]; omega⟩

/-- **Corollary K2**, without the self-flip hypothesis. -/
theorem plan_bound_K2' {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π)
    (htwin : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → ∀ c ∈ T.acts, c.eff ≠ a.pre.neg) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (9 * n + 1) * (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨π₂, h₂, hlen₂⟩ := plan_bound_K2 h₁ T.sf_noflip (sf_twin htwin)
  obtain ⟨π', hπ', hlen'⟩ := h₂.of_sf
  exact ⟨π', hπ', by rw [show 9 * n = 3 * (3 * n) by omega]; omega⟩

/-- **Corollary K3**, without the self-flip hypothesis. -/
theorem plan_bound_K3' {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π)
    (hK3 : ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre = b.pre → a ≠ b → Acyclic T a.pre.neg) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (9 * n + 36 * n * n + 1) * (Q (3 * n) + 1) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨π₂, h₂, hlen₂⟩ := plan_bound_K3 h₁ T.sf_noflip (sf_K3 hK3)
  obtain ⟨π', hπ', hlen'⟩ := h₂.of_sf
  refine ⟨π', hπ', le_trans hlen' (le_trans hlen₂ (Nat.mul_le_mul_right _ ?_))⟩
  nlinarith

end STRIPS.OneOne
