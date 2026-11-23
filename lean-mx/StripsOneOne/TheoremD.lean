import StripsOneOne.PrivateTrack
import StripsOneOne.Restrict

/-!
# Theorem D: without loss of generality the goal is independent (HANDOFF.md §14)

Let `H` be the literal graph restricted to the goal `G` (`Task.GoalArc`).  A set `R ⊆ G` *roots*
the goal (`Task.Roots`) if every goal literal is reachable in `H` from some literal of `R`.
Write `T.withGoal R` for the task with goal `R`.

**Theorem D** (`theoremD`, `theoremD_minLen`):
* every plan for `T` is a plan for `T.withGoal R` (`plan_of_sub`);
* every plan `π` for `T.withGoal R` extends to a plan `π ++ ρ` for `T` with
  `|ρ| ≤ |G \ R|` (`regrow`).

So `T` is solvable iff `T.withGoal R` is, and `L(R) ≤ L(G) ≤ L(R) + |G \ R|` for the shortest plan
lengths.

The proof of `regrow`: after `π`, all of `R` holds.  As long as some goal literal is false, walk
back along its `H`-path from `R` to the first false literal `g`.  Its `H`-predecessor `g'` holds,
so the action `g' → g` is applicable (`exists_frontier`).  It makes `g` true and falsifies no goal
literal: the only goal literal on the variable of `g` is `g` itself, since the goal is consistent
(`goal_holds_apply`).  Each new goal literal costs one action.

**Consequence** (`exists_independent_root`, `wlog_independent`): some root set `R` is *independent*
in the literal graph (no arc between two distinct literals of `R`).  Take a root set of minimal
size: an arc `r₁ → r₂` inside it would make `r₂` redundant.  So without loss of generality the
goal is an independent set of the literal graph.  Theorem D does nothing more to such a goal
(`roots_eq_of_independent`).  Together with Theorem C′ (`PrivateTrack.lean`): if after this
reduction every component of the literal graph has at most one goal literal, the instance is an
MX instance.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

namespace Task

/-- An arc of `H`, the literal graph restricted to the goal. -/
def GoalArc (T : Task n) (l l' : Lit n) : Prop := l ∈ T.goal ∧ l' ∈ T.goal ∧ T.Arc l l'

/-- `R` *roots* the goal: every goal literal is reachable in `H` from some literal of `R`. -/
def Roots (T : Task n) (R : Finset (Lit n)) : Prop :=
  ∀ g ∈ T.goal, ∃ r ∈ R, Relation.ReflTransGen T.GoalArc r g

/-- The goal roots itself. -/
lemma roots_self (T : Task n) : T.Roots T.goal := fun g hg => ⟨g, hg, .refl⟩

/-- A subset of the goal is consistent. -/
lemma consistent_of_subset (T : Task n) {R : Finset (Lit n)} (hR : R ⊆ T.goal) :
    ∀ l ∈ R, l.neg ∉ R := fun l hl hn => T.goal_consistent l (hR hl) (hR hn)

/-- Executions do not depend on the goal. -/
lemma exec_withGoal {T : Task n} {Q : Finset (Lit n)} {hQ : ∀ l ∈ Q, l.neg ∉ Q}
    {s s' : State n} {π : List (Act n)} : (T.withGoal Q hQ).Exec s π s' ↔ T.Exec s π s' := by
  constructor
  · intro h
    induction h with
    | nil s => exact .nil s
    | cons ha hp _ ih => exact .cons ha hp ih
  · intro h
    induction h with
    | nil s => exact .nil s
    | cons ha hp _ ih => exact .cons ha hp ih

open Classical in
/-- The length of a shortest plan (`0` if there is none). -/
noncomputable def minLen (T : Task n) : ℕ :=
  if h : ∃ k, ∃ π, T.IsPlan π ∧ π.length = k then Nat.find h else 0

lemma minLen_spec {T : Task n} (h : ∃ π, T.IsPlan π) : ∃ π, T.IsPlan π ∧ π.length = T.minLen := by
  classical
  obtain ⟨π, hπ⟩ := h
  have h' : ∃ k, ∃ π, T.IsPlan π ∧ π.length = k := ⟨_, π, hπ, rfl⟩
  unfold minLen
  split_ifs
  exact Nat.find_spec h'

lemma minLen_le {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) : T.minLen ≤ π.length := by
  classical
  have h' : ∃ k, ∃ π, T.IsPlan π ∧ π.length = k := ⟨_, π, hπ, rfl⟩
  unfold minLen
  split_ifs
  exact Nat.find_min' h' ⟨π, hπ, rfl⟩

lemma minLen_eq_zero {T : Task n} (h : ¬ ∃ π, T.IsPlan π) : T.minLen = 0 := by
  classical
  have h' : ¬ ∃ k, ∃ π, T.IsPlan π ∧ π.length = k := fun ⟨_, π, hπ, _⟩ => h ⟨π, hπ⟩
  unfold minLen
  split_ifs
  rfl

end Task

/-! ### Regrowing the goal -/

/-- Applying an action whose effect is a goal literal falsifies no goal literal. -/
lemma goal_holds_apply {T : Task n} {a : Act n} (ha : a.eff ∈ T.goal) {s : State n} {l : Lit n}
    (hl : l ∈ T.goal) (h : l.Holds s) : l.Holds (a.apply s) := by
  by_cases hv : l.var = a.eff.var
  · rcases Lit.eq_or_eq_neg_of_var_eq hv with h' | h'
    · rw [← h']; exact a.eff_holds_apply s
    · exact absurd (h' ▸ ha) (T.goal_consistent l hl)
  · rw [Act.holds_apply_of_var_ne hv]; exact h

/-- If all of `R` holds and some goal literal is false, then some false goal literal has an
`H`-predecessor that holds. -/
lemma exists_frontier {T : Task n} {R : Finset (Lit n)} (hroots : T.Roots R) {s : State n}
    (hR : ∀ r ∈ R, r.Holds s) {g₀ : Lit n} (hg₀ : g₀ ∈ T.goal) (hn : ¬ g₀.Holds s) :
    ∃ g ∈ T.goal, ¬ g.Holds s ∧ ∃ g' ∈ T.goal, g'.Holds s ∧ T.Arc g' g := by
  obtain ⟨r, hr, hp⟩ := hroots g₀ hg₀
  clear hg₀
  induction hp with
  | refl => exact absurd (hR r hr) hn
  | @tail b c _ hbc ih =>
    by_cases hb : b.Holds s
    · exact ⟨c, hbc.2.1, hn, b, hbc.1, hb, hbc.2.2⟩
    · exact ih hb

open Classical in
/-- Regrowth by induction on the number of false goal literals. -/
lemma regrow_aux {T : Task n} {R : Finset (Lit n)} (hR : R ⊆ T.goal) (hroots : T.Roots R) :
    ∀ (k : ℕ) (s : State n), (∀ r ∈ R, r.Holds s) →
      (T.goal.filter (fun g => ¬ g.Holds s)).card ≤ k →
      ∃ ρ s', T.Exec s ρ s' ∧ (∀ g ∈ T.goal, g.Holds s') ∧
        ρ.length ≤ (T.goal.filter (fun g => ¬ g.Holds s)).card := by
  intro k
  induction k with
  | zero =>
    intro s _ hk
    refine ⟨[], s, .nil s, fun g hg => ?_, by simp⟩
    by_contra hn
    have hmem : g ∈ T.goal.filter (fun g => ¬ g.Holds s) := Finset.mem_filter.2 ⟨hg, hn⟩
    have := Finset.card_pos.2 ⟨g, hmem⟩
    omega
  | succ k ih =>
    intro s hRs hk
    by_cases hall : ∀ g ∈ T.goal, g.Holds s
    · exact ⟨[], s, .nil s, hall, by simp⟩
    push Not at hall
    obtain ⟨g₀, hg₀, hn₀⟩ := hall
    obtain ⟨g, hg, hn, g', -, hh', a, ha, hpre, heff⟩ := exists_frontier hroots hRs hg₀ hn₀
    have hmono : ∀ l ∈ T.goal, l.Holds s → l.Holds (a.apply s) :=
      fun l hl h => goal_holds_apply (heff ▸ hg) hl h
    have hsub : T.goal.filter (fun l => ¬ l.Holds (a.apply s)) ⊆
        (T.goal.filter (fun l => ¬ l.Holds s)).erase g := by
      intro l hl
      rw [Finset.mem_filter] at hl
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨?_, hl.1, fun h => hl.2 (hmono l hl.1 h)⟩
      rintro rfl
      exact hl.2 (heff ▸ a.eff_holds_apply s)
    have hgmem : g ∈ T.goal.filter (fun l => ¬ l.Holds s) := Finset.mem_filter.2 ⟨hg, hn⟩
    have hlt := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hgmem] at hlt
    have hpos := Finset.card_pos.2 ⟨g, hgmem⟩
    obtain ⟨ρ, s', hex, hgoal, hlen⟩ :=
      ih (a.apply s) (fun r hr => hmono r (hR hr) (hRs r hr)) (by omega)
    refine ⟨a :: ρ, s', .cons ha (hpre ▸ hh') hex, hgoal, ?_⟩
    simp only [List.length_cons]
    omega

/-- **Regrowth from a state.**  If all of `R` holds in `s`, then at most `|G \ R|` actions reach
a state in which the whole goal holds. -/
theorem regrow_exec {T : Task n} {R : Finset (Lit n)} (hR : R ⊆ T.goal) (hroots : T.Roots R)
    {s : State n} (hRs : ∀ r ∈ R, r.Holds s) :
    ∃ ρ s', T.Exec s ρ s' ∧ (∀ g ∈ T.goal, g.Holds s') ∧ ρ.length ≤ (T.goal \ R).card := by
  classical
  obtain ⟨ρ, s', hex, hgoal, hlen⟩ := regrow_aux hR hroots _ s hRs le_rfl
  refine ⟨ρ, s', hex, hgoal, hlen.trans (Finset.card_le_card fun g hg => ?_)⟩
  rw [Finset.mem_filter] at hg
  exact Finset.mem_sdiff.2 ⟨hg.1, fun hgR => hg.2 (hRs g hgR)⟩

/-- **Theorem D, easy half.**  A plan for `T` is a plan for `T.withGoal R`. -/
theorem plan_of_sub {T : Task n} {R : Finset (Lit n)} (hR : R ⊆ T.goal) {π : List (Act n)}
    (hπ : T.IsPlan π) : (T.withGoal R (T.consistent_of_subset hR)).IsPlan π := by
  obtain ⟨s, hex, hg⟩ := hπ
  exact ⟨s, Task.exec_withGoal.2 hex, fun l hl => hg l (hR hl)⟩

/-- **Theorem D, regrowth.**  A plan `π` for `T.withGoal R` extends to a plan `π ++ ρ` for `T`
with `|ρ| ≤ |G \ R|`. -/
theorem regrow {T : Task n} {R : Finset (Lit n)} (hR : R ⊆ T.goal) (hroots : T.Roots R)
    {π : List (Act n)} (hπ : (T.withGoal R (T.consistent_of_subset hR)).IsPlan π) :
    ∃ ρ, T.IsPlan (π ++ ρ) ∧ ρ.length ≤ (T.goal \ R).card := by
  obtain ⟨s, hex, hg⟩ := hπ
  obtain ⟨ρ, s', hex', hg', hlen⟩ := regrow_exec hR hroots hg
  exact ⟨ρ, ⟨s', (Task.exec_withGoal.1 hex).append hex', hg'⟩, hlen⟩

/-- **Theorem D.**  If `R ⊆ G` roots the goal, then `T` and `T.withGoal R` are solvable together,
every plan for `T` is a plan for `T.withGoal R`, and every plan for `T.withGoal R` gives a plan
for `T` that is at most `|G \ R|` longer. -/
theorem theoremD {T : Task n} {R : Finset (Lit n)} (hR : R ⊆ T.goal) (hroots : T.Roots R) :
    ((∃ π, T.IsPlan π) ↔ ∃ π, (T.withGoal R (T.consistent_of_subset hR)).IsPlan π) ∧
    (∀ π, T.IsPlan π → (T.withGoal R (T.consistent_of_subset hR)).IsPlan π) ∧
    (∀ π, (T.withGoal R (T.consistent_of_subset hR)).IsPlan π →
      ∃ π', T.IsPlan π' ∧ π'.length ≤ π.length + (T.goal \ R).card) := by
  have h₃ : ∀ π, (T.withGoal R (T.consistent_of_subset hR)).IsPlan π →
      ∃ π', T.IsPlan π' ∧ π'.length ≤ π.length + (T.goal \ R).card := by
    intro π hπ
    obtain ⟨ρ, hp, hlen⟩ := regrow hR hroots hπ
    exact ⟨π ++ ρ, hp, by simp only [List.length_append]; omega⟩
  refine ⟨⟨fun ⟨π, hπ⟩ => ⟨π, plan_of_sub hR hπ⟩, fun ⟨π, hπ⟩ => ?_⟩,
    fun π hπ => plan_of_sub hR hπ, h₃⟩
  obtain ⟨π', hπ', -⟩ := h₃ π hπ
  exact ⟨π', hπ'⟩

/-- **Theorem D, shortest lengths.**  `L(R) ≤ L(G) ≤ L(R) + |G \ R|`.  (For unsolvable tasks both
lengths are `0`.) -/
theorem theoremD_minLen {T : Task n} {R : Finset (Lit n)} (hR : R ⊆ T.goal)
    (hroots : T.Roots R) :
    (T.withGoal R (T.consistent_of_subset hR)).minLen ≤ T.minLen ∧
    T.minLen ≤ (T.withGoal R (T.consistent_of_subset hR)).minLen + (T.goal \ R).card := by
  obtain ⟨hiff, h₂, h₃⟩ := theoremD hR hroots
  by_cases h : ∃ π, T.IsPlan π
  · obtain ⟨π, hπ, hlen⟩ := Task.minLen_spec h
    obtain ⟨π', hπ', hlen'⟩ := Task.minLen_spec (hiff.1 h)
    obtain ⟨π'', hπ'', hlen''⟩ := h₃ π' hπ'
    refine ⟨hlen ▸ Task.minLen_le (h₂ π hπ), ?_⟩
    have := Task.minLen_le hπ''
    omega
  · rw [Task.minLen_eq_zero h, Task.minLen_eq_zero (fun h' => h (hiff.2 h'))]
    simp

/-! ### Without loss of generality the goal is independent -/

/-- **Independent root set.**  Some `R ⊆ G` roots the goal and is independent in the literal
graph: no arc between two distinct literals of `R`.  (A root set of minimal size.) -/
theorem exists_independent_root (T : Task n) :
    ∃ R ⊆ T.goal, T.Roots R ∧ ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ T.Arc r₁ r₂ := by
  classical
  obtain ⟨R, hRS, hmin⟩ := Finset.exists_min_image (T.goal.powerset.filter T.Roots) Finset.card
    ⟨T.goal, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, T.roots_self⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hRS
  refine ⟨R, hRS.1, hRS.2, fun r₁ h₁ r₂ h₂ hne harc => ?_⟩
  have hroots' : T.Roots (R.erase r₂) := by
    intro g hg
    obtain ⟨r, hr, hp⟩ := hRS.2 g hg
    by_cases hrr : r = r₂
    · subst hrr
      exact ⟨r₁, Finset.mem_erase.2 ⟨hne, h₁⟩,
        Relation.ReflTransGen.head ⟨hRS.1 h₁, hRS.1 h₂, harc⟩ hp⟩
    · exact ⟨r, Finset.mem_erase.2 ⟨hrr, hr⟩, hp⟩
  have := hmin (R.erase r₂) (Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hRS.1), hroots'⟩)
  rw [Finset.card_erase_of_mem h₂] at this
  have := Finset.card_pos.2 ⟨r₂, h₂⟩
  omega

/-- **WLOG the goal is independent.**  Some independent `R ⊆ G` has the same solvability as `G`,
and `L(R) ≤ L(G) ≤ L(R) + |G \ R|`. -/
theorem wlog_independent (T : Task n) :
    ∃ (R : Finset (Lit n)) (hR : R ⊆ T.goal),
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ T.Arc r₁ r₂) ∧
      ((∃ π, T.IsPlan π) ↔ ∃ π, (T.withGoal R (T.consistent_of_subset hR)).IsPlan π) ∧
      (T.withGoal R (T.consistent_of_subset hR)).minLen ≤ T.minLen ∧
      T.minLen ≤ (T.withGoal R (T.consistent_of_subset hR)).minLen + (T.goal \ R).card := by
  obtain ⟨R, hR, hroots, hind⟩ := exists_independent_root T
  exact ⟨R, hR, hind, (theoremD hR hroots).1, theoremD_minLen hR hroots⟩

/-- **Theorem D is idempotent on independent goals.**  If the goal is independent, the only root
set inside it is the goal itself. -/
theorem roots_eq_of_independent {T : Task n}
    (hind : ∀ g₁ ∈ T.goal, ∀ g₂ ∈ T.goal, g₁ ≠ g₂ → ¬ T.Arc g₁ g₂) {R : Finset (Lit n)}
    (hR : R ⊆ T.goal) (hroots : T.Roots R) : R = T.goal := by
  refine Finset.Subset.antisymm hR fun g hg => ?_
  obtain ⟨r, hr, hp⟩ := hroots g hg
  suffices r = g by rwa [← this]
  induction hp with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rw [ih hbc.1]
    by_contra hne
    exact hind b hbc.1 c hbc.2.1 hne hbc.2.2

end STRIPS.OneOne
