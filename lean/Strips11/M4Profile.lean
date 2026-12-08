/-
  **THE FLIP PROFILE IS A REPEAT COUNT OF THE PROJECTION**, and the class in which it is exactly 1.

  (swarm smw9u7ohw, member m4, direction 2: `P2n` for a class.)

  `FlipProfile` (addenda 285/286) has the only proved upper bound on the number of times one
  variable is written in a shortest plan: `wcnt π v ≤ 2^(n-1)`, via "a flip of `v` moves inside the
  v-pair `{s, s ⊕ v}` and a no-repeat path uses each v-pair once".  This file identifies WHICH
  quantity the flip count is, and gets the class result the direction asks for at the bottom of the
  class hierarchy.

  ----------------------------------------------------------------------------------------------
  §1-§2  THE REPEAT BOUND (no hypothesis at all).

  Let `key v s` be `s` with the `v`-coordinate erased (so `key v` is constant on the v-pair
  `{s, s ⊕ v}`), and `projKeys v init π` the set of keys of the states a plan visits.  Then

      wcnt_add_card_projKeys_le :  wcnt π v + (projKeys v init π).card ≤ π.length + 1

  hence

      wcnt_le_length_sub_card   :  wcnt π v ≤ π.length + 1 - #(keys)      -- the number of REPEATS

  `|π| + 1 - #(keys)` is exactly the number of repeats of the walk in the projection to the other
  `n - 1` coordinates.  So the flip count of `v` is bounded by how often the plan revisits a value
  of the OTHER coordinates — not by "half the length".  `2^(n-1)` is the number of v-pairs, so this
  names the quantity the ceiling counts, and shows what a `2n` bound has to come from: a geodesic
  plan's projection being nearly injective.  `data`: `Path6_repeat_sharper` (below) gives `14`
  where the record's pair bound gives `20` on the record's extremal `n = 6` task.

  §3  `shortest_two_bounds` states the pair bound and the repeat bound together;
      `repeats_imp_p2n` is the SUFFICIENT condition for `P2n` in projection language:
      "every shortest plan has at most `2n` projection repeats" ⟹ "every variable is written at
      most `2n` times".

  ----------------------------------------------------------------------------------------------
  §4  THE CLASS: NO CROSS-READS.  `NoCross T` = no task action reads a variable that some task
  action writes (the read-set and the write-set of `T` are disjoint; `DetEffect`'s class, "all
  actions writing `v` write the same value", is a different class and neither contains the other).
  Here every action's availability is time-independent, and

      minLen_le_of_noCross    :  T.Solvable → minLen T ≤ n
      wcnt_le_one_of_shortest :  every SHORTEST plan writes each variable at most once

  The second is the sharp profile law of the class and is NOT a corollary of the first (`minLen ≤ n`
  would only give `wcnt ≤ (n+1)/2` through `two_mul_wcnt_le`).  Mechanism: a step's validity is
  decided at the initial state (`valid_iff_sat_start`), so deleting a write of `v` that is followed
  by another write of `v` keeps the plan solving (`solve_erase_write`) and shortens it.

  §4b  THE COMMON GENERALISATION, per variable, still profile `1`.
  `Mix T` = for every variable `v`, either NO task action reads `v`, or the effects on `v` are
  determined (all task actions writing `v` write the same value `EffectsDetAt`).  Then

      mix_of_noCross, mix_of_effectsDetermined : Mix contains NoCross and DetEffect's class
      wcnt_le_one_of_shortest_mix : Mix T → shortest plan → wcnt π v ≤ 1
      minLen_le_of_mix           : Mix T → Solvable → minLen T ≤ n
      flipBoth_mix, flipBoth_not_noCross : the containment is STRICT (the two-self-flip task is in
                                 `Mix` and not in `NoCross`)
  Per variable the proof uses one of two mechanisms: a variable nobody reads can have a write
  deleted without touching any precondition (`valid_of_agree_off`, `solve_erase_write_noRead`), and
  a variable whose effects are determined cannot be written twice because consecutive writes
  alternate (`DetEffect.val_ne_of_block`, on `DetEffect.noOpFree_of_shortest`).

  WHY THE CLASS IS THE BOTTOM OF THE HIERARCHY, and where the difficulty already is.  Below the
  first cross-read the profile is `1`.  One cross-read cycle is the copy ring (`M7Ring.ringT`,
  `minLen = n(n-1)/2` exactly): its per-position profile is `n-1, n-2, …, 1, 0` — linear, i.e. a
  factor `2` below the `P2n` constant.  So the whole content of `P2n` lives in the cross-reads, and
  the rank/potential techniques of the record charge a variable for every time its guard is
  re-fed — exactly the quantity `M2Delta`'s re-feed inequality `wcnt v ≤ wcnt (g v) + 1` bounds.

  ----------------------------------------------------------------------------------------------
  §5  Calibrations, all machine-checked by `decide` on concrete tasks:
      copy2_bounds_attained   : the class is non-empty and both bounds are attained there;
      Path6_repeat_sharper    : on `Path6` (39 steps, `Path6.T_minLen`) the max-profile variable is
                                written `10` times with `26` projection values, so the repeat bound
                                gives `14` where the pair bound gives `20` — the new bound is
                                strictly sharper on the record's own extremal instance;
      N2_repeat_tight         : at `n = 2` both bounds are tight (`2 + 2 = 4`), which is why no
                                `PrefInj`-only argument can improve the pair bound.

  WHAT THIS DOES NOT DO, stated so it is not overread.  It does not prove `P2n`, it does not improve
  `2^(n-1)` for a general task, and it gives no new length bound: `NoCross` already had
  `minLen ≤ n` in shape (`RelocNP.minLen_le_card_of_selfFlip`, `DetEffect`).  What is new is the
  identity of the flip count with the projection repeat count (a hypothesis-free bound), and the
  sharp profile law for a class that is not in the record.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`; the only `decide`s
  are over the concrete tasks `copy2`, `ClassMax.N2`, `Path6`.
-/
import Strips11.FlipProfile
import Strips11.DetEffect

set_option maxHeartbeats 800000

namespace Strips11
namespace M4Profile

open Strips11.Witness

variable {n : ℕ}

/-! ### §1  The v-pair key: a state with the `v`-coordinate erased -/

/-- **The projection of a state away from `v`**: the key of the v-pair `{s, s ⊕ v}`.  Two states
have the same key exactly when they agree on every other variable. -/
def key (v : Fin n) (s : State (Fin n)) : State (Fin n) := fun w => if w = v then false else s w

theorem key_self (v : Fin n) (s : State (Fin n)) : key v s v = false := by
  simp [key]

theorem key_of_ne {v w : Fin n} (s : State (Fin n)) (h : w ≠ v) : key v s w = s w := by
  simp [key, h]

/-- Setting a literal on the erased variable does not change the key. -/
theorem key_set_of_var (v : Fin n) (s : State (Fin n)) (l : Lit (Fin n)) (h : l.var = v) :
    key v (s.set l) = key v s := by
  funext w
  by_cases hw : w = v
  · subst hw
    simp [key]
  · rw [key_of_ne _ hw, key_of_ne (s := s) hw]
    exact State.set_other s l (by rw [h]; exact hw)

/-- Changing the `v`-coordinate does not change the key. -/
theorem key_set (v : Fin n) (s : State (Fin n)) (c : Bool) :
    key v (s.set (⟨v, c⟩ : Lit (Fin n))) = key v s :=
  key_set_of_var v s ⟨v, c⟩ rfl

/-- The key is determined by the values off `v`. -/
theorem key_congr {v : Fin n} {s t : State (Fin n)} (h : ∀ w, w ≠ v → s w = t w) :
    key v s = key v t := by
  funext w
  by_cases hw : w = v
  · subst hw
    simp [key]
  · rw [key_of_ne _ hw, key_of_ne _ hw, h w hw]

/-- **A step that writes `v` does not change the key.** -/
theorem key_step_self {v : Fin n} {s : State (Fin n)} {a : Action (Fin n)}
    (h : a.eff.var = v) : key v (step s a) = key v s := by
  rw [step]
  exact key_set_of_var v s a.eff h

/-! ### §2  The repeat bound -/

/-- The keys of all states visited by the plan `π` started at `s` (the projection of the plan to
the coordinates other than `v`). -/
def projKeys (v : Fin n) (s : State (Fin n)) : List (Action (Fin n)) → Finset (State (Fin n))
  | [] => {key v s}
  | a :: t => insert (key v s) (projKeys v (step s a) t)

theorem projKeys_nil (v : Fin n) (s : State (Fin n)) : projKeys v s [] = {key v s} := rfl

/-- If the first step does not change the key, the first key is already in the tail's key set. -/
theorem projKeys_eq_of_key_eq {v : Fin n} {s : State (Fin n)} {a : Action (Fin n)}
    (h : key v (step s a) = key v s) (t : List (Action (Fin n))) :
    projKeys v s (a :: t) = projKeys v (step s a) t := by
  cases t with
  | nil => simp [projKeys, h]
  | cons b t' => simp only [projKeys, h, Finset.insert_idem]

/-- If the first step writes `v`, the first key is already the key of the state after it. -/
theorem projKeys_cons_self {v : Fin n} {s : State (Fin n)} {a : Action (Fin n)}
    {t : List (Action (Fin n))} (h : a.eff.var = v) :
    projKeys v s (a :: t) = projKeys v (step s a) t :=
  projKeys_eq_of_key_eq (key_step_self h) t

/-- **THE REPEAT BOUND.**  Along any plan, the number of writes of `v` plus the number of distinct
values of the projection to the other coordinates is at most the number of visited states. -/
theorem wcnt_add_card_projKeys_le (π : List (Action (Fin n))) (s : State (Fin n)) (v : Fin n) :
    M2Delta.wcnt π v + (projKeys v s π).card ≤ π.length + 1 := by
  induction π generalizing s with
  | nil => simp [M2Delta.wcnt_nil, projKeys]
  | cons a t ih =>
      rw [M2Delta.wcnt_cons']
      by_cases h : a.eff.var = v
      · rw [if_pos h, projKeys_cons_self h]
        have h2 := ih (step s a)
        simp only [List.length_cons]
        omega
      · rw [if_neg h]
        have hcard : (projKeys v s (a :: t)).card ≤ (projKeys v (step s a) t).card + 1 := by
          rw [show projKeys v s (a :: t)
                = insert (key v s) (projKeys v (step s a) t) from rfl]
          exact Finset.card_insert_le _ _
        have h2 := ih (step s a)
        simp only [List.length_cons]
        omega

/-- **The flip count of `v` is at most the number of REPEATS of the plan in the projection to the
other `n - 1` coordinates.**  This is `wcnt_add_card_projKeys_le` rearranged. -/
theorem wcnt_le_length_sub_card (π : List (Action (Fin n))) (s : State (Fin n)) (v : Fin n) :
    M2Delta.wcnt π v ≤ π.length + 1 - (projKeys v s π).card := by
  have h := wcnt_add_card_projKeys_le π s v
  omega

/-- The same statement in "repeat count" form: `wcnt π v ≤ |π| + 1 - #(keys)` is
`wcnt π v + (#visited - #keys) + ... `; stated as the number of repeats of the projection. -/
theorem wcnt_le_repeats (π : List (Action (Fin n))) (s : State (Fin n)) (v : Fin n) :
    M2Delta.wcnt π v + (projKeys v s π).card ≤ π.length + 1 :=
  wcnt_add_card_projKeys_le π s v

/-- The number of keys is positive, so the trivial consequence `wcnt ≤ |π|` reappears. -/
theorem card_projKeys_pos (π : List (Action (Fin n))) (s : State (Fin n)) (v : Fin n) :
    0 < (projKeys v s π).card := Finset.card_pos.2 ⟨key v s, by
      induction π generalizing s with
      | nil => exact Finset.mem_singleton_self _
      | cons a t ih => exact Finset.mem_insert_self _ _⟩


/-! ### §3  What prefix-injectivity adds, and the formula for the flip count of a shortest plan

A shortest plan repeats no state (`FlipProfile.prefInj_of_shortest`), so each key is hit at most
twice, and then the repeat bound `wcnt π v ≤ |π| + 1 - #(keys)` is at least as strong as the
record's pair bound `2 * wcnt π v ≤ |π| + 1` (`FlipProfile.two_mul_wcnt_le`).  We record the two
bounds together and the exact form of the gap. -/

/-- **The two bounds side by side** for a shortest plan: the record's pair bound, and the repeat
bound `wcnt ≤ |π| + 1 - #(projection values)` of §2. -/
theorem shortest_two_bounds {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) (v : Fin n) :
    2 * M2Delta.wcnt π v ≤ π.length + 1 ∧
      M2Delta.wcnt π v ≤ π.length + 1 - (projKeys v T.init π).card :=
  ⟨FlipProfile.two_mul_wcnt_le v (FlipProfile.prefInj_of_shortest hsol hlen),
    wcnt_le_length_sub_card π T.init v⟩

/-- **A SUFFICIENT CONDITION FOR `P2n`, in repeat form.**  "Every shortest plan revisits a value of
the projection to the other `n - 1` coordinates at most `2n` times" IMPLIES "every variable is
written at most `2n` times in every shortest plan".  The converse is false, so this is strictly
stronger than `P2n`; the point is that the hypothesis is about the projection, not the plan. -/
theorem repeats_imp_p2n :
    (∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (v : Fin n),
        T.Solves π → π.length = minLen T →
          π.length + 1 - (projKeys v T.init π).card ≤ 2 * n) →
      (∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (v : Fin n),
        T.Solves π → π.length = minLen T → M2Delta.wcnt π v ≤ 2 * n) := by
  intro h n T π v hsol hlen
  exact le_trans (wcnt_le_length_sub_card π T.init v) (h n T π v hsol hlen)

/-! ### §4  The class with no cross-reads: the flip profile is exactly 1 -/

/-- **The class: reads and writes are disjoint.**  No task action reads a variable that some task
action writes.  (`DetEffect`'s class — all actions writing `v` write the same value — is different:
`{(u,0) -> (v,0), (u,0) -> (v,1)}` with `u` never written is in this class and not in that one.) -/
def NoCross (T : Task (Fin n)) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre.var ≠ b.eff.var

/-- In the class, a step does not change whether `l` holds, unless `l` is at the written variable. -/
theorem sat_step_iff (s : State (Fin n)) (a : Action (Fin n)) (l : Lit (Fin n))
    (h : l.var ≠ a.eff.var) : (step s a).Sat l ↔ s.Sat l := by
  show (s.set a.eff) l.var = l.val ↔ s l.var = l.val
  rw [State.set_other s a.eff h]

/-- **Validity is enabledness at the start.**  With disjoint reads and writes, an action sequence is
valid from `s` exactly when all its actions belong to the task and are enabled at `s`: no
precondition can be destroyed by a later step. -/
theorem valid_iff_sat_start (T : Task (Fin n)) (hF : NoCross T) (s : State (Fin n)) :
    ∀ π : List (Action (Fin n)), T.Valid s π ↔ ∀ a ∈ π, a ∈ T.acts ∧ s.Sat a.pre := by
  intro π
  induction π generalizing s with
  | nil => simp [Task.Valid]
  | cons a t ih =>
      rw [show T.Valid s (a :: t) ↔ a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t from Iff.rfl,
        ih (step s a)]
      constructor
      · rintro ⟨ha, hsat, hrest⟩ b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨ha, hsat⟩
        · obtain ⟨hbact, hbsat⟩ := hrest b hb
          exact ⟨hbact, (sat_step_iff s a b.pre (hF b hbact a ha)).1 hbsat⟩
      · intro hall
        obtain ⟨ha, hsat⟩ := hall a (by simp)
        refine ⟨ha, hsat, ?_⟩
        intro b hb
        obtain ⟨hbact, hbsat⟩ := hall b (List.mem_cons_of_mem a hb)
        exact ⟨hbact, (sat_step_iff s a b.pre (hF b hbact a ha)).2 hbsat⟩

/-- A variable that is never written keeps its value. -/
theorem run_apply_of_no_write {v : Fin n} (s : State (Fin n)) :
    ∀ π : List (Action (Fin n)), (∀ z ∈ π, z.eff.var ≠ v) → run s π v = s v := by
  intro π
  induction π generalizing s with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      rw [show run s (a :: t) = run (step s a) t from rfl,
        ih (step s a) (fun z hz => h z (List.mem_cons_of_mem a hz)), step,
        State.set_other s a.eff (Ne.symm (h a (by simp)))]

/-- **States that agree off `v` stay in agreement off `v`** along a run that does not write `v`. -/
theorem run_agree_off {v : Fin n} :
    ∀ (ρ : List (Action (Fin n))) {s t : State (Fin n)}, (∀ w, w ≠ v → s w = t w) →
      (∀ z ∈ ρ, z.eff.var ≠ v) → ∀ w, w ≠ v → run s ρ w = run t ρ w
  | [], s, t, hag, _, w, hw => hag w hw
  | a :: ρ, s, t, hag, hno, w, hw => by
      refine run_agree_off ρ (s := step s a) (t := step t a) ?_
        (fun z hz => hno z (List.mem_cons_of_mem a hz)) w hw
      intro u hu
      rw [step, step]
      by_cases h1 : u = a.eff.var
      · rw [h1, State.set_same, State.set_same]
      · rw [State.set_other s a.eff h1, State.set_other t a.eff h1]
        exact hag u hu

/-- **Agreement is restored by the next write of `v`.**  If `ρ` does not write `v`, two states that
agree off `v` agree after running `ρ` and then any step writing `v` (and anything after it). -/
theorem run_agree_of_no_write_then {v : Fin n} {ρ : List (Action (Fin n))}
    (hρ : ∀ z ∈ ρ, z.eff.var ≠ v) {s t : State (Fin n)} (hag : ∀ w, w ≠ v → s w = t w)
    {a : Action (Fin n)} (ha : a.eff.var = v) (γ : List (Action (Fin n))) :
    run s (ρ ++ (a :: γ)) = run t (ρ ++ (a :: γ)) := by
  have hstep : step (run s ρ) a = step (run t ρ) a := by
    funext w
    rw [step, step]
    by_cases hw : w = v
    · subst hw
      rw [← ha, State.set_same, State.set_same]
    · rw [State.set_other (run s ρ) a.eff (by rw [ha]; exact hw),
        State.set_other (run t ρ) a.eff (by rw [ha]; exact hw)]
      exact run_agree_off ρ hag hρ w hw
  have h1 : run s (ρ ++ (a :: γ)) = run (run s ρ) (a :: γ) := Bounds.run_append s ρ (a :: γ)
  have h2 : run t (ρ ++ (a :: γ)) = run (run t ρ) (a :: γ) := Bounds.run_append t ρ (a :: γ)
  rw [h1, h2]
  show run (step (run s ρ) a) γ = run (step (run t ρ) a) γ
  rw [hstep]

/-- A step of the shortened plan is a step of the original one. -/
theorem mem_of_mem_erase {α β γ : List (Action (Fin n))} {a a' b : Action (Fin n)}
    (hb : b ∈ α ++ (β ++ (a' :: γ))) : b ∈ α ++ (a :: (β ++ (a' :: γ))) := by
  simp only [List.mem_append, List.mem_cons] at hb ⊢
  tauto

/-- **Deleting a write of `v` that is followed by another write of `v`, with nothing writing `v` in
between, keeps the plan solving and shortens it.**  This is where the class hypothesis enters: the
surviving steps stay valid because their preconditions are at variables nobody writes. -/
theorem solve_erase_write {T : Task (Fin n)} (hF : NoCross T) {v : Fin n}
    {π : List (Action (Fin n))} (hπ : T.Solves π)
    {α β γ : List (Action (Fin n))} {a a' : Action (Fin n)}
    (hdec : π = α ++ (a :: (β ++ (a' :: γ)))) (hav : a.eff.var = v) (ha'v : a'.eff.var = v)
    (hβ : ∀ z ∈ β, z.eff.var ≠ v) :
    T.Solves (α ++ (β ++ (a' :: γ))) ∧ (α ++ (β ++ (a' :: γ))).length < π.length := by
  have hsat := (valid_iff_sat_start T hF T.init π).1 hπ.1
  have hrun : run T.init (α ++ (β ++ (a' :: γ))) = run T.init π := by
    have h1 : run T.init (α ++ (β ++ (a' :: γ))) = run (run T.init α) (β ++ (a' :: γ)) :=
      Bounds.run_append T.init α (β ++ (a' :: γ))
    have h2 : run T.init π = run (run T.init α) (a :: (β ++ (a' :: γ))) := by
      rw [hdec]
      exact Bounds.run_append T.init α (a :: (β ++ (a' :: γ)))
    rw [h1, h2]
    exact run_agree_of_no_write_then (hρ := hβ)
      (hag := fun w hw => (State.set_other (run T.init α) a.eff (by rw [hav]; exact hw)).symm)
      ha'v γ
  refine ⟨⟨(valid_iff_sat_start T hF T.init (α ++ (β ++ (a' :: γ)))).2 ?_, ?_⟩, ?_⟩
  · intro b hb
    have hmem : b ∈ π := by
      rw [hdec]
      exact mem_of_mem_erase hb
    exact hsat b hmem
  · intro l hl
    rw [hrun]
    exact hπ.2 l hl
  · rw [hdec]
    simp only [List.length_append, List.length_cons]
    omega

/-- `wcnt` is additive over concatenation. -/
theorem wcnt_append (ρ σ : List (Action (Fin n))) (v : Fin n) :
    M2Delta.wcnt (ρ ++ σ) v = M2Delta.wcnt ρ v + M2Delta.wcnt σ v := by
  simp [M2Delta.wcnt, List.filter_append]

/-- A list with no write of `v` filters to nothing. -/
theorem filter_eq_nil {v : Fin n} :
    ∀ l : List (Action (Fin n)), (∀ z ∈ l, z.eff.var ≠ v) →
      l.filter (fun z => z.eff.var = v) = [] := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      have ha : ¬ (a.eff.var = v) := h a (by simp)
      rw [List.filter_cons, if_neg (by simpa using ha),
        ih (fun z hz => h z (List.mem_cons_of_mem a hz))]

/-- A single write filters to a singleton. -/
theorem filter_cons_self {v : Fin n} {a : Action (Fin n)} {t : List (Action (Fin n))}
    (h : a.eff.var = v) :
    (a :: t).filter (fun z => z.eff.var = v) = a :: t.filter (fun z => z.eff.var = v) := by
  rw [List.filter_cons, if_pos (by simpa using h)]

/-- A variable that is written is written in at least one step. -/
theorem wcnt_pos {v : Fin n} : ∀ {π : List (Action (Fin n))}, (∃ z ∈ π, z.eff.var = v) →
    0 < M2Delta.wcnt π v
  | [], h => by obtain ⟨z, hz, _⟩ := h; simp at hz
  | a :: t, h => by
      rw [M2Delta.wcnt_cons']
      obtain ⟨z, hz, hzv⟩ := h
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [if_pos hzv]; omega
      · have hrec := wcnt_pos (v := v) ⟨z, hz, hzv⟩
        by_cases ha : a.eff.var = v
        · rw [if_pos ha]; omega
        · rw [if_neg ha]; omega

/-- **The last write of a variable, in decomposition form.** -/
theorem exists_decomp_last_write (v : Fin n) :
    ∀ π : List (Action (Fin n)), 1 ≤ M2Delta.wcnt π v →
      ∃ (α : List (Action (Fin n))) (a : Action (Fin n)) (β : List (Action (Fin n))),
        π = α ++ (a :: β) ∧ a.eff.var = v ∧ ∀ z ∈ β, z.eff.var ≠ v := by
  intro π
  induction π with
  | nil => intro h; rw [M2Delta.wcnt_nil] at h; omega
  | cons a t ih =>
      intro h
      by_cases ht : ∃ z ∈ t, z.eff.var = v
      · obtain ⟨α, a', β, hdec, hav, hβ⟩ := ih (by have := wcnt_pos ht; omega)
        refine ⟨a :: α, a', β, ?_, hav, hβ⟩
        rw [hdec]
        simp
      · rw [not_exists] at ht
        simp only [not_and] at ht
        have hav : a.eff.var = v := by
          by_contra hne
          rw [M2Delta.wcnt_cons', if_neg hne, Nat.add_zero] at h
          rw [M2Delta.wcnt_eq_zero_of_no_write t v ht] at h
          omega
        exact ⟨[], a, t, rfl, hav, ht⟩

/-- **Two writes give a deletable pair.** -/
theorem exists_two_writes_decomp {v : Fin n} {π : List (Action (Fin n))}
    (h : 2 ≤ M2Delta.wcnt π v) :
    ∃ (α β γ : List (Action (Fin n))) (a a' : Action (Fin n)),
      π = α ++ (a :: (β ++ (a' :: γ))) ∧ a.eff.var = v ∧ a'.eff.var = v ∧
        ∀ z ∈ β, z.eff.var ≠ v := by
  obtain ⟨α, a', β, hdec, ha'v, hβ⟩ := exists_decomp_last_write v π (by omega)
  have ht1 : M2Delta.wcnt (a' :: β) v = 1 := by
    rw [M2Delta.wcnt, filter_cons_self ha'v,
      filter_eq_nil β hβ]
    simp
  have hw : M2Delta.wcnt π v = M2Delta.wcnt α v + 1 := by
    rw [hdec, wcnt_append, ht1]
  have hα : 1 ≤ M2Delta.wcnt α v := by omega
  obtain ⟨α₁, a, β₁, hdec₁, hav, hβ₁⟩ := exists_decomp_last_write v α hα
  refine ⟨α₁, β₁, β, a, a', ?_, hav, ha'v, hβ₁⟩
  rw [hdec, hdec₁]
  simp [List.append_assoc]

/-- **THE CLASS THEOREM.**  If no task action reads a variable that some task action writes, then
every variable is written AT MOST ONCE in every shortest plan. -/
theorem wcnt_le_one_of_shortest {T : Task (Fin n)} (hF : NoCross T)
    {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen : π.length = minLen T) (v : Fin n) :
    M2Delta.wcnt π v ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ M2Delta.wcnt π v := by omega
  obtain ⟨α, β, γ, a, a', hdec, hav, ha'v, hβ⟩ := exists_two_writes_decomp h2
  obtain ⟨hsol, hlen'⟩ := solve_erase_write hF hπ hdec hav ha'v hβ
  have hmin := minLen_le hsol
  omega

/-- **The class is linear**: `minLen ≤ n`.  Obtained from the profile law by summing over the
variables (`M2Delta.sum_wcnt`), which is the whole point of the profile being the right currency. -/
theorem minLen_le_of_noCross {T : Task (Fin n)} (hF : NoCross T) (h : T.Solvable) :
    minLen T ≤ n := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec h
  have h1 : ∀ v : Fin n, M2Delta.wcnt π v ≤ 1 := fun v => wcnt_le_one_of_shortest hF hπ hlen v
  have h2 : π.length = ∑ v : Fin n, M2Delta.wcnt π v := (M2Delta.sum_wcnt π).symm
  have h3 : (∑ v : Fin n, M2Delta.wcnt π v) ≤ ∑ _v : Fin n, 1 :=
    Finset.sum_le_sum (fun v _ => h1 v)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one] at h3
  omega

/-! ### §5  Non-vacuity: a member of the class on which both bounds are attained -/

/-- The only action of the tiny task: copy the frozen literal `x_1 = 0` into `x_0 = 1`. -/
def copyAct : Action (Fin 2) := ⟨⟨1, false⟩, ⟨0, true⟩⟩

/-- A two-variable member of the class. -/
def copy2 : Task (Fin 2) :=
  { init := fun _ => false
    goal := {(⟨0, true⟩ : Lit (Fin 2))}
    acts := {copyAct} }

theorem copy2_noCross : NoCross copy2 := by
  intro a ha b hb
  rw [show copy2.acts = {copyAct} from rfl, Finset.mem_singleton] at ha hb
  subst ha
  subst hb
  show (⟨1, false⟩ : Lit (Fin 2)).var ≠ (⟨0, true⟩ : Lit (Fin 2)).var
  decide

theorem copy2_solves : copy2.Solves [copyAct] := by
  refine ⟨⟨by decide, by decide, trivial⟩, ?_⟩
  intro l hl
  rw [show copy2.goal = {(⟨0, true⟩ : Lit (Fin 2))} from rfl, Finset.mem_singleton] at hl
  subst hl
  decide

theorem copy2_not_solves_nil : ¬ copy2.Solves [] := by
  intro h
  have hg := h.2 (⟨0, true⟩ : Lit (Fin 2)) (by decide)
  revert hg
  decide

theorem copy2_minLen : minLen copy2 = 1 := by
  have hle : minLen copy2 ≤ 1 := by simpa using minLen_le copy2_solves
  have h0 : minLen copy2 ≠ 0 := by
    intro h
    rcases (Bounds.minLen_eq_zero_iff copy2).1 h with h' | h'
    · exact copy2_not_solves_nil h'
    · exact h' ⟨_, copy2_solves⟩
  omega

/-- The shortest plan writes `x_0` exactly once — the profile bound of §4 is attained. -/
theorem copy2_wcnt : M2Delta.wcnt [copyAct] 0 = 1 := by decide

/-- **Both bounds are attained here**: `wcnt = 1`, `minLen = 1 = ` the number of variables, and the
repeat bound of §2 is tight (`1 + 1 = 2 = |π| + 1`). -/
theorem copy2_bounds_attained :
    minLen copy2 = 1 ∧ copy2.Solves [copyAct] ∧ M2Delta.wcnt [copyAct] 0 = 1 ∧
      M2Delta.wcnt [copyAct] 0 + (projKeys (0 : Fin 2) copy2.init [copyAct]).card = 2 := by
  refine ⟨copy2_minLen, copy2_solves, copy2_wcnt, ?_⟩
  rw [copy2_wcnt]
  decide

/-- **On the record's extremal `n = 6` instance the repeat bound is strictly sharper than the pair
bound.**  `Path6.plan` (39 steps, `Path6.T_minLen`) writes variable `2` exactly 10 times, and its
projection to the other five coordinates takes only 26 distinct values.  So §2 gives
`10 ≤ 40 - 26 = 14`, where `two_mul_wcnt_le` gives `10 ≤ 20`.  Computation (`decide`); the numbers
`(6,28) (5,24) (10,26) (6,25) (7,24) (5,25)` are the `(wcnt, #keys)` pairs of all six variables. -/
theorem Path6_repeat_sharper :
    M2Delta.wcnt Path6.plan 2 = 10 ∧ (projKeys (2 : Fin 6) Path6.T.init Path6.plan).card = 26 ∧
      Path6.plan.length = 39 ∧
      M2Delta.wcnt Path6.plan 2 + (projKeys (2 : Fin 6) Path6.T.init Path6.plan).card ≤ 40 := by
  decide

/-! ### §4b  The common generalisation: `NoCross` ∪ `DetEffect` — profile still exactly 1

`NoCross` (this file) and `DetEffect.EffectsDetermined` (all actions writing `v` write the same
value) are disjoint mechanisms, and each gives profile `1`.  They have a common generalisation, and
it is the class defined PER VARIABLE: either `v` is never read, or the effects on `v` are
determined.  Each variable is then handled by one of the two arguments of §4 and `DetEffect`. -/

/-- The effects on `v` are determined: all task actions writing `v` write the same value. -/
def EffectsDetAt (T : Task (Fin n)) (v : Fin n) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.eff.var = v → b.eff.var = v → a.eff.val = b.eff.val

/-- **The class.**  For every variable: either no task action reads it, or its effects are
determined.  This contains `NoCross` and `DetEffect.EffectsDetermined`. -/
def Mix (T : Task (Fin n)) : Prop :=
  ∀ v : Fin n, (∀ a ∈ T.acts, a.pre.var ≠ v) ∨ EffectsDetAt T v

theorem mix_of_noCross {T : Task (Fin n)} (h : NoCross T) : Mix T := by
  intro v
  by_cases hw : ∃ b ∈ T.acts, b.eff.var = v
  · left
    intro a ha hav
    obtain ⟨b, hb, hbv⟩ := hw
    exact h a ha b hb (hav.trans hbv.symm)
  · right
    intro a ha b hb hav _
    exact absurd ⟨a, ha, hav⟩ hw

theorem mix_of_effectsDetermined {T : Task (Fin n)} (h : DetEffect.EffectsDetermined T) : Mix T :=
  fun v => Or.inr fun a ha b hb hav hbv => h a ha b hb (hav.trans hbv.symm)

/-- **A step whose precondition is not at `v` stays enabled** when the state is changed only at `v`. -/
theorem valid_of_agree_off {v : Fin n} {T : Task (Fin n)} :
    ∀ {ρ : List (Action (Fin n))}, (∀ a ∈ ρ, a.pre.var ≠ v) → ∀ {s t : State (Fin n)},
      (∀ w, w ≠ v → s w = t w) → T.Valid t ρ → T.Valid s ρ
  | [], _, _, _, _, _ => trivial
  | b :: ρ, hread, s, t, hag, h => by
      obtain ⟨hbT, hbsat, hrest⟩ := h
      have hbv : b.pre.var ≠ v := hread b (by simp)
      have hs : s.Sat b.pre := by
        show s b.pre.var = b.pre.val
        rw [hag b.pre.var hbv]
        exact hbsat
      refine ⟨hbT, hs, valid_of_agree_off (fun z hz => hread z (List.mem_cons_of_mem b hz))
        (s := step s b) (t := step t b) ?_ hrest⟩
      intro w hw
      rw [step, step]
      by_cases hwb : w = b.eff.var
      · rw [hwb, State.set_same, State.set_same]
      · rw [State.set_other s b.eff hwb, State.set_other t b.eff hwb]
        exact hag w hw

/-- **Deleting a non-last write of a variable nobody reads** keeps the plan solving and shortens it. -/
theorem solve_erase_write_noRead {T : Task (Fin n)} {v : Fin n}
    {π : List (Action (Fin n))} (hπ : T.Solves π)
    (hread : ∀ a ∈ T.acts, a.pre.var ≠ v)
    {α β γ : List (Action (Fin n))} {a a' : Action (Fin n)}
    (hdec : π = α ++ (a :: (β ++ (a' :: γ)))) (hav : a.eff.var = v) (ha'v : a'.eff.var = v)
    (hβ : ∀ z ∈ β, z.eff.var ≠ v) :
    T.Solves (α ++ (β ++ (a' :: γ))) ∧ (α ++ (β ++ (a' :: γ))).length < π.length := by
  have hsplit := (Bounds.valid_append T T.init α (a :: (β ++ (a' :: γ)))).1 (by rw [← hdec]; exact hπ.1)
  obtain ⟨hα, hrest⟩ := hsplit
  have hvalidρ : T.Valid (step (run T.init α) a) (β ++ (a' :: γ)) := hrest.2.2
  have hρmem : ∀ z ∈ β ++ (a' :: γ), z ∈ T.acts :=
    fun z hz => Witness.valid_imp_mem_acts hvalidρ z hz
  have hagree : ∀ w, w ≠ v → run T.init α w = step (run T.init α) a w := by
    intro w hw
    rw [step]
    exact (State.set_other (run T.init α) a.eff (by rw [hav]; exact hw)).symm
  have hvalid' : T.Valid (run T.init α) (β ++ (a' :: γ)) :=
    valid_of_agree_off (fun z hz => hread z (hρmem z hz)) hagree hvalidρ
  have hrun : run T.init (α ++ (β ++ (a' :: γ))) = run T.init π := by
    have h1 : run T.init (α ++ (β ++ (a' :: γ))) = run (run T.init α) (β ++ (a' :: γ)) :=
      Bounds.run_append T.init α (β ++ (a' :: γ))
    have h2 : run T.init π = run (run T.init α) (a :: (β ++ (a' :: γ))) := by
      rw [hdec]
      exact Bounds.run_append T.init α (a :: (β ++ (a' :: γ)))
    rw [h1, h2]
    exact run_agree_of_no_write_then (hρ := hβ) (hag := hagree) ha'v γ
  refine ⟨⟨(Bounds.valid_append T T.init α (β ++ (a' :: γ))).2 ⟨hα, hvalid'⟩, ?_⟩, ?_⟩
  · intro l hl
    rw [hrun]
    exact hπ.2 l hl
  · rw [hdec]
    simp only [List.length_append, List.length_cons]
    omega

/-- **THE MIXED CLASS THEOREM.**  If for every variable either no task action reads it or its
effects are determined, then every variable is written at most once in every shortest plan. -/
theorem wcnt_le_one_of_shortest_mix {T : Task (Fin n)} (hM : Mix T)
    {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen : π.length = minLen T) (v : Fin n) :
    M2Delta.wcnt π v ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ M2Delta.wcnt π v := by omega
  obtain ⟨α, β, γ, a, a', hdec, hav, ha'v, hβ⟩ := exists_two_writes_decomp h2
  have haπ : a ∈ π := by rw [hdec]; simp
  have ha'π : a' ∈ π := by rw [hdec]; simp
  have hamem : a ∈ T.acts := Witness.valid_imp_mem_acts hπ.1 a haπ
  have ha'mem : a' ∈ T.acts := Witness.valid_imp_mem_acts hπ.1 a' ha'π
  rcases hM v with hread | hdet
  · obtain ⟨hsol, hlen'⟩ := solve_erase_write_noRead hπ hread hdec hav ha'v hβ
    have := minLen_le hsol
    omega
  · have hnoop := DetEffect.noOpFree_of_shortest hπ hlen
    have hσ : ∀ c ∈ β, c.eff.var ≠ a'.eff.var := by
      intro c hc
      rw [ha'v]
      exact hβ c hc
    have hdec' : π = α ++ a :: β ++ a' :: γ := by
      rw [List.append_assoc]
      exact hdec
    have hne := DetEffect.val_ne_of_block (s := T.init) (π₁ := α) (σ := β) (π₂ := γ)
      (a := a) (b := a') hnoop hdec' (by rw [hav, ha'v]) hσ
    exact hne (hdet a hamem a' ha'mem hav ha'v)

/-- The mixed class is linear too. -/
theorem minLen_le_of_mix {T : Task (Fin n)} (hM : Mix T) (h : T.Solvable) : minLen T ≤ n := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec h
  have h1 : ∀ v : Fin n, M2Delta.wcnt π v ≤ 1 := fun v => wcnt_le_one_of_shortest_mix hM hπ hlen v
  have h2 : π.length = ∑ v : Fin n, M2Delta.wcnt π v := (M2Delta.sum_wcnt π).symm
  have h3 : (∑ v : Fin n, M2Delta.wcnt π v) ≤ ∑ _v : Fin n, 1 :=
    Finset.sum_le_sum (fun v _ => h1 v)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one] at h3
  omega

/-- The two-self-flip task: **in `Mix` and not in `NoCross`**, so the generalisation is strict. -/
def flipBoth : Task (Fin 2) :=
  { init := fun _ => false
    goal := {(⟨0, true⟩ : Lit (Fin 2))}
    acts := {(⟨⟨0, false⟩, ⟨0, true⟩⟩ : Action (Fin 2)),
             (⟨⟨1, false⟩, ⟨1, true⟩⟩ : Action (Fin 2))} }

theorem flipBoth_mix : Mix flipBoth := by
  intro v
  right
  intro a ha b hb hav hbv
  fin_cases v <;>
    simp only [flipBoth, Finset.mem_insert, Finset.mem_singleton] at ha hb <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl

theorem flipBoth_not_noCross : ¬ NoCross flipBoth := by
  intro h
  have hmem1 : (⟨⟨0, false⟩, ⟨0, true⟩⟩ : Action (Fin 2)) ∈ flipBoth.acts := by decide
  exact (h _ hmem1 _ hmem1) rfl

/-- **At `n = 2` both bounds are tight, which is why nothing in the `PrefInj` toolkit can improve
the pair bound by itself.**  `ClassMax.N2`'s shortest plan writes variable `0` `2 = 2^(2-1)` times
with only `2` distinct projection values (`FlipProfile.N2_attains`), so the repeat bound and the
pair bound coincide there and both are attained. -/
theorem N2_repeat_tight :
    M2Delta.wcnt ClassMax.N2.plan 0 = 2 ∧
      (projKeys (0 : Fin 2) ClassMax.N2.T.init ClassMax.N2.plan).card = 2 ∧
      ClassMax.N2.plan.length = 3 := by
  decide

end M4Profile
end Strips11

/-! ### §6  Audit (inside the file, as the standing rule requires) -/

#print axioms Strips11.M4Profile.key_self
#print axioms Strips11.M4Profile.key_of_ne
#print axioms Strips11.M4Profile.key_set_of_var
#print axioms Strips11.M4Profile.key_set
#print axioms Strips11.M4Profile.key_congr
#print axioms Strips11.M4Profile.key_step_self
#print axioms Strips11.M4Profile.projKeys_nil
#print axioms Strips11.M4Profile.projKeys_eq_of_key_eq
#print axioms Strips11.M4Profile.projKeys_cons_self
#print axioms Strips11.M4Profile.wcnt_add_card_projKeys_le
#print axioms Strips11.M4Profile.wcnt_le_length_sub_card
#print axioms Strips11.M4Profile.wcnt_le_repeats
#print axioms Strips11.M4Profile.card_projKeys_pos
#print axioms Strips11.M4Profile.shortest_two_bounds
#print axioms Strips11.M4Profile.repeats_imp_p2n
#print axioms Strips11.M4Profile.sat_step_iff
#print axioms Strips11.M4Profile.valid_iff_sat_start
#print axioms Strips11.M4Profile.run_apply_of_no_write
#print axioms Strips11.M4Profile.run_agree_off
#print axioms Strips11.M4Profile.run_agree_of_no_write_then
#print axioms Strips11.M4Profile.mem_of_mem_erase
#print axioms Strips11.M4Profile.solve_erase_write
#print axioms Strips11.M4Profile.wcnt_append
#print axioms Strips11.M4Profile.filter_eq_nil
#print axioms Strips11.M4Profile.filter_cons_self
#print axioms Strips11.M4Profile.wcnt_pos
#print axioms Strips11.M4Profile.exists_decomp_last_write
#print axioms Strips11.M4Profile.exists_two_writes_decomp
#print axioms Strips11.M4Profile.wcnt_le_one_of_shortest
#print axioms Strips11.M4Profile.minLen_le_of_noCross
#print axioms Strips11.M4Profile.copy2_minLen
#print axioms Strips11.M4Profile.copy2_wcnt
#print axioms Strips11.M4Profile.copy2_bounds_attained
#print axioms Strips11.M4Profile.Path6_repeat_sharper
#print axioms Strips11.M4Profile.N2_repeat_tight
#print axioms Strips11.M4Profile.mix_of_noCross
#print axioms Strips11.M4Profile.mix_of_effectsDetermined
#print axioms Strips11.M4Profile.valid_of_agree_off
#print axioms Strips11.M4Profile.solve_erase_write_noRead
#print axioms Strips11.M4Profile.wcnt_le_one_of_shortest_mix
#print axioms Strips11.M4Profile.minLen_le_of_mix
#print axioms Strips11.M4Profile.flipBoth_mix
#print axioms Strips11.M4Profile.flipBoth_not_noCross
