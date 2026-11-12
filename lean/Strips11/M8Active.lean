/-
  **THE FLIP PROFILE IS BOUNDED BY THE NUMBER OF ACTIVE VARIABLES.**
  (swarm smwdk3nah, member m8, direction d9 — task-extension / profile algebra)

  The record's general ceiling is `FlipProfile.wcnt_le_two_pow_sub_one`:
  a shortest plan writes any one variable at most `2^(n-1)` times.  Its content is the number of
  `v`-pairs of the cube, so it charges every variable of the task, including variables the plan
  never touches.

  This file proves the ACTIVE form, which needs no `n`:

      wcnt_le_two_pow_active :  PrefInj s π →  wcnt π v ≤ 2 ^ #(written π \ {v})

  where `written π` is the set of effect variables occurring in `π`.  Consequences:

  * `wcnt_le_two_pow_active_of_shortest` — the same for shortest plans of a task.
  * `length_le_two_pow_active` — `π.length + 1 ≤ 2 ^ #(written)` for a no-repeat plan: a length bound
    in terms of the number of ACTIVE variables, strictly improving `ClassMax.minLen_le_two_pow_sub_one`
    whenever a variable is untouched.
  * `all_written_of_big` — **the search-space reduction**: if `c * n < wcnt π v` and `2^(n-2) ≤ c*n`,
    then `π` writes EVERY variable.  So a counterexample to "profile ≤ c·n" in the range
    `2^(n-2) ≤ c*n` (for `c = 4`: `n ≤ 6`) is never sparse: no variable can be idle.
  * `six_all_written` — the concrete instance at `n = 6`, `c = 4`: a no-repeat plan with
    `wcnt π v > 24` writes all six variables.

  Why this is the activity form and not a new route: the ceiling is still exponential, so this
  does NOT bound the profile polynomially; it says the profile's ceiling is a function of the
  ACTIVE part only.  Its use is to the refutation side (a counterexample cannot hide behind idle
  variables) and to the class side (a task whose plans have a bounded active-set size has a fixed
  profile ceiling, however large `n` is).

  Mechanism, all of it from the tree: `M3Rep.wcnt_le_card_projKeys` (write count ≤ number of distinct
  projections onto the other coordinates) plus the new counting fact that the visited projections of
  a plan writing only `S ∪ {v}` inject into `S → Bool`.  No geodesy beyond prefix injectivity.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`.
-/
import Strips11.M3Rep
import Strips11.M4Profile
import Strips11.FlipProfile
import Strips11.M2Delta

set_option maxHeartbeats 1000000

namespace Strips11
namespace M8Active

open Strips11.Witness
open Strips11.FlipProfile
open Strips11.M4Profile

variable {n : ℕ}

/-! ### §0  The set of variables a plan writes -/

/-- The set of effect variables occurring in `π`. -/
def wrSet (π : List (Action (Fin n))) : Finset (Fin n) :=
  π.foldr (fun a acc => insert a.eff.var acc) ∅

@[simp] theorem wrSet_nil : wrSet ([] : List (Action (Fin n))) = ∅ := rfl

@[simp] theorem wrSet_cons (a : Action (Fin n)) (t : List (Action (Fin n))) :
    wrSet (a :: t) = insert a.eff.var (wrSet t) := rfl

/-- Every action of the plan writes into `wrSet π`. -/
theorem eff_mem_wrSet (π : List (Action (Fin n))) : ∀ a ∈ π, a.eff.var ∈ wrSet π := by
  induction π with
  | nil => intro a ha; exact absurd ha (List.not_mem_nil)
  | cons b t ih =>
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih a ha)

/-- A positive write count means the variable is written. -/
theorem mem_wrSet_of_wcnt_pos {π : List (Action (Fin n))} {v : Fin n}
    (h : 0 < M2Delta.wcnt π v) : v ∈ wrSet π := by
  induction π with
  | nil => simp [M2Delta.wcnt_nil] at h
  | cons a t ih =>
      rw [M2Delta.wcnt_cons'] at h
      by_cases ha : a.eff.var = v
      · rw [← ha]; exact Finset.mem_insert_self _ _
      · rw [if_neg ha, Nat.add_zero] at h
        exact Finset.mem_insert_of_mem (ih h)

/-! ### §1  Every visited projection is the projection of a prefix state -/

/-- A key in `projKeys v s π` comes from an actual prefix state of the plan. -/
theorem exists_take_of_mem_projKeys (v : Fin n) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)) {k : State (Fin n)},
      k ∈ projKeys v s π → ∃ i, i ≤ π.length ∧ k = key v (run s (π.take i)) := by
  intro π
  induction π with
  | nil =>
      intro s k hk
      have hk' : k = key v s := by simpa [projKeys_nil] using hk
      exact ⟨0, by simp, by rw [hk']; rfl⟩
  | cons a t ih =>
      intro s k hk
      rcases Finset.mem_insert.1 hk with hk' | hk'
      · exact ⟨0, by simp, by rw [hk']; rfl⟩
      · obtain ⟨i, hi, hik⟩ := ih (step s a) hk'
        exact ⟨i + 1, by simp; omega, by rw [hik, List.take_succ_cons]; rfl⟩

/-! ### §2  Keys agreeing on a set `S` of coordinates are equal -/

/-- Two states agreeing on `S` and outside `S ∪ {v}` have the same key. -/
theorem key_congr_of_restrict (v : Fin n) (S : Finset (Fin n)) {b₁ b₂ : State (Fin n)}
    (hS : ∀ u : {u // u ∈ S}, b₁ u.1 = b₂ u.1)
    (hout : ∀ u, u ∉ S → u ≠ v → b₁ u = b₂ u) :
    key v b₁ = key v b₂ := by
  refine key_congr (v := v) ?_
  intro w hw
  by_cases hwS : w ∈ S
  · exact hS ⟨w, hwS⟩
  · exact hout w hwS hw

/-- A variable outside the written set keeps its value along every prefix. -/
theorem run_take_eq_of_not_mem (v : Fin n) (S : Finset (Fin n)) (s : State (Fin n))
    (π : List (Action (Fin n))) (hW : ∀ a ∈ π, a.eff.var ∈ S ∨ a.eff.var = v)
    {u : Fin n} (huS : u ∉ S) (huv : u ≠ v) (k : ℕ) :
    (run s (π.take k)) u = s u := by
  refine M4Profile.run_apply_of_no_write (v := u) s (π.take k) ?_
  intro z hz
  have hz' : z ∈ π := List.mem_of_mem_take hz
  rcases hW z hz' with h | h
  · rintro rfl; exact huS h
  · rintro rfl; exact huv h

/-- **The restriction map is injective on the visited projections**, provided the plan writes only
variables of `S ∪ {v}` and `v ∉ S`. -/
theorem restrict_injOn (v : Fin n) (S : Finset (Fin n)) (hv : v ∉ S) (s : State (Fin n))
    (π : List (Action (Fin n))) (hW : ∀ a ∈ π, a.eff.var ∈ S ∨ a.eff.var = v) :
    Set.InjOn (fun k : State (Fin n) => fun u : {u // u ∈ S} => k u.1) ↑(projKeys v s π) := by
  intro x hx y hy hxy
  obtain ⟨i, -, hix⟩ := exists_take_of_mem_projKeys v π s hx
  obtain ⟨j, -, hjy⟩ := exists_take_of_mem_projKeys v π s hy
  rw [hix, hjy]
  refine key_congr_of_restrict v S ?_ ?_
  · intro u
    have huS : u.1 ∈ S := u.2
    have huv : u.1 ≠ v := fun hc => hv (hc ▸ huS)
    have hxy' : x u.1 = y u.1 := congrFun hxy u
    calc (run s (π.take i)) u.1 = key v (run s (π.take i)) u.1 := (key_of_ne _ huv).symm
      _ = x u.1 := by rw [← hix]
      _ = y u.1 := hxy'
      _ = key v (run s (π.take j)) u.1 := by rw [← hjy]
      _ = (run s (π.take j)) u.1 := key_of_ne _ huv
  · intro u huS huv
    rw [run_take_eq_of_not_mem v S s π hW huS huv, run_take_eq_of_not_mem v S s π hW huS huv]

/-! ### §3  The number of visited projections, in terms of the written variables -/

/-- **A plan writing only `S ∪ {v}` visits at most `2 ^ #S` distinct projections.** -/
theorem card_projKeys_le_two_pow (v : Fin n) (S : Finset (Fin n)) (hv : v ∉ S) (s : State (Fin n))
    (π : List (Action (Fin n))) (hW : ∀ a ∈ π, a.eff.var ∈ S ∨ a.eff.var = v) :
    (projKeys v s π).card ≤ 2 ^ S.card := by
  classical
  have hinj := restrict_injOn v S hv s π hW
  have hcard : ((projKeys v s π).image
      (fun k : State (Fin n) => fun u : {u // u ∈ S} => k u.1)).card
      = (projKeys v s π).card := Finset.card_image_of_injOn hinj
  calc (projKeys v s π).card
      = ((projKeys v s π).image
          (fun k : State (Fin n) => fun u : {u // u ∈ S} => k u.1)).card := hcard.symm
    _ ≤ Fintype.card ({u // u ∈ S} → Bool) := Finset.card_le_univ _
    _ = 2 ^ S.card := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-! ### §4  The active profile ceiling and the active length bound -/

/-- **THE ACTIVE PROFILE CEILING.**  A plan with distinct prefix states writes `v` at most
`2 ^ #(written \ {v})` times.  No `n` appears; only the variables the plan actually writes. -/
theorem wcnt_le_two_pow_active (v : Fin n) {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : PrefInj s π) :
    M2Delta.wcnt π v ≤ 2 ^ ((wrSet π).erase v).card := by
  have hW : ∀ a ∈ π, a.eff.var ∈ (wrSet π).erase v ∨ a.eff.var = v := by
    intro a ha
    by_cases hc : a.eff.var = v
    · exact Or.inr hc
    · exact Or.inl (Finset.mem_erase.2 ⟨hc, eff_mem_wrSet π a ha⟩)
  have h1 := M3Rep.wcnt_le_card_projKeys (n := n) v h
  have h2 := card_projKeys_le_two_pow v ((wrSet π).erase v) (by simp) s π hW
  omega

/-- The active ceiling for a shortest plan of a task. -/
theorem wcnt_le_two_pow_active_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (v : Fin n) (hsol : T.Solves π) (hlen : π.length = minLen T) :
    M2Delta.wcnt π v ≤ 2 ^ ((wrSet π).erase v).card :=
  wcnt_le_two_pow_active v (prefInj_of_shortest hsol hlen)

/-- **THE ACTIVE LENGTH BOUND.**  A no-repeat plan writing `m` variables has `|π| + 1 ≤ 2 ^ m`:
its length is exponential only in the ACTIVE variables.  (Compare
`ClassMax.minLen_le_two_pow_sub_one`, which charges all `n`.) -/
theorem length_le_two_pow_active {s : State (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hv : v ∈ wrSet π) (h : PrefInj s π) :
    π.length + 1 ≤ 2 ^ (wrSet π).card := by
  have hW : ∀ a ∈ π, a.eff.var ∈ (wrSet π).erase v ∨ a.eff.var = v := by
    intro a ha
    by_cases hc : a.eff.var = v
    · exact Or.inr hc
    · exact Or.inl (Finset.mem_erase.2 ⟨hc, eff_mem_wrSet π a ha⟩)
  have h1 : (projKeys v s π).card ≤ 2 ^ ((wrSet π).erase v).card :=
    card_projKeys_le_two_pow v ((wrSet π).erase v) (by simp) s π hW
  have h2 := M3Rep.two_mul_card_projKeys_ge (n := n) v h
  have hc : ((wrSet π).erase v).card + 1 = (wrSet π).card := Finset.card_erase_add_one hv
  have hp : 2 * 2 ^ ((wrSet π).erase v).card = 2 ^ (wrSet π).card := by
    rw [← hc, pow_succ']
  omega

/-! ### §5  The monotonicity corollary: a big write count forces many active variables -/

/-- A big write count forces a big active set. -/
theorem two_pow_active_of_big {c : ℕ} {s : State (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (h : PrefInj s π) (hbig : c * n < M2Delta.wcnt π v) :
    c * n < 2 ^ ((wrSet π).erase v).card :=
  lt_of_lt_of_le hbig (wcnt_le_two_pow_active v h)

/-- **THE SEARCH-SPACE REDUCTION.**  If the profile of a no-repeat plan beats `c * n` while
`2 ^ (n - 2) ≤ c * n`, then the plan writes EVERY variable of the task: a counterexample in that
range cannot hide behind idle variables. -/
theorem all_written_of_big {c : ℕ} {s : State (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hn : 2 ≤ n) (h : PrefInj s π) (hbig : c * n < M2Delta.wcnt π v)
    (hle : 2 ^ (n - 2) ≤ c * n) :
    ∀ u, u ∈ wrSet π := by
  classical
  intro u
  by_contra hu
  have hpos : 0 < M2Delta.wcnt π v := by omega
  have hv : v ∈ wrSet π := mem_wrSet_of_wcnt_pos hpos
  -- the written set misses `u`, so it has at most `n - 1` elements, and `erase v` at most `n - 2`
  have hsub : wrSet π ⊆ Finset.univ.erase u := by
    intro w hw
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ w⟩
    rintro rfl
    exact hu hw
  have hc1 : (wrSet π).card ≤ (Finset.univ.erase u : Finset (Fin n)).card :=
    Finset.card_le_card hsub
  have hc2 : (Finset.univ.erase u : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have hc3 : ((wrSet π).erase v).card = (wrSet π).card - 1 := Finset.card_erase_of_mem hv
  have hc4 : ((wrSet π).erase v).card ≤ n - 2 := by omega
  have hmono : 2 ^ ((wrSet π).erase v).card ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) hc4
  have hceil := wcnt_le_two_pow_active v h
  omega

/-- **THE `n = 6` INSTANCE.**  Any no-repeat plan writing one variable more than `24 = 4 * 6` times
writes all six variables.  (With `P4n` machine-checked for `n ≤ 5` and no counterexample below
`n = 6`, this is exactly the shape a first counterexample would have to take.) -/
theorem six_all_written {s : State (Fin 6)} {π : List (Action (Fin 6))} {v : Fin 6}
    (h : PrefInj s π) (hbig : 24 < M2Delta.wcnt π v) : ∀ u, u ∈ wrSet π :=
  all_written_of_big (c := 4) (n := 6) (by norm_num) h (by omega) (by norm_num)

#print axioms Strips11.M8Active.wcnt_le_two_pow_active
#print axioms Strips11.M8Active.wcnt_le_two_pow_active_of_shortest
#print axioms Strips11.M8Active.length_le_two_pow_active
#print axioms Strips11.M8Active.two_pow_active_of_big
#print axioms Strips11.M8Active.all_written_of_big
#print axioms Strips11.M8Active.six_all_written

/-! ### §6  Concatenation cannot amplify: the segment form -/

/-- Write counts add over a concatenation. -/
theorem wcnt_append' (α β : List (Action (Fin n))) (v : Fin n) :
    M2Delta.wcnt (α ++ β) v = M2Delta.wcnt α v + M2Delta.wcnt β v := by
  induction α with
  | nil => simp [M2Delta.wcnt_nil]
  | cons a t ih =>
      rw [List.cons_append, M2Delta.wcnt_cons', ih, M2Delta.wcnt_cons']
      split <;> omega

/-- The state after `|α| + k` steps of `α ++ β` is the state after `k` steps of `β` from `run s α`. -/
theorem run_take_append (s : State (Fin n)) (α β : List (Action (Fin n))) :
    ∀ k, run s ((α ++ β).take (α.length + k)) = run (run s α) (β.take k) := by
  intro k
  induction α generalizing s with
  | nil =>
      simp only [List.nil_append, List.length_nil, Nat.zero_add]
      rfl
  | cons a t ih =>
      have hlen : (a :: t).length + k = (t.length + k) + 1 := by simp; omega
      rw [hlen]
      show run (step s a) ((t ++ β).take (t.length + k)) = run (run (step s a) t) (β.take k)
      exact ih (step s a)

/-- Prefix injectivity of a concatenation restricts to its second part. -/
theorem prefInj_append_right {s : State (Fin n)} {α β : List (Action (Fin n))}
    (h : PrefInj s (α ++ β)) : PrefInj (run s α) β := by
  intro i j hi hj heq
  have h1 : α.length + i ≤ (α ++ β).length := by simp; omega
  have h2 : α.length + j ≤ (α ++ β).length := by simp; omega
  have hmain := h (α.length + i) (α.length + j) h1 h2 (by
    rw [run_take_append s α β i, run_take_append s α β j, heq])
  omega

/-- The written set is contained in any set containing every effect variable. -/
theorem wrSet_subset {B : Finset (Fin n)} {β : List (Action (Fin n))}
    (h : ∀ a ∈ β, a.eff.var ∈ B) : wrSet β ⊆ B := by
  induction β with
  | nil => intro w hw; simp at hw
  | cons a t ih =>
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact h a (List.mem_cons_self ..)
      · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) hw

/-- **SEGMENT FORM: CONCATENATION CANNOT AMPLIFY.**  If a no-repeat plan is split into `α ++ β` and
the second part writes only variables of `S ∪ {v}` (`v ∉ S`), then the second part writes `v` at most
`2 ^ #S` times — whatever the first part does.  So the profile of a plan is at most the sum, over a
split into segments, of `2 ^ #(active variables of that segment)`: amplification is possible only
inside ONE segment, never across a concatenation. -/
theorem segment_wcnt_le (v : Fin n) (S : Finset (Fin n)) (hv : v ∉ S) {s : State (Fin n)}
    {α β : List (Action (Fin n))} (h : PrefInj s (α ++ β))
    (hW : ∀ a ∈ β, a.eff.var ∈ S ∨ a.eff.var = v) :
    M2Delta.wcnt β v ≤ 2 ^ S.card := by
  have hp : PrefInj (run s α) β := prefInj_append_right h
  have hmain := wcnt_le_two_pow_active (s := run s α) (π := β) v hp
  have hsub : wrSet β ⊆ insert v S := by
    refine wrSet_subset ?_
    intro a ha
    rcases hW a ha with h' | h'
    · exact Finset.mem_insert_of_mem h'
    · rw [h']; exact Finset.mem_insert_self v S
  have hcard : ((wrSet β).erase v).card ≤ S.card := by
    refine Finset.card_le_card ?_
    intro w hw
    obtain ⟨hwv, hwβ⟩ := Finset.mem_erase.1 hw
    rcases Finset.mem_insert.1 (hsub hwβ) with h' | h'
    · exact absurd h' hwv
    · exact h'
  have hmono : 2 ^ ((wrSet β).erase v).card ≤ 2 ^ S.card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  omega

#print axioms Strips11.M8Active.wcnt_append'
#print axioms Strips11.M8Active.run_take_append
#print axioms Strips11.M8Active.prefInj_append_right
#print axioms Strips11.M8Active.segment_wcnt_le

end M8Active
end Strips11
