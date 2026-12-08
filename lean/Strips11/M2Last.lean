/-
  **JUSTIFIED WRITES AND THE SPLICING LEMMA** (swarm smwd9ibe0, member m2, direction d4).

  Two structural facts about *shortest* plans of a STRIPS-1-1 task, both proved here from
  scratch and both hypothesis-free (no `NoSelf`, no class hypothesis, no gates):

  * `exists_shorter_of_agree` -- **the splicing lemma**, the strict generalisation of
    `FlipProfile.prefInj_of_shortest` (which is the special case "two prefix states equal").
    If two prefix states `s_i`, `s_j` (`i < j`) agree on every variable READ in the suffix after
    `j` and on every goal variable, then deleting the block `[i, j)` yields a shorter SOLVING
    plan.  Consequently equality of prefix states is much stronger than needed: only the
    *suffix-read* part and the *goal* part of the state have to agree.

  * `write_justified` -- every step of a shortest plan is justified: a step writing `v` is
    followed by a later step READING `v`, unless some goal literal is at `v`.  This is the
    "last write is used" rule; it is what makes the justification map of `Strips11.Justify`
    terminate only at goal variables, and it excludes a whole family of would-be
    counterexample shapes (a variable written and never read again, and not in the goal, cannot
    be written at all in a shortest plan).

  Corollaries: `write_read_after_of_not_goal` (a variable that is NOT a goal variable is read
  after EVERY one of its writes), `last_step_writes_goal` (the LAST step of a shortest plan
  writes a goal variable), `write_not_read_after_is_goal` (contrapositive form), and
  `cex_offending_read` (the offending variable of any `P4n` counterexample must be read by some
  task action, so the per-interval payment analysis always has a nonempty reader set).

  PRIOR ART IN THE TREE, stated so the delta is checkable (nothing below is claimed as new):

  * `Elim.last_step_var_has_goal` is the *last-step* case of `write_justified`, proved there by
    goal erasure (`Elim.minLen_eraseGoalsVar_add_one_le`); `write_justified` is the general form
    for EVERY write, which goal erasure does not give (erasing the goal literal of a variable
    written in the middle of a plan changes the plan's own optimality argument).
  * `Justify.exists_read_between` / `Reloc.no_irrelevant_block` is the *between two writes* case:
    a write that is followed by another write of the same variable must be followed by a READ of
    it.  `write_justified` is the remaining case (the last write of a variable), and the two
    together give: in a shortest plan every write of `v` is followed by a read of `v`, unless `v`
    occurs in the goal.  That is the missing half that makes the terminals of the `Justify` chain
    decomposition goal variables.
  * `WindowBound.exists_short_of_agree` deletes an excursion that is invisible on a CLOSED window
    `C` (every step acts inside `C`) and concludes agreement on `C` only; here the window is
    arbitrary: only the variables READ IN THE SUFFIX and the goal variables have to agree, and the
    goal transfer is part of the conclusion.  `not_shortest_of_eq_states` shows the equality case
    (prefix injectivity, `FlipProfile.prefInj_of_shortest`) is the `i < j = |pi|` instance.
  * `wcnt_le_one_of_unread` is a two-line specialisation of the `Mix`/`NoCross` route
    (`M4Profile.solve_erase_write_noRead`), recorded only because `cex_offending_read` uses it.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`
  over tasks.
-/
import Strips11.M4Profile
import Strips11.GateFree

set_option maxHeartbeats 1000000

namespace Strips11
namespace M2Last

open Strips11.Witness

variable {n : ℕ}

/-! ## 1  How the value of one variable evolves under a run -/

/-- **A variable nobody writes in `σ` keeps its value.** -/
theorem run_apply_of_not_writes (s : State (Fin n)) (σ : List (Action (Fin n))) (z : Fin n)
    (h : ∀ a ∈ σ, a.eff.var ≠ z) : run s σ z = s z := by
  induction σ generalizing s with
  | nil => rfl
  | cons a σ ih =>
      have ha : a.eff.var ≠ z := h a (by simp)
      have hσ : ∀ b ∈ σ, b.eff.var ≠ z := fun b hb => h b (by simp [hb])
      show run (step s a) σ z = s z
      rw [ih (step s a) hσ]
      exact State.set_other s a.eff (fun hz => ha hz.symm)

/-- **A variable written somewhere in `σ` ends with the same value from any two start states.**
Its final value is the value of the last step of `σ` writing it. -/
theorem run_apply_eq_of_writes (s t : State (Fin n)) (σ : List (Action (Fin n))) (z : Fin n)
    (h : ∃ a ∈ σ, a.eff.var = z) : run s σ z = run t σ z := by
  induction σ generalizing s t with
  | nil => obtain ⟨a, ha, _⟩ := h; simp at ha
  | cons a σ ih =>
      obtain ⟨b, hb, hbz⟩ := h
      show run (step s a) σ z = run (step t a) σ z
      by_cases haz : a.eff.var = z
      · by_cases hσ : ∃ c ∈ σ, c.eff.var = z
        · exact ih (step s a) (step t a) hσ
        · have hσ' : ∀ c ∈ σ, c.eff.var ≠ z := fun c hc he => hσ ⟨c, hc, he⟩
          rw [run_apply_of_not_writes (step s a) σ z hσ',
              run_apply_of_not_writes (step t a) σ z hσ']
          show (s.set a.eff) z = (t.set a.eff) z
          rw [← haz, State.set_same, State.set_same]
      · have hb' : ∃ c ∈ σ, c.eff.var = z := by
          rcases List.mem_cons.mp hb with h' | h'
          · exact absurd (h' ▸ hbz) haz
          · exact ⟨b, h', hbz⟩
        exact ih (step s a) (step t a) hb'

/-! ## 2  Validity transfers across states that agree on the variables read -/

/-- **Applicability only depends on the read variables.**  If `s` and `t` agree on every
variable read by a step of `σ`, then any run of `σ` valid from `t` is valid from `s`. -/
theorem valid_of_agree_on_reads {T : Task (Fin n)} {s t : State (Fin n)}
    (σ : List (Action (Fin n)))
    (hag : ∀ z, (∃ a ∈ σ, a.pre.var = z) → s z = t z) (hv : T.Valid t σ) : T.Valid s σ := by
  induction σ generalizing s t with
  | nil => exact hv
  | cons a σ ih =>
      obtain ⟨haT, hsat, hrest⟩ := hv
      have hs : s.Sat a.pre := by
        show s a.pre.var = a.pre.val
        rw [hag a.pre.var ⟨a, by simp, rfl⟩]
        exact hsat
      refine ⟨haT, hs, ih ?_ hrest⟩
      intro z hz
      have h := hag z (by obtain ⟨b, hb, hbz⟩ := hz; exact ⟨b, by simp [hb], hbz⟩)
      show (s.set a.eff) z = (t.set a.eff) z
      by_cases hz' : z = a.eff.var
      · rw [hz', State.set_same, State.set_same]
      · rw [State.set_other s a.eff hz', State.set_other t a.eff hz']
        exact h

/-! ## 3  The splicing lemma (strict generalisation of prefix injectivity) -/

/-- The state after `j+1` steps is the state after `j` steps with the `j`-th effect applied. -/
theorem run_take_succ (s : State (Fin n)) (π : List (Action (Fin n))) {j : ℕ}
    (hj : j < π.length) : run s (π.take (j + 1)) = step (run s (π.take j)) π[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, Bounds.run_append]
  rfl

/-- **THE SPLICING LEMMA.**  Let `π` solve `T` and let `i < j ≤ |π|`.  If the two prefix
states `run T.init (π.take i)` and `run T.init (π.take j)` agree on every variable read in the
suffix `π.drop j` and on every variable occurring in a goal literal, then deleting the block
`[i, j)` produces a shorter plan that still solves `T` — so `π` was not shortest.

Taking `j = |π|`, `i < |π|` and observing that the suffix is empty recovers the statement that
no proper prefix of a shortest plan already solves the goal; taking additionally `s_i = s_j`
recovers prefix injectivity (`FlipProfile.prefInj_of_shortest`). -/
theorem exists_shorter_of_agree {T : Task (Fin n)} {π : List (Action (Fin n))} (hπ : T.Solves π)
    {i j : ℕ} (hij : i < j) (hj : j ≤ π.length)
    (hreads : ∀ z, (∃ a ∈ π.drop j, a.pre.var = z) →
      run T.init (π.take i) z = run T.init (π.take j) z)
    (hgoal : ∀ l ∈ T.goal, run T.init (π.take i) l.var = run T.init (π.take j) l.var) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length < π.length := by
  have hvalI : T.Valid T.init (π.take i) :=
    ((Bounds.valid_append T T.init (π.take i) (π.drop i)).1
      (by rw [List.take_append_drop]; exact hπ.1)).1
  have hvalJ : T.Valid (run T.init (π.take j)) (π.drop j) :=
    ((Bounds.valid_append T T.init (π.take j) (π.drop j)).1
      (by rw [List.take_append_drop]; exact hπ.1)).2
  have hvalI' : T.Valid (run T.init (π.take i)) (π.drop j) :=
    valid_of_agree_on_reads (π.drop j) hreads hvalJ
  have hvalid : T.Valid T.init (π.take i ++ π.drop j) :=
    (Bounds.valid_append T T.init (π.take i) (π.drop j)).2 ⟨hvalI, hvalI'⟩
  refine ⟨π.take i ++ π.drop j, ⟨hvalid, ?_⟩, ?_⟩
  · intro l hl
    show run T.init (π.take i ++ π.drop j) l.var = l.val
    rw [Bounds.run_append]
    have hJJ : run (run T.init (π.take j)) (π.drop j) l.var = l.val := by
      rw [← Bounds.run_append, List.take_append_drop]
      exact hπ.2 l hl
    by_cases hw : ∃ a ∈ π.drop j, a.eff.var = l.var
    · have h1 : run (run T.init (π.take i)) (π.drop j) l.var
          = run (run T.init (π.take j)) (π.drop j) l.var :=
        run_apply_eq_of_writes _ _ _ _ hw
      rw [h1, hJJ]
    · have h1 : run (run T.init (π.take i)) (π.drop j) l.var
          = run T.init (π.take i) l.var :=
        run_apply_of_not_writes _ _ _ (fun a ha he => hw ⟨a, ha, he⟩)
      have h2 : run (run T.init (π.take j)) (π.drop j) l.var
          = run T.init (π.take j) l.var :=
        run_apply_of_not_writes _ _ _ (fun a ha he => hw ⟨a, ha, he⟩)
      rw [h2] at hJJ
      rw [h1, hgoal l hl]
      exact hJJ
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

/-- **Prefix injectivity is the special case `s_i = s_j`, `j = |π|`.**  So
`exists_shorter_of_agree` subsumes `FlipProfile.prefInj_of_shortest`. -/
theorem not_shortest_of_eq_states {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) {i j : ℕ} (hij : i < j) (hj : j ≤ π.length)
    (heq : run T.init (π.take i) = run T.init (π.take j)) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length < π.length :=
  exists_shorter_of_agree hπ hij hj (fun _ _ => by rw [heq]) (fun _ _ => by rw [heq])

/-! ## 4  A write nobody reads again is deletable -/

/-- **Deleting a single write.**  If the step at `j` writes `v`, no goal literal is at `v`, and
no step after `j` reads `v`, then deleting that step gives a shorter solving plan.  (The state
after `j` differs from the state after `j+1` only at `v`; nothing later reads `v` and no goal
literal mentions `v`.) -/
theorem exists_shorter_of_write_unread_after {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) {j : ℕ} (hj : j < π.length)
    (hgoal : ∀ l ∈ T.goal, l.var ≠ π[j].eff.var)
    (hno : ∀ a ∈ π.drop (j + 1), a.pre.var ≠ π[j].eff.var) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length < π.length := by
  refine exists_shorter_of_agree (i := j) (j := j + 1) hπ (Nat.lt_succ_self j) (by omega) ?_ ?_
  · intro z hz
    rw [run_take_succ T.init π hj]
    obtain ⟨a, ha, hza⟩ := hz
    have hne : z ≠ π[j].eff.var := by rw [← hza]; exact hno a ha
    show run T.init (π.take j) z = (run T.init (π.take j)).set π[j].eff z
    exact (State.set_other _ _ hne).symm
  · intro l hl
    rw [run_take_succ T.init π hj]
    show run T.init (π.take j) l.var = (run T.init (π.take j)).set π[j].eff l.var
    exact (State.set_other _ _ (hgoal l hl)).symm

/-- **EVERY WRITE OF A SHORTEST PLAN IS JUSTIFIED.**  If the step at `j` writes `v`, then either
some goal literal is at `v`, or some step AFTER `j` reads `v`. -/
theorem write_justified {T : Task (Fin n)} {π : List (Action (Fin n))} (hπ : T.Solves π)
    (hlen : π.length = minLen T) {j : ℕ} (hj : j < π.length) :
    (∃ l ∈ T.goal, l.var = π[j].eff.var) ∨
      (∃ a ∈ π.drop (j + 1), a.pre.var = π[j].eff.var) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : ∀ l ∈ T.goal, l.var ≠ π[j].eff.var := fun l hl he => h1 ⟨l, hl, he⟩
  have h2' : ∀ a ∈ π.drop (j + 1), a.pre.var ≠ π[j].eff.var := fun a ha he => h2 ⟨a, ha, he⟩
  obtain ⟨π', hπ', hlen'⟩ := exists_shorter_of_write_unread_after hπ hj h1' h2'
  have := minLen_le hπ'
  omega

/-- **A variable that is not a goal variable is read after every one of its writes.**  This is the
sharp form used to hunt counterexamples: writing such a variable again is only possible if the
previous write was consumed by a read. -/
theorem write_read_after_of_not_goal {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) {v : Fin n}
    (hvg : ∀ l ∈ T.goal, l.var ≠ v) {j : ℕ} (hj : j < π.length) (hev : π[j].eff.var = v) :
    ∃ a ∈ π.drop (j + 1), a.pre.var = v := by
  rcases write_justified hπ hlen hj with h | h
  · obtain ⟨l, hl, hlv⟩ := h
    exact absurd (hev ▸ hlv) (hvg l hl)
  · rwa [hev] at h

/-- **THE LAST STEP OF A SHORTEST PLAN WRITES A GOAL VARIABLE.**  Nothing can be read after the
last step, so `write_justified` forces the goal alternative. -/
theorem last_step_writes_goal {T : Task (Fin n)} {π : List (Action (Fin n))} (hπ : T.Solves π)
    (hlen : π.length = minLen T) (hne : 0 < π.length) :
    ∃ l ∈ T.goal, l.var = π[π.length - 1].eff.var := by
  have hj : π.length - 1 < π.length := by omega
  rcases write_justified hπ hlen hj with h | h
  · exact h
  · obtain ⟨a, ha, _⟩ := h
    have hlen0 : π.length - 1 + 1 = π.length := by omega
    rw [hlen0] at ha
    simp at ha

/-- Contrapositive packaging of `exists_shorter_of_write_unread_after`. -/
theorem write_not_read_after_is_goal {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) {j : ℕ} (hj : j < π.length)
    (hno : ∀ a ∈ π.drop (j + 1), a.pre.var ≠ π[j].eff.var) :
    ∃ l ∈ T.goal, l.var = π[j].eff.var := by
  by_contra hcon
  have hgoal : ∀ l ∈ T.goal, l.var ≠ π[j].eff.var := fun l hl he => hcon ⟨l, hl, he⟩
  obtain ⟨π', hπ', hlen'⟩ := exists_shorter_of_write_unread_after hπ hj hgoal hno
  have := minLen_le hπ'
  omega

/-- **A variable no task action reads is written at most once in a shortest plan.** -/
theorem wcnt_le_one_of_unread {T : Task (Fin n)} {v : Fin n}
    (hread : ∀ a ∈ T.acts, a.pre.var ≠ v) {π : List (Action (Fin n))} (hπ : T.Solves π)
    (hlen : π.length = minLen T) : M2Delta.wcnt π v ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ M2Delta.wcnt π v := by omega
  obtain ⟨α, β, γ, a, a', hdec, hav, ha'v, hβ⟩ := M4Profile.exists_two_writes_decomp (v := v) h2
  obtain ⟨hsol, hlen'⟩ := M4Profile.solve_erase_write_noRead hπ hread hdec hav ha'v hβ
  have := minLen_le hsol
  omega

/-- **The last step of a shortest plan never writes a non-goal variable.** -/
theorem last_step_not_nonGoal {T : Task (Fin n)} {π : List (Action (Fin n))} (hπ : T.Solves π)
    (hlen : π.length = minLen T) (hne : 0 < π.length) {v : Fin n}
    (hvg : ∀ l ∈ T.goal, l.var ≠ v) : π[π.length - 1].eff.var ≠ v := by
  intro hev
  have hj : π.length - 1 < π.length := by omega
  obtain ⟨a, ha, _⟩ := write_read_after_of_not_goal hπ hlen hvg hj hev
  have hlen0 : π.length - 1 + 1 = π.length := by omega
  rw [hlen0] at ha
  simp at ha

/-- **A counterexample's offending variable is READ at least `4n` times** (so at least `4n` steps
of the plan write other variables).  Needs `NoSelf` only to import `M5Gate.noBadPair_of_minLen`. -/
theorem cex_rcnt_ge {T : Task (Fin n)} (hself : M2Delta.NoSelf T) {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) {v : Fin n}
    (hbig : 4 * n < M2Delta.wcnt π v) : 4 * n ≤ M5Gate.rcnt π v := by
  have hnb : ¬ M5Gate.BadPair v π := M5Gate.noBadPair_of_minLen hself hπ hlen v
  have h1 : M2Delta.wcnt π v ≤ M5Gate.rcnt π v + 1 := M5Gate.wcnt_le_rcnt hnb
  omega

/-- **The offending variable of a `P4n` counterexample is read by the task.**  A variable no task
action reads is written at most once in a shortest plan (`M4Profile`), in particular at most
`4n`.  So any counterexample has a nonempty reader set and the interval payment analysis of
directions 2 and 3 always applies to it. -/
theorem cex_offending_read {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) {v : Fin n}
    (hbig : 4 * n < M2Delta.wcnt π v) :
    ∃ a ∈ T.acts, a.pre.var = v := by
  by_contra hcon
  push Not at hcon
  have h1 : M2Delta.wcnt π v ≤ 1 := wcnt_le_one_of_unread hcon hπ hlen
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) v.isLt
  omega

#print axioms Strips11.M2Last.run_apply_of_not_writes
#print axioms Strips11.M2Last.run_apply_eq_of_writes
#print axioms Strips11.M2Last.valid_of_agree_on_reads
#print axioms Strips11.M2Last.run_take_succ
#print axioms Strips11.M2Last.exists_shorter_of_agree
#print axioms Strips11.M2Last.exists_shorter_of_write_unread_after
#print axioms Strips11.M2Last.not_shortest_of_eq_states
#print axioms Strips11.M2Last.write_justified
#print axioms Strips11.M2Last.write_read_after_of_not_goal
#print axioms Strips11.M2Last.last_step_writes_goal
#print axioms Strips11.M2Last.write_not_read_after_is_goal
#print axioms Strips11.M2Last.wcnt_le_one_of_unread
#print axioms Strips11.M2Last.last_step_not_nonGoal
#print axioms Strips11.M2Last.cex_rcnt_ge
#print axioms Strips11.M2Last.cex_offending_read

end M2Last
end Strips11
