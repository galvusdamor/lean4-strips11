/-
  **m3 / smwdk3nah — SHARPENED SPLICING (a geodesy lemma).**

  `M2Last.exists_shorter_of_agree` deletes the block `[i, j)` of a solving plan provided the two
  prefix states agree on

    * every variable READ in the suffix `π.drop j`, and
    * every variable occurring in a GOAL literal.

  The second condition is stronger than it needs to be: a goal variable that the suffix WRITES is
  overwritten before the goal is tested, so agreement on it is irrelevant.  This file proves the
  sharpened form (goal agreement only for goal variables the suffix never writes), recovers the
  tree's lemma as the special case, and draws the consequences the counting route consumes:

  * `exists_separator_of_shortest` — sharpened *prefix injectivity*: between any two prefix
    positions of a shortest plan there is a separating variable which is either read in the suffix
    or is a goal variable the suffix never writes;
  * `proj_pair_needs_read_or_goal` — the form the `M3Rep`/`M4Profile` projection currency consumes:
    two prefix states agreeing on every variable except `v` force the suffix to READ `v`, unless
    `v` is a goal variable the suffix never writes;
  * `not_written_of_not_read` — a variable that the plan never reads and the goal does not mention
    is never written (shape-map shadow, now derived from geodesy alone).

  Status: the hypothesis set of `exists_shorter_of_agree_of_unwritten` is in general a proper
  subset of the tree's, so this is a strict strengthening of the splicing tool.  It does NOT by
  itself change any count: the campaign's problem stays open.  Axioms: the standard three.

  Build (from repo root):
    LEAN_PATH="lean:$LEAN_PATH" lean .ultramath/smwdk3nah/m3/M3Splice.lean
-/
import Strips11.M2Last
import Strips11.FlipProfile

set_option maxHeartbeats 1000000

namespace Strips11
namespace M3Splice

open Strips11.Witness

variable {n : ℕ}

/-! ## 1  The sharpened splicing lemma -/

/-- **SHARPENED SPLICING.**  Let `π` solve `T` and let `i < j ≤ |π|`.  If the prefix states at `i`
and `j` agree on every variable read in the suffix `π.drop j`, and on every goal variable that the
suffix `π.drop j` never writes, then deleting `[i, j)` gives a shorter solving plan. -/
theorem exists_shorter_of_agree_of_unwritten {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) {i j : ℕ} (hij : i < j) (hj : j ≤ π.length)
    (hreads : ∀ z, (∃ a ∈ π.drop j, a.pre.var = z) →
      run T.init (π.take i) z = run T.init (π.take j) z)
    (hgoal : ∀ l ∈ T.goal, (∀ a ∈ π.drop j, a.eff.var ≠ l.var) →
      run T.init (π.take i) l.var = run T.init (π.take j) l.var) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length < π.length := by
  have hvalI : T.Valid T.init (π.take i) :=
    ((Bounds.valid_append T T.init (π.take i) (π.drop i)).1
      (by rw [List.take_append_drop]; exact hπ.1)).1
  have hvalJ : T.Valid (run T.init (π.take j)) (π.drop j) :=
    ((Bounds.valid_append T T.init (π.take j) (π.drop j)).1
      (by rw [List.take_append_drop]; exact hπ.1)).2
  have hvalI' : T.Valid (run T.init (π.take i)) (π.drop j) :=
    M2Last.valid_of_agree_on_reads (π.drop j) hreads hvalJ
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
        M2Last.run_apply_eq_of_writes _ _ _ _ hw
      rw [h1, hJJ]
    · have h1 : run (run T.init (π.take i)) (π.drop j) l.var
          = run T.init (π.take i) l.var :=
        M2Last.run_apply_of_not_writes _ _ _ (fun a ha he => hw ⟨a, ha, he⟩)
      have h2 : run (run T.init (π.take j)) (π.drop j) l.var
          = run T.init (π.take j) l.var :=
        M2Last.run_apply_of_not_writes _ _ _ (fun a ha he => hw ⟨a, ha, he⟩)
      rw [h2] at hJJ
      rw [h1, hgoal l hl (fun a ha he => hw ⟨a, ha, he⟩)]
      exact hJJ
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

/-- **Consistency.**  The tree's `M2Last.exists_shorter_of_agree` is the special case in which all
goal variables are required to agree. -/
theorem exists_shorter_of_agree_recovered {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) {i j : ℕ} (hij : i < j) (hj : j ≤ π.length)
    (hreads : ∀ z, (∃ a ∈ π.drop j, a.pre.var = z) →
      run T.init (π.take i) z = run T.init (π.take j) z)
    (hgoal : ∀ l ∈ T.goal, run T.init (π.take i) l.var = run T.init (π.take j) l.var) :
    ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length < π.length :=
  exists_shorter_of_agree_of_unwritten hπ hij hj hreads (fun l hl _ => hgoal l hl)

/-! ## 2  The sharpened prefix-separation statement for shortest plans -/

/-- **SEPARATOR LEMMA (sharpened prefix injectivity).**  In a shortest plan, for every pair
`i < j ≤ |π|` of prefix positions the states `run (take i)` and `run (take j)` differ at some
variable `z`, and `z` can be taken to be either a variable read in the suffix `π.drop j` or a goal
variable that the suffix never writes. -/
theorem exists_separator_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) {i j : ℕ} (hij : i < j)
    (hj : j ≤ π.length) :
    ∃ z : Fin n,
      ((∃ a ∈ π.drop j, a.pre.var = z) ∨
        (∃ l ∈ T.goal, l.var = z ∧ ∀ a ∈ π.drop j, a.eff.var ≠ z)) ∧
        run T.init (π.take i) z ≠ run T.init (π.take j) z := by
  by_contra hcon
  have hreads : ∀ z, (∃ a ∈ π.drop j, a.pre.var = z) →
      run T.init (π.take i) z = run T.init (π.take j) z := by
    intro z hz
    by_contra hne
    exact hcon ⟨z, Or.inl hz, hne⟩
  have hgoal : ∀ l ∈ T.goal, (∀ a ∈ π.drop j, a.eff.var ≠ l.var) →
      run T.init (π.take i) l.var = run T.init (π.take j) l.var := by
    intro l hl hw
    by_contra hne
    exact hcon ⟨l.var, Or.inr ⟨l, hl, rfl, hw⟩, hne⟩
  obtain ⟨σ, hσ, hσlen⟩ := exists_shorter_of_agree_of_unwritten hsol hij hj hreads hgoal
  have h := minLen_le hσ
  omega

/-- **The projection form of the separator lemma.**  If two prefix states of a shortest plan agree
on every variable except `v`, then either the suffix from the later position READS `v`, or `v` is a
goal variable the suffix never writes. -/
theorem proj_pair_needs_read_or_goal {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) {i j : ℕ} (hij : i < j)
    (hj : j ≤ π.length) {v : Fin n}
    (hag : ∀ z : Fin n, z ≠ v →
      run T.init (π.take i) z = run T.init (π.take j) z) :
    (∃ a ∈ π.drop j, a.pre.var = v) ∨
      (∃ l ∈ T.goal, l.var = v ∧ ∀ a ∈ π.drop j, a.eff.var ≠ v) := by
  obtain ⟨z, hzsep, hzne⟩ := exists_separator_of_shortest hsol hlen hij hj
  by_cases hzv : z = v
  · subst hzv
    exact hzsep
  · exact absurd (hag z hzv) hzne

/-- **A variable that the plan never reads and the goal does not mention is never written.**
Derived here from the sharpened splicing lemma, i.e. from geodesy alone. -/
theorem not_written_of_not_read {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) {v : Fin n}
    (hread : ∀ a ∈ π, a.pre.var ≠ v)
    (hgoal : ∀ l ∈ T.goal, l.var ≠ v) :
    ∀ a ∈ π, a.eff.var ≠ v := by
  intro a ha hav
  obtain ⟨k, hk, hkval⟩ := List.getElem_of_mem ha
  have hstep : run T.init (π.take (k + 1)) = step (run T.init (π.take k)) π[k] :=
    M2Last.run_take_succ T.init π hk
  have hagree : ∀ z : Fin n, z ≠ v →
      run T.init (π.take k) z = run T.init (π.take (k + 1)) z := by
    intro z hz
    rw [hstep]
    exact (State.set_other (s := run T.init (π.take k)) (l := π[k].eff) (v := z)
      (fun h => hz (by rw [h, hkval]; exact hav))).symm
  have hsep := proj_pair_needs_read_or_goal hsol hlen (Nat.lt_succ_self k) (by omega) (v := v) hagree
  rcases hsep with ⟨b, hb, hbp⟩ | ⟨l, hl, hlv, -⟩
  · exact hread b (List.mem_of_mem_drop hb) hbp
  · exact hgoal l hl hlv

/-- **The counting-route corollary.**  Two prefix states of a shortest plan that agree on every
variable except `v`, with a `v`-write still to come at or after `j`, force a READ of `v` in the
suffix from `j`.  (The tree's splicing lemma cannot reach this case: it asks for agreement on the
goal variables, and `v` itself is a goal variable here.) -/
theorem exists_read_after_of_proj_agree {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) {i j : ℕ} (hij : i < j)
    (hj : j ≤ π.length) {v : Fin n}
    (hag : ∀ z : Fin n, z ≠ v →
      run T.init (π.take i) z = run T.init (π.take j) z)
    (hw : ∃ a ∈ π.drop j, a.eff.var = v) :
    ∃ a ∈ π.drop j, a.pre.var = v := by
  rcases proj_pair_needs_read_or_goal hsol hlen hij hj (v := v) hag with h | ⟨l, hl, hlv, hno⟩
  · exact h
  · obtain ⟨a, ha, haw⟩ := hw
    exact absurd haw (hno a ha)

/-- **`M2Last.write_justified`, sharpened at goal variables.**  In a shortest plan, if step `p`
writes `v` and some LATER step also writes `v`, then some step after `p` READS `v`.  The tree's
version must allow the exception "`v` is a goal variable"; here a later write of `v` kills the
exception, because the later write would overwrite the goal value anyway. -/
theorem write_read_after_of_later_write {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) {p : ℕ} (hp : p < π.length) {v : Fin n}
    (heff : π[p].eff.var = v) (hmore : ∃ a ∈ π.drop (p + 1), a.eff.var = v) :
    ∃ a ∈ π.drop (p + 1), a.pre.var = v := by
  have hstep : run T.init (π.take (p + 1)) = step (run T.init (π.take p)) π[p] :=
    M2Last.run_take_succ T.init π hp
  have hagree : ∀ z : Fin n, z ≠ v →
      run T.init (π.take p) z = run T.init (π.take (p + 1)) z := by
    intro z hz
    rw [hstep]
    exact (State.set_other (s := run T.init (π.take p)) (l := π[p].eff) (v := z)
      (fun h => hz (by rw [h]; exact heff))).symm
  exact exists_read_after_of_proj_agree hsol hlen (Nat.lt_succ_self p) (by omega) hagree hmore

#print axioms Strips11.M3Splice.exists_shorter_of_agree_of_unwritten
#print axioms Strips11.M3Splice.exists_shorter_of_agree_recovered
#print axioms Strips11.M3Splice.exists_separator_of_shortest
#print axioms Strips11.M3Splice.proj_pair_needs_read_or_goal
#print axioms Strips11.M3Splice.not_written_of_not_read
#print axioms Strips11.M3Splice.exists_read_after_of_proj_agree
#print axioms Strips11.M3Splice.write_read_after_of_later_write

end M3Splice
end Strips11
