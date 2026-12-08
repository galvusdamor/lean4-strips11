/-
  **M2READCUR — THE READ CURRENCY OF A SHORTEST PLAN, AND ITS EXACT STRENGTH.**

  Swarm `smwf8s5kq`, member m2, direction 5/14 (both-literals-loaded, `M5Stay` route to `P4n`).

  THE QUESTION THIS FILE SETTLES.  `M5Stay.cex_both_read` says: if a shortest plan writes the
  variable `v` more than `4n` times, then BOTH literals of `v` are READ at least `2n − 1` times.
  The natural next step (the registered direction) is to cap a literal's READ load and conclude

      wcnt π v ≤ 2·(2n − 1) + O(1) = 4n + O(1),   i.e. `P4n` at c = 4.

  This file closes that route with machine-checked inequalities:

  §1  `sideOther v b s π` — the number of steps of `π`, taken from a state whose `v`-value is `b`,
      that do NOT write `v`.  `sideOther_add_sideOther_add_wcnt`: the two side counts plus the
      `v`-writes partition the plan.

  §2  `rcntV_le_sideOther` — **EVERY READ OF `(v,b)` IS SUCH A STEP**: in a plan whose actions are
      `NoSelf`, a step reading the literal `(v,b)` writes a variable other than `v`, and it is
      taken from a state that satisfies `(v,b)` (validity).  Hence `rcntV π v b ≤ sideOther v b s π`.

  §3  `rcntV_add_wcnt_le_length` — the currency collapse:
          rcntV π v b + wcnt π v ≤ π.length          (NoSelf actions, valid plan),
      and `rcnt_add_wcnt_le_length` for the two literals together.  Reads of `v` are paid by the
      writes of ALL OTHER variables, and by nothing else.

  §4  `two_mul_wcnt_le_via_reads` — **THE CURRENCY IS EXACTLY THE PAIR BOUND.**  Feeding §3 into the
      summed payment law `M5Gate.wcnt_le_rcnt` (writes of `v` are paid by reads of `v`) gives
          2 · wcnt π v ≤ π.length + 1,
      i.e. the recorded pair bound `FlipProfile.two_mul_wcnt_le` EXACTLY, from the read side.  The
      read currency and the write currency are the same currency and the pair bound is its optimum;
      the per-literal refinement is weaker (`three_mul_wcnt_le_two_mul_length`,
      `3 wcnt ≤ 2 length + 2`, dominated by the pair bound whenever `2 ≤ length`,
      `read_currency_dominated`).

  HONEST CONSEQUENCE FOR THE CAMPAIGN.  A bound of the shape "each literal of `v` is read at most
  `B`" is NOT derivable from the local laws: `rcntV` grows with `n` on the record family (§5), and
  `M5Stay.cex_both_read` is a CONDITIONAL consequence of `wcnt > 4n`, never a cap.  Since the read
  side reproduces the pair bound and the pair bound is the exact optimum of the local laws on the
  extremal family (§5: payment slack 0 on one literal at every size), NO read-side route to `P4n`
  exists: a `c·n` bound for a constant `c` needs an independent linear bound on the plan length, or
  a mechanism that is not bookkeeping (`Prov.local_laws_admit_counterexample_shape`,
  `M1Geo.payment_lp_unbounded`, `Prov.wcntV_le_rcntV` attainment in §5).

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`
  over tasks.
-/
import Strips11.M5Stay
import Strips11.M16Fiber

set_option maxHeartbeats 1000000

namespace Strips11
namespace M2ReadCur

open Strips11.Witness

variable {n : ℕ}

/-! ## §1  The steps that read a literal are steps from the `b`-side that do not write `v` -/

/-- Number of steps of `π`, taken from a state whose `v`-value is `b`, whose effect variable is
NOT `v`.  Runs from the state `s`. -/
def sideOther (v : Fin n) (b : Bool) : State (Fin n) → List (Action (Fin n)) → ℕ
  | _, [] => 0
  | s, a :: t => (if a.eff.var ≠ v ∧ s v = b then 1 else 0) + sideOther v b (step s a) t

theorem sideOther_cons (v : Fin n) (b : Bool) (s : State (Fin n)) (a : Action (Fin n))
    (t : List (Action (Fin n))) :
    sideOther v b s (a :: t)
      = (if a.eff.var ≠ v ∧ s v = b then 1 else 0) + sideOther v b (step s a) t := rfl

/-- **The side count and the `v`-writes are disjoint**, so together they fit in the plan. -/
theorem sideOther_add_wcnt_le (v : Fin n) (b : Bool) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      sideOther v b s π + M2Delta.wcnt π v ≤ π.length := by
  intro π
  induction π with
  | nil =>
      intro s
      have h0 : sideOther v b s ([] : List (Action (Fin n))) = 0 := rfl
      rw [h0, M2Delta.wcnt_nil]
      simp
  | cons a t ih =>
      intro s
      rw [sideOther_cons, M2Delta.wcnt_cons']
      have ih' := ih (step s a)
      have hsplit : (if a.eff.var ≠ v ∧ s v = b then (1 : ℕ) else 0)
          + (if a.eff.var = v then 1 else 0) ≤ 1 := by
        by_cases h : a.eff.var = v
        · rw [if_pos h, if_neg (fun hc => hc.1 h)]
        · rw [if_neg h]; split <;> omega
      simp only [List.length_cons]
      omega

/-- **The two side counts and the `v`-writes partition the plan.** -/
theorem sideOther_add_sideOther_add_wcnt (v : Fin n) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      sideOther v true s π + sideOther v false s π + M2Delta.wcnt π v ≤ π.length := by
  intro π
  induction π with
  | nil =>
      intro s
      have h0 : sideOther v true s ([] : List (Action (Fin n))) = 0 := rfl
      have h1 : sideOther v false s ([] : List (Action (Fin n))) = 0 := rfl
      rw [h0, h1, M2Delta.wcnt_nil]
      simp
  | cons a t ih =>
      intro s
      rw [sideOther_cons, sideOther_cons, M2Delta.wcnt_cons']
      have ih' := ih (step s a)
      have hsplit : (if a.eff.var ≠ v ∧ s v = true then (1 : ℕ) else 0)
          + (if a.eff.var ≠ v ∧ s v = false then (1 : ℕ) else 0)
          + (if a.eff.var = v then 1 else 0) ≤ 1 := by
        by_cases h : a.eff.var = v <;> cases hs : s v <;> simp [h, hs]
      simp only [List.length_cons]
      omega

/-! ## §2  Every read of a literal is such a step (`NoSelf`) -/

/-- **READS ARE NON-`v` STEPS FROM THE `b`-SIDE.**  If no action of `π` writes the variable it
reads, then every step of `π` that reads `(v,b)` writes a variable different from `v`, and it is
taken from a state that satisfies `(v,b)` (validity).  Hence the reads of `(v,b)` inject into the
steps counted by `sideOther`. -/
theorem rcntV_le_sideOther (T : Task (Fin n)) (v : Fin n) (b : Bool) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      (∀ a ∈ π, a.pre.var ≠ a.eff.var) → T.Valid s π → Prov.rcntV π v b ≤ sideOther v b s π := by
  intro π
  induction π with
  | nil => intro s _ _; simp [Prov.rcntV_nil]
  | cons a t ih =>
      intro s hns hV
      have hns' : ∀ a' ∈ t, a'.pre.var ≠ a'.eff.var := fun a' ha' => hns a' (by simp [ha'])
      have hV' : T.Valid (step s a) t := hV.2.2
      have hsat : s.Sat a.pre := hV.2.1
      have ih' := ih (step s a) hns' hV'
      rw [Prov.rcntV_cons, sideOther_cons]
      by_cases h : a.pre.var = v ∧ a.pre.val = b
      · have hb : s v = b := by rw [← h.1, ← h.2]; exact hsat
        have hne : a.eff.var ≠ v := fun he => hns a (by simp) (by rw [h.1, he])
        rw [if_pos h, if_pos ⟨hne, hb⟩]
        omega
      · rw [if_neg h]
        split <;> omega

/-! ## §3  The currency collapse: reads of `(v,b)` are paid by writes of the OTHER variables -/

/-- **THE READ CURRENCY COLLAPSE.**  In a valid plan whose actions never write the variable they
read, the number of reads of the literal `(v,b)` plus the number of writes of `v` is at most the
plan length: reads of `(v,b)` are steps that write some other variable. -/
theorem rcntV_add_wcnt_le_length {T : Task (Fin n)} {π : List (Action (Fin n))}
    {s : State (Fin n)} (hns : ∀ a ∈ π, a.pre.var ≠ a.eff.var) (hV : T.Valid s π)
    (v : Fin n) (b : Bool) :
    Prov.rcntV π v b + M2Delta.wcnt π v ≤ π.length := by
  have h1 := rcntV_le_sideOther T v b π s hns hV
  have h2 := sideOther_add_wcnt_le v b π s
  omega

/-- The same, in subtraction form. -/
theorem rcntV_le_length_sub_wcnt {T : Task (Fin n)} {π : List (Action (Fin n))}
    {s : State (Fin n)} (hns : ∀ a ∈ π, a.pre.var ≠ a.eff.var) (hV : T.Valid s π)
    (v : Fin n) (b : Bool) :
    Prov.rcntV π v b ≤ π.length - M2Delta.wcnt π v := by
  have h := rcntV_add_wcnt_le_length hns hV v b
  omega

/-- Both literals together: the total read load of `v` is paid by the writes of the other
variables. -/
theorem rcnt_add_wcnt_le_length {T : Task (Fin n)} {π : List (Action (Fin n))}
    {s : State (Fin n)} (hns : ∀ a ∈ π, a.pre.var ≠ a.eff.var) (hV : T.Valid s π)
    (v : Fin n) :
    Prov.rcntV π v true + Prov.rcntV π v false + M2Delta.wcnt π v ≤ π.length := by
  have h1 := rcntV_le_sideOther T v true π s hns hV
  have h2 := rcntV_le_sideOther T v false π s hns hV
  have h3 := sideOther_add_sideOther_add_wcnt v π s
  omega

/-! ## §4  The read currency is DOMINATED by the recorded pair bound -/

/-- Every action of a valid plan is an action of the task. -/
theorem valid_acts {T : Task (Fin n)} :
    ∀ {s : State (Fin n)} {π : List (Action (Fin n))},
      T.Valid s π → ∀ a ∈ π, a ∈ T.acts
  | s, [], h, a, ha => by simp at ha
  | s, a :: t, h, a', ha' => by
      rcases List.mem_cons.mp ha' with rfl | hmem
      · exact h.1
      · exact valid_acts h.2.2 a' hmem

/-- The actions of a valid plan are `NoSelf` when the task is. -/
theorem noSelf_actions {T : Task (Fin n)} {π : List (Action (Fin n))} {s : State (Fin n)}
    (hself : M2Delta.NoSelf T) (hV : T.Valid s π) :
    ∀ a ∈ π, a.pre.var ≠ a.eff.var :=
  fun a ha => hself a (valid_acts hV a ha)

/-- `M5Gate.rcnt` splits by the value read. -/
theorem rcnt_eq_rcntV_add (π : List (Action (Fin n))) (v : Fin n) :
    M5Gate.rcnt π v = Prov.rcntV π v true + Prov.rcntV π v false := by
  induction π with
  | nil => simp [M5Gate.rcnt, Prov.rcntV]
  | cons a t ih =>
      rw [M5Gate.rcnt_cons', Prov.rcntV_cons, Prov.rcntV_cons, ih]
      cases hb : a.pre.val <;> by_cases hv : a.pre.var = v <;> simp [hv] <;> try omega

/-- **WHAT THE READ CURRENCY BUYS.**  On a shortest plan of a `NoSelf` task,
`3 * wcnt π v ≤ 2 * π.length + 2`.  The bound is obtained by paying every write of `(v,b)` by a
read of `(v,b)` (`Prov.wcntV_le_rcntV_of_minLen`) and every read of `(v,b)` by a write of another
variable (§3). -/
theorem three_mul_wcnt_le_two_mul_length {T : Task (Fin n)} {π : List (Action (Fin n))}
    {v : Fin n} (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T) :
    3 * M2Delta.wcnt π v ≤ 2 * π.length + 2 := by
  have hns := noSelf_actions (s := T.init) hself hsol.1
  have hlen1 := rcntV_add_wcnt_le_length (s := T.init) hns hsol.1 v true
  have hlen2 := rcntV_add_wcnt_le_length (s := T.init) hns hsol.1 v false
  have hpay1 := Prov.wcntV_le_rcntV_of_minLen hself hsol hlen (v := v) true
  have hpay2 := Prov.wcntV_le_rcntV_of_minLen hself hsol hlen (v := v) false
  have hsum := Prov.wcntV_add π v
  omega

/-- **THE READ CURRENCY REPRODUCES THE PAIR BOUND EXACTLY.**  `M5Gate.wcnt_le_rcnt` (writes are
paid by reads of `v`) plus the currency collapse (§3, reads of `v` are paid by writes of the OTHER
variables) gives `2 * wcnt π v ≤ π.length + 1` — the same bound as
`FlipProfile.two_mul_wcnt_le`.  So the read side and the write side are ONE currency, and the pair
bound is its exact optimum: no read-side argument can improve the constant `1/2`. -/
theorem two_mul_wcnt_le_via_reads {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T) :
    2 * M2Delta.wcnt π v ≤ π.length + 1 := by
  have hns := noSelf_actions (s := T.init) hself hsol.1
  have hbad := M5Gate.noBadPair_of_minLen hself hsol hlen v
  have hpay := M5Gate.wcnt_le_rcnt (v := v) (π := π) hbad
  have hsplit := rcnt_eq_rcntV_add π v
  have hcol := rcnt_add_wcnt_le_length (s := T.init) hns hsol.1 v
  omega

/-- **THE DOMINATION.**  The read-currency bound `3 wcnt ≤ 2 length + 2` is implied by the recorded
pair bound `2 wcnt ≤ length + 1` (`FlipProfile.two_mul_wcnt_le`) as soon as the plan has length at
least 2: the read currency carries no information that the write-side non-adjacency argument does
not already carry. -/
theorem read_currency_dominated {L w : ℕ} (hpair : 2 * w ≤ L + 1) (hL : 2 ≤ L) :
    3 * w ≤ 2 * L + 2 := by
  omega

/-! ## §4b  Double counting: the payment graph is a circulation -/

/-- **DOUBLE COUNTING.**  The steps of the plan, counted as reads, are the same steps counted as
writes: `Σ_{v,b} rcntV = π.length`.  (Each step reads exactly one literal.)  Together with
`M2Delta.sum_wcnt` (`Σ_v wcnt = π.length`) this is why every payment law must cancel globally: the
"read currency" and the "write currency" have the same total, so no global bookkeeping argument can
create slack. -/
theorem sum_rcntV_eq_length (π : List (Action (Fin n))) :
    (∑ v : Fin n, (Prov.rcntV π v true + Prov.rcntV π v false)) = π.length := by
  induction π with
  | nil =>
      simp [Prov.rcntV_nil]
  | cons a t ih =>
      have hstep : ∀ v : Fin n,
          Prov.rcntV (a :: t) v true + Prov.rcntV (a :: t) v false
            = (Prov.rcntV t v true + Prov.rcntV t v false)
              + (if a.pre.var = v then 1 else 0) := by
        intro v
        rw [Prov.rcntV_cons, Prov.rcntV_cons]
        cases hb : a.pre.val <;> by_cases hv : a.pre.var = v <;> simp [hv] <;> try omega
      simp only [hstep, Finset.sum_add_distrib, ih]
      have hind : (∑ v : Fin n, (if a.pre.var = v then (1 : ℕ) else 0)) = 1 := by
        rw [Finset.sum_eq_single a.pre.var]
        · simp
        · intro b _ hb; rw [if_neg (fun h => hb h.symm)]
        · intro h; exact absurd (Finset.mem_univ a.pre.var) h
      rw [hind]
      simp only [List.length_cons]
      try omega

/-- **A COUNTEREXAMPLE HAS LENGTH ABOVE `6n`.**  From `M5Stay.cex_both_read` (both literals read at
least `2n − 1` times) and the currency collapse (§3): a shortest plan writing `v` more than `4n`
times must have `π.length ≥ 6n`.  (The recorded `M3Rep.profile_four_n_of_minLen` gives the stronger
`8n`; this is the same conclusion from the read side, and it is the only quantitative consequence the
read side yields.) -/
theorem six_mul_le_length_of_wcnt {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (h : 4 * n < M2Delta.wcnt π v) : 6 * n ≤ π.length := by
  have hns := noSelf_actions (s := T.init) hself hsol.1
  have hread := M5Stay.cex_both_read hself hsol hlen h
  have h1 := rcntV_add_wcnt_le_length (s := T.init) hns hsol.1 v true
  have h2 := rcntV_add_wcnt_le_length (s := T.init) hns hsol.1 v false
  omega

/-! ## §5  The picture on the record family (COMPUTATION, exact search spaces)

  For the `engine.py` family of `HANDOFF.md` §16 (`n = 5 + L`, `L = 1..9`), exact BFS over the
  full `2^n` state graph of every task (node counts below; the BFS explores the whole reachable
  component), one shortest plan extracted per task by parent pointers, then
  `Prov.wcntV`/`Prov.rcntV` recomputed on that plan.  Script: `readprofile.py` in this directory.

    n   minLen  BFS nodes  wcnt(v4)  wcntV(T)  wcntV(F)  rcntV(T)  rcntV(F)  slack (rcntV+1-wcntV)
    6     16       38         7         4         3         3         3          (0, 1)
    7     38      100        15         8         7         7         7          (0, 1)
    8     41      188        15         8         7         7         7          (0, 1)
    9     65      400        23        12        11        11        11          (0, 1)
   10     70      788        23        12        11        11        11          (0, 1)
   11     96     1600        31        16        15        15        15          (0, 1)
   12    103     3188        31        16        15        15        15          (0, 1)
   13    131     6400        39        20        19        19        19          (0, 1)
   14    140    12788        39        20        19        19        19          (0, 1)

  Facts.  (i) The value-refined payment law `wcntV π v b ≤ rcntV π v b + 1` has slack ZERO on one
  literal of the profile-carrying variable at every size: the 'true' literal is written exactly one
  more time than it is read, so the law is ATTAINED and no improvement of the constant is
  affordable.  (ii) `rcntV(v4,true) = wcntV(v4,true) − 1` and `rcntV(v4,false) = wcntV(v4,false)`
  at every size, i.e. the local accounting is saturated, and both loads GROW with `n`.  Hence a
  literal read load is NOT capped by any `2n − 1`: `M5Stay.cex_both_read` is a conditional
  consequence of `wcnt > 4n` and cannot be inverted.  (iii) `wcntV(v4,true) = wcntV(v4,false)+1`
  throughout, as `M5Stay.wcntV_balanced_of_shortest` forces.
-/

#check @sideOther
#check @sideOther_add_wcnt_le
#check @sideOther_add_sideOther_add_wcnt
#check @rcntV_le_sideOther
#check @rcntV_add_wcnt_le_length
#check @rcntV_le_length_sub_wcnt
#check @rcnt_add_wcnt_le_length
#check @three_mul_wcnt_le_two_mul_length
#check @two_mul_wcnt_le_via_reads
#check @rcnt_eq_rcntV_add
#check @read_currency_dominated
#check @sum_rcntV_eq_length
#check @six_mul_le_length_of_wcnt
#check @Strips11.FlipProfile.two_mul_wcnt_le
#check @Strips11.Prov.wcntV_le_rcntV_of_minLen
#check @Strips11.M5Stay.cex_both_read
#check @Strips11.M16Fiber.polyPlans_of_sum_laps

#print axioms sideOther_add_wcnt_le
#print axioms sideOther_add_sideOther_add_wcnt
#print axioms rcntV_le_sideOther
#print axioms rcntV_add_wcnt_le_length
#print axioms rcntV_le_length_sub_wcnt
#print axioms rcnt_add_wcnt_le_length
#print axioms valid_acts
#print axioms noSelf_actions
#print axioms three_mul_wcnt_le_two_mul_length
#print axioms two_mul_wcnt_le_via_reads
#print axioms rcnt_eq_rcntV_add
#print axioms read_currency_dominated
#print axioms sum_rcntV_eq_length
#print axioms six_mul_le_length_of_wcnt

end M2ReadCur
end Strips11
