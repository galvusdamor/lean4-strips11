/-
  DIRECTION 6 (swarm `smw9w3cld`, member m5): **THE RANK CHARGE, MADE PRECISE — AND REFUTED.**

  Addendum 293 records the diagnosis that the record's rank machinery "charges per *re-feed of a
  guard*, i.e. `2^level`, not `2n`".  This file makes that diagnosis precise in the only form in
  which it has content, and then REFUTES it.  Nothing here is a bound on the class maximum `P4n`;
  it decides which proof route is available, which is what direction 6 asked.

  THE READING WITH CONTENT.  `M2Delta.wcnt_le_source` is the only per-position inequality the rank
  machinery has:

      SrcMap T g -> NoGate T -> NoSelf T -> Valid -> NoIdle ->  wcnt pi v <= wcnt pi (g v) + 1 .

  Its content is "every write of `v` but the first is PAID FOR by a write of a guard of `v`", i.e.
  by a re-feed of a source of `v`.  Iterated along the source map this is the charge the rank
  argument accumulates, and a binary source tree of height `k` collects `2^(k+1) - 1`
  (`binary_charge` below is the arithmetic content of the `2^level`).

  The hypothesis-free form of the same claim, for an arbitrary task with no source map, is

      RANK-STEP :  wcnt pi v  <=  1 + sum over the SOURCES u of v of wcnt pi u .

  **RANK-STEP IS FALSE** (`rankStep_false`), and it is false at `n = 4` with three actions, in a
  task that is `NoSelf` AND `NoGate`, whose shortest plan has length 3
  (`T4_minLen : minLen T4 = 3`, so the certificate is a genuine shortest plan and not merely a plan
  that happens to be long; computation in `NOTES.md` says it is moreover the unique one).  Every hypothesis of `wcnt_le_source` except the source map holds there,
  and the source map is the one thing `NoSelf` does not give: `T4`'s hot variable has two sources
  and neither of them is ever written.

  Moreover it fails on EVERY solving plan of `T4`, shortest or not: `T4_cold_all` (the sources are
  written in no plan) and `T4_every_plan_two` (a weighted potential `phiW4` gives `2 <= wcnt pi x2`
  for every solving `π`), hence `rankStep_false_every`.  So the failure is a property of the task,
  not of an unlucky choice of plan — the same standard `M3Eng7.T_writes_four_ge` is held to.

  WHAT IS TRUE, and it is the correction: the payment direction is REVERSED.  A flip of `v` is paid
  for by a READ of `v` (the record's `M5Gate.wcnt_le_rcnt`), hence by a write of a DEPENDENT of
  `v`, never of a source:

      wcnt_le_one_add_sum_dep :  wcnt pi v  <=  1 + sum over the DEPENDENTS w of v of wcnt pi w,

  with `NoSelf` and shortest-plan-ness the only hypotheses.  Iterating that one runs *up* the
  dependency graph, away from the free roots, so it cannot produce a bound in terms of the rank.
  Its sharp corollary `wcnt_le_one_of_no_dep`: **a variable that nothing reads is written at most
  once in a shortest plan.**

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`.
-/
import Strips11.GateFree
import Strips11.HamCriterion

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Strips11
namespace M5Refeed

open Strips11.M2Delta
open Strips11.M5Gate

variable {n : ℕ}

/-! ### §1  The source set and the dependent set of a variable -/

/-- The **sources** of `v`: the variables whose value some action writing `v` reads. `NoSelf`
makes `v` itself a non-member. -/
def srcSet (T : Task (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (T.acts.filter (fun a => a.eff.var = v)).image (fun a => a.pre.var)

/-- The **dependents** of `v`: the variables written by an action that reads `v`. -/
def depSet (T : Task (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (T.acts.filter (fun a => a.pre.var = v)).image (fun a => a.eff.var)

theorem mem_srcSet {T : Task (Fin n)} {v u : Fin n} :
    u ∈ srcSet T v ↔ ∃ a ∈ T.acts, a.eff.var = v ∧ a.pre.var = u := by
  constructor
  · intro h
    obtain ⟨a, ha, hpre⟩ := Finset.mem_image.1 h
    obtain ⟨haT, heff⟩ := Finset.mem_filter.1 ha
    exact ⟨a, haT, heff, hpre⟩
  · rintro ⟨a, haT, heff, hpre⟩
    exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨haT, heff⟩, hpre⟩

theorem mem_depSet {T : Task (Fin n)} {v w : Fin n} :
    w ∈ depSet T v ↔ ∃ a ∈ T.acts, a.pre.var = v ∧ a.eff.var = w := by
  constructor
  · intro h
    obtain ⟨a, ha, heff⟩ := Finset.mem_image.1 h
    obtain ⟨haT, hpre⟩ := Finset.mem_filter.1 ha
    exact ⟨a, haT, hpre, heff⟩
  · rintro ⟨a, haT, hpre, heff⟩
    exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨haT, hpre⟩, heff⟩

/-- The effect variable of an action is a dependent of its precondition variable. -/
theorem eff_mem_depSet {T : Task (Fin n)} {a : Action (Fin n)} (ha : a ∈ T.acts) :
    a.eff.var ∈ depSet T a.pre.var :=
  mem_depSet.2 ⟨a, ha, rfl, rfl⟩

/-- A self-read-free task never has a variable among its own sources. -/
theorem not_mem_srcSet_self {T : Task (Fin n)} {v : Fin n} (h : NoSelf T) :
    v ∉ srcSet T v := by
  intro hv
  obtain ⟨a, haT, heff, hpre⟩ := mem_srcSet.1 hv
  exact h a haT (by rw [hpre, heff])

/-! ### §2  Writes are paid for by READS, hence by writes of DEPENDENTS -/

/-- **The fibre count, with no source map.**  Every read of `v` is a step writing a dependent of
`v`, so the reads of `v` are covered by the writes of `depSet T v`. -/
theorem rcnt_le_sum_wcnt_dep {T : Task (Fin n)} {v : Fin n} :
    ∀ (π : List (Action (Fin n))), (∀ a ∈ π, a ∈ T.acts) →
      rcnt π v ≤ ∑ w ∈ depSet T v, wcnt π w
  | [], _ => by simp [M5Gate.rcnt, M2Delta.wcnt]
  | a :: t, hmem => by
      have haT : a ∈ T.acts := hmem a (List.mem_cons_self ..)
      have ht : ∀ b ∈ t, b ∈ T.acts := fun b hb => hmem b (List.mem_cons_of_mem _ hb)
      have ih := rcnt_le_sum_wcnt_dep (T := T) (v := v) t ht
      have hsum : ∑ w ∈ depSet T v, wcnt (a :: t) w
          = (∑ w ∈ depSet T v, wcnt t w) + (if a.eff.var ∈ depSet T v then 1 else 0) := by
        calc ∑ w ∈ depSet T v, wcnt (a :: t) w
            = ∑ w ∈ depSet T v, ((if a.eff.var = w then 1 else 0) + wcnt t w) :=
              Finset.sum_congr rfl (fun w _ => M5Gate.wcnt_cons'' a t w)
          _ = (∑ w ∈ depSet T v, (if a.eff.var = w then 1 else 0))
                + (∑ w ∈ depSet T v, wcnt t w) := Finset.sum_add_distrib
          _ = (if a.eff.var ∈ depSet T v then 1 else 0) + (∑ w ∈ depSet T v, wcnt t w) := by
              rw [Finset.sum_ite_eq]
          _ = (∑ w ∈ depSet T v, wcnt t w) + (if a.eff.var ∈ depSet T v then 1 else 0) := by
              ring
      rw [hsum, M5Gate.rcnt_cons']
      by_cases hpre : a.pre.var = v
      · have hmem' : a.eff.var ∈ depSet T v := by
          rw [← hpre]; exact eff_mem_depSet haT
        rw [if_pos hpre, if_pos hmem']
        omega
      · rw [if_neg hpre]
        omega

/-- **THE FLIP-CONSERVATION LAW.**  In a shortest plan of a self-read-free task, every write of
`v` except the first is paid for by a write of a DEPENDENT of `v`.  Source maps, gate pairs and
rank functions are not needed; the payment direction is the one that is always available. -/
theorem wcnt_le_one_add_sum_dep {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : NoSelf T) (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    wcnt π v ≤ 1 + ∑ w ∈ depSet T v, wcnt π w := by
  have hnb : ¬ BadPair v π := M5Gate.noBadPair_of_minLen hself hsol hlen v
  have h1 : wcnt π v ≤ rcnt π v + 1 := M5Gate.wcnt_le_rcnt hnb
  have h2 : rcnt π v ≤ ∑ w ∈ depSet T v, wcnt π w :=
    rcnt_le_sum_wcnt_dep π (fun a ha => M5Gate.mem_acts_of_valid hsol.1 a ha)
  omega

/-- **A variable nothing reads is written at most once.**  The sharp case of the conservation law,
and the mirror image of the false claim `wcnt v <= 1 + sum over the SOURCES`. -/
theorem wcnt_le_one_of_no_dep {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : NoSelf T) (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (h : depSet T v = ∅) : wcnt π v ≤ 1 := by
  have h1 := wcnt_le_one_add_sum_dep (n := n) hself hsol hlen (v := v)
  rw [h, Finset.sum_empty] at h1
  omega

/-! ### §2b  The exact slack of the source-paid claim

The source-paid law fails, and it fails by exactly one term: the steps that write a variable which
is neither `v` nor a source of `v`.  Reads of `v` are the only currency (`M5Gate.wcnt_le_rcnt`), and
each read of `v` writes either a source of `v` or such an outside variable. -/

/-- **The exact slack.**  For a shortest plan of a self-read-free task,
`wcnt v <= 1 + (writes of the sources of v) + (writes of variables outside srcSet v u {v})`.
So the source-paid law `rankStep` is exactly the assertion that the third term vanishes — and on a
task with three written variables it cannot (`T4` attains the inequality with equality). -/
theorem rcnt_le_sum_srcSet_add_other {T : Task (Fin n)} {v : Fin n} (hself : NoSelf T) :
    ∀ (π : List (Action (Fin n))), (∀ a ∈ π, a ∈ T.acts) →
      rcnt π v ≤ (∑ u ∈ srcSet T v, wcnt π u)
        + (π.filter (fun a => a.eff.var ∉ srcSet T v ∧ a.eff.var ≠ v)).length
  | [], _ => by simp [M5Gate.rcnt, M2Delta.wcnt]
  | a :: t, hmem => by
      classical
      have haT : a ∈ T.acts := hmem a (List.mem_cons_self ..)
      have ht : ∀ b ∈ t, b ∈ T.acts := fun b hb => hmem b (List.mem_cons_of_mem _ hb)
      have ih := rcnt_le_sum_srcSet_add_other (T := T) (v := v) hself t ht
      have hS : ∑ u ∈ srcSet T v, wcnt (a :: t) u
          = (∑ u ∈ srcSet T v, wcnt t u) + (if a.eff.var ∈ srcSet T v then 1 else 0) := by
        calc ∑ u ∈ srcSet T v, wcnt (a :: t) u
            = ∑ u ∈ srcSet T v, ((if a.eff.var = u then 1 else 0) + wcnt t u) :=
              Finset.sum_congr rfl (fun u _ => M5Gate.wcnt_cons'' a t u)
          _ = (∑ u ∈ srcSet T v, (if a.eff.var = u then 1 else 0))
                + (∑ u ∈ srcSet T v, wcnt t u) := Finset.sum_add_distrib
          _ = (if a.eff.var ∈ srcSet T v then 1 else 0) + (∑ u ∈ srcSet T v, wcnt t u) := by
              rw [Finset.sum_ite_eq]
          _ = (∑ u ∈ srcSet T v, wcnt t u) + (if a.eff.var ∈ srcSet T v then 1 else 0) := by
              ring
      have hO : (List.filter (fun a => a.eff.var ∉ srcSet T v ∧ a.eff.var ≠ v) (a :: t)).length
          = (List.filter (fun a => a.eff.var ∉ srcSet T v ∧ a.eff.var ≠ v) t).length
            + (if (a.eff.var ∉ srcSet T v ∧ a.eff.var ≠ v) then 1 else 0) := by
        rw [List.filter_cons]
        split
        · rename_i h
          rw [if_pos (of_decide_eq_true h)]; simp
        · rename_i h
          rw [if_neg (fun hc => h (decide_eq_true hc))]; simp
      rw [hS, hO, M5Gate.rcnt_cons']
      by_cases hp : a.pre.var = v
      · have hne : a.eff.var ≠ v := by rw [← hp]; exact fun h => hself a haT h.symm
        rw [if_pos hp]
        by_cases hS' : a.eff.var ∈ srcSet T v
        · rw [if_pos hS']
          omega
        · rw [if_neg hS', if_pos (show a.eff.var ∉ srcSet T v ∧ a.eff.var ≠ v from ⟨hS', hne⟩)]
          omega
      · rw [if_neg hp]
        omega

/-- **The exact slack, in write-count form.** -/
theorem wcnt_le_srcSet_add_other {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : NoSelf T) (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    wcnt π v ≤ 1 + (∑ u ∈ srcSet T v, wcnt π u)
      + (π.filter (fun a => a.eff.var ∉ srcSet T v ∧ a.eff.var ≠ v)).length := by
  have hnb : ¬ BadPair v π := M5Gate.noBadPair_of_minLen hself hsol hlen v
  have h1 : wcnt π v ≤ rcnt π v + 1 := M5Gate.wcnt_le_rcnt hnb
  have h2 := rcnt_le_sum_srcSet_add_other (T := T) (v := v) hself π
    (fun a ha => M5Gate.mem_acts_of_valid hsol.1 a ha)
  omega

/-- **In the record's own class a cold source gives ONE write.**  With one source per position and
no gate pair — the hypotheses of `M2Delta.wcnt_le_source` — a position whose source is never written
is written at most once.  So the slack in `rankStep_false` is produced by exactly the two freedoms
that `NoSelf` does not remove: a second source variable, and a gate pair.  (`T4` has both.) -/
theorem wcnt_le_one_of_source_cold {T : Task (Fin n)} {g : Fin n → Fin n}
    (hsrc : SrcMap T g) (hgate : NoGate T) (hself : NoSelf T)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hv : T.Valid s π) (hid : NoIdle s π)
    {v : Fin n} (hcold : wcnt π (g v) = 0) : wcnt π v ≤ 1 := by
  have h := M2Delta.wcnt_le_source hsrc hgate hself hv hid v
  omega

/-! ### §3  The arithmetic content of the "`2 ^ level`" charge

The rank charge is `2^level` because the recursion `M v = 1 + sum over the sources of v of M u`
doubles at every level: a complete binary source tree of height `k` has `2^(k+1) - 1` nodes, and
every one of them is a re-feed that the charge has to pay for.  This is the implicit charge of
every argument that pays for a write out of its SOURCES; `rankStep_false` below says the recursion
itself is invalid, so the charge is not merely loose, it is unearned. -/

/-- The node count of a complete binary tree of height `k`: the geometric charge. -/
theorem binary_charge : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 ^ (k + 1) - 1
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, binary_charge k]
      have h2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [pow_succ]; ring
      have hpos : 0 < 2 ^ (k + 1) := by positivity
      omega

/-! ### §4  THE COUNTEREXAMPLE: the source-paid law fails at `n = 4` -/

local instance : Fintype (Action (Fin 4)) :=
  Fintype.ofEquiv (Lit (Fin 4) × Lit (Fin 4))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The three actions.  Variables `0` and `1` are frozen guards, `2` is the hot variable, `3` is its
only reader.  The two writes of `2` read DIFFERENT guards, so `SrcMap` fails, and neither guard is
ever written. -/
def actL4 : List (Action (Fin 4)) := [
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩]

/-- `x2 = 0`, `x3 = 1`. -/
def goal4 : Finset (Lit (Fin 4)) := {⟨2, false⟩, ⟨3, true⟩}

/-- Start: the two guards true, the hot variable and its reader false. -/
def init4 : State (Fin 4) := fun i => decide ((i : ℕ) < 2)

def T4 : Task (Fin 4) :=
  { init := init4, goal := goal4, acts := actL4.toFinset }

/-- The certified shortest plan: `v := 1`, `y := 1`, `v := 0`. -/
def plan4 : List (Action (Fin 4)) := [
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩]

theorem plan4_length : plan4.length = 3 := rfl
theorem plan4_valid : T4.Valid T4.init plan4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> decide

theorem plan4_goal : ∀ l ∈ T4.goal, (run T4.init plan4).Sat l := by decide

theorem plan4_solves : T4.Solves plan4 := ⟨plan4_valid, plan4_goal⟩

/-- Encoding of a state as a number, for the potential table. -/
def encv4 (s : State (Fin 4)) : ℕ :=
  (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0) + (if s 3 then 8 else 0)

/-- The distance-to-goal potential (`3` on the states that cannot reach the goal). -/
def psi4 (s : State (Fin 4)) : ℕ :=
  match encv4 s with
  | 6 => 2
  | 7 => 2
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 14 => 1
  | 15 => 1
  | _ => 3

theorem psi4_init : psi4 T4.init = 3 := by decide

theorem psi4_goal : ∀ s : State (Fin 4), (∀ l ∈ T4.goal, s.Sat l) → psi4 s = 0 := by decide

theorem psi4_step : ∀ (s : State (Fin 4)) (a : Action (Fin 4)), a ∈ T4.acts → s.Sat a.pre →
    psi4 s ≤ 1 + psi4 (step s a) := by decide

theorem T4_solvable : T4.Solvable := ⟨plan4, plan4_solves⟩

theorem T4_minLen_ge : 3 ≤ Witness.minLen T4 := by
  have h := HamCrit.minLen_ge_of_potential T4 psi4 psi4_goal psi4_step T4_solvable
  rwa [psi4_init] at h

theorem T4_minLen_le : Witness.minLen T4 ≤ 3 := by
  have h := Witness.minLen_le (T := T4) plan4_solves
  rwa [plan4_length] at h

/-- **The task has `minLen = 3`**, so `plan4` is a genuine shortest plan. -/
theorem T4_minLen : Witness.minLen T4 = 3 := le_antisymm T4_minLen_le T4_minLen_ge

theorem T4_noSelf : NoSelf T4 := by unfold NoSelf; decide
theorem T4_noGate : NoGate T4 := by unfold NoGate; decide

theorem T4_wcnt : wcnt plan4 ⟨2, by decide⟩ = 2 := by decide

theorem T4_src : srcSet T4 ⟨2, by decide⟩ = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide

theorem T4_src_cold : ∀ u ∈ srcSet T4 ⟨2, by decide⟩, wcnt plan4 u = 0 := by decide

/-- **THE RANK STEP IS FALSE.**  A self-read-free, gate-free task at `n = 4` with a certified
shortest plan writes variable `2` twice while neither of its two sources is written at all:
`2 > 1 + 0`.  So no argument that pays for a write of `v` out of a write of a SOURCE of `v` can be
run on the class `NoSelf`. -/
theorem rankStep_false :
    ∃ (T : Task (Fin 4)) (π : List (Action (Fin 4))) (v : Fin 4),
      NoSelf T ∧ NoGate T ∧ T.Solves π ∧ π.length = Witness.minLen T ∧
        1 + ∑ u ∈ srcSet T v, wcnt π u < wcnt π v := by
  refine ⟨T4, plan4, ⟨2, by decide⟩, T4_noSelf, T4_noGate, plan4_solves, ?_, ?_⟩
  · rw [plan4_length, T4_minLen]
  · rw [T4_src]
    decide

/-- The claim as a universally quantified statement, refuted. -/
theorem rankStep_not_a_theorem :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) (v : Fin n),
        NoSelf T → T.Solves π → π.length = Witness.minLen T →
          wcnt π v ≤ 1 + ∑ u ∈ srcSet T v, wcnt π u) := by
  intro h
  obtain ⟨T, π, v, hself, _, hsol, hlen, hlt⟩ := rankStep_false
  exact absurd (h 4 T π v hself hsol hlen) (by omega)

/-- **The slack term is not removable.**  On `T4` the exact-slack inequality is an equality:
`2 = 1 + 0 + 1`.  So the third term is exactly what the source-paid claim would have to kill, and
killing it is not a matter of a better proof. -/
theorem T4_slack_tight :
    wcnt plan4 ⟨2, by decide⟩
      = 1 + (∑ u ∈ srcSet T4 ⟨2, by decide⟩, wcnt plan4 u)
        + (plan4.filter (fun a => a.eff.var ∉ srcSet T4 ⟨2, by decide⟩
            ∧ a.eff.var ≠ ⟨2, by decide⟩)).length := by
  decide

/-- **The dependents of the hot variable in `T4` pay for both of its writes**: the conservation law
is what the example satisfies, and it is tight there too. -/
theorem T4_dep_tight :
    wcnt plan4 ⟨2, by decide⟩ ≤ 1 + ∑ w ∈ depSet T4 ⟨2, by decide⟩, wcnt plan4 w :=
  wcnt_le_one_add_sum_dep (T := T4) T4_noSelf plan4_solves
    (by rw [plan4_length, T4_minLen]) (v := ⟨2, by decide⟩)

/-! ### §5  The counterexample in the strongest form: EVERY solving plan

`rankStep_false` exhibits one shortest plan.  The failure is not a choice of plan: `T4` writes the
two sources of `x2` in NO plan at all, and every solving plan writes `x2` at least twice.  The
second half is a *weighted* potential (`phiW4` counts the writes of `x2` that are still needed),
the analogue of the `rhoW` table that `M3Eng7.T_writes_four_ge` uses. -/

/-- **Weighted potential.**  If `φ` is `0` on goal states and drops by at most the indicator of "this
action writes `v`", then `φ` is a lower bound on the number of writes of `v` in EVERY solving plan. -/
theorem wcnt_ge_of_weighted_potential (T : Task (Fin n)) (φ : State (Fin n) → ℕ) (v : Fin n)
    (hgoal : ∀ x : State (Fin n), (∀ l ∈ T.goal, x.Sat l) → φ x = 0)
    (hstep : ∀ (x : State (Fin n)) (a : Action (Fin n)), a ∈ T.acts → x.Sat a.pre →
      φ x ≤ (if a.eff.var = v then 1 else 0) + φ (step x a)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → φ s ≤ wcnt π v := by
  intro s π
  induction π generalizing s with
  | nil =>
      intro _ hg
      have h0 : φ s = 0 := hgoal s hg
      rw [h0]
      simp [M2Delta.wcnt]
  | cons a t ih =>
      intro hv hg
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 := hstep s a ha hp
      have h2 := ih (step s a) ht hg
      rw [M2Delta.wcnt_cons']
      omega

/-- The writes of `x2` still needed, as a table over the `16` states (`99` = cannot reach the goal). -/
def phiW4 (s : State (Fin 4)) : ℕ :=
  match encv4 s with
  | 3 => 2
  | 6 => 1
  | 7 => 1
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 14 => 1
  | 15 => 1
  | _ => 99

theorem phiW4_init : phiW4 T4.init = 2 := by decide

theorem phiW4_goal : ∀ s : State (Fin 4), (∀ l ∈ T4.goal, s.Sat l) → phiW4 s = 0 := by decide

theorem phiW4_step : ∀ (s : State (Fin 4)) (a : Action (Fin 4)), a ∈ T4.acts → s.Sat a.pre →
    phiW4 s ≤ (if a.eff.var = (⟨2, by decide⟩ : Fin 4) then 1 else 0) + phiW4 (step s a) := by
  decide

/-- **EVERY solving plan of `T4` writes `x2` at least twice.** -/
theorem T4_every_plan_two :
    ∀ (π : List (Action (Fin 4))), T4.Solves π → 2 ≤ wcnt π (⟨2, by decide⟩ : Fin 4) := by
  intro π hsol
  have h := wcnt_ge_of_weighted_potential T4 phiW4 (⟨2, by decide⟩ : Fin 4)
    phiW4_goal phiW4_step T4.init π hsol.1 hsol.2
  rwa [phiW4_init] at h

/-- No action of `T4` writes `x0` or `x1`: the two sources of `x2` are cold in EVERY plan. -/
theorem T4_cold_all :
    ∀ (π : List (Action (Fin 4))), (∀ a ∈ π, a ∈ T4.acts) →
      ∑ u ∈ srcSet T4 (⟨2, by decide⟩ : Fin 4), wcnt π u = 0 := by
  intro π hmem
  have h0 : ∀ a ∈ T4.acts, a.eff.var ≠ (⟨0, by decide⟩ : Fin 4) := by decide
  have h1 : ∀ a ∈ T4.acts, a.eff.var ≠ (⟨1, by decide⟩ : Fin 4) := by decide
  apply Finset.sum_eq_zero
  intro u hu
  rw [T4_src] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h | h
  · rw [h]; exact M2Delta.wcnt_eq_zero_of_no_write π _ (fun a ha => h0 a (hmem a ha))
  · rw [h]; exact M2Delta.wcnt_eq_zero_of_no_write π _ (fun a ha => h1 a (hmem a ha))

/-- **THE RANK STEP FAILS ON EVERY SOLVING PLAN of `T4`, shortest or not.**  So the failure is not a
choice of plan: `1 + sum over the sources = 1 < 2 <= wcnt pi x2` for every solving `π`. -/
theorem rankStep_false_every :
    ∀ (π : List (Action (Fin 4))), T4.Solves π →
      1 + ∑ u ∈ srcSet T4 (⟨2, by decide⟩ : Fin 4), wcnt π u < wcnt π (⟨2, by decide⟩ : Fin 4) := by
  intro π hsol
  have h2 := T4_every_plan_two π hsol
  have hz := T4_cold_all π (fun a ha => M5Gate.mem_acts_of_valid hsol.1 a ha)
  omega

end M5Refeed
end Strips11

#print axioms Strips11.M5Refeed.mem_srcSet
#print axioms Strips11.M5Refeed.not_mem_srcSet_self
#print axioms Strips11.M5Refeed.rcnt_le_sum_wcnt_dep
#print axioms Strips11.M5Refeed.wcnt_le_one_add_sum_dep
#print axioms Strips11.M5Refeed.wcnt_le_one_of_no_dep
#print axioms Strips11.M5Refeed.rcnt_le_sum_srcSet_add_other
#print axioms Strips11.M5Refeed.wcnt_le_srcSet_add_other
#print axioms Strips11.M5Refeed.wcnt_le_one_of_source_cold
#print axioms Strips11.M5Refeed.binary_charge
#print axioms Strips11.M5Refeed.T4_minLen
#print axioms Strips11.M5Refeed.T4_noSelf
#print axioms Strips11.M5Refeed.T4_noGate
#print axioms Strips11.M5Refeed.T4_wcnt
#print axioms Strips11.M5Refeed.T4_src
#print axioms Strips11.M5Refeed.T4_src_cold
#print axioms Strips11.M5Refeed.rankStep_false
#print axioms Strips11.M5Refeed.T4_slack_tight
#print axioms Strips11.M5Refeed.T4_dep_tight
#print axioms Strips11.M5Refeed.wcnt_ge_of_weighted_potential
#print axioms Strips11.M5Refeed.T4_every_plan_two
#print axioms Strips11.M5Refeed.T4_cold_all
#print axioms Strips11.M5Refeed.rankStep_false_every
#print axioms Strips11.M5Refeed.rankStep_not_a_theorem

/-! ### Audit lines: qualified name and hypothesis count, in-file -/

#check @Strips11.M5Refeed.mem_srcSet
#check @Strips11.M5Refeed.mem_depSet
#check @Strips11.M5Refeed.not_mem_srcSet_self
#check @Strips11.M5Refeed.rcnt_le_sum_wcnt_dep
#check @Strips11.M5Refeed.wcnt_le_one_add_sum_dep
#check @Strips11.M5Refeed.wcnt_le_one_of_no_dep
#check @Strips11.M5Refeed.rcnt_le_sum_srcSet_add_other
#check @Strips11.M5Refeed.wcnt_le_srcSet_add_other
#check @Strips11.M5Refeed.wcnt_le_one_of_source_cold
#check @Strips11.M5Refeed.binary_charge
#check @Strips11.M5Refeed.T4_minLen
#check @Strips11.M5Refeed.T4_noSelf
#check @Strips11.M5Refeed.T4_noGate
#check @Strips11.M5Refeed.T4_src
#check @Strips11.M5Refeed.T4_src_cold
#check @Strips11.M5Refeed.T4_slack_tight
#check @Strips11.M5Refeed.rankStep_false
#check @Strips11.M5Refeed.wcnt_ge_of_weighted_potential
#check @Strips11.M5Refeed.T4_every_plan_two
#check @Strips11.M5Refeed.T4_cold_all
#check @Strips11.M5Refeed.rankStep_false_every
#check @Strips11.M5Refeed.rankStep_not_a_theorem
