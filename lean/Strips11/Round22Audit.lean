/-
  **ADVERSARIAL AUDIT OF THE ROUND-TWENTY-ONE MODULES** (swarm smw9u7ohw, member m7, direction 8).

  The targets, in the order the brief names them: `BlockDict`, `HamCriterion`, `FlipProfile`,
  `ClassMax`, `Cert8bOneClass`, the five `M*Cert`.  Nothing here is a new theorem about plans
  except §4's two NEGATIVES, which are the audit's findings.

  §1  Hypothesis counts: every load-bearing statement, `#check @`-ed, with its hypothesis count.
  §2  `BlockDict`: `exists_task_digraph` needs NO hypothesis on init or goal (confirmed).  But the
      dictionary is not a bijection: the image omits exactly the tasks with an ALWAYS-ENABLED
      effect literal (a variable occurring with both polarities in the profile).  §4.1 is the
      machine-checked witness, §4.2 the reason the obvious repair fails.
  §3  `HamCriterion`: `NoShortcut` quantifies over ALL actions of `A`, and the extraction theorem
      applies it to `T.acts`; `Steps` is exactly "one realising action per consecutive pair".
      The finite datum of `minLen_ne_top_of_no_geodesicDatum` restricts `A` to the actions used by
      the path, and that is sound because `NoShortcut (range a) s ↔ NoShortcutDatum s a`.
  §4  THE NEGATIVES.
  §5  `FlipProfile`: `PrefInj` is exactly what a shortest plan supplies (§5.1 composes the two), the
      pair bound needs nothing else, and `wcnt_eq_imp_hamiltonian` runs in the only direction that
      can be true (the converse is FALSE at `n = 3`, `FlipProfile.N3_profile_not_attains`).
  §6  `ClassMax`, `Cert8bOneClass`, `M*Cert`: confirmations.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`.
-/
import Strips11.BlockDict
import Strips11.HamCriterion
import Strips11.FlipProfile
import Strips11.ClassMax
import Strips11.Cert8bOneClass
import Strips11.M5Cert
import Strips11.M7Cert
import Strips11.M8Cert
import Strips11.M9Cert
import Strips11.M10Cert
import Strips11.AcycBridge

set_option maxHeartbeats 1000000

namespace Strips11
namespace AuditM7

open Strips11.Witness

variable {n : ℕ}

/-! ### §1  Hypothesis counts -/

-- 3 explicit (init, goal, B); no hypothesis on any of them.
#check @BlockDict.exists_task_digraph
-- 3 explicit, 0 hypotheses.
#check @BlockDict.blocked_iff_vars
-- 2 explicit, ORIGINAL direction only: `Blocked ↔ subcube` for an arbitrary profile.
#check @BlockDict.exists_blocked_iff_disjoint
-- 3 explicit (A, s, `Bijective s`), 2 hypotheses.
#check @HamCrit.exists_minLen_top_iff
-- 2 explicit, 1 hypothesis `PrefInj s π` (NOT `Solves`, NOT `shortest`).
#check @FlipProfile.two_mul_wcnt_le
-- 4 explicit, 3 hypotheses (`1 ≤ n`, `Solves`, `π.length = minLen`), 1 conclusion.
#check @FlipProfile.wcnt_eq_imp_hamiltonian
-- 2 explicit, 1 hypothesis (`Solvable`); the upper half is over ALL tasks.
#check @ClassMax.classMax_four

/-! ### §2  `BlockDict`: the converse has no hypothesis, and the dictionary is not surjective -/

/-- The task on ONE variable whose effect literal `(0,false)` is enabled at EVERY state: both
`(0,true)` and `(0,false)` are precondition literals of that effect, so `src0 ∩ src1 = {0}` and
the block is empty.  (This is the shape the dictionary cannot name.) -/
def Tbad : Task (Fin 1) where
  init := fun _ => false
  goal := ∅
  acts := {⟨⟨0, true⟩, ⟨0, false⟩⟩, ⟨⟨0, false⟩, ⟨0, false⟩⟩}

theorem mem_preLit_Tbad (l : Lit (Fin 1)) :
    l ∈ BlockDict.preLit Tbad (⟨0, false⟩ : Lit (Fin 1)) ↔
      (l = ⟨0, true⟩ ∨ l = ⟨0, false⟩) := by
  rw [BlockDict.mem_preLit]
  constructor
  · rintro ⟨a, ha, he, hp⟩
    fin_cases ha <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨⟨⟨0, true⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
    · exact ⟨⟨⟨0, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩

/-- The toggle `(0,false)` of `Tbad` is enabled at every state. -/
theorem Tbad_enabled (S : State (Fin 1)) :
    BlockDict.Enabled Tbad (⟨0, false⟩ : Lit (Fin 1)) S := by
  by_cases h : S 0 = true
  · exact ⟨⟨0, true⟩, (mem_preLit_Tbad _).2 (Or.inl rfl), h⟩
  · have h' : S 0 = false := by cases hh : S 0 <;> simp_all
    exact ⟨⟨0, false⟩, (mem_preLit_Tbad _).2 (Or.inr rfl), h'⟩

/-- **FINDING 1 (machine-checked).**  `exists_task_digraph` is not surjective onto tasks: a task
with an always-enabled effect literal is not the image of any `B : Lit → Cfg`.  Reason: "not
blocked anywhere" would need an UNSATISFIABLE partial assignment, and every `Cfg` is satisfiable
(extend it in the free coordinates).  So the class of tasks is strictly larger than the class of
"subcube blocking structures", and the interchange in addendum 283(2) is an inclusion, not an
equality. -/
theorem exists_no_cfg_dictionary :
    ∃ (T : Task (Fin 1)) (e : Lit (Fin 1)), (∀ S : State (Fin 1), BlockDict.Enabled T e S) ∧
      ¬ ∃ B : Lit (Fin 1) → Cfg (Fin 1), ∀ S : State (Fin 1),
          BlockDict.Enabled T e S ↔ ¬ (B e).agrees S := by
  refine ⟨Tbad, ⟨0, false⟩, Tbad_enabled, ?_⟩
  rintro ⟨B, hB⟩
  set P : Cfg (Fin 1) := B ⟨0, false⟩ with hP
  have hT : ¬ P.agrees (fun _ => true) :=
    (hB (fun _ => true)).1 (Tbad_enabled _)
  have hF : ¬ P.agrees (fun _ => false) :=
    (hB (fun _ => false)).1 (Tbad_enabled _)
  have key : ∀ (b : Bool), P 0 = some b → P.agrees (fun _ => b) := by
    intro b hb v b' hb'
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    rw [hb] at hb'
    exact Option.some.inj hb'
  cases h : P 0 with
  | none =>
      exact hT (fun v b' hb' => by
        have hv : v = 0 := Subsingleton.elim v 0
        subst hv
        rw [h] at hb'
        exact absurd hb' (by simp))
  | some b =>
      cases b
      · exact hF (key false h)
      · exact hT (key true h)

/-! ### §3  `HamCriterion`: what `NoShortcut` and `Steps` quantify over -/

/-- **The extraction applies `NoShortcut` to the WHOLE action set** `T.acts`, not to the actions
used by the path (the `∀ a ∈ T.acts` form is what the criterion needs and what it gets). -/
theorem noShortcut_all_actions {T : Task (Fin n)} (hsol : T.Solvable)
    (hmin : minLen T = 2 ^ n - 1) :
    ∃ s : Fin (2 ^ n) → State (Fin n), Function.Bijective s ∧ s (HamCrit.zeroIdx n) = T.init ∧
      (∀ (i : Fin (2 ^ n)) (a : Action (Fin n)), a ∈ T.acts → (s i).Sat a.pre →
        ∃ j : Fin (2 ^ n), s j = step (s i) a ∧ (j : ℕ) ≤ (i : ℕ) + 1) ∧
      (∀ k : ℕ, k + 1 < 2 ^ n → ∃ a ∈ T.acts,
        (HamCrit.st s k).Sat a.pre ∧ step (HamCrit.st s k) a = HamCrit.st s (k + 1)) := by
  obtain ⟨s, hb, h0, hgeo, hstep⟩ := HamCrit.exists_geodesicEnum_of_minLen_top T hsol hmin
  exact ⟨s, hb, h0, hgeo, hstep⟩

/- The finite datum's action set is exactly the path's actions, so
`minLen_ne_top_of_no_geodesicDatum`'s search space is `(Hamiltonian path, one action per step)`. -/
#check @HamCrit.NoShortcutDatum
#check @HamCrit.minLen_ne_top_of_no_geodesicDatum

/-- **The datum's condition is exactly `NoShortcut` on the path's action set** (the converse of
`HamCrit.noShortcut_of_datum`, so the two are the same predicate).  This is what makes the finite
search space sound *and* complete: `A := Finset.univ.image a`. -/
theorem noShortcutDatum_iff (s : Fin (2 ^ n) → State (Fin n))
    (a : Fin (2 ^ n - 1) → Action (Fin n)) :
    HamCrit.NoShortcutDatum s a ↔ HamCrit.NoShortcut (Finset.univ.image a) s := by
  constructor
  · exact HamCrit.noShortcut_of_datum s a
  · intro h i k hpre
    exact h i (a k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) hpre

/-! ### §4  The negatives -/

/-- `T2` on two variables: `v₀ = 1` initially, and the effect `(1,true)` has BOTH polarities of
`v₀` as preconditions, so it is enabled everywhere.  It is solvable in one step. -/
def T2 : Task (Fin 2) where
  init := fun v => v = 0
  goal := {(⟨1, true⟩ : Lit (Fin 2))}
  acts := {⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨0, false⟩, ⟨1, true⟩⟩}

/-- `T2'` is `T2` with the duplicated polarity dropped: the profile is now a genuine subcube
(`src1 = ∅`), i.e. `T2'` IS representable by a `Cfg` dictionary — and it is UNSOLVABLE, because
the surviving guard `(0,false)` is false at the initial state. -/
def T2' : Task (Fin 2) where
  init := fun v => v = 0
  goal := {(⟨1, true⟩ : Lit (Fin 2))}
  acts := {⟨⟨0, false⟩, ⟨1, true⟩⟩}

theorem T2_solves : T2.Solves [⟨⟨0, true⟩, ⟨1, true⟩⟩] := by
  refine ⟨?_, ?_⟩
  · simp [Task.Valid, T2, State.Sat]
  · intro l hl
    simp only [T2, Finset.mem_singleton] at hl
    subst hl
    simp [run, step, State.set, State.Sat]

theorem T2'_init_not_goal :
    ¬ ∀ l ∈ T2'.goal, (run T2'.init ([] : List (Action (Fin 2)))).Sat l := by
  decide

theorem T2'_not_solvable : ¬ T2'.Solvable := by
  rintro ⟨π, hπ⟩
  match π with
  | [] => exact T2'_init_not_goal hπ.2
  | a :: t =>
      obtain ⟨ha, hp, -⟩ := hπ.1
      have ha' : a = (⟨⟨0, false⟩, ⟨1, true⟩⟩ : Action (Fin 2)) := by
        simpa [T2'] using ha
      subst ha'
      exact absurd hp (by decide)

/-- The one-step optimum of `T2` is exactly `1`. -/
theorem T2_minLen : minLen T2 = 1 := by
  have hle : minLen T2 ≤ 1 := by
    have h := minLen_le (T := T2) T2_solves
    simpa using h
  have hne : minLen T2 ≠ 0 := by
    intro h0
    obtain ⟨π, hπ, hlen⟩ := minLen_spec (T := T2) ⟨_, T2_solves⟩
    rw [h0] at hlen
    have hnil : π = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    exact T2'_init_not_goal (fun l hl => hπ.2 l (by simpa [T2, T2'] using hl))
  omega

/-- `T2'` is solvable nowhere, hence `minLen T2' = 0`. -/
theorem T2'_minLen : minLen T2' = 0 := minLen_eq_zero_of_not_solvable T2'_not_solvable

/-- The guards of `T2'` are subcubes: its profile is a `Cfg`. -/
theorem T2'_guards_subcube (e : Lit (Fin 2)) :
    Disjoint (BlockDict.src0 T2' e) (BlockDict.src1 T2' e) := by
  rw [Finset.disjoint_left]
  intro u hu hu1
  have h1 : (⟨u, false⟩ : Lit (Fin 2)) ∈ BlockDict.preLit T2' e := (BlockDict.mem_src0).1 hu
  have h2 : (⟨u, true⟩ : Lit (Fin 2)) ∈ BlockDict.preLit T2' e := (BlockDict.mem_src1).1 hu1
  rw [BlockDict.mem_preLit] at h1 h2
  obtain ⟨a1, ha1, -, hp1⟩ := h1
  obtain ⟨a2, ha2, -, hp2⟩ := h2
  have hA : a1 = (⟨⟨0, false⟩, ⟨1, true⟩⟩ : Action (Fin 2)) := by simpa [T2'] using ha1
  have hB : a2 = (⟨⟨0, false⟩, ⟨1, true⟩⟩ : Action (Fin 2)) := by simpa [T2'] using ha2
  rw [hA] at hp1
  rw [hB] at hp2
  simp [Lit.mk.injEq] at hp1 hp2

/-- **FINDING 2 (machine-checked).**  The obvious repair of Finding 1 — "drop one polarity of every
duplicated variable, the resulting profile is a subcube and the task only got harder" — is FALSE in
the direction needed.  `T2` and `T2'` have the SAME init and goal, `T2'.acts ⊆ T2.acts`, `T2'`'s
profile is a `Cfg` — and `minLen` DROPS from `1` to `0` instead of rising, because `T2'` is
unsolvable.  `minLen` is a `ℕ` that reads `0` for unsolvable tasks, so it is not monotone under
action deletion (this is `Bounds`' convention, not a bug, but it invalidates the argument).

  CONSEQUENCE for the record.  An enumeration whose "task" is a family of DISJOINT pairs
  `(src0, src1)` is a subclass of the tasks.  A witness found in it IS a task (sound for
  `minLen ≥ L`), but "no witness at `L`" does NOT follow without an argument that always-enabled
  toggles can be assumed absent.  The exhaustive searches of addendum 282 and m6's `ham3.c` are
  NOT affected: they enumerate guards as arbitrary literal sets (both polarities allowed), which is
  exactly the full class. -/
theorem cfgify_is_not_monotone :
    ∃ T T' : Task (Fin 2), T'.init = T.init ∧ T'.goal = T.goal ∧
      (∀ e : Lit (Fin 2), BlockDict.preLit T' e ⊆ BlockDict.preLit T e) ∧
      (∀ e : Lit (Fin 2), Disjoint (BlockDict.src0 T' e) (BlockDict.src1 T' e)) ∧
      ¬ (minLen T ≤ minLen T') := by
  refine ⟨T2, T2', rfl, rfl, ?_, T2'_guards_subcube, ?_⟩
  · intro e l hl
    rw [BlockDict.mem_preLit] at hl ⊢
    obtain ⟨a, ha, he, hp⟩ := hl
    have hA : a = (⟨⟨0, false⟩, ⟨1, true⟩⟩ : Action (Fin 2)) := by simpa [T2'] using ha
    subst hA
    exact ⟨⟨⟨0, false⟩, ⟨1, true⟩⟩, by simp [T2], he, hp⟩
  · rw [T2_minLen, T2'_minLen]
    omega

/-! ### §5  `FlipProfile`: the hypothesis is the one a shortest plan supplies -/

/-- **The pair bound at its true consumer**: `prefInj_of_shortest` converts `Solves + shortest`
into exactly the `PrefInj` that `two_mul_wcnt_le` asks for, and nothing more is needed. -/
theorem two_mul_wcnt_le_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))} (v : Fin n)
    (hsol : T.Solves π) (hlen : π.length = minLen T) :
    2 * M2Delta.wcnt π v ≤ π.length + 1 :=
  FlipProfile.two_mul_wcnt_le v (FlipProfile.prefInj_of_shortest hsol hlen)

/- `PrefInj` enters the pair bound through `head_not_write`, which uses exactly the prefix
positions `i, i+1, i+2` of a pair of adjacent `v`-writes; `cancel_of_step_ne` is the mechanism. -/
#check @FlipProfile.head_not_write
#check @FlipProfile.cancel_of_step_ne

/-- **The converse of `wcnt_eq_imp_hamiltonian` is FALSE**, so the direction of that implication is
the only correct one: `ClassMax.N3`'s task has `minLen = 7 = 2^3 - 1` (Hamiltonian) and no variable
written `4 = 2^(3-1)` times.  Machine-checked in `FlipProfile`; re-exported here as the audit's
positive statement of the direction. -/
theorem hamiltonian_does_not_force_full_profile :
    ¬ ∀ (T : Task (Fin 3)) (π : List (Action (Fin 3))) (v : Fin 3),
        T.Solves π → π.length = minLen T → π.length + 1 = 2 ^ 3 →
          M2Delta.wcnt π v = 2 ^ (3 - 1) := by
  intro h
  have hlen : ClassMax.N3.plan.length = minLen ClassMax.N3.T := by
    rw [ClassMax.N3.plan_len, ClassMax.N3.T_minLen]
  have htop : ClassMax.N3.plan.length + 1 = 2 ^ 3 := by
    rw [ClassMax.N3.plan_len]; norm_num
  have h4 := h ClassMax.N3.T ClassMax.N3.plan 0 ClassMax.N3.plan_solves hlen htop
  exact (FlipProfile.N3_profile_not_attains.2 0) h4

/-! ### §6  `ClassMax`, `Cert8bOneClass`, `M*Cert` -/

-- `15` for ALL tasks on 4 variables, from the pigeonhole bound (no enumeration involved).
#check @ClassMax.classMax_four
#check @ClassMax.minLen_le_two_pow_sub_one
-- `OneClass` is `∀ u ∈ effVars, ∀ v ∈ effVars`; `Cert8bOC` proves it for ALL `u v : Fin 8`.
#check @SCCRed.OneClass
#check @Cert8bOC.to_zero
#check @Cert8bOC.from_zero
#check @Cert8bOC.T_oneClass
-- The five certificates' lower bounds are potential certificates over ALL states (no encoding
-- injectivity needed: every `rho_step` is stated `∀ s : State (Fin n)`).
#check @M5Cert.T_minLen
#check @M5Cert.rho_step
#check @M5Cert.length_lower_aux
#check @M7Cert.T_minLen
#check @M8Cert.T_minLen
#check @M9Cert.T_minLen
#check @M10Cert.T_minLen

/-! ### Axiom audit, in the file -/
#print axioms Strips11.AuditM7.mem_preLit_Tbad
#print axioms Strips11.AuditM7.Tbad_enabled
#print axioms Strips11.AuditM7.exists_no_cfg_dictionary
#print axioms Strips11.AuditM7.noShortcut_all_actions
#print axioms Strips11.AuditM7.T2_solves
#print axioms Strips11.AuditM7.T2'_not_solvable
#print axioms Strips11.AuditM7.T2_minLen
#print axioms Strips11.AuditM7.T2'_minLen
#print axioms Strips11.AuditM7.T2'_guards_subcube
#print axioms Strips11.AuditM7.cfgify_is_not_monotone
#print axioms Strips11.AuditM7.two_mul_wcnt_le_of_shortest
#print axioms Strips11.AuditM7.hamiltonian_does_not_force_full_profile

/-! ### §7  Which of the record's extremal tasks are subcube-dictionary tasks

  Finding 1 says the disjoint-`src0`/`src1` class is a strict subclass of the tasks.  It does NOT
  say the record's values fall outside it: every extremal task the ladder is built from has all its
  guards disjoint, so `3, 7, 15, 24, 29, 39, 49, 52, 59, 62, 77` are all attained INSIDE the
  subcube class.  Machine-checked below.  What is not proved (and is exactly the gap Finding 1
  names) is the converse: that no task outside the class does better. -/

theorem N2_subcube : ∀ e : Lit (Fin 2),
    Disjoint (BlockDict.src0 ClassMax.N2.T e) (BlockDict.src1 ClassMax.N2.T e) := by decide

theorem N3_subcube : ∀ e : Lit (Fin 3),
    Disjoint (BlockDict.src0 ClassMax.N3.T e) (BlockDict.src1 ClassMax.N3.T e) := by decide

theorem N4_subcube : ∀ e : Lit (Fin 4),
    Disjoint (BlockDict.src0 ClassMax.N4.T e) (BlockDict.src1 ClassMax.N4.T e) := by decide

theorem N5_subcube : ∀ e : Lit (Fin 5),
    Disjoint (BlockDict.src0 ClassMax.N5.T e) (BlockDict.src1 ClassMax.N5.T e) := by decide

theorem M5_subcube : ∀ e : Lit (Fin 5),
    Disjoint (BlockDict.src0 M5Cert.T e) (BlockDict.src1 M5Cert.T e) := by decide

theorem Path6_subcube : ∀ e : Lit (Fin 6),
    Disjoint (BlockDict.src0 Path6.T e) (BlockDict.src1 Path6.T e) := by decide

theorem Path7_subcube : ∀ e : Lit (Fin 7),
    Disjoint (BlockDict.src0 Path7.T e) (BlockDict.src1 Path7.T e) := by decide

theorem M7_subcube : ∀ e : Lit (Fin 7),
    Disjoint (BlockDict.src0 M7Cert.T e) (BlockDict.src1 M7Cert.T e) := by decide

theorem M8_subcube : ∀ e : Lit (Fin 8),
    Disjoint (BlockDict.src0 M8Cert.T e) (BlockDict.src1 M8Cert.T e) := by decide

theorem Cert8b_subcube : ∀ e : Lit (Fin 8),
    Disjoint (BlockDict.src0 Cert8b.T e) (BlockDict.src1 Cert8b.T e) := by decide

/- The dictionary is EXACT exactly on that class: `agrees_blockCfg_iff` needs the disjointness, and
`exists_blocked_iff_disjoint` is the machine-checked statement that it is not automatic. -/
#check @BlockDict.agrees_blockCfg_iff

/-! ### §8  The corrected dictionary: exactness IS the disjointness

  Finding 1 says a task's block is a `Cfg` only when `src0` and `src1` are disjoint.  That is an
  equivalence, and it is the right form of the dictionary to quote: "the blocked set of `e` is the
  agreement set of a partial assignment" ⟺ `src0 ∩ src1 = ∅`.  One direction is
  `agrees_blockCfg_iff`; the other is the satisfiability of a partial assignment. -/

theorem exists_blocking_cfg_iff_disjoint (T : Task (Fin n)) (e : Lit (Fin n)) :
    (∃ B : Cfg (Fin n), ∀ S : State (Fin n), BlockDict.Blocked T e S ↔ B.agrees S) ↔
      Disjoint (BlockDict.src0 T e) (BlockDict.src1 T e) := by
  constructor
  · rintro ⟨B, hB⟩
    by_contra hcon
    rw [Finset.not_disjoint_iff] at hcon
    obtain ⟨u, hu0, hu1⟩ := hcon
    -- any state that agrees with the partial assignment `B`
    set S : State (Fin n) := fun w => (B w).getD false with hS
    have hag : B.agrees S := by
      intro w b hb
      show (B w).getD false = b
      rw [hb]
      rfl
    have hbl : BlockDict.Blocked T e S := (hB S).2 hag
    obtain ⟨h0, h1⟩ := (BlockDict.blocked_iff_vars T e S).1 hbl
    have ht : S u = true := h0 u hu0
    have hf : S u = false := h1 u hu1
    rw [ht] at hf
    exact absurd hf (by simp)
  · intro hd
    exact ⟨BlockDict.blockCfg T e, fun S => (BlockDict.agrees_blockCfg_iff T e hd S).symm⟩

/-! ### §9  The zero-init normalisation the Hamiltonian search uses is sound

  `minLen_ne_top_of_no_geodesicDatum_zero` restricts the search to paths starting at `0^n`.  That
  is legitimate because the gauge map is a length-preserving bijection of plans in BOTH directions
  (`Strips11.minLen_gauge` is an equality, not an inequality), so no value is lost.  Note it lives
  in the root namespace `Strips11`, not in a `Gauge` namespace. -/
#check @Strips11.exists_gauge_init_false
#check @Strips11.minLen_gauge
#check @Strips11.solvable_iff

theorem M9_subcube : ∀ e : Lit (Fin 9),
    Disjoint (BlockDict.src0 M9Cert.T e) (BlockDict.src1 M9Cert.T e) := by decide

theorem M10_subcube : ∀ e : Lit (Fin 10),
    Disjoint (BlockDict.src0 M10Cert.T e) (BlockDict.src1 M10Cert.T e) := by decide

/-! ### §10  The pillars the swarm's LIVE directions stand on

  Not in the brief's list, but they are what d1, d2 and d3 actually start from, so I checked the
  hypothesis structure of each. -/

-- d3 (two-goal constant): hypothesis is `Solvable` ONLY; the goal count is `T.goal.card`, i.e. the
-- number of goal LITERALS, and the bound is `(2n+1)^|G|` = `4n²+4n+1` at `|G| = 2`.  Consistency of
-- the goal is derived from the goal STATE (`Task.goal_consistent`), not assumed on the task.
#check @Bounds.minLen_le_pow_goal_card
-- d2 (class version of P2n): the ranked (literal-acyclic) class.
#check @Witness.exists_plan_length_le_two_n_sq
#check @Witness.IsRank
-- d2, sharper: the variable-level acyclic class (`AcyclicD = ∀ v, ¬ TransGen Dep v v`) already has
-- `tri (effVars.card) ≤ n(n-1)/2`, which is below `2n²`.  `IsCausalOrder` (a causal order
-- `rho pre.var < rho eff.var`) is equivalent to `AcyclicD` for a finite task and implies `IsRank`
-- (`M8Acyc.exists_rank_of_causalOrder`), so the two "acyclic" classes in the tree coincide.
#check @ACap.minLen_le_tri_of_acyclic
#check @M8Acyc.IsCausalOrder
#check @M8Acyc.exists_rank_of_causalOrder
#check @M8Acyc.exists_plan_length_le_two_n_sq_of_causalOrder
-- d1 (the d-certificate): hypothesis is `φ goal = 0` on goal STATES plus the step inequality over
-- ALL actions of the task, and `Solvable`.  Sound: it is the standard potential argument.
#check @HamCrit.minLen_ge_of_potential

/-- **A causal order implies `AcyclicD`**, so `ACap.minLen_le_tri_of_acyclic` applies to every task
that carries a causal order (i.e. to everything d2 can reach through `IsCausalOrder`).  The converse
(`AcyclicD` → causal order, by topological sorting the `Dep` digraph) is the natural reading but is
NOT proved here. -/
theorem acyclicD_of_causalOrder (T : Task (Fin n)) (rho : Fin n → ℕ)
    (h : M8Acyc.IsCausalOrder T rho) : ACap.AcyclicD T := by
  have step : ∀ u w : Fin n, ACap.Dep T u w → rho u < rho w := by
    rintro u w ⟨a, ha, hu, hw⟩
    rw [← hu, ← hw]
    exact h a ha
  have mono : ∀ u w : Fin n, Relation.TransGen (ACap.Dep T) u w → rho u < rho w := by
    intro u w htr
    induction htr with
    | single h1 => exact step _ _ h1
    | tail _ hbc ih => exact lt_trans ih (step _ _ hbc)
  intro v hcyc
  exact absurd (mono v v hcyc) (lt_irrefl _)

/-! ### §11  What the subcube class settles, after Finding 1

  Finding 1 says the class of tasks with a `Cfg` dictionary (all blocks subcubes) is a STRICT
  subclass.  These are the values it does settle, so no ladder value of the record is lost: at
  `n = 2, 3, 4` its class maximum is exactly `2^n - 1`, and at `n = 5` it attains `29` — the
  machine-checked `n = 5` record — inside the subclass.  (The `n = 5` upper side is only `31`.) -/

theorem subcube_classMax_two :
    (∀ T : Task (Fin 2), (∀ e : Lit (Fin 2),
        Disjoint (BlockDict.src0 T e) (BlockDict.src1 T e)) → T.Solvable → minLen T ≤ 3) ∧
      ∃ T : Task (Fin 2), (∀ e : Lit (Fin 2),
        Disjoint (BlockDict.src0 T e) (BlockDict.src1 T e)) ∧ minLen T = 3 :=
  ⟨fun T _ h => ClassMax.classMax_two.1 T h, ClassMax.N2.T, N2_subcube, ClassMax.N2.T_minLen⟩

theorem subcube_classMax_three :
    (∀ T : Task (Fin 3), (∀ e : Lit (Fin 3),
        Disjoint (BlockDict.src0 T e) (BlockDict.src1 T e)) → T.Solvable → minLen T ≤ 7) ∧
      ∃ T : Task (Fin 3), (∀ e : Lit (Fin 3),
        Disjoint (BlockDict.src0 T e) (BlockDict.src1 T e)) ∧ minLen T = 7 :=
  ⟨fun T _ h => ClassMax.classMax_three.1 T h, ClassMax.N3.T, N3_subcube, ClassMax.N3.T_minLen⟩

theorem subcube_classMax_four :
    (∀ T : Task (Fin 4), (∀ e : Lit (Fin 4),
        Disjoint (BlockDict.src0 T e) (BlockDict.src1 T e)) → T.Solvable → minLen T ≤ 15) ∧
      ∃ T : Task (Fin 4), (∀ e : Lit (Fin 4),
        Disjoint (BlockDict.src0 T e) (BlockDict.src1 T e)) ∧ minLen T = 15 :=
  ⟨fun T _ h => ClassMax.classMax_four.1 T h, ClassMax.N4.T, N4_subcube, ClassMax.N4.T_minLen⟩

theorem subcube_attains_twentyNine :
    ∃ T : Task (Fin 5), (∀ e : Lit (Fin 5),
      Disjoint (BlockDict.src0 T e) (BlockDict.src1 T e)) ∧ minLen T = 29 :=
  ⟨M5Cert.T, M5_subcube, M5Cert.T_minLen⟩

end AuditM7
end Strips11
#print axioms Strips11.AuditM7.N2_subcube
#print axioms Strips11.AuditM7.N3_subcube
#print axioms Strips11.AuditM7.N4_subcube
#print axioms Strips11.AuditM7.N5_subcube
#print axioms Strips11.AuditM7.M5_subcube
#print axioms Strips11.AuditM7.Path6_subcube
#print axioms Strips11.AuditM7.Path7_subcube
#print axioms Strips11.AuditM7.M7_subcube
#print axioms Strips11.AuditM7.M8_subcube
#print axioms Strips11.AuditM7.Cert8b_subcube
#print axioms Strips11.AuditM7.exists_blocking_cfg_iff_disjoint
#print axioms Strips11.AuditM7.M9_subcube
#print axioms Strips11.AuditM7.M10_subcube
#print axioms Strips11.AuditM7.noShortcutDatum_iff
#print axioms Strips11.AuditM7.acyclicD_of_causalOrder
#print axioms Strips11.AuditM7.subcube_classMax_two
#print axioms Strips11.AuditM7.subcube_classMax_three
#print axioms Strips11.AuditM7.subcube_classMax_four
#print axioms Strips11.AuditM7.subcube_attains_twentyNine
