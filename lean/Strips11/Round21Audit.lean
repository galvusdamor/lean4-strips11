/-
  **M3 AUDIT MODULE — round twenty-one, direction 8 (adversarial audit).**

  Scope: rebuild and stress the round's newest modules (`ClassMax`, `Cert8bOneClass`, the five
  `OneClass` certificates `M5Cert`/`M7Cert`/`M8Cert`/`M9Cert`/`M10Cert`, and `DelFirst`'s `n <= 1`
  boundary), and deliver `#check @name` signatures with hypothesis counts plus numbered corrections.

  The findings are in `.ultramath/smw9qblv3/m3/AUDIT.md`.  This file carries the part of the audit
  that is machine-checkable: the CORRECTED `n = 5` bracket, and the two `OneClass` wrappers the
  record cites in prose but the tree did not prove.

  **FINDING 1 (record error, machine-checked below).** `ClassMax.lean`'s §4 header says
  "`n = 5`: a machine-checked `minLen = 24`, ABOVE EVERY FAMILY IN THE RECORD" and its prose says
  "What is proved here is the value 24, which exceeds every *certified* value in the record at
  `n = 5`".  **That is false**: `M5Cert.T_minLen : minLen M5Cert.T = 29` at `n = 5` is in the tree
  (addendum 280(1), gate 6832, i.e. BEFORE `ClassMax`'s gate 6928).  So the certified bracket at
  `n = 5` is `29 <= classMax 5 <= 31`, not `24 <= classMax 5 <= 31`; with addendum 282's exhaustive
  exclusion of `31` (a computation, not a theorem) the open interval is exactly `{29, 30}`.

  **FINDING 2 (prose not proved).** Addendum 281(2) says "`N4.T` is single-`D`-SCC (`N4.oneClass`)"
  and `ClassMax.lean` says "The `n = 5` record task is a single `D`-class as well".  Neither is
  `SCCRed.OneClass` in the tree: `N4.oneClass : ∀ u v, DepReach T u v` is a *different* (stronger)
  statement, and `N5.T` had no `Dep` proof at all.  Both are closed below, so the class maxima at
  `n = 2, 3, 4, 5` now each come with a `SCCRed.OneClass` witness (`OneClass` being the currency of
  `SCCReduction`, addendum 280(1)).

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.ClassMax
import Strips11.M5Cert
import Strips11.SCCReduction

namespace Strips11
namespace M3Audit

open Strips11.ACap

/-! ## §1  The `OneClass` gap for the extremal `n = 2, 3, 4` tasks, and the `n = 5` record task -/

/-- `ClassMax.N4.oneClass` is `∀ u v, DepReach T u v`; the currency of `SCCReduction` is the
`effVars`-restricted statement.  The restriction is where the record's citation was loose. -/
theorem N4_OneClass : SCCRed.OneClass ClassMax.N4.T := by
  intro u _ v _
  exact ClassMax.N4.oneClass u v

/-- **The `n = 4` class maximum is attained by a single-`D`-class task.** -/
theorem N4_OneClass_exact :
    ∃ T : Task (Fin 4), SCCRed.OneClass T ∧ Witness.minLen T = 15 :=
  ⟨ClassMax.N4.T, N4_OneClass, ClassMax.N4.T_minLen⟩

namespace N2

abbrev T : Task (Fin 2) := ClassMax.N2.T

theorem dep_1_0 : Dep T ⟨1, by decide⟩ ⟨0, by decide⟩ :=
  ⟨⟨⟨1, true⟩, ⟨0, false⟩⟩, by decide, by decide, by decide⟩

theorem dep_0_1 : Dep T ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  ⟨⟨⟨0, false⟩, ⟨1, false⟩⟩, by decide, by decide, by decide⟩

end N2

theorem N2_OneClass : SCCRed.OneClass ClassMax.N2.T := by
  intro u _ v _
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact dep_single N2.dep_0_1
  · exact dep_single N2.dep_1_0
  · exact Relation.ReflTransGen.refl

/-- **The `n = 2` class maximum is attained by a single-`D`-class task.** -/
theorem N2_OneClass_exact :
    ∃ T : Task (Fin 2), SCCRed.OneClass T ∧ Witness.minLen T = 3 :=
  ⟨ClassMax.N2.T, N2_OneClass, ClassMax.N2.T_minLen⟩

namespace N3

abbrev T : Task (Fin 3) := ClassMax.N3.T

theorem dep_1_0 : Dep T ⟨1, by decide⟩ ⟨0, by decide⟩ :=
  ⟨⟨⟨1, true⟩, ⟨0, false⟩⟩, by decide, by decide, by decide⟩

theorem dep_2_0 : Dep T ⟨2, by decide⟩ ⟨0, by decide⟩ :=
  ⟨⟨⟨2, true⟩, ⟨0, true⟩⟩, by decide, by decide, by decide⟩

theorem dep_0_1 : Dep T ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  ⟨⟨⟨0, false⟩, ⟨1, false⟩⟩, by decide, by decide, by decide⟩

theorem dep_0_2 : Dep T ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  ⟨⟨⟨0, true⟩, ⟨2, false⟩⟩, by decide, by decide, by decide⟩

end N3

theorem N3_OneClass : SCCRed.OneClass ClassMax.N3.T := by
  intro u _ v _
  have h1 : DepReach ClassMax.N3.T ⟨1, by decide⟩ ⟨0, by decide⟩ := dep_single N3.dep_1_0
  have h2 : DepReach ClassMax.N3.T ⟨2, by decide⟩ ⟨0, by decide⟩ := dep_single N3.dep_2_0
  have h3 : DepReach ClassMax.N3.T ⟨0, by decide⟩ ⟨1, by decide⟩ := dep_single N3.dep_0_1
  have h4 : DepReach ClassMax.N3.T ⟨0, by decide⟩ ⟨2, by decide⟩ := dep_single N3.dep_0_2
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact h3
  · exact h4
  · exact h1
  · exact Relation.ReflTransGen.refl
  · exact h1.trans h4
  · exact h2
  · exact h2.trans h3
  · exact Relation.ReflTransGen.refl

/-- **The `n = 3` class maximum is attained by a single-`D`-class task.** -/
theorem N3_OneClass_exact :
    ∃ T : Task (Fin 3), SCCRed.OneClass T ∧ Witness.minLen T = 7 :=
  ⟨ClassMax.N3.T, N3_OneClass, ClassMax.N3.T_minLen⟩

namespace N5

abbrev T : Task (Fin 5) := ClassMax.N5.T

theorem dep_1_0 : Dep T ⟨1, by decide⟩ ⟨0, by decide⟩ :=
  ⟨⟨⟨1, true⟩, ⟨0, false⟩⟩, by decide, by decide, by decide⟩

theorem dep_3_1 : Dep T ⟨3, by decide⟩ ⟨1, by decide⟩ :=
  ⟨⟨⟨3, false⟩, ⟨1, false⟩⟩, by decide, by decide, by decide⟩

theorem dep_0_2 : Dep T ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  ⟨⟨⟨0, false⟩, ⟨2, false⟩⟩, by decide, by decide, by decide⟩

theorem dep_2_4 : Dep T ⟨2, by decide⟩ ⟨4, by decide⟩ :=
  ⟨⟨⟨2, true⟩, ⟨4, false⟩⟩, by decide, by decide, by decide⟩

theorem dep_4_3 : Dep T ⟨4, by decide⟩ ⟨3, by decide⟩ :=
  ⟨⟨⟨4, true⟩, ⟨3, false⟩⟩, by decide, by decide, by decide⟩

/-- The `D`-cycle `0 -> 2 -> 4 -> 3 -> 1 -> 0` of `ClassMax.N5.T`, as `DepReach` on `0`. -/
theorem to_zero : ∀ u : Fin 5, DepReach T u ⟨0, by decide⟩ := by
  intro u
  have a : DepReach T ⟨1, by decide⟩ ⟨0, by decide⟩ := dep_single dep_1_0
  have b : DepReach T ⟨3, by decide⟩ ⟨1, by decide⟩ := dep_single dep_3_1
  have c : DepReach T ⟨0, by decide⟩ ⟨2, by decide⟩ := dep_single dep_0_2
  have e : DepReach T ⟨2, by decide⟩ ⟨4, by decide⟩ := dep_single dep_2_4
  have g : DepReach T ⟨4, by decide⟩ ⟨3, by decide⟩ := dep_single dep_4_3
  have h32 : DepReach T ⟨3, by decide⟩ ⟨0, by decide⟩ := b.trans a
  have h43 : DepReach T ⟨4, by decide⟩ ⟨0, by decide⟩ := g.trans h32
  have h24 : DepReach T ⟨2, by decide⟩ ⟨0, by decide⟩ := e.trans h43
  fin_cases u
  · exact Relation.ReflTransGen.refl
  · exact a
  · exact h24
  · exact h32
  · exact h43

theorem from_zero : ∀ v : Fin 5, DepReach T ⟨0, by decide⟩ v := by
  intro v
  have c : DepReach T ⟨0, by decide⟩ ⟨2, by decide⟩ := dep_single dep_0_2
  have e : DepReach T ⟨2, by decide⟩ ⟨4, by decide⟩ := dep_single dep_2_4
  have g : DepReach T ⟨4, by decide⟩ ⟨3, by decide⟩ := dep_single dep_4_3
  have b : DepReach T ⟨3, by decide⟩ ⟨1, by decide⟩ := dep_single dep_3_1
  have h02 : DepReach T ⟨0, by decide⟩ ⟨2, by decide⟩ := c
  have h04 : DepReach T ⟨0, by decide⟩ ⟨4, by decide⟩ := c.trans e
  have h03 : DepReach T ⟨0, by decide⟩ ⟨3, by decide⟩ := (c.trans e).trans g
  have h01 : DepReach T ⟨0, by decide⟩ ⟨1, by decide⟩ := ((c.trans e).trans g).trans b
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact h01
  · exact h02
  · exact h03
  · exact h04

end N5

/-- **`ClassMax.N5.T` is single-`D`-class** — the prose claim in `ClassMax.lean`'s §4 that had no
`Lean` counterpart.  (Its stated edge list there also lists nine edges and omits one `3 -> 1`; the
action set has ten `Dep` edges, four of them doubled.) -/
theorem N5_OneClass : SCCRed.OneClass ClassMax.N5.T := by
  intro u _ v _
  exact (N5.to_zero u).trans (N5.from_zero v)

/-- **The `n = 5` record task is a single-`D`-class task**, so its `minLen = 24` counts for the
frontier (`SCCRed.minLen_le_of_oneClass`), not just as a raw value. -/
theorem N5_OneClass_exact :
    ∃ T : Task (Fin 5), SCCRed.OneClass T ∧ Witness.minLen T = 24 :=
  ⟨ClassMax.N5.T, N5_OneClass, ClassMax.N5.T_minLen⟩

/-! ## §2  FINDING 1, machine-checked: the certified `n = 5` bracket is `[29, 31]`, not `[24, 31]` -/

/-- `M5Cert` already certifies `29` at `n = 5` (addendum 280(1)). -/
theorem n5_classMax_ge_29 : ∃ T : Task (Fin 5), Witness.minLen T = 29 :=
  ⟨M5Cert.T, M5Cert.T_minLen⟩

/-- **The value `24` is not the `n = 5` record.**  This is the negation of the formal reading of
`ClassMax.lean`'s §4 header ("above every family in the record") and of addendum 282(3)'s sentence
"the `n = 5` upper end is m6's 24 certified". -/
theorem n5_record_24_is_not_the_record :
    ¬ (∀ T : Task (Fin 5), T.Solvable → Witness.minLen T ≤ 24) := by
  intro h
  have h24 := h M5Cert.T M5Cert.T_solvable
  rw [M5Cert.T_minLen] at h24
  omega

/-- `ClassMax.N5.T`'s `24` is strictly dominated by `M5Cert.T`'s `29`. -/
theorem n5_record_dominated :
    Witness.minLen ClassMax.N5.T < Witness.minLen M5Cert.T := by
  rw [ClassMax.N5.T_minLen, M5Cert.T_minLen]
  omega

/-- **The corrected `n = 5` bracket.**  Lower half `29` (`M5Cert`, addendum 280(1)); upper half `31`
is the trivial `2^5 - 1` (`ClassMax.minLen_le_two_pow_sub_one`, specialised).  Addendum 282's
exhaustive search excludes `31`, which is a COMPUTATION, not a theorem: with it the open interval is
exactly `{29, 30}`. -/
theorem n5_bracket :
    (∃ T : Task (Fin 5), Witness.minLen T = 29) ∧
      (∀ T : Task (Fin 5), T.Solvable → Witness.minLen T ≤ 31) :=
  ⟨n5_classMax_ge_29, ClassMax.n5_upper⟩

/-- The same bracket stated as an interval on every solvable `n = 5` task. -/
theorem n5_bracket_pointwise (T : Task (Fin 5)) (h : T.Solvable) :
    Witness.minLen T ≤ 31 :=
  ClassMax.n5_upper T h

/-! ## §3  The `p`-ladder at `n <= 5` completed — and three of the four entries are DOMINATED

`SCCRed.minLen_le_of_oneClass` gives `minLen T <= n * p n` on a single-class task, so an exact value
`L` at `n` forces `p n >= L / n` rounded up.  The four class-maximal/extremal instances give
`p 2 >= 2`, `p 3 >= 3`, `p 4 >= 4`, `p 5 >= 5`.  **Only the first two are new and they are one above
the structural floor `p n >= n - 1` (`RunParam.shortRunBound_ge_succ`) at `n = 2, 3`, where nothing
in the tree said anything at all.**  `p 4 >= 4` is dominated by `RunParam.run_ge (9 <= p 4)` and by
`Phantom.p_four_ge_four`; `p 5 >= 5` by `M5Cert.runBound_at (6 <= p 5)`.  **Do not cite the `n >= 4`
ones as improvements** — this is exactly the mistake addendum 280(1) warns about for `M8Cert`/`M9Cert`. -/

theorem p_two_ge_two {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 2 ≤ p 2 := by
  have hb := SCCRed.minLen_le_of_oneClass (p := p) h N2_OneClass ClassMax.N2.T_solvable
  rw [ClassMax.N2.T_minLen] at hb
  omega

theorem p_three_ge_three {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 3 ≤ p 3 := by
  have hb := SCCRed.minLen_le_of_oneClass (p := p) h N3_OneClass ClassMax.N3.T_solvable
  rw [ClassMax.N3.T_minLen] at hb
  omega

/-- Dominated (`RunParam.run_ge`, `Phantom.p_four_ge_four`): recorded only so the ladder is complete. -/
theorem p_four_ge_four' {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 4 ≤ p 4 := by
  have hb := SCCRed.minLen_le_of_oneClass (p := p) h N4_OneClass ClassMax.N4.T_solvable
  rw [ClassMax.N4.T_minLen] at hb
  omega

/-- Dominated (`M5Cert.runBound_at`, `6 <= p 5`): recorded only so the ladder is complete. -/
theorem p_five_ge_five {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 5 ≤ p 5 := by
  have hb := SCCRed.minLen_le_of_oneClass (p := p) h N5_OneClass ClassMax.N5.T_solvable
  rw [ClassMax.N5.T_minLen] at hb
  omega

/-! ## §4  The audited signatures, with hypothesis counts

`#check @name` output, transcribed (explicit hypotheses counted after the implicit ones; `T.Solvable`
and friends are propositions, so each counts as one hypothesis):

    ClassMax.minLen_le_two_pow_sub_one :
      ∀ {n} (T : Task (Fin n)), T.Solvable → Witness.minLen T ≤ 2 ^ n - 1       -- 1 hyp
    ClassMax.classMax_four :
      (∀ (T : Task (Fin 4)), T.Solvable → Witness.minLen T ≤ 15) ∧ ∃ T, minLen T = 15
      -- upper half is ∀ over ALL tasks: init, PARTIAL goal, any action set.  1 hyp, unqualified.
    ClassMax.n5_upper  : ∀ (T : Task (Fin 5)), T.Solvable → minLen T ≤ 31         -- 1 hyp
    ClassMax.N4.oneClass : ∀ (u v : Fin 4), ACap.DepReach ClassMax.N4.T u v       -- 0 hyp
    Cert8bOC.T_oneClass : SCCRed.OneClass Cert8b.T                                -- 0 hyp
    M5Cert.T_minLen : Witness.minLen M5Cert.T = 29                                -- 0 hyp
    M7Cert.T_minLen : = 49    M8Cert.T_minLen : = 52
    M9Cert.T_minLen : = 62    M10Cert.T_minLen : = 77
    M4Del.minLen_le_of_bij : ∀ {n} {T} {eps}, 2 ≤ n → ClosedTrack T → BijLicence eps T →
      T.Solvable → minLen T ≤ n * (n + 1) / 2                                     -- 4 hyps
    M4Audit.Boundary.minLen_le_of_bij_all : ∀ {n} {T} {eps}, ClosedTrack T →
      BijLicence eps T → T.Solvable → minLen T ≤ n * (n + 1) / 2                  -- 3 hyps, every n
-/

#check @Strips11.M3Audit.N4_OneClass_exact
#check @Strips11.M3Audit.N2_OneClass_exact
#check @Strips11.M3Audit.N3_OneClass_exact
#check @Strips11.M3Audit.N5_OneClass_exact
#check @Strips11.M3Audit.n5_bracket
#check @Strips11.M3Audit.n5_record_24_is_not_the_record
#check @Strips11.M3Audit.n5_record_dominated

end M3Audit
end Strips11

#print axioms Strips11.M3Audit.N2_OneClass_exact
#print axioms Strips11.M3Audit.N3_OneClass_exact
#print axioms Strips11.M3Audit.N4_OneClass_exact
#print axioms Strips11.M3Audit.N5_OneClass_exact
#print axioms Strips11.M3Audit.n5_classMax_ge_29
#print axioms Strips11.M3Audit.n5_record_24_is_not_the_record
#print axioms Strips11.M3Audit.n5_record_dominated
#print axioms Strips11.M3Audit.n5_bracket
#print axioms Strips11.M3Audit.n5_bracket_pointwise

#check @Strips11.M3Audit.p_two_ge_two
#check @Strips11.M3Audit.p_three_ge_three
#print axioms Strips11.M3Audit.p_two_ge_two
#print axioms Strips11.M3Audit.p_three_ge_three
#print axioms Strips11.M3Audit.p_four_ge_four'
#print axioms Strips11.M3Audit.p_five_ge_five
