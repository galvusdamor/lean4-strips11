/-
  **M5Stay: THE STAY STRUCTURE OF A GEODESIC.**

  Swarm `smwdk3nah`, member m5.  Two new machine-checked facts about *shortest* plans of a
  STRIPS-1-1 task, both about the quantity the whole problem is about — the number of times a
  shortest plan writes one variable `v` (`wcnt π v`) — and both hypothesis-free beyond
  `NoSelf`/shortestness.

  **§1 THE VALUE ALTERNATION.**  In a plan with no no-op step, the values written to `v`
  alternate.  Consequently, for every `v`,

      wcntV π v true ≤ wcntV π v false + 1   and   wcntV π v false ≤ wcntV π v true + 1

  i.e. the two literals of `v` carry *balanced* loads.  Together with
  `Prov.wcntV_le_rcntV_of_minLen` this sharpens the recorded counterexample shape
  (`Prov.exists_read_literal_two_mul`, which produces ONE literal read `≥ 2n` times) to

      wcnt π v > 4n  ==>  BOTH literals of `v` are written `≥ 2n` times (`cex_both_written`)
                      ==>  BOTH literals of `v` are read    `≥ 2n−1` times (`cex_both_read`).

  So a `P4n` counterexample must carry *two* linear loads on the same variable, not one — the
  shape is strictly narrower than the recorded one, and any counting argument now has to
  explain `2n` reads of BOTH values of `v`.

  **§2 THE PROJECTION OF A WRITE IS USED TWICE, CONSECUTIVELY.**  Project a state away from `v`
  (`ProjEq v`).  Every state whose projection equals that of the pre-state of a `v`-write is
  that pre-state or its immediate successor (`proj_visit_two`).  Equivalently: the projection
  of a `v`-write is occupied by exactly the two states `s_i`, `s_{i+1}` and by no other state of
  the plan.  Corollary (`proj_write_inj`): two `v`-writes at positions `i < j` with `j ≥ i+2`
  have DIFFERENT projections.  This is the "doubled projection" bookkeeping that
  `M3Rep`/`FlipProfile.two_mul_wcnt_le` uses implicitly, made explicit and reusable: it says a
  shortest plan spends one *projection slot* per `v`-write, and projections off `v` are the
  currency in which the two-mul bound is paid.

  **§3 AUDIT.**  The route theorem `P4nRoute.polyPlans_of_noSelf_forall_const` is re-derived
  here as `polyPlans_of_any_const` from the ∃-constant hypothesis, and the axiom footprints of
  every new declaration are printed in-file.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`
  over tasks.
-/
import Strips11.Prov
import Strips11.M2Last
import Strips11.M8Collision
import Strips11.P4nRoute

set_option maxHeartbeats 1000000

namespace Strips11
namespace M5Stay

open Strips11.Witness

variable {n : ℕ}

/-! ## §1  Alternation of the written values -/

/-- **THE VALUE ALTERNATION.**  In a plan that never takes a no-op step, starting from a state
whose `v`-value is `s v`, the number of writes of `s v` to `v` is at most the number of writes of
the opposite value, and vice versa up to one.  (Read `!s v` as `Bool.not`.) -/
theorem noIdle_alternates (s : State (Fin n)) (π : List (Action (Fin n))) (v : Fin n)
    (h : M2Delta.NoIdle s π) :
    Prov.wcntV π v (s v) ≤ Prov.wcntV π v (!s v) ∧
      Prov.wcntV π v (!s v) ≤ Prov.wcntV π v (s v) + 1 := by
  induction π generalizing s with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons a t ih =>
      obtain ⟨hne, htail⟩ := h
      have ih' := ih (step s a) htail
      by_cases hvar : a.eff.var = v
      · -- the step writes `v`: it must change the value, so it writes `!s v`
        have hneval : a.eff.val ≠ s v := by
          intro heq
          apply hne
          have hsat : s.Sat a.eff := by
            show s a.eff.var = a.eff.val
            rw [hvar, heq]
          exact State.set_eq_self hsat
        have hb : a.eff.val = !(s v) := by
          revert hneval; cases s v <;> cases a.eff.val <;> simp
        have hstepv : (step s a) v = a.eff.val := by
          show (s.set a.eff) v = a.eff.val
          rw [← hvar]
          exact State.set_same s a.eff
        rw [hstepv, hb] at ih'
        simp only [Bool.not_not] at ih'
        have e1 : Prov.wcntV (a :: t) v (s v) = Prov.wcntV t v (s v) := by
          rw [Prov.wcntV_cons]
          have hc : ¬ (a.eff.var = v ∧ a.eff.val = s v) := by tauto
          simp [hc]
        have e2 : Prov.wcntV (a :: t) v (!s v) = Prov.wcntV t v (!s v) + 1 := by
          rw [Prov.wcntV_cons]
          have hc : a.eff.var = v ∧ a.eff.val = !s v := ⟨hvar, hb⟩
          simp [hc]
        rw [e1, e2]
        exact ⟨by omega, by omega⟩
      · -- the step does not touch `v`
        have hstepv : (step s a) v = s v := by
          show (s.set a.eff) v = s v
          exact State.set_other s a.eff (Ne.symm hvar)
        rw [hstepv] at ih'
        have e1 : Prov.wcntV (a :: t) v (s v) = Prov.wcntV t v (s v) := by
          rw [Prov.wcntV_cons]; simp [hvar]
        have e2 : Prov.wcntV (a :: t) v (!s v) = Prov.wcntV t v (!s v) := by
          rw [Prov.wcntV_cons]
          simp [hvar]
        rw [e1, e2]
        exact ih'

/-- **Both literals of `v` carry comparable loads in every no-idle plan.**  This is
`noIdle_alternates` with the initial value eliminated. -/
theorem wcntV_balanced (s : State (Fin n)) (π : List (Action (Fin n))) (v : Fin n)
    (h : M2Delta.NoIdle s π) :
    Prov.wcntV π v true ≤ Prov.wcntV π v false + 1 ∧
      Prov.wcntV π v false ≤ Prov.wcntV π v true + 1 := by
  obtain ⟨a1, a2⟩ := noIdle_alternates s π v h
  cases hv : s v
  · simp only [hv, Bool.not_false] at a1 a2
    exact ⟨by omega, by omega⟩
  · simp only [hv, Bool.not_true] at a1 a2
    exact ⟨by omega, by omega⟩

/-- **Both literals of `v` carry comparable loads in a SHORTEST plan.** -/
theorem wcntV_balanced_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hsol : T.Solves π) (hlen : π.length = minLen T) :
    Prov.wcntV π v true ≤ Prov.wcntV π v false + 1 ∧
      Prov.wcntV π v false ≤ Prov.wcntV π v true + 1 :=
  wcntV_balanced T.init π v (M8Collision.noIdle_of_shortest hsol hlen)

/-- **A COUNTEREXAMPLE WRITES BOTH LITERALS OF `v` AT LEAST `2n` TIMES.**  The sharpening of
`Prov.exists_read_literal_two_mul`: because the written values alternate, `wcnt π v > 4n` cannot
be carried by one literal alone. -/
theorem cex_both_written {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hsol : T.Solves π) (hlen : π.length = minLen T)
    (h : 4 * n < M2Delta.wcnt π v) :
    2 * n ≤ Prov.wcntV π v true ∧ 2 * n ≤ Prov.wcntV π v false := by
  obtain ⟨h1, h2⟩ := wcntV_balanced_of_shortest hsol hlen (v := v)
  have hsum : Prov.wcntV π v true + Prov.wcntV π v false = M2Delta.wcnt π v :=
    Prov.wcntV_add π v
  constructor <;> omega

/-- **A COUNTEREXAMPLE READS BOTH LITERALS OF `v` AT LEAST `(2n − 1)` TIMES.**  With the
value-refined payment law `wcntV ≤ rcntV + 1` this is the exact read-side shape: every
`P4n` counterexample pays *two* linear loads on one variable. -/
theorem cex_both_read {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (h : 4 * n < M2Delta.wcnt π v) :
    (2 * n ≤ Prov.rcntV π v true + 1) ∧ (2 * n ≤ Prov.rcntV π v false + 1) := by
  obtain ⟨h1, h2⟩ := cex_both_written hsol hlen h
  have p1 := Prov.wcntV_le_rcntV_of_minLen hself hsol hlen (v := v) true
  have p2 := Prov.wcntV_le_rcntV_of_minLen hself hsol hlen (v := v) false
  constructor <;> omega

/-- **THE GENERAL-`k` FORM OF THE SHAPE LEMMA.**  If a shortest plan writes `v` more than `k`
times, BOTH literals of `v` are written at least `k / 2` times — so a linear total load on one
variable is always *half* carried by each of its two values.  (`k = 4n` is `cex_both_written`.) -/
theorem both_written_half {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hsol : T.Solves π) (hlen : π.length = minLen T) (k : ℕ)
    (h : k < M2Delta.wcnt π v) :
    k / 2 ≤ Prov.wcntV π v true ∧ k / 2 ≤ Prov.wcntV π v false := by
  obtain ⟨h1, h2⟩ := wcntV_balanced_of_shortest hsol hlen (v := v)
  have hsum : Prov.wcntV π v true + Prov.wcntV π v false = M2Delta.wcnt π v :=
    Prov.wcntV_add π v
  constructor <;> omega

/-- **THE GENERAL-`k` READ-SIDE FORM.**  With the value-refined payment law, both literals of `v`
are then READ at least `k / 2 − 1` times. -/
theorem both_read_half {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hself : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T) (k : ℕ)
    (h : k < M2Delta.wcnt π v) :
    k / 2 ≤ Prov.rcntV π v true + 1 ∧ k / 2 ≤ Prov.rcntV π v false + 1 := by
  obtain ⟨h1, h2⟩ := both_written_half hsol hlen k h
  have p1 := Prov.wcntV_le_rcntV_of_minLen hself hsol hlen (v := v) true
  have p2 := Prov.wcntV_le_rcntV_of_minLen hself hsol hlen (v := v) false
  constructor <;> omega

/-! ## §2  The projection of a write is used twice, consecutively -/

/-- Two states agree off `v` (same projection away from `v`).  Named `ProjEq` rather than
`AgreeOff` because the tree already carries three `AgreeOff` definitions (in `GateFree`,
`Reloc`, `ChainNoWaste`); those are in other namespaces and are not imported for this notion,
so the file keeps its own to stay self-contained. -/
def ProjEq (v : Fin n) (s t : State (Fin n)) : Prop := ∀ w : Fin n, w ≠ v → s w = t w

/-- **THE PROJECTION OF A WRITE IS OCCUPIED BY EXACTLY TWO CONSECUTIVE STATES.**  If a state of
the plan agrees with the pre-state of a `v`-write away from `v`, it is that pre-state or its
immediate successor.  Uses only prefix injectivity (shortestness) and no no-op step. -/
theorem proj_visit_two {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) {v : Fin n} {i j : ℕ}
    (hi : i < π.length) (hj : j ≤ π.length) (hvi : π[i].eff.var = v)
    (hag : ProjEq v (run T.init (π.take i)) (run T.init (π.take j))) :
    j = i ∨ j = i + 1 := by
  have hpref : FlipProfile.PrefInj T.init π := FlipProfile.prefInj_of_shortest hsol hlen
  have hnoop := Bounds.shortest_plan_no_noop T hsol hlen i hi
  have hstepv : (step (run T.init (π.take i)) π[i]) v = π[i].eff.val := by
    show (run T.init (π.take i)).set π[i].eff v = π[i].eff.val
    rw [← hvi]
    exact State.set_same _ _
  have hval : π[i].eff.val ≠ run T.init (π.take i) v := by
    intro hc
    apply hnoop
    have hsat : (run T.init (π.take i)).Sat π[i].eff := by
      show run T.init (π.take i) π[i].eff.var = π[i].eff.val
      rw [hvi, hc]
    exact State.set_eq_self hsat
  by_cases hveq : run T.init (π.take j) v = run T.init (π.take i) v
  · -- the two states coincide, so prefix injectivity forces `j = i`
    have heq : run T.init (π.take i) = run T.init (π.take j) := by
      funext w
      by_cases hw : w = v
      · rw [hw]; exact hveq.symm
      · exact hag w hw
    exact Or.inl (hpref i j (le_of_lt hi) hj heq).symm
  · -- otherwise the `j`-state equals the state right after the write
    have hne' : run T.init (π.take j) v = !(run T.init (π.take i) v) := by
      revert hveq; cases run T.init (π.take i) v <;> cases run T.init (π.take j) v <;> simp
    have hval' : π[i].eff.val = !(run T.init (π.take i) v) := by
      revert hval; cases run T.init (π.take i) v <;> cases π[i].eff.val <;> simp
    have heq : run T.init (π.take (i + 1)) = run T.init (π.take j) := by
      rw [M2Last.run_take_succ T.init π hi]
      funext w
      by_cases hw : w = v
      · rw [hw, hstepv, hne', hval']
      · show (run T.init (π.take i)).set π[i].eff w = run T.init (π.take j) w
        rw [State.set_other _ _ (by rw [hvi]; exact hw)]
        exact hag w hw
    have hfin := hpref (i + 1) j (by omega) hj heq
    exact Or.inr hfin.symm

/-- **DISTINCT `v`-WRITES HAVE DISTINCT PROJECTIONS** (when they are not consecutive, which a
shortest plan never is).  The reusable form: the projection of the pre-state of a `v`-write is
not shared with the pre-state of any later `v`-write two or more steps away. -/
theorem proj_write_inj {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) {v : Fin n} {i j : ℕ}
    (hi : i < π.length) (hj : j < π.length) (hij : i < j) (hij2 : j ≠ i + 1)
    (hvi : π[i].eff.var = v) (_hvj : π[j].eff.var = v) :
    ¬ ProjEq v (run T.init (π.take i)) (run T.init (π.take j)) := by
  intro hag
  rcases proj_visit_two hsol hlen hi (le_of_lt hj) hvi hag with h | h
  · omega
  · exact hij2 h

/-- **A SECOND WRITE TWO STEPS AWAY IS SEPARATED IN THE PROJECTION.**  Consequence form of
`proj_visit_two`: the two projections differ at some variable other than `v`. -/
theorem exists_ne_of_two_writes {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) {v : Fin n} {i j : ℕ}
    (hi : i < π.length) (hj : j < π.length) (hij : i < j) (hij2 : j ≠ i + 1)
    (hvi : π[i].eff.var = v) (hvj : π[j].eff.var = v) :
    ∃ w : Fin n, w ≠ v ∧ run T.init (π.take i) w ≠ run T.init (π.take j) w := by
  by_contra hcon
  apply proj_write_inj hsol hlen hi hj hij hij2 hvi hvj
  intro w hw
  by_contra hne
  exact hcon ⟨w, hw, hne⟩

/-! ## §3  Audit: the route from the ∃-constant hypothesis, re-derived -/

/-- The route theorem, restated: an axiom-clean linear profile bound with ANY constant closes
`PolyPlans`. -/
theorem polyPlans_of_any_const (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ v : Fin n, M2Delta.wcnt π v ≤ c * n) :
    Witness.PolyPlans :=
  P4nRoute.polyPlans_of_noSelf_forall_const c hc h

/-! ## §4  Audit: the infrastructure the route relies on, checked to exist with these types -/

#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall_const
#check @Strips11.Prov.wcntV_le_rcntV_of_minLen
#check @Strips11.Prov.exists_read_literal_two_mul
#check @Strips11.M2Last.exists_shorter_of_agree
#check @Strips11.M2Last.write_justified
#check @Strips11.FlipProfile.prefInj_of_shortest
#check @Strips11.FlipProfile.two_mul_wcnt_le
#check @Strips11.M8Collision.noIdle_of_shortest
#check @Strips11.Bounds.shortest_plan_no_noop
#check @Strips11.M3Rep.profile_four_n_of_minLen
#check @Strips11.Witness.inNP_of_polyPlans
#check @Strips11.M5Stay.cex_both_read
#check @Strips11.M5Stay.proj_visit_two

#print axioms Strips11.M5Stay.noIdle_alternates
#print axioms Strips11.M5Stay.wcntV_balanced
#print axioms Strips11.M5Stay.wcntV_balanced_of_shortest
#print axioms Strips11.M5Stay.cex_both_written
#print axioms Strips11.M5Stay.cex_both_read
#print axioms Strips11.M5Stay.both_written_half
#print axioms Strips11.M5Stay.both_read_half
#print axioms Strips11.M5Stay.proj_visit_two
#print axioms Strips11.M5Stay.proj_write_inj
#print axioms Strips11.M5Stay.exists_ne_of_two_writes
#print axioms Strips11.M5Stay.polyPlans_of_any_const

end M5Stay
end Strips11
