/-
  A general lower bound on the excess (swarm smw3u181o, member m1).

  `pairsAll_card_le_mul_goal_card` : a run's incidence count is at most `n * |goal|` -- sharper than
  the tree's `n * n` whenever the goal is partial, because every token alive at the end stands on a
  goal variable (`pairsAll_subset` plus `IsGoal`).

  Hence, for EVERY legal run from a start agreeing with `init` to `goalCfg`,
  `minLen_le_mul_goal_card_add_excess` : `minLen T <= n * |goal| + excess`.  Since the tree has
  Lean-certified `minLen` values (`Path6` 39, `Path7` 49, `Cert8b` 59, ...), this turns each of them
  into a lower bound on the excess: 9 at `Path6`, `49 - 7|goal|` at `Path7`, `59 - 8|goal|` at
  `Cert8b`.  The true value at `Path6` is 18 (exact exhaustive computation, addendum 104), so the
  general bound is a factor 2 off at the record: a tool, not a sharp estimate.

  Companion computation (C, exhaustive 0-1 BFS over tagged configurations): the exact minimum excess
  over ALL plans is 2, 14, 14 for the engine family at n = 6, 7, 8 (confirming m9's hub automaton
  independently), 18 at `Path6` (attained with ONE start token and 21 incidences), 26 at `Path7`
  and 21 at `Record52`.
-/
import Strips11.Laps
import Strips11.Path6

namespace Strips11
namespace M1Exc

open Strips11 M4Laps
open Strips11.Witness

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `pairs L` is the graph of a partial function: two incidences of a configuration on the same
variable coincide. -/
theorem pairs_fun {L : LConf V} {p q : ℕ × V} (hp : p ∈ LConf.pairs L)
    (hq : q ∈ LConf.pairs L) (h : p.2 = q.2) : p = q := by
  obtain ⟨t1, v1⟩ := p
  obtain ⟨t2, v2⟩ := q
  simp only at h
  subst h
  rw [mem_pairs] at hp hq
  obtain ⟨b1, hb1⟩ := hp
  obtain ⟨b2, hb2⟩ := hq
  rw [hb1] at hb2
  simp only [Option.some.injEq, Prod.mk.injEq] at hb2
  rw [hb2.2]

/-- A configuration that is exactly the goal configuration has at most `|goal|` incidences. -/
theorem pairs_card_le_goal (T : Task V) {L : LConf V} (h : IsGoal T L.val) :
    (LConf.pairs L).card ≤ T.goal.card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun p : ℕ × V => (⟨p.2, (L p.2).map Prod.fst |>.getD false⟩ : Lit V)) ?_ ?_
  · intro p hp
    obtain ⟨b, hb⟩ := mem_pairs.1 hp
    have hval : L.val p.2 = some b := by
      show (L p.2).map Prod.fst = some b
      rw [hb]; rfl
    have hgoal : (⟨p.2, b⟩ : Lit V) ∈ T.goal := (h p.2 b).1 hval
    have hfb : (⟨p.2, (L p.2).map Prod.fst |>.getD false⟩ : Lit V) = ⟨p.2, b⟩ := by
      rw [hb]; rfl
    show (⟨p.2, (L p.2).map Prod.fst |>.getD false⟩ : Lit V) ∈ T.goal
    rw [hfb]
    exact hgoal
  · intro p hp q hq heq
    have h2 : p.2 = q.2 := congrArg Lit.var heq
    exact pairs_fun hp hq h2

/-- The incidences of a legal run that ends at the goal configuration number at most
`n * |goal|`. -/
theorem pairsAll_card_le_mul_goal_card (T : Task V) (L : LConf V) (s : Script V)
    (hok : RunOk T L s) (hgoal : IsGoal T (lfinal L s).val) :
    (pairsAll L s).card ≤ Fintype.card V * T.goal.card := by
  classical
  have hsub := pairsAll_subset T L s hok
  have h1 : (pairsAll L s).card
      ≤ (LConf.labels (lfinal L s) ×ˢ (Finset.univ : Finset V)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_product] at h1
  simp only [Finset.card_univ] at h1
  have h2 : (LConf.labels (lfinal L s)).card ≤ T.goal.card := by
    unfold LConf.labels
    exact le_trans Finset.card_image_le (pairs_card_le_goal T hgoal)
  calc (pairsAll L s).card ≤ (LConf.labels (lfinal L s)).card * Fintype.card V := h1
    _ ≤ T.goal.card * Fintype.card V := Nat.mul_le_mul_right _ h2
    _ = Fintype.card V * T.goal.card := Nat.mul_comm _ _

/-- **The excess is bounded below by the distance deficit.**  For every legal labelled run from a
configuration agreeing with the initial state to the goal configuration,

    minLen T ≤ n * |goal| + (s.length - |pairsAll|),

i.e. `excess = s.length - |pairsAll| ≥ minLen T - n * |goal|`. -/
theorem minLen_le_mul_goal_card_add_excess {n : ℕ} (T : Task (Fin n)) (L : LConf (Fin n))
    (s : Script (Fin n)) (hok : RunOk T L s) (hstart : L.val.agrees T.init)
    (hgoal : IsGoal T (lfinal L s).val) :
    minLen T ≤ n * T.goal.card + (s.length - (pairsAll L s).card) := by
  classical
  have hplan : T.Solves (s.map Prod.fst) :=
    solves_of_tgRun hstart (runOk_toRun T L s hok) hgoal
  have hml : minLen T ≤ s.length := by
    have := minLen_le hplan
    simpa using this
  have hcard := pairsAll_card_le_mul_goal_card T L s hok hgoal
  rw [Fintype.card_fin] at hcard
  by_cases h : (pairsAll L s).card ≤ s.length
  · omega
  · have hzero : s.length - (pairsAll L s).card = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hzero]
    omega

/-- **`Path6` needs at least `9` excess in every legal run.**  `n = 6`, `|goal| = 5`,
`minLen = 39`, so `excess >= 39 - 6 * 5 = 9`. -/
theorem Path6_excess_ge_nine (L : LConf (Fin 6)) (s : Script (Fin 6))
    (hok : RunOk Path6.T L s) (hstart : L.val.agrees Path6.T.init)
    (hgoal : IsGoal Path6.T (lfinal L s).val) :
    9 ≤ s.length - (pairsAll L s).card := by
  have h := minLen_le_mul_goal_card_add_excess Path6.T L s hok hstart hgoal
  have hg : Path6.T.goal.card = 5 := Path6.T_goal_card
  have hm : minLen Path6.T = 39 := Path6.T_minLen
  rw [hg, hm] at h
  omega

#print axioms pairs_fun
#print axioms pairs_card_le_goal
#print axioms pairsAll_card_le_mul_goal_card
#print axioms minLen_le_mul_goal_card_add_excess
#print axioms Path6_excess_ge_nine

end M1Exc
end Strips11
