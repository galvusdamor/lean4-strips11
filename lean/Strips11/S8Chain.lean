/-
  **CHAIN LITERALS: the justification chain is a walk in the ACTION digraph on literals, and its
  laps are paid by the writes of its own variables.**
  swarm `smwf8s5kq`, member m8, direction d9 (`M2Swap`-canonical plans and the chain currency).

  ## What is new here

  The tree's chain theory (`Strips11.Justify`, `Strips11.M7Chain`, `Strips11.M9Laps`,
  `Strips11.M16Fiber`) is stated at the level of VARIABLES: `justR π i` is the first step after `i`
  that reads the variable written at `i` before that variable is written again; the chain through `i`
  is a path in the variable digraph, `lev π i` its length, `laps π i` its repeats.  The recorded
  structural fact is `Justify.justR_wvar_ne` (consecutive chain steps write different variables).

  This file adds the LITERAL level:

  * `pre_eq_eff_of_justR` (**§2**): if `justR π i = some j` then `pre (π j) = eff (π i)` **as
    literals**, not only as variables.  Mechanism: no write of the variable of `eff (π i)` occurs
    strictly between `i` and `j` (that is `Justify.nxt_min`), so by `Prov.run_write_val` the value
    written at `i` still holds at `j`, and `π j` reads it.  Hence a justification chain is a walk in
    the digraph on the `2n` literals whose edges are the task's actions
    (`chain_lit_walk`, **§6**).  Validity alone suffices; no shortness, no `NoSelf`.
  * `chainStep` and `chainStep_inj` (**§3**): the chain as a list of steps, positions strictly
    increasing (`rIter_index_ge`).
  * `lev_le_sum_wcnt`, `laps_le_sum_wcnt`, `laps_add_card_le_sum_wcnt` (**§4**): a chain writes each
    of its variables no more often than the plan does, so
    `lev π i ≤ Σ_{u ∈ chain vars} wcnt π u` and `laps π i + #(chain vars) ≤ Σ_{u ∈ chain vars} wcnt π u`.
  * `chain_lit_multiplicity` (**§5**): on a shortest plan the chain visits a fixed literal `(u,b)`
    at most `1 + #(writes of the opposite literal (u,!b))` times — the value-refined payment of chain
    laps, via `M5Stay.wcntV_balanced_of_shortest`.
  * `polyPlans_of_chain_wcnt` (**§7**): a new sufficient condition for `Witness.PolyPlans` in the
    "support" currency — if every justification chain of every shortest plan of every `NoSelf` task
    has its visited variables written at most `C·n` times in total, then `PolyPlans` holds.

  ## Computation (labelled: computation, not a theorem)

  Exact BFS on the certified engine family (hub of 5 cells + track of `L = n−5` cells, goal = the
  farthest state, i.e. `EngCert9..12`'s task generalised; the transcription reproduces the tree's
  machine-checked `EngCert10.T_minLen = 80`).  One shortest plan per `n`, exact geodesic BFS,
  no search truncation; `n = 6..15`:

  ```
   n      minLen  (n^2+11n−50)/2   max lev = max wcnt   laps(chain 0)   Σ laps over deepest (v,·)-chains, v=4
   6          26        26                11                4                11
   7          38        38                15                8                17
   8          51        51                19                12               23
   9          65        65                23               16               29
  10          80        80                27               20               35
  11          96        96                31               24               41
  12         113       113                35               28               47
  13         131       131                39               32               53
  14         150       150                43               36               59
  15         170       170                47               40               65
  ```

  Consequences for the brief's targets (this is the dataset T1 is quoted from):
  * the sum of laps over the deepest `(v,terminal)` chains of the plan is **`6n − 25`** at every
    `n = 6..15` for `v = 4`, with the deepest representative unique in every fibre (no tie, so the
    value does not depend on the choice of `G`).  So the ratio tends to `6`, and **`c = 4` is FALSE
    for this family from `n = 13`** (`53 > 4·13`), `c = 5` from `n = 26`; `c = 6` holds
    (`6n − 25 ≤ 6n`).  The brief's own table `5,17,17,29,29,41,41,53` already contains the
    refutation of `c = 4` at its last entry (`53 > 52`).
  * `laps` of the deepest chain is `4n − 16` and `lev = wcnt = 4n − 13`, as recorded.
  * `chain_lit_multiplicity` is **tight** on `EngCert10`: the chain through step 0 writes
    `(4,true)` 14 times while the plan writes `(4,false)` 13 times, so `14 = 1 + 13`.
  * `laps_add_card_le_sum_wcnt` on `EngCert10`: `24 + 3 ≤ 53` (the chain's support `{1,2,4}` is
    written 53 times).

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`.
-/
import Strips11.P4nFinal
import Strips11.Prov
import Strips11.M5Stay
import Strips11.M16Fiber
import Strips11.M9Laps
import Strips11.M2Swap

set_option maxHeartbeats 1000000

namespace Strips11
namespace S8Chain

open Strips11.Justify

variable {n : ℕ}

/-! ### §1  The prefix-state toolkit -/

/-- The state reached at time `j` satisfies the precondition of step `j`. -/
theorem sat_at_index {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {j : Fin π.length} :
    (run T.init (π.take j.1)).Sat (π[j.1]'j.2).pre := by
  have hdec : π = π.take j.1 ++ (π[j.1]'j.2) :: π.drop (j.1 + 1) := by
    rw [← List.drop_eq_getElem_cons j.2]
    exact (List.take_append_drop j.1 π).symm
  rw [hdec] at hval
  obtain ⟨-, hval2⟩ := (Bounds.valid_append T T.init (π.take j.1)
    ((π[j.1]'j.2) :: π.drop (j.1 + 1))).1 hval
  exact hval2.2.1

/-- The value of the variable written at `i` is still `eff.val` at any time strictly between `i`
and the next write of that variable. -/
theorem run_take_eq_eff_val {s : State (Fin n)} {π : List (Action (Fin n))} {i j : ℕ} (hij : i < j)
    (_hj : j ≤ π.length) (hi : i < π.length)
    (hβ : ∀ z ∈ (π.drop (i + 1)).take (j - (i + 1)), z.eff.var ≠ (π[i]'hi).eff.var) :
    run s (π.take j) (π[i]'hi).eff.var = (π[i]'hi).eff.val := by
  have h2 : (π.take j).take i = π.take i := by
    rw [List.take_take, inf_eq_left.mpr (by omega : i ≤ j)]
  have h3 : (π.take j).drop i = π[i] :: (π.drop (i + 1)).take (j - (i + 1)) := by
    rw [List.drop_take, List.drop_eq_getElem_cons hi,
      show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons]
  have htake : π.take j
      = π.take i ++ (π[i]'hi) :: (π.drop (i + 1)).take (j - (i + 1)) := by
    calc π.take j = (π.take j).take i ++ (π.take j).drop i :=
          (List.take_append_drop i (π.take j)).symm
      _ = _ := by rw [h2, h3]
  rw [htake]
  exact Prov.run_write_val rfl hβ

/-! ### §2  Consecutive chain steps are action-joined at the LITERAL level -/

/-- **THE CHAIN IS A WALK IN THE ACTION DIGRAPH ON LITERALS.**  If `j = justR π i` then the literals
satisfy `pre (π j) = eff (π i)` — not only on the variable (`Justify.justR_wvar_ne`), but on the
VALUE as well.  Consequently every step of a justification chain applies an action whose
precondition is exactly the literal written by the previous step of the chain, i.e. the chain is a
walk in the digraph on the `2n` literals whose edges are the task's actions.

Only validity of the plan is needed; no shortness, no `NoSelf`. -/
theorem pre_eq_eff_of_justR {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) {i j : Fin π.length} (h : justR π i = some j) :
    (π[j.1]'j.2).pre = (π[i.1]'i.2).eff := by
  obtain ⟨hij, hlt, hpre⟩ := justR_spec h
  have hvar : (π[j.1]'j.2).pre.var = (π[i.1]'i.2).eff.var := by
    have h1 := preAt_getElem (π := π) j.2
    rw [h1] at hpre
    exact Option.some.inj hpre
  have hβ : ∀ z ∈ (π.drop (i.1 + 1)).take (j.1 - (i.1 + 1)),
      z.eff.var ≠ (π[i.1]'i.2).eff.var := by
    intro z hz hzv
    obtain ⟨k, h1, h2, h3⟩ := exists_index_of_mem_take_drop (π := π)
      (i := i.1) (j := j.1) hz
    have hk : k < π.length := (List.getElem?_eq_some_iff.mp h3).choose
    have heff : effAt π k = some (wvar π i) := by
      show Option.map (fun a => a.eff.var) (π[k]?) = some (π[i.1]'i.2).eff.var
      rw [h3]; simp only [Option.map_some]; exact congrArg some hzv
    exact nxt_min π i h1 (by omega) heff
  have hstate : run T.init (π.take j.1) (π[i.1]'i.2).eff.var = (π[i.1]'i.2).eff.val :=
    run_take_eq_eff_val hij (by omega) i.2 hβ
  have hsat := sat_at_index (T := T) hsol.1 (π := π) (j := j)
  have hvalA : (π[j.1]'j.2).pre.val = (π[i.1]'i.2).eff.val := by
    rw [← hsat, hvar, hstate]
  show (⟨(π[j.1]'j.2).pre.var, (π[j.1]'j.2).pre.val⟩ : Lit (Fin n))
      = ⟨(π[i.1]'i.2).eff.var, (π[i.1]'i.2).eff.val⟩
  rw [Lit.mk.injEq]
  exact ⟨hvar, hvalA⟩


/-! ### §3  The chain as a list of steps -/

/-- The step at position `k` of the justification chain through `i`. -/
noncomputable def chainStep (π : List (Action (Fin n))) (i : Fin π.length)
    (k : Fin (lev π i)) : Fin π.length :=
  (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))

/-- Its defining property. -/
theorem chainStep_spec (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    rIter π k.1 i = some (chainStep π i k) := by
  cases h : rIter π k.1 i with
  | none => exact absurd h (lev_min π i k.2)
  | some t =>
      show some t = some (chainStep π i k)
      congr 1
      exact (M7Chain.Option.get_eq h _).symm

/-- `chainVars` is the variable sequence of the chain in step form. -/
theorem chainVars_eq_ofFn (π : List (Action (Fin n))) (i : Fin π.length) :
    chainVars π i = List.ofFn (fun k : Fin (lev π i) => wvar π (chainStep π i k)) := rfl

/-- Chain indices strictly increase. -/
theorem rIter_index_ge (π : List (Action (Fin n))) :
    ∀ (k : ℕ) {i j : Fin π.length}, rIter π k i = some j → i.1 + k ≤ j.1
  | 0, i, j, h => by
      rw [rIter_zero, Option.some.injEq] at h
      subst h; simp
  | k + 1, i, j, h => by
      rw [rIter_succ] at h
      obtain ⟨a, ha, hja⟩ := Option.bind_eq_some_iff.mp h
      have h1 := rIter_index_ge π k ha
      have h2 := justR_spec hja
      omega

/-- **Chain positions move strictly to the right.** -/
theorem chainStep_strictMono (π : List (Action (Fin n))) (i : Fin π.length)
    {k k' : Fin (lev π i)} (h : k.1 < k'.1) : (chainStep π i k).1 < (chainStep π i k').1 := by
  have horb : rIter π (k'.1 - k.1) (chainStep π i k) = some (chainStep π i k') := by
    have h1 : rIter π k'.1 i = (rIter π k.1 i).bind (rIter π (k'.1 - k.1)) := by
      rw [← rIter_add, show k.1 + (k'.1 - k.1) = k'.1 by omega]
    rw [chainStep_spec π i k, chainStep_spec π i k'] at h1
    simpa using h1.symm
  have h2 := rIter_index_ge π (k'.1 - k.1) horb
  omega

/-- **The chain never visits a step twice**: distinct chain positions are distinct steps. -/
theorem chainStep_inj (π : List (Action (Fin n))) (i : Fin π.length) :
    Function.Injective (chainStep π i) := by
  intro k k' h
  by_contra hne
  rcases lt_trichotomy k.1 k'.1 with h' | h' | h'
  · have h2 := chainStep_strictMono π i h'
    rw [h] at h2
    omega
  · exact absurd (Fin.ext h') hne
  · have h2 := chainStep_strictMono π i h'
    rw [h] at h2
    omega

/-! ### §4  The chain length is at most the number of writes of the chain's variables -/

/-- The fibre of the chain over a variable: the chain positions that write `u`.  Its cardinality is
`(chainVars π i).count u` (`M7Chain.count_ofFn_eq_card`). -/
theorem fiber_chain_le_wcnt (π : List (Action (Fin n))) (i : Fin π.length) (u : Fin n) :
    (Finset.univ.filter (fun k : Fin (lev π i) => wvar π (chainStep π i k) = u)).card
      ≤ M2Delta.wcnt π u := by
  rw [M7Chain.wcnt_eq_card π u]
  refine Finset.card_le_card_of_injOn (fun k => chainStep π i k) ?_ ?_
  · intro k hk
    simpa using hk
  · intro k _ k' _ hkk
    exact chainStep_inj π i hkk

/-- **THE CHAIN LENGTH IS PAID BY THE WRITES OF ITS OWN VARIABLES.**
`lev π i ≤ wcnt (chain vars)`: the chain writes each of its variables at most as often as the plan
does.  Whatever bounds the writes of the chain's variables bounds the depth. -/
theorem lev_le_sum_wcnt (π : List (Action (Fin n))) (i : Fin π.length) :
    lev π i ≤ ∑ u ∈ (chainVars π i).dedup.toFinset, M2Delta.wcnt π u := by
  classical
  have hmaps : Set.MapsTo (fun k : Fin (lev π i) => wvar π (chainStep π i k))
      (↑(Finset.univ : Finset (Fin (lev π i)))) (↑((chainVars π i).dedup.toFinset)) := by
    intro k _
    exact Finset.mem_coe.mpr (by
      rw [List.mem_toFinset, List.mem_dedup, chainVars_eq_ofFn]
      exact List.mem_ofFn.mpr ⟨k, rfl⟩)
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_fin] at hfib
  rw [hfib]
  exact Finset.sum_le_sum (fun u _ => fiber_chain_le_wcnt π i u)

/-- A variable on the chain is written at least once by the plan. -/
theorem one_le_wcnt_of_mem_dedup (π : List (Action (Fin n))) (i : Fin π.length) {u : Fin n}
    (hu : u ∈ (chainVars π i).dedup) : 1 ≤ M2Delta.wcnt π u := by
  rw [List.mem_dedup, chainVars_eq_ofFn, List.mem_ofFn] at hu
  obtain ⟨k, hk⟩ := hu
  have hmem : k ∈ Finset.univ.filter (fun k : Fin (lev π i) => wvar π (chainStep π i k) = u) := by
    simp [hk]
  have h1 : 1 ≤ (Finset.univ.filter (fun k : Fin (lev π i) => wvar π (chainStep π i k) = u)).card :=
    Finset.card_pos.mpr ⟨k, hmem⟩
  exact le_trans h1 (fiber_chain_le_wcnt π i u)

/-- **THE LAP BOUND PAID BY THE CHAIN'S OWN VARIABLES.**  The laps of a justification chain are at
most the total number of writes of the variables the chain visits.  (`Justify.lev_le_n_add_laps`
turns any bound on this sum into a depth bound.) -/
theorem laps_le_sum_wcnt (π : List (Action (Fin n))) (i : Fin π.length) :
    laps π i ≤ ∑ u ∈ (chainVars π i).dedup.toFinset, M2Delta.wcnt π u := by
  classical
  have h1 : lev π i ≤ ∑ u ∈ (chainVars π i).dedup.toFinset, M2Delta.wcnt π u := lev_le_sum_wcnt π i
  have h2 : laps π i ≤ lev π i := Nat.sub_le _ _
  exact le_trans h2 h1


/-! ### §5  The value-refined chain multiplicity: values alternate along the writes of a variable -/

/-- Two descriptions of "the action writes the literal `(u,b)`". -/
theorem eff_eq_iff (a : Action (Fin n)) (u : Fin n) (b : Bool) :
    (a.eff = (⟨u, b⟩ : Lit (Fin n))) ↔ (a.eff.var = u ∧ a.eff.val = b) := by
  obtain ⟨v', b'⟩ := a.eff
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have h1' : v' = u := h1
    have h2' : b' = b := h2
    subst h1'; subst h2'; rfl

/-- **The value-refined write counter in index form**: `wcntV π u b` is the number of steps whose
effect literal is exactly `(u,b)`. -/
theorem wcntV_eq_card (π : List (Action (Fin n))) (u : Fin n) (b : Bool) :
    Prov.wcntV π u b
      = (Finset.univ.filter (fun i : Fin π.length =>
          (π[i.1]'i.2).eff = (⟨u, b⟩ : Lit (Fin n)))).card := by
  have h1 : Prov.wcntV π u b
      = π.countP (fun a => decide (a.eff = (⟨u, b⟩ : Lit (Fin n)))) := by
    rw [Prov.wcntV, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro a _
    by_cases hab : a.eff = (⟨u, b⟩ : Lit (Fin n))
    · simp [hab]
    · have h2 : ¬ (a.eff.var = u ∧ a.eff.val = b) := fun h => hab ((eff_eq_iff a u b).mpr h)
      simp [hab, h2]
  rw [h1, M7Chain.countP_eq_sum_fin]
  simp only [decide_eq_true_eq]
  rw [Finset.sum_boole]
  simp

/-- Chain steps writing a fixed literal inject into the plan's steps writing it. -/
theorem fiber_lit_le_wcntV (π : List (Action (Fin n))) (i : Fin π.length) (u : Fin n) (b : Bool) :
    (Finset.univ.filter (fun k : Fin (lev π i) =>
        (π[(chainStep π i k).1]'(chainStep π i k).2).eff = (⟨u, b⟩ : Lit (Fin n)))).card
      ≤ Prov.wcntV π u b := by
  rw [wcntV_eq_card]
  refine Finset.card_le_card_of_injOn (fun k => chainStep π i k) ?_ ?_
  · intro k hk
    simpa using hk
  · intro k _ k' _ hkk
    exact chainStep_inj π i hkk

/-- **THE VALUE-REFINED CHAIN MULTIPLICITY LAW.**  On a shortest plan, the chain visits a fixed
literal `(u,b)` at most `1 + #(writes of the OPPOSITE literal (u, !b))` times.  Reason: consecutive
writes of a variable alternate in value (`M5Stay.wcntV_balanced_of_shortest`), so the chain's `(u,b)`
steps are paid by the plan's `(u,!b)` writes. -/
theorem chain_lit_multiplicity {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (i : Fin π.length) (u : Fin n) (b : Bool) :
    (Finset.univ.filter (fun k : Fin (lev π i) =>
        (π[(chainStep π i k).1]'(chainStep π i k).2).eff = (⟨u, b⟩ : Lit (Fin n)))).card
      ≤ 1 + Prov.wcntV π u (!b) := by
  have h1 := fiber_lit_le_wcntV π i u b
  obtain ⟨h2, h3⟩ := M5Stay.wcntV_balanced_of_shortest (T := T) hsol hlen (v := u)
  have h4 : Prov.wcntV π u b ≤ 1 + Prov.wcntV π u (!b) := by
    cases b
    · simpa [Nat.add_comm] using h3
    · simpa [Nat.add_comm] using h2
  exact le_trans h1 h4


/-! ### §6  The chain is a walk in the action digraph -/

/-- Consecutive chain steps are related by `justR`. -/
theorem chainStep_succ_justR (π : List (Action (Fin n))) (i : Fin π.length)
    (k : Fin (lev π i)) (hk : k.1 + 1 < lev π i) :
    justR π (chainStep π i k) = some (chainStep π i ⟨k.1 + 1, hk⟩) := by
  have h1 : rIter π (k.1 + 1) i = (rIter π k.1 i).bind (justR π) := rIter_succ π k.1 i
  rw [chainStep_spec π i ⟨k.1 + 1, hk⟩, chainStep_spec π i k] at h1
  simpa using h1.symm

/-- **THE CHAIN'S LITERAL WALK.**  Consecutive steps of a justification chain satisfy
`pre (next) = eff (previous)` as literals.  So the chain is a walk in the digraph whose vertices are
the `2n` literals and whose edges are the task's actions. -/
theorem chain_lit_walk {T : Task (Fin n)} {π : List (Action (Fin n))} (hsol : T.Solves π)
    (i : Fin π.length) (k : Fin (lev π i)) (hk : k.1 + 1 < lev π i) :
    (π[(chainStep π i ⟨k.1 + 1, hk⟩).1]'(chainStep π i ⟨k.1 + 1, hk⟩).2).pre
      = (π[(chainStep π i k).1]'(chainStep π i k).2).eff :=
  pre_eq_eff_of_justR hsol (chainStep_succ_justR π i k hk)

/-! ### §7  Laps are paid by the writes of the chain's variables -/

/-- **`laps + #(chain variables) ≤ #(writes of the chain's variables)`.**  This is
`lev = distinct + laps` combined with `lev_le_sum_wcnt`; it is the form in which a bound on the
writes of a chain's support becomes a bound on its laps. -/
theorem laps_add_card_le_sum_wcnt (π : List (Action (Fin n))) (i : Fin π.length) :
    laps π i + (chainVars π i).dedup.length
      ≤ ∑ u ∈ (chainVars π i).dedup.toFinset, M2Delta.wcnt π u := by
  have h1 : lev π i = (chainVars π i).dedup.length + laps π i := lev_eq_distinct_add_laps π i
  have h2 : lev π i ≤ ∑ u ∈ (chainVars π i).dedup.toFinset, M2Delta.wcnt π u := lev_le_sum_wcnt π i
  omega

/-- **THE CHAIN-SUPPORT CURRENCY IS SUFFICIENT FOR `PolyPlans`.**  If every justification chain of
every shortest plan of every `NoSelf` task has its visited variables written at most `C·n` times in
total, then `PolyPlans` holds.  (`M9Laps.polyPlans_of_lev_linear` plus `lev_le_sum_wcnt`.)  This is a
new sufficient condition in the lap currency: it asks for a bound on the SUPPORT of a chain, not on
the chain itself. -/
theorem polyPlans_of_chain_wcnt (C : ℕ)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T →
      ∀ i : Fin π.length,
        ∑ u ∈ (chainVars π i).dedup.toFinset, M2Delta.wcnt π u ≤ C * n) :
    Witness.PolyPlans :=
  M9Laps.polyPlans_of_lev_linear C (fun n hn T hT π hπ hlen i =>
    le_trans (lev_le_sum_wcnt π i) (h n hn T hT π hπ hlen i))



/-! ### Audit: axiom footprint of every declaration of this file -/

#print axioms Strips11.S8Chain.sat_at_index
#print axioms Strips11.S8Chain.run_take_eq_eff_val
#print axioms Strips11.S8Chain.pre_eq_eff_of_justR
#print axioms Strips11.S8Chain.chainStep_spec
#print axioms Strips11.S8Chain.chainVars_eq_ofFn
#print axioms Strips11.S8Chain.rIter_index_ge
#print axioms Strips11.S8Chain.chainStep_strictMono
#print axioms Strips11.S8Chain.chainStep_inj
#print axioms Strips11.S8Chain.fiber_chain_le_wcnt
#print axioms Strips11.S8Chain.lev_le_sum_wcnt
#print axioms Strips11.S8Chain.one_le_wcnt_of_mem_dedup
#print axioms Strips11.S8Chain.laps_le_sum_wcnt
#print axioms Strips11.S8Chain.eff_eq_iff
#print axioms Strips11.S8Chain.wcntV_eq_card
#print axioms Strips11.S8Chain.fiber_lit_le_wcntV
#print axioms Strips11.S8Chain.chain_lit_multiplicity
#print axioms Strips11.S8Chain.chainStep_succ_justR
#print axioms Strips11.S8Chain.chain_lit_walk
#print axioms Strips11.S8Chain.laps_add_card_le_sum_wcnt
#print axioms Strips11.S8Chain.polyPlans_of_chain_wcnt

end S8Chain
end Strips11
