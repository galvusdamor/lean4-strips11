import StripsOneOne.MXAdditiveProbe
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Re-interleaving across a cut; bridges and forests (interleaving–deletion probe, HANDOFF.md §47)

The deletion barrier (`MXAdditiveProbe.lean`) shows that deletion-free runs can be exponentially
long.  The remaining freedom is **re-interleaving**: two runs are *walk-equivalent* (`WalkEq`) if
they start alike and every token makes the same sequence of moves (`walkOf`).  The
interleaving–deletion conjecture asks for a polynomial bound on runs all of whose walk-equivalent
runs are deletion-free (`WDelFree`).  Cheapest runs are `WDelFree` (`IsShortest.wDelFree`: a
walk-equivalent run has the same end point, `conf_end_walk`, and the same cost,
`nMoves_eq_sum_walk`).

**The split run** (the tool that produces non-alternating re-interleavings).
* `sconf`, `sstep`: given a run, a token set `A` and times `p ≤ q`, replay the run up to `p`, then
  the moves of `A`-tokens in `[p, q)` (the other tokens frozen at time `p`), then the moves of the
  other tokens in `[p, q)` (the `A`-tokens frozen at time `q`), then the rest.  Stutters keep the
  clocks aligned: the split run has length `L + (q - p)`.
* `split_walkEq`: the split run is walk-equivalent to the run.
* **`split_run`**: it is a valid run with the same end points, provided no `A`-move in `[p, q)`
  enters the twin of a state held by a non-`A` token at time `p`, and no non-`A` move in `[p, q)`
  enters the twin of a state held by an `A` token at time `q`.  Only the states at the two times
  matter; the lock orders across the cut may change completely.
* `split_of_closed`: these conditions hold if the complement of `A` is *closed* at `p` (no non-`A`
  token sits on a state whose twin is owned in `A`, `OutClosed`) and `A` is closed at `q`
  (`InClosed`).
* `split_not_delFree_A`, `split_not_delFree_B`: a return of a token inside its phase without a
  competing entry from its own side is a covering single-token window of the split run.
* **`cut_once`** (box lemma), `cut_once'`: in a `WDelFree` run, if one side of the cut is closed
  at `p` and the other side at `q ≥ p`, no token returns (with a move in between) to an interface
  state within `[p, q]`.  `box_card`: each interface state is entered at most once in `[p, q)`.
* `DelFree.closed_repeat`: `closed_no_repeat` for deletion-free runs.

**Bridges and forests.**
* `IsLockBridge I A z u`: every twin pair across the cut `A` joins `z ∈ A` and `u ∉ A`;
  `bstates I z u`: the states of `z` twinned with states of `u`.
* `ll_card`: entries that end with both `z` and `u` on bridge states never repeat the pair of
  states (closed pair `{z, u}`); `entIn_twin_le`, `alt_card`: twin alternation for counts from the
  return property.
* **`lockBridge_bound`**: in a `WDelFree` run, `z` and `u` enter their bridge states at most
  `2 r_z r_u + 2 r_z + 2 r_u + 2` times.  Proof: a bridge side is closed exactly when its end token
  is off the bridge states; between closed times of the two sides `box_card` applies, entries that
  end with both ends on bridge states are closed pairs, and if one side is never closed every entry
  of the other end token ends in a closed pair and `alt_card` bounds the rest.
* **`forest_bound`**: if every pair of tokens sharing a lock is a bridge (forest token graph), a
  `WDelFree` run has at most `m + k² (2m² + 4m + 2)` moves: **the interleaving–deletion conjecture
  holds for forest token graphs** (free states are entered at most once by the return property).
  `forest_shortest`: the same bound for cheapest runs.

**Paper (report of 2026-11-03).**  The conjecture reduces to 2-edge-connected token graphs (bridge
traffic is bounded by `lockBridge_bound`; between consecutive entries of a 2-edge-connected component's
tokens into bridge or free states its internal moves form an independent sub-run).  The open core
is the 2-edge-connected case, where "both sides of a cut are open" no longer means "closed pair".
-/

namespace MX

variable {k m : ℕ}

/-! ### Walks and walk-equivalence -/

/-- The target of a step if it is a move of `z`. -/
def tgtOf (z : Fin k) : Option (Fin k × Fin m) → Option (Fin m)
  | some (i, s) => if i = z then some s else none
  | none => none

/-- The walk of `z`: the targets of its moves among the first `L` steps, in order. -/
def walkOf (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (z : Fin k) : List (Fin m) :=
  (List.range L).filterMap (fun t => tgtOf z (o t))

/-- Walk-equivalence: the same start, and every token makes the same sequence of moves. -/
def WalkEq (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (conf' : ℕ → Conf k m) (o' : ℕ → Option (Fin k × Fin m)) (L' : ℕ) : Prop :=
  conf' 0 = conf 0 ∧ ∀ z, walkOf o' L' z = walkOf o L z

/-- Every run walk-equivalent to the given one is deletion-free. -/
def WDelFree (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    Prop :=
  ∀ conf' o' L', IsRun I conf' o' L' → WalkEq conf o L conf' o' L' → DelFree I conf' o' L'

/-- A run is walk-equivalent to itself. -/
lemma walkEq_refl (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    WalkEq conf o L conf o L := ⟨rfl, fun _ => rfl⟩

/-- `WDelFree` runs are deletion-free. -/
lemma WDelFree.delFree {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (hw : WDelFree I conf o L) (h : IsRun I conf o L) : DelFree I conf o L :=
  hw conf o L h (walkEq_refl conf o L)

/-! ### Walks determine the end point and the cost; cheapest runs are `WDelFree` -/

lemma walkOf_succ (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (z : Fin k) :
    walkOf o (L + 1) z = walkOf o L z ++ (tgtOf z (o L)).toList := by
  unfold walkOf
  rw [List.range_succ, List.filterMap_append]
  cases hz : tgtOf z (o L) <;> simp [hz]

/-- The end point of a run is determined by the start and the walks. -/
lemma conf_end_walk {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} :
    ∀ {L : ℕ}, IsRun I conf o L → ∀ z, conf L z = ((walkOf o L z).getLast?).getD (conf 0 z)
  | 0, _, z => by simp [walkOf]
  | L + 1, h, z => by
    have ih := conf_end_walk (L := L) (fun t ht => h t (by omega)) z
    have hmv := h L (by omega)
    rw [walkOf_succ]
    cases hot : o L with
    | none =>
      rw [hot] at hmv
      simp only [tgtOf, Option.toList_none, List.append_nil]
      rw [hmv, ih]
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hmv
      by_cases hiz : i = z
      · subst hiz
        simp only [tgtOf, ite_true, Option.toList_some, List.getLast?_append,
          List.getLast?_singleton]
        rw [hmv.2, Function.update_self]
        simp
      · simp only [tgtOf, hiz, ite_false, Option.toList_none, List.append_nil]
        rw [hmv.2, Function.update_of_ne (Ne.symm hiz), ih]

lemma nMoves_succ' (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    nMoves o (L + 1) = nMoves o L + (if o L = none then 0 else 1) := by
  classical
  unfold nMoves
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : o L = none
  · simp [h]
  · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
    simp [h]

/-- The cost of a run is the total length of its walks. -/
lemma nMoves_eq_sum_walk (o : ℕ → Option (Fin k × Fin m)) :
    ∀ L, nMoves o L = ∑ z : Fin k, (walkOf o L z).length
  | 0 => by simp [nMoves, walkOf]
  | L + 1 => by
    rw [nMoves_succ', nMoves_eq_sum_walk o L]
    simp only [walkOf_succ, List.length_append, Finset.sum_add_distrib]
    congr 1
    cases hot : o L with
    | none => simp [tgtOf]
    | some st =>
      obtain ⟨i, s⟩ := st
      simp only [tgtOf, reduceCtorEq, ite_false]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ i) h

/-- **Cheapest runs are walk-deletion-free**: a walk-equivalent run has the same end points and
the same cost, so it is cheapest as well. -/
theorem IsShortest.wDelFree {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) : WDelFree I conf o L := by
  intro conf' o' L' h' hweq
  apply IsShortest.delFree
  refine ⟨h', fun N hN => ?_⟩
  have hend : conf' L' = conf L := by
    funext z
    rw [conf_end_walk h' z, conf_end_walk h.1 z, hweq.2 z, hweq.1]
  have hcost : nMoves o' L' = nMoves o L := by
    rw [nMoves_eq_sum_walk, nMoves_eq_sum_walk]
    exact Finset.sum_congr rfl (fun z _ => by rw [hweq.2 z])
  rw [hcost]
  exact h.2 N (by rw [← hweq.1, ← hend]; exact hN)

/-! ### The split run -/

section Split

variable (A : Finset (Fin k)) (p q : ℕ)

/-- The clock of token `z` in the split run: `A`-tokens follow the run up to `q`, wait during the
second phase and then follow the run with delay `q - p`; the other tokens wait during the first
phase. -/
def sTime (z : Fin k) (t : ℕ) : ℕ :=
  if z ∈ A then (if t ≤ q then t else if t ≤ q + (q - p) then q else t - (q - p))
  else (if t ≤ p then t else if t ≤ q then p else t - (q - p))

/-- The configurations of the split run. -/
def sconf (conf : ℕ → Conf k m) (t : ℕ) : Conf k m := fun z => conf (sTime A p q z t) z

/-- Keep only moves of `A`-tokens. -/
def aPart : Option (Fin k × Fin m) → Option (Fin k × Fin m)
  | some (i, s) => if i ∈ A then some (i, s) else none
  | none => none

/-- Keep only moves of the other tokens. -/
def bPart : Option (Fin k × Fin m) → Option (Fin k × Fin m)
  | some (i, s) => if i ∈ A then none else some (i, s)
  | none => none

/-- The steps of the split run. -/
def sstep (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) : Option (Fin k × Fin m) :=
  if t < p then o t
  else if t < q then aPart A (o t)
  else if t < q + (q - p) then bPart A (o (t - (q - p)))
  else o (t - (q - p))

end Split

section SplitLemmas

variable {A : Finset (Fin k)} {p q : ℕ}

lemma sTime_A_le {z : Fin k} (hz : z ∈ A) {t : ℕ} (ht : t ≤ q) : sTime A p q z t = t := by
  unfold sTime; rw [ite_eq_left hz, ite_eq_left ht]

lemma sTime_A_mid {z : Fin k} (hz : z ∈ A) {t : ℕ} (h1 : q ≤ t) (h2 : t ≤ q + (q - p)) :
    sTime A p q z t = q := by
  unfold sTime; rw [ite_eq_left hz]; split_ifs <;> omega

lemma sTime_A_post {z : Fin k} (hz : z ∈ A) {t : ℕ} (h : q + (q - p) ≤ t) :
    sTime A p q z t = t - (q - p) := by
  unfold sTime; rw [ite_eq_left hz]; split_ifs <;> omega

lemma sTime_B_le {z : Fin k} (hz : z ∉ A) {t : ℕ} (ht : t ≤ p) : sTime A p q z t = t := by
  unfold sTime; rw [ite_eq_right hz, ite_eq_left ht]

lemma sTime_B_mid {z : Fin k} (hz : z ∉ A) {t : ℕ} (h1 : p ≤ t) (h2 : t ≤ q) :
    sTime A p q z t = p := by
  unfold sTime; rw [ite_eq_right hz]; split_ifs <;> omega

lemma sTime_B_post {z : Fin k} (hz : z ∉ A) (hpq : p ≤ q) {t : ℕ} (h : q ≤ t) :
    sTime A p q z t = t - (q - p) := by
  unfold sTime; rw [ite_eq_right hz]; split_ifs <;> omega

/-- Before `p` the split run is the run. -/
lemma sconf_pre (hpq : p ≤ q) (conf : ℕ → Conf k m) {t : ℕ} (ht : t ≤ p) :
    sconf A p q conf t = conf t := by
  funext z
  unfold sconf
  by_cases hz : z ∈ A
  · rw [sTime_A_le hz (by omega)]
  · rw [sTime_B_le hz ht]

/-- First phase: `A`-tokens as in the run, the others frozen at `p`. -/
lemma sconf_phaseA (conf : ℕ → Conf k m) {t : ℕ} (h1 : p ≤ t) (h2 : t ≤ q) (z : Fin k) :
    sconf A p q conf t z = if z ∈ A then conf t z else conf p z := by
  unfold sconf
  by_cases hz : z ∈ A
  · rw [ite_eq_left hz, sTime_A_le hz h2]
  · rw [ite_eq_right hz, sTime_B_mid hz h1 h2]

/-- Second phase: `A`-tokens frozen at `q`, the others as in the run, delayed by `q - p`. -/
lemma sconf_phaseB (hpq : p ≤ q) (conf : ℕ → Conf k m) {t : ℕ} (h1 : p ≤ t) (h2 : t ≤ q)
    (z : Fin k) :
    sconf A p q conf (t + (q - p)) z = if z ∈ A then conf q z else conf t z := by
  unfold sconf
  by_cases hz : z ∈ A
  · rw [ite_eq_left hz, sTime_A_mid hz (by omega) (by omega)]
  · rw [ite_eq_right hz, sTime_B_post hz hpq (by omega)]
    congr 1; omega

/-- After the two phases the split run is the run, delayed by `q - p`. -/
lemma sconf_post (hpq : p ≤ q) (conf : ℕ → Conf k m) {t : ℕ} (h : q + (q - p) ≤ t) :
    sconf A p q conf t = conf (t - (q - p)) := by
  funext z
  unfold sconf
  by_cases hz : z ∈ A
  · rw [sTime_A_post hz h]
  · rw [sTime_B_post hz hpq (by omega)]

lemma sstep_pre (o : ℕ → Option (Fin k × Fin m)) {t : ℕ} (ht : t < p) :
    sstep A p q o t = o t := by
  unfold sstep; rw [ite_eq_left ht]

lemma sstep_phaseA (o : ℕ → Option (Fin k × Fin m)) {t : ℕ} (h1 : p ≤ t) (h2 : t < q) :
    sstep A p q o t = aPart A (o t) := by
  unfold sstep; rw [ite_eq_right (by omega), ite_eq_left h2]

lemma sstep_phaseB (o : ℕ → Option (Fin k × Fin m)) {t : ℕ} (h1 : p ≤ t) (h2 : t < q) :
    sstep A p q o (t + (q - p)) = bPart A (o t) := by
  unfold sstep
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2; omega

lemma sstep_post (hpq : p ≤ q) (o : ℕ → Option (Fin k × Fin m)) {t : ℕ}
    (h : q + (q - p) ≤ t) :
    sstep A p q o t = o (t - (q - p)) := by
  unfold sstep; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma tgtOf_aPart {z : Fin k} (x : Option (Fin k × Fin m)) :
    tgtOf z (aPart A x) = if z ∈ A then tgtOf z x else none := by
  rcases x with _ | ⟨i, s⟩
  · simp [aPart, tgtOf]
  · by_cases hi : i ∈ A <;> by_cases hz : z ∈ A <;> by_cases hiz : i = z <;>
      simp_all [aPart, tgtOf]

lemma tgtOf_bPart {z : Fin k} (x : Option (Fin k × Fin m)) :
    tgtOf z (bPart A x) = if z ∈ A then none else tgtOf z x := by
  rcases x with _ | ⟨i, s⟩
  · simp [bPart, tgtOf]
  · by_cases hi : i ∈ A <;> by_cases hz : z ∈ A <;> by_cases hiz : i = z <;>
      simp_all [bPart, tgtOf]

end SplitLemmas

lemma range'_glue {s a t b : ℕ} (h : t = s + a) :
    List.range' s a ++ List.range' t b = List.range' s (a + b) := by
  subst h; rw [← List.range'_append]; simp

/-- **The split run is walk-equivalent to the run.** -/
theorem split_walkEq (A : Finset (Fin k)) {p q : ℕ} (hpq : p ≤ q) {L : ℕ} (hqL : q ≤ L)
    (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) :
    WalkEq conf o L (sconf A p q conf) (sstep A p q o) (L + (q - p)) := by
  refine ⟨sconf_pre hpq conf (Nat.zero_le _), fun z => ?_⟩
  unfold walkOf
  -- decompose both ranges
  have hold : List.range L =
      List.range' 0 p ++ List.range' p (q - p) ++ List.range' q (L - q) := by
    rw [range'_glue (s := 0) (a := p) (t := p) (by omega),
      range'_glue (s := 0) (a := p + (q - p)) (t := q) (by omega), List.range_eq_range']
    congr 1; omega
  have hnew : List.range (L + (q - p)) =
      List.range' 0 p ++ List.range' p (q - p) ++
        (List.range' p (q - p)).map (fun x => (q - p) + x) ++
        (List.range' q (L - q)).map (fun x => (q - p) + x) := by
    rw [List.map_add_range', List.map_add_range',
      range'_glue (s := 0) (a := p) (t := p) (by omega),
      range'_glue (s := 0) (a := p + (q - p)) (t := q - p + p) (by omega),
      range'_glue (s := 0) (a := p + (q - p) + (q - p)) (t := q - p + q) (by omega),
      List.range_eq_range']
    congr 1; omega
  rw [hold, hnew]
  simp only [List.filterMap_append, List.filterMap_map]
  -- the four pieces
  have e0 : (List.range' 0 p).filterMap (fun t => tgtOf z (sstep A p q o t)) =
      (List.range' 0 p).filterMap (fun t => tgtOf z (o t)) := by
    apply List.filterMap_congr
    intro x hx
    rw [List.mem_range'_1] at hx
    rw [sstep_pre o (by omega)]
  have e1 : (List.range' p (q - p)).filterMap (fun t => tgtOf z (sstep A p q o t)) =
      (List.range' p (q - p)).filterMap (fun t => if z ∈ A then tgtOf z (o t) else none) := by
    apply List.filterMap_congr
    intro x hx
    rw [List.mem_range'_1] at hx
    rw [sstep_phaseA o (by omega) (by omega), tgtOf_aPart]
  have e2 : (List.range' p (q - p)).filterMap ((fun t => tgtOf z (sstep A p q o t)) ∘
        (fun x => (q - p) + x)) =
      (List.range' p (q - p)).filterMap (fun t => if z ∈ A then none else tgtOf z (o t)) := by
    apply List.filterMap_congr
    intro x hx
    rw [List.mem_range'_1] at hx
    simp only [Function.comp_apply]
    rw [show q - p + x = x + (q - p) by omega, sstep_phaseB o (by omega) (by omega), tgtOf_bPart]
  have e3 : (List.range' q (L - q)).filterMap ((fun t => tgtOf z (sstep A p q o t)) ∘
        (fun x => (q - p) + x)) =
      (List.range' q (L - q)).filterMap (fun t => tgtOf z (o t)) := by
    apply List.filterMap_congr
    intro x hx
    rw [List.mem_range'_1] at hx
    simp only [Function.comp_apply]
    rw [sstep_post hpq o (by omega), show q - p + x - (q - p) = x by omega]
  rw [e0, e1, e2, e3]
  by_cases hz : z ∈ A
  · simp only [hz, ite_true]
    rw [List.filterMap_eq_nil_iff.2 (fun _ _ => rfl)]
    simp
  · simp only [hz, ite_false]
    rw [List.filterMap_eq_nil_iff.2 (fun _ _ => rfl)]
    simp

/-- **The split run is a run.**  `hA`: no `A`-move of `[p, q)` enters the twin of a state held by
a non-`A` token at `p`; `hB`: no non-`A` move of `[p, q)` enters the twin of a state held by an
`A`-token at `q`. -/
theorem split_run {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (A : Finset (Fin k)) {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    (hA : ∀ t, p ≤ t → t < q → ∀ i s, o t = some (i, s) → i ∈ A → ∀ j, j ∉ A →
      I.twin s ≠ some (conf p j))
    (hB : ∀ t, p ≤ t → t < q → ∀ i s, o t = some (i, s) → i ∉ A → ∀ j, j ∈ A →
      I.twin s ≠ some (conf q j)) :
    IsRun I (sconf A p q conf) (sstep A p q o) (L + (q - p)) ∧
      sconf A p q conf 0 = conf 0 ∧ sconf A p q conf (L + (q - p)) = conf L := by
  refine ⟨fun t ht => ?_, sconf_pre hpq conf (Nat.zero_le _), ?_⟩
  · rcases Nat.lt_or_ge t p with h1 | h1
    · -- before the split
      rw [sstep_pre o h1, sconf_pre hpq conf (by omega : t + 1 ≤ p),
        sconf_pre hpq conf (by omega : t ≤ p)]
      exact h t (by omega)
    rcases Nat.lt_or_ge t q with h2 | h2
    · -- first phase
      rw [sstep_phaseA o h1 h2]
      have hmv := h t (by omega)
      have e0 := sconf_phaseA (A := A) conf h1 (by omega : t ≤ q)
      have e1 := sconf_phaseA (A := A) conf (by omega : p ≤ t + 1) (by omega : t + 1 ≤ q)
      cases hot : o t with
      | none =>
        rw [hot] at hmv
        show sconf A p q conf (t + 1) = sconf A p q conf t
        funext z; rw [e0, e1, hmv]
      | some st =>
        obtain ⟨i, s⟩ := st
        rw [hot] at hmv
        by_cases hi : i ∈ A
        · have ha : aPart A (some (i, s)) = some (i, s) := by simp [aPart, hi]
          rw [ha]; dsimp only
          refine ⟨⟨?_, hmv.1.2.1, fun j hji => ?_⟩, ?_⟩
          · rw [e0, ite_eq_left hi]; exact hmv.1.1
          · rw [e0]
            by_cases hj : j ∈ A
            · rw [ite_eq_left hj]; exact hmv.1.2.2 j hji
            · rw [ite_eq_right hj]; exact hA t h1 h2 i s hot hi j hj
          · funext z
            rw [e1]
            by_cases hzi : z = i
            · subst hzi; rw [ite_eq_left hi, Function.update_self, hmv.2, Function.update_self]
            · rw [Function.update_of_ne hzi, e0]
              by_cases hz : z ∈ A
              · rw [ite_eq_left hz, ite_eq_left hz, hmv.2, Function.update_of_ne hzi]
              · rw [ite_eq_right hz, ite_eq_right hz]
        · have ha : aPart A (some (i, s)) = none := by simp [aPart, hi]
          rw [ha]; dsimp only
          funext z
          rw [e0, e1]
          by_cases hz : z ∈ A
          · have hzi : z ≠ i := fun e => hi (e ▸ hz)
            rw [ite_eq_left hz, ite_eq_left hz, hmv.2, Function.update_of_ne hzi]
          · rw [ite_eq_right hz, ite_eq_right hz]
    rcases Nat.lt_or_ge t (q + (q - p)) with h3 | h3
    · -- second phase: write `t = t' + (q - p)`
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + (q - p) := ⟨t - (q - p), by omega⟩
      have h1' : p ≤ t' := by omega
      have h2' : t' < q := by omega
      rw [sstep_phaseB o h1' h2']
      have hmv := h t' (by omega)
      have e0 := sconf_phaseB (A := A) hpq conf h1' (by omega : t' ≤ q)
      have e1 := sconf_phaseB (A := A) hpq conf (by omega : p ≤ t' + 1) (by omega : t' + 1 ≤ q)
      rw [show t' + (q - p) + 1 = t' + 1 + (q - p) by omega]
      cases hot : o t' with
      | none =>
        rw [hot] at hmv
        show sconf A p q conf (t' + 1 + (q - p)) = sconf A p q conf (t' + (q - p))
        funext z; rw [e0, e1, hmv]
      | some st =>
        obtain ⟨i, s⟩ := st
        rw [hot] at hmv
        by_cases hi : i ∈ A
        · have hb : bPart A (some (i, s)) = none := by simp [bPart, hi]
          rw [hb]; dsimp only
          funext z
          rw [e0, e1]
          by_cases hz : z ∈ A
          · rw [ite_eq_left hz, ite_eq_left hz]
          · have hzi : z ≠ i := fun e => hz (e ▸ hi)
            rw [ite_eq_right hz, ite_eq_right hz, hmv.2, Function.update_of_ne hzi]
        · have hb : bPart A (some (i, s)) = some (i, s) := by simp [bPart, hi]
          rw [hb]; dsimp only
          refine ⟨⟨?_, hmv.1.2.1, fun j hji => ?_⟩, ?_⟩
          · rw [e0, ite_eq_right hi]; exact hmv.1.1
          · rw [e0]
            by_cases hj : j ∈ A
            · rw [ite_eq_left hj]; exact hB t' h1' h2' i s hot hi j hj
            · rw [ite_eq_right hj]; exact hmv.1.2.2 j hji
          · funext z
            rw [e1]
            by_cases hzi : z = i
            · subst hzi; rw [ite_eq_right hi, Function.update_self, hmv.2, Function.update_self]
            · rw [Function.update_of_ne hzi, e0]
              by_cases hz : z ∈ A
              · rw [ite_eq_left hz, ite_eq_left hz]
              · rw [ite_eq_right hz, ite_eq_right hz, hmv.2, Function.update_of_ne hzi]
    · -- after the split
      rw [sstep_post hpq o h3, sconf_post hpq conf h3,
        sconf_post hpq conf (by omega : q + (q - p) ≤ t + 1),
        show t + 1 - (q - p) = t - (q - p) + 1 by omega]
      exact h (t - (q - p)) (by omega)
  · rw [sconf_post hpq conf (by omega), show L + (q - p) - (q - p) = L by omega]

/-! ### Closed sides -/

/-- At time `t`, no token outside `A` sits on a state whose twin is owned in `A`. -/
def OutClosed (I : Inst k m) (conf : ℕ → Conf k m) (A : Finset (Fin k)) (t : ℕ) : Prop :=
  ∀ j, j ∉ A → ∀ s', I.twin (conf t j) = some s' → I.owner s' ∉ A

/-- At time `t`, no token of `A` sits on a state whose twin is owned outside `A`. -/
def InClosed (I : Inst k m) (conf : ℕ → Conf k m) (A : Finset (Fin k)) (t : ℕ) : Prop :=
  ∀ j, j ∈ A → ∀ s', I.twin (conf t j) = some s' → I.owner s' ∈ A

/-- **The split run of two closed times is a run.** -/
theorem split_of_closed {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) (A : Finset (Fin k))
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) (hp : OutClosed I conf A p)
    (hq : InClosed I conf A q) :
    IsRun I (sconf A p q conf) (sstep A p q o) (L + (q - p)) ∧
      sconf A p q conf 0 = conf 0 ∧ sconf A p q conf (L + (q - p)) = conf L := by
  apply split_run h A hpq hqL
  · intro t h1 h2 i s hot hi j hj htw
    have hmv := h t (by omega)
    rw [hot] at hmv
    exact hp j hj s (hI _ _ htw) (by rw [hmv.1.2.1]; exact hi)
  · intro t h1 h2 i s hot hi j hj htw
    have hmv := h t (by omega)
    rw [hot] at hmv
    exact hi (by rw [← hmv.1.2.1]; exact hq j hj s (hI _ _ htw))

/-! ### Non-alternation inside a phase -/

/-- **A return inside the first phase.**  If an `A`-token is on the same state at two times of
`[p, q]` with a move in between, and no other `A`-token enters the twin of that state in between,
the split run is not deletion-free. -/
theorem split_not_delFree_A {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (A : Finset (Fin k)) {p q : ℕ}
    (hrun : IsRun I (sconf A p q conf) (sstep A p q o) (L + (q - p))) (hqL : q ≤ L)
    {z : Fin k} (hz : z ∈ A) {t₁ t₂ : ℕ} (h1 : p ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ q)
    (hsame : conf t₂ z = conf t₁ z) (hmv : MovesIn o z t₁ t₂)
    (hcov : ∀ t, t₁ ≤ t → t < t₂ → ∀ i s, o t = some (i, s) → i ∈ A → i ≠ z →
      I.twin s ≠ some (conf t₁ z)) :
    ¬ DelFree I (sconf A p q conf) (sstep A p q o) (L + (q - p)) := by
  intro hd
  rw [delFree_iff hrun] at hd
  have hc : ∀ t, p ≤ t → t ≤ q → sconf A p q conf t z = conf t z := fun t ha hb => by
    rw [sconf_phaseA conf ha hb, ite_eq_left hz]
  refine hd {z} (fun _ => t₁) (fun _ => t₂) ?_ ?_ z (Finset.mem_singleton_self z) ?_
  · intro z' hz'
    rw [Finset.mem_singleton] at hz'; subst hz'
    exact ⟨by omega, by rw [hc t₂ (by omega) h2, hc t₁ h1 (by omega), hsame]⟩
  · intro t _ i s hot hnd z' hz' hzi ha hb htw
    dsimp only at ha hb htw
    rw [Finset.mem_singleton] at hz'; subst hz'
    rw [sstep_phaseA o (by omega) (by omega)] at hot
    rw [hc t₁ h1 (by omega)] at htw
    cases hot' : o t with
    | none => rw [hot'] at hot; simp [aPart] at hot
    | some st =>
      obtain ⟨i', s'⟩ := st
      rw [hot'] at hot
      by_cases hi' : i' ∈ A
      · simp only [aPart, hi', ite_true, Option.some.injEq, Prod.mk.injEq] at hot
        obtain ⟨rfl, rfl⟩ := hot
        exact hcov t ha hb i' s' hot' hi' (Ne.symm hzi) htw
      · simp [aPart, hi'] at hot
  · obtain ⟨t₀, ha, hb, s₀, hot⟩ := hmv
    refine ⟨t₀, ha, hb, s₀, ?_⟩
    rw [sstep_phaseA o (by omega) (by omega), hot]
    simp [aPart, hz]

/-- **A return inside the second phase.**  The same for a token outside `A`; in the split run its
window is shifted by `q - p`. -/
theorem split_not_delFree_B {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (A : Finset (Fin k)) {p q : ℕ} (hpq : p ≤ q)
    (hrun : IsRun I (sconf A p q conf) (sstep A p q o) (L + (q - p))) (hqL : q ≤ L)
    {z : Fin k} (hz : z ∉ A) {t₁ t₂ : ℕ} (h1 : p ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ q)
    (hsame : conf t₂ z = conf t₁ z) (hmv : MovesIn o z t₁ t₂)
    (hcov : ∀ t, t₁ ≤ t → t < t₂ → ∀ i s, o t = some (i, s) → i ∉ A → i ≠ z →
      I.twin s ≠ some (conf t₁ z)) :
    ¬ DelFree I (sconf A p q conf) (sstep A p q o) (L + (q - p)) := by
  intro hd
  rw [delFree_iff hrun] at hd
  have hc : ∀ t, p ≤ t → t ≤ q → sconf A p q conf (t + (q - p)) z = conf t z := fun t ha hb => by
    rw [sconf_phaseB hpq conf ha hb, ite_eq_right hz]
  refine hd {z} (fun _ => t₁ + (q - p)) (fun _ => t₂ + (q - p)) ?_ ?_ z
    (Finset.mem_singleton_self z) ?_
  · intro z' hz'
    rw [Finset.mem_singleton] at hz'; subst hz'
    exact ⟨by omega, by rw [hc t₂ (by omega) h2, hc t₁ h1 (by omega), hsame]⟩
  · intro t _ i s hot hnd z' hz' hzi ha hb htw
    dsimp only at ha hb htw
    rw [Finset.mem_singleton] at hz'; subst hz'
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + (q - p) := ⟨t - (q - p), by omega⟩
    rw [sstep_phaseB o (by omega) (by omega)] at hot
    rw [hc t₁ h1 (by omega)] at htw
    cases hot' : o t' with
    | none => rw [hot'] at hot; simp [bPart] at hot
    | some st =>
      obtain ⟨i', s'⟩ := st
      rw [hot'] at hot
      by_cases hi' : i' ∈ A
      · simp [bPart, hi'] at hot
      · simp only [bPart, hi', ite_false, Option.some.injEq, Prod.mk.injEq] at hot
        obtain ⟨rfl, rfl⟩ := hot
        exact hcov t' (by omega) (by omega) i' s' hot' hi' (Ne.symm hzi) htw
  · obtain ⟨t₀, ha, hb, s₀, hot⟩ := hmv
    refine ⟨t₀ + (q - p), by omega, by omega, s₀, ?_⟩
    rw [sstep_phaseB o (by omega) (by omega), hot]
    simp [bPart, hz]

/-! ### The box lemma -/

/-- **Box lemma.**  Let every run walk-equivalent to a given run be deletion-free.  If the
complement of `A` is closed at `p` and `A` is closed at `q ≥ p`, then no token returns, with a
move in between, to an interface state (its twin is owned on the other side of the cut) within
`[p, q]`.  Hence in `[p, q)` every interface state is entered at most once. -/
theorem cut_once {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (A : Finset (Fin k)) {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) (hp : OutClosed I conf A p)
    (hq : InClosed I conf A q) {z : Fin k} {t₁ t₂ : ℕ} (h1 : p ≤ t₁) (h12 : t₁ ≤ t₂)
    (h2 : t₂ ≤ q) (hsame : conf t₂ z = conf t₁ z) (hmv : MovesIn o z t₁ t₂) {s' : Fin m}
    (htw : I.twin (conf t₁ z) = some s') (hcross : I.owner s' ∈ A ↔ z ∉ A) : False := by
  obtain ⟨hrun, h0, -⟩ := split_of_closed hI h A hpq hqL hp hq
  have hdf := hw _ _ _ hrun (split_walkEq A hpq hqL conf o)
  -- an entering move of another token into the twin is a move of the owner of `s'`
  have hown : ∀ t, t < L → ∀ i s, o t = some (i, s) → I.twin s = some (conf t₁ z) → i = I.owner s' := by
    intro t ht i s hot hts
    have hmv' := h t ht
    rw [hot] at hmv'
    have : s = s' := by
      have := hI _ _ hts; rw [htw] at this; exact (Option.some.inj this).symm
    rw [← this]; exact hmv'.1.2.1.symm
  by_cases hz : z ∈ A
  · refine split_not_delFree_A A hrun hqL hz h1 h12 h2 hsame hmv ?_ hdf
    intro t ha hb i s hot hi _ hts
    have := hown t (by omega) i s hot hts
    exact (hcross.1 (this ▸ hi)) hz
  · refine split_not_delFree_B A hpq hrun hqL hz h1 h12 h2 hsame hmv ?_ hdf
    intro t ha hb i s hot hi _ hts
    have := hown t (by omega) i s hot hts
    exact hi (this ▸ hcross.2 hz)

/-! ### Closed configurations in deletion-free runs -/

/-- **Closed configurations do not repeat in deletion-free runs** (`closed_no_repeat` with
`DelFree` in place of cheapness). -/
theorem DelFree.closed_repeat {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : DelFree I conf o L) (K : Finset (Fin k))
    {T₀ T₁ : ℕ} (hT₁ : T₁ ≤ L) (hsame : ∀ z ∈ K, conf T₁ z = conf T₀ z)
    (hclosed : ∀ z ∈ K, ∀ s, I.twin s = some (conf T₀ z) → I.owner s ∈ K)
    {t₀ : ℕ} (h₁ : T₀ ≤ t₀) (h₂ : t₀ < T₁) {i₀ : Fin k} {s₀ : Fin m}
    (hot₀ : o t₀ = some (i₀, s₀)) (hi₀ : i₀ ∈ K) : False := by
  obtain ⟨t, htL, i, s, hot, hnd, z, hz, -, ha, hb, htw⟩ :=
    h.2 K (fun _ => T₀) (fun _ => T₁) (fun z hz => ⟨hT₁, hsame z hz⟩) t₀ (by omega) i₀ s₀ hot₀
      ⟨hi₀, h₁, h₂⟩
  have hmv := h.1 t htL
  rw [hot] at hmv
  have hiK : i ∈ K := by rw [← hmv.1.2.1]; exact hclosed z hz s htw
  exact hnd ⟨hiK, ha, hb⟩

/-! ### Bridges -/

section Bridge

/-- The bridge states of `z` towards `u`: states of `z` whose twin is a state of `u`. -/
def bstates (I : Inst k m) (z u : Fin k) : Finset (Fin m) :=
  Finset.univ.filter (fun s => I.owner s = z ∧ ∃ s', I.twin s = some s' ∧ I.owner s' = u)

lemma mem_bstates {I : Inst k m} {z u : Fin k} {s : Fin m} :
    s ∈ bstates I z u ↔ I.owner s = z ∧ ∃ s', I.twin s = some s' ∧ I.owner s' = u := by
  simp [bstates]

/-- `(z, u)` is a bridge across the cut `A`: every twin pair across the cut joins `z ∈ A` and
`u ∉ A`. -/
def IsLockBridge (I : Inst k m) (A : Finset (Fin k)) (z u : Fin k) : Prop :=
  z ∈ A ∧ u ∉ A ∧ ∀ s s', I.twin s = some s' → I.owner s ∈ A → I.owner s' ∉ A →
    I.owner s = z ∧ I.owner s' = u

open Classical in
/-- The times in `[a, b)` at which `w` enters a state of `S`. -/
noncomputable def entIn (o : ℕ → Option (Fin k × Fin m)) (w : Fin k) (S : Finset (Fin m))
    (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter (fun t => ∃ s ∈ S, o t = some (w, s))

lemma mem_entIn {o : ℕ → Option (Fin k × Fin m)} {w : Fin k} {S : Finset (Fin m)} {a b t : ℕ} :
    t ∈ entIn o w S a b ↔ (a ≤ t ∧ t < b) ∧ ∃ s ∈ S, o t = some (w, s) := by
  simp [entIn]

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma outClosed_of_bridge (hI : I.SymmTwin) {A : Finset (Fin k)} {z u : Fin k}
    (hb : IsLockBridge I A z u) {t : ℕ} (hown : ∀ j, I.owner (conf t j) = j)
    (hu : conf t u ∉ bstates I u z) : OutClosed I conf A t := by
  intro j hj s' htw hs'
  obtain ⟨h1, h2⟩ := hb.2.2 s' (conf t j) (hI _ _ htw) hs' (by rw [hown j]; exact hj)
  rw [hown j] at h2
  subst h2
  exact hu (mem_bstates.2 ⟨hown j, s', htw, h1⟩)

lemma inClosed_of_bridge {A : Finset (Fin k)} {z u : Fin k}
    (hb : IsLockBridge I A z u) {t : ℕ} (hown : ∀ j, I.owner (conf t j) = j)
    (hz : conf t z ∉ bstates I z u) : InClosed I conf A t := by
  intro j hj s' htw
  by_contra hs'
  obtain ⟨h1, h2⟩ := hb.2.2 (conf t j) s' htw (by rw [hown j]; exact hj) hs'
  rw [hown j] at h1
  subst h1
  exact hz (mem_bstates.2 ⟨hown j, s', htw, h2⟩)

lemma outClosed_compl {A : Finset (Fin k)} {t : ℕ} :
    OutClosed I conf Aᶜ t ↔ InClosed I conf A t := by
  simp [OutClosed, InClosed, Finset.mem_compl]

lemma inClosed_compl {A : Finset (Fin k)} {t : ℕ} :
    InClosed I conf Aᶜ t ↔ OutClosed I conf A t := by
  simp [OutClosed, InClosed, Finset.mem_compl]

/-- The box lemma with the two closed sides exchanged. -/
theorem cut_once' (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (A : Finset (Fin k)) {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) (hp : InClosed I conf A p)
    (hq : OutClosed I conf A q) {z : Fin k} {t₁ t₂ : ℕ} (h1 : p ≤ t₁) (h12 : t₁ ≤ t₂)
    (h2 : t₂ ≤ q) (hsame : conf t₂ z = conf t₁ z) (hmv : MovesIn o z t₁ t₂) {s' : Fin m}
    (htw : I.twin (conf t₁ z) = some s') (hcross : I.owner s' ∈ A ↔ z ∉ A) : False :=
  cut_once hI h hw Aᶜ hpq hqL (outClosed_compl.2 hp) (inClosed_compl.2 hq) h1 h12 h2 hsame hmv
    htw (by simp only [Finset.mem_compl]; tauto)

/-- **Box count.**  Between a time where one side of the cut is closed and a later time where
the other side is closed, a token enters each of its interface states at most once. -/
theorem box_card (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (A : Finset (Fin k)) {p q : ℕ} (hqL : q ≤ L)
    (hcl : (OutClosed I conf A p ∧ InClosed I conf A q) ∨
      (InClosed I conf A p ∧ OutClosed I conf A q))
    (w : Fin k) (S : Finset (Fin m))
    (hS : ∀ s ∈ S, ∃ s', I.twin s = some s' ∧ (I.owner s' ∈ A ↔ w ∉ A)) :
    (entIn o w S p q).card ≤ S.card := by
  classical
  have key : ∀ t₁ ∈ entIn o w S p q, ∀ t₂ ∈ entIn o w S p q, t₁ < t₂ → o t₁ = o t₂ → False := by
    intro t₁ ht₁ t₂ ht₂ hlt heq
    rw [mem_entIn] at ht₁ ht₂
    obtain ⟨⟨ha₁, hb₁⟩, s, hs, hot₁⟩ := ht₁
    obtain ⟨⟨ha₂, hb₂⟩, -, -, hot₂⟩ := ht₂
    have hmv₁ := h t₁ (by omega)
    rw [hot₁] at hmv₁
    have hot₂' : o t₂ = some (w, s) := by rw [← heq, hot₁]
    have hmv₂ := h t₂ (by omega)
    rw [hot₂'] at hmv₂
    have hc₁ : conf (t₁ + 1) w = s := by rw [hmv₁.2, Function.update_self]
    have hc₂ : conf (t₂ + 1) w = s := by rw [hmv₂.2, Function.update_self]
    obtain ⟨s', htw, hcross⟩ := hS s hs
    have hmvIn : MovesIn o w (t₁ + 1) (t₂ + 1) := ⟨t₂, by omega, by omega, s, hot₂'⟩
    rcases hcl with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact cut_once hI h hw A (by omega) hqL hp hq (by omega) (by omega) (by omega)
        (by rw [hc₁, hc₂]) hmvIn (by rw [hc₁]; exact htw) hcross
    · exact cut_once' hI h hw A (by omega) hqL hp hq (by omega) (by omega) (by omega)
        (by rw [hc₁, hc₂]) hmvIn (by rw [hc₁]; exact htw) hcross
  have hle : (entIn o w S p q).card ≤
      (S.image (fun s => (some (w, s) : Option (Fin k × Fin m)))).card := by
    apply Finset.card_le_card_of_injOn (fun t => o t)
    · intro t ht
      rw [Finset.mem_coe, mem_entIn] at ht
      obtain ⟨-, s, hs, hot⟩ := ht
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, hs, hot.symm⟩)
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe] at ht₁ ht₂
      rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
      · exact (key t₁ ht₁ t₂ ht₂ hlt heq).elim
      · exact heq'
      · exact (key t₂ ht₂ t₁ ht₁ hgt heq.symm).elim
  exact hle.trans Finset.card_image_le

/-- **Closed pairs.**  Entries of `z` or `u` that end with both on bridge states never repeat
the pair of states (`DelFree.closed_repeat` with `K = {z, u}`). -/
theorem ll_card (hI : I.SymmTwin) (hdf : DelFree I conf o L)
    {z u : Fin k} (E : Finset ℕ)
    (hE : ∀ t ∈ E, t < L ∧ ((∃ s, o t = some (z, s)) ∨ (∃ s, o t = some (u, s))) ∧
      conf (t + 1) z ∈ bstates I z u ∧ conf (t + 1) u ∈ bstates I u z) :
    E.card ≤ (bstates I z u).card * (bstates I u z).card := by
  classical
  rw [← Finset.card_product]
  have key : ∀ t₁ ∈ E, ∀ t₂ ∈ E, t₁ < t₂ →
      (conf (t₁ + 1) z, conf (t₁ + 1) u) = (conf (t₂ + 1) z, conf (t₂ + 1) u) → False := by
    intro t₁ ht₁ t₂ ht₂ hlt heq
    obtain ⟨hL₁, -, hz₁, hu₁⟩ := hE t₁ ht₁
    obtain ⟨hL₂, hmv₂, -, -⟩ := hE t₂ ht₂
    obtain ⟨ez, eu⟩ := Prod.mk.inj heq
    have hclosed : ∀ w ∈ ({z, u} : Finset (Fin k)), ∀ s, I.twin s = some (conf (t₁ + 1) w) →
        I.owner s ∈ ({z, u} : Finset (Fin k)) := by
      intro w hw s hs
      have hs' := hI _ _ hs
      rcases Finset.mem_insert.1 hw with rfl | hw
      · obtain ⟨-, s'', htw, ho⟩ := mem_bstates.1 hz₁
        rw [htw] at hs'; cases hs'
        rw [ho]; simp
      · rw [Finset.mem_singleton] at hw; subst hw
        obtain ⟨-, s'', htw, ho⟩ := mem_bstates.1 hu₁
        rw [htw] at hs'; cases hs'
        rw [ho]; simp
    rcases hmv₂ with ⟨s₀, hot⟩ | ⟨s₀, hot⟩
    · exact hdf.closed_repeat {z, u} (T₀ := t₁ + 1) (T₁ := t₂ + 1) (by omega)
        (by intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw
            · exact ez.symm
            · rw [Finset.mem_singleton] at hw; subst hw; exact eu.symm)
        hclosed (by omega) (by omega) hot (by simp)
    · exact hdf.closed_repeat {z, u} (T₀ := t₁ + 1) (T₁ := t₂ + 1) (by omega)
        (by intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw
            · exact ez.symm
            · rw [Finset.mem_singleton] at hw; subst hw; exact eu.symm)
        hclosed (by omega) (by omega) hot (by simp)
  apply Finset.card_le_card_of_injOn (fun t => (conf (t + 1) z, conf (t + 1) u))
  · intro t ht
    rw [Finset.mem_coe] at ht
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨(hE t ht).2.2.1, (hE t ht).2.2.2⟩)
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
    · exact (key t₁ ht₁ t₂ ht₂ hlt heq).elim
    · exact heq'
    · exact (key t₂ ht₂ t₁ ht₁ hgt heq.symm).elim

/-- Twin alternation for counts from the return property (`nEnt_twin_le` without cheapness). -/
theorem entIn_twin_le (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {s s' : Fin m} (hss : I.twin s' = some s) {z u : Fin k} (hz : I.owner s = z) :
    (entIn o u {s'} 0 L).card ≤ (entIn o z {s} 0 L).card + 1 := by
  apply card_le_of_between
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [mem_entIn] at ht₁ ht₂
  obtain ⟨⟨-, hb₁⟩, x₁, hx₁, hot₁⟩ := ht₁
  obtain ⟨⟨-, hb₂⟩, x₂, hx₂, hot₂⟩ := ht₂
  rw [Finset.mem_singleton] at hx₁ hx₂
  rw [hx₁] at hot₁
  rw [hx₂] at hot₂
  have hmv₁ := h t₁ hb₁
  rw [hot₁] at hmv₁
  have hmv₂ := h t₂ hb₂
  rw [hot₂] at hmv₂
  have hc₁ : conf (t₁ + 1) u = s' := by rw [hmv₁.2, Function.update_self]
  have hc₂ : conf (t₂ + 1) u = s' := by rw [hmv₂.2, Function.update_self]
  obtain ⟨t, h1, h2, i, s₂, hot, hiu, htw⟩ :=
    hret u (t₁ + 1) (t₂ + 1) (by omega) (by rw [hc₁, hc₂]) t₂ (by omega) (by omega) s' hot₂
  rw [hc₁] at htw
  have hs₂ : s₂ = s := by
    have := hI _ _ htw; rw [hss] at this; exact (Option.some_inj.1 this).symm
  rw [hs₂] at hot
  have hmv := h t (by omega)
  rw [hot] at hmv
  have hi : i = z := by rw [← hmv.1.2.1, hz]
  rw [hi] at hot hiu
  have ht2 : t < t₂ := by
    rcases Nat.lt_or_ge t t₂ with hl | hl
    · exact hl
    · have : t = t₂ := by omega
      rw [this, hot₂] at hot
      exact absurd (Prod.ext_iff.1 (Option.some_inj.1 hot)).1 (Ne.symm hiu)
  exact ⟨t, mem_entIn.2 ⟨⟨by omega, by omega⟩, s, Finset.mem_singleton_self _, hot⟩,
    by omega, ht2⟩

/-- The twin of a bridge state (or the state itself). -/
def twinOr (I : Inst k m) (s : Fin m) : Fin m := (I.twin s).getD s

lemma twin_twinOr {z u : Fin k} {s : Fin m} (hs : s ∈ bstates I u z) :
    I.twin s = some (twinOr I s) := by
  obtain ⟨-, s', htw, -⟩ := mem_bstates.1 hs
  simp [twinOr, htw]

/-- **Aggregate alternation.**  `u` enters its bridge states at most `|S_u|` times more than `z`
enters its bridge states. -/
theorem alt_card (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {z u : Fin k} :
    (entIn o u (bstates I u z) 0 L).card ≤
      (entIn o z (bstates I z u) 0 L).card + (bstates I u z).card := by
  classical
  set Su := bstates I u z
  set Sz := bstates I z u
  have hsub : entIn o u Su 0 L ⊆ Su.biUnion (fun b => entIn o u {b} 0 L) := by
    intro t ht
    rw [mem_entIn] at ht
    obtain ⟨hab, s, hs, hot⟩ := ht
    exact Finset.mem_biUnion.2 ⟨s, hs, mem_entIn.2 ⟨hab, s, Finset.mem_singleton_self s, hot⟩⟩
  have htw : ∀ b ∈ Su, twinOr I b ∈ Sz ∧ I.twin b = some (twinOr I b) := by
    intro b hb
    have h1 := twin_twinOr hb
    obtain ⟨hob, s', hs', ho'⟩ := mem_bstates.1 hb
    rw [h1] at hs'; cases hs'
    exact ⟨mem_bstates.2 ⟨ho', b, hI _ _ h1, hob⟩, h1⟩
  have hdisj : (↑Su : Set (Fin m)).PairwiseDisjoint (fun b => entIn o z {twinOr I b} 0 L) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [mem_entIn] at ht₁ ht₂
    obtain ⟨-, x₁, hx₁, hot₁⟩ := ht₁
    obtain ⟨-, x₂, hx₂, hot₂⟩ := ht₂
    rw [Finset.mem_singleton] at hx₁ hx₂
    subst hx₁ hx₂
    rw [hot₁] at hot₂
    have e : twinOr I b₁ = twinOr I b₂ := (Prod.ext_iff.1 (Option.some_inj.1 hot₂)).2
    have e₁ := (htw b₁ hb₁).2
    have e₂ := (htw b₂ hb₂).2
    apply hne
    have := hI _ _ e₁; rw [e] at this
    have := this.symm.trans (hI _ _ e₂)
    exact Option.some_inj.1 this
  calc (entIn o u Su 0 L).card
      ≤ (Su.biUnion (fun b => entIn o u {b} 0 L)).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ Su, (entIn o u {b} 0 L).card := Finset.card_biUnion_le
    _ ≤ ∑ b ∈ Su, ((entIn o z {twinOr I b} 0 L).card + 1) := by
        apply Finset.sum_le_sum
        intro b hb
        exact entIn_twin_le hI h hret (htw b hb).2 (mem_bstates.1 (htw b hb).1).1
    _ = (Su.biUnion (fun b => entIn o z {twinOr I b} 0 L)).card + Su.card := by
        rw [Finset.sum_add_distrib, Finset.card_biUnion hdisj, ← Finset.card_eq_sum_ones]
    _ ≤ (entIn o z Sz 0 L).card + Su.card := by
        apply Nat.add_le_add_right
        apply Finset.card_le_card
        intro t ht
        obtain ⟨b, hb, ht⟩ := Finset.mem_biUnion.1 ht
        rw [mem_entIn] at ht ⊢
        obtain ⟨hab, x, hx, hot⟩ := ht
        rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨hab, twinOr I b, (htw b hb).1, hot⟩

/-- **Bridge theorem.**  Let `(z, u)` be a bridge of the token graph (across the cut `A`) and let
every run walk-equivalent to the given one be deletion-free.  Then `z` and `u` together enter
their bridge states at most `2 r_z r_u + 2 r_z + 2 r_u + 2` times, where `r_z`, `r_u` are the
numbers of bridge states. -/
theorem lockBridge_bound (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {A : Finset (Fin k)} {z u : Fin k} (hb : IsLockBridge I A z u) :
    (entIn o z (bstates I z u) 0 L).card + (entIn o u (bstates I u z) 0 L).card ≤
      2 * ((bstates I z u).card * (bstates I u z).card) + 2 * (bstates I z u).card +
        2 * (bstates I u z).card + 2 := by
  classical
  have hdf := hw.delFree h
  have hret := hdf.retProp
  set Sz := bstates I z u with hSz
  set Su := bstates I u z with hSu
  -- entries that end with both tokens on bridge states
  set LL := (Finset.range L).filter (fun t =>
    ((∃ s, o t = some (z, s)) ∨ (∃ s, o t = some (u, s))) ∧
      conf (t + 1) z ∈ Sz ∧ conf (t + 1) u ∈ Su) with hLLdef
  have hLL : LL.card ≤ Sz.card * Su.card := by
    apply ll_card hI hdf LL
    intro t ht
    rw [hLLdef, Finset.mem_filter, Finset.mem_range] at ht
    exact ⟨ht.1, ht.2⟩
  -- landing facts
  have landZ : ∀ t ∈ entIn o z Sz 0 L, t < L ∧ conf (t + 1) z ∈ Sz ∧ ∃ s, o t = some (z, s) := by
    intro t ht
    rw [mem_entIn] at ht
    obtain ⟨⟨-, htL⟩, s, hs, hot⟩ := ht
    have hmv := h t htL
    rw [hot] at hmv
    exact ⟨htL, by rw [hmv.2, Function.update_self]; exact hs, s, hot⟩
  have landU : ∀ t ∈ entIn o u Su 0 L, t < L ∧ conf (t + 1) u ∈ Su ∧ ∃ s, o t = some (u, s) := by
    intro t ht
    rw [mem_entIn] at ht
    obtain ⟨⟨-, htL⟩, s, hs, hot⟩ := ht
    have hmv := h t htL
    rw [hot] at hmv
    exact ⟨htL, by rw [hmv.2, Function.update_self]; exact hs, s, hot⟩
  have hSzA : ∀ s ∈ Sz, ∃ s', I.twin s = some s' ∧ (I.owner s' ∈ A ↔ z ∉ A) := by
    intro s hs
    obtain ⟨-, s', htw, ho⟩ := mem_bstates.1 hs
    exact ⟨s', htw, by rw [ho]; exact ⟨fun h' => absurd h' hb.2.1, fun h' => absurd hb.1 h'⟩⟩
  have hSuA : ∀ s ∈ Su, ∃ s', I.twin s = some s' ∧ (I.owner s' ∈ A ↔ u ∉ A) := by
    intro s hs
    obtain ⟨-, s', htw, ho⟩ := mem_bstates.1 hs
    exact ⟨s', htw, by rw [ho]; exact ⟨fun _ => hb.2.1, fun _ => hb.1⟩⟩
  by_cases hU : ∃ t, t ≤ L ∧ conf t u ∉ Su
  · by_cases hZ : ∃ t, t ≤ L ∧ conf t z ∉ Sz
    · -- both sides are closed at some times: two boxes
      set p₁ := Nat.find hU with hp₁def
      set p₂ := Nat.find hZ with hp₂def
      set q₂ := Nat.findGreatest (fun t => conf t u ∉ Su) L with hq₂def
      set q₁ := Nat.findGreatest (fun t => conf t z ∉ Sz) L with hq₁def
      obtain ⟨hp₁L, hp₁u⟩ := Nat.find_spec hU
      obtain ⟨hp₂L, hp₂z⟩ := Nat.find_spec hZ
      obtain ⟨w₁, hw₁L, hw₁⟩ := hU
      obtain ⟨w₂, hw₂L, hw₂⟩ := hZ
      have hq₂u : conf q₂ u ∉ Su := Nat.findGreatest_spec (P := fun t => conf t u ∉ Su) hw₁L hw₁
      have hq₁z : conf q₁ z ∉ Sz := Nat.findGreatest_spec (P := fun t => conf t z ∉ Sz) hw₂L hw₂
      have hq₂L : q₂ ≤ L := Nat.findGreatest_le L
      have hq₁L : q₁ ≤ L := Nat.findGreatest_le L
      have minU : ∀ t, t ≤ L → conf t u ∉ Su → p₁ ≤ t := fun t ht hu' =>
        Nat.find_min' ⟨w₁, hw₁L, hw₁⟩ ⟨ht, hu'⟩
      have minZ : ∀ t, t ≤ L → conf t z ∉ Sz → p₂ ≤ t := fun t ht hz' =>
        Nat.find_min' ⟨w₂, hw₂L, hw₂⟩ ⟨ht, hz'⟩
      have maxU : ∀ t, t ≤ L → conf t u ∉ Su → t ≤ q₂ := fun t ht hu' =>
        Nat.le_findGreatest ht hu'
      have maxZ : ∀ t, t ≤ L → conf t z ∉ Sz → t ≤ q₁ := fun t ht hz' =>
        Nat.le_findGreatest ht hz'
      have hp₂q₁ : p₂ ≤ q₁ := minZ q₁ hq₁L hq₁z
      have hp₁q₂ : p₁ ≤ q₂ := minU q₂ hq₂L hq₂u
      have cOut : ∀ t, t ≤ L → conf t u ∉ Su → OutClosed I conf A t := fun t ht hu' =>
        outClosed_of_bridge hI hb (hown t ht) hu'
      have cIn : ∀ t, t ≤ L → conf t z ∉ Sz → InClosed I conf A t := fun t ht hz' =>
        inClosed_of_bridge hb (hown t ht) hz'
      have box1 : ∀ (w : Fin k) (S : Finset (Fin m)),
          (∀ s ∈ S, ∃ s', I.twin s = some s' ∧ (I.owner s' ∈ A ↔ w ∉ A)) →
          (entIn o w S p₁ q₁).card ≤ S.card := fun w S hS =>
        box_card hI h hw A hq₁L (Or.inl ⟨cOut p₁ hp₁L hp₁u, cIn q₁ hq₁L hq₁z⟩) w S hS
      have box2 : ∀ (w : Fin k) (S : Finset (Fin m)),
          (∀ s ∈ S, ∃ s', I.twin s = some s' ∧ (I.owner s' ∈ A ↔ w ∉ A)) →
          (entIn o w S p₂ q₂).card ≤ S.card := fun w S hS =>
        box_card hI h hw A hq₂L (Or.inr ⟨cIn p₂ hp₂L hp₂z, cOut q₂ hq₂L hq₂u⟩) w S hS
      have subZ : entIn o z Sz 0 L ⊆
          LL ∪ entIn o z Sz p₁ q₁ ∪ entIn o z Sz p₂ q₂ ∪ {p₁ - 1} := by
        intro t ht
        obtain ⟨htL, hzt, s, hot⟩ := landZ t ht
        have hs : ∃ s ∈ Sz, o t = some (z, s) := (mem_entIn.1 ht).2
        simp only [Finset.mem_union, Finset.mem_singleton]
        by_cases hut : conf (t + 1) u ∈ Su
        · left; left; left
          rw [hLLdef, Finset.mem_filter, Finset.mem_range]
          exact ⟨htL, Or.inl ⟨s, hot⟩, hzt, hut⟩
        · have h1 := minU (t + 1) (by omega) hut
          have h2 := maxU (t + 1) (by omega) hut
          rcases Nat.lt_or_ge t p₁ with hlt | hge
          · right; omega
          · rcases Nat.lt_or_ge t q₁ with hlt' | hge'
            · left; left; right; exact mem_entIn.2 ⟨⟨hge, hlt'⟩, hs⟩
            · left; right; exact mem_entIn.2 ⟨⟨by omega, by omega⟩, hs⟩
      have subU : entIn o u Su 0 L ⊆
          LL ∪ entIn o u Su p₂ q₂ ∪ entIn o u Su p₁ q₁ ∪ {p₂ - 1} := by
        intro t ht
        obtain ⟨htL, hut, s, hot⟩ := landU t ht
        have hs : ∃ s ∈ Su, o t = some (u, s) := (mem_entIn.1 ht).2
        simp only [Finset.mem_union, Finset.mem_singleton]
        by_cases hzt : conf (t + 1) z ∈ Sz
        · left; left; left
          rw [hLLdef, Finset.mem_filter, Finset.mem_range]
          exact ⟨htL, Or.inr ⟨s, hot⟩, hzt, hut⟩
        · have h1 := minZ (t + 1) (by omega) hzt
          have h2 := maxZ (t + 1) (by omega) hzt
          rcases Nat.lt_or_ge t p₂ with hlt | hge
          · right; omega
          · rcases Nat.lt_or_ge t q₂ with hlt' | hge'
            · left; left; right; exact mem_entIn.2 ⟨⟨hge, hlt'⟩, hs⟩
            · left; right; exact mem_entIn.2 ⟨⟨by omega, by omega⟩, hs⟩
      have cZ := (Finset.card_le_card subZ).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _))
      have cU := (Finset.card_le_card subU).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _))
      have b1z := box1 z Sz hSzA
      have b2z := box2 z Sz hSzA
      have b1u := box1 u Su hSuA
      have b2u := box2 u Su hSuA
      rw [Finset.card_singleton] at cZ cU
      omega
    · -- `z` is always on a bridge state: every entry of `u` ends in a closed pair
      simp only [not_exists, not_and, not_not] at hZ
      have subU : entIn o u Su 0 L ⊆ LL := by
        intro t ht
        obtain ⟨htL, hut, s, hot⟩ := landU t ht
        rw [hLLdef, Finset.mem_filter, Finset.mem_range]
        exact ⟨htL, Or.inr ⟨s, hot⟩, hZ (t + 1) (by omega), hut⟩
      have cU := (Finset.card_le_card subU).trans hLL
      have cZ : (entIn o z Sz 0 L).card ≤ (entIn o u Su 0 L).card + Sz.card :=
        alt_card (z := u) (u := z) hI h hret
      omega
  · -- `u` is always on a bridge state: every entry of `z` ends in a closed pair
    simp only [not_exists, not_and, not_not] at hU
    have subZ : entIn o z Sz 0 L ⊆ LL := by
      intro t ht
      obtain ⟨htL, hzt, s, hot⟩ := landZ t ht
      rw [hLLdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨htL, Or.inl ⟨s, hot⟩, hzt, hU (t + 1) (by omega)⟩
    have cZ := (Finset.card_le_card subZ).trans hLL
    have cU : (entIn o u Su 0 L).card ≤ (entIn o z Sz 0 L).card + Su.card :=
      alt_card (z := z) (u := u) hI h hret
    omega

/-- **Forest token graphs.**  If every pair of different tokens that shares a lock is a bridge
(the token graph is a forest), then a run all of whose walk-equivalent runs are deletion-free has
at most `m + k² (2m² + 4m + 2)` moves.  So the interleaving–deletion conjecture holds for forests.
(The paper bound is `m + 2 (m/2 + k)²`; here every ordered pair is bounded separately.) -/
theorem forest_bound (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hforest : ∀ z u : Fin k, z ≠ u → (bstates I z u).Nonempty → ∃ A, IsLockBridge I A z u) :
    nMoves o L ≤ m + k * k * (2 * (m * m) + 4 * m + 2) := by
  classical
  have hdf := hw.delFree h
  have hret := hdf.retProp
  -- moves into states without a twin owned by another token
  set Free := (Finset.range L).filter (fun t => ∃ i s, o t = some (i, s) ∧
    ∀ s', I.twin s = some s' → I.owner s' = i) with hFree
  set Pairs := ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).filter
    (fun x => x.1 ≠ x.2) with hPairs
  have hsub : (Finset.range L).filter (fun t => o t ≠ none) ⊆
      Free ∪ Pairs.biUnion (fun x => entIn o x.1 (bstates I x.1 x.2) 0 L) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htL, hne⟩ := ht
    obtain ⟨⟨i, s⟩, hot⟩ := Option.ne_none_iff_exists'.1 hne
    have hmv := h t htL
    rw [hot] at hmv
    rw [Finset.mem_union]
    by_cases hfree : ∀ s', I.twin s = some s' → I.owner s' = i
    · left
      rw [hFree, Finset.mem_filter, Finset.mem_range]
      exact ⟨htL, i, s, hot, hfree⟩
    · right
      push Not at hfree
      obtain ⟨s', htw, hne'⟩ := hfree
      refine Finset.mem_biUnion.2 ⟨(i, I.owner s'), ?_, ?_⟩
      · rw [hPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, Ne.symm hne'⟩
      · exact mem_entIn.2 ⟨⟨Nat.zero_le _, htL⟩, s,
          mem_bstates.2 ⟨hmv.1.2.1, s', htw, rfl⟩, hot⟩
  -- free states are entered at most once
  have hFreeCard : Free.card ≤ m := by
    have hle : Free.card ≤ ((Finset.univ : Finset (Fin m)).image
        (fun s => (some (I.owner s, s) : Option (Fin k × Fin m)))).card := by
      apply Finset.card_le_card_of_injOn (fun t => o t)
      · intro t ht
        rw [Finset.mem_coe, hFree, Finset.mem_filter] at ht
        obtain ⟨htL, i, s, hot, -⟩ := ht
        have hmv := h t (Finset.mem_range.1 htL)
        rw [hot] at hmv
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, Finset.mem_univ _, ?_⟩)
        show some (I.owner s, s) = o t
        rw [hot, hmv.1.2.1]
      · have key : ∀ t₁ ∈ Free, ∀ t₂ ∈ Free, t₁ < t₂ → o t₁ = o t₂ → False := by
          intro t₁ ht₁ t₂ ht₂ hlt heq
          rw [hFree, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
          obtain ⟨hL₁, i, s, hot₁, hfr⟩ := ht₁
          obtain ⟨hL₂, -⟩ := ht₂
          have hot₂ : o t₂ = some (i, s) := by rw [← heq, hot₁]
          have hmv₁ := h t₁ hL₁
          rw [hot₁] at hmv₁
          have hmv₂ := h t₂ hL₂
          rw [hot₂] at hmv₂
          have hc₁ : conf (t₁ + 1) i = s := by rw [hmv₁.2, Function.update_self]
          have hc₂ : conf (t₂ + 1) i = s := by rw [hmv₂.2, Function.update_self]
          obtain ⟨τ, h1, h2, i₂, s₂, hot', hi₂, htw⟩ :=
            hret i (t₁ + 1) (t₂ + 1) (by omega) (by rw [hc₁, hc₂]) t₂ (by omega) (by omega) s hot₂
          rw [hc₁] at htw
          have hmv' := h τ (by omega)
          rw [hot'] at hmv'
          exact hi₂ (hmv'.1.2.1 ▸ hfr s₂ (hI _ _ htw))
        intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe] at ht₁ ht₂
        rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
        · exact (key t₁ ht₁ t₂ ht₂ hlt heq).elim
        · exact heq'
        · exact (key t₂ ht₂ t₁ ht₁ hgt heq.symm).elim
    refine hle.trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Fintype.card_fin]
  -- every ordered pair of tokens is bounded by the bridge theorem
  have hpair : ∀ x ∈ Pairs, (entIn o x.1 (bstates I x.1 x.2) 0 L).card ≤
      2 * (m * m) + 4 * m + 2 := by
    intro x hx
    rw [hPairs, Finset.mem_filter] at hx
    rcases (bstates I x.1 x.2).eq_empty_or_nonempty with he | hne
    · have : entIn o x.1 (bstates I x.1 x.2) 0 L = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨-, s, hs, -⟩ := mem_entIn.1 ht
        rw [he] at hs; exact Finset.notMem_empty s hs
      rw [this, Finset.card_empty]; omega
    · obtain ⟨A, hb⟩ := hforest x.1 x.2 hx.2 hne
      have hbb := lockBridge_bound hI h hw hown hb
      have r1 : (bstates I x.1 x.2).card ≤ m := by
        have := Finset.card_le_univ (bstates I x.1 x.2); rwa [Fintype.card_fin] at this
      have r2 : (bstates I x.2 x.1).card ≤ m := by
        have := Finset.card_le_univ (bstates I x.2 x.1); rwa [Fintype.card_fin] at this
      have r3 : (bstates I x.1 x.2).card * (bstates I x.2 x.1).card ≤ m * m :=
        Nat.mul_le_mul r1 r2
      omega
  have hPairsCard : Pairs.card ≤ k * k := by
    have := Finset.card_filter_le ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))
      (fun x => x.1 ≠ x.2)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
    exact this
  unfold nMoves
  calc ((Finset.range L).filter (fun t => o t ≠ none)).card
      ≤ (Free ∪ Pairs.biUnion (fun x => entIn o x.1 (bstates I x.1 x.2) 0 L)).card :=
        Finset.card_le_card hsub
    _ ≤ Free.card + (Pairs.biUnion (fun x => entIn o x.1 (bstates I x.1 x.2) 0 L)).card :=
        Finset.card_union_le _ _
    _ ≤ m + ∑ x ∈ Pairs, (entIn o x.1 (bstates I x.1 x.2) 0 L).card :=
        Nat.add_le_add hFreeCard Finset.card_biUnion_le
    _ ≤ m + ∑ _x ∈ Pairs, (2 * (m * m) + 4 * m + 2) :=
        Nat.add_le_add_left (Finset.sum_le_sum hpair) _
    _ = m + Pairs.card * (2 * (m * m) + 4 * m + 2) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl)]
    _ ≤ m + k * k * (2 * (m * m) + 4 * m + 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hPairsCard) _

/-- Cheapest runs on forest token graphs have at most `m + k² (2m² + 4m + 2)` moves
(`forest_bound` with `IsShortest.wDelFree`). -/
theorem forest_shortest (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hforest : ∀ z u : Fin k, z ≠ u → (bstates I z u).Nonempty → ∃ A, IsLockBridge I A z u) :
    nMoves o L ≤ m + k * k * (2 * (m * m) + 4 * m + 2) :=
  forest_bound hI h.1 h.wDelFree hown hforest

end Bridge

end MX
