/-
  **ON A CLOSED TRACK THE DEPTH IS EXACTLY `n + laps`, AND A SHORTEST PLAN HAS `lev = 7 > n = 4`**
  (swarm smw59yv3o, member m5; addendum 176).

      chainStep_val   :  consecutive chain writes advance the variable by EXACTLY one
                         -- the chain is a FORCED cyclic walk, k-th write = x + k (mod n)
      chainVars_dedup_eq :  a chain of length >= n visits every variable
      lev_eq_n_add_laps  :  hence  lev = n + laps   on a closed track

  This is the cleanest statement of why the laps currency is unavoidable here: the acyclic mechanism is
  not weak, it is UNAVAILABLE, and the depth is exactly `n` plus laps.

  NEGATIVE, machine-checked: the certified closed track `RingMax.N4` (minLen = 12) has a SHORTEST plan
  whose chain has `lev = 7 > 4 = n` with `laps = 3` (`shortest_plan_with_deep_chain`, `lev_i0`,
  `laps_i0`), so a valid depth bound needs `p 4 >= 7` (`n4_depth_lower`).

  CAUTION: a cascade-based route cannot exploit this, because `Strips11.ChainCount.chain_bound_cap`
  shows chain bounds cap at `tri(n-1)` while the closed track's values EXCEED `tri(n)` (14 > 10, 19 > 15,
  27 > 21, 34 > 28, 44 > 36).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE CLOSED TRACK'S CHAIN IS A FORCED CYCLIC WALK**
  (swarm smw59yv3o, member m5).

  For a closed track (`M8Ring.ClosedTrack T`: every action reads `u` and writes `u+1`
  cyclically) the read->write digraph is the single `n`-cycle, one strongly connected class
  on all `n` variables.  `M8Ring` shows such tasks exceed `n^2/2` and `tri(n)` at `n = 4..8`
  and carry no rank certificate.  Here:

      chainStep_succ_val :  consecutive writes on a justification chain advance the variable
                            by exactly 1 (cyclically);
      chainStep_val      :  the `k`-th write of the chain writes `x + k  (mod n)`;
      chainVars_dedup_eq :  a chain of length `>= n` visits EVERY variable, so its set of
                            distinct variables has exactly `n` elements;
      lev_eq_n_add_laps  :  hence `lev = n + laps` — on a closed track the depth of a chain
                            IS `n` plus its number of laps.  The 'laps' currency is therefore
                            exactly the depth here, and the whole `ShortRunBound` question for
                            this family is a LAP count;
      N4 witness          :  for the certified closed track `M8Ring.N4` (`minLen = 12`) the
                            shortest plan in `RingMax` has `lev plan 0 = 6 > 4 = n`: the
                            forced walk laps, so the acyclic mechanism ("a chain visits each
                            variable at most once", the whole content of `ACap`) is
                            unavailable on this family, and any bound must count laps.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SCCReduction
import Strips11.RingMax

namespace Strips11
namespace ClosedChain

open Strips11.Justify
open Strips11.SCCRed
open Strips11.ACap

variable {n : ℕ}

/-! ### §1  Consecutive writes of a chain are joined by a `D`-edge -/

theorem dep_chainStep {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) {i : Fin π.length} {k : ℕ} (hk : k + 1 < lev π i) :
    Dep T (wvar π (chainStep π i ⟨k, by omega⟩)) (wvar π (chainStep π i ⟨k + 1, hk⟩)) := by
  have h1 : rIter π k i = some (chainStep π i ⟨k, by omega⟩) :=
    rIter_chainStep π i ⟨k, by omega⟩
  have h2 : rIter π (k + 1) i = some (chainStep π i ⟨k + 1, hk⟩) :=
    rIter_chainStep π i ⟨k + 1, hk⟩
  rw [rIter_succ, h1] at h2
  exact dep_wvar_justR hval (by simpa using h2)

/-- **On a closed track consecutive chain writes advance the variable by 1.** -/
theorem chainStep_succ_val {T : Task (Fin n)} (hct : M8Ring.ClosedTrack T)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π)
    {i : Fin π.length} {k : ℕ} (hk : k + 1 < lev π i) :
    (wvar π (chainStep π i ⟨k + 1, hk⟩)).val
      = ((wvar π (chainStep π i ⟨k, by omega⟩)).val + 1) % n := by
  obtain ⟨a, ha, hpre, heff⟩ := dep_chainStep hval hk
  have h := hct.1 a ha
  rw [heff, hpre] at h
  exact h

theorem mod_succ_mod (a : ℕ) : ((a % n) + 1) % n = (a + 1) % n := by
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
      conv_rhs => rw [Nat.add_mod]
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]

/-- **The `k`-th write of a chain writes the variable `x + k (mod n)`.** -/
theorem chainStep_val {T : Task (Fin n)} (hct : M8Ring.ClosedTrack T)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π)
    {i : Fin π.length} :
    ∀ {k : ℕ} (hk : k < lev π i),
      (wvar π (chainStep π i ⟨k, hk⟩)).val
        = ((wvar π (chainStep π i ⟨0, lev_pos π i⟩)).val + k) % n := by
  intro k
  induction k with
  | zero =>
      intro hk
      have hfin : (⟨0, hk⟩ : Fin (lev π i)) = ⟨0, lev_pos π i⟩ := Fin.ext rfl
      rw [hfin]
      exact (Nat.mod_eq_of_lt (wvar π (chainStep π i ⟨0, lev_pos π i⟩)).isLt).symm
  | succ k ih =>
      intro hk
      have hk' : k < lev π i := by omega
      rw [chainStep_succ_val hct hval hk, ih hk', mod_succ_mod, Nat.add_assoc]

/-- **A chain write of a closed track is the start variable plus its index** (in `Fin n`). -/
theorem wvar_chainStep_eq_add {T : Task (Fin n)} (hct : M8Ring.ClosedTrack T)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π)
    {i : Fin π.length} (hlev : n ≤ lev π i) (k : Fin n) :
    wvar π (chainStep π i ⟨(k : ℕ), lt_of_lt_of_le k.2 hlev⟩)
      = wvar π (chainStep π i ⟨0, lev_pos π i⟩) + k := by
  refine Fin.ext ?_
  rw [chainStep_val hct hval (lt_of_lt_of_le k.2 hlev), Fin.val_add]

/-! ### §2  A chain of length `>= n` visits every variable -/

/-- **The chain of a closed track visits every variable once it has `n` steps.** -/
theorem mem_chainVars_of_le {T : Task (Fin n)} (hct : M8Ring.ClosedTrack T)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π)
    {i : Fin π.length} (hlev : n ≤ lev π i) : ∀ v : Fin n, v ∈ chainVars π i := by
  classical
  intro v
  have hinj : Function.Injective
      (fun k : Fin n => wvar π (chainStep π i ⟨0, lev_pos π i⟩) + k) := fun k k' h =>
    add_left_cancel h
  have hsurj : Function.Surjective
      (fun k : Fin n => wvar π (chainStep π i ⟨0, lev_pos π i⟩) + k) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨k, hk⟩ := hsurj v
  have hstep : wvar π (chainStep π i ⟨(k : ℕ), lt_of_lt_of_le k.2 hlev⟩) = v := by
    rw [wvar_chainStep_eq_add hct hval hlev k]
    exact hk
  rw [← hstep]
  exact List.mem_ofFn.mpr ⟨⟨(k : ℕ), lt_of_lt_of_le k.2 hlev⟩, rfl⟩

/-- **A chain of a closed track of length `>= n` has exactly `n` distinct variables.** -/
theorem chainVars_dedup_eq {T : Task (Fin n)} (hct : M8Ring.ClosedTrack T)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π)
    {i : Fin π.length} (hlev : n ≤ lev π i) :
    (chainVars π i).dedup.length = n := by
  classical
  apply le_antisymm (dedup_chainVars_le π i)
  have hmem : ∀ v : Fin n, v ∈ (chainVars π i).dedup := fun v =>
    List.mem_dedup.mpr (mem_chainVars_of_le hct hval hlev v)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ (chainVars π i).dedup.toFinset :=
    fun v _ => by simpa using hmem v
  have h1 : n ≤ (chainVars π i).dedup.toFinset.card := by
    simpa using Finset.card_le_card hsub
  have h2 : (chainVars π i).dedup.toFinset.card = (chainVars π i).dedup.length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  omega

/-- **THE DEPTH OF A CLOSED-TRACK CHAIN IS `n` PLUS ITS LAPS.**  On a closed track the depth
currency and the laps currency coincide: no information is lost or gained by switching. -/
theorem lev_eq_n_add_laps {T : Task (Fin n)} (hct : M8Ring.ClosedTrack T)
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π)
    {i : Fin π.length} (hlev : n ≤ lev π i) :
    lev π i = n + laps π i := by
  have h1 := lev_eq_distinct_add_laps π i
  have h2 := chainVars_dedup_eq hct hval hlev
  omega

/-- A finite check over the window `(i, m)` implies its unbounded form. -/
theorem forall_of_range_imp_lt {π : List (Action (Fin n))} {i : Fin π.length} {m : ℕ}
    {P : ℕ → Prop}
    (h : ∀ k ∈ List.range (m + 1), i.1 < k → k < m → P k) :
    ∀ k, i.1 < k → k < m → P k := by
  intro k h1 h2
  exact h k (List.mem_range.mpr (by omega)) h1 h2

/-! ### §3  The witness: a shortest plan of the certified closed track `N4` laps

Positions `0,1,2,3,4,5,9` of `M8Ring.N4.plan` form one chain, writing the variables
`0,1,2,3,0,1,2` — one full lap and a bit — so `lev = 6 > n = 4`. -/

/-- A chain step is pinned by the first read of the written variable before its next write. -/
theorem justR_eq_some_of_first {π : List (Action (Fin n))} {i j : Fin π.length}
    (hij : i.1 < j.1) (hread : preAt π j.1 = some (wvar π i))
    (hnowr : ∀ k, i.1 < k → k ≤ j.1 → effAt π k ≠ some (wvar π i))
    (hfirst : ∀ k, i.1 < k → k < j.1 → preAt π k ≠ some (wvar π i)) :
    justR π i = some j := by
  have hwv : effAt π i.1 = some (wvar π i) := effAt_getElem i.2
  have hpos : j.1 < nxt π i := by
    by_contra hcon
    have h1 : i.1 < nxt π i := nxt_gt π i
    have h2 : nxt π i < π.length := by
      rcases Nat.lt_or_ge (nxt π i) π.length with h | h
      · exact h
      · omega
    exact hnowr (nxt π i) h1 (by omega) (nxt_spec π i h2)
  have hex : ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i) :=
    ⟨j.1, hij, hpos, hread⟩
  rw [justR, dif_pos hex]
  have hfind : Nat.find hex = j.1 := by
    refine le_antisymm (Nat.find_min' hex ⟨hij, hpos, hread⟩) ?_
    by_contra hcon
    have hlt : Nat.find hex < j.1 := by omega
    exact hfirst (Nat.find hex) (Nat.find_spec hex).1 hlt (Nat.find_spec hex).2.2
  exact congrArg some (Fin.ext hfind)

/-! ### §3  The witness: a shortest plan of the certified closed track `N4` laps

`M8Ring.N4` is a closed-track task with `minLen = 12`; its `RingMax` plan is therefore shortest.
Positions `0,1,2,3,4,5,9` of that plan form one justification chain, writing the variables
`0,1,2,3,0,1,2` — one full lap and a bit — so `lev = 6 > 4 = n`. -/

namespace N4W

open M8Ring Strips11.Witness

theorem closedTrackN4 : M8Ring.ClosedTrack M8Ring.N4.T := by
  constructor
  · intro a ha
    exact M8Ring.N4.closedTrack_edges a (by simpa [M8Ring.N4.T] using ha)
  · intro u
    obtain ⟨a, ha, hpre⟩ := M8Ring.N4.closedTrack_reads u
    exact ⟨a, by simpa [M8Ring.N4.T] using ha, hpre⟩

/-- The plan is shortest: its length is the machine-checked optimum `12`. -/
theorem plan_is_shortest : M8Ring.N4.plan.length = minLen M8Ring.N4.T := by
  rw [M8Ring.N4.plan_len, M8Ring.N4.T_minLen]

def i0 : Fin M8Ring.N4.plan.length := ⟨0, by decide⟩
def i1 : Fin M8Ring.N4.plan.length := ⟨1, by decide⟩
def i2 : Fin M8Ring.N4.plan.length := ⟨2, by decide⟩
def i3 : Fin M8Ring.N4.plan.length := ⟨3, by decide⟩
def i4 : Fin M8Ring.N4.plan.length := ⟨4, by decide⟩
def i5 : Fin M8Ring.N4.plan.length := ⟨5, by decide⟩
def i9 : Fin M8Ring.N4.plan.length := ⟨9, by decide⟩

theorem j01 : justR M8Ring.N4.plan i0 = some i1 := by
  refine justR_eq_some_of_first (i := i0) (j := i1) (by decide) (by decide) ?_ ?_
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i0) (m := (i1 : ℕ) + 1)
      (P := fun k => effAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i0))
      (by decide) k h1 (by omega)
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i0) (m := (i1 : ℕ))
      (P := fun k => preAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i0))
      (by decide) k h1 h2

theorem j12 : justR M8Ring.N4.plan i1 = some i2 := by
  refine justR_eq_some_of_first (i := i1) (j := i2) (by decide) (by decide) ?_ ?_
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i1) (m := (i2 : ℕ) + 1)
      (P := fun k => effAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i1))
      (by decide) k h1 (by omega)
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i1) (m := (i2 : ℕ))
      (P := fun k => preAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i1))
      (by decide) k h1 h2

theorem j23 : justR M8Ring.N4.plan i2 = some i3 := by
  refine justR_eq_some_of_first (i := i2) (j := i3) (by decide) (by decide) ?_ ?_
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i2) (m := (i3 : ℕ) + 1)
      (P := fun k => effAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i2))
      (by decide) k h1 (by omega)
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i2) (m := (i3 : ℕ))
      (P := fun k => preAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i2))
      (by decide) k h1 h2

theorem j34 : justR M8Ring.N4.plan i3 = some i4 := by
  refine justR_eq_some_of_first (i := i3) (j := i4) (by decide) (by decide) ?_ ?_
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i3) (m := (i4 : ℕ) + 1)
      (P := fun k => effAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i3))
      (by decide) k h1 (by omega)
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i3) (m := (i4 : ℕ))
      (P := fun k => preAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i3))
      (by decide) k h1 h2

theorem j45 : justR M8Ring.N4.plan i4 = some i5 := by
  refine justR_eq_some_of_first (i := i4) (j := i5) (by decide) (by decide) ?_ ?_
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i4) (m := (i5 : ℕ) + 1)
      (P := fun k => effAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i4))
      (by decide) k h1 (by omega)
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i4) (m := (i5 : ℕ))
      (P := fun k => preAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i4))
      (by decide) k h1 h2

theorem j59 : justR M8Ring.N4.plan i5 = some i9 := by
  refine justR_eq_some_of_first (i := i5) (j := i9) (by decide) (by decide) ?_ ?_
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i5) (m := (i9 : ℕ) + 1)
      (P := fun k => effAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i5))
      (by decide) k h1 (by omega)
  · intro k h1 h2
    exact forall_of_range_imp_lt (π := M8Ring.N4.plan) (i := i5) (m := (i9 : ℕ))
      (P := fun k => preAt M8Ring.N4.plan k ≠ some (wvar M8Ring.N4.plan i5))
      (by decide) k h1 h2

/-- The last step of the chain has no justification witness. -/
theorem j9none : justR M8Ring.N4.plan i9 = none := by
  by_contra hne
  cases hj : justR M8Ring.N4.plan i9 with
  | none => exact hne hj
  | some j =>
      obtain ⟨h1, h2, h3⟩ := justR_spec hj
      have hle : nxt M8Ring.N4.plan i9 ≤ M8Ring.N4.plan.length := nxt_le _ _
      have hlen : M8Ring.N4.plan.length = 12 := M8Ring.N4.plan_len
      have hi9 : (i9 : ℕ) = 9 := rfl
      have hj' : j.1 = 10 ∨ j.1 = 11 := by
        have := j.isLt
        omega
      rcases hj' with h | h
      · rw [h] at h3
        exact absurd h3 (by decide)
      · rw [h] at h3
        exact absurd h3 (by decide)

theorem lev_i9 : lev M8Ring.N4.plan i9 = 1 := by
  have h1 : rIter M8Ring.N4.plan 1 i9 = none := by
    rw [rIter_one]; exact j9none
  have hle : lev M8Ring.N4.plan i9 ≤ 1 := Nat.find_min' _ h1
  have := lev_pos M8Ring.N4.plan i9
  omega

/-- **The chain through position `0` of the shortest plan has depth `7 > n = 4`.** -/
theorem lev_i0 : lev M8Ring.N4.plan i0 = 7 := by
  rw [lev_succ j01, lev_succ j12, lev_succ j23, lev_succ j34, lev_succ j45, lev_succ j59, lev_i9]

/-- **A machine-checked negative**: the closed track `N4` (a single `D`-class on 4 variables with
`minLen = 12`) has a SHORTEST plan whose justification chain is longer than `n`.  So no
"a chain visits each variable at most once / at most `c n` times with `c < 3/2`" argument can
work on this family: laps really occur. -/
theorem shortest_plan_with_deep_chain :
    ∃ π : List (Action (Fin 4)), M8Ring.N4.T.Solves π ∧ π.length = minLen M8Ring.N4.T ∧
      ∃ i : Fin π.length, 4 < lev π i :=
  ⟨M8Ring.N4.plan, M8Ring.N4.plan_solves, plan_is_shortest, ⟨i0, by rw [lev_i0]; omega⟩⟩


/-- **The route constraint, in the currency of the question.**  Any bound `p` that holds for the
shortest plans of the closed track `N4` must satisfy `7 <= p 4`: the depth of a shortest plan is at
least `7`, so `DepthBound`/`ShortRunBound` on closed tracks cannot be as small as `p 4 = 6` and the
chain is `n + 3` at `n = 4`. -/
theorem n4_depth_lower {p : ℕ → ℕ}
    (h : ∀ (π : List (Action (Fin 4))), M8Ring.N4.T.Solves π →
      π.length = minLen M8Ring.N4.T → depth π ≤ p 4) : 7 ≤ p 4 := by
  have hd := h M8Ring.N4.plan M8Ring.N4.plan_solves plan_is_shortest
  have h1 : lev M8Ring.N4.plan i0 ≤ depth M8Ring.N4.plan := lev_le_depth _ _
  rw [lev_i0] at h1
  omega

/-- The chain of depth `7` has exactly `n = 4` distinct variables and `laps = 3`. -/
theorem laps_i0 : laps M8Ring.N4.plan i0 = 3 := by
  have h := lev_eq_n_add_laps closedTrackN4 M8Ring.N4.plan_solves.1
    (i := i0) (by rw [lev_i0]; omega)
  rw [lev_i0] at h
  omega

end N4W

end ClosedChain

/-! ### Audit -/

#print axioms Strips11.ClosedChain.dep_chainStep
#print axioms Strips11.ClosedChain.chainStep_succ_val
#print axioms Strips11.ClosedChain.chainStep_val
#print axioms Strips11.ClosedChain.wvar_chainStep_eq_add
#print axioms Strips11.ClosedChain.mem_chainVars_of_le
#print axioms Strips11.ClosedChain.chainVars_dedup_eq
#print axioms Strips11.ClosedChain.lev_eq_n_add_laps
#print axioms Strips11.ClosedChain.justR_eq_some_of_first
#print axioms Strips11.ClosedChain.N4W.lev_i0
#print axioms Strips11.ClosedChain.N4W.shortest_plan_with_deep_chain
#print axioms Strips11.ClosedChain.N4W.laps_i0
#print axioms Strips11.ClosedChain.N4W.n4_depth_lower
