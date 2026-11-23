import StripsOneOne.MXFreshFree
import StripsOneOne.MXParallel

/-!
# Concurrency and re-made choices in cheapest runs (§47, UB round 13)

Round 13 of the upper-bound path.  Target: every cheapest MX run has `poly(k, m)` moves.  HD closed
the zero-player case for all instances (`MXParallel.zp_dist_general`, `zpB k m`).  Cheapest runs
differ from zero-player trajectories in two ways: **concurrency** (several holes active; a run of two
token-disjoint walkers violates `SeqAt` at its first step, so "make the run zero-player on its arcs"
is impossible in general) and **re-made choices** (a token leaves the same state towards different
targets).  This file shows that each of the two alone is harmless, and reduces the target to runs
that need both in unboundedly many disjoint stretches.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms; any MX instance with
symmetric twins — no single-lock or free-state hypotheses).
* *Segments, zero-player from their own start.*  `shC`/`shO` (a run seen from time `p`),
  `shift_isRun`, `shift_retProp`, `SegZP` (the shifted segment is `SeqAt` in the instance of the arcs
  it uses, back-moves measured inside the segment); **`seg_reach`** (such a segment is bridged by
  `≤ zpB k m` moves), **`segs_reach`** / **`shortest_le_segs`** (a run cut into `r` such segments:
  distance `≤ r·zpB k m`), `segZP_cut` (a pending non-back move whose arc the segment uses forces a
  cut).
* *Reordering.*  **`walkEq_isShortest`** (walk-equivalent runs of a cheapest run are cheapest),
  `swapO`/`swapC`, **`swap_run`** (exchanging a jump with its predecessor keeps all walks),
  `swap_shortest`.
* *Functional walks (no re-made choice), concurrency unrestricted.*  `FunList` (equal entries have
  equal successors), `fl_per`, `fl_iter`, **`fl_between`**, **`fl_lap`** (functional sequences are
  periodic from the first repetition: the last entry recurs between any two equal entries, and a
  lap of the last entry passes every repeated entry), `card_between`; walk/time plumbing
  (`walkOf_prefix`, `walkOf_time`, `walkOf_last`, `entT`), `fun_between`, `fun_lap`,
  `ent_le_final`, `final_le_twin` (return property), **`fun_threshold`** (lap deletion: deleting the
  last lap of every token with `≥ j` final-state entries is blocked only if some token has between
  `j` and `j + 1` of them) and **`fun_shortest`**: *a cheapest run in which every token's walk is
  functional has at most `m·(2k + 3)` moves.*
* *Mixed segments.*  `nMoves_shift`, **`shift_isShortest`** (sub-runs of cheapest runs are cheapest),
  **`remade_shortest`** (`r` segments with functional walks: `≤ r·m·(2k + 3)` moves) and
  **`mixed_shortest`**: *a cheapest run cut into `r` segments, each zero-player from its own start on
  its own arcs or with functional walks, has at most `r·(zpB k m + m(2k + 3))` moves.*
* **`closed_frozen`**: in a cheapest run, a set of tokens closed under the final-partner map that sits
  on its final states at some time never moves afterwards.

**Paper (ro/sec47/paths.md, UB-26, UB-27).**  Trace anatomy (every move is one step of a token and
one step of a hole; ≤ 2 causal predecessors and successors; forks); the answer to HD's question on
re-offered abandoned choices; the open case: stretches with concurrency *and* re-made choices.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

section Segment

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The configurations of a run seen from time `p`. -/
def shC (conf : ℕ → Conf k m) (p : ℕ) : ℕ → Conf k m := fun t => conf (p + t)

/-- The steps of a run seen from time `p`. -/
def shO (o : ℕ → Option (Fin k × Fin m)) (p : ℕ) : ℕ → Option (Fin k × Fin m) :=
  fun t => o (p + t)

lemma shift_isRun (h : IsRun I conf o L) {p n : ℕ} (hpn : p + n ≤ L) :
    IsRun I (shC conf p) (shO o p) n := by
  intro t ht
  have := h (p + t) (by omega)
  simp only [shC, shO]
  rw [show p + (t + 1) = p + t + 1 by omega]
  exact this

lemma shift_retProp (hret : RetProp I conf o L) {p n : ℕ} (hpn : p + n ≤ L) :
    RetProp I (shC conf p) (shO o p) n := by
  intro z a b hb hab t₀ h1 h2 s₀ hot
  obtain ⟨t, c1, c2, i, s, hos, hi, htw⟩ :=
    hret z (p + a) (p + b) (by omega) hab (p + t₀) (by omega) (by omega) s₀ hot
  have hos' : shO o p (t - p) = some (i, s) := by
    simp only [shO]; rw [show p + (t - p) = t by omega]; exact hos
  exact ⟨t - p, by omega, by omega, i, s, hos', hi, htw⟩

/-- **A segment that is zero-player from its own start on its own arcs**: the run seen from `p`,
for `n` steps, is `SeqAt` in the instance of the arcs it uses during those `n` steps (back-moves are
measured inside the segment). -/
def SegZP (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (p n : ℕ) :
    Prop :=
  ∀ t, t < n → SeqAt (usedI I (shC conf p) (shO o p) n) (shC conf p) (shO o p) t

/-- **One segment costs at most `zpB k m`.**  If `[p, p + n)` is zero-player from its own start on
its own arcs, then `conf (p + n)` is reachable from `conf p` with at most `zpB k m` moves (any MX
instance: `zp_dist_general` applied to the shifted run in the sub-instance of its arcs). -/
theorem seg_reach (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {p n : ℕ} (hpn : p + n ≤ L) (hseg : SegZP I conf o p n) :
    ∃ N, N ≤ Parallel.zpB k m ∧ Reach I (conf p) (conf (p + n)) N := by
  have hr := shift_isRun h hpn
  have hzp := Parallel.zp_dist_general (I := usedI I (shC conf p) (shO o p) n) hI
    (usedI_isRun hr) (shift_retProp hret hpn) hseg
    (fun t ht j => hown (p + t) (by omega) j) (fun t => mv (p + t))
    (fun t ht => hmv (p + t) (by omega)) (j := n) le_rfl
  obtain ⟨N, hN, hR⟩ := hzp.1
  refine ⟨N, hN, ?_⟩
  have := restrict_reach hR
  simpa [shC] using this


/-- **Segment reduction.**  Let a run of moves (return property, owners, symmetric twins; any MX
instance) be cut at `0 = c 0 ≤ c 1 ≤ … ≤ c r = L` into `r` segments, each zero-player from its own
start on its own arcs.  Then `conf L` is reachable from `conf 0` with at most `r · zpB k m` moves. -/
theorem segs_reach (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (c : ℕ → ℕ) (r : ℕ) (hc0 : c 0 = 0) (hcr : c r = L) (hmono : Monotone c)
    (hseg : ∀ i, i < r → SegZP I conf o (c i) (c (i + 1) - c i)) :
    ∃ N, N ≤ r * Parallel.zpB k m ∧ Reach I (conf 0) (conf L) N := by
  have key : ∀ i, i ≤ r → ∃ N, N ≤ i * Parallel.zpB k m ∧ Reach I (conf 0) (conf (c i)) N := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨0, by simp, ?_⟩
      have := MX.reach_prefix h (a := 0) (Nat.zero_le L)
      rw [hc0]; simpa [nMoves] using this
    | succ i ih =>
      intro hi
      obtain ⟨N₁, hN₁, hR₁⟩ := ih (by omega)
      have hci : c i ≤ c (i + 1) := hmono (Nat.le_succ i)
      have hcL : c (i + 1) ≤ L := hcr ▸ hmono hi
      obtain ⟨N₂, hN₂, hR₂⟩ := seg_reach hI h hret hown mv hmv (p := c i) (n := c (i + 1) - c i)
        (by omega) (hseg i (by omega))
      rw [show c i + (c (i + 1) - c i) = c (i + 1) by omega] at hR₂
      exact ⟨N₁ + N₂, by rw [Nat.succ_mul]; omega, MX.reach_trans hR₁ hR₂⟩
  have := key r le_rfl
  rwa [hcr] at this

/-- **Cheapest runs are paid by segments.**  If some run between the end points of a cheapest run
(of any MX instance) can be cut into `r` segments that are zero-player from their own start on
their own arcs, the cheapest run has at most `r · zpB k m` moves. -/
theorem shortest_le_segs (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (c : ℕ → ℕ) (r : ℕ) (hc0 : c 0 = 0) (hcr : c r = L) (hmono : Monotone c)
    (hseg : ∀ i, i < r → SegZP I conf o (c i) (c (i + 1) - c i))
    {conf₀ : ℕ → Conf k m} {o₀ : ℕ → Option (Fin k × Fin m)} {L₀ : ℕ}
    (hsh : IsShortest I conf₀ o₀ L₀) (h0 : conf₀ 0 = conf 0) (hL : conf₀ L₀ = conf L) :
    nMoves o₀ L₀ ≤ r * Parallel.zpB k m := by
  obtain ⟨N, hN, hR⟩ := segs_reach hI h hret hown mv hmv c r hc0 hcr hmono hseg
  exact (hsh.2 N (by rw [h0, hL]; exact hR)).trans hN

/-- **A segment cannot contain a pending move it executes.**  If at time `p + t` of a segment a
token `u` other than the mover can move `σ → s`, `u` uses this arc at another time `p + t'` of the
segment, and the option is not a back-move inside the segment, then the segment is not zero-player
on its own arcs.  (Concurrent activity sharing a token, and options re-offered after a choice, must
be cut.) -/
theorem segZP_cut {p n t t' : ℕ} (ht : t < n) (ht' : t' < n) {u : Fin k} {s : Fin m}
    (hcan : I.CanMove (conf (p + t)) u s) (hne : o (p + t) ≠ some (u, s))
    (huse : o (p + t') = some (u, s) ∧ conf (p + t') u = conf (p + t) u)
    (hnb : ¬ BackAt (usedI I (shC conf p) (shO o p) n) (shC conf p) (shO o p) t u s) :
    ¬ SegZP I conf o p n := by
  intro hseg
  apply hnb
  refine hseg t ht u s ⟨⟨hcan.1, t', ht', u, huse.1, huse.2⟩, hcan.2.1, hcan.2.2⟩ hne

end Segment

/-! ### Walk-equivalent reorderings of cheapest runs

Any linearisation of the trace of a cheapest run is again cheapest, so the cut points of the segment
reduction may be chosen after reordering.  Formal reordering primitive: exchanging two adjacent
moves of different tokens when the second is not a continuation of the first (`jump_commute`). -/

section Reorder

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Walk-equivalent runs of a cheapest run are cheapest.** -/
theorem walkEq_isShortest (hsh : IsShortest I conf o L) {conf' : ℕ → Conf k m}
    {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ} (h' : IsRun I conf' o' L')
    (hw : WalkEq conf o L conf' o' L') : IsShortest I conf' o' L' := by
  have hend : conf' L' = conf L := by
    funext z
    rw [conf_end_walk h' z, conf_end_walk hsh.1 z, hw.2 z, hw.1]
  have hcost : nMoves o' L' = nMoves o L := by
    rw [nMoves_eq_sum_walk, nMoves_eq_sum_walk]
    exact Finset.sum_congr rfl (fun z _ => by rw [hw.2 z])
  refine ⟨h', fun N hN => ?_⟩
  rw [hcost]
  exact hsh.2 N (by rw [← hw.1, ← hend]; exact hN)

/-- The steps with positions `t` and `t + 1` exchanged. -/
def swapO (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) : ℕ → Option (Fin k × Fin m) :=
  fun u => if u = t then o (t + 1) else if u = t + 1 then o t else o u

/-- The configurations with the one at `t + 1` replaced by `c'`. -/
def swapC (conf : ℕ → Conf k m) (t : ℕ) (c' : Conf k m) : ℕ → Conf k m :=
  fun u => if u = t + 1 then c' else conf u

lemma tgtOf_comm {z : Fin k} {x y : Option (Fin k × Fin m)} {i i' : Fin k} {s s' : Fin m}
    (hx : x = some (i, s)) (hy : y = some (i', s')) (hii : i ≠ i') :
    (tgtOf z x).toList ++ (tgtOf z y).toList = (tgtOf z y).toList ++ (tgtOf z x).toList := by
  subst hx hy
  by_cases hz : i = z
  · subst hz; simp [tgtOf, Ne.symm hii]
  · simp [tgtOf, hz]

/-- **Swapping a jump.**  If the move at `t + 1` is by another token and is not a continuation of the
move at `t`, exchanging the two gives a run with the same walks (and the same end points). -/
theorem swap_run (hI : I.SymmTwin) (h : IsRun I conf o L) {t : ℕ} (htL : t + 1 < L)
    {i i' : Fin k} {s s' : Fin m} (hot : o t = some (i, s)) (hot' : o (t + 1) = some (i', s'))
    (hii : i ≠ i') (hjump : I.twin s' ≠ some (conf t i)) :
    IsRun I (swapC conf t (Function.update (conf t) i' s')) (swapO o t) L ∧
      WalkEq conf o L (swapC conf t (Function.update (conf t) i' s')) (swapO o t) L := by
  obtain ⟨c1, c2, e⟩ := jump_commute hI h htL hot hot' hii hjump
  set c' := Function.update (conf t) i' s' with hc'
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rcases Nat.lt_trichotomy u t with hlt | heq | hgt
    · have h1 : swapO o t u = o u := by simp [swapO, show u ≠ t by omega, show u ≠ t + 1 by omega]
      have h2 : swapC conf t c' u = conf u := by simp [swapC, show u ≠ t + 1 by omega]
      have h3 : swapC conf t c' (u + 1) = conf (u + 1) := by
        simp [swapC, show u ≠ t by omega]
      rw [h1, h2, h3]; exact h u hu
    · subst heq
      have h1 : swapO o u u = some (i', s') := by simp [swapO, hot']
      have h2 : swapC conf u c' u = conf u := by simp [swapC]
      have h3 : swapC conf u c' (u + 1) = c' := by simp [swapC]
      rw [h1, h2, h3]
      exact ⟨c1, rfl⟩
    · rcases Nat.lt_or_ge (t + 1) u with hlt' | hge
      · have h1 : swapO o t u = o u := by
          simp [swapO, show u ≠ t by omega, show u ≠ t + 1 by omega]
        have h2 : swapC conf t c' u = conf u := by simp [swapC, show u ≠ t + 1 by omega]
        have h3 : swapC conf t c' (u + 1) = conf (u + 1) := by
          simp [swapC, show u ≠ t by omega]
        rw [h1, h2, h3]; exact h u hu
      · have hu1 : u = t + 1 := by omega
        subst hu1
        have h1 : swapO o t (t + 1) = some (i, s) := by simp [swapO, hot]
        have h2 : swapC conf t c' (t + 1) = c' := by simp [swapC]
        have h3 : swapC conf t c' (t + 1 + 1) = conf (t + 2) := by simp [swapC]
        rw [h1, h2, h3]
        exact ⟨c2, e⟩
  · simp [swapC]
  · intro z
    have key : ∀ n, (n ≤ t ∨ t + 2 ≤ n) → walkOf (swapO o t) n z = walkOf o n z := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        rcases Nat.lt_or_ge n t with hlt | hge
        · rw [walkOf_succ, walkOf_succ, ih (Or.inl (by omega))]
          simp [swapO, show n ≠ t by omega, show n ≠ t + 1 by omega]
        · rcases Nat.lt_or_ge (t + 1) n with hlt' | hge'
          · rw [walkOf_succ, walkOf_succ, ih (Or.inr (by omega))]
            simp [swapO, show n ≠ t by omega, show n ≠ t + 1 by omega]
          · have hn1 : n = t + 1 := by omega
            subst hn1
            rw [walkOf_succ, walkOf_succ, walkOf_succ, walkOf_succ]
            have hw : walkOf (swapO o t) t z = walkOf o t z := by
              clear ih hn hge hge'
              have : ∀ n, n ≤ t → walkOf (swapO o t) n z = walkOf o n z := by
                intro n
                induction n with
                | zero => intro _; rfl
                | succ n ih' =>
                  intro hn'
                  rw [walkOf_succ, walkOf_succ, ih' (by omega)]
                  simp [swapO, show n ≠ t by omega, show n ≠ t + 1 by omega]
              exact this t le_rfl
            have e1 : swapO o t t = o (t + 1) := by simp [swapO]
            have e2 : swapO o t (t + 1) = o t := by simp [swapO]
            rw [hw, e1, e2, List.append_assoc, List.append_assoc,
              tgtOf_comm hot' hot (Ne.symm hii)]
    exact key L (Or.inr (by omega))

/-- **Swapped cheapest runs are cheapest.** -/
theorem swap_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {t : ℕ} (htL : t + 1 < L)
    {i i' : Fin k} {s s' : Fin m} (hot : o t = some (i, s)) (hot' : o (t + 1) = some (i', s'))
    (hii : i ≠ i') (hjump : I.twin s' ≠ some (conf t i)) :
    IsShortest I (swapC conf t (Function.update (conf t) i' s')) (swapO o t) L := by
  obtain ⟨hr, hw⟩ := swap_run hI hsh.1 htL hot hot' hii hjump
  exact walkEq_isShortest hsh hr hw

end Reorder

/-! ### Functional walks

A walk is *functional* if whenever it leaves a state it has entered, it goes to the same next state
every time (no re-made choice).  Combinatorics of functional sequences: they are periodic from the
first repetition on. -/

section FunList

variable {α : Type*}

/-- A list is functional: equal entries have equal successors. -/
def FunList (l : List α) : Prop :=
  ∀ i j, i + 1 < l.length → j + 1 < l.length → l[i]? = l[j]? → l[i + 1]? = l[j + 1]?

lemma fl_per {l : List α} (hf : FunList l) {i p : ℕ} (hip : l[i]? = l[i + p]?) :
    ∀ d, i + p + d < l.length → l[i + d]? = l[i + p + d]? := by
  intro d
  induction d with
  | zero => intro _; simpa using hip
  | succ d ih =>
    intro hd
    have := hf (i + d) (i + p + d) (by omega) (by omega) (ih (by omega))
    rw [show i + (d + 1) = i + d + 1 by omega, show i + p + (d + 1) = i + p + d + 1 by omega]
    exact this

lemma fl_iter {l : List α} (hf : FunList l) {i p : ℕ} (hip : l[i]? = l[i + p]?) :
    ∀ q d, i + p * q + d < l.length → l[i + d]? = l[i + p * q + d]? := by
  intro q
  induction q with
  | zero => intro d _; simp
  | succ q ih =>
    intro d hd
    have h1 := ih d (by rw [Nat.mul_succ] at hd; omega)
    have h2 := fl_per hf hip (p * q + d) (by rw [Nat.mul_succ] at hd; omega)
    rw [h1, show i + (p * q + d) = i + p * q + d by omega] at *
    rw [h2, show i + p + (p * q + d) = i + p * (q + 1) + d by rw [Nat.mul_succ]; omega]

/-- **Between two equal entries the last entry occurs.**  In a functional list, if `l[j] = l[j+p]`
(`p > 0`) then the last entry of `l` occurs at some index of `(j, j + p]`. -/
lemma fl_between {l : List α} (hf : FunList l) {j p : ℕ} (hp : 0 < p)
    (hj : l[j]? = l[j + p]?) (hn : j + p < l.length) :
    ∃ i, j < i ∧ i ≤ j + p ∧ l[i]? = l[l.length - 1]? := by
  set n := l.length - 1 with hndef
  set r := (n - j - 1) % p with hr
  set q := (n - j - 1) / p with hq
  have hrp : r < p := Nat.mod_lt _ hp
  have hdec : r + p * q = n - j - 1 := Nat.mod_add_div _ _
  refine ⟨j + (1 + r), by omega, by omega, ?_⟩
  have := fl_iter hf hj q (1 + r) (by omega)
  rw [this, show j + p * q + (1 + r) = n by omega]

/-- **A lap of the last entry contains every repeated entry.**  In a functional list, if `x = l[j]`
recurs at `j + p` and the last entry also occurs at an index `a` before the end, then `x` occurs at
some index of `(a, end]`. -/
lemma fl_lap {l : List α} (hf : FunList l) {j p a : ℕ} (hp : 0 < p)
    (hj : l[j]? = l[j + p]?) (hn : j + p < l.length) (ha : a + 1 < l.length)
    (haf : l[a]? = l[l.length - 1]?) :
    ∃ i, a < i ∧ i < l.length ∧ l[i]? = l[j]? := by
  by_cases hcase : a < j + p
  · exact ⟨j + p, hcase, hn, hj.symm⟩
  push Not at hcase
  by_contra hno
  push Not at hno
  set n := l.length - 1 with hndef
  set lam := n - a with hlam
  set r := (a - j) % p with hr
  set q := (a - j) / p with hq
  have hrp : r < p := Nat.mod_lt _ hp
  have hdec : r + p * q = a - j := Nat.mod_add_div _ _
  have hshift : ∀ d, d ≤ lam → l[j + r + d]? = l[a + d]? := by
    intro d hd
    have := fl_iter hf hj q (r + d) (by omega)
    rw [show j + (r + d) = j + r + d by omega, show j + p * q + (r + d) = a + d by omega] at this
    exact this
  have hper : l[j + r]? = l[j + r + lam]? := by
    have h0 := hshift 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at h0
    rw [hshift lam le_rfl, show a + lam = n by omega, ← haf, h0]
  set d0 := p - r with hd0
  set d1 := 1 + (d0 - 1) % lam with hd1
  set q2 := (d0 - 1) / lam with hq2
  have hlpos : 0 < lam := by omega
  have hd1l : (d0 - 1) % lam < lam := Nat.mod_lt _ hlpos
  have hdec2 : (d0 - 1) % lam + lam * q2 = d0 - 1 := Nat.mod_add_div _ _
  have := fl_iter hf hper q2 d1 (by omega)
  rw [show j + r + lam * q2 + d1 = j + p by omega, hshift d1 (by omega)] at this
  exact hno (a + d1) (by omega) (by omega) (by rw [this, hj])

end FunList

/-- Counting through gaps: if between any two elements of `A` there is an element of `B`, then
`|A| ≤ |B| + 1`. -/
lemma card_between : ∀ (A B : Finset ℕ), (∀ a ∈ A, ∀ a' ∈ A, a < a' → ∃ b ∈ B, a < b ∧ b ≤ a') →
    A.card ≤ B.card + 1 := by
  intro A
  induction A using Finset.induction_on_max with
  | empty => intro _ _; simp
  | insert a s hlt ih =>
    intro B hB
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem has]
    rcases s.eq_empty_or_nonempty with he | hne
    · subst he; simp
    set c := s.max' hne with hc
    have hcs : c ∈ s := s.max'_mem hne
    obtain ⟨b, hbB, hcb, hba⟩ := hB c (Finset.mem_insert_of_mem hcs) a (Finset.mem_insert_self a s)
      (hlt c hcs)
    have h1 := ih (B.filter (· ≤ c)) (by
      intro x hx x' hx' hxx
      obtain ⟨b', hb', h1, h2⟩ := hB x (Finset.mem_insert_of_mem hx) x'
        (Finset.mem_insert_of_mem hx') hxx
      exact ⟨b', Finset.mem_filter.2 ⟨hb', h2.trans (s.le_max' x' hx')⟩, h1, h2⟩)
    have h2 : (B.filter (· ≤ c)).card < B.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
      have := hsub hbB
      simp only [Finset.mem_filter] at this
      omega
    omega

section WalkIndex

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma walkOf_prefix (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) {a b : ℕ} (hab : a ≤ b) :
    walkOf o a z <+: walkOf o b z := by
  induction b, hab using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih => rw [walkOf_succ]; exact ih.trans (List.prefix_append _ _)

lemma walkOf_len_mono (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) {a b : ℕ} (hab : a ≤ b) :
    (walkOf o a z).length ≤ (walkOf o b z).length :=
  (walkOf_prefix o z hab).length_le

lemma walkOf_len_move {t : ℕ} {z : Fin k} {y : Fin m} (hot : o t = some (z, y)) :
    (walkOf o (t + 1) z).length = (walkOf o t z).length + 1 := by
  rw [walkOf_succ, hot]; simp [tgtOf]

lemma walkOf_get_move {t : ℕ} (htL : t < L) {z : Fin k} {y : Fin m} (hot : o t = some (z, y)) :
    (walkOf o L z)[(walkOf o t z).length]? = some y := by
  obtain ⟨rest, hr⟩ := walkOf_prefix o z (show t + 1 ≤ L by omega)
  rw [← hr, walkOf_succ, hot]
  simp [tgtOf]

lemma walkOf_time (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) : ∀ n i,
    i < (walkOf o n z).length → ∃ t, t < n ∧ (walkOf o t z).length = i ∧
      ∃ y, o t = some (z, y) ∧ (walkOf o n z)[i]? = some y := by
  intro n
  induction n with
  | zero => intro i hi; simp [walkOf] at hi
  | succ n ih =>
    intro i hi
    by_cases hlt : i < (walkOf o n z).length
    · obtain ⟨t, h1, h2, y, h3, h4⟩ := ih i hlt
      refine ⟨t, by omega, h2, y, h3, ?_⟩
      rw [walkOf_succ, List.getElem?_append_left hlt]; exact h4
    · rw [walkOf_succ] at hi
      cases hz : tgtOf z (o n) with
      | none => rw [hz] at hi; simp at hi; omega
      | some y =>
        rw [hz] at hi
        simp at hi
        have hi' : i = (walkOf o n z).length := by omega
        refine ⟨n, by omega, hi'.symm, y, ?_, ?_⟩
        · unfold tgtOf at hz
          cases hon : o n with
          | none => rw [hon] at hz; simp at hz
          | some p =>
            obtain ⟨j, x⟩ := p
            rw [hon] at hz
            simp only at hz
            split_ifs at hz with hjz
            · subst hjz; simp at hz; rw [hz]
        · rw [walkOf_succ, hz, hi']; simp

lemma walkOf_last (h : IsRun I conf o L) {z : Fin k} (hne : 0 < (walkOf o L z).length) :
    (walkOf o L z)[(walkOf o L z).length - 1]? = some (conf L z) := by
  rw [conf_end_walk h z, ← List.getLast?_eq_getElem?]
  cases hl : (walkOf o L z).getLast? with
  | none => rw [List.getLast?_eq_none_iff] at hl; rw [hl] at hne; simp at hne
  | some y => rfl

/-- Entry times of `z` into `y` among the first `L` steps. -/
noncomputable def entT (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (z : Fin k) (y : Fin m) :
    Finset ℕ :=
  open Classical in (Finset.range L).filter (fun t => o t = some (z, y))

lemma mem_entT {z : Fin k} {y : Fin m} {t : ℕ} : t ∈ entT o L z y ↔ t < L ∧ o t = some (z, y) := by
  classical
  unfold entT; simp

/-- **Functional walks: between two entries of a state, the final state is entered.** -/
theorem fun_between (h : IsRun I conf o L) {w : Fin k} (hf : FunList (walkOf o L w))
    {x : Fin m} {t1 t2 : ℕ} (h12 : t1 < t2) (h2L : t2 < L) (ho1 : o t1 = some (w, x))
    (ho2 : o t2 = some (w, x)) : ∃ t, t1 < t ∧ t ≤ t2 ∧ o t = some (w, conf L w) := by
  have hm1 := walkOf_len_move ho1
  have hm2 := walkOf_len_move ho2
  have hmono := walkOf_len_mono o w (show t1 + 1 ≤ t2 by omega)
  have hmono2 := walkOf_len_mono o w (show t2 + 1 ≤ L by omega)
  have hg1 := walkOf_get_move (L := L) (by omega) ho1
  have hg2 := walkOf_get_move (L := L) h2L ho2
  have hlast := walkOf_last h (z := w) (by omega)
  have htime := walkOf_time o w L
  generalize hc1 : (walkOf o t1 w).length = c1 at *
  generalize hc2 : (walkOf o t2 w).length = c2 at *
  generalize hWd : walkOf o L w = W at *
  obtain ⟨i, hi1, hi2, hi3⟩ := fl_between hf (j := c1) (p := c2 - c1) (by omega)
    (by rw [show c1 + (c2 - c1) = c2 by omega, hg1, hg2]) (by omega)
  rw [hlast] at hi3
  obtain ⟨t, htn, hti, y, hoy, hgy⟩ := htime i (by omega)
  rw [hgy] at hi3
  have hy : y = conf L w := Option.some.inj hi3
  refine ⟨t, ?_, ?_, by rw [hoy, hy]⟩
  · by_contra hc; push Not at hc
    have := walkOf_len_mono o w hc
    omega
  · by_contra hc; push Not at hc
    have := walkOf_len_mono o w (show t2 + 1 ≤ t by omega)
    omega

/-- **Functional walks: a final lap re-enters every repeated state.**  If `w` enters `x` twice, and
enters its final state at `e'` and moves again later, then `w` enters `x` after `e'`. -/
theorem fun_lap (h : IsRun I conf o L) {w : Fin k} (hf : FunList (walkOf o L w))
    {x : Fin m} {t1 t2 e' e'' : ℕ} (h12 : t1 < t2) (h2L : t2 < L) (ho1 : o t1 = some (w, x))
    (ho2 : o t2 = some (w, x)) (ho' : o e' = some (w, conf L w)) (he : e' < e'') (heL : e'' < L)
    {y'' : Fin m} (ho'' : o e'' = some (w, y'')) : ∃ t, e' < t ∧ t < L ∧ o t = some (w, x) := by
  have hm1 := walkOf_len_move ho1
  have hm2 := walkOf_len_move ho2
  have hma := walkOf_len_move ho'
  have hmb := walkOf_len_move ho''
  have hmono := walkOf_len_mono o w (show t1 + 1 ≤ t2 by omega)
  have hmono2 := walkOf_len_mono o w (show t2 + 1 ≤ L by omega)
  have hmono3 := walkOf_len_mono o w (show e' + 1 ≤ e'' by omega)
  have hmono4 := walkOf_len_mono o w (show e'' + 1 ≤ L by omega)
  have hg1 := walkOf_get_move (L := L) (by omega) ho1
  have hg2 := walkOf_get_move (L := L) h2L ho2
  have hga := walkOf_get_move (L := L) (by omega) ho'
  have hlast := walkOf_last h (z := w) (by omega)
  have htime := walkOf_time o w L
  generalize hc1 : (walkOf o t1 w).length = c1 at *
  generalize hc2 : (walkOf o t2 w).length = c2 at *
  generalize hca : (walkOf o e' w).length = a at *
  generalize hWd : walkOf o L w = W at *
  obtain ⟨i, hi1, hi2, hi3⟩ := fl_lap hf (j := c1) (p := c2 - c1) (a := a) (by omega)
    (by rw [show c1 + (c2 - c1) = c2 by omega, hg1, hg2]) (by omega) (by omega)
    (by rw [hga, hlast])
  obtain ⟨t, htn, hti, y, hoy, hgy⟩ := htime i hi2
  rw [hgy, hg1] at hi3
  have hy : y = x := Option.some.inj hi3
  refine ⟨t, ?_, htn, by rw [hoy, hy]⟩
  by_contra hc; push Not at hc
  have := walkOf_len_mono o w hc
  omega

end WalkIndex

section FunShortest

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Entries of a state by a functional walk: at most one more than the entries of the final state. -/
lemma ent_le_final (h : IsRun I conf o L) {z : Fin k} (hf : FunList (walkOf o L z)) (y : Fin m) :
    (entT o L z y).card ≤ (entT o L z (conf L z)).card + 1 := by
  refine card_between _ _ (fun a ha a' ha' haa => ?_)
  rw [mem_entT] at ha ha'
  obtain ⟨t, h1, h2, h3⟩ := fun_between h hf haa ha'.1 ha.2 ha'.2
  exact ⟨t, mem_entT.2 ⟨by omega, h3⟩, h1, h2⟩

/-- **Return count.**  Between two entries of `z` into its final state the far end enters the twin
(return property), so `z` enters its final state at most once more than the far end enters the
twin. -/
lemma final_le_twin (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {z : Fin k} {x : Fin m} (htw : I.twin (conf L z) = some x) :
    (entT o L z (conf L z)).card ≤ (entT o L (I.owner x) x).card + 1 := by
  refine card_between _ _ (fun a ha a' ha' haa => ?_)
  rw [mem_entT] at ha ha'
  have e1 := conf_succ_mover h ha.1 ha.2
  have e2 := conf_succ_mover h ha'.1 ha'.2
  obtain ⟨t, c1, c2, i, s, hos, -, hts⟩ :=
    hret z (a + 1) (a' + 1) (by omega) (by rw [e1, e2]) a' (by omega) (by omega) _ ha'.2
  rw [e1] at hts
  have hsx : s = x := by
    have := hI _ _ hts
    rw [htw] at this
    exact (Option.some.inj this).symm
  subst hsx
  have hi : i = I.owner s := (owner_mover h (by omega) hos).symm
  rw [hi] at hos
  exact ⟨t, mem_entT.2 ⟨by omega, hos⟩, by omega, by omega⟩

/-- **The threshold step (lap deletion).**  In a cheapest run with functional walks, for every
`j ≥ 3` reached by some token's number of final-state entries `N z`, some token has
`j ≤ N z ≤ j + 1`.  Otherwise delete from every token with `N z ≥ j` its last lap (from its
second-to-last entry of its final state on): a blocking move would be the far end `w`'s last entry
into the twin, which lies in `w`'s own last lap (`fun_lap`), since `N w ≥ N z - 2 ≥ j`. -/
theorem fun_threshold (hI : I.SymmTwin) (hsh : IsShortest I conf o L)
    (hf : ∀ z, FunList (walkOf o L z)) {j : ℕ} (hj : 3 ≤ j)
    (hex : ∃ z, j ≤ (entT o L z (conf L z)).card) :
    ∃ z, j ≤ (entT o L z (conf L z)).card ∧ (entT o L z (conf L z)).card ≤ j + 1 := by
  classical
  have h := hsh.1
  have hret := hsh.retProp
  set N : Fin k → ℕ := fun z => (entT o L z (conf L z)).card with hN
  by_contra hall
  push Not at hall
  set C := Finset.univ.filter (fun z => j ≤ N z) with hC
  have hmemC : ∀ z, z ∈ C ↔ j ≤ N z := fun z => by simp [hC]
  -- the last two entries of the final state
  have hlast2 : ∀ z, z ∈ C → ∃ e1 e2, e1 < e2 ∧ e2 < L ∧ o e1 = some (z, conf L z) ∧
      o e2 = some (z, conf L z) ∧ (∀ t, e1 < t → t < L → t ≠ e2 → o t ≠ some (z, conf L z)) := by
    intro z hz
    have hcard : 2 ≤ (entT o L z (conf L z)).card := by
      have := (hmemC z).1 hz; simp only [hN] at this; omega
    set E := entT o L z (conf L z)
    have hne : E.Nonempty := Finset.card_pos.1 (by omega)
    set e2 := E.max' hne
    have he2 : e2 ∈ E := E.max'_mem hne
    have hne' : (E.erase e2).Nonempty := by
      apply Finset.card_pos.1; rw [Finset.card_erase_of_mem he2]; omega
    set e1 := (E.erase e2).max' hne'
    have he1 : e1 ∈ E.erase e2 := (E.erase e2).max'_mem hne'
    have he1E := Finset.mem_of_mem_erase he1
    have h12 : e1 < e2 := lt_of_le_of_ne (E.le_max' e1 he1E) (Finset.ne_of_mem_erase he1)
    rw [mem_entT] at he2 he1E
    refine ⟨e1, e2, h12, he2.1, he1E.2, he2.2, fun t h1 h2 h3 hot => ?_⟩
    have htE : t ∈ E.erase e2 := Finset.mem_erase.2 ⟨h3, mem_entT.2 ⟨h2, hot⟩⟩
    have := (E.erase e2).le_max' t htE
    omega
  choose! e1 e2 he using hlast2
  -- after its last entry a token stays on its final state
  have hstay : ∀ z, z ∈ C → ∀ t, e2 z < t → t ≤ L → conf t z = conf L z := by
    intro z hz t h1 h2
    obtain ⟨-, hL2, -, ho2, hno⟩ := he z hz
    by_contra hc
    obtain ⟨t₁, b1, b2, b3⟩ := exists_entry h (z := z) (x := conf L z) h2 le_rfl hc rfl
    exact hno t₁ (by have := (he z hz).1; omega) b2 (by omega) b3
  obtain ⟨z₀, hz₀⟩ := hex
  have hz₀C : z₀ ∈ C := (hmemC z₀).2 hz₀
  obtain ⟨-, hL0, -, ho0, -⟩ := he z₀ hz₀C
  obtain ⟨t, htL, i, s, hos, hrem, z, hzK, hzi, hTz, -, htw⟩ :=
    hsh.delFree.2 C (fun z => e1 z + 1) (fun _ => L)
      (fun z hz => ⟨le_rfl, by
        obtain ⟨h12, hL2, ho1, -, -⟩ := he z hz
        rw [conf_succ_mover h (by omega) ho1]⟩)
      (e2 z₀) hL0 z₀ (conf L z₀) ho0 ⟨hz₀C, by have := (he z₀ hz₀C).1; omega, hL0⟩
  obtain ⟨h12, hL2, ho1, ho2, hno⟩ := he z hzK
  rw [conf_succ_mover h (by omega) ho1] at htw
  -- the blocking move is the far end entering the twin `s` of `z`'s final state
  have hsf : I.twin (conf L z) = some s := hI _ _ htw
  have hown_s : I.owner s = i := owner_mover h htL hos
  have hzoff : conf t z ≠ conf L z := by
    have hcan := h t htL
    rw [hos] at hcan
    intro e
    exact hcan.1.2.2 z hzi (by rw [htw, e])
  have hte2 : t < e2 z := by
    rcases Nat.lt_or_ge (e2 z) t with hlt | hge
    · exact absurd (hstay z hzK t hlt htL.le) hzoff
    · rcases Nat.eq_or_lt_of_le hge with e | hlt
      · exfalso; rw [e, ho2] at hos; exact hzi (Prod.mk.inj (Option.some.inj hos)).1
      · exact hlt
  -- `t` is the last entry of `i` into `s`
  have hlastI : ∀ t', t < t' → t' < L → o t' ≠ some (i, s) := by
    intro t' h1 h2 ho'
    obtain ⟨t'', d1, d2, i', s', hos', hi', hts'⟩ :=
      hret i (t + 1) (t' + 1) (by omega)
        (by rw [conf_succ_mover h htL hos, conf_succ_mover h h2 ho']) t' (by omega) (by omega) s ho'
    rw [conf_succ_mover h htL hos] at hts'
    have hs' : s' = conf L z := by
      have := hI _ _ hts'
      rw [htw] at this
      exact (Option.some.inj this).symm
    have hi'z : i' = z := by rw [← owner_mover h (by omega) hos', hs', owner_mover h hL2 ho2]
    rw [hi'z, hs'] at hos'
    have ht''e : t'' = e2 z := by
      by_contra hc
      exact hno t'' (by omega) (by omega) hc hos'
    have ht'e : e2 z < t' := by
      rcases Nat.lt_or_ge (e2 z) t' with hlt | hge
      · exact hlt
      · exfalso
        have : t' = e2 z := by omega
        rw [this, ho2] at ho'
        exact hzi (Prod.mk.inj (Option.some.inj ho')).1
    have hcan := h t' h2
    rw [ho'] at hcan
    exact hcan.1.2.2 z hzi (by rw [hstay z hzK t' ht'e h2.le]; exact htw)
  -- counts: the far end is in `C` and enters `s` at least twice
  have hc1 := final_le_twin hI h hret hsf
  rw [hown_s] at hc1
  have hc2 := ent_le_final h (hf i) s
  have hNz : j + 1 < N z := hall z ((hmemC z).1 hzK)
  simp only [hN] at hNz
  have hiC : i ∈ C := (hmemC i).2 (by simp only [hN]; omega)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (entT o L i s).card by omega)
  rw [mem_entT] at ha hb
  obtain ⟨h12i, hL2i, ho1i, ho2i, -⟩ := he i hiC
  have key : ∀ t1 t2, t1 < t2 → t1 < L ∧ o t1 = some (i, s) → t2 < L ∧ o t2 = some (i, s) →
      False := by
    intro t1 t2 h12 h1 h2
    obtain ⟨t', ht'1, ht'2, ho'⟩ := fun_lap h (hf i) h12 h2.1 h1.2 h2.2 ho1i h12i hL2i ho2i
    have ht't : t' ≤ t := by
      by_contra hc; push Not at hc
      exact hlastI t' hc ht'2 ho'
    exact hrem ⟨hiC, by omega, htL⟩
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b hlt ha hb
  · exact key b a hlt hb ha

/-- **Cheapest runs with functional walks are linear.**  In a cheapest run of any MX instance with
symmetric twins, if every token's walk is functional (whenever a token leaves a state it entered
earlier, it always moves to the same next state — no re-made choices), then the run has at most
`m·(2k + 3)` moves.  Concurrency is unrestricted. -/
theorem fun_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L)
    (hf : ∀ z, FunList (walkOf o L z)) : nMoves o L ≤ m * (2 * k + 3) := by
  classical
  have h := hsh.1
  set N : Fin k → ℕ := fun z => (entT o L z (conf L z)).card with hN
  have hNb : ∀ z, N z ≤ 2 * k + 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨z₀, hz₀⟩ := hc
    have hthr : ∀ i, i < k + 1 → ∃ z, 3 + 2 * i ≤ N z ∧ N z ≤ 3 + 2 * i + 1 := fun i hi =>
      fun_threshold hI hsh hf (j := 3 + 2 * i) (by omega) ⟨z₀, by simp only [hN] at hz₀; omega⟩
    have : Nonempty (Fin k) := ⟨z₀⟩
    choose! g hg using hthr
    have hinj : Set.InjOn g (Finset.range (k + 1)) := by
      intro a ha b hb e
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have h1 := hg a ha
      have h2 := hg b hb
      rw [e] at h1
      omega
    have := Finset.card_le_card_of_injOn g (fun a _ => Finset.mem_univ (g a)) hinj
    simp at this
  have hst : ∀ s : Fin m, (entT o L (I.owner s) s).card ≤ 2 * k + 3 := by
    intro s
    have := ent_le_final h (hf (I.owner s)) s
    have := hNb (I.owner s)
    simp only [hN] at this
    omega
  have hsub : (Finset.range L).filter (fun t => o t ≠ none) ⊆
      Finset.univ.biUnion (fun s : Fin m => entT o L (I.owner s) s) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htL, hne⟩ := ht
    obtain ⟨⟨i, s⟩, hp⟩ := Option.ne_none_iff_exists'.1 hne
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_univ _, mem_entT.2 ⟨htL, ?_⟩⟩
    rw [hp, owner_mover h htL hp]
  unfold nMoves
  calc ((Finset.range L).filter (fun t => o t ≠ none)).card
      ≤ (Finset.univ.biUnion (fun s : Fin m => entT o L (I.owner s) s)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s : Fin m, (entT o L (I.owner s) s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s : Fin m, (2 * k + 3) := Finset.sum_le_sum (fun s _ => hst s)
    _ = m * (2 * k + 3) := by simp

/-- **Closed final sets freeze** (no functionality needed).  In a cheapest run of any MX instance let
`C` be a set of tokens closed under the *final partner* map (the owner of the twin of a token's
final state is in `C`).  If at some time `T` every token of `C` sits on its final state, then no
token of `C` moves after `T`: otherwise deleting all their moves after `T` is a cheaper run (a
blocking move would enter the twin of a final state of `C`, hence be made by a token of `C`). -/
theorem closed_frozen (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (C : Finset (Fin k))
    {T : ℕ} (hfin : ∀ z ∈ C, conf T z = conf L z)
    (hclosed : ∀ z ∈ C, ∀ x, I.twin (conf L z) = some x → I.owner x ∈ C) :
    ∀ z ∈ C, ∀ t, T ≤ t → t < L → ∀ s, o t ≠ some (z, s) := by
  intro z₀ hz₀ t₀ h1 h2 s₀ ho₀
  obtain ⟨t, htL, i, s, hos, hrem, z, hzK, -, hTz, -, htw⟩ :=
    hsh.delFree.2 C (fun _ => T) (fun _ => L) (fun z hz => ⟨le_rfl, (hfin z hz).symm⟩)
      t₀ h2 z₀ s₀ ho₀ ⟨hz₀, h1, h2⟩
  rw [hfin z hzK] at htw
  have hiC := hclosed z hzK s (hI _ _ htw)
  rw [owner_mover hsh.1 htL hos] at hiC
  exact hrem ⟨hiC, hTz, htL⟩

end FunShortest

/-! ### Re-made choices: segments with functional walks

Every sub-run of a cheapest run is cheapest, so `fun_shortest` applies to every segment whose walks
are functional.  A long cheapest run must therefore re-make choices often: if it can be cut into `r`
segments inside each of which no token leaves a state towards two different targets, it has at most
`r·m·(2k + 3)` moves. -/

section Remade

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma nMoves_shift (o : ℕ → Option (Fin k × Fin m)) (p : ℕ) :
    ∀ n, nMoves o (p + n) = nMoves o p + nMoves (shO o p) n
  | 0 => by simp [nMoves]
  | n + 1 => by
    rw [show p + (n + 1) = p + n + 1 by omega, nMoves_succ', nMoves_succ', nMoves_shift o p n]
    by_cases hq : o (p + n) = none <;> simp [shO, hq, Nat.add_assoc]

/-- **Sub-runs of cheapest runs are cheapest.** -/
theorem shift_isShortest (hsh : IsShortest I conf o L) {p n : ℕ} (hpn : p + n ≤ L) :
    IsShortest I (shC conf p) (shO o p) n := by
  refine ⟨shift_isRun hsh.1 hpn, fun N hN => ?_⟩
  change Reach I (conf (p + 0)) (conf (p + n)) N at hN
  rw [Nat.add_zero] at hN
  have h1 := MX.reach_prefix hsh.1 (a := p) (by omega)
  have h3 := MX.reach_suffix hsh.1 (a := p + n) hpn
  have hall := hsh.2 _ (MX.reach_trans (MX.reach_trans h1 hN) h3)
  have e1 := nMoves_shift o (p + n) (L - (p + n))
  rw [show p + n + (L - (p + n)) = L by omega] at e1
  have e2 := nMoves_shift o p n
  have e1' : nMoves o L = nMoves o (p + n) + nMoves (fun t => o (p + n + t)) (L - (p + n)) := e1
  omega

/-- **Segments with functional walks.**  If a cheapest run is cut at `0 = c 0 ≤ … ≤ c r = L` so that
inside every segment every token's walk is functional, the run has at most `r·m·(2k + 3)` moves. -/
theorem remade_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L)
    (c : ℕ → ℕ) (r : ℕ) (hc0 : c 0 = 0) (hcr : c r = L) (hmono : Monotone c)
    (hfun : ∀ i, i < r → ∀ z,
      FunList (walkOf (shO o (c i)) (c (i + 1) - c i) z)) :
    nMoves o L ≤ r * (m * (2 * k + 3)) := by
  have key : ∀ i, i ≤ r → nMoves o (c i) ≤ i * (m * (2 * k + 3)) := by
    intro i
    induction i with
    | zero => intro _; rw [hc0]; simp [nMoves]
    | succ i ih =>
      intro hi
      have hci : c i ≤ c (i + 1) := hmono (Nat.le_succ i)
      have hcL : c (i + 1) ≤ L := hcr ▸ hmono hi
      have hseg := fun_shortest hI (shift_isShortest hsh (p := c i) (n := c (i + 1) - c i)
        (by omega)) (hfun i (by omega))
      have e := nMoves_shift o (c i) (c (i + 1) - c i)
      rw [show c i + (c (i + 1) - c i) = c (i + 1) by omega] at e
      have := ih (by omega)
      rw [e, Nat.succ_mul]
      omega
  have := key r le_rfl
  rwa [hcr] at this

/-- **Mixed segment reduction.**  A cheapest run (any MX instance; owners, every step a move) that can
be cut into `r` segments, each either zero-player from its own start on its own arcs (`SegZP`:
re-made choices allowed, no concurrency) or with functional walks (concurrency allowed, no re-made
choice), has at most `r·(zpB k m + m·(2k + 3))` moves. -/
theorem mixed_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (c : ℕ → ℕ) (r : ℕ) (hc0 : c 0 = 0) (hcr : c r = L) (hmono : Monotone c)
    (hseg : ∀ i, i < r → SegZP I conf o (c i) (c (i + 1) - c i) ∨
      ∀ z, FunList (walkOf (shO o (c i)) (c (i + 1) - c i) z)) :
    nMoves o L ≤ r * (Parallel.zpB k m + m * (2 * k + 3)) := by
  have key : ∀ i, i ≤ r → nMoves o (c i) ≤ i * (Parallel.zpB k m + m * (2 * k + 3)) := by
    intro i
    induction i with
    | zero => intro _; rw [hc0]; simp [nMoves]
    | succ i ih =>
      intro hi
      have hci : c i ≤ c (i + 1) := hmono (Nat.le_succ i)
      have hcL : c (i + 1) ≤ L := hcr ▸ hmono hi
      have hsh' := shift_isShortest hsh (p := c i) (n := c (i + 1) - c i) (by omega)
      have hseg' : nMoves (shO o (c i)) (c (i + 1) - c i) ≤
          Parallel.zpB k m + m * (2 * k + 3) := by
        rcases hseg i (by omega) with hz | hf
        · obtain ⟨N, hN, hR⟩ := seg_reach hI hsh.1 hsh.retProp hown mv hmv
            (p := c i) (n := c (i + 1) - c i) (by omega) hz
          have := hsh'.2 N (by simpa [shC] using hR)
          omega
        · have := fun_shortest hI hsh' hf
          omega
      have e := nMoves_shift o (c i) (c (i + 1) - c i)
      rw [show c i + (c (i + 1) - c i) = c (i + 1) by omega] at e
      have := ih (by omega)
      rw [e, Nat.succ_mul]
      omega
  have := key r le_rfl
  rwa [hcr] at this

end Remade

end ZeroPlayer
end MX
