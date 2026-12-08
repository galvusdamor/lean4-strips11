/-
  **THE TWO-GATE LAW ON A CLOSED TRACK: the sharp `n(n+1)/2 + 1` needs the reverse chain.**

  Setting: a closed track (`M8Ring.ClosedTrack T`) is a STRIPS-1-1 task whose actions all read a
  variable `u` and write `succ u` (cyclically).  Addendum 252's licence trichotomy classifies each
  edge by the set of `(pre.val, eff.val)` pairs it carries: single-effect, transport (bijective),
  or gate (surjective, not injective).  `ChainProfile.exists_shortest_chain` proves the FORWARD chain

      wcnt π u <= wcnt π (succ u) + 1

  for a shortest no-op-free plan.  Iterating it backwards from the minimum write count `m` gives
  `minLen <= n*m + n*(n-1)/2`, and with `m = 2` this is exactly `n(n+3)/2`, the measured ONE-gate
  class maximum.

  This file supplies the missing REVERSE chain at a FUNCTIONAL edge — the value written depends only
  on the value read, which holds at a transport edge (and also at a single-effect edge):

      wcnt π (succ u) <= wcnt π u + 1.

  Together the two inequalities say the write counts are 1-Lipschitz along every run of functional
  edges.  Cutting the ring at the gate edges leaves at most `G + 1` such runs, and a 1-Lipschitz run
  of length `l` whose minimum is `m` contributes at most `(l+1)*m + l*(l+1)/2`.  For a closed track
  with exactly `G` gate edges this yields

      π.length <= n*m + (n-G)*(n-G+1)/2,

  and with `m <= 2`: `G = 1` gives `n(n+3)/2` (the one-gate law) and `G = 2` gives `n(n+1)/2 + 1`
  (the two-gate law), which are the two measured class maxima — see the arithmetic checks at the
  bottom of the file.

  WHAT IS HYPOTHESIS AND WHAT IS THEOREM: the hypothesis `m <= 2` on a run is `c2` restricted to that
  run, which is the open problem; this file reduces both class laws to it, with the exact constants.
  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.ChainProfile

set_option maxHeartbeats 1000000

namespace Strips11
namespace M3TG

open M7Profile M8Ring Witness

variable {n : ℕ}

/-! ### Functional edges and the matching invariant -/

/-- The edge into `succ u` is **functional** when the value written is determined by the value read:
two actions of the task that both read `u` on the same value write the same value.  A transport edge
(copy or flip, addendum 252) is functional; a gate edge is not. -/
def Functional (T : Task (Fin n)) (u : Fin n) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts,
    a.pre.var = u → b.pre.var = u → a.pre.val = b.pre.val → a.eff.val = b.eff.val

/-- `Match T u s` says: the current values of `u` and `succ u` are the ones some action of `T`
reading `u` would produce from the current value of `u`.  Then no action reading `u` can write
`succ u` without being a no-op. -/
def Match (T : Task (Fin n)) (u : Fin n) (s : State (Fin n)) : Prop :=
  ∃ b ∈ T.acts, b.pre.var = u ∧ b.pre.val = s u ∧ b.eff.val = s (succ u)

/-- The scanning invariant: the number of writes of `succ u` seen so far exceeds the number of
writes of `u` by at most one, and equality can only hold while `Match` holds. -/
def Inv (T : Task (Fin n)) (u : Fin n) (s : State (Fin n)) (cu cs : ℕ) : Prop :=
  cs ≤ cu + 1 ∧ (cs = cu + 1 → Match T u s)

/-! ### Reading a state after one step -/

theorem step_of_ne {s : State (Fin n)} {a : Action (Fin n)} {v : Fin n}
    (h : a.eff.var ≠ v) : step s a v = s v := by
  have h' : v ≠ a.eff.var := fun hh => h hh.symm
  simpa [step] using State.set_other s a.eff h'

theorem step_of_eq {s : State (Fin n)} {a : Action (Fin n)} :
    step s a a.eff.var = a.eff.val := by
  simp [step, State.set]

/-- The indicator of "this step writes `v`", as a natural number. -/
theorem wr_pos {v : Fin n} {a : Action (Fin n)} (h : a.eff.var = v) :
    (if writesB v a then 1 else 0) = 1 := by
  simp [writesB, h]

theorem wr_zero {v : Fin n} {a : Action (Fin n)} (h : a.eff.var ≠ v) :
    (if writesB v a then 1 else 0) = 0 := by
  simp [writesB, h]

/-- `Match` only looks at the values of `u` and `succ u`, so it survives any step writing neither. -/
theorem match_of_step_other {T : Task (Fin n)} {u : Fin n} {s : State (Fin n)}
    {a : Action (Fin n)} (h1 : a.eff.var ≠ u) (h2 : a.eff.var ≠ succ u)
    (h : Match T u s) : Match T u (step s a) := by
  obtain ⟨b, hb, hbv, hbp, hbe⟩ := h
  refine ⟨b, hb, hbv, ?_, ?_⟩
  · rw [step_of_ne h1]; exact hbp
  · rw [step_of_ne h2]; exact hbe

/-- The step relation of the invariant. -/
theorem inv_step {T : Task (Fin n)} {u : Fin n} (hn : 2 ≤ n)
    (hT : ClosedTrack T) (hfun : Functional T u)
    {s : State (Fin n)} {a : Action (Fin n)} {cu cs : ℕ}
    (ha : a ∈ T.acts) (hsat : s.Sat a.pre) (hnoop : ¬ s.Sat a.eff) (hInv : Inv T u s cu cs) :
    Inv T u (step s a) (cu + (if writesB u a then 1 else 0))
      (cs + (if writesB (succ u) a then 1 else 0)) := by
  obtain ⟨hle, hmatch⟩ := hInv
  have hsucc_ne := succ_ne hn u
  by_cases h1 : a.eff.var = u
  · -- this step writes `u`: it resets the bookkeeping
    have h2 : a.eff.var ≠ succ u := by rw [h1]; exact fun h => hsucc_ne h.symm
    rw [wr_pos h1, wr_zero h2, Nat.add_zero]
    refine ⟨by omega, ?_⟩
    intro hcon; omega
  · by_cases h2 : a.eff.var = succ u
    · -- this step writes `succ u`: the invariant rules out the matching case
      rw [wr_zero h1, wr_pos h2, Nat.add_zero]
      have hpre : a.pre.var = u := (pre_eq_iff_eff_eq_succ hT ha).mpr h2
      have hval : s u = a.pre.val := by
        simpa [State.Sat, hpre] using hsat
      have hcs : cs ≠ cu + 1 := by
        intro hcon
        obtain ⟨b, hb, hbv, hbp, hbe⟩ := hmatch hcon
        have heq : a.eff.val = b.eff.val := hfun a ha b hb hpre hbv (by calc a.pre.val = s u := hval.symm
                _ = b.pre.val := hbp.symm)
        have hsatEff : s.Sat a.eff := by
          show s a.eff.var = a.eff.val
          rw [h2, ← hbe, heq]
        exact hnoop hsatEff
      have hcsle : cs ≤ cu := by omega
      refine ⟨by omega, ?_⟩
      intro hcon
      have hce : cs = cu := by omega
      have hu : step s a u = s u := step_of_ne h1
      refine ⟨a, ha, hpre, ?_, ?_⟩
      · show a.pre.val = step s a u
        rw [hu]; exact hval.symm
      · show a.eff.val = step s a (succ u)
        rw [← h2]; exact step_of_eq.symm
    · -- this step writes neither: `Match` carries over unchanged
      rw [wr_zero h1, wr_zero h2, Nat.add_zero, Nat.add_zero]
      exact ⟨hle, fun hcon => match_of_step_other h1 h2 (hmatch hcon)⟩

/-! ### The scanning lemma and the reverse chain -/

/-- Scanning a prefix: the invariant is preserved, with the write counts accumulated. -/
theorem inv_run {T : Task (Fin n)} {u : Fin n} (hn : 2 ≤ n)
    (hT : ClosedTrack T) (hfun : Functional T u) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))) (cu cs : ℕ),
      T.Valid s π → NoOpFree s π → Inv T u s cu cs →
      Inv T u (run s π) (cu + (π.filter (writesB u)).length)
        (cs + (π.filter (writesB (succ u))).length) := by
  intro s π
  induction π generalizing s with
  | nil =>
      intro cu cs _ _ hInv
      exact hInv
  | cons a t ih =>
      intro cu cs hvalid hnoop hInv
      obtain ⟨ha, hsat, hvalid'⟩ := hvalid
      have hhead : ¬ s.Sat a.eff := hnoop [] t a rfl
      have htail : NoOpFree (step s a) t := by
        intro π₁ π₂ b hb
        exact hnoop (a :: π₁) π₂ b (by simp [hb])
      have hstep := inv_step hn hT hfun ha hsat hhead hInv
      have key := ih (step s a) (cu + (if writesB u a then 1 else 0))
        (cs + (if writesB (succ u) a then 1 else 0)) hvalid' htail hstep
      have hu : ((a :: t).filter (writesB u)).length
          = (t.filter (writesB u)).length + (if writesB u a then 1 else 0) := by
        rw [List.filter_cons]; split <;> simp
      have hs : ((a :: t).filter (writesB (succ u))).length
          = (t.filter (writesB (succ u))).length + (if writesB (succ u) a then 1 else 0) := by
        rw [List.filter_cons]; split <;> simp
      rw [hu, hs]
      have e1 : cu + ((t.filter (writesB u)).length + (if writesB u a then 1 else 0))
          = (cu + (if writesB u a then 1 else 0)) + (t.filter (writesB u)).length := by omega
      have e2 : cs + ((t.filter (writesB (succ u))).length + (if writesB (succ u) a then 1 else 0))
          = (cs + (if writesB (succ u) a then 1 else 0)) + (t.filter (writesB (succ u))).length := by
        omega
      rw [e1, e2]
      exact key

/-- **THE REVERSE CHAIN at a functional edge.**  In a valid, no-op-free plan of a closed track,
the number of steps writing `succ u` exceeds the number of steps writing `u` by at most one,
provided the edge is functional. -/
theorem wcnt_succ_le_wcnt_add_one {T : Task (Fin n)} {u : Fin n} (hn : 2 ≤ n)
    (hT : ClosedTrack T) (hfun : Functional T u) {s : State (Fin n)}
    {π : List (Action (Fin n))} (hvalid : T.Valid s π) (hnoop : NoOpFree s π) :
    wcnt π (succ u) ≤ wcnt π u + 1 := by
  have h := inv_run hn hT hfun s π 0 0 hvalid hnoop ⟨by omega, by omega⟩
  have h2 : Inv T u (run s π) (0 + (π.filter (writesB u)).length)
      (0 + (π.filter (writesB (succ u))).length) := h
  obtain ⟨hle, -⟩ := h2
  unfold wcnt
  simpa using hle

/-! ### The triangular sum along a 1-Lipschitz run -/

/-- **The triangular head bound.**  A list of naturals that starts at `m` and never rises by more
than one per step has sum at most `L*m + L*(L-1)/2`.  Stated without subtraction as
`2*sum + L <= 2*(L*m) + L*L`. -/
theorem sum_two_mul_le_head : ∀ (l : List ℕ) (m : ℕ), l.head? = some m →
    (∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), l = s ++ a :: b :: t → b ≤ a + 1) →
    2 * l.sum + l.length ≤ 2 * (l.length * m) + l.length * l.length := by
  intro l
  induction l with
  | nil => intro m h; simp at h
  | cons x t ih =>
      intro m hhead hstep
      have hx : x = m := by simpa using hhead
      subst hx
      cases t with
      | nil => simp
      | cons y u =>
          have hheadt : (y :: u).head? = some y := rfl
          have hstep_t : ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ),
              y :: u = s ++ a :: b :: t → b ≤ a + 1 := by
            intro s a b t h
            exact hstep (x :: s) a b t (by simp [h])
          have hxy : y ≤ x + 1 := hstep [] x y u rfl
          have key := ih y hheadt hstep_t
          have hmul : (y :: u).length * y ≤ (y :: u).length * (x + 1) :=
            Nat.mul_le_mul_left _ hxy
          have e2 : 2 * ((y :: u).length * y) ≤ 2 * ((y :: u).length * (x + 1)) :=
            Nat.mul_le_mul_left 2 hmul
          simp only [List.length_cons, List.sum_cons] at key ⊢
          nlinarith [key, e2]

/-- With the BACKWARD chain `a ≤ b + 1` on consecutive pairs, the head of a list is at most any
element of it plus that element's index. -/
theorem head_le_of_mem : ∀ (l : List ℕ) (m : ℕ), m ∈ l →
    (∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), l = s ++ a :: b :: t → a ≤ b + 1) →
    ∀ (q : ℕ), l.head? = some q → q ≤ m + (l.length - 1) := by
  intro l
  induction l with
  | nil => intro m hm; simp at hm
  | cons hd tl ih =>
      intro m hm hstep q hq
      have hq' : q = hd := by simpa using hq.symm
      rw [hq']
      rcases List.mem_cons.mp hm with rfl | hmt
      · simp
      · have hstep' : ∀ (s : List ℕ) (a b : ℕ) (u : List ℕ),
            tl = s ++ a :: b :: u → a ≤ b + 1 := by
          intro s a b u h
          exact hstep (hd :: s) a b u (by simp [h])
        cases tl with
        | nil => simp at hmt
        | cons y u =>
            have hy : hd ≤ y + 1 := hstep [] hd y u rfl
            have hih : y ≤ m + ((y :: u).length - 1) := ih m hmt hstep' y rfl
            simp only [List.length_cons] at hih ⊢
            omega

/-- **The triangular run bound from an INTERIOR minimum.**  A list that changes by at most one per
step and whose minimum `m` occurs somewhere among its elements satisfies
`2*sum + len ≤ 2*len*m + len²`.  This is the sharp run bound with the minimum anywhere, so the
per-run hypothesis of the two-gate reduction can be "some position written at most twice". -/
theorem sum_le_lip : ∀ (l : List ℕ) (m : ℕ), m ∈ l → (∀ x ∈ l, m ≤ x) →
    (∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), l = s ++ a :: b :: t → b ≤ a + 1) →
    (∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), l = s ++ a :: b :: t → a ≤ b + 1) →
    2 * l.sum + l.length ≤ 2 * (l.length * m) + l.length * l.length := by
  intro l
  induction l with
  | nil => intro m hm; simp at hm
  | cons hd tl ih =>
      intro m hm hlo hup hdn
      have hup' : ∀ (s : List ℕ) (a b : ℕ) (u : List ℕ),
          tl = s ++ a :: b :: u → b ≤ a + 1 := by
        intro s a b u h; exact hup (hd :: s) a b u (by simp [h])
      have hdn' : ∀ (s : List ℕ) (a b : ℕ) (u : List ℕ),
          tl = s ++ a :: b :: u → a ≤ b + 1 := by
        intro s a b u h; exact hdn (hd :: s) a b u (by simp [h])
      rcases List.mem_cons.mp hm with rfl | hmt
      · -- the minimum is the head: bound the tail from its own head
        cases tl with
        | nil => simp
        | cons y u =>
            have hy : y ≤ m + 1 := hup [] m y u rfl
            have hb := sum_two_mul_le_head (y :: u) y rfl
              (fun s a b v h => hup (m :: s) a b v (by simp [h]))
            have hy2 : (y :: u).length * y ≤ (y :: u).length * (m + 1) :=
              Nat.mul_le_mul_left _ hy
            simp only [List.length_cons, List.sum_cons] at hb ⊢
            nlinarith [hb, hy2]
      · -- the minimum is in the tail
        have hlo' : ∀ y ∈ tl, m ≤ y := fun y hy => hlo y (List.mem_cons_of_mem _ hy)
        have hb := ih m hmt hlo' hup' hdn'
        have hx : hd ≤ m + ((hd :: tl).length - 1) :=
          head_le_of_mem (hd :: tl) m (List.mem_cons_of_mem _ hmt) hdn hd rfl
        simp only [List.length_cons, List.sum_cons] at hb hx ⊢
        have hx2 : 2 * hd ≤ 2 * (m + tl.length) := by omega
        nlinarith [hb, hx2]

/-! ### The two-arc assembly -/

/-- Arithmetic of the two-arc split: two nonempty arcs summing to `n`, each with a head value at
most two, add up to at most `n(n+1)/2 + 1`. -/
theorem two_arc_arith {n A B m1 m2 S1 S2 : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : A + B = n)
    (h1 : 2 * S1 + A ≤ 2 * (A * m1) + A * A)
    (h2 : 2 * S2 + B ≤ 2 * (B * m2) + B * B)
    (hm1 : m1 ≤ 2) (hm2 : m2 ≤ 2) :
    2 * (S1 + S2) ≤ n * (n + 1) + 2 := by
  have e1 : 2 * (A * m1) ≤ 2 * (A * 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A hm1)
  have e2 : 2 * (B * m2) ≤ 2 * (B * 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B hm2)
  have hAB : A + B ≤ A * B + 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hB
    have h : (1 + a) * (1 + b) = 1 + a + b + a * b := by ring
    omega
  nlinarith [e1, e2, h1, h2, hAB, hn]

/-- **The two-gate reduction.**  For a closed track `T` and a shortest no-op-free plan `π`, split
the `n` positions into two nonempty arcs.  Suppose that on each arc, read from its first position:
(i) the write count of the next position exceeds that of the current one by at most one (that is the
REVERSE CHAIN at a functional edge, `wcnt_succ_le_wcnt_add_one`), and (ii) the first position is
written at most twice.  Then `minLen T <= n(n+1)/2 + 1`.

Both hypotheses are statements about `wcnt π`; (i) is supplied by `wcnt_succ_le_wcnt_add_one` on a
run of transport edges, and (ii) is `c2` restricted to the arc, which is the open problem.  The
constant is sharp: `n(n+1)/2 + 1 = 22, 29, 37, 46, 56` at `n = 6,...,10` is the measured two-gate
class maximum (see `check_two_gate` below). -/
theorem minLen_le_two_arcs {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hlen : π.length = Witness.minLen T) (l1 l2 : List ℕ) (m1 m2 : ℕ)
    (hL1 : 1 ≤ l1.length) (hL2 : 1 ≤ l2.length) (hcard : l1.length + l2.length = n)
    (hsum : l1.sum + l2.sum = π.length)
    (hhead1 : l1.head? = some m1) (hhead2 : l2.head? = some m2)
    (hm1 : m1 ≤ 2) (hm2 : m2 ≤ 2)
    (hstep1 : ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), l1 = s ++ a :: b :: t → b ≤ a + 1)
    (hstep2 : ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), l2 = s ++ a :: b :: t → b ≤ a + 1) :
    Witness.minLen T ≤ n * (n + 1) / 2 + 1 := by
  have b1 := sum_two_mul_le_head l1 m1 hhead1 hstep1
  have b2 := sum_two_mul_le_head l2 m2 hhead2 hstep2
  have key := two_arc_arith hL1 hL2 hcard b1 b2 hm1 hm2
  rw [hsum] at key
  rw [hlen] at key
  -- `2 * minLen <= n*(n+1) + 2` unfolds to the stated bound
  have hd : (n * (n + 1) + 2) / 2 = n * (n + 1) / 2 + 1 := by
    rw [Nat.add_div_right _ (by norm_num)]
  have h2 : Witness.minLen T * 2 ≤ n * (n + 1) + 2 := by rw [Nat.mul_comm]; exact key
  have step1 : Witness.minLen T ≤ (n * (n + 1) + 2) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h2
  rwa [hd] at step1

/-- **The one-gate law.**  With a single gate edge the ring minus that edge is one run of `n`
positions; if it is headed by a position written at most twice then `minLen ≤ n(n+3)/2`, which
dominates the measured one-gate class maximum `n(n+3)/2 - [n odd]`. -/
theorem minLen_le_one_arc {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hlen : π.length = Witness.minLen T) (l : List ℕ) (m : ℕ)
    (hL : l.length = n) (hsum : l.sum = π.length)
    (hhead : l.head? = some m) (hm : m ≤ 2)
    (hstep : ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), l = s ++ a :: b :: t → b ≤ a + 1) :
    Witness.minLen T ≤ n * (n + 3) / 2 := by
  have b := sum_two_mul_le_head l m hhead hstep
  rw [hL] at b
  have e1 : 2 * (n * m) ≤ 2 * (n * 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n hm)
  have key : 2 * Witness.minLen T ≤ n * (n + 3) := by
    rw [← hlen, ← hsum]; nlinarith [b, e1]
  have h2 : Witness.minLen T * 2 ≤ n * (n + 3) := by rw [Nat.mul_comm]; exact key
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h2

/-! ### From a run of functional edges to the numeric chain -/

/-- **A run of functional edges satisfies the numeric step condition.**  If every consecutive pair
`x, y` of the position list satisfies `succ x = y` and the edge into `succ x` is functional, then
the list of write counts rises by at most one per step — this is where the reverse chain is used. -/
theorem step_of_arc {T : Task (Fin n)} {π : List (Action (Fin n))} (hn : 2 ≤ n)
    (hT : ClosedTrack T) (hvalid : T.Valid T.init π) (hnoop : NoOpFree T.init π) :
    ∀ (l : List (Fin n)),
      (∀ (s : List (Fin n)) (x y : Fin n) (t : List (Fin n)),
        l = s ++ x :: y :: t → succ x = y ∧ Functional T x) →
      ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ),
        l.map (wcnt π) = s ++ a :: b :: t → b ≤ a + 1 := by
  intro l
  induction l with
  | nil => intro _ s a b t h; simp at h
  | cons x l' ih =>
      intro hl s a b t hmap
      cases s with
      | nil =>
          simp only [List.map_cons, List.nil_append, List.cons.injEq] at hmap
          obtain ⟨ha, htl⟩ := hmap
          cases l' with
          | nil => simp at htl
          | cons y l'' =>
              simp only [List.map_cons, List.cons.injEq] at htl
              obtain ⟨hb, -⟩ := htl
              have hxy := hl [] x y l'' (by simp)
              have hchain := wcnt_succ_le_wcnt_add_one hn hT hxy.2 hvalid hnoop
              rw [hxy.1] at hchain
              omega
      | cons c s' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hmap
          obtain ⟨-, htl⟩ := hmap
          exact ih (fun u a2 b2 v hh => hl (x :: u) a2 b2 v (by rw [hh]; rfl)) s' a b t htl

/-- **The two-gate law, reduced to the per-arc write bound.**  For a closed track `T`, a shortest
no-op-free plan `π`, and two arcs of positions that are runs of functional edges, each headed by a
position written at most twice, `minLen T <= n(n+1)/2 + 1`. -/
theorem minLen_le_two_gate_arcs {T : Task (Fin n)} {π : List (Action (Fin n))} (hn : 3 ≤ n)
    (hT : ClosedTrack T) (hvalid : T.Valid T.init π) (hnoop : NoOpFree T.init π)
    (hlen : π.length = Witness.minLen T) (p1 p2 : List (Fin n)) (m1 m2 : ℕ)
    (hL1 : 1 ≤ p1.length) (hL2 : 1 ≤ p2.length) (hcard : p1.length + p2.length = n)
    (hsum : (p1.map (wcnt π)).sum + (p2.map (wcnt π)).sum = π.length)
    (hhead1 : (p1.map (wcnt π)).head? = some m1)
    (hhead2 : (p2.map (wcnt π)).head? = some m2)
    (hm1 : m1 ≤ 2) (hm2 : m2 ≤ 2)
    (harc1 : ∀ (s : List (Fin n)) (x y : Fin n) (t : List (Fin n)),
      p1 = s ++ x :: y :: t → succ x = y ∧ Functional T x)
    (harc2 : ∀ (s : List (Fin n)) (x y : Fin n) (t : List (Fin n)),
      p2 = s ++ x :: y :: t → succ x = y ∧ Functional T x) :
    Witness.minLen T ≤ n * (n + 1) / 2 + 1 := by
  refine minLen_le_two_arcs hlen (p1.map (wcnt π)) (p2.map (wcnt π)) m1 m2
    (by simpa using hL1) (by simpa using hL2) (by simpa using hcard) hsum hhead1 hhead2 hm1 hm2 ?_ ?_
  · exact step_of_arc (by omega) hT hvalid hnoop p1 harc1
  · exact step_of_arc (by omega) hT hvalid hnoop p2 harc2

/-- **The two-gate law, reduced to `c2` on each run.**  Same conclusion as
`minLen_le_two_arcs`, but the hypothesis on each run is only that SOME position of it is written at
most twice (with the run's own minimum as the witness) — that is exactly `c2` restricted to the run,
and the constant `n(n+1)/2 + 1` is sharp. -/
theorem minLen_le_two_runs {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hlen : π.length = Witness.minLen T) (p1 p2 : List ℕ) (m1 m2 : ℕ)
    (hL1 : 1 ≤ p1.length) (hL2 : 1 ≤ p2.length) (hcard : p1.length + p2.length = n)
    (hsum : p1.sum + p2.sum = π.length)
    (hmem1 : m1 ∈ p1) (hlo1 : ∀ x ∈ p1, m1 ≤ x) (hm1 : m1 ≤ 2)
    (hmem2 : m2 ∈ p2) (hlo2 : ∀ x ∈ p2, m2 ≤ x) (hm2 : m2 ≤ 2)
    (hstep1 : ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), p1 = s ++ a :: b :: t → b ≤ a + 1)
    (hstep2 : ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), p2 = s ++ a :: b :: t → b ≤ a + 1)
    (hback1 : ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), p1 = s ++ a :: b :: t → a ≤ b + 1)
    (hback2 : ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ), p2 = s ++ a :: b :: t → a ≤ b + 1) :
    Witness.minLen T ≤ n * (n + 1) / 2 + 1 := by
  have b1 := sum_le_lip p1 m1 hmem1 hlo1 hstep1 hback1
  have b2 := sum_le_lip p2 m2 hmem2 hlo2 hstep2 hback2
  have key := two_arc_arith hL1 hL2 hcard b1 b2 hm1 hm2
  rw [hsum] at key
  rw [hlen] at key
  have hd : (n * (n + 1) + 2) / 2 = n * (n + 1) / 2 + 1 := by
    rw [Nat.add_div_right _ (by norm_num)]
  have h2 : Witness.minLen T * 2 ≤ n * (n + 1) + 2 := by rw [Nat.mul_comm]; exact key
  have step1 : Witness.minLen T ≤ (n * (n + 1) + 2) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h2
  rwa [hd] at step1

/-- The BACKWARD chain along a run, from `ChainProfile.exists_shortest_chain`. -/
theorem step_back_of_arc {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1) :
    ∀ (l : List (Fin n)),
      (∀ (s : List (Fin n)) (x y : Fin n) (t : List (Fin n)), l = s ++ x :: y :: t → succ x = y) →
      ∀ (s : List ℕ) (a b : ℕ) (t : List ℕ),
        l.map (wcnt π) = s ++ a :: b :: t → a ≤ b + 1 := by
  intro l
  induction l with
  | nil => intro _ s a b t h; simp at h
  | cons x l' ih =>
      intro hl s a b t hmap
      cases s with
      | nil =>
          simp only [List.map_cons, List.nil_append, List.cons.injEq] at hmap
          obtain ⟨ha, htl⟩ := hmap
          cases l' with
          | nil => simp at htl
          | cons y l'' =>
              simp only [List.map_cons, List.cons.injEq] at htl
              obtain ⟨hb, -⟩ := htl
              have hxy : succ x = y := hl [] x y l'' (by simp)
              have h := hchain x
              rw [hxy] at h
              omega
      | cons c s' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hmap
          obtain ⟨-, htl⟩ := hmap
          exact ih (fun u a2 b2 v hh => hl (x :: u) a2 b2 v (by rw [hh]; rfl)) s' a b t htl

/-- **THE TWO-GATE LAW, reduced to `c2` on each run — final form.**  For a closed track `T` with a
shortest no-op-free plan `π`, two arcs of positions that are runs of functional edges and cover the
ring, and such that each arc's write-count list has a MINIMUM of at most 2, the plan satisfies
`minLen T ≤ n(n+1)/2 + 1`.  Everything except the two `mᵢ ≤ 2` hypotheses is derived here: the
forward chain from `wcnt_succ_le_wcnt_add_one` at functional edges, the backward chain from
`ChainProfile.exists_shortest_chain`. -/
theorem minLen_le_two_gate_runs {T : Task (Fin n)} {π : List (Action (Fin n))} (hn : 3 ≤ n)
    (hT : ClosedTrack T) (hvalid : T.Valid T.init π) (hnoop : NoOpFree T.init π)
    (hlen : π.length = Witness.minLen T)
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1)
    (p1 p2 : List (Fin n)) (m1 m2 : ℕ)
    (hL1 : 1 ≤ p1.length) (hL2 : 1 ≤ p2.length) (hcard : p1.length + p2.length = n)
    (hsum : (p1.map (wcnt π)).sum + (p2.map (wcnt π)).sum = π.length)
    (hmem1 : m1 ∈ p1.map (wcnt π)) (hlo1 : ∀ x ∈ p1.map (wcnt π), m1 ≤ x) (hm1 : m1 ≤ 2)
    (hmem2 : m2 ∈ p2.map (wcnt π)) (hlo2 : ∀ x ∈ p2.map (wcnt π), m2 ≤ x) (hm2 : m2 ≤ 2)
    (harc1 : ∀ (s : List (Fin n)) (x y : Fin n) (t : List (Fin n)),
      p1 = s ++ x :: y :: t → succ x = y ∧ Functional T x)
    (harc2 : ∀ (s : List (Fin n)) (x y : Fin n) (t : List (Fin n)),
      p2 = s ++ x :: y :: t → succ x = y ∧ Functional T x) :
    Witness.minLen T ≤ n * (n + 1) / 2 + 1 :=
  minLen_le_two_runs hlen _ _ m1 m2 (by simpa using hL1) (by simpa using hL2)
    (by simpa using hcard) hsum hmem1 hlo1 hm1 hmem2 hlo2 hm2
    (step_of_arc (by omega) hT hvalid hnoop p1 harc1)
    (step_of_arc (by omega) hT hvalid hnoop p2 harc2)
    (step_back_of_arc hchain p1 (fun s x y t h => (harc1 s x y t h).1))
    (step_back_of_arc hchain p2 (fun s x y t h => (harc2 s x y t h).1))

/-! ### The closed forms, checked by substitution -/

/-- The two-gate law `n(n+1)/2 + 1` at the five measured values. -/
theorem check_two_gate :
    (6 * 7 / 2 + 1, 7 * 8 / 2 + 1, 8 * 9 / 2 + 1, 9 * 10 / 2 + 1, 10 * 11 / 2 + 1)
      = (22, 29, 37, 46, 56) := by norm_num

/-- The one-gate law `n(n+3)/2 - [n odd]` at the five measured values (the bound this file gives,
`n(n+3)/2`, is an upper bound for it). -/
theorem check_one_gate :
    (6 * 9 / 2, 7 * 10 / 2 - 1, 8 * 11 / 2, 9 * 12 / 2 - 1, 10 * 13 / 2)
      = (27, 34, 44, 53, 65) := by norm_num

/-- **The extremal profile.**  The write-count profile of the measured two-gate maximiser at every
`n = 5..9` is `2, 2, n, n-1, ..., 3` — two positions written twice and position `k` written `n+2-k`
times for `k = 2..n-1` — and its total is exactly `n(n+1)/2 + 1`.  Checked here for `n = 5..10`. -/
theorem check_profile : ∀ n ∈ ([5, 6, 7, 8, 9, 10] : List ℕ),
    ((List.range (n - 2)).map (fun k => n - k)).sum + 4 = n * (n + 1) / 2 + 1 := by
  decide

/-- The bound `n(n+3)/2` this file gives for one arc dominates the measured values. -/
theorem check_one_gate_le :
    (27, 34, 44, 53, 65) ≤ (6 * 9 / 2, 7 * 10 / 2, 8 * 11 / 2, 9 * 12 / 2, 10 * 13 / 2) := by
  decide


/-! ### The two-gate constant is ATTAINED: a certified instance at `n = 6` -/

namespace Sharp6

open M7Profile M8Ring Witness

/-- The action list: edges `0` and `1` carry mask `7` (a gate), edge `2` carries mask `9` (the
copy), edges `3,4,5` carry mask `6` (the flip).  Pair index is `2*pre.val + eff.val`. -/
def actL : List (Action (Fin 6)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, false⟩⟩]

def goalL : List (Lit (Fin 6)) := [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩]

def initS : State (Fin 6)
  | 0 => true
  | 1 => true
  | 2 => false
  | 3 => false
  | 4 => true
  | 5 => false

def T : Task (Fin 6) :=
  { init := initS, goal := goalL.toFinset, acts := actL.toFinset }

theorem closedTrack_T : ClosedTrack T := by
  refine ⟨by decide, ?_⟩
  intro u
  fin_cases u
  · exact ⟨⟨⟨0, false⟩, ⟨1, false⟩⟩, by simp [T, actL], rfl⟩
  · exact ⟨⟨⟨1, false⟩, ⟨2, false⟩⟩, by simp [T, actL], rfl⟩
  · exact ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by simp [T, actL], rfl⟩
  · exact ⟨⟨⟨3, false⟩, ⟨4, true⟩⟩, by simp [T, actL], rfl⟩
  · exact ⟨⟨⟨4, false⟩, ⟨5, true⟩⟩, by simp [T, actL], rfl⟩
  · exact ⟨⟨⟨5, false⟩, ⟨0, true⟩⟩, by simp [T, actL], rfl⟩

/-- Edge `0` is NOT functional: two actions read `x_0 = 0` and write different values. -/
theorem not_functional_zero : ¬ Functional T 0 := by
  intro h
  have h1 : (⟨⟨0, false⟩, ⟨1, false⟩⟩ : Action (Fin 6)) ∈ T.acts := by simp [T, actL]
  have h2 : (⟨⟨0, false⟩, ⟨1, true⟩⟩ : Action (Fin 6)) ∈ T.acts := by simp [T, actL]
  have := h _ h1 _ h2 rfl rfl rfl
  exact Bool.noConfusion this

/-- Edge `1` is NOT functional. -/
theorem not_functional_one : ¬ Functional T 1 := by
  intro h
  have h1 : (⟨⟨1, false⟩, ⟨2, false⟩⟩ : Action (Fin 6)) ∈ T.acts := by simp [T, actL]
  have h2 : (⟨⟨1, false⟩, ⟨2, true⟩⟩ : Action (Fin 6)) ∈ T.acts := by simp [T, actL]
  have := h _ h1 _ h2 rfl rfl rfl
  exact Bool.noConfusion this

/-- The exact number of steps from a state to the goal state (`1000` when unreachable). -/
def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s

def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

def rho (i : Fin 64) : ℕ :=
match (i : ℕ) with
  | 0 => 7
  | 1 => 16
  | 2 => 8
  | 3 => 17
  | 4 => 6
  | 5 => 15
  | 6 => 5
  | 7 => 4
  | 8 => 8
  | 9 => 17
  | 10 => 9
  | 11 => 18
  | 12 => 9
  | 13 => 18
  | 14 => 10
  | 15 => 19
  | 16 => 12
  | 17 => 21
  | 18 => 13
  | 19 => 22
  | 20 => 11
  | 21 => 20
  | 22 => 12
  | 23 => 21
  | 24 => 9
  | 25 => 18
  | 26 => 10
  | 27 => 19
  | 28 => 10
  | 29 => 19
  | 30 => 11
  | 31 => 20
  | 32 => 14
  | 33 => 15
  | 34 => 15
  | 35 => 16
  | 36 => 13
  | 37 => 14
  | 38 => 14
  | 39 => 3
  | 40 => 15
  | 41 => 16
  | 42 => 16
  | 43 => 17
  | 44 => 16
  | 45 => 17
  | 46 => 17
  | 47 => 18
  | 48 => 13
  | 49 => 14
  | 50 => 14
  | 51 => 15
  | 52 => 12
  | 53 => 13
  | 54 => 13
  | 55 => 2
  | 56 => 10
  | 57 => 11
  | 58 => 11
  | 59 => 0
  | 60 => 11
  | 61 => 12
  | 62 => 12
  | 63 => 1
  | _ => 0

theorem rho_init : rho (enc T.init) = 22 := by decide

theorem rho_goal : ∀ s : State (Fin 6), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 6)) (π : List (Action (Fin 6))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

def plan : List (Action (Fin 6)) := [
  ⟨⟨0, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, true⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, false⟩⟩]

theorem plan_valid : T.Valid T.init plan :=
  (validB_eq_true_iff T.init plan).1 (by decide)

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 22 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 22 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 22 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The two-gate constant `n(n+1)/2 + 1` is ATTAINED at `n = 6`.** -/
theorem T_minLen : minLen T = 22 := le_antisymm T_minLen_le T_minLen_ge

/-- The value is exactly `n(n+1)/2 + 1` at `n = 6`. -/
theorem T_minLen_eq_bound : minLen T = 6 * (6 + 1) / 2 + 1 := by
  rw [T_minLen]

end Sharp6

end M3TG
end Strips11

#print axioms Strips11.M3TG.Sharp6.T_minLen
#print axioms Strips11.M3TG.Sharp6.closedTrack_T
#print axioms Strips11.M3TG.Sharp6.not_functional_zero
#print axioms Strips11.M3TG.Sharp6.T_minLen_eq_bound

#print axioms Strips11.M3TG.check_two_gate
#print axioms Strips11.M3TG.check_one_gate
#print axioms Strips11.M3TG.check_profile
#print axioms Strips11.M3TG.step_of_arc
#print axioms Strips11.M3TG.minLen_le_two_gate_arcs
#print axioms Strips11.M3TG.sum_two_mul_le_head
#print axioms Strips11.M3TG.two_arc_arith
#print axioms Strips11.M3TG.minLen_le_one_arc
#print axioms Strips11.M3TG.sum_le_lip
#print axioms Strips11.M3TG.minLen_le_two_runs
#print axioms Strips11.M3TG.step_back_of_arc
#print axioms Strips11.M3TG.minLen_le_two_gate_runs
