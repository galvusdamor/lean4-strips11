/-
  PAYMENT (BALANCE) INEQUALITY AND THE CLOCK LAW FOR ALL k (swarm smw7tde3s m2; addendum 185).

  exists_shortest_payment : every solvable T has a shortest plan with
    (a) wc v <= 1 + sum over w in nbrs T v of wc w        (wc = #steps writing v,
        nbrs T v = variables written by actions of T that read v)  -- addendum 144's
        neighbour inequality, previously PROSE,
    (b) 2 * wc v <= minLen T + 1  when NO action of T both reads and writes v:
        no variable is written more than half the plan.
  Derived from Justify.exists_read_between plus injectivity of justR, so it inherits the
  tree's justification machinery.  LIMIT: hypothesis (b) is the negation of a self-reading
  action, so it does NOT apply to the records (Path6 has self-flips; the engine's hub writes
  itself).  Do not apply it there.

  ClockT.minLen_clock : minLen (clockT k) = k + 1 for ALL k >= 2 (addendum 144 had BFS for
  k <= 12 only).  A chained counter IS expressible; the goal forces exactly one bus write.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
# The write-read payment inequality for STRIPS-1-1 plans

This file machine-checks the **payment (balance) relation** between write counts of neighbouring
variables in a shortest plan, which HANDOFF addendum 144 records as "checked, 0 violations" on
`1429` random tasks but never as a theorem:

    wc v  <=  1 +  sum over w in nbrs T v of  wc w          (payment)
    (nbrs T v = the variables written by an action of T that READS v)

and its consequence, the "no variable is written more than half the plan" bound

    2 * wc v  <=  pi.length + 1        (for every v with no action of T reading and writing v)

where `wc v` is the number of steps of the plan that write the variable `v`.

The engine behind both is the tree's own pair-deletion lemma `Justify.exists_read_between`: in a
shortest plan every write of `v` that is followed by another write of `v` is separated from it by a
step that READS `v`.  The justification map `Justify.justR` therefore injects the non-last writes of
`v` into the steps that read `v`, and each of those steps writes a neighbour of `v`.  Counting the
injection gives the payment inequality; splitting the readers into self-steps and proper readers and
using that a proper reader of `v` is not a write of `v` gives the half bound.

Main declarations
  `wc`, `rc`, `sc`, `rwc`, `pnbrs`, `nbrs`            the counting vocabulary
  `wc_le_succ_rc`                                     non-last writes inject into readers
  `wc_le_succ_sum_pnbrs`                              the payment inequality (plan form)
  `two_mul_wc_le_length_add_sc`                       2 wc v <= |pi| + sc v + 1
  `two_mul_wc_le_length`                              2 wc v <= |pi| + 1 when v is not self-read
  `exists_shortest_payment`                           the two bounds at a shortest plan of any
                                                      solvable task, phrased with `nbrs T v`

No `sorry`; the standard three axioms only.
-/
import Strips11.Justify

namespace Strips11
namespace Payment

noncomputable section

open Classical

variable {n : ℕ}

/-! ### Counting vocabulary -/

/-- The number of steps of `π` that **write** the variable `v`. -/
def wc (π : List (Action (Fin n))) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin π.length => Justify.wvar π i = v)).card

/-- The number of steps of `π` that **read** the variable `v`. -/
def rc (π : List (Action (Fin n))) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin π.length => Justify.rvar π i = v)).card

/-- The number of steps of `π` that both read and write `v` (self-steps of `v`). -/
def sc (π : List (Action (Fin n))) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin π.length => Justify.rvar π i = v ∧ Justify.wvar π i = v)).card

/-- The number of steps of `π` that read `v` and write `w`. -/
def rwc (π : List (Action (Fin n))) (v w : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin π.length => Justify.rvar π i = v ∧ Justify.wvar π i = w)).card

/-- The variables written by a step of `π` that reads `v` (the plan's own neighbour set). -/
def pnbrs (π : List (Action (Fin n))) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => ∃ i : Fin π.length, Justify.rvar π i = v ∧ Justify.wvar π i = w)

/-- The variables written by an action of the task `T` that reads `v`. -/
def nbrs (T : Task (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (T.acts.filter (fun a => a.pre.var = v)).image (fun a => a.eff.var)

/-! ### Elementary counts -/

/-- Write counts add up to the plan length. -/
theorem length_eq_sum_wc (π : List (Action (Fin n))) : π.length = ∑ v : Fin n, wc π v := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin π.length)))
    (t := (Finset.univ : Finset (Fin n))) (f := Justify.wvar π) (fun x _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  exact Finset.sum_congr rfl (fun v _ => rfl)

/-- No variable is written more often than the plan is long. -/
theorem wc_le_length (π : List (Action (Fin n))) (v : Fin n) : wc π v ≤ π.length := by
  have h : (Finset.univ.filter (fun i : Fin π.length => Justify.wvar π i = v)).card
      ≤ (Finset.univ : Finset (Fin π.length)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa [wc, Finset.card_univ, Fintype.card_fin] using h

/-- Readers split by the variable they write. -/
theorem rc_eq_sum_rwc (π : List (Action (Fin n))) (v : Fin n) :
    rc π v = ∑ w : Fin n, rwc π v w := by
  unfold rc
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin π.length)).filter
      (fun i : Fin π.length => Justify.rvar π i = v))
    (t := (Finset.univ : Finset (Fin n))) (f := Justify.wvar π) (fun x _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  unfold rwc
  rw [Finset.filter_filter]

/-- A reader of `v` that writes `w` is a write of `w`. -/
theorem rwc_le_wc (π : List (Action (Fin n))) (v w : Fin n) : rwc π v w ≤ wc π w := by
  unfold rwc wc
  exact Finset.card_le_card (fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2)

/-- Off the neighbour set there is no reader of `v` writing `w`. -/
theorem rwc_eq_zero_of_not_mem_pnbrs {π : List (Action (Fin n))} {v w : Fin n}
    (h : w ∉ pnbrs π v) : rwc π v w = 0 := by
  unfold rwc
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨i, hi⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact h (by simp only [pnbrs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hi⟩)

/-! ### Non-last writes inject into readers -/

/-- **The payment step.**  In a justified plan (every write that is followed by another write of
the same variable has a `justR` witness) the number of writes of `v` is at most the number of
readers of `v` plus one: the only write that may fail to be read is the last one. -/
theorem wc_le_succ_rc {π : List (Action (Fin n))} (v : Fin n)
    (hjust : ∀ i : Fin π.length, Justify.nxt π i < π.length → Justify.justR π i ≠ none) :
    wc π v ≤ rc π v + 1 := by
  set A : Finset (Fin π.length) :=
    Finset.univ.filter (fun i => Justify.wvar π i = v) with hAdef
  set B : Finset (Fin π.length) :=
    A.filter (fun i => Justify.nxt π i < π.length) with hBdef
  set C : Finset (Fin π.length) :=
    A.filter (fun i => ¬ Justify.nxt π i < π.length) with hCdef
  have hwc : wc π v = A.card := by
    show (Finset.univ.filter (fun i : Fin π.length => Justify.wvar π i = v)).card = A.card
    rw [hAdef]
  have hAcard : A.card = B.card + C.card := by
    have h := Finset.card_filter_add_card_filter_not (s := A)
      (p := fun i : Fin π.length => Justify.nxt π i < π.length)
    simp only [hBdef, hCdef, ← h]
  have memB : ∀ {i : Fin π.length}, i ∈ B →
      (Justify.wvar π i = v ∧ Justify.nxt π i < π.length) := by
    intro i hi
    have h2 := hi
    simp only [hBdef, hAdef, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    exact h2
  have hB : B.card ≤ rc π v := by
    unfold rc
    refine Finset.card_le_card_of_injOn (fun i : Fin π.length => (Justify.justR π i).getD i)
      ?_ ?_
    · intro i hi
      have hiB : i ∈ B := by simpa using hi
      obtain ⟨hiA, hiN⟩ := memB hiB
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hjust i hiN)
      obtain ⟨-, -, hpre⟩ := Justify.justR_spec hj
      have hpj : (π[j.1]'j.2).pre.var = v := by
        have h1 := Justify.preAt_getElem (π := π) j.2
        rw [hpre] at h1
        have h2 := Option.some.inj h1.symm
        rw [h2]
        exact hiA
      change (Justify.justR π i).getD i ∈
        ↑(Finset.univ.filter (fun i : Fin π.length => Justify.rvar π i = v))
      rw [show (Justify.justR π i).getD i = j from by rw [hj]; rfl]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hpj⟩
    · intro i hi i' hi' heq
      have hiB : i ∈ B := by simpa using hi
      have hi'B : i' ∈ B := by simpa using hi'
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hjust i (memB hiB).2)
      obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.mp (hjust i' (memB hi'B).2)
      have h1 : (Justify.justR π i).getD i = j := by rw [hj]; rfl
      have h2 : (Justify.justR π i').getD i' = j' := by rw [hj']; rfl
      have heq' : j = j' := by
        have e1 : ((fun i : Fin π.length => (Justify.justR π i).getD i) i) = j := h1
        have e2 : ((fun i : Fin π.length => (Justify.justR π i).getD i) i') = j' := h2
        rw [e1, e2] at heq
        exact heq
      subst heq'
      exact Justify.justR_inj hj hj'
  have hC : C.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [hCdef, hBdef, hAdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    obtain ⟨hiA, hiN⟩ := hi
    obtain ⟨hjA, hjN⟩ := hj
    have hni : Justify.nxt π i = π.length := by have := Justify.nxt_le π i; omega
    have hnj : Justify.nxt π j = π.length := by have := Justify.nxt_le π j; omega
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have heff : Justify.effAt π j.1 = Justify.effAt π i.1 := by
        rw [Justify.effAt_getElem j.2, Justify.effAt_getElem i.2]
        simp only [Justify.wvar] at hiA hjA
        rw [hiA, hjA]
      have := Justify.nxt_le_of_eff π i hlt heff
      omega
    · have heff : Justify.effAt π i.1 = Justify.effAt π j.1 := by
        rw [Justify.effAt_getElem i.2, Justify.effAt_getElem j.2]
        simp only [Justify.wvar] at hiA hjA
        rw [hiA, hjA]
      have := Justify.nxt_le_of_eff π j hgt heff
      omega
  omega

/-- **The payment inequality, plan form**: the writes of `v` are paid for by the writes of the
variables that actions reading `v` write. -/
theorem wc_le_succ_sum_pnbrs {π : List (Action (Fin n))} (v : Fin n)
    (hjust : ∀ i : Fin π.length, Justify.nxt π i < π.length → Justify.justR π i ≠ none) :
    wc π v ≤ 1 + ∑ w ∈ pnbrs π v, wc π w := by
  have h1 : wc π v ≤ rc π v + 1 := wc_le_succ_rc v hjust
  have h2 : rc π v ≤ ∑ w ∈ pnbrs π v, wc π w := by
    rw [rc_eq_sum_rwc]
    rw [← Finset.sum_subset (s₁ := pnbrs π v) (s₂ := Finset.univ)
      (f := fun w => rwc π v w) (Finset.subset_univ _)]
    · exact Finset.sum_le_sum (fun w _ => rwc_le_wc π v w)
    · intro x _ hx
      exact rwc_eq_zero_of_not_mem_pnbrs hx
  omega

/-! ### The half bound -/

/-- Readers of `v` split into self-steps and proper readers, and a proper reader is not a write
of `v`. -/
theorem rc_le_sc_add_sub (π : List (Action (Fin n))) (v : Fin n) :
    rc π v ≤ sc π v + (π.length - wc π v) := by
  set R : Finset (Fin π.length) :=
    Finset.univ.filter (fun i => Justify.rvar π i = v) with hRdef
  set S : Finset (Fin π.length) :=
    Finset.univ.filter (fun i => Justify.rvar π i = v ∧ Justify.wvar π i = v) with hSdef
  set N : Finset (Fin π.length) :=
    Finset.univ.filter (fun i => Justify.rvar π i = v ∧ Justify.wvar π i ≠ v) with hNdef
  set W : Finset (Fin π.length) :=
    Finset.univ.filter (fun i => Justify.wvar π i = v) with hWdef
  have hrc : rc π v = R.card := by
    show (Finset.univ.filter (fun i : Fin π.length => Justify.rvar π i = v)).card = R.card
    rw [hRdef]
  have hsc : sc π v = S.card := by
    show (Finset.univ.filter (fun i : Fin π.length =>
      Justify.rvar π i = v ∧ Justify.wvar π i = v)).card = S.card
    rw [hSdef]
  have hwc : wc π v = W.card := by
    show (Finset.univ.filter (fun i : Fin π.length => Justify.wvar π i = v)).card = W.card
    rw [hWdef]
  have hS_eq : (R.filter (fun i => Justify.wvar π i = v)) = S := by
    rw [hRdef, hSdef, Finset.filter_filter]
  have hN_eq : (R.filter (fun i => ¬ Justify.wvar π i = v)) = N := by
    rw [hRdef, hNdef, Finset.filter_filter]
  have hRS : R.card = S.card + N.card := by
    have h := Finset.card_filter_add_card_filter_not (s := R)
      (p := fun i : Fin π.length => Justify.wvar π i = v)
    rw [hS_eq, hN_eq] at h
    omega
  have hdisj : Disjoint N W := by
    rw [Finset.disjoint_left]
    intro i hi hiW
    simp only [hNdef, hWdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi hiW
    exact hi.2 hiW
  have hNW : N.card + W.card ≤ π.length := by
    have h1 : (N ∪ W).card = N.card + W.card := Finset.card_union_of_disjoint hdisj
    have h2 : (N ∪ W).card ≤ (Finset.univ : Finset (Fin π.length)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  omega

/-- **The half bound with self-steps**: `2 * wc v ≤ |pi| + sc v + 1`. -/
theorem two_mul_wc_le_length_add_sc {π : List (Action (Fin n))} (v : Fin n)
    (hjust : ∀ i : Fin π.length, Justify.nxt π i < π.length → Justify.justR π i ≠ none) :
    2 * wc π v ≤ π.length + sc π v + 1 := by
  have h1 : wc π v ≤ rc π v + 1 := wc_le_succ_rc v hjust
  have h2 : rc π v ≤ sc π v + (π.length - wc π v) := rc_le_sc_add_sub π v
  have h3 : wc π v ≤ π.length := wc_le_length π v
  omega

/-- No action reading `v` writes `v` precisely when `v` is not its own plan-neighbour. -/
theorem sc_eq_zero_of_not_mem_pnbrs {π : List (Action (Fin n))} {v : Fin n}
    (h : v ∉ pnbrs π v) : sc π v = 0 := by
  unfold sc
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨i, hi⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact h (by simp only [pnbrs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hi⟩)

/-- **No variable is written more than half the plan**, when no action reads and writes it. -/
theorem two_mul_wc_le_length {π : List (Action (Fin n))} {v : Fin n}
    (hjust : ∀ i : Fin π.length, Justify.nxt π i < π.length → Justify.justR π i ≠ none)
    (hv : v ∉ pnbrs π v) : 2 * wc π v ≤ π.length + 1 := by
  have h := two_mul_wc_le_length_add_sc (π := π) v hjust
  rw [sc_eq_zero_of_not_mem_pnbrs hv] at h
  omega

/-! ### Task-level form -/

/-- Every action of a valid plan belongs to the task. -/
theorem valid_mem {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) {a : Action (Fin n)} (ha : a ∈ π) : a ∈ T.acts := by
  induction π generalizing s with
  | nil => exact absurd ha (by simp)
  | cons b t ih =>
      obtain ⟨hb, -, hrest⟩ := h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hb
      · exact ih hrest hmem

/-- The plan's neighbour set sits inside the task's. -/
theorem pnbrs_subset_nbrs {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (v : Fin n) : pnbrs π v ⊆ nbrs T v := by
  intro w hw
  simp only [pnbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨i, h1, h2⟩ := hw
  have hmem : π[i.1]'i.2 ∈ T.acts := valid_mem hval (List.getElem_mem i.2)
  rw [nbrs, Finset.mem_image]
  refine ⟨π[i.1]'i.2, ?_, ?_⟩
  · rw [Finset.mem_filter]
    exact ⟨hmem, by simpa [Justify.rvar] using h1⟩
  · simpa [Justify.wvar] using h2

/-- **The payment inequality and the half bound at a shortest plan.**  Every solvable task has a
shortest plan `π` in which, for every variable `v`,
`wc v <= 1 + sum over the task-neighbours w of v of wc w`, and `2 * wc v <= |π| + 1` whenever no
action of the task both reads and writes `v`. -/
theorem exists_shortest_payment (T : Task (Fin n)) (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      (∀ v : Fin n, wc π v ≤ 1 + ∑ w ∈ nbrs T v, wc π w) ∧
      (∀ v : Fin n, (∀ a ∈ T.acts, ¬ (a.pre.var = v ∧ a.eff.var = v)) →
        2 * wc π v ≤ Witness.minLen T + 1) := by
  obtain ⟨π, hsol, hlen, hjust⟩ := Justify.exists_shortest_justified T hT
  refine ⟨π, hsol, hlen, ?_, ?_⟩
  · intro v
    have h1 : wc π v ≤ 1 + ∑ w ∈ pnbrs π v, wc π w := wc_le_succ_sum_pnbrs v hjust
    have h2 : (∑ w ∈ pnbrs π v, wc π w) ≤ ∑ w ∈ nbrs T v, wc π w :=
      Finset.sum_le_sum_of_subset_of_nonneg (pnbrs_subset_nbrs hsol.1 v)
        (fun w _ _ => Nat.zero_le _)
    omega
  · intro v hv
    have hv' : v ∉ pnbrs π v := by
      intro hcon
      simp only [pnbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hcon
      obtain ⟨i, h1, h2⟩ := hcon
      have hmem : π[i.1]'i.2 ∈ T.acts := valid_mem hsol.1 (List.getElem_mem i.2)
      exact hv _ hmem ⟨by simpa [Justify.rvar] using h1, by simpa [Justify.wvar] using h2⟩
    have h3 : 2 * wc π v ≤ π.length + 1 := two_mul_wc_le_length hjust hv'
    rw [hlen] at h3
    exact h3


/-! ### Application: the clock family `CLOCK k` is expressible but unforceable

`CLOCK k` has a bus variable and `k` clock variables `x_1 … x_k`; the setter of `x_i` tests
`bus = p_i` where `p_i` alternates with `i`, and every `x_i` unlocks the tick `bus := p_{i+1}`.
So the action set contains a working clock: `x_1 → bus → x_2 → bus → … → x_k` is a valid chain of
`2k-1` steps.  The theorem below says no goal can force it: the optimum is `k+1`, one bus write plus
one write per clock variable, because all clock variables with `p_i = 0` can be set while the bus is
`0` and all those with `p_i = 1` while it is `1`. -/

namespace ClockT

/-- The bus variable. -/
def bus (k : ℕ) : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩

/-- The `i`-th clock variable, i.e. `x_{i+1}`. -/
def xv (k : ℕ) (i : Fin k) : Fin (k + 1) := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

/-- The bus value tested by the setter of `x_{i+1}`; it alternates with `i`. -/
def pval (k : ℕ) (i : Fin k) : Bool := decide ((i.1 + 1) % 2 = 0)

/-- `bus = p_i → x_{i+1} := 1`. -/
def setAct (k : ℕ) (i : Fin k) : Action (Fin (k + 1)) :=
  ⟨⟨bus k, pval k i⟩, ⟨xv k i, true⟩⟩

/-- The tick `x_{i+1} = 1 → bus := 1` (the bus write that releases the `pval = 1` group). -/
def tickAct (k : ℕ) (i : Fin k) : Action (Fin (k + 1)) :=
  ⟨⟨xv k i, true⟩, ⟨bus k, true⟩⟩

/-- The action set of `CLOCK k`. -/
def acts (k : ℕ) : Finset (Action (Fin (k + 1))) :=
  (Finset.univ.image (fun i : Fin k => setAct k i)) ∪
    (Finset.univ.image (fun i : Fin k => tickAct k i))

/-- The goal literal `x_{i+1} = 1`. -/
def glit (k : ℕ) (i : Fin k) : Lit (Fin (k + 1)) := ⟨xv k i, true⟩

/-- The goal of `CLOCK k`: every clock variable equals `1`. -/
def goalF (k : ℕ) : Finset (Lit (Fin (k + 1))) := Finset.univ.image (glit k)

/-- `CLOCK k` from the zero state. -/
def clockT (k : ℕ) : Task (Fin (k + 1)) := ⟨fun _ => false, goalF k, acts k⟩

@[simp] theorem setAct_pre (k : ℕ) (i : Fin k) :
    (setAct k i).pre = ⟨bus k, pval k i⟩ := rfl

@[simp] theorem setAct_eff (k : ℕ) (i : Fin k) : (setAct k i).eff = ⟨xv k i, true⟩ := rfl

@[simp] theorem tickAct_pre (k : ℕ) (i : Fin k) : (tickAct k i).pre = ⟨xv k i, true⟩ := rfl

@[simp] theorem tickAct_eff (k : ℕ) (i : Fin k) : (tickAct k i).eff = ⟨bus k, true⟩ := rfl

@[simp] theorem tickAct_eff_var (k : ℕ) (i : Fin k) : (tickAct k i).eff.var = bus k := rfl

theorem pval_of_even {k : ℕ} {i : Fin k} (h : i.1 % 2 = 0) : pval k i = false := by
  have h1 : (i.1 + 1) % 2 = 1 := by omega
  simp [pval, h1]

theorem pval_of_odd {k : ℕ} {i : Fin k} (h : i.1 % 2 = 1) : pval k i = true := by
  have h1 : (i.1 + 1) % 2 = 0 := by omega
  simp [pval, h1]

theorem pval_one {k : ℕ} {i : Fin k} (h : i.1 = 1) : pval k i = true :=
  pval_of_odd (by simp [h])

theorem xv_inj {k : ℕ} {i j : Fin k} (h : xv k i = xv k j) : i = j := by
  have h1 : i.1 + 1 = j.1 + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem bus_ne_xv (k : ℕ) (i : Fin k) : bus k ≠ xv k i := by
  intro h
  have h1 : (0 : ℕ) = i.1 + 1 := congrArg Fin.val h
  omega

theorem xv_ne_bus (k : ℕ) (i : Fin k) : xv k i ≠ bus k := (bus_ne_xv k i).symm

theorem init_bus (k : ℕ) : (clockT k).init (bus k) = false := rfl

/-- A plan all of whose steps avoid `v` leaves `v` alone (**framing**). -/
theorem run_other {k : ℕ} {s : State (Fin (k + 1))} {π : List (Action (Fin (k + 1)))}
    {v : Fin (k + 1)} (h : ∀ a ∈ π, a.eff.var ≠ v) : run s π v = s v := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      have ha : a.eff.var ≠ v := h a (by simp)
      have ht : ∀ b ∈ t, b.eff.var ≠ v := fun b hb => h b (by simp [hb])
      show run (step s a) t v = s v
      rw [ih ht]
      exact State.set_other s a.eff (fun hvv => ha hvv.symm)

/-- If a plan changes `v`, some step writes `v`. -/
theorem exists_write_of_run_ne {k : ℕ} {s : State (Fin (k + 1))}
    {π : List (Action (Fin (k + 1)))} {v : Fin (k + 1)} (h : run s π v ≠ s v) :
    ∃ a ∈ π, a.eff.var = v := by
  by_contra hcon
  refine h (run_other (fun a ha he => hcon ⟨a, ha, he⟩))

/-- A batch of setters keeps every variable that is already `true` at `true`. -/
theorem run_map_set_true {k : ℕ} {l : List (Fin k)} {s : State (Fin (k + 1))} {i : Fin k}
    (h : s (xv k i) = true) : run s (l.map (setAct k)) (xv k i) = true := by
  induction l generalizing s with
  | nil => exact h
  | cons j t ih =>
      apply ih
      show (s.set ⟨xv k j, true⟩) (xv k i) = true
      by_cases hji : i = j
      · subst hji
        exact State.set_same s ⟨xv k i, true⟩
      · have hne : xv k i ≠ (⟨xv k j, true⟩ : Lit (Fin (k + 1))).var := by
          intro hh
          exact hji (xv_inj (by simpa using hh))
        rw [State.set_other s ⟨xv k j, true⟩ hne]
        exact h

/-- **A batch of setters at a constant bus value.** -/
theorem batch {k : ℕ} {l : List (Fin k)} {c : Bool} {s : State (Fin (k + 1))}
    (hs : s (bus k) = c) (hl : ∀ i ∈ l, pval k i = c) :
    (clockT k).Valid s (l.map (setAct k)) ∧
      (∀ i : Fin k, (i ∈ l ∨ s (xv k i) = true) →
        run s (l.map (setAct k)) (xv k i) = true) ∧
      run s (l.map (setAct k)) (bus k) = c := by
  induction l generalizing s with
  | nil => exact ⟨trivial, fun i hi => by
      rcases hi with h | h
      · simp at h
      · exact h, hs⟩
  | cons j t ih =>
      have hj : pval k j = c := hl j (by simp)
      have ht : ∀ i ∈ t, pval k i = c := fun i hi => hl i (by simp [hi])
      have hsat : s.Sat (setAct k j).pre := by
        show s (bus k) = pval k j
        rw [hs, hj]
      have hmem : setAct k j ∈ (clockT k).acts := by
        simp only [clockT, acts, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact Or.inl ⟨j, rfl⟩
      have hs' : (step s (setAct k j)) (bus k) = c := by
        show (s.set ⟨xv k j, true⟩) (bus k) = c
        rw [State.set_other s ⟨xv k j, true⟩ (bus_ne_xv k j)]
        exact hs
      obtain ⟨hv, hval, hb⟩ := ih hs' ht
      refine ⟨⟨hmem, hsat, hv⟩, ?_, hb⟩
      intro i hi
      show run (step s (setAct k j)) (t.map (setAct k)) (xv k i) = true
      rcases hi with hil | hsx
      · rcases List.mem_cons.mp hil with hji | hmem
        · subst hji
          exact run_map_set_true (State.set_same s ⟨xv k i, true⟩)
        · exact hval i (Or.inl hmem)
      · have h1 : (step s (setAct k j)) (xv k i) = true := by
          show (s.set ⟨xv k j, true⟩) (xv k i) = true
          by_cases hji : i = j
          · subst hji
            exact State.set_same s ⟨xv k i, true⟩
          · have hne : xv k i ≠ (⟨xv k j, true⟩ : Lit (Fin (k + 1))).var := by
              intro hh
              exact hji (xv_inj (by simpa using hh))
            rw [State.set_other s ⟨xv k j, true⟩ hne]
            exact hsx
        exact hval i (Or.inr h1)

/-! #### The lower bound -/

/-- A step of `CLOCK k` that writes a clock variable is that variable's setter. -/
theorem eq_setAct_of_mem_acts {k : ℕ} {a : Action (Fin (k + 1))} (ha : a ∈ acts k)
    {i : Fin k} (h : a.eff.var = xv k i) : a = setAct k i := by
  simp only [acts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
  rcases ha with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact congrArg (setAct k) (xv_inj h)
  · exact absurd h (bus_ne_xv k i)

/-- The state before a step of a valid plan satisfies the step's precondition. -/
theorem valid_guard {k : ℕ} {T : Task (Fin (k + 1))} {s : State (Fin (k + 1))}
    {π : List (Action (Fin (k + 1)))} (h : T.Valid s π) (j : ℕ) (hj : j < π.length) :
    (run s (π.take j)).Sat (π[j]'hj).pre := by
  have hdec : π = π.take j ++ π[j]'hj :: π.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j π]
    rw [List.drop_eq_getElem_cons hj]
  rw [hdec, Bounds.valid_append] at h
  exact h.2.2.1

/-- Every clock variable is written at least once by any solving plan. -/
theorem exists_write_xv {k : ℕ} {π : List (Action (Fin (k + 1)))}
    (hsol : (clockT k).Solves π) (i : Fin k) : ∃ a ∈ π, a.eff.var = xv k i := by
  have hgoal : glit k i ∈ (clockT k).goal := by
    simp only [clockT, goalF, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i, rfl⟩
  have hsat : (run (clockT k).init π) (xv k i) = true := hsol.2 _ hgoal
  by_contra hcon
  have h1 : run (clockT k).init π (xv k i) = (clockT k).init (xv k i) :=
    run_other (fun a ha he => hcon ⟨a, ha, he⟩)
  rw [h1] at hsat
  simp [clockT] at hsat

/-- The bus is written at least once by any solving plan, for `k >= 2`. -/
theorem exists_write_bus {k : ℕ} (hk : 2 ≤ k) {π : List (Action (Fin (k + 1)))}
    (hsol : (clockT k).Solves π) : ∃ a ∈ π, a.eff.var = bus k := by
  have h1 : (1 : ℕ) < k := by omega
  obtain ⟨a, ha, heff⟩ := exists_write_xv hsol ⟨1, h1⟩
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ha
  have hacts : π[j] ∈ (clockT k).acts := valid_mem hsol.1 (List.getElem_mem hj)
  have hsetter : π[j]'hj = setAct k ⟨1, h1⟩ := by
    refine eq_setAct_of_mem_acts hacts ?_
    rw [hja]
    exact heff
  have hguard := valid_guard hsol.1 j hj
  rw [hsetter] at hguard
  have hbus : run (clockT k).init (π.take j) (bus k) = true := by
    have hh : run (clockT k).init (π.take j) (bus k) = pval k ⟨1, h1⟩ := hguard
    rw [hh, pval_one rfl]
  have hne : run (clockT k).init (π.take j) (bus k) ≠ (clockT k).init (bus k) := by
    rw [hbus, init_bus]
    exact fun h => nomatch h
  obtain ⟨a', ha', heff'⟩ := exists_write_of_run_ne hne
  exact ⟨a', List.mem_of_mem_take ha', heff'⟩

/-- **The lower bound of the clock law.** -/
theorem length_ge {k : ℕ} (hk : 2 ≤ k) {π : List (Action (Fin (k + 1)))}
    (hsol : (clockT k).Solves π) : k + 1 ≤ π.length := by
  have hxv : ∀ i : Fin k, ∃ a ∈ π, a.eff.var = xv k i := fun i => exists_write_xv hsol i
  have hbus : ∃ a ∈ π, a.eff.var = bus k := exists_write_bus hk hsol
  have hpos : ∀ i : Fin k, 1 ≤ wc π (xv k i) := by
    intro i
    obtain ⟨a, ha, he⟩ := hxv i
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp ha
    unfold wc
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have : (⟨j, hj⟩ : Fin π.length) ∈ (Finset.univ : Finset (Fin π.length)) :=
      Finset.mem_univ _
    have h1 : Justify.wvar π ⟨j, hj⟩ = xv k i := by
      show (π[j]'hj).eff.var = xv k i
      rw [hje, he]
    calc (1 : ℕ) = (if Justify.wvar π ⟨j, hj⟩ = xv k i then 1 else 0) := by rw [h1]; simp
      _ ≤ ∑ i_1 : Fin π.length,
            (if Justify.wvar π i_1 = xv k i then 1 else 0) :=
        Finset.single_le_sum (f := fun i_1 : Fin π.length =>
          if Justify.wvar π i_1 = xv k i then 1 else 0)
          (fun i_1 _ => Nat.zero_le _) (Finset.mem_univ _)
  have hposb : 1 ≤ wc π (bus k) := by
    obtain ⟨a, ha, he⟩ := hbus
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp ha
    unfold wc
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h1 : Justify.wvar π ⟨j, hj⟩ = bus k := by
      show (π[j]'hj).eff.var = bus k
      rw [hje, he]
    calc (1 : ℕ) = (if Justify.wvar π ⟨j, hj⟩ = bus k then 1 else 0) := by rw [h1]; simp
      _ ≤ ∑ i_1 : Fin π.length,
            (if Justify.wvar π i_1 = bus k then 1 else 0) :=
        Finset.single_le_sum (f := fun i_1 : Fin π.length =>
          if Justify.wvar π i_1 = bus k then 1 else 0)
          (fun i_1 _ => Nat.zero_le _) (Finset.mem_univ _)
  have hsum : (∑ i : Fin k, wc π (xv k i)) + wc π (bus k) ≤ π.length := by
    rw [length_eq_sum_wc]
    have hinj : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ Finset.univ,
        xv k i = xv k j → i = j := fun i _ j _ h => xv_inj h
    have hnotmem : bus k ∉ (Finset.univ : Finset (Fin k)).image (xv k) := by
      rw [Finset.mem_image]
      rintro ⟨i, -, hi⟩
      exact bus_ne_xv k i hi.symm
    have hval : (∑ v ∈ insert (bus k) ((Finset.univ : Finset (Fin k)).image (xv k)), wc π v)
        = wc π (bus k) + ∑ i : Fin k, wc π (xv k i) := by
      rw [Finset.sum_insert hnotmem, Finset.sum_image hinj]
    have hle : (∑ v ∈ insert (bus k) ((Finset.univ : Finset (Fin k)).image (xv k)), wc π v)
        ≤ ∑ v, wc π v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => Nat.zero_le _)
    omega
  have hk1 : k ≤ ∑ i : Fin k, wc π (xv k i) := by
    have h3 : (∑ _i : Fin k, (1 : ℕ)) ≤ ∑ i : Fin k, wc π (xv k i) :=
      Finset.sum_le_sum (fun i _ => hpos i)
    simpa using h3
  omega

/-! #### The upper bound -/

/-- The setters whose variable has `pval = false`. -/
def oddIdx (k : ℕ) : List (Fin k) :=
  (List.finRange ((k + 1) / 2)).map (fun p => ⟨2 * p.1, by have := p.2; omega⟩)

/-- The setters whose variable has `pval = true`. -/
def evenIdx (k : ℕ) : List (Fin k) :=
  (List.finRange (k / 2)).map (fun p => ⟨2 * p.1 + 1, by have := p.2; omega⟩)

/-- The `k + 1` step plan: set the `pval = false` group, tick the bus once, set the rest. -/
def plan (k : ℕ) (hk : 2 ≤ k) : List (Action (Fin (k + 1))) :=
  (oddIdx k).map (setAct k) ++ [tickAct k ⟨0, by omega⟩] ++ (evenIdx k).map (setAct k)

theorem odd_pval {k : ℕ} {i : Fin k} (h : i ∈ oddIdx k) : pval k i = false := by
  simp only [oddIdx, List.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  exact pval_of_even (by rw [Fin.val_mk]; omega)

theorem even_pval {k : ℕ} {i : Fin k} (h : i ∈ evenIdx k) : pval k i = true := by
  simp only [evenIdx, List.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  exact pval_of_odd (by rw [Fin.val_mk]; omega)

theorem two_mul_lt_div {j k : ℕ} (h : 2 * j < k) : j < (k + 1) / 2 := by
  have h1 : k + 1 = 2 * ((k + 1) / 2) + (k + 1) % 2 := by
    have hh := Nat.div_add_mod (k + 1) 2
    omega
  have h2 : (k + 1) % 2 ≤ 1 := by
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with h2 | h2 <;> omega
  omega

theorem two_mul_succ_lt_div {j k : ℕ} (h : 2 * j + 1 < k) : j < k / 2 := by
  have h1 : k = 2 * (k / 2) + k % 2 := by
    have hh := Nat.div_add_mod k 2
    omega
  have h2 : k % 2 ≤ 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with h2 | h2 <;> omega
  omega

theorem mem_odd_or_even {k : ℕ} (i : Fin k) : i ∈ oddIdx k ∨ i ∈ evenIdx k := by
  have hdec : i.1 = 2 * (i.1 / 2) + i.1 % 2 := by
    have hh := Nat.div_add_mod i.1 2
    omega
  rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
  · left
    have hlt : 2 * (i.1 / 2) < k := by omega
    have hb : i.1 / 2 < (k + 1) / 2 := two_mul_lt_div hlt
    have hp : ((⟨i.1 / 2, hb⟩ : Fin ((k + 1) / 2)) : ℕ) = i.1 / 2 := Fin.val_mk hb
    refine List.mem_map.mpr ⟨⟨i.1 / 2, hb⟩, List.mem_finRange _, ?_⟩
    exact Fin.ext (by rw [Fin.val_mk]; omega)
  · right
    have hlt : 2 * (i.1 / 2) + 1 < k := by omega
    have hb : i.1 / 2 < k / 2 := two_mul_succ_lt_div hlt
    have hp : ((⟨i.1 / 2, hb⟩ : Fin (k / 2)) : ℕ) = i.1 / 2 := Fin.val_mk hb
    refine List.mem_map.mpr ⟨⟨i.1 / 2, hb⟩, List.mem_finRange _, ?_⟩
    exact Fin.ext (by rw [Fin.val_mk]; omega)

theorem plan_length (k : ℕ) (hk : 2 ≤ k) : (plan k hk).length = k + 1 := by
  simp only [plan, List.length_append, List.length_map, List.length_cons, List.length_nil,
    oddIdx, evenIdx, List.length_finRange]
  omega

theorem plan_solves (k : ℕ) (hk : 2 ≤ k) : (clockT k).Solves (plan k hk) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hv1, hx1, hb1⟩ := batch (k := k) (l := oddIdx k) (c := false)
    (s := (clockT k).init) (init_bus k) (fun i hi => odd_pval hi)
  have hzero_mem : (⟨0, hk1⟩ : Fin k) ∈ oddIdx k := by
    simp only [oddIdx, List.mem_map]
    have h1 : ((⟨0, by omega⟩ : Fin ((k + 1) / 2)) : ℕ) = 0 := Fin.val_mk _
    have h2 : ((⟨0, hk1⟩ : Fin k) : ℕ) = 0 := Fin.val_mk hk1
    refine ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
    exact Fin.ext (by rw [Fin.val_mk]; omega)
  have hx1one : run (clockT k).init ((oddIdx k).map (setAct k)) (xv k ⟨0, hk1⟩) = true :=
    hx1 ⟨0, hk1⟩ (Or.inl hzero_mem)
  have htick_mem : tickAct k ⟨0, hk1⟩ ∈ (clockT k).acts := by
    simp only [clockT, acts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨⟨0, hk1⟩, rfl⟩
  have htick_sat : (run (clockT k).init ((oddIdx k).map (setAct k))).Sat
      (tickAct k ⟨0, hk1⟩).pre := hx1one
  have htick_valid : (clockT k).Valid (run (clockT k).init ((oddIdx k).map (setAct k)))
      [tickAct k ⟨0, hk1⟩] := ⟨htick_mem, htick_sat, trivial⟩
  set s1 := run (clockT k).init (((oddIdx k).map (setAct k)) ++ [tickAct k ⟨0, hk1⟩])
    with hs1
  have hs1_val : s1 = step (run (clockT k).init ((oddIdx k).map (setAct k)))
      (tickAct k ⟨0, hk1⟩) := by
    rw [hs1, Bounds.run_append]
    rfl
  have hs1_bus : s1 (bus k) = true := by
    rw [hs1_val]
    show (run (clockT k).init ((oddIdx k).map (setAct k))).set ⟨bus k, true⟩ (bus k) = true
    rw [State.set_same]
  obtain ⟨hv2, hx2, -⟩ := batch (k := k) (l := evenIdx k) (c := true) (s := s1) hs1_bus
    (fun i hi => even_pval hi)
  refine ⟨?_, ?_⟩
  · rw [plan, Bounds.valid_append]
    refine ⟨?_, hv2⟩
    rw [Bounds.valid_append]
    exact ⟨hv1, htick_valid⟩
  · intro l hl
    simp only [clockT, goalF, glit, Finset.mem_image, Finset.mem_univ, true_and] at hl
    obtain ⟨i, rfl⟩ := hl
    show run (clockT k).init (plan k hk) (xv k i) = true
    rw [plan, Bounds.run_append, ← hs1]
    rcases mem_odd_or_even i with hi | hi
    · have h1 : run (clockT k).init ((oddIdx k).map (setAct k)) (xv k i) = true :=
        hx1 i (Or.inl hi)
      have h2 : s1 (xv k i) = true := by
        rw [hs1_val]
        show (run (clockT k).init ((oddIdx k).map (setAct k))).set ⟨bus k, true⟩ (xv k i)
          = true
        by_cases hc : xv k i = bus k
        · rw [hc, State.set_same]
        · rw [State.set_other _ _ (fun hh => hc (by simpa using hh))]
          exact h1
      exact run_map_set_true h2
    · exact hx2 i (Or.inl hi)

/-- **The clock law, upper side.** -/
theorem exists_short_plan (k : ℕ) (hk : 2 ≤ k) :
    ∃ π : List (Action (Fin (k + 1))), (clockT k).Solves π ∧ π.length = k + 1 :=
  ⟨plan k hk, plan_solves k hk, plan_length k hk⟩

/-- **The clock law, lower side.** -/
theorem every_plan_long (k : ℕ) (hk : 2 ≤ k) {π : List (Action (Fin (k + 1)))}
    (h : (clockT k).Solves π) : k + 1 ≤ π.length := length_ge hk h

/-- **The clock law.**  `CLOCK k` for `k >= 2` has optimum exactly `k + 1`: the goal can force one
bus write and no more, however long the clock chain in the action set is. -/
theorem minLen_clock (k : ℕ) (hk : 2 ≤ k) : Witness.minLen (clockT k) = k + 1 := by
  have hsol : (clockT k).Solvable := ⟨plan k hk, plan_solves k hk⟩
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
  have h1 : k + 1 ≤ π.length := length_ge hk hπ
  have hlow : k + 1 ≤ Witness.minLen (clockT k) := by
    rw [← hlen]
    exact h1
  have hup : Witness.minLen (clockT k) ≤ k + 1 := by
    have h2 := Witness.minLen_le (plan_solves k hk)
    rw [plan_length k hk] at h2
    exact h2
  omega

#print axioms Strips11.Payment.ClockT.minLen_clock
#print axioms Strips11.Payment.ClockT.run_other
#print axioms Strips11.Payment.ClockT.every_plan_long
#print axioms Strips11.Payment.ClockT.exists_short_plan

end ClockT

#print axioms Strips11.Payment.wc_le_succ_rc
#print axioms Strips11.Payment.wc_le_succ_sum_pnbrs
#print axioms Strips11.Payment.two_mul_wc_le_length_add_sc
#print axioms Strips11.Payment.two_mul_wc_le_length
#print axioms Strips11.Payment.exists_shortest_payment

end

end Payment
end Strips11
