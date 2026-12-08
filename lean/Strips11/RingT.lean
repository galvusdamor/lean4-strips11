/-
  AN EXACT ALL-`n` LAW AT LEADING CONSTANT 1/2 ON A FULLY CYCLIC FAMILY
  (swarm smw53onkt, member m7; addendum 162).

      M7.cascade        :  COPY-PAIR CASCADE.  If every action writing `y` copies `x`
                           (`a.pre = <x, a.eff.val>`), `init x = init y`, and the goal fixes `x` and `y`
                           to DIFFERENT values, then for every shortest plan  `#writes y + 1 <= #writes x`.
                           The proof is an INVARIANT on prefixes (`#x - #y >= [x,y differ]`) -- no
                           potential, no rank, no descent.  This matters because "state potentials /
                           ranks of any kind" is dead in this tree (`path6_not_descends_reachable`);
                           this is a working technique that is not a descent.
      M7Ring.ringT_minLen :  2 * minLen (ringT L) = L(L+1),  i.e.  minLen = n(n-1)/2  with n = L+1,
                           EXACTLY, for every L.

  `ringT L` = closed copy ring on `n = L+1` variables: `(i-1, v) -> (i, v)` for `i >= 1`,
  `gateOne = (L, false) -> (0, true)`, `gateZero = (L, false) -> (0, false)`; `init = 0^n`; the goal
  fixes EVERY variable to `tgt j = alt (L - j)` with `alt k = (k odd)`.  Every variable lies on a
  read->write cycle (`n_A = 0`), so this is a fully cyclic family with quadratic shortest plans.

  Independently verified by the assistant by reconstructing the action set and running its own BFS,
  L = 1..12: minLen = 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78 = L(L+1)/2 in every case.

  This is a DIFFERENT family from `M11Ring`'s closed-track ring (`(n^2-11n+60)/2`); both have leading
  constant 1/2 and both are fully cyclic.  Do not conflate them.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Bounds

namespace Strips11
namespace M7

variable {n : ℕ}

/-! ### Counting the writes of a variable -/

/-- Number of steps of `π` that write the variable `v`. -/
def wc {n : ℕ} (v : Fin n) : List (Action (Fin n)) → ℕ
  | [] => 0
  | a :: t => (if a.eff.var = v then 1 else 0) + wc v t

@[simp] theorem wc_nil (v : Fin n) : wc v ([] : List (Action (Fin n))) = 0 := rfl

theorem wc_cons (v : Fin n) (a : Action (Fin n)) (t : List (Action (Fin n))) :
    wc v (a :: t) = (if a.eff.var = v then 1 else 0) + wc v t := rfl

/-- `0` when the state agrees at `x` and `y`, `1` when it differs. -/
def dj (s : State (Fin n)) (x y : Fin n) : ℕ := if s x = s y then 0 else 1

theorem dj_le_one (s : State (Fin n)) (x y : Fin n) : dj s x y ≤ 1 := by
  unfold dj; split <;> omega

theorem dj_of_eq (s : State (Fin n)) {x y : Fin n} (h : s x = s y) : dj s x y = 0 := by
  unfold dj; rw [if_pos h]

theorem dj_of_ne (s : State (Fin n)) {x y : Fin n} (h : s x ≠ s y) : dj s x y = 1 := by
  unfold dj; rw [if_neg h]

/-! ### The one-step inequality -/

theorem step_eff (s : State (Fin n)) (a : Action (Fin n)) :
    (step s a) a.eff.var = a.eff.val := State.set_same s a.eff

theorem step_other (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n} (h : v ≠ a.eff.var) :
    (step s a) v = s v := State.set_other s a.eff h

/-- If a step is effective (it changes the state) then it flips the value of the variable it
writes. -/
theorem eff_ne_val {s : State (Fin n)} {a : Action (Fin n)} (h : step s a ≠ s) :
    s a.eff.var ≠ a.eff.val := by
  intro hc
  exact h (State.set_eq_self (s := s) (l := a.eff) hc)

/-- **The one-step inequality.**  A step that writes `y` (by copying `x`) closes the gap between
`x` and `y`, and it can only be effective when the gap is open; any other step changes the gap by
at most what it contributes to the write count of `x`. -/
theorem step_dj {x y : Fin n} (hxy : x ≠ y) {a : Action (Fin n)}
    (hc : a.eff.var = y → a.pre = (⟨x, a.eff.val⟩ : Lit (Fin n)))
    {s : State (Fin n)} (happ : s.Sat a.pre) (heff : step s a ≠ s) :
    (if a.eff.var = y then 1 else 0) + dj (step s a) x y ≤
      (if a.eff.var = x then 1 else 0) + dj s x y := by
  by_cases hy : a.eff.var = y
  · -- the step writes `y`, copying `x`
    have hpre : s x = a.eff.val := by
      have h1 := hc hy
      have h2 : s a.pre.var = a.pre.val := happ
      rw [h1] at h2
      simpa using h2
    have hsne : s y ≠ a.eff.val := by
      have := eff_ne_val heff
      rwa [hy] at this
    have hxy' : ¬ (a.eff.var = x) := by rw [hy]; exact fun h => hxy h.symm
    have hx_new : (step s a) x = s x := step_other s a (fun h => hxy' h.symm)
    have hy_new : (step s a) y = s x := by rw [← hy, step_eff, hpre]
    have e1 : (if a.eff.var = y then 1 else 0) = 1 := if_pos hy
    have e2 : (if a.eff.var = x then 1 else 0) = 0 := if_neg hxy'
    have e3 : dj (step s a) x y = 0 := dj_of_eq _ (by rw [hx_new, hy_new])
    have e4 : dj s x y = 1 := dj_of_ne _ (fun h => hsne (h ▸ hpre))
    omega
  · by_cases hx : a.eff.var = x
    · -- the step writes `x`
      have e1 : (if a.eff.var = y then 1 else 0) = 0 := if_neg hy
      have e2 : (if a.eff.var = x then 1 else 0) = 1 := if_pos hx
      have e3 := dj_le_one (step s a) x y
      have e4 : 0 ≤ dj s x y := Nat.zero_le _
      omega
    · -- the step writes neither
      have hx' : (step s a) x = s x := step_other s a (fun h => hx h.symm)
      have hy' : (step s a) y = s y := step_other s a (fun h => hy h.symm)
      have hdj : dj (step s a) x y = dj s x y := by
        unfold dj; rw [hx', hy']
      have e1 : (if a.eff.var = y then 1 else 0) = 0 := if_neg hy
      have e2 : (if a.eff.var = x then 1 else 0) = 0 := if_neg hx
      omega

/-! ### The fold -/

/-- **The cascade fold.**  For any list of actions valid from `s` in which every step is
effective, and in which every action writing `y` copies `x`:

    (writes of y) + [final x and y differ] <= (writes of x) + [initial x and y differ]. -/
theorem cascade_aux {x y : Fin n} (hxy : x ≠ y) {T : Task (Fin n)}
    (hcopy : ∀ a ∈ T.acts, a.eff.var = y → a.pre = (⟨x, a.eff.val⟩ : Lit (Fin n))) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), T.Valid s π →
      (∀ (i : ℕ) (hi : i < π.length),
        step (run s (π.take i)) π[i] ≠ run s (π.take i)) →
      wc y π + dj (run s π) x y ≤ wc x π + dj s x y
  | s, [], _, _ => by
      have h : run s ([] : List (Action (Fin n))) = s := rfl
      rw [wc_nil, wc_nil, h]
  | s, a :: t, hv, he => by
      have ha : a ∈ T.acts := hv.1
      have happ : s.Sat a.pre := hv.2.1
      have htail : T.Valid (step s a) t := hv.2.2
      have hhead : step s a ≠ s := he 0 (by simp)
      have hetail : ∀ (i : ℕ) (hi : i < t.length),
          step (run (step s a) (t.take i)) t[i] ≠ run (step s a) (t.take i) := by
        intro i hi
        have h1 := he (i + 1) (by simpa using hi)
        simpa only [List.take_succ_cons, List.getElem_cons_succ, run] using h1
      have ih := cascade_aux hxy hcopy (step s a) t htail hetail
      have hst := step_dj hxy (x := x) (y := y) (fun h => hcopy a ha h) happ hhead
      have hr : run s (a :: t) = run (step s a) t := rfl
      rw [wc_cons, wc_cons, hr]
      omega

/-- **The copy-pair cascade, in the form used below.**  In a shortest solving plan whose goal
fixes `x` and `y` to different values, where `y` is written only by copying `x`, and where the
initial state agrees at `x` and `y`:

    (number of writes of y) + 1 <= (number of writes of x). -/
theorem cascade {x y : Fin n} (hxy : x ≠ y) {T : Task (Fin n)}
    (hcopy : ∀ a ∈ T.acts, a.eff.var = y → a.pre = (⟨x, a.eff.val⟩ : Lit (Fin n)))
    (hinit : T.init x = T.init y)
    {bx byv : Bool} (hgx : (⟨x, bx⟩ : Lit (Fin n)) ∈ T.goal)
    (hgy : (⟨y, byv⟩ : Lit (Fin n)) ∈ T.goal) (hb : bx ≠ byv)
    {π : List (Action (Fin n))} (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) :
    wc y π + 1 ≤ wc x π := by
  have hvalid : T.Valid T.init π := hπ.1
  have heff := Bounds.shortest_plan_no_noop T hπ hlen
  have h := cascade_aux hxy hcopy T.init π hvalid heff
  rw [dj_of_eq T.init hinit] at h
  have hx_val : (run T.init π) x = bx := hπ.2 _ hgx
  have hy_val : (run T.init π) y = byv := hπ.2 _ hgy
  have hfin : dj (run T.init π) x y = 1 := dj_of_ne _ (by rw [hx_val, hy_val]; exact hb)
  rw [hfin] at h
  omega

end M7
end Strips11

/-
  A FULLY CYCLIC FAMILY WITH AN EXACT ALL-`n` LAW: `minLen = n(n-1)/2`.
  (swarm smw53onkt, member m7; direction d1 -- calibration of the `n^2/2` constant.)

  The task `ringT L` has `n = L + 1` variables `0, 1, ..., L` and exactly `2(L+1)` actions: for
  every variable `i` and every value `v` there is ONE action writing `i` with value `v`:

  * `i >= 1`:  `i-1 = v  ->  i := v`   (copy from the predecessor: `i` is written ONLY by
                                        copying `i-1`);
  * `i = 0`:   `L = 0 -> 0 := 1`       (the gate: a NEGATING wrap copy, the engine of the family)
               `L = 0 -> 0 := 0`       (the plain wrap copy).

  The goal fixes EVERY variable: `i = alt (L - i)` where `alt 0 = 0`, `alt (k+1) = !alt k`, i.e.
  the alternating string ending in `0` at the last variable.  Initial state `0^n`.

  Every variable lies on a nontrivial cycle of the read->write digraph `D` (`i -> i+1`, `L -> 0`),
  so `n_A = 0`: this is a FULLY CYCLIC family, the regime every recorded extremal task lives in.

  THEOREMS
  * `ringT_minLen` : `2 * minLen (ringT L) = L * (L+1)` for ALL `L`, i.e. `minLen = n(n-1)/2`.
  * `ringT_lower`  : the lower bound, by the copy-pair cascade (`M7.cascade`) along the chain
                     `L <- L-1 <- ... <- 0`: variable `i` is written at least `L - i` times.
  * `ringT_upper`  : the upper bound, by the explicit plan `fullPlan L L` (the wave sweep).

  Axioms: propext, Classical.choice, Quot.sound (no `sorry`, no `native_decide`).
-/

namespace Strips11
namespace M7Ring

open Strips11.M7

theorem sum_wc {n : ℕ} (π : List (Action (Fin n))) :
    (∑ v : Fin n, wc v π) = π.length := by
  induction π with
  | nil => simp
  | cons a t ih =>
      have h1 : (∑ v : Fin n, (if a.eff.var = v then 1 else 0)) = 1 := by
        rw [Finset.sum_eq_single a.eff.var]
        · simp
        · intro b _ hb
          exact if_neg (fun h => hb h.symm)
        · intro h
          exact absurd (Finset.mem_univ _) h
      calc (∑ v : Fin n, wc v (a :: t))
          = ∑ v : Fin n, ((if a.eff.var = v then 1 else 0) + wc v t) :=
            Finset.sum_congr rfl (fun v _ => wc_cons v a t)
        _ = (∑ v : Fin n, (if a.eff.var = v then 1 else 0)) + (∑ v : Fin n, wc v t) :=
            Finset.sum_add_distrib
        _ = 1 + t.length := by rw [h1, ih]
        _ = (a :: t).length := by rw [List.length_cons]; omega


/-- `2 * (0 + 1 + ... + L) = L(L+1)`. -/
theorem two_mul_sum_sub : ∀ (L : ℕ),
    2 * (Finset.sum (Finset.range (L+1)) (fun i => L - i)) = L * (L+1)
  | 0 => rfl
  | L + 1 => by
      have ih := two_mul_sum_sub L
      rw [Finset.sum_range_succ']
      have h1 : ∀ x ∈ Finset.range (L+1), ((L+1) - (x+1)) = (L - x) := by
        intro x hx
        have := Finset.mem_range.mp hx
        omega
      rw [Finset.sum_congr rfl h1]
      calc 2 * (Finset.sum (Finset.range (L+1)) (fun x => L - x) + (L + 1 - 0))
          = 2 * (L + 1) + 2 * Finset.sum (Finset.range (L+1)) (fun x => L - x) := by omega
        _ = 2 * (L + 1) + L * (L + 1) := by rw [ih]
        _ = (L + 1) * (L + 1 + 1) := by ring

/-! ### The family -/

variable (L : ℕ)

/-- Alternating value at distance `k` from the end. -/
def alt : ℕ → Bool
  | 0 => false
  | k + 1 => !alt k

@[simp] theorem alt_zero : alt 0 = false := rfl

theorem alt_succ (k : ℕ) : alt (k + 1) = !alt k := rfl

theorem bnot_ne_self (b : Bool) : (!b) ≠ b := by
  cases b <;> simp

theorem alt_ne (k : ℕ) : alt (k + 1) ≠ alt k := by
  rw [alt_succ]
  exact bnot_ne_self _

/-- The variable with index `i`. -/
def cV (i : ℕ) (h : i ≤ L) : Fin (L+1) := ⟨i, Nat.lt_succ_of_le h⟩

@[simp] theorem cV_val (i : ℕ) (h : i ≤ L) : (cV L i h).val = i := rfl

theorem cV_eq {i : ℕ} (h1 : i ≤ L) (h2 : i ≤ L) : cV L i h1 = cV L i h2 := rfl

/-- The last variable. -/
def lastV : Fin (L+1) := ⟨L, Nat.lt_succ_self L⟩

@[simp] theorem lastV_val : (lastV L).val = L := rfl

/-- The value the goal demands at variable `j`. -/
def tgt (j : Fin (L+1)) : Bool := alt (L - j.val)

@[simp] theorem tgt_last : tgt L (lastV L) = false := by
  simp [tgt, lastV]

/-! ### The actions -/

/-- The gate: `L = 0 -> 0 := 1`. -/
def gateOne : Action (Fin (L+1)) :=
  ⟨⟨lastV L, false⟩, ⟨⟨0, Nat.succ_pos L⟩, true⟩⟩

/-- The plain wrap copy: `L = 0 -> 0 := 0`. -/
def gateZero : Action (Fin (L+1)) :=
  ⟨⟨lastV L, false⟩, ⟨⟨0, Nat.succ_pos L⟩, false⟩⟩

/-- The action that writes variable `i` with value `v`. -/
def writeFrom (v : Bool) (i : Fin (L+1)) : Action (Fin (L+1)) :=
  if i.val = 0 then (if v then gateOne L else gateZero L)
  else ⟨⟨⟨i.val - 1, by omega⟩, v⟩, ⟨i, v⟩⟩

/-- The action set: for every variable and every value, the action that writes it. -/
def acts : Finset (Action (Fin (L+1))) :=
  ((Finset.univ : Finset (Fin (L+1))).image (fun i => writeFrom L true i)) ∪
  ((Finset.univ : Finset (Fin (L+1))).image (fun i => writeFrom L false i))

/-- **The family.**  A closed copy ring of `L+1` variables with a gated source, and the
alternating goal fixed on every variable. -/
def ringT : Task (Fin (L+1)) where
  init := fun _ => false
  goal := (Finset.univ : Finset (Fin (L+1))).image (fun j => (⟨j, tgt L j⟩ : Lit (Fin (L+1))))
  acts := acts L

theorem writeFrom_mem (v : Bool) (i : Fin (L+1)) : writeFrom L v i ∈ (ringT L).acts := by
  cases v
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- The goal fixes every variable. -/
theorem mem_goal_iff (j : Fin (L+1)) (b : Bool) :
    (⟨j, b⟩ : Lit (Fin (L+1))) ∈ (ringT L).goal ↔ tgt L j = b := by
  constructor
  · intro h
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp h
    have h1 : j' = j := congrArg Lit.var hj'
    have h2 : tgt L j' = b := congrArg Lit.val hj'
    rw [h1] at h2
    exact h2
  · intro h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [h]⟩

/-- The shape of a write at a positive index. -/
theorem writeFrom_pos {v : Bool} {i : Fin (L+1)} (h : i.val ≠ 0) :
    writeFrom L v i = ⟨⟨⟨i.val - 1, by omega⟩, v⟩, ⟨i, v⟩⟩ := by
  simp only [writeFrom, h, if_false]

/-- The shape of a write at index `0`. -/
theorem writeFrom_zero {v : Bool} {i : Fin (L+1)} (h : i.val = 0) :
    writeFrom L v i = (if v then gateOne L else gateZero L) := by
  simp only [writeFrom, h, if_true]

/-- **Every action writing variable `m` copies variable `m-1`** (for `m >= 1`). -/
theorem copy_of_mem {a : Action (Fin (L+1))} (ha : a ∈ (ringT L).acts)
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L) (heff : a.eff.var = (⟨m, by omega⟩ : Fin (L+1))) :
    a.pre = (⟨⟨m - 1, by omega⟩, a.eff.val⟩ : Lit (Fin (L+1))) := by
  have key : ∀ (v : Bool) (i : Fin (L+1)), writeFrom L v i = a →
      a.eff.var = (⟨m, by omega⟩ : Fin (L+1)) →
      a.pre = (⟨⟨m - 1, by omega⟩, a.eff.val⟩ : Lit (Fin (L+1))) := by
    intro v i hia h
    subst hia
    have hpos : i.val ≠ 0 := by
      intro h0
      rw [writeFrom_zero L h0] at h
      cases v with
      | true =>
          rw [if_pos rfl] at h
          simp only [gateOne] at h
          have hh := congrArg Fin.val h
          simp only at hh
          omega
      | false =>
          rw [if_neg (by simp)] at h
          simp only [gateZero] at h
          have hh := congrArg Fin.val h
          simp only at hh
          omega
    rw [writeFrom_pos L hpos] at h
    have hiv : i.val - 1 = m - 1 := by
      have := congrArg Fin.val h
      simp at this
      omega
    rw [writeFrom_pos L hpos]
    have e1 : (⟨i.val - 1, by omega⟩ : Fin (L+1)) = ⟨m - 1, by omega⟩ := Fin.ext (by simp [hiv])
    rw [e1]
  obtain h1 | h1 := Finset.mem_union.mp ha
  · obtain ⟨i, -, hia⟩ := Finset.mem_image.mp h1
    exact key true i hia heff
  · obtain ⟨i, -, hia⟩ := Finset.mem_image.mp h1
    exact key false i hia heff

/-! ### The explicit plan: the wave sweep -/

theorem writeFrom_zero' (v : Bool) :
    writeFrom L v (⟨0, Nat.succ_pos L⟩) = (if v then gateOne L else gateZero L) :=
  writeFrom_zero L rfl

theorem writeFrom_succ (v : Bool) (k : ℕ) (hk : k + 1 ≤ L) :
    writeFrom L v (⟨k+1, Nat.lt_succ_of_le hk⟩) =
      ⟨⟨⟨k, by omega⟩, v⟩, ⟨⟨k+1, Nat.lt_succ_of_le hk⟩, v⟩⟩ := by
  apply writeFrom_pos
  simp

theorem gateOne_eff : (gateOne L).eff.var = (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) := rfl

theorem gateZero_eff : (gateZero L).eff.var = (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) := rfl

theorem gateOne_pre : (gateOne L).pre = (⟨lastV L, false⟩ : Lit (Fin (L+1))) := rfl

theorem gateZero_pre : (gateZero L).pre = (⟨lastV L, false⟩ : Lit (Fin (L+1))) := rfl

theorem gateOne_val : (gateOne L).eff.val = true := rfl

theorem gateZero_val : (gateZero L).eff.val = false := rfl

/-- Write variables `0, 1, ..., m-1`, in this order, all with the value `v`. -/
def wave (v : Bool) : (m : ℕ) → m ≤ L → List (Action (Fin (L+1)))
  | 0, _ => []
  | m + 1, hm => wave v m (by omega) ++ [writeFrom L v ⟨m, by omega⟩]

theorem wave_len (v : Bool) : ∀ (m : ℕ) (hm : m ≤ L), (wave L v m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
      show (wave L v m (by omega) ++ [writeFrom L v ⟨m, by omega⟩]).length = m + 1
      rw [List.length_append, wave_len v m (by omega)]
      simp

/-- **The wave is valid and has a closed form.** -/
theorem wave_run (v : Bool) :
    ∀ (m : ℕ) (hm : m ≤ L) (s : State (Fin (L+1))), s (lastV L) = false →
      (ringT L).Valid s (wave L v m hm) ∧
        ∀ j : Fin (L+1), run s (wave L v m hm) j = if j.val < m then v else s j
  | 0, hm, s, hs => by
      refine ⟨trivial, fun j => ?_⟩
      show s j = if j.val < 0 then v else s j
      simp
  | m + 1, hm, s, hs => by
      obtain ⟨hv, hr⟩ := wave_run v m (by omega) s hs
      set s' := run s (wave L v m (by omega)) with hs'
      have hr' : ∀ j : Fin (L+1), s' j = if j.val < m then v else s j := by
        intro j; rw [hs']; exact hr j
      have hlast : s' (lastV L) = false := by
        rw [hr', lastV_val, if_neg (by omega)]
        exact hs
      -- the precondition of the last action
      have hpre : s'.Sat (writeFrom L v ⟨m, by omega⟩).pre := by
        cases m with
        | zero =>
            rw [writeFrom_zero' L v]
            cases v with
            | true => exact hlast
            | false => exact hlast
        | succ k =>
            rw [writeFrom_succ L v k (by omega)]
            show s' ⟨k, Nat.lt_succ_of_le (by omega)⟩ = v
            rw [hr' ⟨k, Nat.lt_succ_of_le (by omega)⟩, if_pos (by simp)]
      -- the resulting state
      have hstep : ∀ j : Fin (L+1),
          step s' (writeFrom L v ⟨m, by omega⟩) j = if j.val < m + 1 then v else s j := by
        intro j
        cases m with
        | zero =>
            rw [writeFrom_zero' L v]
            cases v with
            | true =>
                rw [if_pos rfl]
                show (if j = (gateOne L).eff.var then (gateOne L).eff.val else s' j) = _
                rw [gateOne_eff, gateOne_val]
                by_cases hj : j = (⟨0, Nat.succ_pos L⟩ : Fin (L+1))
                · rw [if_pos hj, if_pos (by rw [hj]; simp)]
                · rw [if_neg hj, if_neg (by
                    intro hc
                    exact hj (Fin.ext (by simpa using hc))), hr' j, if_neg (by omega)]
            | false =>
                rw [if_neg (by simp)]
                show (if j = (gateZero L).eff.var then (gateZero L).eff.val else s' j) = _
                rw [gateZero_eff, gateZero_val]
                by_cases hj : j = (⟨0, Nat.succ_pos L⟩ : Fin (L+1))
                · rw [if_pos hj, if_pos (by rw [hj]; simp)]
                · rw [if_neg hj, if_neg (by
                    intro hc
                    exact hj (Fin.ext (by simpa using hc))), hr' j, if_neg (by omega)]
        | succ k =>
            rw [writeFrom_succ L v k (by omega)]
            show (if j = (⟨k+1, by omega⟩ : Fin (L+1)) then v else s' j) = _
            by_cases hj : j = (⟨k+1, by omega⟩ : Fin (L+1))
            · rw [if_pos hj, if_pos (by rw [hj]; simp)]
            · rw [if_neg hj]
              rw [hr' j]
              by_cases h2 : j.val < k + 1
              · rw [if_pos h2, if_pos (by omega)]
              · rw [if_neg h2, if_neg (by
                  intro h3
                  exact hj (Fin.ext (by simp at h3 ⊢; omega)))]
      refine ⟨?_, ?_⟩
      · show (ringT L).Valid s (wave L v m (by omega) ++ [writeFrom L v ⟨m, by omega⟩])
        rw [Strips11.Bounds.valid_append]
        exact ⟨hv, ⟨writeFrom_mem L v ⟨m, by omega⟩, hpre, trivial⟩⟩
      · intro j
        show run s (wave L v m (by omega) ++ [writeFrom L v ⟨m, by omega⟩]) j = _
        rw [Strips11.Bounds.run_append]
        exact hstep j

/-! ### The value written by each wave -/

/-- The value written by the wave at level `m`. -/
def wv (m : ℕ) : Bool := alt (L - m + 1)

theorem wv_eq_tgt (m : ℕ) (hm : m + 1 ≤ L) :
    wv L (m+1) = tgt L (cV L m (by omega)) := by
  simp only [wv, tgt, cV_val]
  congr 1
  omega

/-- The state in which variables `0..m-1` all hold `b` and the rest hold their goal values. -/
def stt (m : ℕ) (b : Bool) : State (Fin (L+1)) := fun j => if j.val < m then b else tgt L j

theorem stt_zero (b : Bool) : stt L 0 b = tgt L := by
  funext j; simp [stt]

/-- The whole plan: waves at levels `m, m-1, ..., 1`. -/
def fullPlan : (m : ℕ) → m ≤ L → List (Action (Fin (L+1)))
  | 0, _ => []
  | m + 1, hm => wave L (wv L (m+1)) (m+1) (by omega) ++ fullPlan m (by omega)

/-- **The plan is valid and reaches the goal state exactly.** -/
theorem fullPlan_run :
    ∀ (m : ℕ) (hm : m ≤ L),
      (ringT L).Valid (stt L m (tgt L (cV L m (by omega)))) (fullPlan L m hm) ∧
        ∀ j : Fin (L+1), run (stt L m (tgt L (cV L m (by omega)))) (fullPlan L m hm) j = tgt L j
  | 0, hm => by
      have h : stt L 0 (tgt L (cV L 0 (by omega))) = tgt L := stt_zero L _
      refine ⟨trivial, fun j => ?_⟩
      show stt L 0 (tgt L (cV L 0 (by omega))) j = tgt L j
      rw [h]
  | m + 1, hm => by
      set s := stt L (m+1) (tgt L (cV L (m+1) (by omega))) with hsdef
      have hlast : s (lastV L) = false := by
        rw [hsdef]
        simp only [stt]
        rw [if_neg (show ¬ (lastV L).val < m + 1 by simp only [lastV_val]; omega), tgt_last]
      obtain ⟨hv, hr⟩ := wave_run L (wv L (m+1)) (m+1) hm s hlast
      have hstate : ∀ j : Fin (L+1), run s (wave L (wv L (m+1)) (m+1) hm) j
          = stt L m (tgt L (cV L m (by omega))) j := by
        intro j
        rw [hr j]
        simp only [stt]
        by_cases h1 : j.val < m
        · rw [if_pos (show j.val < m + 1 by omega), if_pos h1]
          exact wv_eq_tgt L m (by omega)
        · by_cases h2 : j.val = m
          · rw [if_pos (show j.val < m + 1 by omega), if_neg (show ¬ (j.val < m) by omega)]
            rw [show j = cV L m (by omega) from Fin.ext (by simp [cV_val]; omega)]
            exact wv_eq_tgt L m (by omega)
          · rw [if_neg (show ¬ (j.val < m + 1) by omega), if_neg h1]
            rw [hsdef]
            simp only [stt]
            rw [if_neg (show ¬ (j.val < m + 1) by omega)]
      obtain ⟨hv2, hr2⟩ := fullPlan_run m (by omega)
      refine ⟨?_, ?_⟩
      · show (ringT L).Valid s
          (wave L (wv L (m+1)) (m+1) hm ++ fullPlan L m (by omega))
        rw [Strips11.Bounds.valid_append]
        exact ⟨hv, by
          have hs2 : run s (wave L (wv L (m+1)) (m+1) hm) = stt L m (tgt L (cV L m (by omega))) :=
            funext hstate
          rw [hs2]; exact hv2⟩
      · intro j
        show run s (wave L (wv L (m+1)) (m+1) hm ++ fullPlan L m (by omega)) j = tgt L j
        rw [Strips11.Bounds.run_append]
        have hs2 : run s (wave L (wv L (m+1)) (m+1) hm) = stt L m (tgt L (cV L m (by omega))) :=
          funext hstate
        rw [hs2]
        exact hr2 j

theorem fullPlan_len_two :
    ∀ (m : ℕ) (hm : m ≤ L), 2 * (fullPlan L m hm).length = m * (m + 1)
  | 0, _ => rfl
  | m + 1, hm => by
      have ih := fullPlan_len_two m (by omega)
      show 2 * (wave L (wv L (m+1)) (m+1) hm ++ fullPlan L m (by omega)).length
        = (m+1) * (m+1+1)
      rw [List.length_append, wave_len]
      calc 2 * (m + 1 + (fullPlan L m (by omega)).length)
          = 2 * (m + 1) + 2 * (fullPlan L m (by omega)).length := by ring
        _ = 2 * (m + 1) + m * (m + 1) := by rw [ih]
        _ = (m + 1) * (m + 1 + 1) := by ring

/-! ### The task is solved by the plan -/

theorem init_eq_stt_last : (ringT L).init = stt L L (tgt L (cV L L le_rfl)) := by
  funext j
  have h1 : (ringT L).init j = false := rfl
  rw [h1]
  simp only [stt]
  by_cases h : j.val < L
  · rw [if_pos h]
    exact (tgt_last L).symm
  · rw [if_neg h]
    have hj : j.val = L := by have := j.isLt; omega
    simp [tgt, hj]

theorem ringT_solves : (ringT L).Solves (fullPlan L L le_rfl) := by
  obtain ⟨hv, hr⟩ := fullPlan_run L L le_rfl
  refine ⟨?_, ?_⟩
  · rw [init_eq_stt_last]
    exact hv
  · intro l hl
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hl
    rw [← hj]
    show run (ringT L).init (fullPlan L L le_rfl) j = tgt L j
    rw [init_eq_stt_last]
    exact hr j

/-! ### The lower bound -/

theorem lower_core (π : List (Action (Fin (L+1)))) (hπ : (ringT L).Solves π)
    (hlen : π.length = Witness.minLen (ringT L)) :
    ∀ (k : ℕ) (hk : k ≤ L), k ≤ wc (⟨L - k, by omega⟩ : Fin (L+1)) π
  | 0, hk => Nat.zero_le _
  | k + 1, hk => by
      have ih : k ≤ wc (⟨L - k, by omega⟩ : Fin (L+1)) π := lower_core π hπ hlen k (by omega)
      have e1 : tgt L (⟨L - (k+1), by omega⟩ : Fin (L+1)) = alt (k+1) := by
        simp only [tgt]
        congr 1
        omega
      have e2 : tgt L (⟨L - k, by omega⟩ : Fin (L+1)) = alt k := by
        simp only [tgt]
        congr 1
        omega
      have hc := cascade (T := ringT L)
        (x := (⟨L - (k+1), by omega⟩ : Fin (L+1))) (y := (⟨L - k, by omega⟩ : Fin (L+1)))
        (by
          intro h
          have h2 := congrArg Fin.val h
          simp only at h2
          omega)
        (by
          intro a ha heff
          have heff' : a.eff.var = (⟨L - k, by omega⟩ : Fin (L+1)) := heff
          have h2 := copy_of_mem L ha (m := L - k) (by omega) (by omega) heff'
          rw [h2]
          have e3 : (⟨L - k - 1, by omega⟩ : Fin (L+1)) = ⟨L - (k+1), by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [e3])
        (by rfl)
        (mem_goal_iff L _ _ |>.mpr rfl)
        (mem_goal_iff L _ _ |>.mpr rfl)
        (by rw [e1, e2]; exact alt_ne k)
        hπ hlen
      omega

/-- **The lower half**: `L(L+1) <= 2 minLen`. -/
theorem ringT_lower : L * (L+1) ≤ 2 * Witness.minLen (ringT L) := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec (T := ringT L) ⟨_, ringT_solves L⟩
  have hchain := lower_core L π hπ hlen
  have hsum : (∑ i : Fin (L+1), (L - i.val)) ≤ ∑ i : Fin (L+1), wc i π := by
    apply Finset.sum_le_sum
    intro i _
    have hk : L - i.val ≤ L := by omega
    have h := hchain (L - i.val) hk
    have hc : (⟨L - (L - i.val), by omega⟩ : Fin (L+1)) = i := Fin.ext (by simp; omega)
    rwa [hc] at h
  rw [sum_wc, hlen] at hsum
  have harith : 2 * (∑ i : Fin (L+1), (L - i.val)) = L * (L+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => L - i) (L+1)]
    exact two_mul_sum_sub L
  omega

/-- **The upper half**: `2 minLen <= L(L+1)`. -/
theorem ringT_upper : 2 * Witness.minLen (ringT L) ≤ L * (L+1) := by
  have h := Witness.minLen_le (ringT_solves L)
  have hlen := fullPlan_len_two L L le_rfl
  calc 2 * Witness.minLen (ringT L) ≤ 2 * (fullPlan L L le_rfl).length := by omega
    _ = L * (L + 1) := hlen

/-- **THE ALL-`n` LAW.**  The fully cyclic family `ringT L` on `n = L+1` variables has
`2 * minLen = L(L+1)`, i.e. `minLen = n(n-1)/2`. -/
theorem ringT_minLen : 2 * Witness.minLen (ringT L) = L * (L+1) :=
  le_antisymm (ringT_upper L) (ringT_lower L)

end M7Ring
end Strips11

/-! ### Sanity checks -/

/-- The family at `L = 5` (`n = 6`) has 12 actions: one per (variable, value) pair. -/
example : (Strips11.M7Ring.ringT 5).acts.card = 12 := by decide

/-- The explicit plan at `L = 5` has the predicted length `L(L+1)/2 = 15`. -/
example : (Strips11.M7Ring.fullPlan 5 5 (by omega)).length = 15 := by decide

#print axioms Strips11.M7Ring.ringT_minLen
#print axioms Strips11.M7Ring.ringT_lower
#print axioms Strips11.M7Ring.ringT_upper
#print axioms Strips11.M7Ring.ringT_solves
#print axioms Strips11.M7.cascade
