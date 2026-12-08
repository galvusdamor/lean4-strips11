/-
  THE CLOSED-TRACK RING: a fully cyclic family whose shortest plans are quadratic, for EVERY `n`
  (swarm smw53onkt, member m11; addendum 162).

  `ringT L` (`n = 5 + L`): the engine's 5-variable 12-action hub plus `L` track slots CLOSED into a
  cycle (`i -> i+1 mod L`, copying, both signs) plus the two emitters hub -> slot 1; `init = 0^n`;
  goal = hub all true + the alternating track.

      ring_plan_length_ge :  EVERY solving plan has length >= (L-1)L/2 + 15,  i.e.  n^2 - 11n + 60 <= 2|pi|
      ring_minLen_ge      :  solvable  ==>  n^2 - 11n + 60 <= 2 * minLen
      ring_no_linear_bound:  for every C there is an L such that EVERY solving plan is longer than C(L+5)
      every_var_on_cycle  :  every variable is on a read->write cycle,  so n_A = 0
      ring4_minLen        :  n = 9 is solvable with minLen exactly 21 = (81-99+60)/2
      plen_eq_minLen      :  the family's `plen` coincides with `Witness.minLen`

  So the lower bound is a THEOREM for all n (not a BFS measurement, which is what addendum 154 could
  only offer), and it is attained at n = 9.  The assistant's own BFS gives 21, 25, 30, 36, 43, 51, 60,
  70, 81, 93 at L = 4..13, i.e. `15 + L(L-1)/2` for every L -- **no parity split** (a parity claim in
  the member's data notes is wrong; the theorem has none).

  CONSEQUENCE (this is what closes the route): an entirely cyclic family has a quadratic shortest plan,
  so no bound of the form `L <= tri(n_A) + g(n_C)` with `g` linear can hold -- in particular "the cyclic
  half is O(n)" is false.  The mechanism is a refilled cyclic core traversed Theta(n) times.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.QuadFamily

namespace Strips11
namespace M11Ring

open Finset
open Classical

/-! ## 1. Variables, actions, task -/

/-- The variables: 5 hub variables `Sum.inl` and `L` track variables `Sum.inr`. -/
abbrev V (L : ℕ) : Type := Fin 5 ⊕ Fin L

/-- A hub literal. -/
def hb {L : ℕ} (i : Fin 5) (b : Bool) : Lit (V L) := ⟨Sum.inl i, b⟩

/-- A track literal. -/
def tb {L : ℕ} (i : Fin L) (b : Bool) : Lit (V L) := ⟨Sum.inr i, b⟩

/-- A hub action: one hub precondition, one hub effect. -/
structure HA where
  pi : Fin 5
  pv : Bool
  ei : Fin 5
  ev : Bool
  deriving DecidableEq, Repr, Fintype

/-- The hub action as an action of the task. -/
def hAct {L : ℕ} (p : HA) : Action (V L) := ⟨hb p.pi p.pv, hb p.ei p.ev⟩

/-- The 12 hub actions (the engine's hub automaton). -/
def hubSet : Finset HA :=
  {⟨2, true, 0, false⟩, ⟨1, true, 4, true⟩, ⟨4, true, 2, false⟩, ⟨3, true, 4, false⟩,
   ⟨4, true, 1, true⟩, ⟨0, false, 4, false⟩, ⟨4, false, 1, false⟩, ⟨2, false, 4, true⟩,
   ⟨4, false, 2, true⟩, ⟨2, true, 3, true⟩, ⟨1, false, 0, true⟩, ⟨1, false, 3, false⟩}

/-- The hub actions of the task. -/
def hubActs {L : ℕ} : Finset (Action (V L)) := hubSet.image hAct

/-- The positive emitter: hub `0` true writes track slot `0` true. -/
def emitP {L : ℕ} (hL : 0 < L) : Action (V L) := ⟨hb 0 true, tb ⟨0, hL⟩ true⟩

/-- The negative emitter: hub `3` false writes track slot `0` false. -/
def emitM {L : ℕ} (hL : 0 < L) : Action (V L) := ⟨hb 3 false, tb ⟨0, hL⟩ false⟩

/-- The successor slot (the lane is CLOSED: `L-1 -> 0`). -/
def nxt {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩

/-- The cyclic copies: slot `i` is copied into slot `i+1` (mod `L`), both signs. -/
def copyActs {L : ℕ} (hL : 0 < L) : Finset (Action (V L)) :=
  (univ : Finset (Fin L × Bool)).image
    (fun p => (⟨tb p.1 p.2, tb (nxt hL p.1) p.2⟩ : Action (V L)))

/-- The action set of the closed ring. -/
def ringActs {L : ℕ} (hL : 0 < L) : Finset (Action (V L)) :=
  hubActs ∪ ({emitP hL, emitM hL} : Finset (Action (V L))) ∪ copyActs hL

/-- The alternating pattern the track has to reach. -/
def altT : ℕ → Bool
  | 0 => true
  | k + 1 => !altT k

/-- The goal: every hub variable true, the track alternating. -/
def ringGoal {L : ℕ} : Finset (Lit (V L)) :=
  ((univ : Finset (Fin 5)).image (fun i => hb i true))
    ∪ ((univ : Finset (Fin L)).image (fun i => tb i (altT i.val)))

/-- The start state: everything false. -/
def ringInit {L : ℕ} : State (V L) := fun _ => false

/-- The closed-ring task. -/
def ringT {L : ℕ} (hL : 0 < L) : Task (V L) :=
  ⟨ringInit, ringGoal, ringActs hL⟩

/-! ## 2. The generic shortest plan length (the tree's `minLen` is the `Fin n` case) -/

/-- The shortest plan length of a task on any variable type, or `0` if it is unsolvable. -/
noncomputable def plen {W : Type} [DecidableEq W] (T : Task W) : ℕ :=
  if h : ∃ m : ℕ, ∃ π : List (Action W), T.Solves π ∧ π.length = m then Nat.find h else 0

theorem plen_le {W : Type} [DecidableEq W] {T : Task W} {π : List (Action W)} (h : T.Solves π) :
    plen T ≤ π.length := by
  have h' : ∃ m : ℕ, ∃ π : List (Action W), T.Solves π ∧ π.length = m := ⟨_, π, h, rfl⟩
  have hdef : plen T = Nat.find h' := by simp only [plen, dif_pos h']
  rw [hdef]
  exact Nat.find_min' h' ⟨π, h, rfl⟩

theorem plen_spec {W : Type} [DecidableEq W] {T : Task W} (h : T.Solvable) :
    ∃ π : List (Action W), T.Solves π ∧ π.length = plen T := by
  obtain ⟨π, hπ⟩ := h
  have h' : ∃ m : ℕ, ∃ π : List (Action W), T.Solves π ∧ π.length = m := ⟨_, π, hπ, rfl⟩
  have hdef : plen T = Nat.find h' := by simp only [plen, dif_pos h']
  rw [hdef]
  obtain ⟨π', hπ', hlen⟩ := Nat.find_spec h'
  exact ⟨π', hπ', hlen⟩

/-- The bridge to the project's currency: on `Fin n` tasks `plen` *is* `Witness.minLen`. -/
theorem plen_eq_minLen {n : ℕ} (T : Task (Fin n)) : plen T = Witness.minLen T := by
  simp only [plen, Witness.minLen]

/-! ## 3. The track and the run-boundary potential -/

/-- The track of a state. -/
def trk {L : ℕ} (s : State (V L)) : State (Fin L) := fun i => s (Sum.inr i)

/-- The hub of a state. -/
def hubOf {L : ℕ} (s : State (V L)) : Fin 5 → Bool := fun i => s (Sum.inl i)

theorem trk_init {L : ℕ} : trk (ringInit (L := L)) = (fun _ => false) := rfl

theorem trk_set_inr {L : ℕ} (s : State (V L)) (j : Fin L) (b : Bool) :
    trk (s.set (tb j b)) = (trk s).set (⟨j, b⟩ : Lit (Fin L)) := by
  funext i
  simp only [trk, State.set, tb, Sum.inr.injEq]

theorem trk_set_inl {L : ℕ} (s : State (V L)) (i : Fin 5) (b : Bool) :
    trk (s.set (hb i b)) = trk s := by
  funext k
  simp only [trk, State.set, hb]
  have : ¬ ((Sum.inr k : V L) = Sum.inl i) := by simp
  simp [this]

theorem altT_ne (k : ℕ) : altT (k + 1) ≠ altT k := by
  rw [altT]
  cases altT k <;> simp

theorem two_dvd_mul_pred (L : ℕ) : 2 ∣ L * (L - 1) := by
  rcases Nat.even_or_odd L with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (L - 1), by rw [hk]; ring⟩
  · have h1 : L - 1 = 2 * k := by omega
    exact ⟨L * k, by rw [h1]; ring⟩

/-- A state whose track is alternating has potential exactly `L(L-1)/2`. -/
theorem phi_goal {L : ℕ} (t : State (Fin L)) (ht : ∀ i : Fin L, t i = altT i.val) :
    2 * Quad.phi t = L * (L - 1) := by
  have hb : ∀ i : Fin L, Quad.bterm t i = i.val := by
    intro i
    rw [Quad.bterm]
    by_cases h0 : (i : ℕ) = 0
    · rw [if_pos h0, h0]
    · rw [if_neg h0]
      have hne : t i ≠ t (Quad.pv i) := by
        rw [ht i, ht (Quad.pv i), Quad.pv_val]
        obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨i.val - 1, by omega⟩
        rw [hk]
        have hk1 : k + 1 - 1 = k := by omega
        rw [hk1]
        exact altT_ne k
      rw [if_neg hne]
  rw [Quad.phi, Finset.sum_congr rfl (fun i (_ : i ∈ univ) => hb i),
    Fin.sum_univ_eq_sum_range (fun i => i) L, Finset.sum_range_id]
  exact Nat.mul_div_cancel' (two_dvd_mul_pred L)

/-- Which steps touch the hub (their effect is a hub literal). -/
def hubA {L : ℕ} (a : Action (V L)) : Bool :=
  match a.eff.var with
  | Sum.inl _ => true
  | Sum.inr _ => false

theorem hubA_iff {L : ℕ} (a : Action (V L)) :
    hubA a = true ↔ ∃ i : Fin 5, a.eff.var = Sum.inl i := by
  rcases hv : a.eff.var with i | j <;> simp [hubA, hv]

/-- A hub step does not move the track. -/
theorem trk_step_of_hubA {L : ℕ} (s : State (V L)) (a : Action (V L)) (h : hubA a = true) :
    trk (step s a) = trk s := by
  funext k
  obtain ⟨i, hi⟩ := hubA_iff a |>.mp h
  have hne : a.eff.var ≠ Sum.inr k := by rw [hi]; simp
  simp only [trk, step, State.set]
  have h1 : ¬ ((Sum.inr k : V L) = a.eff.var) := fun hh => hne hh.symm
  simp [h1]

/-- **One step raises the potential by at most one**, and a hub step does not raise it at all. -/
theorem step_le {L : ℕ} (hL : 0 < L) (s : State (V L)) (a : Action (V L))
    (ha : a ∈ ringActs hL) (hs : s.Sat a.pre) :
    Quad.phi (trk (step s a)) ≤ Quad.phi (trk s) + 1 := by
  rcases Finset.mem_union.mp ha with hab | hc
  · rcases Finset.mem_union.mp hab with hhub | hemit
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hhub
      rw [trk_step_of_hubA s (hAct p) (by simp [hubA, hAct, hb])]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hemit
      rcases hemit with rfl | rfl
      · rw [step, emitP, trk_set_inr]
        have := Quad.phi_set_zero_le (trk s) true hL
        simpa [hubA, emitP, hb, tb] using this
      · rw [step, emitM, trk_set_inr]
        have := Quad.phi_set_zero_le (trk s) false hL
        simpa [hubA, emitM, hb, tb] using this
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hc
    set i : Fin L := p.1 with hi
    set b : Bool := p.2 with hbdef
    have hg : trk s i = b := hs
    rw [step, trk_set_inr]
    by_cases hcase : i.val + 1 < L
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hcase
      have hjval : (nxt hL i).val = i.val + 1 := by simp [nxt, hmod]
      have hpos : 0 < (nxt hL i).val := by omega
      have hpv : Quad.pv (nxt hL i) = i := by
        apply Fin.ext
        rw [Quad.pv_val, hjval]
        omega
      have hbeq : b = trk s (Quad.pv (nxt hL i)) := by
        rw [hpv]
        exact hg.symm
      rw [hbeq]
      exact Quad.phi_copy_le (trk s) (nxt hL i) hpos
    · have hL1 : i.val + 1 = L := by have := i.isLt; omega
      have hj0 : (nxt hL i).val = 0 := by simp [nxt, hL1]
      have hj : nxt hL i = ⟨0, hL⟩ := Fin.ext hj0
      rw [hj]
      exact Quad.phi_set_zero_le (trk s) b hL

theorem filter_len_add {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length
  | [] => rfl
  | a :: t => by
      have ih := filter_len_add p t
      cases hp : p a with
      | true =>
          rw [List.filter_cons_of_pos hp]
          have h2 : List.filter (fun a => !p a) (a :: t) = List.filter (fun a => !p a) t := by
            apply List.filter_cons_of_neg
            rw [hp]; simp
          rw [h2]
          simp only [List.length_cons] at ih ⊢
          omega
      | false =>
          have hnp : ¬ (p a = true) := by rw [hp]; simp
          rw [List.filter_cons_of_neg hnp]
          have h2 : List.filter (fun a => !p a) (a :: t) = a :: List.filter (fun a => !p a) t := by
            apply List.filter_cons_of_pos
            rw [hp]; rfl
          rw [h2]
          simp only [List.length_cons] at ih ⊢
          omega

/-- The length of a filtered cons. -/
theorem filter_len_cons {α : Type} (p : α → Bool) (a : α) (t : List α) :
    ((a :: t).filter p).length = (if p a then 1 else 0) + (t.filter p).length := by
  cases hp : p a with
  | true => rw [List.filter_cons_of_pos hp]; simp; omega
  | false => rw [List.filter_cons_of_neg (by rw [hp]; simp)]; simp

theorem filter_len_cons_pos {α : Type} (p : α → Bool) {a : α} (h : p a = true) (t : List α) :
    ((a :: t).filter p).length = 1 + (t.filter p).length := by
  rw [List.filter_cons_of_pos h, List.length_cons]
  omega

theorem filter_len_cons_neg {α : Type} (p : α → Bool) {a : α} (h : p a = false) (t : List α) :
    ((a :: t).filter p).length = (t.filter p).length := by
  rw [List.filter_cons_of_neg (by rw [h]; simp)]

/-- **The potential can rise only on non-hub steps**: `phi` plus the hub-step count grows by at
most one per step. -/
theorem phi_run_le {L : ℕ} (hL : 0 < L) (s : State (V L)) (π : List (Action (V L)))
    (hv : (ringT hL).Valid s π) :
    Quad.phi (trk (run s π)) + (π.filter hubA).length ≤ Quad.phi (trk s) + π.length := by
  induction π generalizing s with
  | nil => simp [run]
  | cons a t ih =>
      obtain ⟨ha, hsat, hv'⟩ := hv
      have hrec := ih (step s a) hv'
      cases hh : hubA a with
      | true =>
          have htr : trk (step s a) = trk s := trk_step_of_hubA s a hh
          rw [htr] at hrec
          rw [filter_len_cons_pos hubA hh t]
          show Quad.phi (trk (run (step s a) t)) + (1 + (t.filter hubA).length) ≤
            Quad.phi (trk s) + (t.length + 1)
          omega
      | false =>
          have h1 := step_le hL s a ha hsat
          rw [filter_len_cons_neg hubA hh t]
          show Quad.phi (trk (run (step s a) t)) + (t.filter hubA).length ≤
            Quad.phi (trk s) + (t.length + 1)
          omega

/-! ## 4. The hub automaton distance -/

/-- The hub transition of an arbitrary action. -/
def hnext {L : ℕ} (h : Fin 5 → Bool) (a : Action (V L)) : Fin 5 → Bool :=
  fun i =>
    match a.eff.var with
    | Sum.inl j => if i = j then a.eff.val else h i
    | Sum.inr _ => h i

theorem hubOf_step {L : ℕ} (s : State (V L)) (a : Action (V L)) :
    hubOf (step s a) = hnext (hubOf s) a := by
  funext i
  rcases hv : a.eff.var with j | j
  · simp only [hubOf, hnext, step, State.set, hv, Sum.inl.injEq]
  · simp only [hubOf, hnext, step, State.set, hv]
    have h1 : ¬ ((Sum.inl i : V L) = Sum.inr j) := by simp
    simp [h1]

/-- Run the hub component. -/
def hrun {L : ℕ} (h : Fin 5 → Bool) : List (Action (V L)) → (Fin 5 → Bool)
  | [] => h
  | a :: t => hrun (hnext h a) t

theorem hubOf_run {L : ℕ} (s : State (V L)) :
    ∀ π : List (Action (V L)), hubOf (run s π) = hrun (hubOf s) π
  | [] => rfl
  | a :: t => by
      show hubOf (run (step s a) t) = hrun (hnext (hubOf s) a) t
      rw [hubOf_run (step s a) t, hubOf_step]

/-- The hub state as a number (bit `i` is hub variable `i`). -/
def hcode (h : Fin 5 → Bool) : ℕ := ∑ i : Fin 5, if h i then 2 ^ (i : ℕ) else 0

/-- The distance table from `hubNone` (1000 = unreachable). -/
def hdtab : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 1000
  | 4 => 1
  | 5 => 2
  | 6 => 4
  | 7 => 1000
  | 8 => 9
  | 9 => 10
  | 10 => 8
  | 11 => 13
  | 12 => 2
  | 13 => 3
  | 14 => 5
  | 15 => 14
  | 16 => 1
  | 17 => 2
  | 18 => 2
  | 19 => 3
  | 20 => 1000
  | 21 => 1000
  | 22 => 5
  | 23 => 1000
  | 24 => 10
  | 25 => 11
  | 26 => 7
  | 27 => 12
  | 28 => 1000
  | 29 => 1000
  | 30 => 6
  | _ => 15

/-- The hub distance from `hubNone`. -/
def hdist (h : Fin 5 → Bool) : ℕ := hdtab (hcode h)

theorem hdist_none : hdist (fun _ => false) = 0 := by decide

theorem hdist_all : hdist (fun _ => true) = 15 := by decide

/-- The hub transition used by `hAct p`. -/
def hnextH (h : Fin 5 → Bool) (p : HA) : Fin 5 → Bool :=
  fun i => if i = p.ei then p.ev else h i

theorem hnext_hAct {L : ℕ} (h : Fin 5 → Bool) (p : HA) :
    hnext h (hAct (L := L) p) = hnextH h p := by
  funext i
  simp [hnext, hnextH, hAct, hb]

set_option maxRecDepth 4000 in
/-- **The hub distance decreases by at most one along a hub action** (32 states x 12 actions). -/
theorem hdist_stepH : ∀ (h : Fin 5 → Bool) (p : HA), p ∈ hubSet → h p.pi = p.pv →
    hdist (hnextH h p) ≤ hdist h + 1 := by
  decide

/-- A hub step of the ring is a hub action. -/
theorem hubA_mem {L : ℕ} (hL : 0 < L) {a : Action (V L)} (ha : a ∈ ringActs hL)
    (hh : hubA a = true) : a ∈ hubActs (L := L) := by
  rcases Finset.mem_union.mp ha with hab | hc
  · rcases Finset.mem_union.mp hab with h | h
    · exact h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> simp [hubA, emitP, emitM, hb, tb] at hh
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hc
    simp [hubA, tb] at hh

/-- **The hub component of a plan needs a hub step for every unit of hub distance.** -/
theorem hdist_run_le {L : ℕ} (hL : 0 < L) (s : State (V L)) (π : List (Action (V L)))
    (hv : (ringT hL).Valid s π) :
    hdist (hubOf (run s π)) ≤ hdist (hubOf s) + (π.filter hubA).length := by
  induction π generalizing s with
  | nil => simp [run]
  | cons a t ih =>
      obtain ⟨ha, hsat, hv'⟩ := hv
      have hrec := ih (step s a) hv'
      cases hh : hubA a with
      | false =>
          have htr : hubOf (step s a) = hubOf s := by
            rw [hubOf_step]
            funext i
            rcases hv2 : a.eff.var with j | j
            · have hcontra : hubA a = true := by rw [hubA_iff]; exact ⟨j, hv2⟩
              rw [hcontra] at hh
              exact absurd hh (by simp)
            · simp [hnext, hv2]
          rw [htr] at hrec
          rw [filter_len_cons_neg hubA hh t]
          show hdist (hubOf (run (step s a) t)) ≤ hdist (hubOf s) + (t.filter hubA).length
          omega
      | true =>
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hubA_mem hL ha hh)
          have hpre : hubOf s p.pi = p.pv := hsat
          have h1 := hdist_stepH (hubOf s) p hp hpre
          have hstep2 : hubOf (step s (hAct p)) = hnextH (hubOf s) p := by
            rw [hubOf_step, hnext_hAct]
          have h2 : hdist (hubOf (step s (hAct p))) ≤ hdist (hubOf s) + 1 := by
            rw [hstep2]; exact h1
          rw [filter_len_cons_pos hubA hh t]
          show hdist (hubOf (run (step s (hAct p)) t)) ≤
            hdist (hubOf s) + (1 + (t.filter hubA).length)
          omega

/-! ## 5. The goal, the main theorem, the corollaries -//-! ## 5. The goal, the main theorem, the corollaries -/

theorem mem_goal_hub {L : ℕ} (i : Fin 5) : hb i true ∈ ringGoal (L := L) := by
  simp only [ringGoal, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl ⟨i, rfl⟩

theorem mem_goal_track {L : ℕ} (i : Fin L) : tb i (altT i.val) ∈ ringGoal (L := L) := by
  simp only [ringGoal, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨i, rfl⟩

theorem goal_hub {L : ℕ} (s : State (V L)) (hs : ∀ l ∈ ringGoal (L := L), s.Sat l) :
    hubOf s = fun _ => true := by
  funext i
  have h1 := hs _ (mem_goal_hub (L := L) i)
  simpa [hb, hubOf] using h1

theorem goal_track {L : ℕ} (s : State (V L)) (hs : ∀ l ∈ ringGoal (L := L), s.Sat l) :
    ∀ i : Fin L, trk s i = altT i.val := by
  intro i
  have h1 := hs _ (mem_goal_track (L := L) i)
  simpa [tb, trk] using h1

/-- **Every plan that solves the closed ring has length at least `L(L-1)/2 + 15`.** -/
theorem ring_plan_length_ge {L : ℕ} (hL : 0 < L) (π : List (Action (V L)))
    (hπ : (ringT hL).Solves π) : L * (L - 1) + 30 ≤ 2 * π.length := by
  obtain ⟨hval, hgoal⟩ := hπ
  -- track: the run-boundary potential
  have hphi := phi_run_le hL (ringInit (L := L)) π hval
  rw [trk_init] at hphi
  have hinit : Quad.phi (fun _ : Fin L => false) = 0 := Quad.phi_const false
  rw [hinit] at hphi
  have hfin : 2 * Quad.phi (trk (run (ringInit (L := L)) π)) = L * (L - 1) :=
    phi_goal _ (goal_track _ hgoal)
  -- hub: the automaton distance
  have hhub := hdist_run_le hL (ringInit (L := L)) π hval
  have h0 : hubOf (ringInit (L := L)) = (fun _ => false) := rfl
  rw [h0, hdist_none] at hhub
  have h1 : hubOf (run (ringInit (L := L)) π) = (fun _ => true) := goal_hub _ hgoal
  rw [h1, hdist_all] at hhub
  have h2 : 2 * (Quad.phi (trk (run (ringInit (L := L)) π)) + (π.filter hubA).length)
      ≤ 2 * (0 + π.length) := by omega
  omega

/-- **The shortest plan of the closed ring is quadratic, for every `n = L + 5`.** -/
theorem ring_minLen_ge {L : ℕ} (hL : 0 < L) (hs : (ringT hL).Solvable) :
    L * (L - 1) + 30 ≤ 2 * plen (ringT hL) := by
  obtain ⟨π, hπ, hlen⟩ := plen_spec hs
  rw [← hlen]
  exact ring_plan_length_ge hL π hπ

/-- **No linear bound on an entirely cyclic family.**  For every `C` there is an `n` (`n = L + 5`)
such that EVERY solving plan of the closed ring is longer than `C * n`. -/
theorem ring_no_linear_bound (C : ℕ) :
    ∃ L : ℕ, ∃ hL : 0 < L, ∀ π : List (Action (V L)),
      (ringT hL).Solves π → C * (L + 5) < π.length := by
  refine ⟨4 * C + 16, by omega, ?_⟩
  intro π hπ
  have h := ring_plan_length_ge (by omega : 0 < 4 * C + 16) π hπ
  have hLm : 4 * C + 16 - 1 = 4 * C + 15 := by omega
  rw [hLm] at h
  have h5 : 2 * (C * (4 * C + 16 + 5)) < (4 * C + 16) * (4 * C + 15) + 30 := by nlinarith
  have h6 : 2 * (C * (4 * C + 16 + 5)) < 2 * π.length := by omega
  exact Nat.lt_of_mul_lt_mul_left h6

/-! ## 6. Every variable lies on a cycle of the read->write digraph -/

/-- The read->write edge `v -> w`: some action of the task reads `v` and writes `w`. -/
def Dedge {L : ℕ} (T : Task (V L)) (v w : V L) : Prop :=
  ∃ a ∈ T.acts, a.pre.var = v ∧ a.eff.var = w

/-- A copy action is available for every slot. -/
theorem copy_mem {L : ℕ} (hL : 0 < L) (i : Fin L) (b : Bool) :
    (⟨tb i b, tb (nxt hL i) b⟩ : Action (V L)) ∈ ringActs hL :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩))

theorem dedge_copy {L : ℕ} (hL : 0 < L) (i : Fin L) (b : Bool) :
    Dedge (ringT hL) (Sum.inr i) (Sum.inr (nxt hL i)) :=
  ⟨_, copy_mem hL i b, rfl, rfl⟩

theorem dedge_hub {L : ℕ} (hL : 0 < L) (p : HA) (hp : p ∈ hubSet) :
    Dedge (ringT hL) (Sum.inl p.pi) (Sum.inl p.ei) :=
  ⟨_, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))),
    rfl, rfl⟩

/-- The wrap: the last track slot is copied into slot `0`. -/
theorem nxt_last {L : ℕ} (hL : 0 < L) : nxt hL ⟨L - 1, by omega⟩ = ⟨0, hL⟩ := by
  apply Fin.ext
  simp only [nxt]
  have h1 : L - 1 + 1 = L := by omega
  rw [h1, Nat.mod_self]

theorem dedge_wrap {L : ℕ} (hL : 0 < L) (b : Bool) :
    Dedge (ringT hL) (Sum.inr ⟨L - 1, by omega⟩) (Sum.inr ⟨0, hL⟩) := by
  have h := dedge_copy hL ⟨L - 1, by omega⟩ b
  rwa [nxt_last hL] at h

/-- Walking up the track from slot `a` to any slot `b` above it. -/
theorem refl_up {L : ℕ} (hL : 0 < L) (a : Fin L) : ∀ (m : ℕ) (b : Fin L),
    b.val = a.val + m → Relation.ReflTransGen (Dedge (ringT hL)) (Sum.inr a) (Sum.inr b) := by
  intro m
  induction m with
  | zero =>
      intro b hb
      have hba : b = a := Fin.ext (by omega)
      subst hba
      exact Relation.ReflTransGen.refl
  | succ m ih =>
      intro b hb
      have hm : a.val + m < L := by have := b.isLt; omega
      have hprev : Relation.ReflTransGen (Dedge (ringT hL)) (Sum.inr a)
          (Sum.inr (⟨a.val + m, hm⟩ : Fin L)) := ih _ rfl
      have hstep : Dedge (ringT hL) (Sum.inr (⟨a.val + m, hm⟩ : Fin L)) (Sum.inr b) := by
        have h1 := dedge_copy hL (⟨a.val + m, hm⟩ : Fin L) true
        have h2 : nxt hL (⟨a.val + m, hm⟩ : Fin L) = b := by
          apply Fin.ext
          simp only [nxt]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rwa [h2] at h1
      exact Relation.ReflTransGen.tail hprev hstep

theorem transGen_of_step {α : Type} {r : α → α → Prop} {a b c : α} (h1 : r a b)
    (h2 : Relation.ReflTransGen r b c) : Relation.TransGen r a c := by
  induction h2 with
  | refl => exact Relation.TransGen.single h1
  | tail _ hstep ih => exact Relation.TransGen.tail ih hstep

/-- **Every variable of the closed ring lies on a cycle of the read->write digraph.** -/
theorem every_var_on_cycle {L : ℕ} (hL : 0 < L) :
    ∀ v : V L, Relation.TransGen (Dedge (ringT hL)) v v := by
  intro v
  rcases v with i | j
  · -- the hub: five explicit cycles
    have h20 : Relation.TransGen (Dedge (ringT hL)) (Sum.inl (2 : Fin 5)) (Sum.inl (0 : Fin 5)) :=
      Relation.TransGen.single (dedge_hub hL ⟨2, true, 0, false⟩ (by decide))
    have h04 : Relation.TransGen (Dedge (ringT hL)) (Sum.inl (0 : Fin 5)) (Sum.inl (4 : Fin 5)) :=
      Relation.TransGen.single (dedge_hub hL ⟨0, false, 4, false⟩ (by decide))
    have h42 : Relation.TransGen (Dedge (ringT hL)) (Sum.inl (4 : Fin 5)) (Sum.inl (2 : Fin 5)) :=
      Relation.TransGen.single (dedge_hub hL ⟨4, true, 2, false⟩ (by decide))
    have h14 : Relation.TransGen (Dedge (ringT hL)) (Sum.inl (1 : Fin 5)) (Sum.inl (4 : Fin 5)) :=
      Relation.TransGen.single (dedge_hub hL ⟨1, true, 4, true⟩ (by decide))
    have h41 : Relation.TransGen (Dedge (ringT hL)) (Sum.inl (4 : Fin 5)) (Sum.inl (1 : Fin 5)) :=
      Relation.TransGen.single (dedge_hub hL ⟨4, true, 1, true⟩ (by decide))
    have h34 : Relation.TransGen (Dedge (ringT hL)) (Sum.inl (3 : Fin 5)) (Sum.inl (4 : Fin 5)) :=
      Relation.TransGen.single (dedge_hub hL ⟨3, true, 4, false⟩ (by decide))
    have h23 : Relation.TransGen (Dedge (ringT hL)) (Sum.inl (2 : Fin 5)) (Sum.inl (3 : Fin 5)) :=
      Relation.TransGen.single (dedge_hub hL ⟨2, true, 3, true⟩ (by decide))
    fin_cases i
    · exact Relation.TransGen.trans (Relation.TransGen.trans h04 h42) h20
    · exact Relation.TransGen.trans h14 h41
    · exact Relation.TransGen.trans (Relation.TransGen.trans h20 h04) h42
    · exact Relation.TransGen.trans (Relation.TransGen.trans h34 h42) h23
    · exact Relation.TransGen.trans h41 h14
  · -- the track: one copy step, up to the last slot, the wrap, and up again to `j`
    have hstep1 : Dedge (ringT hL) (Sum.inr j) (Sum.inr (nxt hL j)) := dedge_copy hL j true
    have hlt : (nxt hL j).val ≤ L - 1 := by have := (nxt hL j).isLt; omega
    have hup1 : Relation.ReflTransGen (Dedge (ringT hL)) (Sum.inr (nxt hL j))
        (Sum.inr (⟨L - 1, by omega⟩ : Fin L)) :=
      refl_up hL (nxt hL j) (L - 1 - (nxt hL j).val) ⟨L - 1, by omega⟩
        (by simp only [Fin.val_mk]; omega)
    have hwrap : Dedge (ringT hL) (Sum.inr (⟨L - 1, by omega⟩ : Fin L))
        (Sum.inr (⟨0, hL⟩ : Fin L)) := dedge_wrap hL true
    have hup2 : Relation.ReflTransGen (Dedge (ringT hL)) (Sum.inr (⟨0, hL⟩ : Fin L)) (Sum.inr j) :=
      refl_up hL ⟨0, hL⟩ j.val j (by simp)
    have hB : Relation.ReflTransGen (Dedge (ringT hL)) (Sum.inr (⟨L - 1, by omega⟩ : Fin L))
        (Sum.inr j) :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single hwrap) hup2
    have hcycle : Relation.ReflTransGen (Dedge (ringT hL)) (Sum.inr (nxt hL j)) (Sum.inr j) :=
      Relation.ReflTransGen.trans hup1 hB
    exact transGen_of_step hstep1 hcycle

/-! ## 7. A concrete fully-cyclic instance with `minLen` exactly 21 (`n = 9`) -/

/-- A shortest plan of the closed ring on `L = 4` track slots (`n = 9`): the 15 hub steps that take
`hubNone` to `hubAll`, then six track steps. -/
def plan9 : List (Action (V 4)) :=
  [⟨hb 2 false, hb 4 true⟩, ⟨hb 4 true, hb 1 true⟩, ⟨hb 0 false, hb 4 false⟩,
   ⟨hb 4 false, hb 2 true⟩, ⟨hb 1 true, hb 4 true⟩, ⟨hb 2 true, hb 3 true⟩,
   ⟨hb 4 true, hb 2 false⟩, ⟨hb 3 true, hb 4 false⟩, ⟨hb 4 false, hb 1 false⟩,
   ⟨hb 2 false, hb 4 true⟩, ⟨hb 1 false, hb 0 true⟩, ⟨hb 4 true, hb 1 true⟩,
   ⟨hb 3 true, hb 4 false⟩, ⟨hb 4 false, hb 2 true⟩, ⟨hb 1 true, hb 4 true⟩,
   emitP (L := 4) (by decide), ⟨tb 0 true, tb 1 true⟩, ⟨tb 1 true, tb 2 true⟩,
   ⟨tb 3 false, tb 0 false⟩, ⟨tb 0 false, tb 1 false⟩, emitP (L := 4) (by decide)]

theorem plan9_length : plan9.length = 21 := by decide

theorem plan9_solves : (ringT (L := 4) (by decide)).Solves plan9 := by decide

theorem ring4_solvable : (ringT (L := 4) (by decide)).Solvable := ⟨plan9, plan9_solves⟩

/-- **The closed ring on `n = 9` variables has `minLen = 21 = (n^2 - 11n + 60)/2`**, and every one of
its nine variables lies on a cycle of the read->write digraph. -/
theorem ring4_minLen : plen (ringT (L := 4) (by decide)) = 21 := by
  have h1 := ring_minLen_ge (L := 4) (by decide) ring4_solvable
  have h1' : 42 ≤ 2 * plen (ringT (L := 4) (by decide)) := by
    have hh := h1
    norm_num at hh
    exact hh
  have h2 := plen_le plan9_solves
  have h3 : plan9.length = 21 := plan9_length
  omega

end M11Ring
end Strips11

namespace Strips11
namespace M11Ring

#print axioms ring4_minLen
#print axioms plan9_solves
#print axioms ring_plan_length_ge
#print axioms ring_minLen_ge
#print axioms ring_no_linear_bound
#print axioms every_var_on_cycle
#print axioms plen_eq_minLen

end M11Ring
end Strips11
