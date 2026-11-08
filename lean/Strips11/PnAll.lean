/-
  **`P_n` IS QUADRATICALLY BOUNDED FOR EVERY `n >= 6`** — the published family's all-`n` upper bound
  (swarm smw7tde3s, member m6; addendum 183).

      minLen_even (u) (2 <= u) :  minLen (P_{2u+2}) <= 2u^2 +  9u + 4
      minLen_odd  (u) (2 <= u) :  minLen (P_{2u+3}) <= 2u^2 + 11u + 5
      i.e.  minLen (P_n) <= n^2/2 + 5n/2 - 3  (n even)  /  - 7  (n odd)   for ALL n >= 6,
      and  2 * minLen <= n * (n + 5).

  Tight at every certified point: `u = 2, 3, 4` reproduce 30, 35, 49, 56, 72 at n = 6..10 (the assistant
  checked the arithmetic independently).  This closes the gap recorded in `RESULTS.md`'s STATUS table,
  where `P_n` was the only literature family with a quadratic measure and NO machine-checked law.  It is
  now the fourth family with an all-`n` theorem at leading constant 1/2, alongside `M7Ring` (exact),
  `Quad` (exact, `QuadAll`) and the copy-ring class (`M1Ring`).

  `P_n` is single-`D`-SCC on all n variables with NO rank certificate, so this is a theorem INSIDE the
  one open case — an upper bound of the kind `SCCReduction` needs.

  Method: explicit plan = phase1 (2n-1) ++ ladder (n/2 steps, cost 2a-3) ++ WAVE.  The wave is the new
  piece: descending write with pattern vE/vO, twist, descending write of the goal pattern; the obligations
  reduce to three parity identities among `altF 1..4` (`altF_shift`, `altF_flip`, `altF_neg_shift`) plus
  stA1/stB1/stC1 and stA2/stB2/stC2, then induction on the ladder index reusing `run_swp`, `run_descR`
  and `VRun.append`.

  UPPER BOUND ONLY.  The matching all-`n` lower bound is NOT proved, so this does not refute linear `p`
  and does not settle `polyPlans_iff_shortRunBound`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  `P_n` FOR EVERY `n >= 6`: A MACHINE-CHECKED QUADRATIC UPPER BOUND  (started by swarm smw5hay81
  member m8, finished by swarm smw7tde3s member m6)

  The Edelkamp-Jonsson twisted-cycle family `P_n` (`pn.py`, HANDOFF section 16):
  variables `0..n-1`, actions `~(i-1) -> ~i` and `i-1 -> i` for `i = 1..n-1`, the twist
  `~(n-1) -> 0`, `n-1 -> ~0`, and the chord `~2 -> 0`; start `0^n`, goal the state furthest
  from `0^n` (closed form: `0,2` true and the alternating tail -- see `glP`).
  The family is single-`D`-SCC on all `n` variables with no rank certificate (`Pn8.P8_not_ranked`),
  so it is the extremal instance of the one case `SCCReduction` leaves open.

  MAIN RESULTS (each `#print axioms` below shows exactly propext, Classical.choice, Quot.sound):

      PnAll.minLen_even (u) (hu : 2 <= u) :  minLen (P_{2u+2}) <= 2u^2 +  9u + 4
      PnAll.minLen_odd  (u) (hu : 2 <= u) :  minLen (P_{2u+3}) <= 2u^2 + 11u + 5

  i.e. `minLen (P_n) <= n^2/2 + 5n/2 - 3` for even `n` and `- 7` for odd `n`, for EVERY `n >= 6`:
  the recorded law of HANDOFF section 16 (`2k^2 + 5k - 3` at `n = 2k`, `2k^2 + 7k - 4` at
  `n = 2k+1`) is now proved from above at every `n`.  It is ATTAINED at every `n` where the optimum
  is certified -- 30 (n=6), 35 (n=7), 49 (n=8), 56 (n=9), 72 (n=10) from `Pn6`/`Pn7`/`Pn8`/`Pn9`/
  `PnCert10` -- and agrees with an independent BFS at `n = 6..14` (computation, not certified here).

  The plan is the one the BFS optimum realises: an up-sweep, a twist and a down-sweep that
  leave the state `F^{n-1} T`, then a LADDER of `n/2` steps each taking `F^a (TF)^t T` to
  `F^{a-2} (TF)^{t+1} T` at cost `2a-3`, then a two-stage WAVE that rewrites the alternating
  head (`descR` sweep with pattern `vE`, twist, `descR` sweep with the goal pattern).  The ladder
  is what makes the family quadratic: `sum (2a-3) ~ n^2/2`; the wave is `O(n)` and its only
  content is four parity identities between `altF 1..4` (`altF_shift`, `altF_flip`,
  `altF_neg_shift`) plus the three intermediate states `stA/stB/stC` of each parity.

  Imports `Strips11.Residual` only for `Witness.minLen`; everything else is `Strips11.Basic`.
-/
import Strips11.Residual

set_option maxHeartbeats 1600000

namespace Strips11
namespace PnAll

variable {n : ℕ}

/-! ## Actions -/

/-- `i -> i+1` in the same polarity: pre `(i,b)`, effect `(i+1,b)`. -/
def aOP (i : Fin (n - 1)) (b : Bool) : Action (Fin n) :=
  { pre := ⟨⟨i.val, by have := i.isLt; omega⟩, b⟩
    eff := ⟨⟨i.val + 1, by have := i.isLt; omega⟩, b⟩ }

/-- The twist: writes variable `0` to `b` guarded by `(n-1) = !b`. -/
def wAct (hn : 0 < n) (b : Bool) : Action (Fin n) :=
  { pre := ⟨⟨n - 1, by omega⟩, !b⟩, eff := ⟨⟨0, hn⟩, b⟩ }

/-- The chord `~2 -> 0`. -/
def kAct (hn : 3 ≤ n) : Action (Fin n) :=
  { pre := ⟨⟨2, by omega⟩, false⟩, eff := ⟨⟨0, by omega⟩, true⟩ }

/-! ## Patterns on `Fin n` -/

/-- Point update of a state. -/
def updB (s : State (Fin n)) (j : ℕ) (b : Bool) : State (Fin n) :=
  fun v => if (v : ℕ) = j then b else s v

/-- Overwrite the index interval `[p,q]` with `b`. -/
def setB (s : State (Fin n)) (b : Bool) (p q : ℕ) : State (Fin n) :=
  fun v => if p ≤ (v : ℕ) ∧ (v : ℕ) ≤ q then b else s v

/-- `F^a` followed by the alternating tail `T F T F ...` starting at `a`, as a `ℕ`-pattern. -/
def altF (a : ℕ) : ℕ → Bool := fun j => if j < a then false else (j - a) % 2 == 0

/-- The same pattern as a state. -/
def altP (a : ℕ) : State (Fin n) := fun i => altF a (i : ℕ)

/-- The value the even wave writes at index `j`. -/
def vE : ℕ → Bool := altF 2

/-- The value the odd wave writes at index `j`. -/
def vO : ℕ → Bool := fun j => !(altF 2 j)

/-- Goal pattern for even `n`: `T F T T` then `T` at odd indices. -/
def glE : State (Fin n) := fun i => ((i : ℕ) == 0) || ((i : ℕ) == 2) || altF 3 (i : ℕ)

/-- Goal pattern for odd `n`: `T F T T T` then `T` at even indices from `4`. -/
def glO : State (Fin n) :=
  fun i => ((i : ℕ) == 0) || ((i : ℕ) == 2) || ((i : ℕ) == 3) || altF 4 (i : ℕ)

/-- The goal pattern of `P_n` on `ℕ`. -/
def glF (n : ℕ) : ℕ → Bool :=
  if n % 2 = 0 then (fun j => (j == 0) || (j == 2) || altF 3 j)
  else (fun j => (j == 0) || (j == 2) || (j == 3) || altF 4 j)

/-- The goal pattern of `P_n`: `T F T T` then the alternating tail (parity of `n` decides which). -/
def glP (n : ℕ) : State (Fin n) := fun i => glF n (i : ℕ)

/-- The task `P_n`. -/
def P (hn : 3 ≤ n) : Task (Fin n) :=
  { init := fun _ => false
    goal := Finset.univ.image (fun i : Fin n => (⟨i, glP n i⟩ : Lit (Fin n)))
    acts := (Finset.univ.image (fun i : Fin (n - 1) => aOP i true))
      ∪ (Finset.univ.image (fun i : Fin (n - 1) => aOP i false))
      ∪ ({wAct (by omega) false, wAct (by omega) true, kAct hn} : Finset (Action (Fin n))) }

/-! ## Sweep lists -/

/-- Propagate `b` upward over `m` steps from guard index `p`. -/
def swp (p : ℕ) : (m : ℕ) → p + m ≤ n - 1 → Bool → List (Action (Fin n))
  | 0, _, _ => []
  | (m + 1), h, b => swp p m (by omega) b ++ [aOP ⟨p + m, by omega⟩ b]

/-- Write `v (s+m), v (s+m-1), ..., v (s+1)` downwards. -/
def descR (v : ℕ → Bool) (s : ℕ) : (m : ℕ) → s + m ≤ n - 1 → List (Action (Fin n))
  | 0, _ => []
  | (m + 1), h => aOP ⟨s + m, by omega⟩ (v (s + m + 1)) :: descR v s m (by omega)

/-! ## The plan -/

/-- Opening: twist, up-sweep, twist, down-sweep: `0^n` becomes `altP (n-1) = F^{n-1} T`. -/
def phase1 (hn : 2 ≤ n) : List (Action (Fin n)) :=
  [wAct (by omega) true] ++ swp 0 (n - 1) (by omega) true
    ++ [wAct (by omega) false] ++ swp 0 (n - 2) (by omega) false

/-- One ladder step: `F^a (TF)^t T` becomes `F^{a-2} (TF)^{t+1} T`, at cost `2a-3`. -/
def ladStep (a : ℕ) (ha : 3 ≤ a) (hle : a ≤ n - 1) : List (Action (Fin n)) :=
  [kAct (by omega)] ++ swp 0 (a - 2) (by omega) true
    ++ [wAct (by omega) false] ++ swp 0 (a - 3) (by omega) false

/-- The ladder, run down from `a` to `1` (or `2`). -/
def ladder : (a : ℕ) → a ≤ n - 1 → List (Action (Fin n))
  | 0, _ => []
  | 1, _ => []
  | 2, _ => []
  | (a + 3), h => ladStep (a + 3) (by omega) h ++ ladder (a + 1) (by omega)

/-- Length of the ladder, by the same recursion. -/
def ladlen : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | (a + 3) => (2 * (a + 3) - 3) + ladlen (a + 1)

/-- The wave, even case: from `altP 1`, descend, twist, ascend to the goal. -/
def waveE (hn : 6 ≤ n) : List (Action (Fin n)) :=
  descR vE 0 (n - 1) (by omega) ++ [wAct (by omega) true] ++ descR (glF n) 2 (n - 3) (by omega)

/-- The wave, odd case. -/
def waveO (hn : 6 ≤ n) : List (Action (Fin n)) :=
  descR vO 2 (n - 3) (by omega) ++ [wAct (by omega) true] ++ descR (glF n) 3 (n - 4) (by omega)

/-- The plan for even `n`. -/
def planE (hn : 6 ≤ n) : List (Action (Fin n)) :=
  phase1 (by omega) ++ ladder (n - 1) (by omega) ++ waveE hn

/-- The plan for odd `n`. -/
def planO (hn : 6 ≤ n) : List (Action (Fin n)) :=
  phase1 (by omega) ++ ladder (n - 1) (by omega) ++ waveO hn

/-! ## Plumbing -/

/-- A plan step of the task, with the state it produces. -/
def VRun (T : Task (Fin n)) (s : State (Fin n)) (π : List (Action (Fin n))) (s' : State (Fin n)) :
    Prop := T.Valid s π ∧ run s π = s'

theorem run_append (s : State (Fin n)) (π σ : List (Action (Fin n))) :
    run s (π ++ σ) = run (run s π) σ := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih => exact ih (step s a)

theorem Valid_append {T : Task (Fin n)} {s : State (Fin n)} {π σ : List (Action (Fin n))} :
    T.Valid s (π ++ σ) ↔ T.Valid s π ∧ T.Valid (run s π) σ := by
  induction π generalizing s with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons a t ih =>
    exact ⟨fun h => ⟨⟨h.1, h.2.1, (ih.mp h.2.2).1⟩, (ih.mp h.2.2).2⟩,
           fun h => ⟨h.1.1, h.1.2.1, ih.mpr ⟨h.1.2.2, h.2⟩⟩⟩

theorem VRun.nil (T : Task (Fin n)) (s : State (Fin n)) : VRun T s [] s := ⟨trivial, rfl⟩

theorem VRun.append {T : Task (Fin n)} {s s' s'' : State (Fin n)} {π σ : List (Action (Fin n))}
    (h1 : VRun T s π s') (h2 : VRun T s' σ s'') : VRun T s (π ++ σ) s'' := by
  obtain ⟨hv1, hr1⟩ := h1
  obtain ⟨hv2, hr2⟩ := h2
  refine ⟨?_, ?_⟩
  · rw [Valid_append]; exact ⟨hv1, by rw [hr1]; exact hv2⟩
  · rw [run_append, hr1, hr2]

theorem mod_two_add_two (k : ℕ) : (k + 2) % 2 = k % 2 := by omega

theorem mod_two_succ (k : ℕ) : (k + 1) % 2 = 1 - k % 2 := by
  have e : (k + 1) % 2 = ((k % 2) + 1) % 2 := by
    rw [Nat.add_mod]
  have h1 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h1 with h | h
  · rw [e, h]
  · rw [e, h]

theorem step_aOP (s : State (Fin n)) (i : Fin (n - 1)) (b : Bool) :
    step s (aOP i b) = updB s (i.val + 1) b := by
  funext v
  have hA : (v = (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n)) ↔ ((v : ℕ) = i.val + 1) := by
    constructor
    · intro h; rw [h]
    · intro h; exact Fin.ext h
  simp only [step, aOP, State.set, updB, hA]

theorem step_wAct (hn : 0 < n) (s : State (Fin n)) (b : Bool) :
    step s (wAct hn b) = updB s 0 b := by
  funext v
  have hA : (v = (⟨0, by omega⟩ : Fin n)) ↔ ((v : ℕ) = 0) := by
    constructor
    · intro h; rw [h]
    · intro h; exact Fin.ext h
  simp only [step, wAct, State.set, updB, hA]

theorem step_kAct (hn : 3 ≤ n) (s : State (Fin n)) :
    step s (kAct hn) = updB s 0 true := by
  funext v
  have hA : (v = (⟨0, by omega⟩ : Fin n)) ↔ ((v : ℕ) = 0) := by
    constructor
    · intro h; rw [h]
    · intro h; exact Fin.ext h
  simp only [step, kAct, State.set, updB, hA]

theorem setB_upd (s : State (Fin n)) (b : Bool) {p q : ℕ} (hpq : p ≤ q) :
    updB (setB s b p q) (q + 1) b = setB s b p (q + 1) := by
  funext v
  simp only [updB, setB]
  by_cases h1 : p ≤ (v : ℕ) ∧ (v : ℕ) ≤ q + 1
  · by_cases h2 : (v : ℕ) = q + 1
    · rw [if_pos h2, if_pos h1]
    · rw [if_neg h2, if_pos (by omega), if_pos h1]
  · rw [if_neg (by omega), if_neg (by omega), if_neg h1]

/-! ## The sweep and the wave -/

theorem run_swp (T : Task (Fin n)) (hn : 0 < n) (s : State (Fin n)) (p : ℕ) :
    ∀ (m : ℕ) (h : p + m ≤ n - 1) (b : Bool), (∀ i : Fin n, (i : ℕ) = p → s i = b) →
      (∀ (i : Fin (n - 1)) (c : Bool), aOP i c ∈ T.acts) →
      T.Valid s (swp p m h b) ∧ run s (swp p m h b) = setB s b p (p + m)
  | 0, h, b, hs, hmem => by
      refine ⟨trivial, ?_⟩
      funext v
      show s v = setB s b p (p + 0) v
      rw [show p + 0 = p from rfl]
      simp only [setB]
      by_cases hv : p ≤ (v : ℕ) ∧ (v : ℕ) ≤ p
      · rw [if_pos hv]
        exact hs v (by omega)
      · rw [if_neg hv]
  | (m + 1), h, b, hs, hmem => by
      have h1 : p + m ≤ n - 1 := by omega
      have hstep : swp p (m + 1) h b = swp p m h1 b ++ [aOP ⟨p + m, by omega⟩ b] := rfl
      obtain ⟨hv, hr⟩ := run_swp T hn s p m h1 b hs hmem
      have hguard : (setB s b p (p + m)) ⟨p + m, by omega⟩ = b := by
        simp only [setB]
        rw [if_pos (by omega)]
      have hmem2 : aOP ⟨p + m, by omega⟩ b ∈ T.acts := hmem _ _
      refine ⟨?_, ?_⟩
      · rw [hstep, Valid_append]
        exact ⟨hv, by rw [hr]; exact ⟨hmem2, hguard, trivial⟩⟩
      · rw [hstep, run_append, hr, run, step_aOP]
        exact setB_upd s b (p := p) (q := p + m) (by omega)

theorem run_descR (T : Task (Fin n)) (v : ℕ → Bool) (s : State (Fin n)) (s0 : ℕ) :
    ∀ (m : ℕ) (h : s0 + m ≤ n - 1),
      (∀ (i : Fin (n - 1)) (c : Bool), aOP i c ∈ T.acts) →
      (∀ i : Fin n, s0 + m < (i : ℕ) → s i = v (i : ℕ)) →
      (∀ (j : ℕ), s0 + 1 ≤ j → j ≤ s0 + m → ∀ (hj : j - 1 < n), s ⟨j - 1, hj⟩ = v j) →
      T.Valid s (descR v s0 m h)
        ∧ run s (descR v s0 m h) = fun (i : Fin n) => if s0 < (i : ℕ) then v (i : ℕ) else s i
  | 0, h, hmem, htop, hig => by
      refine ⟨trivial, ?_⟩
      funext i
      show s i = (if s0 < (i : ℕ) then v (i : ℕ) else s i)
      by_cases hi : s0 < (i : ℕ)
      · rw [if_pos hi]
        exact htop i (by omega)
      · rw [if_neg hi]
  | (m + 1), h, hmem, htop, hig => by
      have h1 : s0 + m ≤ n - 1 := by omega
      have hunf : descR v s0 (m + 1) h
          = aOP ⟨s0 + m, by omega⟩ (v (s0 + m + 1)) :: descR v s0 m h1 := rfl
      have hguard : s ⟨s0 + m, by omega⟩ = v (s0 + m + 1) :=
        hig (s0 + m + 1) (by omega) (by omega) (by omega)
      have hmem2 : aOP ⟨s0 + m, by omega⟩ (v (s0 + m + 1)) ∈ T.acts := hmem _ _
      have htop' : ∀ i : Fin n, s0 + m < (i : ℕ) →
          step s (aOP ⟨s0 + m, by omega⟩ (v (s0 + m + 1))) i = v (i : ℕ) := by
        intro i hi
        rw [step_aOP]
        simp only [updB]
        by_cases he : (i : ℕ) = s0 + m + 1
        · rw [if_pos he, he]
        · rw [if_neg he]
          exact htop i (by omega)
      have hig' : ∀ (j : ℕ), s0 + 1 ≤ j → j ≤ s0 + m → ∀ (hj : j - 1 < n),
          step s (aOP ⟨s0 + m, by omega⟩ (v (s0 + m + 1))) ⟨j - 1, hj⟩ = v j := by
        intro j hj1 hj2 hj
        rw [step_aOP]
        simp only [updB]
        rw [if_neg (by omega)]
        exact hig j hj1 (by omega) hj
      obtain ⟨hv, hr⟩ :=
        run_descR T v (step s (aOP ⟨s0 + m, by omega⟩ (v (s0 + m + 1)))) s0 m h1 hmem htop' hig'
      refine ⟨?_, ?_⟩
      · rw [hunf]
        exact ⟨hmem2, hguard, hv⟩
      · rw [hunf, run, hr]
        funext i
        by_cases hi : s0 < (i : ℕ)
        · rw [if_pos hi, if_pos hi]
        · rw [if_neg hi, if_neg hi, step_aOP]
          simp only [updB]
          rw [if_neg (by omega)]

/-! ## Single-action runs -/

theorem VRun_w (T : Task (Fin n)) (hn : 0 < n) (s : State (Fin n)) (b : Bool)
    (hmem : wAct (by omega : 0 < n) b ∈ T.acts) (hg : s ⟨n - 1, by omega⟩ = !b) :
    VRun T s [wAct (by omega : 0 < n) b] (updB s 0 b) := by
  refine ⟨⟨hmem, hg, trivial⟩, ?_⟩
  simp only [run]
  exact step_wAct (by omega) s b

theorem VRun_k (T : Task (Fin n)) (s : State (Fin n)) (hn : 3 ≤ n)
    (hmem : kAct hn ∈ T.acts) (hg : s ⟨2, by omega⟩ = false) :
    VRun T s [kAct hn] (updB s 0 true) := by
  refine ⟨⟨hmem, hg, trivial⟩, ?_⟩
  simp only [run]
  exact step_kAct hn s

/-! ## Phase 1 -/

theorem setB_full (s : State (Fin n)) (b : Bool) : setB s b 0 (n - 1) = fun _ => b := by
  funext i
  simp only [setB]
  rw [if_pos (by have := i.isLt; omega)]

theorem setB_final (hn2 : 2 ≤ n) :
    setB (updB (fun _ : Fin n => true) 0 false) false 0 (n - 2) = altP (n - 1) := by
  funext i
  show (if 0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 2 then false
      else (if (i : ℕ) = 0 then false else true)) = altF (n - 1) (i : ℕ)
  simp only [altF]
  by_cases h1 : (i : ℕ) ≤ n - 2
  · rw [if_pos (by omega : 0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 2)]
    rw [if_pos (by omega : (i : ℕ) < n - 1)]
  · rw [if_neg (by omega : ¬(0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 2))]
    by_cases h2 : (i : ℕ) = 0
    · rw [if_pos h2]; exfalso; omega
    · rw [if_neg h2]
      rw [if_neg (by omega : ¬(i : ℕ) < n - 1)]
      rw [show (i : ℕ) - (n - 1) = 0 by omega]
      rfl

theorem VRun_phase1 (T : Task (Fin n)) (hn2 : 2 ≤ n) (hn3 : 3 ≤ n)
    (hmem : ∀ (i : Fin (n - 1)) (c : Bool), aOP i c ∈ T.acts)
    (hw : ∀ c : Bool, wAct (by omega : 0 < n) c ∈ T.acts)
    (hk : kAct hn3 ∈ T.acts) :
    VRun T (fun _ => false) (phase1 hn2) (altP (n - 1)) := by
  have hW1 : VRun T (fun _ : Fin n => false) [wAct (by omega) true]
      (updB (fun _ : Fin n => false) 0 true) :=
    VRun_w T (by omega) _ true (hw true) rfl
  have hS1 : VRun T (updB (fun _ : Fin n => false) 0 true) (swp 0 (n - 1) (by omega) true)
      (setB (updB (fun _ : Fin n => false) 0 true) true 0 (n - 1)) := by
    obtain ⟨hv, hr⟩ := run_swp T (by omega) (updB (fun _ : Fin n => false) 0 true) 0 (n - 1) (by omega) true
      (fun i hi => by simp only [updB]; rw [if_pos hi]) hmem
    refine ⟨hv, ?_⟩
    rw [hr, Nat.zero_add]
  have hmid : setB (updB (fun _ : Fin n => false) 0 true) true 0 (n - 1)
      = fun _ : Fin n => true := setB_full _ true
  have hW0 : VRun T (setB (updB (fun _ : Fin n => false) 0 true) true 0 (n - 1))
      [wAct (by omega) false]
      (updB (setB (updB (fun _ : Fin n => false) 0 true) true 0 (n - 1)) 0 false) := by
    refine VRun_w T (by omega) _ false (hw false) ?_
    rw [hmid]
    rfl
  have hS2 : VRun T (updB (setB (updB (fun _ : Fin n => false) 0 true) true 0 (n - 1)) 0 false)
      (swp 0 (n - 2) (by omega) false)
      (setB (updB (setB (updB (fun _ : Fin n => false) 0 true) true 0 (n - 1)) 0 false)
        false 0 (n - 2)) := by
    obtain ⟨hv, hr⟩ := run_swp T (by omega)
      (updB (setB (updB (fun _ : Fin n => false) 0 true) true 0 (n - 1)) 0 false)
      0 (n - 2) (by omega) false (fun i hi => by simp only [updB]; rw [if_pos hi]) hmem
    refine ⟨hv, ?_⟩
    rw [hr, Nat.zero_add]
  have hfin : setB (updB (setB (updB (fun _ : Fin n => false) 0 true) true 0 (n - 1)) 0 false)
      false 0 (n - 2) = altP (n - 1) := by
    rw [hmid]
    exact setB_final hn2
  rw [← hfin]
  exact VRun.append (VRun.append (VRun.append hW1 hS1) hW0) hS2

/-! ## The ladder step -/

theorem setB_ladfin (a : ℕ) (ha : 3 ≤ a) :
    setB (updB (setB (updB (altP (n := n) a) 0 true) true 0 (a - 2)) 0 false) false 0 (a - 3)
      = altP (n := n) (a - 2) := by
  funext i
  show (if 0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ a - 3 then false
      else (if (i : ℕ) = 0 then false
        else (if 0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ a - 2 then true
          else (if (i : ℕ) = 0 then true else altF a (i : ℕ)))))
    = altF (a - 2) (i : ℕ)
  simp only [altF]
  by_cases h1 : (i : ℕ) ≤ a - 3
  · rw [if_pos (by omega : 0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ a - 3)]
    rw [if_pos (by omega : (i : ℕ) < a - 2)]
  · rw [if_neg (by omega : ¬(0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ a - 3))]
    by_cases h2 : (i : ℕ) = 0
    · rw [if_pos h2]; exfalso; omega
    · rw [if_neg h2]
      by_cases h3 : (i : ℕ) ≤ a - 2
      · rw [if_pos (by omega : 0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ a - 2)]
        rw [if_neg (by omega : ¬(i : ℕ) < a - 2)]
        rw [show (i : ℕ) - (a - 2) = 0 by omega]
        rfl
      · rw [if_neg (by omega : ¬(0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ a - 2))]
        by_cases h4 : (i : ℕ) = a - 1
        · rw [if_neg (by omega : ¬(i : ℕ) = 0), if_pos (by omega : (i : ℕ) < a)]
          rw [if_neg (by omega : ¬(i : ℕ) < a - 2)]
          rw [show (i : ℕ) - (a - 2) = 1 by omega]
          rfl
        · rw [if_neg (by omega : ¬(i : ℕ) = 0), if_neg (by omega : ¬(i : ℕ) < a)]
          rw [if_neg (by omega : ¬(i : ℕ) < a - 2)]
          rw [show (i : ℕ) - (a - 2) = ((i : ℕ) - a) + 2 by omega, mod_two_add_two]

theorem VRun_ladStep (T : Task (Fin n)) (hn3 : 3 ≤ n)
    (hmem : ∀ (i : Fin (n - 1)) (c : Bool), aOP i c ∈ T.acts)
    (hw : ∀ c : Bool, wAct (by omega : 0 < n) c ∈ T.acts)
    (hk : kAct hn3 ∈ T.acts)
    (a : ℕ) (ha : 3 ≤ a) (hle : a ≤ n - 1)
    (hgk : ∀ (hj : 2 < n), altP a ⟨2, hj⟩ = false)
    (hgw : ∀ (hj : n - 1 < n), altP a ⟨n - 1, hj⟩ = true) :
    VRun T (altP a) (ladStep a ha hle) (altP (a - 2)) := by
  have hK : VRun T (altP a) [kAct (by omega)] (updB (altP a) 0 true) :=
    VRun_k T _ (by omega) hk (hgk (by omega))
  have hS1 : VRun T (updB (altP a) 0 true) (swp 0 (a - 2) (by omega) true)
      (setB (updB (altP a) 0 true) true 0 (a - 2)) := by
    obtain ⟨hv, hr⟩ := run_swp T (by omega) (updB (altP a) 0 true) 0 (a - 2) (by omega) true
      (fun i hi => by simp only [updB]; rw [if_pos hi]) hmem
    refine ⟨hv, ?_⟩
    rw [hr, Nat.zero_add]
  have hW : VRun T (setB (updB (altP a) 0 true) true 0 (a - 2))
      [wAct (by omega) false]
      (updB (setB (updB (altP a) 0 true) true 0 (a - 2)) 0 false) := by
    refine VRun_w T (by omega) _ false (hw false) ?_
    simp only [setB, updB]
    rw [if_neg (by omega), if_neg (by omega)]
    exact hgw _
  have hS2 : VRun T (updB (setB (updB (altP a) 0 true) true 0 (a - 2)) 0 false)
      (swp 0 (a - 3) (by omega) false)
      (setB (updB (setB (updB (altP a) 0 true) true 0 (a - 2)) 0 false) false 0 (a - 3)) := by
    obtain ⟨hv, hr⟩ := run_swp T (by omega)
      (updB (setB (updB (altP a) 0 true) true 0 (a - 2)) 0 false) 0 (a - 3) (by omega) false
      (fun i hi => by simp only [updB]; rw [if_pos hi]) hmem
    refine ⟨hv, ?_⟩
    rw [hr, Nat.zero_add]
  have hfin := setB_ladfin (n := n) a ha
  rw [← hfin]
  exact VRun.append (VRun.append (VRun.append hK hS1) hW) hS2

/-! ## The ladder -/

theorem VRun_ladder (T : Task (Fin n)) (hn3 : 3 ≤ n)
    (hmem : ∀ (i : Fin (n - 1)) (c : Bool), aOP i c ∈ T.acts)
    (hw : ∀ c : Bool, wAct (by omega : 0 < n) c ∈ T.acts)
    (hk : kAct hn3 ∈ T.acts) :
    ∀ (a : ℕ) (h : a ≤ n - 1), 1 ≤ a → (n - 1 - a) % 2 = 0 →
      VRun T (altP a) (ladder a h) (altP (if a % 2 = 1 then 1 else 2))
  | 0, h, h1, hp => by omega
  | 1, h, h1, hp => by
      refine ⟨trivial, ?_⟩
      show run (altP (n := n) 1) (ladder 1 h) = altP (if 1 % 2 = 1 then 1 else 2)
      rw [if_pos (by decide : 1 % 2 = 1)]
      rfl
  | 2, h, h1, hp => by
      refine ⟨trivial, ?_⟩
      show run (altP (n := n) 2) (ladder 2 h) = altP (if 2 % 2 = 1 then 1 else 2)
      rw [if_neg (by decide : ¬ (2 % 2 = 1))]
      rfl
  | (a + 3), h, h1, hp => by
      have h1' : 1 ≤ a + 1 := by omega
      have hp' : (n - 1 - (a + 1)) % 2 = 0 := by omega
      have hle' : a + 1 ≤ n - 1 := by omega
      have hstep : ladder (a + 3) h = ladStep (a + 3) (by omega) h ++ ladder (a + 1) hle' := rfl
      have hpar : (a + 3) % 2 = (a + 1) % 2 := by omega
      have hgk : altP (n := n) (a + 3) ⟨2, by omega⟩ = false := by
        simp only [altP, altF]
        rw [if_pos (by omega)]
      have hgw : altP (n := n) (a + 3) ⟨n - 1, by omega⟩ = true := by
        simp only [altP, altF]
        rw [if_neg (by omega), hp]
        rfl
      have hL : VRun T (altP (a + 3)) (ladStep (a + 3) (by omega) h) (altP (a + 3 - 2)) :=
        VRun_ladStep T hn3 hmem hw hk (a + 3) (by omega) h (fun _ => hgk) (fun _ => hgw)
      have hsub : a + 3 - 2 = a + 1 := by omega
      rw [hsub] at hL
      have hR := VRun_ladder T hn3 hmem hw hk (a + 1) hle' h1' hp'
      rw [hstep, hpar]
      exact VRun.append hL hR

/-! ## The action set, the goal, and the assembly -/

theorem mem_acts (hn : 3 ≤ n) :
    (∀ (i : Fin (n - 1)) (c : Bool), aOP i c ∈ (P hn).acts) ∧
    (∀ c : Bool, wAct (by omega : 0 < n) c ∈ (P hn).acts) ∧ kAct hn ∈ (P hn).acts := by
  have key : ∀ x ∈ ({wAct (by omega : 0 < n) false, wAct (by omega : 0 < n) true, kAct hn}
      : Finset (Action (Fin n))), x ∈ (P hn).acts := by
    intro x hx
    unfold P
    simp only [Finset.mem_union]
    exact Or.inr hx
  refine ⟨?_, ?_, ?_⟩
  · intro i c
    cases c
    · exact (by unfold P; simp only [Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    · exact (by unfold P; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  · intro c
    cases c
    · exact key _ (by simp)
    · exact key _ (by simp)
  · exact key _ (by simp)

theorem goal_sat (hn : 3 ≤ n) (s : State (Fin n)) (h : ∀ i : Fin n, s i = glP n i) :
    ∀ l ∈ (P hn).goal, s.Sat l := by
  intro l hl
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hl
  rw [← hi]
  exact h i

/-! ## Lengths -/

theorem swp_length (p : ℕ) : ∀ (m : ℕ) (h : p + m ≤ n - 1) (b : Bool), (swp p m h b).length = m
  | 0, h, b => rfl
  | (m + 1), h, b => by
      have h1 : p + m ≤ n - 1 := by omega
      have hunf : swp p (m + 1) h b = swp p m h1 b ++ [aOP ⟨p + m, by omega⟩ b] := rfl
      rw [hunf, List.length_append, swp_length p m h1 b]
      rfl

theorem descR_length (v : ℕ → Bool) (s0 : ℕ) : ∀ (m : ℕ) (h : s0 + m ≤ n - 1),
    (descR v s0 m h).length = m
  | 0, h => rfl
  | (m + 1), h => by
      have h1 : s0 + m ≤ n - 1 := by omega
      have hunf : descR v s0 (m + 1) h
          = aOP ⟨s0 + m, by omega⟩ (v (s0 + m + 1)) :: descR v s0 m h1 := rfl
      rw [hunf, List.length_cons, descR_length v s0 m h1]

theorem ladStep_length (a : ℕ) (ha : 3 ≤ a) (hle : a ≤ n - 1) :
    (ladStep a ha hle).length = 2 * a - 3 := by
  have h1 : 0 + (a - 2) ≤ n - 1 := by omega
  have h2 : 0 + (a - 3) ≤ n - 1 := by omega
  simp only [ladStep, List.length_append, List.length_cons, List.length_nil, swp_length,
    Nat.add_zero]
  omega

theorem phase1_length (hn2 : 2 ≤ n) : (phase1 hn2).length = 2 * n - 1 := by
  have h1 : 0 + (n - 1) ≤ n - 1 := by omega
  have h2 : 0 + (n - 2) ≤ n - 1 := by omega
  simp only [phase1, List.length_append, List.length_cons, List.length_nil, swp_length,
    Nat.add_zero]
  omega

theorem waveE_length (hn : 6 ≤ n) : (waveE hn).length = 2 * n - 3 := by
  have h1 : (0 : ℕ) + (n - 1) ≤ n - 1 := by omega
  have h2 : 2 + (n - 3) ≤ n - 1 := by omega
  simp only [waveE, List.length_append, List.length_cons, List.length_nil, descR_length,
    Nat.add_zero]
  omega

theorem waveO_length (hn : 6 ≤ n) : (waveO hn).length = 2 * n - 6 := by
  have h1 : 2 + (n - 3) ≤ n - 1 := by omega
  have h2 : 3 + (n - 4) ≤ n - 1 := by omega
  simp only [waveO, List.length_append, List.length_cons, List.length_nil, descR_length,
    Nat.add_zero]
  omega

theorem ladder_length : ∀ (a : ℕ) (h : a ≤ n - 1), (ladder a h).length = ladlen a
  | 0, h => rfl
  | 1, h => rfl
  | 2, h => rfl
  | (k + 3), h => by
      have hle : k + 1 ≤ n - 1 := by omega
      have hunf : ladder (k + 3) h = ladStep (k + 3) (by omega) h ++ ladder (k + 1) hle := rfl
      rw [hunf, List.length_append, ladStep_length, ladder_length (k + 1) hle]
      rfl

theorem ladlen_odd (t : ℕ) : ladlen (2 * t + 1) = 2 * t * t + t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : ladlen (2 * (t + 1) + 1) = (2 * (2 * (t + 1) + 1) - 3) + ladlen (2 * t + 1) := by
      have e : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
      rw [e]; rfl
    rw [hstep, ih]
    have e2 : 2 * (2 * (t + 1) + 1) - 3 = 4 * t + 3 := by omega
    rw [e2]
    ring

theorem ladlen_even (t : ℕ) : ladlen (2 * t + 2) = 2 * t * t + 3 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : ladlen (2 * (t + 1) + 2) = (2 * (2 * (t + 1) + 2) - 3) + ladlen (2 * t + 2) := by
      have e : 2 * (t + 1) + 2 = (2 * t + 1) + 3 := by omega
      rw [e]; rfl
    rw [hstep, ih]
    have e2 : 2 * (2 * (t + 1) + 2) - 3 = 4 * t + 5 := by omega
    rw [e2]
    ring

/-! ## What this file proves for every `n`

The twisted-cycle action set of `P_n`, run from `0^n`, reaches the alternating state
`F T F T ... T` (`altP 1`) for even `n` and `F F T F T ... T` (`altP 2`) for odd `n` in
`2n-1 + ladlen (n-1)` steps -- the quadratic ladder phase.  The remaining gap to the
published goal of `P_n` is the two-stage wave, whose three pointwise identities are stated
(with the exact `altF` pattern arithmetic they need) in the swarm note; the machinery for
them (the `descR` wave lemma and `setB_ladstep`/`setB_ladfin`) is proved here.
-/

theorem P_ladder_even (u : ℕ) (hu : 2 ≤ u) :
    VRun (P (n := 2 * u + 2) (by omega)) (fun _ => false)
      (phase1 (n := 2 * u + 2) (by omega)
        ++ ladder (n := 2 * u + 2) (2 * u + 2 - 1) (by omega))
      (altP (n := 2 * u + 2) 1) := by
  obtain ⟨hmem, hw, hk⟩ := mem_acts (n := 2 * u + 2) (by omega)
  have h1 : VRun (P (n := 2 * u + 2) (by omega)) (fun _ => false)
      (phase1 (n := 2 * u + 2) (by omega)) (altP (n := 2 * u + 2) (2 * u + 2 - 1)) :=
    VRun_phase1 _ (by omega) (by omega) hmem hw hk
  have h2 : VRun (P (n := 2 * u + 2) (by omega)) (altP (n := 2 * u + 2) (2 * u + 2 - 1))
      (ladder (n := 2 * u + 2) (2 * u + 2 - 1) (by omega))
      (altP (n := 2 * u + 2) (if (2 * u + 2 - 1) % 2 = 1 then 1 else 2)) :=
    VRun_ladder _ (by omega) hmem hw hk (2 * u + 2 - 1) (by omega) (by omega) (by omega)
  rw [show (2 * u + 2 - 1) % 2 = 1 by omega] at h2
  exact VRun.append h1 h2

theorem P_ladder_odd (u : ℕ) (hu : 2 ≤ u) :
    VRun (P (n := 2 * u + 3) (by omega)) (fun _ => false)
      (phase1 (n := 2 * u + 3) (by omega)
        ++ ladder (n := 2 * u + 3) (2 * u + 3 - 1) (by omega))
      (altP (n := 2 * u + 3) 2) := by
  obtain ⟨hmem, hw, hk⟩ := mem_acts (n := 2 * u + 3) (by omega)
  have h1 : VRun (P (n := 2 * u + 3) (by omega)) (fun _ => false)
      (phase1 (n := 2 * u + 3) (by omega)) (altP (n := 2 * u + 3) (2 * u + 3 - 1)) :=
    VRun_phase1 _ (by omega) (by omega) hmem hw hk
  have h2 : VRun (P (n := 2 * u + 3) (by omega)) (altP (n := 2 * u + 3) (2 * u + 3 - 1))
      (ladder (n := 2 * u + 3) (2 * u + 3 - 1) (by omega))
      (altP (n := 2 * u + 3) (if (2 * u + 3 - 1) % 2 = 1 then 1 else 2)) :=
    VRun_ladder _ (by omega) hmem hw hk (2 * u + 3 - 1) (by omega) (by omega) (by omega)
  have hp : ¬ ((2 * u + 3 - 1) % 2 = 1) := by omega
  have e : (if (2 * u + 3 - 1) % 2 = 1 then (1:ℕ) else 2) = 2 := by rw [if_neg hp]
  rw [e] at h2
  exact VRun.append h1 h2

theorem P_ladder_length_odd (u : ℕ) (hu : 2 ≤ u) :
    (phase1 (n := 2 * u + 3) (by omega)
      ++ ladder (n := 2 * u + 3) (2 * u + 3 - 1) (by omega)).length
      = 2 * u * u + 7 * u + 5 := by
  have hbase : (ladder (n := 2 * u + 3) (2 * u + 3 - 1) (by omega)).length
      = ladlen (2 * u + 3 - 1) := ladder_length _ _
  have hlad : ladlen (2 * u + 3 - 1) = 2 * u * u + 3 * u := by
    rw [show 2 * u + 3 - 1 = 2 * u + 2 by omega]
    exact ladlen_even u
  simp only [List.length_append, phase1_length, hbase, hlad]
  omega

/-!
## Part 2.  The wave, and the all-`n` upper bound

`P_ladder_even`/`P_ladder_odd` leave the state `altP 1` (even `n`) or `altP 2` (odd `n`).
The wave rewrites the head of that alternating state into the goal pattern: a descending sweep
with the values of a fixed `ℕ`-pattern, a twist, and a second descending sweep.  Every pointwise
obligation is a parity identity between the patterns `altF 1`, `altF 2`, `altF 3`, `altF 4`.
-/

/-! ### Parity of the alternating pattern -/

theorem even?_succ (j : ℕ) : ((j + 1) % 2 == 0) = !(j % 2 == 0) := by
  have h := mod_two_succ j
  have h2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases h2 with h2 | h2
  · rw [h, h2]; rfl
  · rw [h, h2]; rfl

/-- Shifting the pattern down by one lifts its offset by one. -/
theorem altF_shift (a j : ℕ) (ha : 1 ≤ a) (h : a ≤ j) :
    altF a (j - 1) = altF (a + 1) j := by
  simp only [altF]
  by_cases hj : j = a
  · rw [if_pos (by omega : j - 1 < a), if_pos (by omega : j < a + 1)]
  · rw [if_neg (by omega : ¬ (j - 1 < a)), if_neg (by omega : ¬ (j < a + 1))]
    rw [show j - 1 - a = j - (a + 1) by omega]

/-- Consecutive values of `altF a` are complementary. -/
theorem altF_flip (a j : ℕ) (h : a ≤ j) : altF a (j + 1) = !altF a j := by
  simp only [altF]
  rw [if_neg (by omega : ¬ (j + 1 < a)), if_neg (by omega : ¬ (j < a))]
  rw [show j + 1 - a = (j - a) + 1 by omega]
  exact even?_succ (j - a)

theorem altF_self_neg (a j : ℕ) (h : a + 1 ≤ j) : altF a (j - 1) = !altF a j := by
  have h' : a ≤ j - 1 := by omega
  have hflip : altF a j = !altF a (j - 1) := by
    have hf := altF_flip a (j - 1) h'
    rwa [show j - 1 + 1 = j by omega] at hf
  rw [hflip]
  exact (Bool.not_not (altF a (j - 1))).symm

/-- Two whole steps down are two whole steps up, complemented. -/
theorem altF_neg_shift (a j : ℕ) (ha : 1 ≤ a) (h : a + 2 ≤ j) :
    altF (a + 2) j = !altF a (j - 1) := by
  have h1 : altF a (j - 1) = altF (a + 1) j := altF_shift a j ha (by omega)
  have h2 : altF (a + 1) j = !altF (a + 1) (j - 1) := by
    have hf := altF_flip (a + 1) (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at hf
  have h3 : altF (a + 1) (j - 1) = altF (a + 2) j := altF_shift (a + 1) j (by omega) (by omega)
  rw [h1, h2, h3]
  exact (Bool.not_not (altF (a + 2) j)).symm

/-! ### The two named patterns at the boundary -/

theorem vE_odd (u : ℕ) : vE (2 * u + 1) = false := by
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h; decide
  · simp only [vE, altF]
    rw [if_neg (by omega : ¬ (2 * u + 1 < 2))]
    rw [show (2 * u + 1 - 2) % 2 = 1 by omega]
    decide

theorem vO_even (u : ℕ) : vO (2 * u + 2) = false := by
  simp only [vO, altF]
  rw [if_neg (by omega : ¬ (2 * u + 2 < 2))]
  rw [show (2 * u + 2 - 2) % 2 = 0 by omega]
  decide

/-! ### The goal pattern at the two parities -/

theorem glF_even (u j : ℕ) :
    glF (2 * u + 2) j = ((j == 0) || (j == 2) || altF 3 j) := by
  have h : (2 * u + 2) % 2 = 0 := by omega
  simp [glF, h]

theorem glF_odd (u j : ℕ) :
    glF (2 * u + 3) j = ((j == 0) || (j == 2) || (j == 3) || altF 4 j) := by
  have h : (2 * u + 3) % 2 = 1 := by omega
  simp [glF, h]

theorem glF_even_of_three (u j : ℕ) (h : 3 ≤ j) :
    glF (2 * u + 2) j = altF 3 j := by
  rw [glF_even u j]
  have h0 : (j == 0) = false := by simp [show j ≠ 0 by omega]
  have h2 : (j == 2) = false := by simp [show j ≠ 2 by omega]
  rw [h0, h2]
  rfl

theorem glF_odd_of_four (u j : ℕ) (h : 4 ≤ j) :
    glF (2 * u + 3) j = altF 4 j := by
  rw [glF_odd u j]
  have h0 : (j == 0) = false := by simp [show j ≠ 0 by omega]
  have h2 : (j == 2) = false := by simp [show j ≠ 2 by omega]
  have h3 : (j == 3) = false := by simp [show j ≠ 3 by omega]
  rw [h0, h2, h3]
  rfl

/-! ### The three intermediate states of each wave -/

/-- State after the first descending sweep of the even wave. -/
def stA1 (n : ℕ) : State (Fin n) := fun i => if 0 < (i : ℕ) then vE (i : ℕ) else altP 1 i

/-- State after the twist of the even wave. -/
def stB1 (n : ℕ) : State (Fin n) := updB (stA1 n) 0 true

/-- State after the second descending sweep of the even wave (the goal). -/
def stC1 (n : ℕ) : State (Fin n) :=
  fun i => if 2 < (i : ℕ) then glF n (i : ℕ) else stB1 n i

/-- State after the first descending sweep of the odd wave. -/
def stA2 (n : ℕ) : State (Fin n) := fun i => if 2 < (i : ℕ) then vO (i : ℕ) else altP 2 i

/-- State after the twist of the odd wave. -/
def stB2 (n : ℕ) : State (Fin n) := updB (stA2 n) 0 true

/-- State after the second descending sweep of the odd wave (the goal). -/
def stC2 (n : ℕ) : State (Fin n) :=
  fun i => if 3 < (i : ℕ) then glF n (i : ℕ) else stB2 n i

theorem stA1_apply {n : ℕ} (i : Fin n) :
    stA1 n i = if 0 < (i : ℕ) then vE (i : ℕ) else altP 1 i := rfl

theorem stA2_apply {n : ℕ} (i : Fin n) :
    stA2 n i = if 2 < (i : ℕ) then vO (i : ℕ) else altP 2 i := rfl

theorem stB1_apply {n : ℕ} (i : Fin n) :
    stB1 n i = if (i : ℕ) = 0 then true else vE (i : ℕ) := by
  simp only [stB1, updB, stA1]
  by_cases h : (i : ℕ) = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_pos (by omega : 0 < (i : ℕ))]

theorem stB2_apply {n : ℕ} (i : Fin n) :
    stB2 n i = if (i : ℕ) = 0 then true else (if 2 < (i : ℕ) then vO (i : ℕ) else altP 2 i) := by
  simp only [stB2, updB, stA2]

theorem stA1_eq_vE {n : ℕ} (j : ℕ) (hj : j < n) (h : 0 < j) :
    stA1 n ⟨j, hj⟩ = vE j := by
  rw [stA1_apply, show ((⟨j, hj⟩ : Fin n) : ℕ) = j from rfl, if_pos h]

theorem stB1_eq_vE {n : ℕ} (j : ℕ) (hj : j < n) (h : j ≠ 0) :
    stB1 n ⟨j, hj⟩ = vE j := by
  rw [stB1_apply, show ((⟨j, hj⟩ : Fin n) : ℕ) = j from rfl, if_neg h]

theorem stA2_eq_vO {n : ℕ} (j : ℕ) (hj : j < n) (h : 2 < j) :
    stA2 n ⟨j, hj⟩ = vO j := by
  rw [stA2_apply, show ((⟨j, hj⟩ : Fin n) : ℕ) = j from rfl, if_pos h]

theorem stB2_eq_vO {n : ℕ} (j : ℕ) (hj : j < n) (h0 : j ≠ 0) (h : 2 < j) :
    stB2 n ⟨j, hj⟩ = vO j := by
  rw [stB2_apply, show ((⟨j, hj⟩ : Fin n) : ℕ) = j from rfl, if_neg h0, if_pos h]

theorem stA1_last (u : ℕ) :
    stA1 (2 * u + 2) ⟨2 * u + 2 - 1, by omega⟩ = false := by
  rw [stA1_eq_vE (2 * u + 2 - 1) (by omega) (by omega),
    show 2 * u + 2 - 1 = 2 * u + 1 by omega]
  exact vE_odd u

theorem stB1_last (u : ℕ) :
    stB1 (2 * u + 2) ⟨2 * u + 2 - 1, by omega⟩ = false := by
  rw [stB1_eq_vE (2 * u + 2 - 1) (by omega) (by omega),
    show 2 * u + 2 - 1 = 2 * u + 1 by omega]
  exact vE_odd u

theorem stA2_last (u : ℕ) (hu : 1 ≤ u) :
    stA2 (2 * u + 3) ⟨2 * u + 2, by omega⟩ = false := by
  rw [stA2_eq_vO (n := 2 * u + 3) (2 * u + 2) (by omega) (by omega)]
  exact vO_even u

theorem stB2_last (u : ℕ) (hu : 1 ≤ u) :
    stB2 (2 * u + 3) ⟨2 * u + 2, by omega⟩ = false := by
  rw [stB2_eq_vO (n := 2 * u + 3) (2 * u + 2) (by omega) (by omega) (by omega)]
  exact vO_even u

/-- After the two sweeps and the twist the state is the goal pattern (even `n`). -/
theorem stC1_eq_glP (u : ℕ) : stC1 (2 * u + 2) = glP (2 * u + 2) := by
  funext i
  obtain ⟨j, hj⟩ := i
  show (if 2 < j then glF (2 * u + 2) j else stB1 (2 * u + 2) ⟨j, hj⟩)
      = glF (2 * u + 2) j
  by_cases h : 2 < j
  · rw [if_pos h]
  · rw [if_neg h]
    have hj2 : j ≤ 2 := by omega
    rw [stB1_apply, show ((⟨j, hj⟩ : Fin (2 * u + 2)) : ℕ) = j from rfl]
    interval_cases j
    · rw [if_pos rfl, glF_even]; decide
    · rw [if_neg (by decide : ¬ ((1 : ℕ) = 0)), glF_even]; decide
    · rw [if_neg (by decide : ¬ ((2 : ℕ) = 0)), glF_even]; decide

/-- After the two sweeps and the twist the state is the goal pattern (odd `n`). -/
theorem stC2_eq_glP (u : ℕ) : stC2 (2 * u + 3) = glP (2 * u + 3) := by
  funext i
  obtain ⟨j, hj⟩ := i
  show (if 3 < j then glF (2 * u + 3) j else stB2 (2 * u + 3) ⟨j, hj⟩)
      = glF (2 * u + 3) j
  by_cases h : 3 < j
  · rw [if_pos h]
  · rw [if_neg h]
    have hj3 : j ≤ 3 := by omega
    rw [stB2_apply, show ((⟨j, hj⟩ : Fin (2 * u + 3)) : ℕ) = j from rfl]
    interval_cases j
    · rw [if_pos rfl, glF_odd]; decide
    · rw [if_neg (by decide : ¬ ((1 : ℕ) = 0)), if_neg (by decide : ¬ (2 < 1)),
        show altP (n := 2 * u + 3) 2 ⟨1, hj⟩ = false from rfl, glF_odd]; decide
    · rw [if_neg (by decide : ¬ ((2 : ℕ) = 0)), if_neg (by decide : ¬ (2 < 2)),
        show altP (n := 2 * u + 3) 2 ⟨2, hj⟩ = true from rfl, glF_odd]; decide
    · rw [if_neg (by decide : ¬ ((3 : ℕ) = 0)), if_pos (by decide : (2 : ℕ) < 3), glF_odd]; decide

/-! ### The wave runs -/

theorem VRun_waveE (u : ℕ) (hu : 2 ≤ u) :
    VRun (P (n := 2 * u + 2) (by omega)) (altP (n := 2 * u + 2) 1)
      (waveE (n := 2 * u + 2) (by omega)) (glP (2 * u + 2)) := by
  obtain ⟨hmem, hw, hk⟩ := mem_acts (n := 2 * u + 2) (by omega)
  -- the first descending sweep
  obtain ⟨hvA, hrA⟩ :=
    run_descR (P (n := 2 * u + 2) (by omega)) vE (altP (n := 2 * u + 2) 1) 0
      (2 * u + 2 - 1) (by omega) hmem
      (fun i hi => by omega)
      (fun j hj1 hj2 hj => by
        exact altF_shift 1 j (by omega) (by omega))
  -- the twist
  have hB : VRun (P (n := 2 * u + 2) (by omega)) (stA1 (2 * u + 2))
      [wAct (by omega) true] (stB1 (2 * u + 2)) :=
    VRun_w _ (by omega) _ true (hw true) (stA1_last u)
  -- the second descending sweep
  obtain ⟨hvC, hrC⟩ :=
    run_descR (P (n := 2 * u + 2) (by omega)) (glF (2 * u + 2)) (stB1 (2 * u + 2)) 2
      (2 * u + 2 - 3) (by omega) hmem
      (fun i hi => by omega)
      (fun j hj1 hj2 hj => by
        rw [stB1_apply, show ((⟨j - 1, hj⟩ : Fin (2 * u + 2)) : ℕ) = j - 1 from rfl]
        rw [if_neg (by omega : ¬ (j - 1 = 0))]
        exact Eq.trans (altF_shift 2 j (by omega) (by omega))
          (glF_even_of_three u j (by omega)).symm)
  have hAB : VRun (P (n := 2 * u + 2) (by omega)) (altP (n := 2 * u + 2) 1)
      (descR vE 0 (2 * u + 2 - 1) (by omega) ++ [wAct (by omega) true])
      (stB1 (2 * u + 2)) := VRun.append ⟨hvA, hrA⟩ hB
  have hABC : VRun (P (n := 2 * u + 2) (by omega)) (altP (n := 2 * u + 2) 1)
      (descR vE 0 (2 * u + 2 - 1) (by omega) ++ [wAct (by omega) true]
        ++ descR (glF (2 * u + 2)) 2 (2 * u + 2 - 3) (by omega))
      (stC1 (2 * u + 2)) := VRun.append hAB ⟨hvC, hrC⟩
  have hgl : run (altP (n := 2 * u + 2) 1)
      (descR vE 0 (2 * u + 2 - 1) (by omega) ++ [wAct (by omega) true]
        ++ descR (glF (2 * u + 2)) 2 (2 * u + 2 - 3) (by omega)) = glP (2 * u + 2) := by
    rw [hABC.2, stC1_eq_glP u]
  have hwk : waveE (n := 2 * u + 2) (by omega)
      = descR vE 0 (2 * u + 2 - 1) (by omega) ++ [wAct (by omega) true]
        ++ descR (glF (2 * u + 2)) 2 (2 * u + 2 - 3) (by omega) := by
    simp only [waveE]
  rw [hwk]
  exact ⟨hABC.1, hgl⟩

theorem VRun_waveO (u : ℕ) (hu : 2 ≤ u) :
    VRun (P (n := 2 * u + 3) (by omega)) (altP (n := 2 * u + 3) 2)
      (waveO (n := 2 * u + 3) (by omega)) (glP (2 * u + 3)) := by
  obtain ⟨hmem, hw, hk⟩ := mem_acts (n := 2 * u + 3) (by omega)
  obtain ⟨hvA, hrA⟩ :=
    run_descR (P (n := 2 * u + 3) (by omega)) vO (altP (n := 2 * u + 3) 2) 2
      (2 * u + 3 - 3) (by omega) hmem
      (fun i hi => by omega)
      (fun j hj1 hj2 hj => by
        exact altF_self_neg 2 j (by omega))
  have hB : VRun (P (n := 2 * u + 3) (by omega)) (stA2 (2 * u + 3))
      [wAct (by omega) true] (stB2 (2 * u + 3)) :=
    VRun_w _ (by omega) _ true (hw true) (stA2_last u (by omega))
  obtain ⟨hvC, hrC⟩ :=
    run_descR (P (n := 2 * u + 3) (by omega)) (glF (2 * u + 3)) (stB2 (2 * u + 3)) 3
      (2 * u + 3 - 4) (by omega) hmem
      (fun i hi => by omega)
      (fun j hj1 hj2 hj => by
        rw [stB2_apply, show ((⟨j - 1, hj⟩ : Fin (2 * u + 3)) : ℕ) = j - 1 from rfl]
        rw [if_neg (by omega : ¬ (j - 1 = 0)), if_pos (by omega : 2 < j - 1)]
        exact Eq.trans (altF_neg_shift 2 j (by omega) (by omega)).symm
          (glF_odd_of_four u j (by omega)).symm)
  have hAB : VRun (P (n := 2 * u + 3) (by omega)) (altP (n := 2 * u + 3) 2)
      (descR vO 2 (2 * u + 3 - 3) (by omega) ++ [wAct (by omega) true])
      (stB2 (2 * u + 3)) := VRun.append ⟨hvA, hrA⟩ hB
  have hABC : VRun (P (n := 2 * u + 3) (by omega)) (altP (n := 2 * u + 3) 2)
      (descR vO 2 (2 * u + 3 - 3) (by omega) ++ [wAct (by omega) true]
        ++ descR (glF (2 * u + 3)) 3 (2 * u + 3 - 4) (by omega))
      (stC2 (2 * u + 3)) := VRun.append hAB ⟨hvC, hrC⟩
  have hgl : run (altP (n := 2 * u + 3) 2)
      (descR vO 2 (2 * u + 3 - 3) (by omega) ++ [wAct (by omega) true]
        ++ descR (glF (2 * u + 3)) 3 (2 * u + 3 - 4) (by omega)) = glP (2 * u + 3) := by
    rw [hABC.2, stC2_eq_glP u]
  have hwk : waveO (n := 2 * u + 3) (by omega)
      = descR vO 2 (2 * u + 3 - 3) (by omega) ++ [wAct (by omega) true]
        ++ descR (glF (2 * u + 3)) 3 (2 * u + 3 - 4) (by omega) := by
    simp only [waveO]
  rw [hwk]
  exact ⟨hABC.1, hgl⟩

/-! ### The plans solve `P_n`, and their length is `(n^2 + 5n)/2 - 3` or `- 7` -/

theorem VRun_planE (u : ℕ) (hu : 2 ≤ u) :
    VRun (P (n := 2 * u + 2) (by omega)) (fun _ => false)
      (planE (n := 2 * u + 2) (by omega)) (glP (2 * u + 2)) :=
  VRun.append (P_ladder_even u hu) (VRun_waveE u hu)

theorem VRun_planO (u : ℕ) (hu : 2 ≤ u) :
    VRun (P (n := 2 * u + 3) (by omega)) (fun _ => false)
      (planO (n := 2 * u + 3) (by omega)) (glP (2 * u + 3)) :=
  VRun.append (P_ladder_odd u hu) (VRun_waveO u hu)

theorem P_solves_even (u : ℕ) (hu : 2 ≤ u) :
    (P (n := 2 * u + 2) (by omega)).Solves (planE (n := 2 * u + 2) (by omega)) := by
  obtain ⟨hv, hr⟩ := VRun_planE u hu
  exact ⟨hv, goal_sat (n := 2 * u + 2) (by omega) _ (fun i => congrFun hr i)⟩

theorem P_solves_odd (u : ℕ) (hu : 2 ≤ u) :
    (P (n := 2 * u + 3) (by omega)).Solves (planO (n := 2 * u + 3) (by omega)) := by
  obtain ⟨hv, hr⟩ := VRun_planO u hu
  exact ⟨hv, goal_sat (n := 2 * u + 3) (by omega) _ (fun i => congrFun hr i)⟩

theorem planE_len (u : ℕ) (hu : 2 ≤ u) :
    (planE (n := 2 * u + 2) (by omega)).length = 2 * u * u + 9 * u + 4 := by
  have h0 : (planE (n := 2 * u + 2) (by omega)).length
      = (phase1 (n := 2 * u + 2) (by omega)).length
        + (ladder (n := 2 * u + 2) (2 * u + 2 - 1) (by omega)).length
        + (waveE (n := 2 * u + 2) (by omega)).length := by
    simp only [planE, List.length_append]
  have h1 : (phase1 (n := 2 * u + 2) (by omega)).length = 2 * (2 * u + 2) - 1 :=
    phase1_length (by omega)
  have h2 : (waveE (n := 2 * u + 2) (by omega)).length = 2 * (2 * u + 2) - 3 :=
    waveE_length (by omega)
  have h3 : (ladder (n := 2 * u + 2) (2 * u + 2 - 1) (by omega)).length
      = ladlen (2 * u + 2 - 1) := ladder_length _ _
  have h4 : ladlen (2 * u + 2 - 1) = 2 * u * u + u := by
    rw [show 2 * u + 2 - 1 = 2 * u + 1 by omega]
    exact ladlen_odd u
  rw [h0, h1, h2, h3, h4]
  omega

theorem planO_len (u : ℕ) (hu : 2 ≤ u) :
    (planO (n := 2 * u + 3) (by omega)).length = 2 * u * u + 11 * u + 5 := by
  have h0 : (planO (n := 2 * u + 3) (by omega)).length
      = (phase1 (n := 2 * u + 3) (by omega)).length
        + (ladder (n := 2 * u + 3) (2 * u + 3 - 1) (by omega)).length
        + (waveO (n := 2 * u + 3) (by omega)).length := by
    simp only [planO, List.length_append]
  have h1 : (phase1 (n := 2 * u + 3) (by omega)).length = 2 * (2 * u + 3) - 1 :=
    phase1_length (by omega)
  have h2 : (waveO (n := 2 * u + 3) (by omega)).length = 2 * (2 * u + 3) - 6 :=
    waveO_length (by omega)
  have h3 : (ladder (n := 2 * u + 3) (2 * u + 3 - 1) (by omega)).length
      = ladlen (2 * u + 3 - 1) := ladder_length _ _
  have h4 : ladlen (2 * u + 3 - 1) = 2 * u * u + 3 * u := by
    rw [show 2 * u + 3 - 1 = 2 * u + 2 by omega]
    exact ladlen_even u
  rw [h0, h1, h2, h3, h4]
  omega

end PnAll

namespace PnAll

/-- **Every even `n = 2u+2`, `u >= 2`: `minLen(P_n) <= 2u^2 + 9u + 4 = (n^2 + 5n)/2 - 3`.** -/
theorem minLen_even (u : ℕ) (hu : 2 ≤ u) :
    Witness.minLen (P (n := 2 * u + 2) (by omega)) ≤ 2 * u * u + 9 * u + 4 := by
  have h := Witness.minLen_le (P_solves_even u hu)
  rw [planE_len u hu] at h
  exact h

/-- **Every odd `n = 2u+3`, `u >= 2`: `minLen(P_n) <= 2u^2 + 11u + 5 = (n^2 + 5n)/2 - 7`.** -/
theorem minLen_odd (u : ℕ) (hu : 2 ≤ u) :
    Witness.minLen (P (n := 2 * u + 3) (by omega)) ≤ 2 * u * u + 11 * u + 5 := by
  have h := Witness.minLen_le (P_solves_odd u hu)
  rw [planO_len u hu] at h
  exact h

/-- The same bound with the constant `6` cleared: `2 minLen <= n^2 + 5n - 6` at `n = 2u+2`. -/
theorem two_mul_minLen_even (u : ℕ) (hu : 2 ≤ u) :
    2 * Witness.minLen (P (n := 2 * u + 2) (by omega))
      ≤ (2 * u + 2) * (2 * u + 2) + 5 * (2 * u + 2) - 6 := by
  have h := minLen_even u hu
  have e : (2 * u + 2) * (2 * u + 2) + 5 * (2 * u + 2)
      = 2 * (2 * u * u + 9 * u + 4) + 6 := by ring
  omega

/-- The same bound with the constant `14` cleared: `2 minLen <= n^2 + 5n - 14` at `n = 2u+3`. -/
theorem two_mul_minLen_odd (u : ℕ) (hu : 2 ≤ u) :
    2 * Witness.minLen (P (n := 2 * u + 3) (by omega))
      ≤ (2 * u + 3) * (2 * u + 3) + 5 * (2 * u + 3) - 14 := by
  have h := minLen_odd u hu
  have e : (2 * u + 3) * (2 * u + 3) + 5 * (2 * u + 3)
      = 2 * (2 * u * u + 11 * u + 5) + 14 := by ring
  omega

/-- Division-free form of the sharpened target: `2 minLen <= n(n+5)` at `n = 2u+2`. -/
theorem two_mul_minLen_le_even (u : ℕ) (hu : 2 ≤ u) :
    2 * Witness.minLen (P (n := 2 * u + 2) (by omega)) ≤ (2 * u + 2) * (2 * u + 2 + 5) := by
  have h := two_mul_minLen_even u hu
  have e : (2 * u + 2) * (2 * u + 2) + 5 * (2 * u + 2)
      = (2 * u + 2) * (2 * u + 2 + 5) := by ring
  omega

/-- Division-free form of the sharpened target: `2 minLen <= n(n+5)` at `n = 2u+3`. -/
theorem two_mul_minLen_le_odd (u : ℕ) (hu : 2 ≤ u) :
    2 * Witness.minLen (P (n := 2 * u + 3) (by omega)) ≤ (2 * u + 3) * (2 * u + 3 + 5) := by
  have h := two_mul_minLen_odd u hu
  have e : (2 * u + 3) * (2 * u + 3) + 5 * (2 * u + 3)
      = (2 * u + 3) * (2 * u + 3 + 5) := by ring
  omega

end PnAll

end Strips11

#print axioms Strips11.PnAll.P_ladder_even
#print axioms Strips11.PnAll.P_ladder_odd
#print axioms Strips11.PnAll.VRun_waveE
#print axioms Strips11.PnAll.VRun_waveO
#print axioms Strips11.PnAll.P_solves_even
#print axioms Strips11.PnAll.P_solves_odd
#print axioms Strips11.PnAll.minLen_even
#print axioms Strips11.PnAll.minLen_odd
#print axioms Strips11.PnAll.two_mul_minLen_even
#print axioms Strips11.PnAll.two_mul_minLen_odd
#print axioms Strips11.PnAll.two_mul_minLen_le_even
#print axioms Strips11.PnAll.two_mul_minLen_le_odd
