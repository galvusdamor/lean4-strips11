import StripsOneOne.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# A certified check of the flip-count step of the LLM appendix of arXiv 2602.08708

The appendix argues: between two flips of a variable  some other subplan needs the opposite
polarity of , "there are at most 2n literals that might need v's state change", hence every
variable flips O(n) times.  The inference needs the needs to be charged injectively to literals,
which would give at most  flips.

 (standard axioms) turns a distance labelling  and a flip labelling  into a
lower bound  on the length of every plan and a lower bound  on the flips of  in every plan
of length .  For the engine instance with track length 4 (, HANDOFF §16) the labelling
is checked over all 512 states (): every plan has length ≥ 65, and every plan of
length 65 (every shortest plan) flips variable 4 at least 23 > 2·9 + 1 times
().  So the injective charging in the appendix is false.  (Flips still
grow linearly in this family, 4n − 13, so "O(n)" itself is not refuted, only its argument.)

This file is not imported by ; its instance check uses .
-/

namespace STRIPS.OneOne

variable {n : ℕ}

open Classical in
/-- The number of steps of , executed from , that change the value of . -/
noncomputable def flips (v : Fin n) : State n → List (Act n) → ℕ
  | _, [] => 0
  | s, a :: π => (if (v ∈ a.apply s ↔ v ∈ s) then 0 else 1) + flips v (a.apply s) π

open Classical in
lemma exec_bounds {T : Task n} (v : Fin n) (φ ψ : State n → ℕ)
    (hstep : ∀ a ∈ T.acts, ∀ s, a.pre.Holds s → φ (a.apply s) ≤ φ s + 1)
    (hflip : ∀ a ∈ T.acts, ∀ s, a.pre.Holds s → φ (a.apply s) = φ s + 1 →
      ψ (a.apply s) ≤ ψ s + (if (v ∈ a.apply s ↔ v ∈ s) then 0 else 1)) :
    ∀ {s π s'}, T.Exec s π s' → φ s' ≤ φ s + π.length ∧
      (φ s' = φ s + π.length → ψ s' ≤ ψ s + flips v s π) := by
  intro s π s' h
  induction h with
  | nil s => simp [flips]
  | @cons a s as s' ha hp _ ih =>
    have h1 := hstep a ha s hp
    refine ⟨by simp only [List.length_cons]; omega, fun heq => ?_⟩
    simp only [List.length_cons] at heq
    have e1 : φ (a.apply s) = φ s + 1 := by omega
    have e2 : φ s' = φ (a.apply s) + as.length := by omega
    have := ih.2 e2
    have := hflip a ha s hp e1
    simp only [flips]
    omega

open Classical in
/-- **Certificate theorem.** -/
theorem bounds_of_cert (T : Task n) (v : Fin n) (D F : ℕ) (φ ψ : State n → ℕ)
    (h0 : φ T.init = 0) (h0' : ψ T.init = 0)
    (hstep : ∀ a ∈ T.acts, ∀ s, a.pre.Holds s → φ (a.apply s) ≤ φ s + 1)
    (hflip : ∀ a ∈ T.acts, ∀ s, a.pre.Holds s → φ (a.apply s) = φ s + 1 →
      ψ (a.apply s) ≤ ψ s + (if (v ∈ a.apply s ↔ v ∈ s) then 0 else 1))
    (hgoal : ∀ s, (∀ l ∈ T.goal, l.Holds s) → D ≤ φ s)
    (hgoalF : ∀ s, (∀ l ∈ T.goal, l.Holds s) → φ s = D → F ≤ ψ s) :
    ∀ π, T.IsPlan π → D ≤ π.length ∧ (π.length = D → F ≤ flips v T.init π) := by
  rintro π ⟨s', hex, hg⟩
  obtain ⟨b1, b2⟩ := exec_bounds v φ ψ hstep hflip hex
  have := hgoal s' hg
  refine ⟨by omega, fun hlen => ?_⟩
  have := b2 (by omega)
  have := hgoalF s' hg (by omega)
  omega

/-! ### Finite states -/

/--  on finite sets. -/
def applyF (a : Act n) (t : Finset (Fin n)) : Finset (Fin n) :=
  if a.eff.2 then insert a.eff.1 t else t.erase a.eff.1

lemma coe_applyF (a : Act n) (t : Finset (Fin n)) : (↑(applyF a t) : Set (Fin n)) = a.apply ↑t := by
  unfold applyF Act.apply; split <;> simp

/--  on finite sets. -/
def holdsF (l : Lit n) (t : Finset (Fin n)) : Bool := decide (l.1 ∈ t) == l.2

lemma holds_coe_iff (l : Lit n) (t : Finset (Fin n)) : l.Holds ↑t ↔ holdsF l t = true := by
  rcases l with ⟨v, b⟩; cases b <;> simp [Lit.Holds, holdsF]

/-! ### The engine instance with track length 4 -/

/-- The actions (hub variables 0–4, track variables 5–8). -/
def engineActs : List (Act 9) := [⟨(2, true), (0, false)⟩, ⟨(1, true), (4, true)⟩, ⟨(4, true), (2, false)⟩, ⟨(3, true), (4, false)⟩, ⟨(4, true), (1, true)⟩, ⟨(0, false), (4, false)⟩, ⟨(4, false), (1, false)⟩, ⟨(2, false), (4, true)⟩, ⟨(4, false), (2, true)⟩, ⟨(2, true), (3, true)⟩, ⟨(1, false), (0, true)⟩, ⟨(1, false), (3, false)⟩, ⟨(0, true), (5, true)⟩, ⟨(3, false), (5, false)⟩, ⟨(5, false), (6, false)⟩, ⟨(5, true), (6, true)⟩, ⟨(6, false), (7, false)⟩, ⟨(6, true), (7, true)⟩, ⟨(7, false), (8, false)⟩, ⟨(7, true), (8, true)⟩]

/-- The goal literals. -/
def engineGoal : List (Lit 9) := [(0, true), (1, true), (2, true), (3, true), (4, true), (5, false), (6, true), (7, false), (8, true)]

/-- The task: all variables initially false. -/
def engine9 : Task 9 where
  acts := {a | a ∈ engineActs}
  init := ∅
  goal := engineGoal.toFinset
  goal_consistent := by decide

/-- Encoding of a finite state as a number. -/
def encF (t : Finset (Fin 9)) : ℕ :=
  (List.finRange 9).foldl (fun acc i => if i ∈ t then acc + 2 ^ (i : ℕ) else acc) 0

/-- Breadth-first distances from the initial state (1000 = unreachable). -/
def phiTab : List ℕ := [0,1,3,1000,1,2,4,1000,9,10,8,13,2,3,5,14,1,2,2,3,1000,1000,5,1000,10,11,7,12,1000,1000,6,15,21,2,24,1000,4,3,25,1000,20,11,19,14,5,4,16,15,22,3,23,4,1000,1000,26,1000,21,12,18,13,1000,1000,17,16,23,4,26,1000,6,5,27,1000,32,33,31,36,7,6,28,37,24,5,25,6,1000,1000,28,1000,33,34,30,35,1000,1000,29,38,22,3,25,1000,5,4,26,1000,21,12,20,15,6,5,17,16,23,4,24,5,1000,1000,27,1000,22,13,19,14,1000,1000,18,17,25,6,28,1000,8,7,29,1000,34,35,33,38,9,8,30,39,26,7,27,8,1000,1000,30,1000,35,36,32,37,1000,1000,31,40,46,7,49,1000,9,8,50,1000,45,36,44,39,10,9,41,40,47,8,48,9,1000,1000,51,1000,46,37,43,38,1000,1000,42,41,24,5,27,1000,7,6,28,1000,33,34,32,37,8,7,29,38,25,6,26,7,1000,1000,29,1000,34,35,31,36,1000,1000,30,39,23,4,26,1000,6,5,27,1000,22,13,21,16,7,6,18,17,24,5,25,6,1000,1000,28,1000,23,14,20,15,1000,1000,19,18,27,8,30,1000,10,9,31,1000,36,37,35,40,11,10,32,41,28,9,29,10,1000,1000,32,1000,37,38,34,39,1000,1000,33,42,48,9,51,1000,11,10,52,1000,47,38,46,41,12,11,43,42,49,10,50,11,1000,1000,53,1000,48,39,45,40,1000,1000,44,43,50,11,53,1000,13,12,54,1000,59,60,58,63,14,13,55,64,51,12,52,13,1000,1000,55,1000,60,61,57,62,1000,1000,56,65,49,10,52,1000,12,11,53,1000,48,39,47,42,13,12,44,43,50,11,51,12,1000,1000,54,1000,49,40,46,41,1000,1000,45,44,26,7,29,1000,9,8,30,1000,35,36,34,39,10,9,31,40,27,8,28,9,1000,1000,31,1000,36,37,33,38,1000,1000,32,41,47,8,50,1000,10,9,51,1000,46,37,45,40,11,10,42,41,48,9,49,10,1000,1000,52,1000,47,38,44,39,1000,1000,43,42,25,6,28,1000,8,7,29,1000,34,35,33,38,9,8,30,39,26,7,27,8,1000,1000,30,1000,35,36,32,37,1000,1000,31,40,24,5,27,1000,7,6,28,1000,23,14,22,17,8,7,19,18,25,6,26,7,1000,1000,29,1000,24,15,21,16,1000,1000,20,19]

/-- Fewest flips of variable 4 on a shortest path from the initial state. -/
def psiTab : List ℕ := [0,0,2,0,0,0,2,0,4,4,4,6,0,0,2,6,1,1,1,1,0,0,3,0,5,5,3,5,0,0,3,7,8,0,10,0,0,0,10,0,8,4,8,6,0,0,6,6,9,1,9,1,0,0,11,0,9,5,7,5,0,0,7,7,8,0,10,0,0,0,10,0,12,12,12,14,0,0,10,14,9,1,9,1,0,0,11,0,13,13,11,13,0,0,11,15,8,0,10,0,0,0,10,0,8,4,8,6,0,0,6,6,9,1,9,1,0,0,11,0,9,5,7,5,0,0,7,7,8,0,10,0,0,0,10,0,12,12,12,14,0,0,10,14,9,1,9,1,0,0,11,0,13,13,11,13,0,0,11,15,16,0,18,0,0,0,18,0,16,12,16,14,0,0,14,14,17,1,17,1,0,0,19,0,17,13,15,13,0,0,15,15,8,0,10,0,0,0,10,0,12,12,12,14,0,0,10,14,9,1,9,1,0,0,11,0,13,13,11,13,0,0,11,15,8,0,10,0,0,0,10,0,8,4,8,6,0,0,6,6,9,1,9,1,0,0,11,0,9,5,7,5,0,0,7,7,8,0,10,0,0,0,10,0,12,12,12,14,0,0,10,14,9,1,9,1,0,0,11,0,13,13,11,13,0,0,11,15,16,0,18,0,0,0,18,0,16,12,16,14,0,0,14,14,17,1,17,1,0,0,19,0,17,13,15,13,0,0,15,15,16,0,18,0,0,0,18,0,20,20,20,22,0,0,18,22,17,1,17,1,0,0,19,0,21,21,19,21,0,0,19,23,16,0,18,0,0,0,18,0,16,12,16,14,0,0,14,14,17,1,17,1,0,0,19,0,17,13,15,13,0,0,15,15,8,0,10,0,0,0,10,0,12,12,12,14,0,0,10,14,9,1,9,1,0,0,11,0,13,13,11,13,0,0,11,15,16,0,18,0,0,0,18,0,16,12,16,14,0,0,14,14,17,1,17,1,0,0,19,0,17,13,15,13,0,0,15,15,8,0,10,0,0,0,10,0,12,12,12,14,0,0,10,14,9,1,9,1,0,0,11,0,13,13,11,13,0,0,11,15,8,0,10,0,0,0,10,0,8,4,8,6,0,0,6,6,9,1,9,1,0,0,11,0,9,5,7,5,0,0,7,7]

def φF (t : Finset (Fin 9)) : ℕ := phiTab.getD (encF t) 1000
def ψF (t : Finset (Fin 9)) : ℕ := psiTab.getD (encF t) 0

def goalF (t : Finset (Fin 9)) : Bool := engineGoal.all (fun l => holdsF l t)

theorem check_init : φF ∅ = 0 ∧ ψF ∅ = 0 := by native_decide

theorem check_step : ∀ a ∈ engineActs, ∀ t : Finset (Fin 9), holdsF a.pre t = true →
    φF (applyF a t) ≤ φF t + 1 := by native_decide

theorem check_flip : ∀ a ∈ engineActs, ∀ t : Finset (Fin 9), holdsF a.pre t = true →
    φF (applyF a t) = φF t + 1 →
      ψF (applyF a t) ≤ ψF t + (if decide ((4 : Fin 9) ∈ applyF a t) = decide ((4 : Fin 9) ∈ t)
        then 0 else 1) := by native_decide

theorem check_goal : ∀ t : Finset (Fin 9), goalF t = true → 65 ≤ φF t := by native_decide

theorem check_goalF : ∀ t : Finset (Fin 9), goalF t = true → φF t = 65 → 23 ≤ ψF t := by
  native_decide

open Classical in
/-- A state as a finite set. -/
noncomputable def toF (s : State 9) : Finset (Fin 9) := Finset.univ.filter (· ∈ s)

open Classical in
lemma coe_toF (s : State 9) : (↑(toF s) : Set (Fin 9)) = s := by ext; simp [toF]

open Classical in
lemma toF_coe (t : Finset (Fin 9)) : toF ↑t = t := by ext; simp [toF]

open Classical in
/-- **Every plan of the engine instance has length ≥ 65, and every plan of length 65 flips
variable 4 at least 23 > 2·9 + 1 times.** -/
theorem engine9_shortest_flips :
    ∀ π, engine9.IsPlan π → 65 ≤ π.length ∧ (π.length = 65 → 23 ≤ flips 4 engine9.init π) := by
  have hset : ∀ s : State 9, s = ↑(toF s) := fun s => (coe_toF s).symm
  refine bounds_of_cert engine9 4 65 23 (fun s => φF (toF s)) (fun s => ψF (toF s))
    ?_ ?_ ?_ ?_ ?_ ?_
  · have : toF (engine9.init) = ∅ := by ext; simp [toF, engine9]
    simp only [this]; exact check_init.1
  · have : toF (engine9.init) = ∅ := by ext; simp [toF, engine9]
    simp only [this]; exact check_init.2
  · intro a ha s hp
    rw [hset s, holds_coe_iff] at hp
    rw [hset s, ← coe_applyF, toF_coe, toF_coe]
    exact check_step a ha _ hp
  · intro a ha s hp heq
    rw [hset s, holds_coe_iff] at hp
    rw [hset s, ← coe_applyF, toF_coe, toF_coe] at heq ⊢
    have hc' := check_flip a ha _ hp heq
    simp only [Finset.mem_coe]
    by_cases hc : ((4 : Fin 9) ∈ applyF a (toF s) ↔ (4 : Fin 9) ∈ toF s)
    · rw [ite_eq_left hc]; rw [ite_eq_left (decide_eq_decide.2 hc)] at hc'; exact hc'
    · rw [ite_eq_right hc]; rw [ite_eq_right (fun h => hc (decide_eq_decide.1 h))] at hc'; exact hc'
  · intro s hg
    rw [hset s, toF_coe]
    apply check_goal
    simp only [goalF, List.all_eq_true]
    intro l hl
    rw [← holds_coe_iff, ← hset s]
    exact hg l (List.mem_toFinset.2 hl)
  · intro s hg heq
    rw [hset s, toF_coe] at heq ⊢
    apply check_goalF _ _ heq
    simp only [goalF, List.all_eq_true]
    intro l hl
    rw [← holds_coe_iff, ← hset s]
    exact hg l (List.mem_toFinset.2 hl)

end STRIPS.OneOne
