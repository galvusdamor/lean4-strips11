/-
  VERTEX COVER REDUCES TO ACYCLIC-`D` STRIPS-1-1: **the optimum is NP-hard** in the acyclic class
  (swarm smw53tdna, member m7; addendum 162).

  For a finite graph `G = (V,E)` build the task `T_G` with `D` ACYCLIC: a source `s`, actions
  `s=0 -> v_u:=1` for every vertex `u`, actions `v_u=1 -> e_f:=1` for every incidence, and goal = all
  edge dials 1.  Then

      minLen (T_G) = |E| + tau(G),        tau = minimum vertex cover,
      VCRed.cover_of_solves :  the set of vertices whose dials a solving plan writes is a cover;
      VCRed.lower           :  |E| + tau(G) <= minLen (T_G);
      VCRed.minLen_three    :  the triangle has minLen = 5  (= 3 edges + tau = 2).

  **What this does and does not say.**  Computing `minLen` (or deciding `minLen <= T`) for acyclic-`D`
  STRIPS-1-1 is NP-hard -- a statement about the OPTIMUM.  It is fully consistent with `PolyPlans` and
  with plan existence being easy: every `T_G` is solvable and `minLen <= |E| + n <= n^2 + n`.  What it
  does establish is that (i) no polynomial-time algorithm computes `minLen` in this class unless P = NP,
  so **any length bound must be non-constructive** and exact extremal search is necessarily exponential;
  and (ii) the decision "minLen <= T" is NP-complete in a class where plan existence is trivial.  The two
  must never be conflated.

  Verified by the member on all 1094 nonempty graphs with at most 5 vertices (`minLen = |E| + tau`) and
  on C_3..C_7 -- computation, not proof.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Sum2

set_option linter.unusedSectionVars false

namespace Strips11
namespace VCRed

variable {V E : Type}
variable [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Variables of the gadget. -/
abbrev GVar (V E : Type) := Option (Sum V E)

/-- The frozen source. -/
def srcV : GVar V E := none

/-- The dial of a vertex. -/
def vdV (u : V) : GVar V E := some (Sum.inl u)

/-- The dial of an edge. -/
def edV (f : E) : GVar V E := some (Sum.inr f)

/-- All variables start `false`. -/
def ginit : State (GVar V E) := fun _ => false

variable (ends : E → V × V)

/-- `s=0 -> v_u:=1`. -/
def srcAct (u : V) : Action (GVar V E) := ⟨⟨srcV, false⟩, ⟨vdV u, true⟩⟩

/-- `v_u=1 -> e_f:=1`. -/
def incAct (f : E) (u : V) : Action (GVar V E) := ⟨⟨vdV u, true⟩, ⟨edV f, true⟩⟩

/-- The action set of the gadget. -/
def acts : Finset (Action (GVar V E)) :=
  (Finset.univ.image (fun u => srcAct u)) ∪
  (Finset.univ.biUnion (fun f => ({incAct f (ends f).1, incAct f (ends f).2} : Finset _)))

/-- The goal: every edge dial is `true`. -/
def goal : Finset (Lit (GVar V E)) :=
  Finset.univ.image (fun f => (⟨edV f, true⟩ : Lit (GVar V E)))

/-- The gadget task. -/
def T : Task (GVar V E) := ⟨ginit, goal, acts ends⟩

/-! ### Structure of the action set -/

theorem mem_acts_iff {a : Action (GVar V E)} :
    a ∈ acts ends ↔
      (∃ u, a = srcAct u) ∨
      (∃ f u, a = incAct f u ∧ (u = (ends f).1 ∨ u = (ends f).2)) := by
  unfold acts
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (⟨u, -, rfl⟩ | ⟨f, -, hf⟩)
    · exact Or.inl ⟨u, rfl⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Or.inr ⟨f, (ends f).1, rfl, Or.inl rfl⟩
      · exact Or.inr ⟨f, (ends f).2, rfl, Or.inr rfl⟩
  · rintro (⟨u, rfl⟩ | ⟨f, u, rfl, hu⟩)
    · exact Or.inl ⟨u, Finset.mem_univ u, rfl⟩
    · refine Or.inr ⟨f, Finset.mem_univ f, ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-! ### Written variables -/

/-- The set of variables written by a plan. -/
def wvars (π : List (Action (GVar V E))) : Finset (GVar V E) :=
  (π.map (fun a => a.eff.var)).toFinset

/-- The written vertex dials whose vertex is written. -/
def U (π : List (Action (GVar V E))) : Finset V :=
  Finset.univ.filter (fun u : V => vdV u ∈ wvars π)

theorem wvars_cons (a : Action (GVar V E)) (t : List (Action (GVar V E))) :
    wvars (a :: t) = {a.eff.var} ∪ wvars t := by
  unfold wvars
  rw [List.map_cons, List.toFinset_cons, Finset.singleton_union]

/-! ### Two invariants along a plan -/

/-- Every variable that is currently `true` has been written. -/
def Pset (s : State (GVar V E)) (W : Finset (GVar V E)) : Prop :=
  ∀ v, s v = true → v ∈ W

/-- Every edge dial that is currently `true` has an endpoint dial in `W`. -/
def Pedge (ends : E → V × V) (s : State (GVar V E)) (W : Finset (GVar V E)) : Prop :=
  ∀ f, s (edV f) = true → (vdV (ends f).1 ∈ W ∨ vdV (ends f).2 ∈ W)

theorem step_Pset {s : State (GVar V E)} {W : Finset (GVar V E)} {a : Action (GVar V E)}
    (h : Pset s W) : Pset (step s a) (W ∪ {a.eff.var}) := by
  intro v hv
  rw [step, State.set] at hv
  by_cases h1 : v = a.eff.var
  · rw [if_pos h1] at hv
    rw [h1]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · rw [if_neg h1] at hv
    exact Finset.mem_union_left _ (h v hv)

theorem step_Pedge {s : State (GVar V E)} {W : Finset (GVar V E)} {a : Action (GVar V E)}
    (ha : a ∈ acts ends) (hpre : s.Sat a.pre) (hps : Pset s W) (hpe : Pedge ends s W) :
    Pedge ends (step s a) (W ∪ {a.eff.var}) := by
  intro f hf
  rw [step, State.set] at hf
  by_cases h1 : edV f = a.eff.var
  · rw [if_pos h1] at hf
    rcases mem_acts_iff ends (a := a) |>.1 ha with ⟨u, rfl⟩ | ⟨f', u, rfl, hu⟩
    · exact absurd h1 (by simp [srcAct, edV, vdV])
    · have hff : f' = f := by
        simp only [incAct, edV, Option.some.injEq, Sum.inr.injEq] at h1
        exact h1.symm
      subst hff
      have htrue : s (vdV u) = true := hpre
      have hW : vdV u ∈ W := hps _ htrue
      rcases hu with rfl | rfl
      · exact Or.inl (Finset.mem_union_left _ hW)
      · exact Or.inr (Finset.mem_union_left _ hW)
  · rw [if_neg h1] at hf
    rcases hpe f hf with h | h
    · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inr (Finset.mem_union_left _ h)

theorem inv_gen (π : List (Action (GVar V E))) (s : State (GVar V E))
    (W : Finset (GVar V E)) (hval : (T ends).Valid s π)
    (hps : Pset s W) (hpe : Pedge ends s W) :
    Pset (run s π) (W ∪ wvars π) ∧ Pedge ends (run s π) (W ∪ wvars π) := by
  induction π generalizing s W with
  | nil => simpa [wvars, run] using And.intro hps hpe
  | cons a t ih =>
      obtain ⟨ha, hpre, hval'⟩ := hval
      have h1 := step_Pset (s := s) (W := W) (a := a) hps
      have h2 := step_Pedge ends ha hpre hps hpe
      have hrec := ih (step s a) (W ∪ {a.eff.var}) hval' h1 h2
      have hW : (W ∪ {a.eff.var}) ∪ wvars t = W ∪ wvars (a :: t) := by
        rw [wvars_cons, Finset.union_assoc]
      rw [hW] at hrec
      simpa [run] using hrec

/-- **A vertex cover is written by every solving plan.** -/
theorem cover_of_solves (π : List (Action (GVar V E))) (h : (T ends).Solves π) :
    ∀ f, (vdV (ends f).1 ∈ wvars π ∨ vdV (ends f).2 ∈ wvars π) := by
  obtain ⟨hval, hgoal⟩ := h
  have hinv := inv_gen ends π ginit ∅ hval
    (fun v hv => by simpa [ginit] using hv)
    (fun f hf => by simpa [ginit] using hf)
  have hpe : Pedge ends (run ginit π) (wvars π) := by simpa using hinv.2
  intro f
  have hg : (run ginit π).Sat (⟨edV f, true⟩ : Lit (GVar V E)) :=
    hgoal _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))
  exact hpe f hg

/-- **The length bound**: every solving plan writes all `|E|` edge dials and at least
`|U|` vertex dials, where `U` is the (cover) set of written vertex dials. -/
theorem lower (π : List (Action (GVar V E))) (h : (T ends).Solves π) :
    Fintype.card E + (U π).card ≤ π.length := by
  obtain ⟨hval, hgoal⟩ := h
  have hinv := inv_gen ends π ginit ∅ hval
    (fun v hv => by simpa [ginit] using hv)
    (fun f hf => by simpa [ginit] using hf)
  have hps : Pset (run ginit π) (wvars π) := by simpa using hinv.1
  have hedge : ∀ f : E, edV f ∈ wvars π := by
    intro f
    have hg : (run ginit π).Sat (⟨edV f, true⟩ : Lit (GVar V E)) :=
      hgoal _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))
    exact hps _ hg
  set sv : Finset (GVar V E) := Finset.univ.image (fun f : E => edV f) with hsv
  set tv : Finset (GVar V E) := (U π).image vdV with htv
  have himg : sv ⊆ wvars π := by
    rw [hsv]
    intro v hv
    obtain ⟨f, -, hf⟩ := Finset.mem_image.1 hv
    rw [← hf]
    exact hedge f
  have hSsub : tv ⊆ wvars π := by
    rw [htv]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact (Finset.mem_filter.1 hu).2
  have hdisj : sv ∩ tv = ∅ := by
    apply Finset.ext
    intro v
    constructor
    · intro hv
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
      rw [hsv] at h1
      rw [htv] at h2
      obtain ⟨f, -, hf⟩ := Finset.mem_image.1 h1
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h2
      exact absurd (hf.trans hu.symm) (by simp [vdV, edV])
    · intro hv
      exact absurd hv (by simp)
  have hEd : sv.card = Fintype.card E := by
    rw [hsv]
    rw [Finset.card_image_of_injective _ (fun a b hab => by simpa [edV] using hab),
      Finset.card_univ]
  have hVd : tv.card = (U π).card := by
    rw [htv]
    exact Finset.card_image_of_injective _ (fun a b hab => by simpa [vdV] using hab)
  have hcard : (sv ∪ tv).card = Fintype.card E + (U π).card := by
    have h3 := Finset.card_union_add_card_inter sv tv
    rw [hdisj] at h3
    simp only [Finset.card_empty, add_zero] at h3
    omega
  have hle : (sv ∪ tv).card ≤ π.length := by
    refine le_trans (Finset.card_le_card (Finset.union_subset himg hSsub)) ?_
    refine le_trans (List.toFinset_card_le (π.map (fun a => a.eff.var))) ?_
    simp
  omega

/-! ### The triangle: `minLen = 3 + 2 = 5` -/

/-- The triangle `K3` on `Fin 3`, edges `01, 12, 02`. -/
def ends3 : Fin 3 → Fin 3 × Fin 3 :=
  ![((0 : Fin 3), 1), ((1 : Fin 3), 2), ((0 : Fin 3), 2)]

theorem ends3_zero : ends3 (0 : Fin 3) = ((0 : Fin 3), 1) := rfl

theorem ends3_one : ends3 (1 : Fin 3) = ((1 : Fin 3), 2) := rfl

theorem ends3_two : ends3 (2 : Fin 3) = ((0 : Fin 3), 2) := rfl

/-- A 5-step plan: set `v_0`, `v_1`, then the three edge dials. -/
def plan3 : List (Action (GVar (Fin 3) (Fin 3))) :=
  [srcAct (0 : Fin 3), srcAct (1 : Fin 3), incAct (0 : Fin 3) (0 : Fin 3),
   incAct (1 : Fin 3) (1 : Fin 3), incAct (2 : Fin 3) (0 : Fin 3)]

theorem plan3_solves : (T ends3).Solves plan3 := by
  constructor
  · repeat' constructor
    all_goals decide
  · intro l hl
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hl
    fin_cases f <;> decide

/-- Every vertex cover of the triangle has at least two vertices. -/
theorem cover3_two (W : Finset (Fin 3))
    (h : ∀ f : Fin 3, ((ends3 f).1 ∈ W ∨ (ends3 f).2 ∈ W)) : 2 ≤ W.card := by
  show 1 < W.card
  rw [Finset.one_lt_card]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [ends3_zero] at h0
  rw [ends3_one] at h1
  rw [ends3_two] at h2
  simp only at h0 h1 h2
  by_cases hv1 : (1 : Fin 3) ∈ W
  · rcases h2 with h' | h'
    · exact ⟨0, h', 1, hv1, by decide⟩
    · exact ⟨2, h', 1, hv1, by decide⟩
  · have h0' : (0 : Fin 3) ∈ W := by
      rcases h0 with h' | h'
      · exact h'
      · exact absurd h' hv1
    have h2' : (2 : Fin 3) ∈ W := by
      rcases h1 with h' | h'
      · exact absurd h' hv1
      · exact h'
    exact ⟨0, h0', 2, h2', by decide⟩

/-- **Exact value for the triangle**: `minLen = |E| + tau = 3 + 2 = 5`. -/
theorem minLen_three : SumTask.minLen (T ends3) = 5 := by
  have hsol : (T ends3).Solvable := ⟨plan3, plan3_solves⟩
  refine le_antisymm ?_ ?_
  · have h := SumTask.minLen_le (T := T ends3) plan3_solves
    simpa [plan3] using h
  · obtain ⟨π, hπ, hlen⟩ := SumTask.minLen_spec hsol
    have hlow := lower ends3 π hπ
    have hcov : ∀ f : Fin 3, ((ends3 f).1 ∈ U π ∨ (ends3 f).2 ∈ U π) := by
      intro f
      have h' := cover_of_solves ends3 π hπ f
      simpa [U] using h'
    have h2 : 2 ≤ (U π).card := cover3_two _ hcov
    have h3 : Fintype.card (Fin 3) = 3 := by simp
    omega

#print axioms Strips11.VCRed.plan3_solves
#print axioms Strips11.VCRed.cover_of_solves
#print axioms Strips11.VCRed.lower
#print axioms Strips11.VCRed.minLen_three

end VCRed
end Strips11
