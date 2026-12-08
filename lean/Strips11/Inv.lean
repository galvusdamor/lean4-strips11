/-
  REACHABILITY INVARIANT FOR T n (swarm smw7y6qhk m3; addendum 188).

  Every state reachable from 0^n is a 1-prefix 0^k 1^(n-k) or has x(n-1) = 1; hence for EVERY solving
  plan and n >= 3: final x(n-1) = 1, #1-writes(x(n-1)) >= 1 (the target's i = n-1 case exactly), the
  plan passes through 1^n, #1-writes(x i) >= 1 for all i (the target's +1), and n <= minLen (T n).
  Needs Shaped2 (Provenance.Shaped alone is FALSE).
  Companion ceilings (COMPUTATION, LP): degree-b pseudo-Boolean potentials cap at b=1:2, b=2:n+3,
  b=3:~1.5n, b=4:n+15 -- every fixed degree is O(n) against tri(n).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  REACHABILITY STRUCTURE OF THE TWO-GOAL FAMILY, ALL n (swarm smw7y6qhk, member m3; direction d8).

  The invariant, for every state reachable from `init = 0^n`:

      reach_pref_or_last : the state is a prefix of 1s (`Pref`: `0^k 1^(n-k)`) or has `x (n-1) = true`.

  Consequences, each for EVERY solving plan of `TwoGoalAll.T n`:
      solves_last : the final state has `x (n-1) = true`
      ones_last   : `#1-writes (x (n-1)) >= 1`  -- the `i = n-1` case of the target count
      passes_full : the plan passes through the all-ones state `1^n`
      ones_every  : `#1-writes (x i) >= 1` for every `i` (the `+1` of the target, all `i`)
      minLen_ge   : `minLen (T n) >= n`

  `Shaped2` is `Provenance.Shaped` plus the size conditions the constructors carry (`jumpUp j` has
  `2j <= n-1`, `jumpDn j` has `2j <= n-2`).  The size conditions are essential: the abstract action
  `x 4 := 1` guarded by `x 2 = 1` at `n = 6` satisfies `Shaped` (shape `pre + eff = n`) yet takes the
  prefix state `111000` to `111010`, which is neither a prefix nor has `x 5 = true`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Provenance

set_option maxHeartbeats 2000000

namespace Strips11
namespace M3Inv

open Strips11.Witness
open Strips11.TwoGoalAll

variable {n : ℕ}

/-- Two contradictory Boolean values. -/
theorem bool_absurd {x : Bool} (h1 : x = false) (h2 : x = true) : False := by
  rw [h1] at h2
  exact absurd h2 (by simp)

/-- The six action shapes of the family, with the size conditions the constructors carry. -/
def Shaped2 (a : Action (Fin n)) : Prop :=
  (a.eff.var.val = 0 ∧ a.eff.val = true ∧ a.pre.var = a.eff.var ∧ a.pre.val = false) ∨
  (a.eff.var.val = n - 2 ∧ a.eff.val = false ∧ a.pre.var = a.eff.var ∧ a.pre.val = true) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.eff.var.val = a.pre.var.val + 1) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.eff.var.val + 1 = a.pre.var.val) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.pre.var.val + a.eff.var.val = n ∧
      2 * a.eff.var.val ≤ n - 1) ∨
  (a.pre.val = false ∧ a.eff.val = false ∧ a.pre.var.val + a.eff.var.val + 3 = n ∧
      2 * (a.pre.var.val + 1) ≤ n - 2)

theorem shaped2_up {i : ℕ} (h : i + 1 < n) : Shaped2 (up (n := n) i h) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem shaped2_dn {i : ℕ} (h : i < n) (h1 : 1 ≤ i) : Shaped2 (dn (n := n) i h) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)))
  show (i - 1) + 1 = i
  omega

theorem shaped2_seedUp {h : 0 < n} : Shaped2 (seedUp (n := n) h) :=
  Or.inl ⟨rfl, rfl, rfl, rfl⟩

theorem shaped2_seedDn {h : 1 < n} : Shaped2 (seedDn (n := n) h) :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

theorem shaped2_jumpUp {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) :
    Shaped2 (jumpUp (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, h2⟩))))
  show n - j + j = n
  omega

theorem shaped2_jumpDn {j : ℕ} (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2) :
    Shaped2 (jumpDn (n := n) j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩))))
  · show j - 1 + (n - 2 - j) + 3 = n
    omega
  · show 2 * ((j - 1) + 1) ≤ n - 2
    omega

/-- Every action of a list has one of the strengthened shapes. -/
def AllShaped2 (L : List (Action (Fin n))) : Prop := ∀ a ∈ L, Shaped2 a

theorem allShaped2_upChain {a m : ℕ} (h : a + m < n) :
    AllShaped2 (upChain (n := n) a m h) := by
  induction m with
  | zero => intro x hx; simp [upChain] at hx
  | succ m ih =>
      intro x hx
      rw [upChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact shaped2_up (by omega)

theorem allShaped2_dnChain {t m : ℕ} (h : t + 1 < n) (hm : m ≤ t + 1) :
    AllShaped2 (dnChain (n := n) t m h hm) := by
  induction m with
  | zero => intro x hx; simp [dnChain] at hx
  | succ m ih =>
      intro x hx
      rw [dnChain] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (by omega) x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact shaped2_dn (by omega) (by omega)

theorem allShaped2_roundA0 (hn : 2 ≤ n) : AllShaped2 (roundA0 (n := n) hn) := by
  intro a ha
  rw [roundA0] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped2_seedUp
  · exact allShaped2_upChain (by omega) a ha

theorem allShaped2_roundB0 (hn : 2 ≤ n) (h3 : 3 ≤ n) : AllShaped2 (roundB0 (n := n) hn) := by
  intro a ha
  rw [roundB0] at ha
  rw [dif_pos h3] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped2_seedDn
  · exact allShaped2_dnChain (by omega) (by omega) a ha

theorem allShaped2_roundAj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    AllShaped2 (roundAj (n := n) j h1 h) := by
  intro a ha
  rw [roundAj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped2_jumpUp h1 h
  · exact allShaped2_upChain (by omega) a ha

theorem allShaped2_roundBj {j : ℕ} (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) :
    AllShaped2 (roundBj (n := n) j h1 h) := by
  intro a ha
  rw [roundBj] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact shaped2_jumpDn h1 h
  · exact allShaped2_dnChain (by omega) (by omega) a ha

theorem allShaped2_roundBj' {j : ℕ} (h1 : 1 ≤ j) : AllShaped2 (roundBj' (n := n) j h1) := by
  intro a ha
  rw [roundBj'] at ha
  split at ha
  · exact allShaped2_roundBj h1 ‹2 * j ≤ n - 2› a ha
  · simp at ha

theorem allShaped2_stages (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2), AllShaped2 (stages (n := n) hn m hm) := by
  intro m
  induction m with
  | zero => intro hm a ha; rw [stages] at ha; simp at ha
  | succ m ih =>
      intro hm a ha
      rw [stages] at ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact ih (by omega) a ha
        · exact allShaped2_roundAj (by omega) (by omega) a ha
      · exact allShaped2_roundBj' (by omega) a ha

theorem allShaped2_plan (hn : 2 ≤ n) (h3 : 3 ≤ n) : AllShaped2 (plan (n := n) hn) := by
  intro a ha
  rw [plan] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact allShaped2_roundA0 hn a ha
    · exact allShaped2_roundB0 hn h3 a ha
  · exact allShaped2_stages hn _ _ a ha

/-- Every action of the task has one of the strengthened shapes. -/
theorem shaped2_of_mem_acts (hn : 2 ≤ n) (h3 : 3 ≤ n) {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) : Shaped2 a := by
  rw [show (T hn).acts = (plan hn).toFinset from rfl, List.mem_toFinset] at ha
  exact allShaped2_plan hn h3 a ha

/-! ### The invariant -/

/-- `s` is a prefix of 1s: `s i = true` exactly for `i < k`. -/
def Pref (s : State (Fin n)) : Prop := ∃ k, ∀ i : Fin n, (s i = true ↔ i.val < k)

/-- `s` is the all-ones state. -/
def AllOne (s : State (Fin n)) : Prop := ∀ i : Fin n, s i = true

theorem step_val (s : State (Fin n)) (a : Action (Fin n)) (i : Fin n) :
    step s a i = if i = a.eff.var then a.eff.val else s i := rfl

theorem pref_iff {s : State (Fin n)} {k : ℕ} (hk : ∀ i : Fin n, (s i = true ↔ i.val < k))
    {i j : Fin n} (hij : i.val = j.val) : s i = true ↔ s j = true := by
  rw [hk i, hk j, hij]

/-- **The invariant is stable under every action of the family.** -/
theorem good_step (hn : 2 ≤ n) (h3 : 3 ≤ n) {s : State (Fin n)} {a : Action (Fin n)}
    (ha : a ∈ (T hn).acts) (hsat : s.Sat a.pre)
    (hg : Pref s ∨ s ⟨n - 1, by omega⟩ = true) :
    Pref (step s a) ∨ (step s a) ⟨n - 1, by omega⟩ = true := by
  have hz := M3P.no_zero_last hn h3 ha
  by_cases hlast : s ⟨n - 1, by omega⟩ = true
  · right
    rw [step_val]
    by_cases hi : (⟨n - 1, by omega⟩ : Fin n) = a.eff.var
    · rw [if_pos hi]
      cases hv : a.eff.val with
      | false => exact absurd (by rw [← hi] : a.eff.var.val = n - 1) (hz hv)
      | true => rfl
    · rw [if_neg hi]; exact hlast
  · left
    rcases hg with ⟨k, hk⟩ | hlast'
    · have hkn : k ≤ n - 1 := by
        by_contra hc
        exact hlast ((hk (⟨n - 1, by omega⟩ : Fin n)).mpr (by omega))
      have hs2 := shaped2_of_mem_acts hn h3 ha
      rcases hs2 with ⟨he0, hb, hpre, hpv⟩ | ⟨he2, hb, hpre, hpv⟩ | ⟨hpv, hb, hinc⟩ |
        ⟨hpv, hb, hinc⟩ | ⟨hpv, hb, hsum, hsize⟩ | ⟨hpv, hb, hsum, hsize⟩
      · -- seedUp: `x 0 := true` guarded by `x 0 = false`
        have hs0 : s a.eff.var = false := by rw [← hpre]; exact hsat.trans hpv
        have hk0 : k = 0 := by
          have h1 : ¬ (a.eff.var.val < k) := fun hc => bool_absurd hs0 ((hk a.eff.var).mpr hc)
          omega
        refine ⟨1, fun i => ?_⟩
        rw [step_val]
        by_cases hi : i = a.eff.var
        · rw [if_pos hi, hi]
          exact ⟨fun _ => by omega, fun _ => hb⟩
        · rw [if_neg hi, hk i, hk0]
          have hne : 0 < i.val := by
            by_contra hc
            exact hi (Fin.ext (by rw [show i.val = 0 from by omega]; exact he0.symm))
          constructor <;> intro hc <;> omega
      · -- seedDn: `x (n-2) := false` guarded by `x (n-2) = true`
        have hs1 : s a.eff.var = true := by rw [← hpre]; exact hsat.trans hpv
        have hk1 : k = n - 1 := by
          have h1 : a.eff.var.val < k := (hk a.eff.var).mp hs1
          omega
        refine ⟨n - 2, fun i => ?_⟩
        rw [step_val]
        by_cases hi : i = a.eff.var
        · rw [if_pos hi, hi]
          exact ⟨fun hc => by rw [hb] at hc; exact absurd hc (by simp), fun _ => by omega⟩
        · rw [if_neg hi, hk i, hk1]
          have hne : i.val ≠ n - 2 := fun hc => hi (Fin.ext (by rw [hc]; exact he2.symm))
          constructor <;> intro hc <;> omega
      · -- up: `x (p+1) := true` guarded by `x p = true`
        have hp : s a.pre.var = true := hsat.trans hpv
        have hpk : a.pre.var.val < k := (hk a.pre.var).mp hp
        refine ⟨max k (a.pre.var.val + 2), fun i => ?_⟩
        rw [step_val]
        by_cases hi : i = a.eff.var
        · rw [if_pos hi, hi]
          exact ⟨fun _ => by omega, fun _ => hb⟩
        · rw [if_neg hi, hk i]
          have hne : i.val ≠ a.eff.var.val := fun hc => hi (Fin.ext hc)
          constructor <;> intro hc <;> omega
      · -- dn: `x (p-1) := false` guarded by `x p = false`
        have hp : s a.pre.var = false := hsat.trans hpv
        have hpk : ¬ (a.pre.var.val < k) := fun hc => bool_absurd hp ((hk a.pre.var).mpr hc)
        refine ⟨min k (a.eff.var.val), fun i => ?_⟩
        rw [step_val]
        by_cases hi : i = a.eff.var
        · rw [if_pos hi, hi]
          exact ⟨fun hc => by rw [hb] at hc; exact absurd hc (by simp), fun _ => by omega⟩
        · rw [if_neg hi, hk i]
          have hne : i.val ≠ a.eff.var.val := fun hc => hi (Fin.ext hc)
          constructor <;> intro hc <;> omega
      · -- jumpUp: `x e := true` guarded by `x (n-e) = true`, `2e <= n-1`
        have hp : s a.pre.var = true := hsat.trans hpv
        have hpk : a.pre.var.val < k := (hk a.pre.var).mp hp
        have hlt : a.eff.var.val < a.pre.var.val := by omega
        refine ⟨k, fun i => ?_⟩
        rw [step_val]
        by_cases hi : i = a.eff.var
        · rw [if_pos hi, hi]
          exact ⟨fun _ => by omega, fun _ => hb⟩
        · rw [if_neg hi, hk i]
      · -- jumpDn: `x e := false` guarded by `x p = false`, `2(p+1) <= n-2`
        have hp : s a.pre.var = false := hsat.trans hpv
        have hpk : ¬ (a.pre.var.val < k) := fun hc => bool_absurd hp ((hk a.pre.var).mpr hc)
        have hge : k ≤ a.eff.var.val := by omega
        refine ⟨k, fun i => ?_⟩
        rw [step_val]
        by_cases hi : i = a.eff.var
        · rw [if_pos hi, hi]
          exact ⟨fun hc => by rw [hb] at hc; exact absurd hc (by simp), fun _ => by omega⟩
        · rw [if_neg hi, hk i]
    · exact absurd hlast' hlast

/-! ### The invariant along a plan -/

theorem inv_valid (hn : 2 ≤ n) (h3 : 3 ≤ n) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)), (T hn).Valid s π →
      (Pref s ∨ s ⟨n - 1, by omega⟩ = true) →
      (Pref (run s π) ∨ (run s π) ⟨n - 1, by omega⟩ = true) := by
  intro π
  induction π with
  | nil => intro s _ hg; simpa [run] using hg
  | cons a t ih =>
      intro s hv hg
      have h1 : a ∈ (T hn).acts := hv.1
      have h2 : s.Sat a.pre := hv.2.1
      have h3' : (T hn).Valid (step s a) t := hv.2.2
      have hgs := good_step hn h3 h1 h2 hg
      exact ih (step s a) h3' hgs

theorem init_pref : Pref (n := n) (fun _ => false) := by
  refine ⟨0, fun i => ?_⟩
  simp

/-- **Every solving plan ends with the last variable set to 1.** -/
theorem solves_last (hn : 2 ≤ n) (h3 : 3 ≤ n) {π : List (Action (Fin n))}
    (hπ : (T hn).Solves π) : (run (fun _ => false) π) ⟨n - 1, by omega⟩ = true := by
  have hinv := inv_valid hn h3 π (fun _ => false) hπ.1 (Or.inl init_pref)
  rcases hinv with ⟨k, hk⟩ | h
  · exfalso
    have hgoal := hπ.2
    have hm1 : (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [T, goalF]
    have hm2 : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [T, goalF]
    have h1 : (run (fun _ => false) π) ⟨n / 2, by omega⟩ = true := hgoal _ hm1
    have h2 : (run (fun _ => false) π) ⟨n / 2 - 1, by omega⟩ = false := hgoal _ hm2
    have ha : n / 2 < k := (hk _).mp h1
    have hb : ¬ (n / 2 - 1 < k) := fun hc => bool_absurd h2 ((hk _).mpr hc)
    omega
  · exact h

/-- A variable that goes from `false` to `true` was written to `true`. -/
theorem ones_pos_of (s : State (Fin n)) (π : List (Action (Fin n))) (i : Fin n)
    (h : s i = false) (h2 : run s π i = true) : 1 ≤ M6Count.ones π i := by
  induction π generalizing s with
  | nil => simp [run] at h2; rw [h] at h2; exact absurd h2 (by simp)
  | cons a t ih =>
      rw [M6Count.ones_cons]
      by_cases hw : a.eff.var = i ∧ a.eff.val = true
      · rw [if_pos hw]; omega
      · have hstep : step s a i = false := by
          rw [step_val]
          by_cases hi : i = a.eff.var
          · rw [if_pos hi]
            cases hv : a.eff.val with
            | true => exact absurd ⟨hi.symm, hv⟩ hw
            | false => rfl
          · rw [if_neg hi]; exact h
        have := ih (step s a) hstep (by simpa [run] using h2)
        omega

theorem ones_append (u v : List (Action (Fin n))) (i : Fin n) :
    M6Count.ones (u ++ v) i = M6Count.ones u i + M6Count.ones v i := by
  induction u with
  | nil => simp [M6Count.ones]
  | cons a t ih => rw [List.cons_append, M6Count.ones_cons, ih, M6Count.ones_cons]; omega

/-- **The `i = n-1` case of the target count**: every solving plan writes `x (n-1)` to `1`. -/
theorem ones_last (hn : 2 ≤ n) (h3 : 3 ≤ n) {π : List (Action (Fin n))}
    (hπ : (T hn).Solves π) : 1 ≤ M6Count.ones π (⟨n - 1, by omega⟩) :=
  ones_pos_of _ π _ rfl (solves_last hn h3 hπ)

/-! ### Passing through the all-ones state -/

theorem pass_full_aux (hn : 2 ≤ n) (h3 : 3 ≤ n) :
    ∀ (π : List (Action (Fin n))) (k : ℕ) (s : State (Fin n)), k ≤ n →
      (∀ i : Fin n, (s i = true ↔ i.val < k)) → (T hn).Valid s π →
      (run s π) ⟨n - 1, by omega⟩ = true →
      ∃ u v : List (Action (Fin n)), π = u ++ v ∧ AllOne (run s u) := by
  intro π
  induction π with
  | nil =>
      intro k s hkn hk _ hlast
      refine ⟨[], [], rfl, fun i => ?_⟩
      have hlt1 : n - 1 < k := (hk _).mp hlast
      have hlt : i.val < k := by
        have := i.isLt
        omega
      simpa [run] using (hk i).mpr hlt
  | cons a t ih =>
      intro k s hkn hk hv hlast
      have ha : a ∈ (T hn).acts := hv.1
      have hsat : s.Sat a.pre := hv.2.1
      have hv' : (T hn).Valid (step s a) t := hv.2.2
      by_cases hall : AllOne s
      · exact ⟨[], a :: t, rfl, by simpa [run] using hall⟩
      · have hs_last : s ⟨n - 1, by omega⟩ = false := by
          by_contra hc
          have ht : s ⟨n - 1, by omega⟩ = true := by
            cases hv2 : s ⟨n - 1, by omega⟩
            · exact absurd hv2 hc
            · rfl
          exact hall (fun i => (hk i).mpr (by
            have hlt : n - 1 < k := (hk _).mp ht
            have := i.isLt
            omega))
        by_cases hall2 : AllOne (step s a)
        · exact ⟨[a], t, rfl, by simpa [run] using hall2⟩
        · have hstill : (step s a) ⟨n - 1, by omega⟩ = false := by
            by_contra hc
            have hct : (step s a) ⟨n - 1, by omega⟩ = true := by
              cases hv2 : (step s a) ⟨n - 1, by omega⟩
              · exact absurd hv2 hc
              · rfl
            rw [step_val] at hct
            by_cases hi : (⟨n - 1, by omega⟩ : Fin n) = a.eff.var
            · rw [if_pos hi] at hct
              have hev : a.eff.var.val = n - 1 := by rw [← hi]
              have hs2 := shaped2_of_mem_acts hn h3 ha
              rcases hs2 with ⟨he0, hb, hpre, hpv⟩ | ⟨he2, hb, hpre, hpv⟩ |
                ⟨hpv, hb, hinc⟩ | ⟨hpv, hb, hinc⟩ | ⟨hpv, hb, hsum, hsize⟩ |
                ⟨hpv, hb, hsum, hsize⟩
              · omega
              · exact absurd hct (by rw [hb]; simp)
              · -- `up`: then `k = n-1` and the state is full
                exfalso
                apply hall2
                have hp : s a.pre.var = true := hsat.trans hpv
                have hpk : a.pre.var.val < k := (hk a.pre.var).mp hp
                have hpa : a.pre.var.val = n - 2 := by omega
                intro i
                rw [step_val]
                by_cases hi2 : i = a.eff.var
                · rw [if_pos hi2]; exact hb
                · rw [if_neg hi2]
                  have his : i.val ≠ n - 1 := by
                    intro hc2
                    exact hi2 (Fin.ext (by rw [hc2]; exact hev.symm))
                  exact (hk i).mpr (by omega)
              · exact absurd hct (by rw [hb]; simp)
              · omega
              · exact absurd hct (by rw [hb]; simp)
            · rw [if_neg hi] at hct
              exact bool_absurd hs_last hct
          have hg : Pref (step s a) ∨ (step s a) ⟨n - 1, by omega⟩ = true :=
            good_step hn h3 ha hsat (Or.inl ⟨k, hk⟩)
          rcases hg with hnew | hbad
          · rcases hnew with ⟨k', hk'⟩
            have hk'n : k' ≤ n := by
              by_contra hc
              have hlt : (⟨n - 1, by omega⟩ : Fin n).val < k' := by
                have := (⟨n - 1, by omega⟩ : Fin n).isLt
                omega
              exact bool_absurd hstill ((hk' _).mpr hlt)
            obtain ⟨u, v, huv, hallu⟩ := ih k' (step s a) hk'n hk' hv' (by simpa [run] using hlast)
            exact ⟨a :: u, v, by rw [huv]; rfl, hallu⟩
          · exact absurd hbad (by rw [hstill]; simp)

/-- **Every solving plan passes through the all-ones state.** -/
theorem passes_full (hn : 2 ≤ n) (h3 : 3 ≤ n) {π : List (Action (Fin n))}
    (hπ : (T hn).Solves π) :
    ∃ u v : List (Action (Fin n)), π = u ++ v ∧ AllOne (run (fun _ => false) u) := by
  have hlast : (run (fun _ => false) π) ⟨n - 1, by omega⟩ = true := solves_last hn h3 hπ
  exact pass_full_aux hn h3 π 0 (fun _ => false) (by omega) (fun i => by simp) hπ.1 hlast

/-- **The `+1` of the target count, for every variable**: every solving plan writes `x i` to `1`. -/
theorem ones_every (hn : 2 ≤ n) (h3 : 3 ≤ n) {π : List (Action (Fin n))}
    (hπ : (T hn).Solves π) (i : Fin n) : 1 ≤ M6Count.ones π i := by
  obtain ⟨u, v, huv, hall⟩ := passes_full hn h3 hπ
  have h1 : 1 ≤ M6Count.ones u i :=
    ones_pos_of (fun _ => false) u i rfl (by simpa [run] using hall i)
  have h2 : M6Count.ones u i ≤ M6Count.ones π i := by
    rw [huv, ones_append]; omega
  omega

/-- **`minLen (T n) >= n`**: every solving plan makes at least `n` writes. -/
theorem minLen_ge_n (hn : 2 ≤ n) (h3 : 3 ≤ n) : n ≤ minLen (T hn) := by
  have h := M6Count.minLen_ge_of_counts hn (fun _ => 1) (fun _ => 0)
    (fun π hπ i => ones_every hn h3 hπ i) (fun π hπ i => Nat.zero_le _)
  simpa using h

#print axioms Strips11.M3Inv.solves_last
#print axioms Strips11.M3Inv.ones_last
#print axioms Strips11.M3Inv.ones_every
#print axioms Strips11.M3Inv.minLen_ge_n

end M3Inv
end Strips11
