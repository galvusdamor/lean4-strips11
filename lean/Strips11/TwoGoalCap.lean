/-
  TWO-GOAL CAP: no literal potential proves minLen(T n) = tri(n) (swarm smw7s0noz m6; addendum 181).

  litPotential_le_chain : rho a.eff <= rho a.pre + 1 on every action  =>  along ANY action chain,
  rho l <= rho l_0 + |pi|.  A literal potential satisfying the one-step condition is a PATH/DISTANCE
  bound and never a work bound -- which retires an entire class of methods, not just one instance.
  cap_goal : any admissible rho with rho = 0 on init has rho (x_{n/2} = 1) <= n/2 + 1, hence
  no_litPotential_tri : no such rho reaches tri(n) on T n.  window : n/2 + 1 <= minLen (T n) and
  minLen (T n) <= n(n+1)/2 for ALL n -- an all-n two-sided bound where the tree had only the upper
  side.  NB this constrains literal potentials vanishing on init with the one-step condition; it does
  NOT constrain lexicographic or multi-dimensional potentials.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE LITERAL-POTENTIAL ROUTE TO THE TWO-GOAL LAW IS PROVABLY CAPPED AT `n/2 + 1`** (swarm smw7s0noz, m6).

  The record's direction for the family `T n` of `Strips11.TwoGoalAll` says: "a potential on the `St`
  step state is the obvious candidate" for the missing all-`n` LOWER bound `minLen (T n) >= n(n+1)/2`.
  This file settles what that candidate can and cannot do, machine-checked and for every `n`.

  * `ChainFrom`, `litPotential_le_chain`, `litPotential_le_chainLen`: a literal potential is a
    **path (distance) bound, not a work bound**.  If the literals can be chained through the actions,
    `l0 --a1--> l1 --a2--> ... --> l`, then every potential admissible on those actions satisfies
    `rho l <= rho l0 + (number of edges)`, and `rho l0 = 0` once `l0` holds initially.  So the whole
    `LitPotential` machinery can never certify more than the length of the shortest such chain.

  * `cap`: on `T n` the admissible potentials are forced by exactly two families of constraints --
    `rho (x 0 = 1) <= 1` (from `seedUp`) and `rho (x (i+1) = 1) <= rho (x i = 1) + 1` (from `up i`)
    -- hence `rho (x i = 1) <= i + 1` for every `i < n`, so the goal literal of `T n` gets at most
    `n/2 + 1`.  That is the cap: the potential method proves `minLen (T n) >= n/2 + 1` and no more,
    while the value is `n(n+1)/2` up to the known upper bound.

  * `rho0`, `rho0_step`, `cap_attained`: the cap is attained -- the potential `x i = 1 |-> i + 1`,
    `x i = 0 |-> 0` is admissible for every action of `T n` -- so `n/2 + 1` is exactly the best
    bound this mechanism can give, i.e. the gap to `n(n+1)/2` is a factor `~n/2` that no literal
    potential can close.  `minLen_ge` records the resulting all-`n` lower bound.

  Axioms: standard three (checked at the end).
-/
import Strips11.TwoGoalAll
import Strips11.LitPotential

set_option maxHeartbeats 1000000

namespace Strips11
namespace M6Cap

open Strips11.Witness
open Strips11.TwoGoalAll

variable {n : ℕ}

/-! ### 1. A literal potential is a chain (distance) bound -/

/-- `ChainFrom l₀ π l`: the actions of `π` chain as a path of literals, starting at `l₀`, each
action's precondition being the previous literal, ending at `l`. -/
def ChainFrom (l₀ : Lit (Fin n)) : List (Action (Fin n)) → Lit (Fin n) → Prop
  | [], l => l = l₀
  | a :: t, l => a.pre = l₀ ∧ ChainFrom a.eff t l

theorem chainFrom_append {l₀ : Lit (Fin n)} :
    ∀ (π σ : List (Action (Fin n))) {l m : Lit (Fin n)},
      ChainFrom l₀ π l → ChainFrom l σ m → ChainFrom l₀ (π ++ σ) m
  | [], σ, l, m, h1, h2 => by
      simp only [ChainFrom] at h1
      subst h1
      simpa using h2
  | a :: t, σ, l, m, h1, h2 => by
      simp only [ChainFrom] at h1 ⊢
      exact ⟨h1.1, chainFrom_append t σ h1.2 h2⟩

/-- **A literal potential never exceeds the length of a chain of actions.** -/
theorem litPotential_le_chain (ρ : Lit (Fin n) → ℕ) {T : Task (Fin n)}
    (hstep : ∀ a ∈ T.acts, ρ a.eff ≤ ρ a.pre + 1) :
    ∀ (π : List (Action (Fin n))) {l₀ l : Lit (Fin n)}, (∀ a ∈ π, a ∈ T.acts) →
      ChainFrom l₀ π l → ρ l ≤ ρ l₀ + π.length
  | [], l₀, l, _, h => by
      simp only [ChainFrom] at h
      subst h
      simp
  | a :: t, l₀, l, hmem, h => by
      simp only [ChainFrom] at h
      obtain ⟨hpre, hrest⟩ := h
      have h1 : ρ a.eff ≤ ρ l₀ + 1 := by
        have h' := hstep a (hmem a (by simp))
        rw [hpre] at h'
        exact h'
      have h2 : ρ l ≤ ρ a.eff + t.length :=
        litPotential_le_chain ρ hstep t (fun b hb => hmem b (by simp [hb])) hrest
      simp only [List.length_cons]
      omega

/-- The same with the initial value removed: a potential vanishing on the initial literals is
bounded by the chain length alone. -/
theorem litPotential_le_chainLen {ρ : Lit (Fin n) → ℕ} {T : Task (Fin n)}
    (hvan : ∀ l, T.init.Sat l → ρ l = 0)
    (hstep : ∀ a ∈ T.acts, ρ a.eff ≤ ρ a.pre + 1)
    {π : List (Action (Fin n))} (hmem : ∀ a ∈ π, a ∈ T.acts)
    {l₀ l : Lit (Fin n)} (hchain : ChainFrom l₀ π l) (hinit : T.init.Sat l₀) :
    ρ l ≤ π.length := by
  have h := litPotential_le_chain (T := T) ρ hstep π hmem hchain
  have h0 : ρ l₀ = 0 := hvan l₀ hinit
  omega

/-! ### 2. The `1`-chain of the two-goal family and the cap it induces -/

theorem up_mem_upChain : ∀ (k : ℕ) (hk : k + 1 ≤ n) (i : ℕ) (hi : i < k),
    up (n := n) i (by omega : i + 1 < n) ∈ upChain (n := n) 0 k (by omega : 0 + k < n) := by
  intro k
  induction k with
  | zero => intro hk i hi; omega
  | succ k ih =>
      intro hk i hi
      show up i _ ∈ upChain (n := n) 0 k (by omega) ++ [up (0 + k) (by omega)]
      by_cases hik : i < k
      · exact List.mem_append_left _ (ih (by omega) i hik)
      · have hik' : i = k := by omega
        subst hik'
        refine List.mem_append_right _ ?_
        simp

theorem up_mem_plan (hn : 2 ≤ n) (i : ℕ) (h : i + 1 < n) : up i h ∈ plan hn := by
  show _ ∈ roundA0 hn ++ roundB0 hn ++ stages hn ((n - 1) / 2) _
  apply List.mem_append_left
  apply List.mem_append_left
  show up i h ∈ seedUp (by omega : 0 < n) :: upChain (n := n) 0 (n - 1) (by omega)
  apply List.mem_cons_of_mem
  exact up_mem_upChain (n := n) (n - 1) (by omega) i (by omega)

theorem seedUp_mem_plan (hn : 2 ≤ n) : seedUp (n := n) (by omega : 0 < n) ∈ plan hn := by
  show _ ∈ roundA0 hn ++ roundB0 hn ++ stages hn ((n - 1) / 2) _
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_cons_self ..

/-- **The cap.**  Every literal potential admissible for `T n` and vanishing on the initial state
satisfies `rho (x i = 1) <= i + 1`; the two-goal family forces nothing stronger than the `up` chain. -/
theorem cap (hn : 2 ≤ n) {ρ : Lit (Fin n) → ℕ}
    (hvan : ∀ l, (T hn).init.Sat l → ρ l = 0)
    (hstep : ∀ a ∈ (T hn).acts, ρ a.eff ≤ ρ a.pre + 1) :
    ∀ (i : ℕ) (hi : i < n), ρ (⟨⟨i, hi⟩, true⟩ : Lit (Fin n)) ≤ i + 1 := by
  intro i
  induction i with
  | zero =>
      intro hi
      have hmem : seedUp (n := n) (by omega : 0 < n) ∈ (T hn).acts :=
        List.mem_toFinset.mpr (seedUp_mem_plan hn)
      have h := hstep _ hmem
      have hpre : (seedUp (n := n) (by omega : 0 < n)).pre =
          (⟨⟨0, by omega⟩, false⟩ : Lit (Fin n)) := rfl
      have heff : (seedUp (n := n) (by omega : 0 < n)).eff =
          (⟨⟨0, by omega⟩, true⟩ : Lit (Fin n)) := rfl
      rw [hpre, heff] at h
      have h0 : ρ (⟨⟨0, by omega⟩, false⟩ : Lit (Fin n)) = 0 :=
        hvan _ (show (T hn).init.Sat (⟨⟨0, by omega⟩, false⟩ : Lit (Fin n)) from rfl)
      omega
  | succ i ih =>
      intro hi
      have hmem : up (n := n) i (by omega : i + 1 < n) ∈ (T hn).acts :=
        List.mem_toFinset.mpr (up_mem_plan hn i (by omega))
      have h := hstep _ hmem
      have hpre : (up (n := n) i (by omega : i + 1 < n)).pre =
          (⟨⟨i, by omega⟩, true⟩ : Lit (Fin n)) := rfl
      have heff : (up (n := n) i (by omega : i + 1 < n)).eff =
          (⟨⟨i + 1, by omega⟩, true⟩ : Lit (Fin n)) := rfl
      rw [hpre, heff] at h
      have := ih (by omega)
      omega

/-- **The cap on the goal literal of the two-goal family**: `n/2 + 1`, for every `n >= 2`. -/
theorem cap_goal (hn : 2 ≤ n) {ρ : Lit (Fin n) → ℕ}
    (hvan : ∀ l, (T hn).init.Sat l → ρ l = 0)
    (hstep : ∀ a ∈ (T hn).acts, ρ a.eff ≤ ρ a.pre + 1) :
    ρ (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ≤ n / 2 + 1 :=
  cap hn hvan hstep (n / 2) (by omega)


/-! ### 3. The cap is attained: `x i = 1 ↦ i + 1`, `x i = 0 ↦ 0` is admissible for `T n` -/

/-- The potential `x i = 1 ↦ i + 1`, `x i = 0 ↦ 0`. -/
def rho0 : Lit (Fin n) → ℕ := fun l => if l.val then l.var.val + 1 else 0

/-- The shape condition under which `rho0` satisfies the one-step inequality.  It is closed under
all the action families of `T n`: every action writing `0` satisfies it vacuously, `up` satisfies the
third case, `seedUp` the second, `jumpUp` the fourth. -/
def OK (a : Action (Fin n)) : Prop :=
  a.eff.val = false ∨
  (a.pre.val = false ∧ a.eff.val = true ∧ a.eff.var.val = 0) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.eff.var.val ≤ a.pre.var.val + 1) ∨
  (a.pre.val = true ∧ a.eff.val = true ∧ a.pre.var.val + a.eff.var.val = n ∧
     2 * a.eff.var.val + 2 ≤ n + 1)

theorem rho0_step_of_OK {a : Action (Fin n)} (h : OK a) : rho0 a.eff ≤ rho0 a.pre + 1 := by
  rcases h with h | h | h | h
  · have h0 : rho0 a.eff = 0 := by simp [rho0, h]
    omega
  · obtain ⟨h1, h2, h3⟩ := h
    have h0 : rho0 a.pre = 0 := by simp [rho0, h1]
    have h4 : rho0 a.eff = 1 := by simp [rho0, h2, h3]
    omega
  · obtain ⟨h1, h2, h3⟩ := h
    have h0 : rho0 a.pre = a.pre.var.val + 1 := by simp [rho0, h1]
    have h4 : rho0 a.eff = a.eff.var.val + 1 := by simp [rho0, h2]
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have h0 : rho0 a.pre = a.pre.var.val + 1 := by simp [rho0, h1]
    have h5 : rho0 a.eff = a.eff.var.val + 1 := by simp [rho0, h2]
    have h6 : a.eff.var.val ≤ a.pre.var.val := by omega
    omega

theorem OK_up (i : ℕ) (h : i + 1 < n) : OK (up i h) := by
  refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
  show ((⟨i + 1, h⟩ : Fin n)).val ≤ ((⟨i, by omega⟩ : Fin n)).val + 1
  simp

theorem OK_seedUp (h : 0 < n) : OK (seedUp h) := by
  refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
  rfl

theorem OK_jumpUp (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 1) : OK (jumpUp j h1 h2) := by
  refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩))
  · show ((⟨n - j, by omega⟩ : Fin n)).val + ((⟨j, by omega⟩ : Fin n)).val = n
    simp
    omega
  · show 2 * ((⟨j, by omega⟩ : Fin n)).val + 2 ≤ n + 1
    simp
    omega

theorem OK_dn (i : ℕ) (h : i < n) : OK (dn i h) := by
  refine Or.inl ?_
  rfl

theorem OK_seedDn (h : 1 < n) : OK (seedDn h) := by
  refine Or.inl ?_
  rfl

theorem OK_jumpDn (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ n - 2) : OK (jumpDn j h1 h2) := by
  refine Or.inl ?_
  rfl

theorem OK_upChain : ∀ (a k : ℕ) (h : a + k < n), ∀ x ∈ upChain (n := n) a k h, OK x
  | a, 0, h, x, hx => by
      simp only [upChain, List.not_mem_nil] at hx
  | a, k + 1, h, x, hx => by
      simp only [upChain, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact OK_upChain a k (by omega) x hx
      · exact OK_up (a + k) (by omega)

theorem OK_dnChain : ∀ (t m : ℕ) (h : t + 1 < n) (hm : m ≤ t + 1),
    ∀ x ∈ dnChain (n := n) t m h hm, OK x
  | t, 0, h, hm, x, hx => by
      simp only [dnChain, List.not_mem_nil] at hx
  | t, m + 1, h, hm, x, hx => by
      simp only [dnChain, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact OK_dnChain t m h (by omega) x hx
      · exact OK_dn (t - m + 1) (by omega)

theorem OK_roundA0 (hn : 2 ≤ n) : ∀ x ∈ roundA0 hn, OK x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact OK_seedUp (by omega)
  · exact OK_upChain 0 (n - 1) (by omega) x hx

theorem OK_roundB0 (hn : 2 ≤ n) : ∀ x ∈ roundB0 hn, OK x := by
  intro x hx
  unfold roundB0 at hx
  by_cases h3 : 3 ≤ n
  · rw [dif_pos h3] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact OK_seedDn (by omega)
    · exact OK_dnChain (n - 3) (n - 2) (by omega) (by omega) x hx
  · rw [dif_neg h3] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact OK_seedDn (by omega)
    · simp at hx

theorem OK_roundAj (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 1) :
    ∀ x ∈ roundAj (n := n) j h1 h, OK x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact OK_jumpUp j h1 h
  · exact OK_upChain j (n - 1 - 2 * j) (by omega) x hx

theorem OK_roundBj (j : ℕ) (h1 : 1 ≤ j) (h : 2 * j ≤ n - 2) :
    ∀ x ∈ roundBj (n := n) j h1 h, OK x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact OK_jumpDn j h1 h
  · exact OK_dnChain (n - 3 - j) (n - 2 - 2 * j) (by omega) (by omega) x hx

theorem OK_roundBj' (j : ℕ) (h1 : 1 ≤ j) : ∀ x ∈ roundBj' (n := n) j h1, OK x := by
  intro x hx
  unfold roundBj' at hx
  by_cases hB : 2 * j ≤ n - 2
  · rw [dif_pos hB] at hx
    exact OK_roundBj j h1 hB x hx
  · rw [dif_neg hB] at hx
    simp at hx

theorem OK_stages (hn : 2 ≤ n) : ∀ (m : ℕ) (hm : m ≤ (n - 1) / 2),
    ∀ x ∈ stages hn m hm, OK x
  | 0, hm, x, hx => by
      simp only [stages, List.not_mem_nil] at hx
  | m + 1, hm, x, hx => by
      simp only [stages, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact OK_stages hn m (by omega) x hx
      · exact OK_roundAj (m + 1) (by omega) (by omega) x hx
      · exact OK_roundBj' (m + 1) (by omega) x hx

theorem rho0_step (hn : 2 ≤ n) : ∀ a ∈ (T hn).acts, rho0 a.eff ≤ rho0 a.pre + 1 := by
  intro a ha
  have ha' : a ∈ plan hn := List.mem_toFinset.mp ha
  apply rho0_step_of_OK
  show OK a
  rcases List.mem_append.mp ha' with h | h
  · rcases List.mem_append.mp h with h | h
    · exact OK_roundA0 hn a h
    · exact OK_roundB0 hn a h
  · exact OK_stages hn ((n - 1) / 2) (by omega) a h

theorem rho0_van (hn : 2 ≤ n) : ∀ l, (T hn).init.Sat l → rho0 l = 0 := by
  intro l hl
  have hl' : l.val = false := hl.symm
  simp [rho0, hl']

/-- The cap is attained: the potential of the goal literal is exactly `n/2 + 1`. -/
theorem cap_attained (hn : 2 ≤ n) :
    rho0 (n := n) (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) = n / 2 + 1 := by
  simp [rho0]

theorem goal_mem (hn : 2 ≤ n) :
    (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
  show _ ∈ goalF hn
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))

/-- **The all-`n` lower bound the mechanism gives**: `minLen (T n) >= n/2 + 1`. -/
theorem minLen_ge (hn : 2 ≤ n) : n / 2 + 1 ≤ minLen (T hn) := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec (plan_solves_all hn)
  have hge := litPotential_le_length (n := n) rho0 (T hn) (rho0_van hn) (rho0_step hn) π hπ.1
    (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) (hπ.2 _ (goal_mem hn))
  rw [cap_attained hn] at hge
  omega

/-- **The two-sided window for the two-goal family, for every `n`**: `n/2 + 1 <= minLen (T n) <=
n (n+1) / 2`.  The upper bound is `TwoGoalAll.minLen_le_tri`; the lower bound is the best the
literal-potential method can do. -/
theorem window (hn : 2 ≤ n) : n / 2 + 1 ≤ minLen (T hn) ∧ minLen (T hn) ≤ n * (n + 1) / 2 :=
  ⟨minLen_ge hn, minLen_le_tri hn⟩

/-- **No literal potential proves the two-goal law**: every admissible potential that vanishes on
the initial state is *strictly* below `n (n+1) / 2` at the goal literal, so the mechanism provably
cannot certify the conjectured exact value. -/
theorem no_litPotential_tri (hn : 2 ≤ n) {ρ : Lit (Fin n) → ℕ}
    (hvan : ∀ l, (T hn).init.Sat l → ρ l = 0)
    (hstep : ∀ a ∈ (T hn).acts, ρ a.eff ≤ ρ a.pre + 1) :
    ρ (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) < n * (n + 1) / 2 := by
  have h := cap_goal hn hvan hstep
  have harith : n / 2 + 1 < n * (n + 1) / 2 := by
    have h2 : n / 2 + 1 ≤ n := by omega
    have h3 : n < n * (n + 1) / 2 := by
      have h : 2 * n + 2 ≤ n * (n + 1) := by nlinarith
      omega
    omega
  omega

#print axioms Strips11.M6Cap.cap
#print axioms Strips11.M6Cap.cap_goal
#print axioms Strips11.M6Cap.no_litPotential_tri
#print axioms Strips11.M6Cap.minLen_ge
#print axioms Strips11.M6Cap.window
#print axioms Strips11.M6Cap.cap_attained
#print axioms Strips11.M6Cap.litPotential_le_chain

end M6Cap
end Strips11
