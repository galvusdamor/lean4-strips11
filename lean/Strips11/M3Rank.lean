/-
  A NEW ALL-n TWO-GOAL LOWER BOUND:  3 * n - 3 <= minLen (T n).

  (swarm smw86i6c3, member m3.)

  Two new ingredients, both about the phase that starts at `S = 0^(n-1) 1`.

  * THE ESCAPE FAMILY `F`.  A state is in `F` when its ones are exactly
    `{n-1} ∪ [lo, hi]` with `lo ≤ 1` and `hi ≤ n-3`.  Every valid step from a
    state of `F` keeps the state in `F` unless it writes the value `1` into
    position `n-2`; and no goal state of `T n` is in `F`.  Hence every plan
    from `S` to a goal state writes `x (n-2) := 1` somewhere.
  * A RANK CERTIFICATE for 1-writes.  With `rho i = 0` at `i = n-1` and
    `rho i = i.val` otherwise, every 1-writing action satisfies
    `rho (eff) ≤ rho (pre) + 1` (and `seedUp` has `rho 0 ≤ 1`), so in any
    valid plan `x p = 1` at time `t` implies `rho p ≤ t`.  In particular a
    state with `x (n-2) = 1` is at distance at least `n-2` from `S`.

  Composed with `M10S.suf_chain` (the suffix crossing costs `n-1`) this gives
  `2 * n - 3 <= minLen (Tail n)` and hence `3 * n - 3 <= minLen (T n)`,
  against the previous best all-n bound `2 * n`.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SufCross
import Strips11.TwoGoalTail

set_option maxHeartbeats 4000000

namespace Strips11
namespace M3T

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M10S
open Strips11.M4B
open Strips11.M9

variable {n : ℕ}

/-! ### 1. The escape family `F` -/

/-- `InF s`: the ones of `s` are exactly `{n-1} ∪ [lo, hi]` with `lo <= 1` and `hi <= n-3`. -/
def InF (s : State (Fin n)) : Prop :=
  ∃ lo hi : ℕ, lo ≤ 1 ∧ hi ≤ n - 3 ∧
    ∀ i : Fin n, (s i = true ↔ (i.val = n - 1 ∨ (lo ≤ i.val ∧ i.val ≤ hi)))

theorem step_apply (s : State (Fin n)) (act : Action (Fin n)) (i : Fin n) :
    step s act i = if i = act.eff.var then act.eff.val else s i := rfl

/-- The write is a `1` into a position already in the ones-set: the family is kept. -/
theorem InF_reuse_true {s : State (Fin n)} {lo hi : ℕ} (hlo : lo ≤ 1) (hhi : hi ≤ n - 3)
    (hF : ∀ i : Fin n, (s i = true ↔ (i.val = n - 1 ∨ (lo ≤ i.val ∧ i.val ≤ hi))))
    {act : Action (Fin n)} (hv : act.eff.val = true)
    (hin : act.eff.var.val = n - 1 ∨ (lo ≤ act.eff.var.val ∧ act.eff.var.val ≤ hi)) :
    InF (step s act) := by
  refine ⟨lo, hi, hlo, hhi, fun i => ?_⟩
  by_cases hq : i = act.eff.var
  · subst hq
    rw [step_apply, if_pos rfl, hv]
    exact ⟨fun _ => hin, fun _ => rfl⟩
  · rw [step_apply, if_neg hq]
    exact hF i

/-- The write is a `0` into a position outside the ones-set: the family is kept. -/
theorem InF_reuse_false {s : State (Fin n)} {lo hi : ℕ} (hlo : lo ≤ 1) (hhi : hi ≤ n - 3)
    (hF : ∀ i : Fin n, (s i = true ↔ (i.val = n - 1 ∨ (lo ≤ i.val ∧ i.val ≤ hi))))
    {act : Action (Fin n)} (hv : act.eff.val = false)
    (hin : ¬ (act.eff.var.val = n - 1 ∨ (lo ≤ act.eff.var.val ∧ act.eff.var.val ≤ hi))) :
    InF (step s act) := by
  refine ⟨lo, hi, hlo, hhi, fun i => ?_⟩
  by_cases hq : i = act.eff.var
  · subst hq
    rw [step_apply, if_pos rfl, hv]
    exact ⟨by simp, fun h => absurd h hin⟩
  · rw [step_apply, if_neg hq]
    exact hF i

/-- **Escape lemma.**  From a state of `F`, every valid step either stays in `F` or writes the
value `1` into position `n-2`. -/
theorem InF_step (hn : 4 ≤ n) {s : State (Fin n)} (hs : InF s) {act : Action (Fin n)}
    (ha : act ∈ (T (by omega : 2 ≤ n)).acts) (hsat : s.Sat act.pre) :
    InF (step s act) ∨ (step s act) ⟨n - 2, by omega⟩ = true := by
  obtain ⟨lo, hi, hlo, hhi, hF⟩ := hs
  have hs2 := shaped2_of_mem_acts (by omega : 2 ≤ n) ha
  have hsatv : s act.pre.var = act.pre.val := hsat
  -- the two consequences of `F` used below
  have hmid : ∀ i : Fin n, i.val ≤ n - 2 → s i = true → lo ≤ i.val ∧ i.val ≤ hi := by
    intro i hi2 hsi
    rcases (hF i).mp hsi with h | h
    · omega
    · exact h
  rcases hs2 with ⟨hv, hp, he, hz⟩ | ⟨hv, hp, he, hz⟩ | ⟨hp, he, hvv⟩ | ⟨hp, he, hvv⟩ |
    ⟨hp, he, hsum, hside⟩ | ⟨hp, he, hsum, hside⟩
  · -- `seedUp` shape: writes `true` into the variable of value `0`; new ones-set `{n-1} ∪ [0,hi]`
    refine Or.inl ?_
    have heff0 : act.eff.var.val = 0 := hz
    refine ⟨0, hi, by omega, hhi, fun i => ?_⟩
    by_cases hq : i = act.eff.var
    · have hq0 : i.val = 0 := by rw [hq]; exact heff0
      exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => by rw [hq]; exact (step_eff' s act).trans he⟩
    · rw [step_of_ne s act hq]
      have hne : i.val ≠ 0 := by
        intro hc
        exact hq (Fin.ext (by rw [hc, heff0]))
      constructor
      · intro h
        rcases (hF i).mp h with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, h1.2⟩
      · intro h
        rcases h with h1 | h1
        · exact (hF i).mpr (Or.inl h1)
        · exact (hF i).mpr (Or.inr ⟨by omega, h1.2⟩)
  · -- `seedDn` shape: guard `s (n-2) = true`, impossible in `F`
    exfalso
    rw [hp] at hsatv
    have htrue : s act.pre.var = true := hsatv
    have hval : act.pre.var.val = n - 2 := by omega
    rcases (hF act.pre.var).mp htrue with h | h
    · omega
    · omega
  · -- `up` shape: writes `true` into `pre.var + 1`
    rw [hp] at hsatv
    have hguard : s act.pre.var = true := hsatv
    have hpre : lo ≤ act.pre.var.val ∧ act.pre.var.val ≤ hi := by
      refine hmid act.pre.var (by omega) hguard
    by_cases hlast : act.eff.var.val = n - 1
    · exact Or.inl (InF_reuse_true hlo hhi hF he (Or.inl hlast))
    by_cases hexit : act.eff.var.val = n - 2
    · refine Or.inr ?_
      have hvar : act.eff.var = ⟨n - 2, by omega⟩ := Fin.ext hexit
      rw [← hvar, step_eff', he]
    · -- `eff.var <= n-3`: new ones-set `{n-1} ∪ [lo, max hi eff.var]`
      refine Or.inl ?_
      refine ⟨lo, max hi act.eff.var.val, hlo, by omega, fun i => ?_⟩
      by_cases hiq : i = act.eff.var
      · subst hiq
        rw [step_eff', he]
        exact ⟨fun _ => Or.inr ⟨by omega, le_max_right _ _⟩, fun _ => rfl⟩
      · rw [step_of_ne s act hiq]
        have hne : i.val ≠ act.eff.var.val := by
          intro hc
          exact absurd (Fin.ext hc : i = act.eff.var) hiq
        rw [hF i]
        constructor
        · intro h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, by omega⟩
        · intro h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, by omega⟩
  · -- `dn` shape: writes `false` into `eff.var`, guard `s (eff.var+1) = false`
    rw [hp] at hsatv
    have hguard : s act.pre.var = false := hsatv
    have hpv : act.pre.var.val = act.eff.var.val + 1 := by omega
    by_cases hin : act.eff.var.val = n - 1 ∨ (lo ≤ act.eff.var.val ∧ act.eff.var.val ≤ hi)
    · have hnotlast : act.eff.var.val ≠ n - 1 := by omega
      rcases hin with h | h
      · exact absurd h hnotlast
      have hright : act.eff.var.val = hi := by
        have hnot : ¬ (lo ≤ act.pre.var.val ∧ act.pre.var.val ≤ hi) := by
          intro hh
          have htrue : s act.pre.var = true := (hF act.pre.var).mpr (Or.inr hh)
          rw [hguard] at htrue
          exact absurd htrue (by simp)
        omega
      by_cases hz0 : hi = 0
      · -- degenerate: the interval is `{0}` (or empty) and the write empties it
        refine Or.inl ?_
        refine ⟨1, 0, by omega, by omega, fun i => ?_⟩
        by_cases hiq : i = act.eff.var
        · subst hiq
          rw [step_eff', he]
          exact ⟨by simp, fun h => by omega⟩
        · rw [step_of_ne s act hiq]
          have hne : i.val ≠ 0 := by
            intro hc
            exact hiq (Fin.ext (by rw [hc, hright, hz0]))
          rw [hF i]
          constructor
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · omega
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · omega
      · -- ordinary: shrink the right end
        refine Or.inl ?_
        refine ⟨lo, hi - 1, hlo, by omega, fun i => ?_⟩
        by_cases hiq : i = act.eff.var
        · subst hiq
          rw [step_eff', he]
          have hh : act.eff.var.val = hi := hright
          exact ⟨by simp, fun h => by omega⟩
        · rw [step_of_ne s act hiq]
          have hne : i.val ≠ hi := by
            intro hc
            exact hiq (Fin.ext (by rw [hc, hright]))
          rw [hF i]
          constructor
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h.1, by omega⟩
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h.1, by omega⟩
    · exact Or.inl (InF_reuse_false hlo hhi hF he hin)
  · -- `jumpUp` shape: writes `true` into `eff.var`, guard `s (n - eff.var) = true`
    rw [hp] at hsatv
    have hguard : s act.pre.var = true := hsatv
    have hpv : act.pre.var.val = n - act.eff.var.val := by omega
    by_cases hin : act.eff.var.val = n - 1 ∨ (lo ≤ act.eff.var.val ∧ act.eff.var.val ≤ hi)
    · exact Or.inl (InF_reuse_true hlo hhi hF he hin)
    · -- the jump target is `1` and `hi = 0`; new ones-set `{n-1} ∪ [lo, 1]`
      have hq1 : act.eff.var.val = 1 := by
        rcases (hF act.pre.var).mp hguard with h | h
        · rw [hpv] at h; omega
        · omega
      have hhi0 : hi = 0 := by omega
      refine Or.inl ?_
      refine ⟨lo, 1, hlo, by omega, fun i => ?_⟩
      by_cases hiq : i = act.eff.var
      · subst hiq
        rw [step_eff', he]
        exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => rfl⟩
      · rw [step_of_ne s act hiq]
        have hne : i.val ≠ 1 := by
          intro hc
          exact absurd (Fin.ext (by rw [hc, hq1]) : i = act.eff.var) hiq
        rw [hF i]
        constructor
        · intro h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, by omega⟩
        · intro h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, by omega⟩
  · -- `jumpDn` shape: writes `false` into `eff.var`, guard `s (n-3-eff.var) = false`
    rw [hp] at hsatv
    have hguard : s act.pre.var = false := hsatv
    have hpv : act.pre.var.val = n - 3 - act.eff.var.val := by omega
    by_cases hin : act.eff.var.val = n - 1 ∨ (lo ≤ act.eff.var.val ∧ act.eff.var.val ≤ hi)
    · have hnotlast : act.eff.var.val ≠ n - 1 := by omega
      rcases hin with h | h
      · exact absurd h hnotlast
      have hright : act.eff.var.val = hi := by
        by_contra hne
        have hnot : ¬ (lo ≤ act.pre.var.val ∧ act.pre.var.val ≤ hi) := by
          intro hh
          have htrue : s act.pre.var = true := (hF act.pre.var).mpr (Or.inr hh)
          rw [hguard] at htrue
          exact absurd htrue (by simp)
        rcases Nat.eq_zero_or_pos act.pre.var.val with hz | hpos
        · have hlo1 : lo = 1 := by omega
          omega
        · omega
      by_cases hz0 : hi = 0
      · refine Or.inl ?_
        refine ⟨1, 0, by omega, by omega, fun i => ?_⟩
        by_cases hiq : i = act.eff.var
        · subst hiq
          rw [step_eff', he]
          exact ⟨by simp, fun h => by omega⟩
        · rw [step_of_ne s act hiq]
          have hne : i.val ≠ 0 := by
            intro hc
            exact hiq (Fin.ext (by rw [hc, hright, hz0]))
          rw [hF i]
          constructor
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · omega
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · omega
      · refine Or.inl ?_
        refine ⟨lo, hi - 1, hlo, by omega, fun i => ?_⟩
        by_cases hiq : i = act.eff.var
        · subst hiq
          rw [step_eff', he]
          have hh : act.eff.var.val = hi := hright
          exact ⟨by simp, fun h => by omega⟩
        · rw [step_of_ne s act hiq]
          have hne : i.val ≠ hi := by
            intro hc
            exact hiq (Fin.ext (by rw [hc, hright]))
          rw [hF i]
          constructor
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h.1, by omega⟩
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h.1, by omega⟩
    · exact Or.inl (InF_reuse_false hlo hhi hF he hin)

/-- `Suf 0` states are the empty-interval member of `F`. -/
theorem InF_of_suf0 (hn : 4 ≤ n) {s : State (Fin n)} (hs : Suf 0 s) : InF s := by
  refine ⟨1, 0, by omega, by omega, fun i => ?_⟩
  have h := hs i
  constructor
  · intro hsi
    have hnot : ¬ (i.val < n - 1) := by
      intro hlt
      have hf : s i = false := h.mpr ⟨Nat.zero_le _, hlt⟩
      rw [hf] at hsi
      exact absurd hsi (by simp)
    exact Or.inl (by omega)
  · intro hnew
    rcases hnew with htop | hmid
    · have hnot : ¬ (i.val < n - 1) := by omega
      have hnf : ¬ (s i = false) := fun hc => hnot (h.mp hc).2
      cases hsi : s i
      · exact absurd hsi hnf
      · rfl
    · omega

/-- No goal state lies in `F`. -/
theorem goal_not_InF (hn : 4 ≤ n) {s : State (Fin n)}
    (h1 : s ⟨n / 2 - 1, by omega⟩ = false) (h2 : s ⟨n / 2, by omega⟩ = true) : ¬ InF s := by
  intro hs
  obtain ⟨lo, hi, hlo, hhi, hF⟩ := hs
  have htop : ¬ ((⟨n / 2, by omega⟩ : Fin n).val = n - 1) := by
    show ¬ (n / 2 = n - 1)
    omega
  have hmem : lo ≤ n / 2 ∧ n / 2 ≤ hi := by
    rcases (hF ⟨n / 2, by omega⟩).mp h2 with h | h
    · exact absurd h htop
    · exact h
  have hnot : ¬ (lo ≤ n / 2 - 1 ∧ n / 2 - 1 ≤ hi) := by
    intro hh
    have hmem' := (hF ⟨n / 2 - 1, by omega⟩).mpr (Or.inr hh)
    rw [h1] at hmem'
    exact absurd hmem' (by simp)
  omega

/-! ### 2. The rank certificate for 1-writes -/

/-- The rank: `0` at the top variable, the position otherwise. -/
def rho (i : Fin n) : ℕ := if i.val = n - 1 then 0 else i.val

theorem rho_top {i : Fin n} (h : i.val = n - 1) : rho i = 0 := by simp [rho, h]

theorem rho_le (hn : 4 ≤ n) {act : Action (Fin n)} (ha : act ∈ (T (by omega : 2 ≤ n)).acts)
    (he : act.eff.val = true) :
    (act.pre.var = act.eff.var ∧ act.pre.val = true) ∨
      (act.pre.val = false ∧ rho act.eff.var ≤ 1) ∨
      (act.pre.val = true ∧ rho act.eff.var ≤ rho act.pre.var + 1) := by
  have hs2 := shaped2_of_mem_acts (by omega : 2 ≤ n) ha
  rcases hs2 with ⟨hv, hp, he', hz⟩ | ⟨hv, hp, he', hz⟩ | ⟨hp, he', hvv⟩ | ⟨hp, he', hvv⟩ |
    ⟨hp, he', hsum, hside⟩ | ⟨hp, he', hsum, hside⟩
  · -- seedUp
    exact Or.inr (Or.inl ⟨hp, by
      have h0 : act.eff.var = ⟨0, by omega⟩ := Fin.ext hz
      rw [h0]; simp [rho]⟩)
  · exact absurd he (by rw [he']; exact Bool.noConfusion)
  · -- up: `rho (pre+1) <= rho pre + 1`
    refine Or.inr (Or.inr ⟨hp, ?_⟩)
    have hval : act.eff.var.val = act.pre.var.val + 1 := hvv
    by_cases hlast : act.eff.var.val = n - 1
    · rw [rho_top hlast]; omega
    · have hpv : act.pre.var.val = act.eff.var.val - 1 := by omega
      have hpl : act.pre.var.val ≠ n - 1 := by omega
      simp only [rho]
      rw [if_neg hlast, if_neg hpl]
      omega
  · exact absurd he (by rw [he']; exact Bool.noConfusion)
  · -- jumpUp
    refine Or.inr (Or.inr ⟨hp, ?_⟩)
    have hq : act.eff.var.val = n - act.pre.var.val := by omega
    have hqne : act.eff.var.val ≠ n - 1 := by omega
    have hpne : act.pre.var.val ≠ act.eff.var.val := by omega
    by_cases hpl : act.pre.var.val = n - 1
    · simp only [rho]; rw [if_neg hqne, if_pos hpl]; omega
    · simp only [rho]; rw [if_neg hqne, if_neg hpl]; omega
  · exact absurd he (by rw [he']; exact Bool.noConfusion)

/-- One step of the rank invariant. -/
theorem rho_step (hn : 4 ≤ n) {s : State (Fin n)} {t : ℕ}
    (h : ∀ i : Fin n, s i = true → rho i ≤ t) {act : Action (Fin n)}
    (ha : act ∈ (T (by omega : 2 ≤ n)).acts) (hsat : s.Sat act.pre) :
    ∀ i : Fin n, step s act i = true → rho i ≤ t + 1 := by
  intro i hi
  by_cases hq : i = act.eff.var
  · subst hq
    rw [step_eff'] at hi
    have he : act.eff.val = true := hi
    rcases rho_le hn ha he with ⟨hpv, hpval⟩ | ⟨_, hle⟩ | ⟨hpval, hle⟩
    · -- the written variable was already `1`: the invariant applies to the previous state
      have hold : s act.eff.var = true := by
        rw [← hpv]
        exact hsat.trans hpval
      have := h act.eff.var hold
      omega
    · omega
    · have hold : s act.pre.var = true := hsat.trans hpval
      have h2 := h act.pre.var hold
      omega
  · rw [step_of_ne s act hq] at hi
    exact le_trans (h i hi) (by omega)

/-- **The rank invariant**: in any valid plan from a state with `rho ≤ 0` on its ones, a `1` at
position `p` needs at least `rho p` steps. -/
theorem rho_run (hn : 4 ≤ n) (π : List (Action (Fin n))) :
    ∀ (s : State (Fin n)) (t : ℕ), (∀ i : Fin n, s i = true → rho i ≤ t) →
      (T (by omega : 2 ≤ n)).Valid s π →
      ∀ i : Fin n, run s π i = true → rho i ≤ t + π.length := by
  induction π with
  | nil =>
      intro s t h _ i hi
      simpa using h i hi
  | cons act rest ih =>
      intro s t h hv i hi
      rw [show run s (act :: rest) = run (step s act) rest from rfl] at hi
      obtain ⟨ha, hsat, hv'⟩ := hv
      rw [List.length_cons]
      have h' := ih (step s act) (t + 1) (rho_step hn h ha hsat) hv' i hi
      omega

/-- **A `1` at position `n-2` costs at least `n-2` steps from `0^(n-1) 1`.** -/
theorem first_one_ge (hn : 4 ≤ n) {s : State (Fin n)} (hs : Suf 0 s)
    {π : List (Action (Fin n))} (hv : (T (by omega : 2 ≤ n)).Valid s π)
    (h : run s π ⟨n - 2, by omega⟩ = true) : n - 2 ≤ π.length := by
  have hstart : ∀ i : Fin n, s i = true → rho i ≤ 0 := by
    intro i hi
    have h1 := hs i
    have hnot : ¬ (0 ≤ i.val ∧ i.val < n - 1) := by
      intro hh
      have : s i = false := (h1).mpr hh
      rw [this] at hi
      exact absurd hi (by simp)
    have htop : i.val = n - 1 := by omega
    rw [rho_top htop]
  have := rho_run hn π s 0 hstart hv ⟨n - 2, by omega⟩ h
  have hr : rho (⟨n - 2, by omega⟩ : Fin n) = n - 2 := by
    simp only [rho]
    rw [if_neg (by omega)]
  omega

/-! ### 3. The escape iteration -/

/-- From an `F` state, a valid plan either stays in `F` or reaches a state with `x (n-2) = 1`. -/
theorem InF_run (hn : 4 ≤ n) (π : List (Action (Fin n))) :
    ∀ (s : State (Fin n)), InF s → (T (by omega : 2 ≤ n)).Valid s π →
      InF (run s π) ∨ ∃ π₁ π₂, π = π₁ ++ π₂ ∧ (run s π₁) ⟨n - 2, by omega⟩ = true := by
  induction π with
  | nil =>
      intro s hs _
      exact Or.inl hs
  | cons act rest ih =>
      intro s hs hv
      obtain ⟨ha, hsat, hv'⟩ := hv
      rcases InF_step hn hs ha hsat with hstep | hexit
      · rcases ih (step s act) hstep hv' with hin | ⟨π₁, π₂, heq, hhit⟩
        · exact Or.inl (by rw [show run s (act :: rest) = run (step s act) rest from rfl]; exact hin)
        · exact Or.inr ⟨act :: π₁, π₂, by rw [heq]; rfl, hhit⟩
      · exact Or.inr ⟨[act], rest, rfl, hexit⟩

/-! ### 4. The bounds -/

/-- **`2 * n - 3 <= minLen (Tail n)`**: the suffix crossing costs `n-1`, and escaping the
family `F` costs another `n-2`. -/
theorem minLen_Tail_ge (hn : 4 ≤ n) : 2 * n - 3 ≤ minLen (Tail (by omega : 2 ≤ n)) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (tail_solvable hn2)
  have hinit : (Tail hn2).init = fun _ => true := rfl
  have hvalid : (T hn2).Valid (fun _ => true) π :=
    valid_acts (T := Tail hn2) (T' := T hn2) (by rfl) (s := fun _ => true) hsol.1
  have hgoal : ∀ l ∈ (T hn2).goal, (run (fun _ => true) π).Sat l := hsol.2
  -- no goal state is a `Suf` state
  have hne : ∀ k', ¬ Suf k' (run (fun _ => true) π) := fun k' => goal_not_suf hn2 hn hgoal k'
  obtain ⟨σ₁, σ₂, heq, hsuf⟩ :=
    first_suf_zero hn2 π (fun _ => true) (n - 1) (by omega) (by omega) suf_all_ones hvalid hne
  -- the crossing costs `n-1`
  have hv₁ : (T hn2).Valid (fun _ => true) σ₁ := valid_append_left hn2 (by rw [← heq]; exact hvalid)
  have hlen₁ : n - 1 ≤ σ₁.length := by
    have h3 := suf_chain hn2 σ₁ (fun _ => true) (n - 1) (by omega) (by omega) suf_all_ones hv₁ 0 hsuf (by omega)
    simpa using h3
  -- the second phase: escape `F`, which costs another `n-2`
  have hv₂ : (T hn2).Valid (run (fun _ => true) σ₁) σ₂ := valid_append_right hn2 (by rw [← heq]; exact hvalid)
  have hF₀ : InF (run (fun _ => true) σ₁) := InF_of_suf0 hn hsuf
  have hgoal₂ : ∀ l ∈ (T hn2).goal, (run (run (fun _ => true) σ₁) σ₂).Sat l := by
    intro l hl
    have h2 := hgoal l hl
    rwa [heq, run_append'] at h2
  have hnotF : ¬ InF (run (run (fun _ => true) σ₁) σ₂) := by
    refine goal_not_InF hn ?_ ?_
    · exact hgoal₂ _ (by show (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ goalF hn2; simp [TwoGoalAll.goalF])
    · exact hgoal₂ _ (by show (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ goalF hn2; simp [TwoGoalAll.goalF])
  have hesc := InF_run hn σ₂ (run (fun _ => true) σ₁) hF₀ hv₂
  rcases hesc with hin | ⟨τ₁, τ₂, heq₂, hhit⟩
  · exact absurd hin hnotF
  · have hvτ : (T hn2).Valid (run (fun _ => true) σ₁) τ₁ := by
      rw [heq₂] at hv₂
      exact valid_append_left hn2 hv₂
    have hlen₂ : n - 2 ≤ τ₁.length := first_one_ge hn hsuf hvτ hhit
    rw [← hlen, heq, heq₂, List.length_append, List.length_append]
    omega

/-- **`3 * n - 3 <= minLen (T n)`** — the previous best all-`n` two-goal bound was `2 * n`. -/
theorem minLen_T_ge_three (hn : 4 ≤ n) : 3 * n - 3 ≤ minLen (T (by omega : 2 ≤ n)) := by
  have hn2 : 2 ≤ n := by omega
  have h := minLen_T_eq hn2
  have h2 := minLen_Tail_ge hn
  omega

#print axioms Strips11.M3T.InF_step
#print axioms Strips11.M3T.first_one_ge
#print axioms Strips11.M3T.InF_run
#print axioms Strips11.M3T.minLen_Tail_ge
#print axioms Strips11.M3T.minLen_T_ge_three

end M3T
end Strips11
