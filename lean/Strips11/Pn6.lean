/-
**A machine-checked improvement of the certified relocation constant: `5/6 · n²` at `n = 6`.**

Until now the largest *machine-checked* relocation lower bound in the tree was `T8`
(`Hole8.lean`): `n = 8`, `51` relocations, i.e. `51/64 = 0.796875 · n²` (addendum 58).  The
larger datum `30 = 0.833 · 6²` at `n = 6` quoted in the same addendum was only computed
(0-1 BFS), never certified; the certified `n = 6` record was `18`.  This file certifies it.

The instance is Edelkamp–Jonsson's scaling system `Pₙ` from `pn.py` at `n = 6` (the twisted
cycle `i ↦ i+1` on both signs, the wrap `5 ↦ 0` in both signs, and the chord `x₂=0 → x₀=1`),
whose actions are all relocations:

* `TT` — `n = 6`, **total** goal `x₀x̄₁x₂x₃x̄₄x₅` (`|G| = 6`): the exact minimum relocation
  count is `30`, so `reloc ≥ 5/6 · n²` (`TT_ratio`);
* `TH` — the same actions and `|G| = 5` (the literal `x₃` deleted): the exact minimum is `29`,
  so `reloc ≥ 0.805 · n²` in the **one-hole** regime `|G| = n − 1` (`TH_ratio`), against
  `0.796875` certified by `T8`.

Both bounds are by the relocation potential method (`RelocPot.reloc_lower_bound`) with
kernel-checked tables (`rhoT`, `rhoH`: the exact number of relocations from each of the 64
states to a goal state), and both are attained by explicit plans (`planT`, `planH`), so the
numbers are exact, not just lower bounds.  The file elaborates in seconds — it is the cheap
reproduction of the constant, unlike `Hole8.lean` (four minutes).

No `sorry`; standard axioms only.
-/
import Strips11.RelocPot
import Strips11.Bellman

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace Strips11
namespace Pn6

open Witness

local instance : Fintype (Action (Fin 6)) :=
  Fintype.ofEquiv (Lit (Fin 6) × Lit (Fin 6))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The 13 actions of `P₆`: both signs of the twisted cycle, both wraps, and the chord. -/
def actL : List (Action (Fin 6)) := [
  ⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩, ⟨⟨1, false⟩, ⟨2, false⟩⟩, ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩, ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨0, true⟩⟩, ⟨⟨5, true⟩, ⟨0, false⟩⟩, ⟨⟨2, false⟩, ⟨0, true⟩⟩]

/-- The total goal of the far state `x₀x̄₁x₂x₃x̄₄x₅`. -/
def goalT : Finset (Lit (Fin 6)) :=
  {⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, false⟩, ⟨5, true⟩}

/-- The one-hole goal: the same without `x₃`. -/
def goalH : Finset (Lit (Fin 6)) :=
  {⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨4, false⟩, ⟨5, true⟩}

def TT : Task (Fin 6) := { init := fun _ => false, goal := goalT, acts := actL.toFinset }
def TH : Task (Fin 6) := { init := fun _ => false, goal := goalH, acts := actL.toFinset }

/-- Encode a state as a number in `[0, 64)`. -/
def encv (s : State (Fin 6)) : ℕ := ∑ v : Fin 6, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 6)) : encv s < 64 := by
  have h : ∀ t : State (Fin 6), encv t < 64 := by decide
  exact h s

def enc (s : State (Fin 6)) : Fin 64 := ⟨encv s, encv_lt s⟩

/-- Exact relocation potential of `TT` (`1000` on states with no goal state downstream). -/
def rhoT (i : Fin 64) : ℕ :=
  match (i : ℕ) with
  | 0 => 30
  | 1 => 29
  | 2 => 27
  | 3 => 28
  | 4 => 25
  | 5 => 24
  | 6 => 26
  | 7 => 27
  | 8 => 23
  | 9 => 22
  | 10 => 8
  | 11 => 21
  | 12 => 24
  | 13 => 23
  | 14 => 25
  | 15 => 26
  | 16 => 21
  | 17 => 20
  | 18 => 6
  | 19 => 19
  | 20 => 4
  | 21 => 3
  | 22 => 5
  | 23 => 18
  | 24 => 22
  | 25 => 21
  | 26 => 7
  | 27 => 20
  | 28 => 23
  | 29 => 22
  | 30 => 24
  | 31 => 25
  | 32 => 19
  | 33 => 18
  | 34 => 16
  | 35 => 17
  | 36 => 14
  | 37 => 1
  | 38 => 15
  | 39 => 16
  | 40 => 12
  | 41 => 11
  | 42 => 9
  | 43 => 10
  | 44 => 13
  | 45 => 0
  | 46 => 14
  | 47 => 15
  | 48 => 20
  | 49 => 19
  | 50 => 17
  | 51 => 18
  | 52 => 15
  | 53 => 2
  | 54 => 16
  | 55 => 17
  | 56 => 21
  | 57 => 20
  | 58 => 18
  | 59 => 19
  | 60 => 22
  | 61 => 21
  | 62 => 23
  | 63 => 24
  | _ => 1000

/-- Exact relocation potential of `TH`. -/
def rhoH (i : Fin 64) : ℕ :=
  match (i : ℕ) with
  | 0 => 29
  | 1 => 28
  | 2 => 26
  | 3 => 27
  | 4 => 24
  | 5 => 23
  | 6 => 25
  | 7 => 26
  | 8 => 22
  | 9 => 21
  | 10 => 7
  | 11 => 20
  | 12 => 23
  | 13 => 22
  | 14 => 24
  | 15 => 25
  | 16 => 20
  | 17 => 19
  | 18 => 5
  | 19 => 18
  | 20 => 3
  | 21 => 2
  | 22 => 4
  | 23 => 17
  | 24 => 21
  | 25 => 20
  | 26 => 6
  | 27 => 19
  | 28 => 22
  | 29 => 21
  | 30 => 23
  | 31 => 24
  | 32 => 18
  | 33 => 17
  | 34 => 15
  | 35 => 16
  | 36 => 13
  | 37 => 0
  | 38 => 14
  | 39 => 15
  | 40 => 11
  | 41 => 10
  | 42 => 8
  | 43 => 9
  | 44 => 12
  | 45 => 0
  | 46 => 13
  | 47 => 14
  | 48 => 19
  | 49 => 18
  | 50 => 16
  | 51 => 17
  | 52 => 14
  | 53 => 1
  | 54 => 15
  | 55 => 16
  | 56 => 20
  | 57 => 19
  | 58 => 17
  | 59 => 18
  | 60 => 21
  | 61 => 20
  | 62 => 22
  | 63 => 23
  | _ => 1000

/-! ### The total-goal certificate -/

theorem rhoT_init : rhoT (enc TT.init) = 30 := by decide

theorem rhoT_goal : ∀ s : State (Fin 6), (∀ l ∈ TT.goal, s.Sat l) → rhoT (enc s) = 0 := by decide

theorem rhoT_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rhoT (enc s) ≤ (if isRelocB a then 1 else 0) + rhoT (enc (step s a)) := by decide

/-- **Every plan solving `TT` has at least 30 relocations.** -/
theorem TT_reloc_lower : ∀ π : List (Action (Fin 6)), TT.Solves π → 30 ≤ relocCount π := by
  intro π hπ
  have hstep : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ TT.acts → s.Sat a.pre →
      rhoT (enc s) ≤ (if isRelocB a then 1 else 0) + rhoT (enc (step s a)) := by
    intro s a ha hs
    exact rhoT_step s a (by simpa [TT] using ha) hs
  have := RelocPot.reloc_lower_bound (T := TT) (ρ := fun s => rhoT (enc s)) rhoT_goal hstep hπ
  simpa [rhoT_init] using this

/-- An optimal plan of `TT`. -/
def planT : List (Action (Fin 6)) := [
  ⟨⟨5, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨5, true⟩⟩, ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩, ⟨⟨1, false⟩, ⟨2, false⟩⟩, ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩, ⟨⟨2, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩, ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩, ⟨⟨1, false⟩, ⟨2, false⟩⟩, ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨5, true⟩, ⟨0, false⟩⟩, ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩, ⟨⟨2, false⟩, ⟨3, false⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩, ⟨⟨5, false⟩, ⟨0, true⟩⟩, ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩
  ]

theorem planT_solves : TT.Solves planT := by decide

theorem planT_len : relocCount planT = 30 := by decide

/-- **The exact minimum: 30 relocations, both directions.** -/
theorem TT_reloc_exact : (∀ π : List (Action (Fin 6)), TT.Solves π → 30 ≤ relocCount π) ∧
    ∃ π : List (Action (Fin 6)), TT.Solves π ∧ relocCount π = 30 :=
  ⟨TT_reloc_lower, planT, planT_solves, planT_len⟩

/-- **The certified constant `5/6` at `n = 6`:** every solving plan satisfies
`(5/6) n² ≤ reloc`, i.e. `5 · 6² ≤ 6 · reloc`. -/
theorem TT_ratio : ∀ π : List (Action (Fin 6)), TT.Solves π → 5 * 6 ^ 2 ≤ 6 * relocCount π := by
  intro π hπ
  have h := TT_reloc_lower π hπ
  omega

theorem TT_goal_card : TT.goal.card = 6 := by decide

/-! ### The one-hole certificate `|G| = n − 1` -/

theorem rhoH_init : rhoH (enc TH.init) = 29 := by decide

theorem rhoH_goal : ∀ s : State (Fin 6), (∀ l ∈ TH.goal, s.Sat l) → rhoH (enc s) = 0 := by decide

theorem rhoH_step : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ actL → s.Sat a.pre →
    rhoH (enc s) ≤ (if isRelocB a then 1 else 0) + rhoH (enc (step s a)) := by decide

/-- **Every plan solving `TH` has at least 29 relocations.** -/
theorem TH_reloc_lower : ∀ π : List (Action (Fin 6)), TH.Solves π → 29 ≤ relocCount π := by
  intro π hπ
  have hstep : ∀ (s : State (Fin 6)) (a : Action (Fin 6)), a ∈ TH.acts → s.Sat a.pre →
      rhoH (enc s) ≤ (if isRelocB a then 1 else 0) + rhoH (enc (step s a)) := by
    intro s a ha hs
    exact rhoH_step s a (by simpa [TH] using ha) hs
  have := RelocPot.reloc_lower_bound (T := TH) (ρ := fun s => rhoH (enc s)) rhoH_goal hstep hπ
  simpa [rhoH_init] using this

/-- An optimal plan of `TH`. -/
def planH : List (Action (Fin 6)) := [
  ⟨⟨5, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩, ⟨⟨4, true⟩, ⟨5, true⟩⟩, ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩, ⟨⟨1, false⟩, ⟨2, false⟩⟩, ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩, ⟨⟨2, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩, ⟨⟨2, true⟩, ⟨3, true⟩⟩, ⟨⟨5, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩, ⟨⟨1, false⟩, ⟨2, false⟩⟩, ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨5, true⟩, ⟨0, false⟩⟩, ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩, ⟨⟨2, false⟩, ⟨3, false⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩, ⟨⟨5, false⟩, ⟨0, true⟩⟩, ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩
  ]

theorem planH_solves : TH.Solves planH := by decide

theorem planH_len : relocCount planH = 29 := by decide

theorem TH_goal_card : TH.goal.card = 5 := by decide

/-- **`|G| = n − 1` needs `29 > 0.805 n²` relocations at `n = 6`**, improving the certified
one-hole constant `0.796875` of `T8`. -/
theorem TH_ratio : ∀ π : List (Action (Fin 6)), TH.Solves π → 79 * 6 ^ 2 ≤ 100 * relocCount π := by
  intro π hπ
  have h := TH_reloc_lower π hπ
  omega

end Pn6
end Strips11
