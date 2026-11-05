/-
  A NEW CERTIFIED RECORD: `minLen = 65` on 9 variables (swarm smw3zfbu4, member m7).

  The engine family (`5`-variable hub + two-lane one-way track of `L` cells, `n = 5 + L`) is an exact
  QUADRATIC family: `minLen = (n^2 + 11n - 50)/2` for ODD `n` and `(n^2 + 11n - 70)/2` for EVEN `n`
  (16, 38, 41, 65, 70, 96, 103, 131, ... for `n = 6..13`; the parity dependence is the alternating
  track goal).  So `max minLen >= n^2/2 + 5.5 n - 35` and `minLen/n^2 -> 1/2` from above.

  This file machine-checks the first certified value above the tree's previous record: an explicit
  task on 9 variables (the engine at `L = 4`) with a full distance table `rho`
  (`rho_init`, `rho_goal`, `rho_step` by `decide`) and an explicit plan, giving

      T_minLen : minLen T = 65

  (the tree's certified record was 59 at `n = 8`; the previously recorded 62 at `n = 9` was a search
  value that this family beats).  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Bellman

set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000000

namespace Strips11
namespace EngCert9

open Witness

local instance : Fintype (Action (Fin 9)) :=
  Fintype.ofEquiv (Lit (Fin 9) × Lit (Fin 9))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The 9 goal literals (a total assignment). -/
def goalL : List (Lit (Fin 9)) := [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, true⟩, ⟨7, false⟩, ⟨8, true⟩]

/-- The actions the plan uses. -/
def actL : List (Action (Fin 9)) := [
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨7, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩
  ]

def T : Task (Fin 9) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 9)) : ℕ := ∑ v : Fin 9, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 9)) : encv s < 512 := by
  have h : ∀ t : State (Fin 9), encv t < 512 := by decide
  exact h s

def enc (s : State (Fin 9)) : Fin 512 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state (1000 = unreachable). -/
def rhoT_l_l_l_l_l_l_l_l_l (_ : ℕ) : ℕ := 65
def rhoT_l_l_l_l_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_l_l_l_l_l (i : ℕ) : ℕ := if i < 1 then rhoT_l_l_l_l_l_l_l_l_l i else rhoT_l_l_l_l_l_l_l_l_r i
def rhoT_l_l_l_l_l_l_l_r_l (_ : ℕ) : ℕ := 62
def rhoT_l_l_l_l_l_l_l_r_r (_ : ℕ) : ℕ := 13
def rhoT_l_l_l_l_l_l_l_r (i : ℕ) : ℕ := if i < 3 then rhoT_l_l_l_l_l_l_l_r_l i else rhoT_l_l_l_l_l_l_l_r_r i
def rhoT_l_l_l_l_l_l_l (i : ℕ) : ℕ := if i < 2 then rhoT_l_l_l_l_l_l_l_l i else rhoT_l_l_l_l_l_l_l_r i
def rhoT_l_l_l_l_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_l_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_l_l_l_r_l (i : ℕ) : ℕ := if i < 5 then rhoT_l_l_l_l_l_l_r_l_l i else rhoT_l_l_l_l_l_l_r_l_r i
def rhoT_l_l_l_l_l_l_r_r_l (_ : ℕ) : ℕ := 61
def rhoT_l_l_l_l_l_l_r_r_r (_ : ℕ) : ℕ := 12
def rhoT_l_l_l_l_l_l_r_r (i : ℕ) : ℕ := if i < 7 then rhoT_l_l_l_l_l_l_r_r_l i else rhoT_l_l_l_l_l_l_r_r_r i
def rhoT_l_l_l_l_l_l_r (i : ℕ) : ℕ := if i < 6 then rhoT_l_l_l_l_l_l_r_l i else rhoT_l_l_l_l_l_l_r_r i
def rhoT_l_l_l_l_l_l (i : ℕ) : ℕ := if i < 4 then rhoT_l_l_l_l_l_l_l i else rhoT_l_l_l_l_l_l_r i
def rhoT_l_l_l_l_l_r_l_l_l (_ : ℕ) : ℕ := 56
def rhoT_l_l_l_l_l_r_l_l_r (_ : ℕ) : ℕ := 55
def rhoT_l_l_l_l_l_r_l_l (i : ℕ) : ℕ := if i < 9 then rhoT_l_l_l_l_l_r_l_l_l i else rhoT_l_l_l_l_l_r_l_l_r i
def rhoT_l_l_l_l_l_r_l_r_l (_ : ℕ) : ℕ := 57
def rhoT_l_l_l_l_l_r_l_r_r (_ : ℕ) : ℕ := 52
def rhoT_l_l_l_l_l_r_l_r (i : ℕ) : ℕ := if i < 11 then rhoT_l_l_l_l_l_r_l_r_l i else rhoT_l_l_l_l_l_r_l_r_r i
def rhoT_l_l_l_l_l_r_l (i : ℕ) : ℕ := if i < 10 then rhoT_l_l_l_l_l_r_l_l i else rhoT_l_l_l_l_l_r_l_r i
def rhoT_l_l_l_l_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_l_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_l_l_r_r_l (i : ℕ) : ℕ := if i < 13 then rhoT_l_l_l_l_l_r_r_l_l i else rhoT_l_l_l_l_l_r_r_l_r i
def rhoT_l_l_l_l_l_r_r_r_l (_ : ℕ) : ℕ := 60
def rhoT_l_l_l_l_l_r_r_r_r (_ : ℕ) : ℕ := 51
def rhoT_l_l_l_l_l_r_r_r (i : ℕ) : ℕ := if i < 15 then rhoT_l_l_l_l_l_r_r_r_l i else rhoT_l_l_l_l_l_r_r_r_r i
def rhoT_l_l_l_l_l_r_r (i : ℕ) : ℕ := if i < 14 then rhoT_l_l_l_l_l_r_r_l i else rhoT_l_l_l_l_l_r_r_r i
def rhoT_l_l_l_l_l_r (i : ℕ) : ℕ := if i < 12 then rhoT_l_l_l_l_l_r_l i else rhoT_l_l_l_l_l_r_r i
def rhoT_l_l_l_l_l (i : ℕ) : ℕ := if i < 8 then rhoT_l_l_l_l_l_l i else rhoT_l_l_l_l_l_r i
def rhoT_l_l_l_l_r_l_l_l_l (_ : ℕ) : ℕ := 64
def rhoT_l_l_l_l_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_l_r_l_l_l (i : ℕ) : ℕ := if i < 17 then rhoT_l_l_l_l_r_l_l_l_l i else rhoT_l_l_l_l_r_l_l_l_r i
def rhoT_l_l_l_l_r_l_l_r_l (_ : ℕ) : ℕ := 63
def rhoT_l_l_l_l_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_l_r_l_l_r (i : ℕ) : ℕ := if i < 19 then rhoT_l_l_l_l_r_l_l_r_l i else rhoT_l_l_l_l_r_l_l_r_r i
def rhoT_l_l_l_l_r_l_l (i : ℕ) : ℕ := if i < 18 then rhoT_l_l_l_l_r_l_l_l i else rhoT_l_l_l_l_r_l_l_r i
def rhoT_l_l_l_l_r_l_r_l_l (_ : ℕ) : ℕ := 13
def rhoT_l_l_l_l_r_l_r_l_r (_ : ℕ) : ℕ := 12
def rhoT_l_l_l_l_r_l_r_l (i : ℕ) : ℕ := if i < 21 then rhoT_l_l_l_l_r_l_r_l_l i else rhoT_l_l_l_l_r_l_r_l_r i
def rhoT_l_l_l_l_r_l_r_r_l (_ : ℕ) : ℕ := 60
def rhoT_l_l_l_l_r_l_r_r_r (_ : ℕ) : ℕ := 11
def rhoT_l_l_l_l_r_l_r_r (i : ℕ) : ℕ := if i < 23 then rhoT_l_l_l_l_r_l_r_r_l i else rhoT_l_l_l_l_r_l_r_r_r i
def rhoT_l_l_l_l_r_l_r (i : ℕ) : ℕ := if i < 22 then rhoT_l_l_l_l_r_l_r_l i else rhoT_l_l_l_l_r_l_r_r i
def rhoT_l_l_l_l_r_l (i : ℕ) : ℕ := if i < 20 then rhoT_l_l_l_l_r_l_l i else rhoT_l_l_l_l_r_l_r i
def rhoT_l_l_l_l_r_r_l_l_l (_ : ℕ) : ℕ := 55
def rhoT_l_l_l_l_r_r_l_l_r (_ : ℕ) : ℕ := 54
def rhoT_l_l_l_l_r_r_l_l (i : ℕ) : ℕ := if i < 25 then rhoT_l_l_l_l_r_r_l_l_l i else rhoT_l_l_l_l_r_r_l_l_r i
def rhoT_l_l_l_l_r_r_l_r_l (_ : ℕ) : ℕ := 58
def rhoT_l_l_l_l_r_r_l_r_r (_ : ℕ) : ℕ := 53
def rhoT_l_l_l_l_r_r_l_r (i : ℕ) : ℕ := if i < 27 then rhoT_l_l_l_l_r_r_l_r_l i else rhoT_l_l_l_l_r_r_l_r_r i
def rhoT_l_l_l_l_r_r_l (i : ℕ) : ℕ := if i < 26 then rhoT_l_l_l_l_r_r_l_l i else rhoT_l_l_l_l_r_r_l_r i
def rhoT_l_l_l_l_r_r_r_l_l (_ : ℕ) : ℕ := 14
def rhoT_l_l_l_l_r_r_r_l_r (_ : ℕ) : ℕ := 13
def rhoT_l_l_l_l_r_r_r_l (i : ℕ) : ℕ := if i < 29 then rhoT_l_l_l_l_r_r_r_l_l i else rhoT_l_l_l_l_r_r_r_l_r i
def rhoT_l_l_l_l_r_r_r_r_l (_ : ℕ) : ℕ := 59
def rhoT_l_l_l_l_r_r_r_r_r (_ : ℕ) : ℕ := 50
def rhoT_l_l_l_l_r_r_r_r (i : ℕ) : ℕ := if i < 31 then rhoT_l_l_l_l_r_r_r_r_l i else rhoT_l_l_l_l_r_r_r_r_r i
def rhoT_l_l_l_l_r_r_r (i : ℕ) : ℕ := if i < 30 then rhoT_l_l_l_l_r_r_r_l i else rhoT_l_l_l_l_r_r_r_r i
def rhoT_l_l_l_l_r_r (i : ℕ) : ℕ := if i < 28 then rhoT_l_l_l_l_r_r_l i else rhoT_l_l_l_l_r_r_r i
def rhoT_l_l_l_l_r (i : ℕ) : ℕ := if i < 24 then rhoT_l_l_l_l_r_l i else rhoT_l_l_l_l_r_r i
def rhoT_l_l_l_l (i : ℕ) : ℕ := if i < 16 then rhoT_l_l_l_l_l i else rhoT_l_l_l_l_r i
def rhoT_l_l_l_r_l_l_l_l_l (_ : ℕ) : ℕ := 44
def rhoT_l_l_l_r_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_r_l_l_l_l (i : ℕ) : ℕ := if i < 33 then rhoT_l_l_l_r_l_l_l_l_l i else rhoT_l_l_l_r_l_l_l_l_r i
def rhoT_l_l_l_r_l_l_l_r_l (_ : ℕ) : ℕ := 41
def rhoT_l_l_l_r_l_l_l_r_r (_ : ℕ) : ℕ := 12
def rhoT_l_l_l_r_l_l_l_r (i : ℕ) : ℕ := if i < 35 then rhoT_l_l_l_r_l_l_l_r_l i else rhoT_l_l_l_r_l_l_l_r_r i
def rhoT_l_l_l_r_l_l_l (i : ℕ) : ℕ := if i < 34 then rhoT_l_l_l_r_l_l_l_l i else rhoT_l_l_l_r_l_l_l_r i
def rhoT_l_l_l_r_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_r_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_r_l_l_r_l (i : ℕ) : ℕ := if i < 37 then rhoT_l_l_l_r_l_l_r_l_l i else rhoT_l_l_l_r_l_l_r_l_r i
def rhoT_l_l_l_r_l_l_r_r_l (_ : ℕ) : ℕ := 40
def rhoT_l_l_l_r_l_l_r_r_r (_ : ℕ) : ℕ := 11
def rhoT_l_l_l_r_l_l_r_r (i : ℕ) : ℕ := if i < 39 then rhoT_l_l_l_r_l_l_r_r_l i else rhoT_l_l_l_r_l_l_r_r_r i
def rhoT_l_l_l_r_l_l_r (i : ℕ) : ℕ := if i < 38 then rhoT_l_l_l_r_l_l_r_l i else rhoT_l_l_l_r_l_l_r_r i
def rhoT_l_l_l_r_l_l (i : ℕ) : ℕ := if i < 36 then rhoT_l_l_l_r_l_l_l i else rhoT_l_l_l_r_l_l_r i
def rhoT_l_l_l_r_l_r_l_l_l (_ : ℕ) : ℕ := 45
def rhoT_l_l_l_r_l_r_l_l_r (_ : ℕ) : ℕ := 54
def rhoT_l_l_l_r_l_r_l_l (i : ℕ) : ℕ := if i < 41 then rhoT_l_l_l_r_l_r_l_l_l i else rhoT_l_l_l_r_l_r_l_l_r i
def rhoT_l_l_l_r_l_r_l_r_l (_ : ℕ) : ℕ := 46
def rhoT_l_l_l_r_l_r_l_r_r (_ : ℕ) : ℕ := 51
def rhoT_l_l_l_r_l_r_l_r (i : ℕ) : ℕ := if i < 43 then rhoT_l_l_l_r_l_r_l_r_l i else rhoT_l_l_l_r_l_r_l_r_r i
def rhoT_l_l_l_r_l_r_l (i : ℕ) : ℕ := if i < 42 then rhoT_l_l_l_r_l_r_l_l i else rhoT_l_l_l_r_l_r_l_r i
def rhoT_l_l_l_r_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_r_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_r_l_r_r_l (i : ℕ) : ℕ := if i < 45 then rhoT_l_l_l_r_l_r_r_l_l i else rhoT_l_l_l_r_l_r_r_l_r i
def rhoT_l_l_l_r_l_r_r_r_l (_ : ℕ) : ℕ := 49
def rhoT_l_l_l_r_l_r_r_r_r (_ : ℕ) : ℕ := 50
def rhoT_l_l_l_r_l_r_r_r (i : ℕ) : ℕ := if i < 47 then rhoT_l_l_l_r_l_r_r_r_l i else rhoT_l_l_l_r_l_r_r_r_r i
def rhoT_l_l_l_r_l_r_r (i : ℕ) : ℕ := if i < 46 then rhoT_l_l_l_r_l_r_r_l i else rhoT_l_l_l_r_l_r_r_r i
def rhoT_l_l_l_r_l_r (i : ℕ) : ℕ := if i < 44 then rhoT_l_l_l_r_l_r_l i else rhoT_l_l_l_r_l_r_r i
def rhoT_l_l_l_r_l (i : ℕ) : ℕ := if i < 40 then rhoT_l_l_l_r_l_l i else rhoT_l_l_l_r_l_r i
def rhoT_l_l_l_r_r_l_l_l_l (_ : ℕ) : ℕ := 43
def rhoT_l_l_l_r_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_r_r_l_l_l (i : ℕ) : ℕ := if i < 49 then rhoT_l_l_l_r_r_l_l_l_l i else rhoT_l_l_l_r_r_l_l_l_r i
def rhoT_l_l_l_r_r_l_l_r_l (_ : ℕ) : ℕ := 42
def rhoT_l_l_l_r_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_l_r_r_l_l_r (i : ℕ) : ℕ := if i < 51 then rhoT_l_l_l_r_r_l_l_r_l i else rhoT_l_l_l_r_r_l_l_r_r i
def rhoT_l_l_l_r_r_l_l (i : ℕ) : ℕ := if i < 50 then rhoT_l_l_l_r_r_l_l_l i else rhoT_l_l_l_r_r_l_l_r i
def rhoT_l_l_l_r_r_l_r_l_l (_ : ℕ) : ℕ := 12
def rhoT_l_l_l_r_r_l_r_l_r (_ : ℕ) : ℕ := 11
def rhoT_l_l_l_r_r_l_r_l (i : ℕ) : ℕ := if i < 53 then rhoT_l_l_l_r_r_l_r_l_l i else rhoT_l_l_l_r_r_l_r_l_r i
def rhoT_l_l_l_r_r_l_r_r_l (_ : ℕ) : ℕ := 39
def rhoT_l_l_l_r_r_l_r_r_r (_ : ℕ) : ℕ := 10
def rhoT_l_l_l_r_r_l_r_r (i : ℕ) : ℕ := if i < 55 then rhoT_l_l_l_r_r_l_r_r_l i else rhoT_l_l_l_r_r_l_r_r_r i
def rhoT_l_l_l_r_r_l_r (i : ℕ) : ℕ := if i < 54 then rhoT_l_l_l_r_r_l_r_l i else rhoT_l_l_l_r_r_l_r_r i
def rhoT_l_l_l_r_r_l (i : ℕ) : ℕ := if i < 52 then rhoT_l_l_l_r_r_l_l i else rhoT_l_l_l_r_r_l_r i
def rhoT_l_l_l_r_r_r_l_l_l (_ : ℕ) : ℕ := 44
def rhoT_l_l_l_r_r_r_l_l_r (_ : ℕ) : ℕ := 53
def rhoT_l_l_l_r_r_r_l_l (i : ℕ) : ℕ := if i < 57 then rhoT_l_l_l_r_r_r_l_l_l i else rhoT_l_l_l_r_r_r_l_l_r i
def rhoT_l_l_l_r_r_r_l_r_l (_ : ℕ) : ℕ := 47
def rhoT_l_l_l_r_r_r_l_r_r (_ : ℕ) : ℕ := 52
def rhoT_l_l_l_r_r_r_l_r (i : ℕ) : ℕ := if i < 59 then rhoT_l_l_l_r_r_r_l_r_l i else rhoT_l_l_l_r_r_r_l_r_r i
def rhoT_l_l_l_r_r_r_l (i : ℕ) : ℕ := if i < 58 then rhoT_l_l_l_r_r_r_l_l i else rhoT_l_l_l_r_r_r_l_r i
def rhoT_l_l_l_r_r_r_r_l_l (_ : ℕ) : ℕ := 13
def rhoT_l_l_l_r_r_r_r_l_r (_ : ℕ) : ℕ := 12
def rhoT_l_l_l_r_r_r_r_l (i : ℕ) : ℕ := if i < 61 then rhoT_l_l_l_r_r_r_r_l_l i else rhoT_l_l_l_r_r_r_r_l_r i
def rhoT_l_l_l_r_r_r_r_r_l (_ : ℕ) : ℕ := 48
def rhoT_l_l_l_r_r_r_r_r_r (_ : ℕ) : ℕ := 49
def rhoT_l_l_l_r_r_r_r_r (i : ℕ) : ℕ := if i < 63 then rhoT_l_l_l_r_r_r_r_r_l i else rhoT_l_l_l_r_r_r_r_r_r i
def rhoT_l_l_l_r_r_r_r (i : ℕ) : ℕ := if i < 62 then rhoT_l_l_l_r_r_r_r_l i else rhoT_l_l_l_r_r_r_r_r i
def rhoT_l_l_l_r_r_r (i : ℕ) : ℕ := if i < 60 then rhoT_l_l_l_r_r_r_l i else rhoT_l_l_l_r_r_r_r i
def rhoT_l_l_l_r_r (i : ℕ) : ℕ := if i < 56 then rhoT_l_l_l_r_r_l i else rhoT_l_l_l_r_r_r i
def rhoT_l_l_l_r (i : ℕ) : ℕ := if i < 48 then rhoT_l_l_l_r_l i else rhoT_l_l_l_r_r i
def rhoT_l_l_l (i : ℕ) : ℕ := if i < 32 then rhoT_l_l_l_l i else rhoT_l_l_l_r i
def rhoT_l_l_r_l_l_l_l_l_l (_ : ℕ) : ℕ := 42
def rhoT_l_l_r_l_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_l_l_l_l_l (i : ℕ) : ℕ := if i < 65 then rhoT_l_l_r_l_l_l_l_l_l i else rhoT_l_l_r_l_l_l_l_l_r i
def rhoT_l_l_r_l_l_l_l_r_l (_ : ℕ) : ℕ := 39
def rhoT_l_l_r_l_l_l_l_r_r (_ : ℕ) : ℕ := 10
def rhoT_l_l_r_l_l_l_l_r (i : ℕ) : ℕ := if i < 67 then rhoT_l_l_r_l_l_l_l_r_l i else rhoT_l_l_r_l_l_l_l_r_r i
def rhoT_l_l_r_l_l_l_l (i : ℕ) : ℕ := if i < 66 then rhoT_l_l_r_l_l_l_l_l i else rhoT_l_l_r_l_l_l_l_r i
def rhoT_l_l_r_l_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_l_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_l_l_l_r_l (i : ℕ) : ℕ := if i < 69 then rhoT_l_l_r_l_l_l_r_l_l i else rhoT_l_l_r_l_l_l_r_l_r i
def rhoT_l_l_r_l_l_l_r_r_l (_ : ℕ) : ℕ := 38
def rhoT_l_l_r_l_l_l_r_r_r (_ : ℕ) : ℕ := 9
def rhoT_l_l_r_l_l_l_r_r (i : ℕ) : ℕ := if i < 71 then rhoT_l_l_r_l_l_l_r_r_l i else rhoT_l_l_r_l_l_l_r_r_r i
def rhoT_l_l_r_l_l_l_r (i : ℕ) : ℕ := if i < 70 then rhoT_l_l_r_l_l_l_r_l i else rhoT_l_l_r_l_l_l_r_r i
def rhoT_l_l_r_l_l_l (i : ℕ) : ℕ := if i < 68 then rhoT_l_l_r_l_l_l_l i else rhoT_l_l_r_l_l_l_r i
def rhoT_l_l_r_l_l_r_l_l_l (_ : ℕ) : ℕ := 33
def rhoT_l_l_r_l_l_r_l_l_r (_ : ℕ) : ℕ := 32
def rhoT_l_l_r_l_l_r_l_l (i : ℕ) : ℕ := if i < 73 then rhoT_l_l_r_l_l_r_l_l_l i else rhoT_l_l_r_l_l_r_l_l_r i
def rhoT_l_l_r_l_l_r_l_r_l (_ : ℕ) : ℕ := 34
def rhoT_l_l_r_l_l_r_l_r_r (_ : ℕ) : ℕ := 29
def rhoT_l_l_r_l_l_r_l_r (i : ℕ) : ℕ := if i < 75 then rhoT_l_l_r_l_l_r_l_r_l i else rhoT_l_l_r_l_l_r_l_r_r i
def rhoT_l_l_r_l_l_r_l (i : ℕ) : ℕ := if i < 74 then rhoT_l_l_r_l_l_r_l_l i else rhoT_l_l_r_l_l_r_l_r i
def rhoT_l_l_r_l_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_l_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_l_l_r_r_l (i : ℕ) : ℕ := if i < 77 then rhoT_l_l_r_l_l_r_r_l_l i else rhoT_l_l_r_l_l_r_r_l_r i
def rhoT_l_l_r_l_l_r_r_r_l (_ : ℕ) : ℕ := 37
def rhoT_l_l_r_l_l_r_r_r_r (_ : ℕ) : ℕ := 28
def rhoT_l_l_r_l_l_r_r_r (i : ℕ) : ℕ := if i < 79 then rhoT_l_l_r_l_l_r_r_r_l i else rhoT_l_l_r_l_l_r_r_r_r i
def rhoT_l_l_r_l_l_r_r (i : ℕ) : ℕ := if i < 78 then rhoT_l_l_r_l_l_r_r_l i else rhoT_l_l_r_l_l_r_r_r i
def rhoT_l_l_r_l_l_r (i : ℕ) : ℕ := if i < 76 then rhoT_l_l_r_l_l_r_l i else rhoT_l_l_r_l_l_r_r i
def rhoT_l_l_r_l_l (i : ℕ) : ℕ := if i < 72 then rhoT_l_l_r_l_l_l i else rhoT_l_l_r_l_l_r i
def rhoT_l_l_r_l_r_l_l_l_l (_ : ℕ) : ℕ := 41
def rhoT_l_l_r_l_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_l_r_l_l_l (i : ℕ) : ℕ := if i < 81 then rhoT_l_l_r_l_r_l_l_l_l i else rhoT_l_l_r_l_r_l_l_l_r i
def rhoT_l_l_r_l_r_l_l_r_l (_ : ℕ) : ℕ := 40
def rhoT_l_l_r_l_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_l_r_l_l_r (i : ℕ) : ℕ := if i < 83 then rhoT_l_l_r_l_r_l_l_r_l i else rhoT_l_l_r_l_r_l_l_r_r i
def rhoT_l_l_r_l_r_l_l (i : ℕ) : ℕ := if i < 82 then rhoT_l_l_r_l_r_l_l_l i else rhoT_l_l_r_l_r_l_l_r i
def rhoT_l_l_r_l_r_l_r_l_l (_ : ℕ) : ℕ := 10
def rhoT_l_l_r_l_r_l_r_l_r (_ : ℕ) : ℕ := 9
def rhoT_l_l_r_l_r_l_r_l (i : ℕ) : ℕ := if i < 85 then rhoT_l_l_r_l_r_l_r_l_l i else rhoT_l_l_r_l_r_l_r_l_r i
def rhoT_l_l_r_l_r_l_r_r_l (_ : ℕ) : ℕ := 37
def rhoT_l_l_r_l_r_l_r_r_r (_ : ℕ) : ℕ := 8
def rhoT_l_l_r_l_r_l_r_r (i : ℕ) : ℕ := if i < 87 then rhoT_l_l_r_l_r_l_r_r_l i else rhoT_l_l_r_l_r_l_r_r_r i
def rhoT_l_l_r_l_r_l_r (i : ℕ) : ℕ := if i < 86 then rhoT_l_l_r_l_r_l_r_l i else rhoT_l_l_r_l_r_l_r_r i
def rhoT_l_l_r_l_r_l (i : ℕ) : ℕ := if i < 84 then rhoT_l_l_r_l_r_l_l i else rhoT_l_l_r_l_r_l_r i
def rhoT_l_l_r_l_r_r_l_l_l (_ : ℕ) : ℕ := 32
def rhoT_l_l_r_l_r_r_l_l_r (_ : ℕ) : ℕ := 31
def rhoT_l_l_r_l_r_r_l_l (i : ℕ) : ℕ := if i < 89 then rhoT_l_l_r_l_r_r_l_l_l i else rhoT_l_l_r_l_r_r_l_l_r i
def rhoT_l_l_r_l_r_r_l_r_l (_ : ℕ) : ℕ := 35
def rhoT_l_l_r_l_r_r_l_r_r (_ : ℕ) : ℕ := 30
def rhoT_l_l_r_l_r_r_l_r (i : ℕ) : ℕ := if i < 91 then rhoT_l_l_r_l_r_r_l_r_l i else rhoT_l_l_r_l_r_r_l_r_r i
def rhoT_l_l_r_l_r_r_l (i : ℕ) : ℕ := if i < 90 then rhoT_l_l_r_l_r_r_l_l i else rhoT_l_l_r_l_r_r_l_r i
def rhoT_l_l_r_l_r_r_r_l_l (_ : ℕ) : ℕ := 11
def rhoT_l_l_r_l_r_r_r_l_r (_ : ℕ) : ℕ := 10
def rhoT_l_l_r_l_r_r_r_l (i : ℕ) : ℕ := if i < 93 then rhoT_l_l_r_l_r_r_r_l_l i else rhoT_l_l_r_l_r_r_r_l_r i
def rhoT_l_l_r_l_r_r_r_r_l (_ : ℕ) : ℕ := 36
def rhoT_l_l_r_l_r_r_r_r_r (_ : ℕ) : ℕ := 27
def rhoT_l_l_r_l_r_r_r_r (i : ℕ) : ℕ := if i < 95 then rhoT_l_l_r_l_r_r_r_r_l i else rhoT_l_l_r_l_r_r_r_r_r i
def rhoT_l_l_r_l_r_r_r (i : ℕ) : ℕ := if i < 94 then rhoT_l_l_r_l_r_r_r_l i else rhoT_l_l_r_l_r_r_r_r i
def rhoT_l_l_r_l_r_r (i : ℕ) : ℕ := if i < 92 then rhoT_l_l_r_l_r_r_l i else rhoT_l_l_r_l_r_r_r i
def rhoT_l_l_r_l_r (i : ℕ) : ℕ := if i < 88 then rhoT_l_l_r_l_r_l i else rhoT_l_l_r_l_r_r i
def rhoT_l_l_r_l (i : ℕ) : ℕ := if i < 80 then rhoT_l_l_r_l_l i else rhoT_l_l_r_l_r i
def rhoT_l_l_r_r_l_l_l_l_l (_ : ℕ) : ℕ := 43
def rhoT_l_l_r_r_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_r_l_l_l_l (i : ℕ) : ℕ := if i < 97 then rhoT_l_l_r_r_l_l_l_l_l i else rhoT_l_l_r_r_l_l_l_l_r i
def rhoT_l_l_r_r_l_l_l_r_l (_ : ℕ) : ℕ := 40
def rhoT_l_l_r_r_l_l_l_r_r (_ : ℕ) : ℕ := 11
def rhoT_l_l_r_r_l_l_l_r (i : ℕ) : ℕ := if i < 99 then rhoT_l_l_r_r_l_l_l_r_l i else rhoT_l_l_r_r_l_l_l_r_r i
def rhoT_l_l_r_r_l_l_l (i : ℕ) : ℕ := if i < 98 then rhoT_l_l_r_r_l_l_l_l i else rhoT_l_l_r_r_l_l_l_r i
def rhoT_l_l_r_r_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_r_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_r_l_l_r_l (i : ℕ) : ℕ := if i < 101 then rhoT_l_l_r_r_l_l_r_l_l i else rhoT_l_l_r_r_l_l_r_l_r i
def rhoT_l_l_r_r_l_l_r_r_l (_ : ℕ) : ℕ := 39
def rhoT_l_l_r_r_l_l_r_r_r (_ : ℕ) : ℕ := 10
def rhoT_l_l_r_r_l_l_r_r (i : ℕ) : ℕ := if i < 103 then rhoT_l_l_r_r_l_l_r_r_l i else rhoT_l_l_r_r_l_l_r_r_r i
def rhoT_l_l_r_r_l_l_r (i : ℕ) : ℕ := if i < 102 then rhoT_l_l_r_r_l_l_r_l i else rhoT_l_l_r_r_l_l_r_r i
def rhoT_l_l_r_r_l_l (i : ℕ) : ℕ := if i < 100 then rhoT_l_l_r_r_l_l_l i else rhoT_l_l_r_r_l_l_r i
def rhoT_l_l_r_r_l_r_l_l_l (_ : ℕ) : ℕ := 44
def rhoT_l_l_r_r_l_r_l_l_r (_ : ℕ) : ℕ := 53
def rhoT_l_l_r_r_l_r_l_l (i : ℕ) : ℕ := if i < 105 then rhoT_l_l_r_r_l_r_l_l_l i else rhoT_l_l_r_r_l_r_l_l_r i
def rhoT_l_l_r_r_l_r_l_r_l (_ : ℕ) : ℕ := 45
def rhoT_l_l_r_r_l_r_l_r_r (_ : ℕ) : ℕ := 50
def rhoT_l_l_r_r_l_r_l_r (i : ℕ) : ℕ := if i < 107 then rhoT_l_l_r_r_l_r_l_r_l i else rhoT_l_l_r_r_l_r_l_r_r i
def rhoT_l_l_r_r_l_r_l (i : ℕ) : ℕ := if i < 106 then rhoT_l_l_r_r_l_r_l_l i else rhoT_l_l_r_r_l_r_l_r i
def rhoT_l_l_r_r_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_r_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_r_l_r_r_l (i : ℕ) : ℕ := if i < 109 then rhoT_l_l_r_r_l_r_r_l_l i else rhoT_l_l_r_r_l_r_r_l_r i
def rhoT_l_l_r_r_l_r_r_r_l (_ : ℕ) : ℕ := 48
def rhoT_l_l_r_r_l_r_r_r_r (_ : ℕ) : ℕ := 49
def rhoT_l_l_r_r_l_r_r_r (i : ℕ) : ℕ := if i < 111 then rhoT_l_l_r_r_l_r_r_r_l i else rhoT_l_l_r_r_l_r_r_r_r i
def rhoT_l_l_r_r_l_r_r (i : ℕ) : ℕ := if i < 110 then rhoT_l_l_r_r_l_r_r_l i else rhoT_l_l_r_r_l_r_r_r i
def rhoT_l_l_r_r_l_r (i : ℕ) : ℕ := if i < 108 then rhoT_l_l_r_r_l_r_l i else rhoT_l_l_r_r_l_r_r i
def rhoT_l_l_r_r_l (i : ℕ) : ℕ := if i < 104 then rhoT_l_l_r_r_l_l i else rhoT_l_l_r_r_l_r i
def rhoT_l_l_r_r_r_l_l_l_l (_ : ℕ) : ℕ := 42
def rhoT_l_l_r_r_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_r_r_l_l_l (i : ℕ) : ℕ := if i < 113 then rhoT_l_l_r_r_r_l_l_l_l i else rhoT_l_l_r_r_r_l_l_l_r i
def rhoT_l_l_r_r_r_l_l_r_l (_ : ℕ) : ℕ := 41
def rhoT_l_l_r_r_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_l_l_r_r_r_l_l_r (i : ℕ) : ℕ := if i < 115 then rhoT_l_l_r_r_r_l_l_r_l i else rhoT_l_l_r_r_r_l_l_r_r i
def rhoT_l_l_r_r_r_l_l (i : ℕ) : ℕ := if i < 114 then rhoT_l_l_r_r_r_l_l_l i else rhoT_l_l_r_r_r_l_l_r i
def rhoT_l_l_r_r_r_l_r_l_l (_ : ℕ) : ℕ := 11
def rhoT_l_l_r_r_r_l_r_l_r (_ : ℕ) : ℕ := 10
def rhoT_l_l_r_r_r_l_r_l (i : ℕ) : ℕ := if i < 117 then rhoT_l_l_r_r_r_l_r_l_l i else rhoT_l_l_r_r_r_l_r_l_r i
def rhoT_l_l_r_r_r_l_r_r_l (_ : ℕ) : ℕ := 38
def rhoT_l_l_r_r_r_l_r_r_r (_ : ℕ) : ℕ := 9
def rhoT_l_l_r_r_r_l_r_r (i : ℕ) : ℕ := if i < 119 then rhoT_l_l_r_r_r_l_r_r_l i else rhoT_l_l_r_r_r_l_r_r_r i
def rhoT_l_l_r_r_r_l_r (i : ℕ) : ℕ := if i < 118 then rhoT_l_l_r_r_r_l_r_l i else rhoT_l_l_r_r_r_l_r_r i
def rhoT_l_l_r_r_r_l (i : ℕ) : ℕ := if i < 116 then rhoT_l_l_r_r_r_l_l i else rhoT_l_l_r_r_r_l_r i
def rhoT_l_l_r_r_r_r_l_l_l (_ : ℕ) : ℕ := 43
def rhoT_l_l_r_r_r_r_l_l_r (_ : ℕ) : ℕ := 52
def rhoT_l_l_r_r_r_r_l_l (i : ℕ) : ℕ := if i < 121 then rhoT_l_l_r_r_r_r_l_l_l i else rhoT_l_l_r_r_r_r_l_l_r i
def rhoT_l_l_r_r_r_r_l_r_l (_ : ℕ) : ℕ := 46
def rhoT_l_l_r_r_r_r_l_r_r (_ : ℕ) : ℕ := 51
def rhoT_l_l_r_r_r_r_l_r (i : ℕ) : ℕ := if i < 123 then rhoT_l_l_r_r_r_r_l_r_l i else rhoT_l_l_r_r_r_r_l_r_r i
def rhoT_l_l_r_r_r_r_l (i : ℕ) : ℕ := if i < 122 then rhoT_l_l_r_r_r_r_l_l i else rhoT_l_l_r_r_r_r_l_r i
def rhoT_l_l_r_r_r_r_r_l_l (_ : ℕ) : ℕ := 12
def rhoT_l_l_r_r_r_r_r_l_r (_ : ℕ) : ℕ := 11
def rhoT_l_l_r_r_r_r_r_l (i : ℕ) : ℕ := if i < 125 then rhoT_l_l_r_r_r_r_r_l_l i else rhoT_l_l_r_r_r_r_r_l_r i
def rhoT_l_l_r_r_r_r_r_r_l (_ : ℕ) : ℕ := 47
def rhoT_l_l_r_r_r_r_r_r_r (_ : ℕ) : ℕ := 48
def rhoT_l_l_r_r_r_r_r_r (i : ℕ) : ℕ := if i < 127 then rhoT_l_l_r_r_r_r_r_r_l i else rhoT_l_l_r_r_r_r_r_r_r i
def rhoT_l_l_r_r_r_r_r (i : ℕ) : ℕ := if i < 126 then rhoT_l_l_r_r_r_r_r_l i else rhoT_l_l_r_r_r_r_r_r i
def rhoT_l_l_r_r_r_r (i : ℕ) : ℕ := if i < 124 then rhoT_l_l_r_r_r_r_l i else rhoT_l_l_r_r_r_r_r i
def rhoT_l_l_r_r_r (i : ℕ) : ℕ := if i < 120 then rhoT_l_l_r_r_r_l i else rhoT_l_l_r_r_r_r i
def rhoT_l_l_r_r (i : ℕ) : ℕ := if i < 112 then rhoT_l_l_r_r_l i else rhoT_l_l_r_r_r i
def rhoT_l_l_r (i : ℕ) : ℕ := if i < 96 then rhoT_l_l_r_l i else rhoT_l_l_r_r i
def rhoT_l_l (i : ℕ) : ℕ := if i < 64 then rhoT_l_l_l i else rhoT_l_l_r i
def rhoT_l_r_l_l_l_l_l_l_l (_ : ℕ) : ℕ := 40
def rhoT_l_r_l_l_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_l_l_l_l_l (i : ℕ) : ℕ := if i < 129 then rhoT_l_r_l_l_l_l_l_l_l i else rhoT_l_r_l_l_l_l_l_l_r i
def rhoT_l_r_l_l_l_l_l_r_l (_ : ℕ) : ℕ := 37
def rhoT_l_r_l_l_l_l_l_r_r (_ : ℕ) : ℕ := 8
def rhoT_l_r_l_l_l_l_l_r (i : ℕ) : ℕ := if i < 131 then rhoT_l_r_l_l_l_l_l_r_l i else rhoT_l_r_l_l_l_l_l_r_r i
def rhoT_l_r_l_l_l_l_l (i : ℕ) : ℕ := if i < 130 then rhoT_l_r_l_l_l_l_l_l i else rhoT_l_r_l_l_l_l_l_r i
def rhoT_l_r_l_l_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_l_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_l_l_l_r_l (i : ℕ) : ℕ := if i < 133 then rhoT_l_r_l_l_l_l_r_l_l i else rhoT_l_r_l_l_l_l_r_l_r i
def rhoT_l_r_l_l_l_l_r_r_l (_ : ℕ) : ℕ := 36
def rhoT_l_r_l_l_l_l_r_r_r (_ : ℕ) : ℕ := 7
def rhoT_l_r_l_l_l_l_r_r (i : ℕ) : ℕ := if i < 135 then rhoT_l_r_l_l_l_l_r_r_l i else rhoT_l_r_l_l_l_l_r_r_r i
def rhoT_l_r_l_l_l_l_r (i : ℕ) : ℕ := if i < 134 then rhoT_l_r_l_l_l_l_r_l i else rhoT_l_r_l_l_l_l_r_r i
def rhoT_l_r_l_l_l_l (i : ℕ) : ℕ := if i < 132 then rhoT_l_r_l_l_l_l_l i else rhoT_l_r_l_l_l_l_r i
def rhoT_l_r_l_l_l_r_l_l_l (_ : ℕ) : ℕ := 31
def rhoT_l_r_l_l_l_r_l_l_r (_ : ℕ) : ℕ := 30
def rhoT_l_r_l_l_l_r_l_l (i : ℕ) : ℕ := if i < 137 then rhoT_l_r_l_l_l_r_l_l_l i else rhoT_l_r_l_l_l_r_l_l_r i
def rhoT_l_r_l_l_l_r_l_r_l (_ : ℕ) : ℕ := 32
def rhoT_l_r_l_l_l_r_l_r_r (_ : ℕ) : ℕ := 27
def rhoT_l_r_l_l_l_r_l_r (i : ℕ) : ℕ := if i < 139 then rhoT_l_r_l_l_l_r_l_r_l i else rhoT_l_r_l_l_l_r_l_r_r i
def rhoT_l_r_l_l_l_r_l (i : ℕ) : ℕ := if i < 138 then rhoT_l_r_l_l_l_r_l_l i else rhoT_l_r_l_l_l_r_l_r i
def rhoT_l_r_l_l_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_l_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_l_l_r_r_l (i : ℕ) : ℕ := if i < 141 then rhoT_l_r_l_l_l_r_r_l_l i else rhoT_l_r_l_l_l_r_r_l_r i
def rhoT_l_r_l_l_l_r_r_r_l (_ : ℕ) : ℕ := 35
def rhoT_l_r_l_l_l_r_r_r_r (_ : ℕ) : ℕ := 26
def rhoT_l_r_l_l_l_r_r_r (i : ℕ) : ℕ := if i < 143 then rhoT_l_r_l_l_l_r_r_r_l i else rhoT_l_r_l_l_l_r_r_r_r i
def rhoT_l_r_l_l_l_r_r (i : ℕ) : ℕ := if i < 142 then rhoT_l_r_l_l_l_r_r_l i else rhoT_l_r_l_l_l_r_r_r i
def rhoT_l_r_l_l_l_r (i : ℕ) : ℕ := if i < 140 then rhoT_l_r_l_l_l_r_l i else rhoT_l_r_l_l_l_r_r i
def rhoT_l_r_l_l_l (i : ℕ) : ℕ := if i < 136 then rhoT_l_r_l_l_l_l i else rhoT_l_r_l_l_l_r i
def rhoT_l_r_l_l_r_l_l_l_l (_ : ℕ) : ℕ := 39
def rhoT_l_r_l_l_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_l_r_l_l_l (i : ℕ) : ℕ := if i < 145 then rhoT_l_r_l_l_r_l_l_l_l i else rhoT_l_r_l_l_r_l_l_l_r i
def rhoT_l_r_l_l_r_l_l_r_l (_ : ℕ) : ℕ := 38
def rhoT_l_r_l_l_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_l_r_l_l_r (i : ℕ) : ℕ := if i < 147 then rhoT_l_r_l_l_r_l_l_r_l i else rhoT_l_r_l_l_r_l_l_r_r i
def rhoT_l_r_l_l_r_l_l (i : ℕ) : ℕ := if i < 146 then rhoT_l_r_l_l_r_l_l_l i else rhoT_l_r_l_l_r_l_l_r i
def rhoT_l_r_l_l_r_l_r_l_l (_ : ℕ) : ℕ := 8
def rhoT_l_r_l_l_r_l_r_l_r (_ : ℕ) : ℕ := 7
def rhoT_l_r_l_l_r_l_r_l (i : ℕ) : ℕ := if i < 149 then rhoT_l_r_l_l_r_l_r_l_l i else rhoT_l_r_l_l_r_l_r_l_r i
def rhoT_l_r_l_l_r_l_r_r_l (_ : ℕ) : ℕ := 35
def rhoT_l_r_l_l_r_l_r_r_r (_ : ℕ) : ℕ := 6
def rhoT_l_r_l_l_r_l_r_r (i : ℕ) : ℕ := if i < 151 then rhoT_l_r_l_l_r_l_r_r_l i else rhoT_l_r_l_l_r_l_r_r_r i
def rhoT_l_r_l_l_r_l_r (i : ℕ) : ℕ := if i < 150 then rhoT_l_r_l_l_r_l_r_l i else rhoT_l_r_l_l_r_l_r_r i
def rhoT_l_r_l_l_r_l (i : ℕ) : ℕ := if i < 148 then rhoT_l_r_l_l_r_l_l i else rhoT_l_r_l_l_r_l_r i
def rhoT_l_r_l_l_r_r_l_l_l (_ : ℕ) : ℕ := 30
def rhoT_l_r_l_l_r_r_l_l_r (_ : ℕ) : ℕ := 29
def rhoT_l_r_l_l_r_r_l_l (i : ℕ) : ℕ := if i < 153 then rhoT_l_r_l_l_r_r_l_l_l i else rhoT_l_r_l_l_r_r_l_l_r i
def rhoT_l_r_l_l_r_r_l_r_l (_ : ℕ) : ℕ := 33
def rhoT_l_r_l_l_r_r_l_r_r (_ : ℕ) : ℕ := 28
def rhoT_l_r_l_l_r_r_l_r (i : ℕ) : ℕ := if i < 155 then rhoT_l_r_l_l_r_r_l_r_l i else rhoT_l_r_l_l_r_r_l_r_r i
def rhoT_l_r_l_l_r_r_l (i : ℕ) : ℕ := if i < 154 then rhoT_l_r_l_l_r_r_l_l i else rhoT_l_r_l_l_r_r_l_r i
def rhoT_l_r_l_l_r_r_r_l_l (_ : ℕ) : ℕ := 9
def rhoT_l_r_l_l_r_r_r_l_r (_ : ℕ) : ℕ := 8
def rhoT_l_r_l_l_r_r_r_l (i : ℕ) : ℕ := if i < 157 then rhoT_l_r_l_l_r_r_r_l_l i else rhoT_l_r_l_l_r_r_r_l_r i
def rhoT_l_r_l_l_r_r_r_r_l (_ : ℕ) : ℕ := 34
def rhoT_l_r_l_l_r_r_r_r_r (_ : ℕ) : ℕ := 25
def rhoT_l_r_l_l_r_r_r_r (i : ℕ) : ℕ := if i < 159 then rhoT_l_r_l_l_r_r_r_r_l i else rhoT_l_r_l_l_r_r_r_r_r i
def rhoT_l_r_l_l_r_r_r (i : ℕ) : ℕ := if i < 158 then rhoT_l_r_l_l_r_r_r_l i else rhoT_l_r_l_l_r_r_r_r i
def rhoT_l_r_l_l_r_r (i : ℕ) : ℕ := if i < 156 then rhoT_l_r_l_l_r_r_l i else rhoT_l_r_l_l_r_r_r i
def rhoT_l_r_l_l_r (i : ℕ) : ℕ := if i < 152 then rhoT_l_r_l_l_r_l i else rhoT_l_r_l_l_r_r i
def rhoT_l_r_l_l (i : ℕ) : ℕ := if i < 144 then rhoT_l_r_l_l_l i else rhoT_l_r_l_l_r i
def rhoT_l_r_l_r_l_l_l_l_l (_ : ℕ) : ℕ := 19
def rhoT_l_r_l_r_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_r_l_l_l_l (i : ℕ) : ℕ := if i < 161 then rhoT_l_r_l_r_l_l_l_l_l i else rhoT_l_r_l_r_l_l_l_l_r i
def rhoT_l_r_l_r_l_l_l_r_l (_ : ℕ) : ℕ := 16
def rhoT_l_r_l_r_l_l_l_r_r (_ : ℕ) : ℕ := 7
def rhoT_l_r_l_r_l_l_l_r (i : ℕ) : ℕ := if i < 163 then rhoT_l_r_l_r_l_l_l_r_l i else rhoT_l_r_l_r_l_l_l_r_r i
def rhoT_l_r_l_r_l_l_l (i : ℕ) : ℕ := if i < 162 then rhoT_l_r_l_r_l_l_l_l i else rhoT_l_r_l_r_l_l_l_r i
def rhoT_l_r_l_r_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_r_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_r_l_l_r_l (i : ℕ) : ℕ := if i < 165 then rhoT_l_r_l_r_l_l_r_l_l i else rhoT_l_r_l_r_l_l_r_l_r i
def rhoT_l_r_l_r_l_l_r_r_l (_ : ℕ) : ℕ := 15
def rhoT_l_r_l_r_l_l_r_r_r (_ : ℕ) : ℕ := 6
def rhoT_l_r_l_r_l_l_r_r (i : ℕ) : ℕ := if i < 167 then rhoT_l_r_l_r_l_l_r_r_l i else rhoT_l_r_l_r_l_l_r_r_r i
def rhoT_l_r_l_r_l_l_r (i : ℕ) : ℕ := if i < 166 then rhoT_l_r_l_r_l_l_r_l i else rhoT_l_r_l_r_l_l_r_r i
def rhoT_l_r_l_r_l_l (i : ℕ) : ℕ := if i < 164 then rhoT_l_r_l_r_l_l_l i else rhoT_l_r_l_r_l_l_r i
def rhoT_l_r_l_r_l_r_l_l_l (_ : ℕ) : ℕ := 20
def rhoT_l_r_l_r_l_r_l_l_r (_ : ℕ) : ℕ := 29
def rhoT_l_r_l_r_l_r_l_l (i : ℕ) : ℕ := if i < 169 then rhoT_l_r_l_r_l_r_l_l_l i else rhoT_l_r_l_r_l_r_l_l_r i
def rhoT_l_r_l_r_l_r_l_r_l (_ : ℕ) : ℕ := 21
def rhoT_l_r_l_r_l_r_l_r_r (_ : ℕ) : ℕ := 26
def rhoT_l_r_l_r_l_r_l_r (i : ℕ) : ℕ := if i < 171 then rhoT_l_r_l_r_l_r_l_r_l i else rhoT_l_r_l_r_l_r_l_r_r i
def rhoT_l_r_l_r_l_r_l (i : ℕ) : ℕ := if i < 170 then rhoT_l_r_l_r_l_r_l_l i else rhoT_l_r_l_r_l_r_l_r i
def rhoT_l_r_l_r_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_r_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_r_l_r_r_l (i : ℕ) : ℕ := if i < 173 then rhoT_l_r_l_r_l_r_r_l_l i else rhoT_l_r_l_r_l_r_r_l_r i
def rhoT_l_r_l_r_l_r_r_r_l (_ : ℕ) : ℕ := 24
def rhoT_l_r_l_r_l_r_r_r_r (_ : ℕ) : ℕ := 25
def rhoT_l_r_l_r_l_r_r_r (i : ℕ) : ℕ := if i < 175 then rhoT_l_r_l_r_l_r_r_r_l i else rhoT_l_r_l_r_l_r_r_r_r i
def rhoT_l_r_l_r_l_r_r (i : ℕ) : ℕ := if i < 174 then rhoT_l_r_l_r_l_r_r_l i else rhoT_l_r_l_r_l_r_r_r i
def rhoT_l_r_l_r_l_r (i : ℕ) : ℕ := if i < 172 then rhoT_l_r_l_r_l_r_l i else rhoT_l_r_l_r_l_r_r i
def rhoT_l_r_l_r_l (i : ℕ) : ℕ := if i < 168 then rhoT_l_r_l_r_l_l i else rhoT_l_r_l_r_l_r i
def rhoT_l_r_l_r_r_l_l_l_l (_ : ℕ) : ℕ := 18
def rhoT_l_r_l_r_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_r_r_l_l_l (i : ℕ) : ℕ := if i < 177 then rhoT_l_r_l_r_r_l_l_l_l i else rhoT_l_r_l_r_r_l_l_l_r i
def rhoT_l_r_l_r_r_l_l_r_l (_ : ℕ) : ℕ := 17
def rhoT_l_r_l_r_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_l_r_r_l_l_r (i : ℕ) : ℕ := if i < 179 then rhoT_l_r_l_r_r_l_l_r_l i else rhoT_l_r_l_r_r_l_l_r_r i
def rhoT_l_r_l_r_r_l_l (i : ℕ) : ℕ := if i < 178 then rhoT_l_r_l_r_r_l_l_l i else rhoT_l_r_l_r_r_l_l_r i
def rhoT_l_r_l_r_r_l_r_l_l (_ : ℕ) : ℕ := 7
def rhoT_l_r_l_r_r_l_r_l_r (_ : ℕ) : ℕ := 6
def rhoT_l_r_l_r_r_l_r_l (i : ℕ) : ℕ := if i < 181 then rhoT_l_r_l_r_r_l_r_l_l i else rhoT_l_r_l_r_r_l_r_l_r i
def rhoT_l_r_l_r_r_l_r_r_l (_ : ℕ) : ℕ := 14
def rhoT_l_r_l_r_r_l_r_r_r (_ : ℕ) : ℕ := 5
def rhoT_l_r_l_r_r_l_r_r (i : ℕ) : ℕ := if i < 183 then rhoT_l_r_l_r_r_l_r_r_l i else rhoT_l_r_l_r_r_l_r_r_r i
def rhoT_l_r_l_r_r_l_r (i : ℕ) : ℕ := if i < 182 then rhoT_l_r_l_r_r_l_r_l i else rhoT_l_r_l_r_r_l_r_r i
def rhoT_l_r_l_r_r_l (i : ℕ) : ℕ := if i < 180 then rhoT_l_r_l_r_r_l_l i else rhoT_l_r_l_r_r_l_r i
def rhoT_l_r_l_r_r_r_l_l_l (_ : ℕ) : ℕ := 19
def rhoT_l_r_l_r_r_r_l_l_r (_ : ℕ) : ℕ := 28
def rhoT_l_r_l_r_r_r_l_l (i : ℕ) : ℕ := if i < 185 then rhoT_l_r_l_r_r_r_l_l_l i else rhoT_l_r_l_r_r_r_l_l_r i
def rhoT_l_r_l_r_r_r_l_r_l (_ : ℕ) : ℕ := 22
def rhoT_l_r_l_r_r_r_l_r_r (_ : ℕ) : ℕ := 27
def rhoT_l_r_l_r_r_r_l_r (i : ℕ) : ℕ := if i < 187 then rhoT_l_r_l_r_r_r_l_r_l i else rhoT_l_r_l_r_r_r_l_r_r i
def rhoT_l_r_l_r_r_r_l (i : ℕ) : ℕ := if i < 186 then rhoT_l_r_l_r_r_r_l_l i else rhoT_l_r_l_r_r_r_l_r i
def rhoT_l_r_l_r_r_r_r_l_l (_ : ℕ) : ℕ := 8
def rhoT_l_r_l_r_r_r_r_l_r (_ : ℕ) : ℕ := 7
def rhoT_l_r_l_r_r_r_r_l (i : ℕ) : ℕ := if i < 189 then rhoT_l_r_l_r_r_r_r_l_l i else rhoT_l_r_l_r_r_r_r_l_r i
def rhoT_l_r_l_r_r_r_r_r_l (_ : ℕ) : ℕ := 23
def rhoT_l_r_l_r_r_r_r_r_r (_ : ℕ) : ℕ := 24
def rhoT_l_r_l_r_r_r_r_r (i : ℕ) : ℕ := if i < 191 then rhoT_l_r_l_r_r_r_r_r_l i else rhoT_l_r_l_r_r_r_r_r_r i
def rhoT_l_r_l_r_r_r_r (i : ℕ) : ℕ := if i < 190 then rhoT_l_r_l_r_r_r_r_l i else rhoT_l_r_l_r_r_r_r_r i
def rhoT_l_r_l_r_r_r (i : ℕ) : ℕ := if i < 188 then rhoT_l_r_l_r_r_r_l i else rhoT_l_r_l_r_r_r_r i
def rhoT_l_r_l_r_r (i : ℕ) : ℕ := if i < 184 then rhoT_l_r_l_r_r_l i else rhoT_l_r_l_r_r_r i
def rhoT_l_r_l_r (i : ℕ) : ℕ := if i < 176 then rhoT_l_r_l_r_l i else rhoT_l_r_l_r_r i
def rhoT_l_r_l (i : ℕ) : ℕ := if i < 160 then rhoT_l_r_l_l i else rhoT_l_r_l_r i
def rhoT_l_r_r_l_l_l_l_l_l (_ : ℕ) : ℕ := 41
def rhoT_l_r_r_l_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_l_l_l_l_l (i : ℕ) : ℕ := if i < 193 then rhoT_l_r_r_l_l_l_l_l_l i else rhoT_l_r_r_l_l_l_l_l_r i
def rhoT_l_r_r_l_l_l_l_r_l (_ : ℕ) : ℕ := 38
def rhoT_l_r_r_l_l_l_l_r_r (_ : ℕ) : ℕ := 9
def rhoT_l_r_r_l_l_l_l_r (i : ℕ) : ℕ := if i < 195 then rhoT_l_r_r_l_l_l_l_r_l i else rhoT_l_r_r_l_l_l_l_r_r i
def rhoT_l_r_r_l_l_l_l (i : ℕ) : ℕ := if i < 194 then rhoT_l_r_r_l_l_l_l_l i else rhoT_l_r_r_l_l_l_l_r i
def rhoT_l_r_r_l_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_l_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_l_l_l_r_l (i : ℕ) : ℕ := if i < 197 then rhoT_l_r_r_l_l_l_r_l_l i else rhoT_l_r_r_l_l_l_r_l_r i
def rhoT_l_r_r_l_l_l_r_r_l (_ : ℕ) : ℕ := 37
def rhoT_l_r_r_l_l_l_r_r_r (_ : ℕ) : ℕ := 8
def rhoT_l_r_r_l_l_l_r_r (i : ℕ) : ℕ := if i < 199 then rhoT_l_r_r_l_l_l_r_r_l i else rhoT_l_r_r_l_l_l_r_r_r i
def rhoT_l_r_r_l_l_l_r (i : ℕ) : ℕ := if i < 198 then rhoT_l_r_r_l_l_l_r_l i else rhoT_l_r_r_l_l_l_r_r i
def rhoT_l_r_r_l_l_l (i : ℕ) : ℕ := if i < 196 then rhoT_l_r_r_l_l_l_l i else rhoT_l_r_r_l_l_l_r i
def rhoT_l_r_r_l_l_r_l_l_l (_ : ℕ) : ℕ := 32
def rhoT_l_r_r_l_l_r_l_l_r (_ : ℕ) : ℕ := 31
def rhoT_l_r_r_l_l_r_l_l (i : ℕ) : ℕ := if i < 201 then rhoT_l_r_r_l_l_r_l_l_l i else rhoT_l_r_r_l_l_r_l_l_r i
def rhoT_l_r_r_l_l_r_l_r_l (_ : ℕ) : ℕ := 33
def rhoT_l_r_r_l_l_r_l_r_r (_ : ℕ) : ℕ := 28
def rhoT_l_r_r_l_l_r_l_r (i : ℕ) : ℕ := if i < 203 then rhoT_l_r_r_l_l_r_l_r_l i else rhoT_l_r_r_l_l_r_l_r_r i
def rhoT_l_r_r_l_l_r_l (i : ℕ) : ℕ := if i < 202 then rhoT_l_r_r_l_l_r_l_l i else rhoT_l_r_r_l_l_r_l_r i
def rhoT_l_r_r_l_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_l_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_l_l_r_r_l (i : ℕ) : ℕ := if i < 205 then rhoT_l_r_r_l_l_r_r_l_l i else rhoT_l_r_r_l_l_r_r_l_r i
def rhoT_l_r_r_l_l_r_r_r_l (_ : ℕ) : ℕ := 36
def rhoT_l_r_r_l_l_r_r_r_r (_ : ℕ) : ℕ := 27
def rhoT_l_r_r_l_l_r_r_r (i : ℕ) : ℕ := if i < 207 then rhoT_l_r_r_l_l_r_r_r_l i else rhoT_l_r_r_l_l_r_r_r_r i
def rhoT_l_r_r_l_l_r_r (i : ℕ) : ℕ := if i < 206 then rhoT_l_r_r_l_l_r_r_l i else rhoT_l_r_r_l_l_r_r_r i
def rhoT_l_r_r_l_l_r (i : ℕ) : ℕ := if i < 204 then rhoT_l_r_r_l_l_r_l i else rhoT_l_r_r_l_l_r_r i
def rhoT_l_r_r_l_l (i : ℕ) : ℕ := if i < 200 then rhoT_l_r_r_l_l_l i else rhoT_l_r_r_l_l_r i
def rhoT_l_r_r_l_r_l_l_l_l (_ : ℕ) : ℕ := 40
def rhoT_l_r_r_l_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_l_r_l_l_l (i : ℕ) : ℕ := if i < 209 then rhoT_l_r_r_l_r_l_l_l_l i else rhoT_l_r_r_l_r_l_l_l_r i
def rhoT_l_r_r_l_r_l_l_r_l (_ : ℕ) : ℕ := 39
def rhoT_l_r_r_l_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_l_r_l_l_r (i : ℕ) : ℕ := if i < 211 then rhoT_l_r_r_l_r_l_l_r_l i else rhoT_l_r_r_l_r_l_l_r_r i
def rhoT_l_r_r_l_r_l_l (i : ℕ) : ℕ := if i < 210 then rhoT_l_r_r_l_r_l_l_l i else rhoT_l_r_r_l_r_l_l_r i
def rhoT_l_r_r_l_r_l_r_l_l (_ : ℕ) : ℕ := 9
def rhoT_l_r_r_l_r_l_r_l_r (_ : ℕ) : ℕ := 8
def rhoT_l_r_r_l_r_l_r_l (i : ℕ) : ℕ := if i < 213 then rhoT_l_r_r_l_r_l_r_l_l i else rhoT_l_r_r_l_r_l_r_l_r i
def rhoT_l_r_r_l_r_l_r_r_l (_ : ℕ) : ℕ := 36
def rhoT_l_r_r_l_r_l_r_r_r (_ : ℕ) : ℕ := 7
def rhoT_l_r_r_l_r_l_r_r (i : ℕ) : ℕ := if i < 215 then rhoT_l_r_r_l_r_l_r_r_l i else rhoT_l_r_r_l_r_l_r_r_r i
def rhoT_l_r_r_l_r_l_r (i : ℕ) : ℕ := if i < 214 then rhoT_l_r_r_l_r_l_r_l i else rhoT_l_r_r_l_r_l_r_r i
def rhoT_l_r_r_l_r_l (i : ℕ) : ℕ := if i < 212 then rhoT_l_r_r_l_r_l_l i else rhoT_l_r_r_l_r_l_r i
def rhoT_l_r_r_l_r_r_l_l_l (_ : ℕ) : ℕ := 31
def rhoT_l_r_r_l_r_r_l_l_r (_ : ℕ) : ℕ := 30
def rhoT_l_r_r_l_r_r_l_l (i : ℕ) : ℕ := if i < 217 then rhoT_l_r_r_l_r_r_l_l_l i else rhoT_l_r_r_l_r_r_l_l_r i
def rhoT_l_r_r_l_r_r_l_r_l (_ : ℕ) : ℕ := 34
def rhoT_l_r_r_l_r_r_l_r_r (_ : ℕ) : ℕ := 29
def rhoT_l_r_r_l_r_r_l_r (i : ℕ) : ℕ := if i < 219 then rhoT_l_r_r_l_r_r_l_r_l i else rhoT_l_r_r_l_r_r_l_r_r i
def rhoT_l_r_r_l_r_r_l (i : ℕ) : ℕ := if i < 218 then rhoT_l_r_r_l_r_r_l_l i else rhoT_l_r_r_l_r_r_l_r i
def rhoT_l_r_r_l_r_r_r_l_l (_ : ℕ) : ℕ := 10
def rhoT_l_r_r_l_r_r_r_l_r (_ : ℕ) : ℕ := 9
def rhoT_l_r_r_l_r_r_r_l (i : ℕ) : ℕ := if i < 221 then rhoT_l_r_r_l_r_r_r_l_l i else rhoT_l_r_r_l_r_r_r_l_r i
def rhoT_l_r_r_l_r_r_r_r_l (_ : ℕ) : ℕ := 35
def rhoT_l_r_r_l_r_r_r_r_r (_ : ℕ) : ℕ := 26
def rhoT_l_r_r_l_r_r_r_r (i : ℕ) : ℕ := if i < 223 then rhoT_l_r_r_l_r_r_r_r_l i else rhoT_l_r_r_l_r_r_r_r_r i
def rhoT_l_r_r_l_r_r_r (i : ℕ) : ℕ := if i < 222 then rhoT_l_r_r_l_r_r_r_l i else rhoT_l_r_r_l_r_r_r_r i
def rhoT_l_r_r_l_r_r (i : ℕ) : ℕ := if i < 220 then rhoT_l_r_r_l_r_r_l i else rhoT_l_r_r_l_r_r_r i
def rhoT_l_r_r_l_r (i : ℕ) : ℕ := if i < 216 then rhoT_l_r_r_l_r_l i else rhoT_l_r_r_l_r_r i
def rhoT_l_r_r_l (i : ℕ) : ℕ := if i < 208 then rhoT_l_r_r_l_l i else rhoT_l_r_r_l_r i
def rhoT_l_r_r_r_l_l_l_l_l (_ : ℕ) : ℕ := 42
def rhoT_l_r_r_r_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_r_l_l_l_l (i : ℕ) : ℕ := if i < 225 then rhoT_l_r_r_r_l_l_l_l_l i else rhoT_l_r_r_r_l_l_l_l_r i
def rhoT_l_r_r_r_l_l_l_r_l (_ : ℕ) : ℕ := 39
def rhoT_l_r_r_r_l_l_l_r_r (_ : ℕ) : ℕ := 10
def rhoT_l_r_r_r_l_l_l_r (i : ℕ) : ℕ := if i < 227 then rhoT_l_r_r_r_l_l_l_r_l i else rhoT_l_r_r_r_l_l_l_r_r i
def rhoT_l_r_r_r_l_l_l (i : ℕ) : ℕ := if i < 226 then rhoT_l_r_r_r_l_l_l_l i else rhoT_l_r_r_r_l_l_l_r i
def rhoT_l_r_r_r_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_r_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_r_l_l_r_l (i : ℕ) : ℕ := if i < 229 then rhoT_l_r_r_r_l_l_r_l_l i else rhoT_l_r_r_r_l_l_r_l_r i
def rhoT_l_r_r_r_l_l_r_r_l (_ : ℕ) : ℕ := 38
def rhoT_l_r_r_r_l_l_r_r_r (_ : ℕ) : ℕ := 9
def rhoT_l_r_r_r_l_l_r_r (i : ℕ) : ℕ := if i < 231 then rhoT_l_r_r_r_l_l_r_r_l i else rhoT_l_r_r_r_l_l_r_r_r i
def rhoT_l_r_r_r_l_l_r (i : ℕ) : ℕ := if i < 230 then rhoT_l_r_r_r_l_l_r_l i else rhoT_l_r_r_r_l_l_r_r i
def rhoT_l_r_r_r_l_l (i : ℕ) : ℕ := if i < 228 then rhoT_l_r_r_r_l_l_l i else rhoT_l_r_r_r_l_l_r i
def rhoT_l_r_r_r_l_r_l_l_l (_ : ℕ) : ℕ := 43
def rhoT_l_r_r_r_l_r_l_l_r (_ : ℕ) : ℕ := 52
def rhoT_l_r_r_r_l_r_l_l (i : ℕ) : ℕ := if i < 233 then rhoT_l_r_r_r_l_r_l_l_l i else rhoT_l_r_r_r_l_r_l_l_r i
def rhoT_l_r_r_r_l_r_l_r_l (_ : ℕ) : ℕ := 44
def rhoT_l_r_r_r_l_r_l_r_r (_ : ℕ) : ℕ := 49
def rhoT_l_r_r_r_l_r_l_r (i : ℕ) : ℕ := if i < 235 then rhoT_l_r_r_r_l_r_l_r_l i else rhoT_l_r_r_r_l_r_l_r_r i
def rhoT_l_r_r_r_l_r_l (i : ℕ) : ℕ := if i < 234 then rhoT_l_r_r_r_l_r_l_l i else rhoT_l_r_r_r_l_r_l_r i
def rhoT_l_r_r_r_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_r_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_r_l_r_r_l (i : ℕ) : ℕ := if i < 237 then rhoT_l_r_r_r_l_r_r_l_l i else rhoT_l_r_r_r_l_r_r_l_r i
def rhoT_l_r_r_r_l_r_r_r_l (_ : ℕ) : ℕ := 47
def rhoT_l_r_r_r_l_r_r_r_r (_ : ℕ) : ℕ := 48
def rhoT_l_r_r_r_l_r_r_r (i : ℕ) : ℕ := if i < 239 then rhoT_l_r_r_r_l_r_r_r_l i else rhoT_l_r_r_r_l_r_r_r_r i
def rhoT_l_r_r_r_l_r_r (i : ℕ) : ℕ := if i < 238 then rhoT_l_r_r_r_l_r_r_l i else rhoT_l_r_r_r_l_r_r_r i
def rhoT_l_r_r_r_l_r (i : ℕ) : ℕ := if i < 236 then rhoT_l_r_r_r_l_r_l i else rhoT_l_r_r_r_l_r_r i
def rhoT_l_r_r_r_l (i : ℕ) : ℕ := if i < 232 then rhoT_l_r_r_r_l_l i else rhoT_l_r_r_r_l_r i
def rhoT_l_r_r_r_r_l_l_l_l (_ : ℕ) : ℕ := 41
def rhoT_l_r_r_r_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_r_r_l_l_l (i : ℕ) : ℕ := if i < 241 then rhoT_l_r_r_r_r_l_l_l_l i else rhoT_l_r_r_r_r_l_l_l_r i
def rhoT_l_r_r_r_r_l_l_r_l (_ : ℕ) : ℕ := 40
def rhoT_l_r_r_r_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_l_r_r_r_r_l_l_r (i : ℕ) : ℕ := if i < 243 then rhoT_l_r_r_r_r_l_l_r_l i else rhoT_l_r_r_r_r_l_l_r_r i
def rhoT_l_r_r_r_r_l_l (i : ℕ) : ℕ := if i < 242 then rhoT_l_r_r_r_r_l_l_l i else rhoT_l_r_r_r_r_l_l_r i
def rhoT_l_r_r_r_r_l_r_l_l (_ : ℕ) : ℕ := 10
def rhoT_l_r_r_r_r_l_r_l_r (_ : ℕ) : ℕ := 9
def rhoT_l_r_r_r_r_l_r_l (i : ℕ) : ℕ := if i < 245 then rhoT_l_r_r_r_r_l_r_l_l i else rhoT_l_r_r_r_r_l_r_l_r i
def rhoT_l_r_r_r_r_l_r_r_l (_ : ℕ) : ℕ := 37
def rhoT_l_r_r_r_r_l_r_r_r (_ : ℕ) : ℕ := 8
def rhoT_l_r_r_r_r_l_r_r (i : ℕ) : ℕ := if i < 247 then rhoT_l_r_r_r_r_l_r_r_l i else rhoT_l_r_r_r_r_l_r_r_r i
def rhoT_l_r_r_r_r_l_r (i : ℕ) : ℕ := if i < 246 then rhoT_l_r_r_r_r_l_r_l i else rhoT_l_r_r_r_r_l_r_r i
def rhoT_l_r_r_r_r_l (i : ℕ) : ℕ := if i < 244 then rhoT_l_r_r_r_r_l_l i else rhoT_l_r_r_r_r_l_r i
def rhoT_l_r_r_r_r_r_l_l_l (_ : ℕ) : ℕ := 42
def rhoT_l_r_r_r_r_r_l_l_r (_ : ℕ) : ℕ := 51
def rhoT_l_r_r_r_r_r_l_l (i : ℕ) : ℕ := if i < 249 then rhoT_l_r_r_r_r_r_l_l_l i else rhoT_l_r_r_r_r_r_l_l_r i
def rhoT_l_r_r_r_r_r_l_r_l (_ : ℕ) : ℕ := 45
def rhoT_l_r_r_r_r_r_l_r_r (_ : ℕ) : ℕ := 50
def rhoT_l_r_r_r_r_r_l_r (i : ℕ) : ℕ := if i < 251 then rhoT_l_r_r_r_r_r_l_r_l i else rhoT_l_r_r_r_r_r_l_r_r i
def rhoT_l_r_r_r_r_r_l (i : ℕ) : ℕ := if i < 250 then rhoT_l_r_r_r_r_r_l_l i else rhoT_l_r_r_r_r_r_l_r i
def rhoT_l_r_r_r_r_r_r_l_l (_ : ℕ) : ℕ := 11
def rhoT_l_r_r_r_r_r_r_l_r (_ : ℕ) : ℕ := 10
def rhoT_l_r_r_r_r_r_r_l (i : ℕ) : ℕ := if i < 253 then rhoT_l_r_r_r_r_r_r_l_l i else rhoT_l_r_r_r_r_r_r_l_r i
def rhoT_l_r_r_r_r_r_r_r_l (_ : ℕ) : ℕ := 46
def rhoT_l_r_r_r_r_r_r_r_r (_ : ℕ) : ℕ := 47
def rhoT_l_r_r_r_r_r_r_r (i : ℕ) : ℕ := if i < 255 then rhoT_l_r_r_r_r_r_r_r_l i else rhoT_l_r_r_r_r_r_r_r_r i
def rhoT_l_r_r_r_r_r_r (i : ℕ) : ℕ := if i < 254 then rhoT_l_r_r_r_r_r_r_l i else rhoT_l_r_r_r_r_r_r_r i
def rhoT_l_r_r_r_r_r (i : ℕ) : ℕ := if i < 252 then rhoT_l_r_r_r_r_r_l i else rhoT_l_r_r_r_r_r_r i
def rhoT_l_r_r_r_r (i : ℕ) : ℕ := if i < 248 then rhoT_l_r_r_r_r_l i else rhoT_l_r_r_r_r_r i
def rhoT_l_r_r_r (i : ℕ) : ℕ := if i < 240 then rhoT_l_r_r_r_l i else rhoT_l_r_r_r_r i
def rhoT_l_r_r (i : ℕ) : ℕ := if i < 224 then rhoT_l_r_r_l i else rhoT_l_r_r_r i
def rhoT_l_r (i : ℕ) : ℕ := if i < 192 then rhoT_l_r_l i else rhoT_l_r_r i
def rhoT_l (i : ℕ) : ℕ := if i < 128 then rhoT_l_l i else rhoT_l_r i
def rhoT_r_l_l_l_l_l_l_l_l (_ : ℕ) : ℕ := 38
def rhoT_r_l_l_l_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_l_l_l_l_l (i : ℕ) : ℕ := if i < 257 then rhoT_r_l_l_l_l_l_l_l_l i else rhoT_r_l_l_l_l_l_l_l_r i
def rhoT_r_l_l_l_l_l_l_r_l (_ : ℕ) : ℕ := 35
def rhoT_r_l_l_l_l_l_l_r_r (_ : ℕ) : ℕ := 6
def rhoT_r_l_l_l_l_l_l_r (i : ℕ) : ℕ := if i < 259 then rhoT_r_l_l_l_l_l_l_r_l i else rhoT_r_l_l_l_l_l_l_r_r i
def rhoT_r_l_l_l_l_l_l (i : ℕ) : ℕ := if i < 258 then rhoT_r_l_l_l_l_l_l_l i else rhoT_r_l_l_l_l_l_l_r i
def rhoT_r_l_l_l_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_l_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_l_l_l_r_l (i : ℕ) : ℕ := if i < 261 then rhoT_r_l_l_l_l_l_r_l_l i else rhoT_r_l_l_l_l_l_r_l_r i
def rhoT_r_l_l_l_l_l_r_r_l (_ : ℕ) : ℕ := 34
def rhoT_r_l_l_l_l_l_r_r_r (_ : ℕ) : ℕ := 5
def rhoT_r_l_l_l_l_l_r_r (i : ℕ) : ℕ := if i < 263 then rhoT_r_l_l_l_l_l_r_r_l i else rhoT_r_l_l_l_l_l_r_r_r i
def rhoT_r_l_l_l_l_l_r (i : ℕ) : ℕ := if i < 262 then rhoT_r_l_l_l_l_l_r_l i else rhoT_r_l_l_l_l_l_r_r i
def rhoT_r_l_l_l_l_l (i : ℕ) : ℕ := if i < 260 then rhoT_r_l_l_l_l_l_l i else rhoT_r_l_l_l_l_l_r i
def rhoT_r_l_l_l_l_r_l_l_l (_ : ℕ) : ℕ := 29
def rhoT_r_l_l_l_l_r_l_l_r (_ : ℕ) : ℕ := 28
def rhoT_r_l_l_l_l_r_l_l (i : ℕ) : ℕ := if i < 265 then rhoT_r_l_l_l_l_r_l_l_l i else rhoT_r_l_l_l_l_r_l_l_r i
def rhoT_r_l_l_l_l_r_l_r_l (_ : ℕ) : ℕ := 30
def rhoT_r_l_l_l_l_r_l_r_r (_ : ℕ) : ℕ := 25
def rhoT_r_l_l_l_l_r_l_r (i : ℕ) : ℕ := if i < 267 then rhoT_r_l_l_l_l_r_l_r_l i else rhoT_r_l_l_l_l_r_l_r_r i
def rhoT_r_l_l_l_l_r_l (i : ℕ) : ℕ := if i < 266 then rhoT_r_l_l_l_l_r_l_l i else rhoT_r_l_l_l_l_r_l_r i
def rhoT_r_l_l_l_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_l_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_l_l_r_r_l (i : ℕ) : ℕ := if i < 269 then rhoT_r_l_l_l_l_r_r_l_l i else rhoT_r_l_l_l_l_r_r_l_r i
def rhoT_r_l_l_l_l_r_r_r_l (_ : ℕ) : ℕ := 33
def rhoT_r_l_l_l_l_r_r_r_r (_ : ℕ) : ℕ := 24
def rhoT_r_l_l_l_l_r_r_r (i : ℕ) : ℕ := if i < 271 then rhoT_r_l_l_l_l_r_r_r_l i else rhoT_r_l_l_l_l_r_r_r_r i
def rhoT_r_l_l_l_l_r_r (i : ℕ) : ℕ := if i < 270 then rhoT_r_l_l_l_l_r_r_l i else rhoT_r_l_l_l_l_r_r_r i
def rhoT_r_l_l_l_l_r (i : ℕ) : ℕ := if i < 268 then rhoT_r_l_l_l_l_r_l i else rhoT_r_l_l_l_l_r_r i
def rhoT_r_l_l_l_l (i : ℕ) : ℕ := if i < 264 then rhoT_r_l_l_l_l_l i else rhoT_r_l_l_l_l_r i
def rhoT_r_l_l_l_r_l_l_l_l (_ : ℕ) : ℕ := 37
def rhoT_r_l_l_l_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_l_r_l_l_l (i : ℕ) : ℕ := if i < 273 then rhoT_r_l_l_l_r_l_l_l_l i else rhoT_r_l_l_l_r_l_l_l_r i
def rhoT_r_l_l_l_r_l_l_r_l (_ : ℕ) : ℕ := 36
def rhoT_r_l_l_l_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_l_r_l_l_r (i : ℕ) : ℕ := if i < 275 then rhoT_r_l_l_l_r_l_l_r_l i else rhoT_r_l_l_l_r_l_l_r_r i
def rhoT_r_l_l_l_r_l_l (i : ℕ) : ℕ := if i < 274 then rhoT_r_l_l_l_r_l_l_l i else rhoT_r_l_l_l_r_l_l_r i
def rhoT_r_l_l_l_r_l_r_l_l (_ : ℕ) : ℕ := 6
def rhoT_r_l_l_l_r_l_r_l_r (_ : ℕ) : ℕ := 5
def rhoT_r_l_l_l_r_l_r_l (i : ℕ) : ℕ := if i < 277 then rhoT_r_l_l_l_r_l_r_l_l i else rhoT_r_l_l_l_r_l_r_l_r i
def rhoT_r_l_l_l_r_l_r_r_l (_ : ℕ) : ℕ := 33
def rhoT_r_l_l_l_r_l_r_r_r (_ : ℕ) : ℕ := 4
def rhoT_r_l_l_l_r_l_r_r (i : ℕ) : ℕ := if i < 279 then rhoT_r_l_l_l_r_l_r_r_l i else rhoT_r_l_l_l_r_l_r_r_r i
def rhoT_r_l_l_l_r_l_r (i : ℕ) : ℕ := if i < 278 then rhoT_r_l_l_l_r_l_r_l i else rhoT_r_l_l_l_r_l_r_r i
def rhoT_r_l_l_l_r_l (i : ℕ) : ℕ := if i < 276 then rhoT_r_l_l_l_r_l_l i else rhoT_r_l_l_l_r_l_r i
def rhoT_r_l_l_l_r_r_l_l_l (_ : ℕ) : ℕ := 28
def rhoT_r_l_l_l_r_r_l_l_r (_ : ℕ) : ℕ := 27
def rhoT_r_l_l_l_r_r_l_l (i : ℕ) : ℕ := if i < 281 then rhoT_r_l_l_l_r_r_l_l_l i else rhoT_r_l_l_l_r_r_l_l_r i
def rhoT_r_l_l_l_r_r_l_r_l (_ : ℕ) : ℕ := 31
def rhoT_r_l_l_l_r_r_l_r_r (_ : ℕ) : ℕ := 26
def rhoT_r_l_l_l_r_r_l_r (i : ℕ) : ℕ := if i < 283 then rhoT_r_l_l_l_r_r_l_r_l i else rhoT_r_l_l_l_r_r_l_r_r i
def rhoT_r_l_l_l_r_r_l (i : ℕ) : ℕ := if i < 282 then rhoT_r_l_l_l_r_r_l_l i else rhoT_r_l_l_l_r_r_l_r i
def rhoT_r_l_l_l_r_r_r_l_l (_ : ℕ) : ℕ := 7
def rhoT_r_l_l_l_r_r_r_l_r (_ : ℕ) : ℕ := 6
def rhoT_r_l_l_l_r_r_r_l (i : ℕ) : ℕ := if i < 285 then rhoT_r_l_l_l_r_r_r_l_l i else rhoT_r_l_l_l_r_r_r_l_r i
def rhoT_r_l_l_l_r_r_r_r_l (_ : ℕ) : ℕ := 32
def rhoT_r_l_l_l_r_r_r_r_r (_ : ℕ) : ℕ := 23
def rhoT_r_l_l_l_r_r_r_r (i : ℕ) : ℕ := if i < 287 then rhoT_r_l_l_l_r_r_r_r_l i else rhoT_r_l_l_l_r_r_r_r_r i
def rhoT_r_l_l_l_r_r_r (i : ℕ) : ℕ := if i < 286 then rhoT_r_l_l_l_r_r_r_l i else rhoT_r_l_l_l_r_r_r_r i
def rhoT_r_l_l_l_r_r (i : ℕ) : ℕ := if i < 284 then rhoT_r_l_l_l_r_r_l i else rhoT_r_l_l_l_r_r_r i
def rhoT_r_l_l_l_r (i : ℕ) : ℕ := if i < 280 then rhoT_r_l_l_l_r_l i else rhoT_r_l_l_l_r_r i
def rhoT_r_l_l_l (i : ℕ) : ℕ := if i < 272 then rhoT_r_l_l_l_l i else rhoT_r_l_l_l_r i
def rhoT_r_l_l_r_l_l_l_l_l (_ : ℕ) : ℕ := 17
def rhoT_r_l_l_r_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_r_l_l_l_l (i : ℕ) : ℕ := if i < 289 then rhoT_r_l_l_r_l_l_l_l_l i else rhoT_r_l_l_r_l_l_l_l_r i
def rhoT_r_l_l_r_l_l_l_r_l (_ : ℕ) : ℕ := 14
def rhoT_r_l_l_r_l_l_l_r_r (_ : ℕ) : ℕ := 5
def rhoT_r_l_l_r_l_l_l_r (i : ℕ) : ℕ := if i < 291 then rhoT_r_l_l_r_l_l_l_r_l i else rhoT_r_l_l_r_l_l_l_r_r i
def rhoT_r_l_l_r_l_l_l (i : ℕ) : ℕ := if i < 290 then rhoT_r_l_l_r_l_l_l_l i else rhoT_r_l_l_r_l_l_l_r i
def rhoT_r_l_l_r_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_r_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_r_l_l_r_l (i : ℕ) : ℕ := if i < 293 then rhoT_r_l_l_r_l_l_r_l_l i else rhoT_r_l_l_r_l_l_r_l_r i
def rhoT_r_l_l_r_l_l_r_r_l (_ : ℕ) : ℕ := 13
def rhoT_r_l_l_r_l_l_r_r_r (_ : ℕ) : ℕ := 4
def rhoT_r_l_l_r_l_l_r_r (i : ℕ) : ℕ := if i < 295 then rhoT_r_l_l_r_l_l_r_r_l i else rhoT_r_l_l_r_l_l_r_r_r i
def rhoT_r_l_l_r_l_l_r (i : ℕ) : ℕ := if i < 294 then rhoT_r_l_l_r_l_l_r_l i else rhoT_r_l_l_r_l_l_r_r i
def rhoT_r_l_l_r_l_l (i : ℕ) : ℕ := if i < 292 then rhoT_r_l_l_r_l_l_l i else rhoT_r_l_l_r_l_l_r i
def rhoT_r_l_l_r_l_r_l_l_l (_ : ℕ) : ℕ := 18
def rhoT_r_l_l_r_l_r_l_l_r (_ : ℕ) : ℕ := 27
def rhoT_r_l_l_r_l_r_l_l (i : ℕ) : ℕ := if i < 297 then rhoT_r_l_l_r_l_r_l_l_l i else rhoT_r_l_l_r_l_r_l_l_r i
def rhoT_r_l_l_r_l_r_l_r_l (_ : ℕ) : ℕ := 19
def rhoT_r_l_l_r_l_r_l_r_r (_ : ℕ) : ℕ := 24
def rhoT_r_l_l_r_l_r_l_r (i : ℕ) : ℕ := if i < 299 then rhoT_r_l_l_r_l_r_l_r_l i else rhoT_r_l_l_r_l_r_l_r_r i
def rhoT_r_l_l_r_l_r_l (i : ℕ) : ℕ := if i < 298 then rhoT_r_l_l_r_l_r_l_l i else rhoT_r_l_l_r_l_r_l_r i
def rhoT_r_l_l_r_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_r_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_r_l_r_r_l (i : ℕ) : ℕ := if i < 301 then rhoT_r_l_l_r_l_r_r_l_l i else rhoT_r_l_l_r_l_r_r_l_r i
def rhoT_r_l_l_r_l_r_r_r_l (_ : ℕ) : ℕ := 22
def rhoT_r_l_l_r_l_r_r_r_r (_ : ℕ) : ℕ := 23
def rhoT_r_l_l_r_l_r_r_r (i : ℕ) : ℕ := if i < 303 then rhoT_r_l_l_r_l_r_r_r_l i else rhoT_r_l_l_r_l_r_r_r_r i
def rhoT_r_l_l_r_l_r_r (i : ℕ) : ℕ := if i < 302 then rhoT_r_l_l_r_l_r_r_l i else rhoT_r_l_l_r_l_r_r_r i
def rhoT_r_l_l_r_l_r (i : ℕ) : ℕ := if i < 300 then rhoT_r_l_l_r_l_r_l i else rhoT_r_l_l_r_l_r_r i
def rhoT_r_l_l_r_l (i : ℕ) : ℕ := if i < 296 then rhoT_r_l_l_r_l_l i else rhoT_r_l_l_r_l_r i
def rhoT_r_l_l_r_r_l_l_l_l (_ : ℕ) : ℕ := 16
def rhoT_r_l_l_r_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_r_r_l_l_l (i : ℕ) : ℕ := if i < 305 then rhoT_r_l_l_r_r_l_l_l_l i else rhoT_r_l_l_r_r_l_l_l_r i
def rhoT_r_l_l_r_r_l_l_r_l (_ : ℕ) : ℕ := 15
def rhoT_r_l_l_r_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_l_r_r_l_l_r (i : ℕ) : ℕ := if i < 307 then rhoT_r_l_l_r_r_l_l_r_l i else rhoT_r_l_l_r_r_l_l_r_r i
def rhoT_r_l_l_r_r_l_l (i : ℕ) : ℕ := if i < 306 then rhoT_r_l_l_r_r_l_l_l i else rhoT_r_l_l_r_r_l_l_r i
def rhoT_r_l_l_r_r_l_r_l_l (_ : ℕ) : ℕ := 5
def rhoT_r_l_l_r_r_l_r_l_r (_ : ℕ) : ℕ := 4
def rhoT_r_l_l_r_r_l_r_l (i : ℕ) : ℕ := if i < 309 then rhoT_r_l_l_r_r_l_r_l_l i else rhoT_r_l_l_r_r_l_r_l_r i
def rhoT_r_l_l_r_r_l_r_r_l (_ : ℕ) : ℕ := 12
def rhoT_r_l_l_r_r_l_r_r_r (_ : ℕ) : ℕ := 3
def rhoT_r_l_l_r_r_l_r_r (i : ℕ) : ℕ := if i < 311 then rhoT_r_l_l_r_r_l_r_r_l i else rhoT_r_l_l_r_r_l_r_r_r i
def rhoT_r_l_l_r_r_l_r (i : ℕ) : ℕ := if i < 310 then rhoT_r_l_l_r_r_l_r_l i else rhoT_r_l_l_r_r_l_r_r i
def rhoT_r_l_l_r_r_l (i : ℕ) : ℕ := if i < 308 then rhoT_r_l_l_r_r_l_l i else rhoT_r_l_l_r_r_l_r i
def rhoT_r_l_l_r_r_r_l_l_l (_ : ℕ) : ℕ := 17
def rhoT_r_l_l_r_r_r_l_l_r (_ : ℕ) : ℕ := 26
def rhoT_r_l_l_r_r_r_l_l (i : ℕ) : ℕ := if i < 313 then rhoT_r_l_l_r_r_r_l_l_l i else rhoT_r_l_l_r_r_r_l_l_r i
def rhoT_r_l_l_r_r_r_l_r_l (_ : ℕ) : ℕ := 20
def rhoT_r_l_l_r_r_r_l_r_r (_ : ℕ) : ℕ := 25
def rhoT_r_l_l_r_r_r_l_r (i : ℕ) : ℕ := if i < 315 then rhoT_r_l_l_r_r_r_l_r_l i else rhoT_r_l_l_r_r_r_l_r_r i
def rhoT_r_l_l_r_r_r_l (i : ℕ) : ℕ := if i < 314 then rhoT_r_l_l_r_r_r_l_l i else rhoT_r_l_l_r_r_r_l_r i
def rhoT_r_l_l_r_r_r_r_l_l (_ : ℕ) : ℕ := 6
def rhoT_r_l_l_r_r_r_r_l_r (_ : ℕ) : ℕ := 5
def rhoT_r_l_l_r_r_r_r_l (i : ℕ) : ℕ := if i < 317 then rhoT_r_l_l_r_r_r_r_l_l i else rhoT_r_l_l_r_r_r_r_l_r i
def rhoT_r_l_l_r_r_r_r_r_l (_ : ℕ) : ℕ := 21
def rhoT_r_l_l_r_r_r_r_r_r (_ : ℕ) : ℕ := 22
def rhoT_r_l_l_r_r_r_r_r (i : ℕ) : ℕ := if i < 319 then rhoT_r_l_l_r_r_r_r_r_l i else rhoT_r_l_l_r_r_r_r_r_r i
def rhoT_r_l_l_r_r_r_r (i : ℕ) : ℕ := if i < 318 then rhoT_r_l_l_r_r_r_r_l i else rhoT_r_l_l_r_r_r_r_r i
def rhoT_r_l_l_r_r_r (i : ℕ) : ℕ := if i < 316 then rhoT_r_l_l_r_r_r_l i else rhoT_r_l_l_r_r_r_r i
def rhoT_r_l_l_r_r (i : ℕ) : ℕ := if i < 312 then rhoT_r_l_l_r_r_l i else rhoT_r_l_l_r_r_r i
def rhoT_r_l_l_r (i : ℕ) : ℕ := if i < 304 then rhoT_r_l_l_r_l i else rhoT_r_l_l_r_r i
def rhoT_r_l_l (i : ℕ) : ℕ := if i < 288 then rhoT_r_l_l_l i else rhoT_r_l_l_r i
def rhoT_r_l_r_l_l_l_l_l_l (_ : ℕ) : ℕ := 15
def rhoT_r_l_r_l_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_l_l_l_l_l (i : ℕ) : ℕ := if i < 321 then rhoT_r_l_r_l_l_l_l_l_l i else rhoT_r_l_r_l_l_l_l_l_r i
def rhoT_r_l_r_l_l_l_l_r_l (_ : ℕ) : ℕ := 12
def rhoT_r_l_r_l_l_l_l_r_r (_ : ℕ) : ℕ := 3
def rhoT_r_l_r_l_l_l_l_r (i : ℕ) : ℕ := if i < 323 then rhoT_r_l_r_l_l_l_l_r_l i else rhoT_r_l_r_l_l_l_l_r_r i
def rhoT_r_l_r_l_l_l_l (i : ℕ) : ℕ := if i < 322 then rhoT_r_l_r_l_l_l_l_l i else rhoT_r_l_r_l_l_l_l_r i
def rhoT_r_l_r_l_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_l_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_l_l_l_r_l (i : ℕ) : ℕ := if i < 325 then rhoT_r_l_r_l_l_l_r_l_l i else rhoT_r_l_r_l_l_l_r_l_r i
def rhoT_r_l_r_l_l_l_r_r_l (_ : ℕ) : ℕ := 11
def rhoT_r_l_r_l_l_l_r_r_r (_ : ℕ) : ℕ := 2
def rhoT_r_l_r_l_l_l_r_r (i : ℕ) : ℕ := if i < 327 then rhoT_r_l_r_l_l_l_r_r_l i else rhoT_r_l_r_l_l_l_r_r_r i
def rhoT_r_l_r_l_l_l_r (i : ℕ) : ℕ := if i < 326 then rhoT_r_l_r_l_l_l_r_l i else rhoT_r_l_r_l_l_l_r_r i
def rhoT_r_l_r_l_l_l (i : ℕ) : ℕ := if i < 324 then rhoT_r_l_r_l_l_l_l i else rhoT_r_l_r_l_l_l_r i
def rhoT_r_l_r_l_l_r_l_l_l (_ : ℕ) : ℕ := 6
def rhoT_r_l_r_l_l_r_l_l_r (_ : ℕ) : ℕ := 5
def rhoT_r_l_r_l_l_r_l_l (i : ℕ) : ℕ := if i < 329 then rhoT_r_l_r_l_l_r_l_l_l i else rhoT_r_l_r_l_l_r_l_l_r i
def rhoT_r_l_r_l_l_r_l_r_l (_ : ℕ) : ℕ := 7
def rhoT_r_l_r_l_l_r_l_r_r (_ : ℕ) : ℕ := 2
def rhoT_r_l_r_l_l_r_l_r (i : ℕ) : ℕ := if i < 331 then rhoT_r_l_r_l_l_r_l_r_l i else rhoT_r_l_r_l_l_r_l_r_r i
def rhoT_r_l_r_l_l_r_l (i : ℕ) : ℕ := if i < 330 then rhoT_r_l_r_l_l_r_l_l i else rhoT_r_l_r_l_l_r_l_r i
def rhoT_r_l_r_l_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_l_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_l_l_r_r_l (i : ℕ) : ℕ := if i < 333 then rhoT_r_l_r_l_l_r_r_l_l i else rhoT_r_l_r_l_l_r_r_l_r i
def rhoT_r_l_r_l_l_r_r_r_l (_ : ℕ) : ℕ := 10
def rhoT_r_l_r_l_l_r_r_r_r (_ : ℕ) : ℕ := 1
def rhoT_r_l_r_l_l_r_r_r (i : ℕ) : ℕ := if i < 335 then rhoT_r_l_r_l_l_r_r_r_l i else rhoT_r_l_r_l_l_r_r_r_r i
def rhoT_r_l_r_l_l_r_r (i : ℕ) : ℕ := if i < 334 then rhoT_r_l_r_l_l_r_r_l i else rhoT_r_l_r_l_l_r_r_r i
def rhoT_r_l_r_l_l_r (i : ℕ) : ℕ := if i < 332 then rhoT_r_l_r_l_l_r_l i else rhoT_r_l_r_l_l_r_r i
def rhoT_r_l_r_l_l (i : ℕ) : ℕ := if i < 328 then rhoT_r_l_r_l_l_l i else rhoT_r_l_r_l_l_r i
def rhoT_r_l_r_l_r_l_l_l_l (_ : ℕ) : ℕ := 14
def rhoT_r_l_r_l_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_l_r_l_l_l (i : ℕ) : ℕ := if i < 337 then rhoT_r_l_r_l_r_l_l_l_l i else rhoT_r_l_r_l_r_l_l_l_r i
def rhoT_r_l_r_l_r_l_l_r_l (_ : ℕ) : ℕ := 13
def rhoT_r_l_r_l_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_l_r_l_l_r (i : ℕ) : ℕ := if i < 339 then rhoT_r_l_r_l_r_l_l_r_l i else rhoT_r_l_r_l_r_l_l_r_r i
def rhoT_r_l_r_l_r_l_l (i : ℕ) : ℕ := if i < 338 then rhoT_r_l_r_l_r_l_l_l i else rhoT_r_l_r_l_r_l_l_r i
def rhoT_r_l_r_l_r_l_r_l_l (_ : ℕ) : ℕ := 3
def rhoT_r_l_r_l_r_l_r_l_r (_ : ℕ) : ℕ := 2
def rhoT_r_l_r_l_r_l_r_l (i : ℕ) : ℕ := if i < 341 then rhoT_r_l_r_l_r_l_r_l_l i else rhoT_r_l_r_l_r_l_r_l_r i
def rhoT_r_l_r_l_r_l_r_r_l (_ : ℕ) : ℕ := 10
def rhoT_r_l_r_l_r_l_r_r_r (_ : ℕ) : ℕ := 1
def rhoT_r_l_r_l_r_l_r_r (i : ℕ) : ℕ := if i < 343 then rhoT_r_l_r_l_r_l_r_r_l i else rhoT_r_l_r_l_r_l_r_r_r i
def rhoT_r_l_r_l_r_l_r (i : ℕ) : ℕ := if i < 342 then rhoT_r_l_r_l_r_l_r_l i else rhoT_r_l_r_l_r_l_r_r i
def rhoT_r_l_r_l_r_l (i : ℕ) : ℕ := if i < 340 then rhoT_r_l_r_l_r_l_l i else rhoT_r_l_r_l_r_l_r i
def rhoT_r_l_r_l_r_r_l_l_l (_ : ℕ) : ℕ := 5
def rhoT_r_l_r_l_r_r_l_l_r (_ : ℕ) : ℕ := 4
def rhoT_r_l_r_l_r_r_l_l (i : ℕ) : ℕ := if i < 345 then rhoT_r_l_r_l_r_r_l_l_l i else rhoT_r_l_r_l_r_r_l_l_r i
def rhoT_r_l_r_l_r_r_l_r_l (_ : ℕ) : ℕ := 8
def rhoT_r_l_r_l_r_r_l_r_r (_ : ℕ) : ℕ := 3
def rhoT_r_l_r_l_r_r_l_r (i : ℕ) : ℕ := if i < 347 then rhoT_r_l_r_l_r_r_l_r_l i else rhoT_r_l_r_l_r_r_l_r_r i
def rhoT_r_l_r_l_r_r_l (i : ℕ) : ℕ := if i < 346 then rhoT_r_l_r_l_r_r_l_l i else rhoT_r_l_r_l_r_r_l_r i
def rhoT_r_l_r_l_r_r_r_l_l (_ : ℕ) : ℕ := 2
def rhoT_r_l_r_l_r_r_r_l_r (_ : ℕ) : ℕ := 1
def rhoT_r_l_r_l_r_r_r_l (i : ℕ) : ℕ := if i < 349 then rhoT_r_l_r_l_r_r_r_l_l i else rhoT_r_l_r_l_r_r_r_l_r i
def rhoT_r_l_r_l_r_r_r_r_l (_ : ℕ) : ℕ := 9
def rhoT_r_l_r_l_r_r_r_r_r (_ : ℕ) : ℕ := 0
def rhoT_r_l_r_l_r_r_r_r (i : ℕ) : ℕ := if i < 351 then rhoT_r_l_r_l_r_r_r_r_l i else rhoT_r_l_r_l_r_r_r_r_r i
def rhoT_r_l_r_l_r_r_r (i : ℕ) : ℕ := if i < 350 then rhoT_r_l_r_l_r_r_r_l i else rhoT_r_l_r_l_r_r_r_r i
def rhoT_r_l_r_l_r_r (i : ℕ) : ℕ := if i < 348 then rhoT_r_l_r_l_r_r_l i else rhoT_r_l_r_l_r_r_r i
def rhoT_r_l_r_l_r (i : ℕ) : ℕ := if i < 344 then rhoT_r_l_r_l_r_l i else rhoT_r_l_r_l_r_r i
def rhoT_r_l_r_l (i : ℕ) : ℕ := if i < 336 then rhoT_r_l_r_l_l i else rhoT_r_l_r_l_r i
def rhoT_r_l_r_r_l_l_l_l_l (_ : ℕ) : ℕ := 16
def rhoT_r_l_r_r_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_r_l_l_l_l (i : ℕ) : ℕ := if i < 353 then rhoT_r_l_r_r_l_l_l_l_l i else rhoT_r_l_r_r_l_l_l_l_r i
def rhoT_r_l_r_r_l_l_l_r_l (_ : ℕ) : ℕ := 13
def rhoT_r_l_r_r_l_l_l_r_r (_ : ℕ) : ℕ := 4
def rhoT_r_l_r_r_l_l_l_r (i : ℕ) : ℕ := if i < 355 then rhoT_r_l_r_r_l_l_l_r_l i else rhoT_r_l_r_r_l_l_l_r_r i
def rhoT_r_l_r_r_l_l_l (i : ℕ) : ℕ := if i < 354 then rhoT_r_l_r_r_l_l_l_l i else rhoT_r_l_r_r_l_l_l_r i
def rhoT_r_l_r_r_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_r_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_r_l_l_r_l (i : ℕ) : ℕ := if i < 357 then rhoT_r_l_r_r_l_l_r_l_l i else rhoT_r_l_r_r_l_l_r_l_r i
def rhoT_r_l_r_r_l_l_r_r_l (_ : ℕ) : ℕ := 12
def rhoT_r_l_r_r_l_l_r_r_r (_ : ℕ) : ℕ := 3
def rhoT_r_l_r_r_l_l_r_r (i : ℕ) : ℕ := if i < 359 then rhoT_r_l_r_r_l_l_r_r_l i else rhoT_r_l_r_r_l_l_r_r_r i
def rhoT_r_l_r_r_l_l_r (i : ℕ) : ℕ := if i < 358 then rhoT_r_l_r_r_l_l_r_l i else rhoT_r_l_r_r_l_l_r_r i
def rhoT_r_l_r_r_l_l (i : ℕ) : ℕ := if i < 356 then rhoT_r_l_r_r_l_l_l i else rhoT_r_l_r_r_l_l_r i
def rhoT_r_l_r_r_l_r_l_l_l (_ : ℕ) : ℕ := 17
def rhoT_r_l_r_r_l_r_l_l_r (_ : ℕ) : ℕ := 26
def rhoT_r_l_r_r_l_r_l_l (i : ℕ) : ℕ := if i < 361 then rhoT_r_l_r_r_l_r_l_l_l i else rhoT_r_l_r_r_l_r_l_l_r i
def rhoT_r_l_r_r_l_r_l_r_l (_ : ℕ) : ℕ := 18
def rhoT_r_l_r_r_l_r_l_r_r (_ : ℕ) : ℕ := 23
def rhoT_r_l_r_r_l_r_l_r (i : ℕ) : ℕ := if i < 363 then rhoT_r_l_r_r_l_r_l_r_l i else rhoT_r_l_r_r_l_r_l_r_r i
def rhoT_r_l_r_r_l_r_l (i : ℕ) : ℕ := if i < 362 then rhoT_r_l_r_r_l_r_l_l i else rhoT_r_l_r_r_l_r_l_r i
def rhoT_r_l_r_r_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_r_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_r_l_r_r_l (i : ℕ) : ℕ := if i < 365 then rhoT_r_l_r_r_l_r_r_l_l i else rhoT_r_l_r_r_l_r_r_l_r i
def rhoT_r_l_r_r_l_r_r_r_l (_ : ℕ) : ℕ := 21
def rhoT_r_l_r_r_l_r_r_r_r (_ : ℕ) : ℕ := 22
def rhoT_r_l_r_r_l_r_r_r (i : ℕ) : ℕ := if i < 367 then rhoT_r_l_r_r_l_r_r_r_l i else rhoT_r_l_r_r_l_r_r_r_r i
def rhoT_r_l_r_r_l_r_r (i : ℕ) : ℕ := if i < 366 then rhoT_r_l_r_r_l_r_r_l i else rhoT_r_l_r_r_l_r_r_r i
def rhoT_r_l_r_r_l_r (i : ℕ) : ℕ := if i < 364 then rhoT_r_l_r_r_l_r_l i else rhoT_r_l_r_r_l_r_r i
def rhoT_r_l_r_r_l (i : ℕ) : ℕ := if i < 360 then rhoT_r_l_r_r_l_l i else rhoT_r_l_r_r_l_r i
def rhoT_r_l_r_r_r_l_l_l_l (_ : ℕ) : ℕ := 15
def rhoT_r_l_r_r_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_r_r_l_l_l (i : ℕ) : ℕ := if i < 369 then rhoT_r_l_r_r_r_l_l_l_l i else rhoT_r_l_r_r_r_l_l_l_r i
def rhoT_r_l_r_r_r_l_l_r_l (_ : ℕ) : ℕ := 14
def rhoT_r_l_r_r_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_r_l_r_r_r_l_l_r (i : ℕ) : ℕ := if i < 371 then rhoT_r_l_r_r_r_l_l_r_l i else rhoT_r_l_r_r_r_l_l_r_r i
def rhoT_r_l_r_r_r_l_l (i : ℕ) : ℕ := if i < 370 then rhoT_r_l_r_r_r_l_l_l i else rhoT_r_l_r_r_r_l_l_r i
def rhoT_r_l_r_r_r_l_r_l_l (_ : ℕ) : ℕ := 4
def rhoT_r_l_r_r_r_l_r_l_r (_ : ℕ) : ℕ := 3
def rhoT_r_l_r_r_r_l_r_l (i : ℕ) : ℕ := if i < 373 then rhoT_r_l_r_r_r_l_r_l_l i else rhoT_r_l_r_r_r_l_r_l_r i
def rhoT_r_l_r_r_r_l_r_r_l (_ : ℕ) : ℕ := 11
def rhoT_r_l_r_r_r_l_r_r_r (_ : ℕ) : ℕ := 2
def rhoT_r_l_r_r_r_l_r_r (i : ℕ) : ℕ := if i < 375 then rhoT_r_l_r_r_r_l_r_r_l i else rhoT_r_l_r_r_r_l_r_r_r i
def rhoT_r_l_r_r_r_l_r (i : ℕ) : ℕ := if i < 374 then rhoT_r_l_r_r_r_l_r_l i else rhoT_r_l_r_r_r_l_r_r i
def rhoT_r_l_r_r_r_l (i : ℕ) : ℕ := if i < 372 then rhoT_r_l_r_r_r_l_l i else rhoT_r_l_r_r_r_l_r i
def rhoT_r_l_r_r_r_r_l_l_l (_ : ℕ) : ℕ := 16
def rhoT_r_l_r_r_r_r_l_l_r (_ : ℕ) : ℕ := 25
def rhoT_r_l_r_r_r_r_l_l (i : ℕ) : ℕ := if i < 377 then rhoT_r_l_r_r_r_r_l_l_l i else rhoT_r_l_r_r_r_r_l_l_r i
def rhoT_r_l_r_r_r_r_l_r_l (_ : ℕ) : ℕ := 19
def rhoT_r_l_r_r_r_r_l_r_r (_ : ℕ) : ℕ := 24
def rhoT_r_l_r_r_r_r_l_r (i : ℕ) : ℕ := if i < 379 then rhoT_r_l_r_r_r_r_l_r_l i else rhoT_r_l_r_r_r_r_l_r_r i
def rhoT_r_l_r_r_r_r_l (i : ℕ) : ℕ := if i < 378 then rhoT_r_l_r_r_r_r_l_l i else rhoT_r_l_r_r_r_r_l_r i
def rhoT_r_l_r_r_r_r_r_l_l (_ : ℕ) : ℕ := 5
def rhoT_r_l_r_r_r_r_r_l_r (_ : ℕ) : ℕ := 4
def rhoT_r_l_r_r_r_r_r_l (i : ℕ) : ℕ := if i < 381 then rhoT_r_l_r_r_r_r_r_l_l i else rhoT_r_l_r_r_r_r_r_l_r i
def rhoT_r_l_r_r_r_r_r_r_l (_ : ℕ) : ℕ := 20
def rhoT_r_l_r_r_r_r_r_r_r (_ : ℕ) : ℕ := 21
def rhoT_r_l_r_r_r_r_r_r (i : ℕ) : ℕ := if i < 383 then rhoT_r_l_r_r_r_r_r_r_l i else rhoT_r_l_r_r_r_r_r_r_r i
def rhoT_r_l_r_r_r_r_r (i : ℕ) : ℕ := if i < 382 then rhoT_r_l_r_r_r_r_r_l i else rhoT_r_l_r_r_r_r_r_r i
def rhoT_r_l_r_r_r_r (i : ℕ) : ℕ := if i < 380 then rhoT_r_l_r_r_r_r_l i else rhoT_r_l_r_r_r_r_r i
def rhoT_r_l_r_r_r (i : ℕ) : ℕ := if i < 376 then rhoT_r_l_r_r_r_l i else rhoT_r_l_r_r_r_r i
def rhoT_r_l_r_r (i : ℕ) : ℕ := if i < 368 then rhoT_r_l_r_r_l i else rhoT_r_l_r_r_r i
def rhoT_r_l_r (i : ℕ) : ℕ := if i < 352 then rhoT_r_l_r_l i else rhoT_r_l_r_r i
def rhoT_r_l (i : ℕ) : ℕ := if i < 320 then rhoT_r_l_l i else rhoT_r_l_r i
def rhoT_r_r_l_l_l_l_l_l_l (_ : ℕ) : ℕ := 39
def rhoT_r_r_l_l_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_l_l_l_l_l (i : ℕ) : ℕ := if i < 385 then rhoT_r_r_l_l_l_l_l_l_l i else rhoT_r_r_l_l_l_l_l_l_r i
def rhoT_r_r_l_l_l_l_l_r_l (_ : ℕ) : ℕ := 36
def rhoT_r_r_l_l_l_l_l_r_r (_ : ℕ) : ℕ := 7
def rhoT_r_r_l_l_l_l_l_r (i : ℕ) : ℕ := if i < 387 then rhoT_r_r_l_l_l_l_l_r_l i else rhoT_r_r_l_l_l_l_l_r_r i
def rhoT_r_r_l_l_l_l_l (i : ℕ) : ℕ := if i < 386 then rhoT_r_r_l_l_l_l_l_l i else rhoT_r_r_l_l_l_l_l_r i
def rhoT_r_r_l_l_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_l_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_l_l_l_r_l (i : ℕ) : ℕ := if i < 389 then rhoT_r_r_l_l_l_l_r_l_l i else rhoT_r_r_l_l_l_l_r_l_r i
def rhoT_r_r_l_l_l_l_r_r_l (_ : ℕ) : ℕ := 35
def rhoT_r_r_l_l_l_l_r_r_r (_ : ℕ) : ℕ := 6
def rhoT_r_r_l_l_l_l_r_r (i : ℕ) : ℕ := if i < 391 then rhoT_r_r_l_l_l_l_r_r_l i else rhoT_r_r_l_l_l_l_r_r_r i
def rhoT_r_r_l_l_l_l_r (i : ℕ) : ℕ := if i < 390 then rhoT_r_r_l_l_l_l_r_l i else rhoT_r_r_l_l_l_l_r_r i
def rhoT_r_r_l_l_l_l (i : ℕ) : ℕ := if i < 388 then rhoT_r_r_l_l_l_l_l i else rhoT_r_r_l_l_l_l_r i
def rhoT_r_r_l_l_l_r_l_l_l (_ : ℕ) : ℕ := 30
def rhoT_r_r_l_l_l_r_l_l_r (_ : ℕ) : ℕ := 29
def rhoT_r_r_l_l_l_r_l_l (i : ℕ) : ℕ := if i < 393 then rhoT_r_r_l_l_l_r_l_l_l i else rhoT_r_r_l_l_l_r_l_l_r i
def rhoT_r_r_l_l_l_r_l_r_l (_ : ℕ) : ℕ := 31
def rhoT_r_r_l_l_l_r_l_r_r (_ : ℕ) : ℕ := 26
def rhoT_r_r_l_l_l_r_l_r (i : ℕ) : ℕ := if i < 395 then rhoT_r_r_l_l_l_r_l_r_l i else rhoT_r_r_l_l_l_r_l_r_r i
def rhoT_r_r_l_l_l_r_l (i : ℕ) : ℕ := if i < 394 then rhoT_r_r_l_l_l_r_l_l i else rhoT_r_r_l_l_l_r_l_r i
def rhoT_r_r_l_l_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_l_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_l_l_r_r_l (i : ℕ) : ℕ := if i < 397 then rhoT_r_r_l_l_l_r_r_l_l i else rhoT_r_r_l_l_l_r_r_l_r i
def rhoT_r_r_l_l_l_r_r_r_l (_ : ℕ) : ℕ := 34
def rhoT_r_r_l_l_l_r_r_r_r (_ : ℕ) : ℕ := 25
def rhoT_r_r_l_l_l_r_r_r (i : ℕ) : ℕ := if i < 399 then rhoT_r_r_l_l_l_r_r_r_l i else rhoT_r_r_l_l_l_r_r_r_r i
def rhoT_r_r_l_l_l_r_r (i : ℕ) : ℕ := if i < 398 then rhoT_r_r_l_l_l_r_r_l i else rhoT_r_r_l_l_l_r_r_r i
def rhoT_r_r_l_l_l_r (i : ℕ) : ℕ := if i < 396 then rhoT_r_r_l_l_l_r_l i else rhoT_r_r_l_l_l_r_r i
def rhoT_r_r_l_l_l (i : ℕ) : ℕ := if i < 392 then rhoT_r_r_l_l_l_l i else rhoT_r_r_l_l_l_r i
def rhoT_r_r_l_l_r_l_l_l_l (_ : ℕ) : ℕ := 38
def rhoT_r_r_l_l_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_l_r_l_l_l (i : ℕ) : ℕ := if i < 401 then rhoT_r_r_l_l_r_l_l_l_l i else rhoT_r_r_l_l_r_l_l_l_r i
def rhoT_r_r_l_l_r_l_l_r_l (_ : ℕ) : ℕ := 37
def rhoT_r_r_l_l_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_l_r_l_l_r (i : ℕ) : ℕ := if i < 403 then rhoT_r_r_l_l_r_l_l_r_l i else rhoT_r_r_l_l_r_l_l_r_r i
def rhoT_r_r_l_l_r_l_l (i : ℕ) : ℕ := if i < 402 then rhoT_r_r_l_l_r_l_l_l i else rhoT_r_r_l_l_r_l_l_r i
def rhoT_r_r_l_l_r_l_r_l_l (_ : ℕ) : ℕ := 7
def rhoT_r_r_l_l_r_l_r_l_r (_ : ℕ) : ℕ := 6
def rhoT_r_r_l_l_r_l_r_l (i : ℕ) : ℕ := if i < 405 then rhoT_r_r_l_l_r_l_r_l_l i else rhoT_r_r_l_l_r_l_r_l_r i
def rhoT_r_r_l_l_r_l_r_r_l (_ : ℕ) : ℕ := 34
def rhoT_r_r_l_l_r_l_r_r_r (_ : ℕ) : ℕ := 5
def rhoT_r_r_l_l_r_l_r_r (i : ℕ) : ℕ := if i < 407 then rhoT_r_r_l_l_r_l_r_r_l i else rhoT_r_r_l_l_r_l_r_r_r i
def rhoT_r_r_l_l_r_l_r (i : ℕ) : ℕ := if i < 406 then rhoT_r_r_l_l_r_l_r_l i else rhoT_r_r_l_l_r_l_r_r i
def rhoT_r_r_l_l_r_l (i : ℕ) : ℕ := if i < 404 then rhoT_r_r_l_l_r_l_l i else rhoT_r_r_l_l_r_l_r i
def rhoT_r_r_l_l_r_r_l_l_l (_ : ℕ) : ℕ := 29
def rhoT_r_r_l_l_r_r_l_l_r (_ : ℕ) : ℕ := 28
def rhoT_r_r_l_l_r_r_l_l (i : ℕ) : ℕ := if i < 409 then rhoT_r_r_l_l_r_r_l_l_l i else rhoT_r_r_l_l_r_r_l_l_r i
def rhoT_r_r_l_l_r_r_l_r_l (_ : ℕ) : ℕ := 32
def rhoT_r_r_l_l_r_r_l_r_r (_ : ℕ) : ℕ := 27
def rhoT_r_r_l_l_r_r_l_r (i : ℕ) : ℕ := if i < 411 then rhoT_r_r_l_l_r_r_l_r_l i else rhoT_r_r_l_l_r_r_l_r_r i
def rhoT_r_r_l_l_r_r_l (i : ℕ) : ℕ := if i < 410 then rhoT_r_r_l_l_r_r_l_l i else rhoT_r_r_l_l_r_r_l_r i
def rhoT_r_r_l_l_r_r_r_l_l (_ : ℕ) : ℕ := 8
def rhoT_r_r_l_l_r_r_r_l_r (_ : ℕ) : ℕ := 7
def rhoT_r_r_l_l_r_r_r_l (i : ℕ) : ℕ := if i < 413 then rhoT_r_r_l_l_r_r_r_l_l i else rhoT_r_r_l_l_r_r_r_l_r i
def rhoT_r_r_l_l_r_r_r_r_l (_ : ℕ) : ℕ := 33
def rhoT_r_r_l_l_r_r_r_r_r (_ : ℕ) : ℕ := 24
def rhoT_r_r_l_l_r_r_r_r (i : ℕ) : ℕ := if i < 415 then rhoT_r_r_l_l_r_r_r_r_l i else rhoT_r_r_l_l_r_r_r_r_r i
def rhoT_r_r_l_l_r_r_r (i : ℕ) : ℕ := if i < 414 then rhoT_r_r_l_l_r_r_r_l i else rhoT_r_r_l_l_r_r_r_r i
def rhoT_r_r_l_l_r_r (i : ℕ) : ℕ := if i < 412 then rhoT_r_r_l_l_r_r_l i else rhoT_r_r_l_l_r_r_r i
def rhoT_r_r_l_l_r (i : ℕ) : ℕ := if i < 408 then rhoT_r_r_l_l_r_l i else rhoT_r_r_l_l_r_r i
def rhoT_r_r_l_l (i : ℕ) : ℕ := if i < 400 then rhoT_r_r_l_l_l i else rhoT_r_r_l_l_r i
def rhoT_r_r_l_r_l_l_l_l_l (_ : ℕ) : ℕ := 18
def rhoT_r_r_l_r_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_r_l_l_l_l (i : ℕ) : ℕ := if i < 417 then rhoT_r_r_l_r_l_l_l_l_l i else rhoT_r_r_l_r_l_l_l_l_r i
def rhoT_r_r_l_r_l_l_l_r_l (_ : ℕ) : ℕ := 15
def rhoT_r_r_l_r_l_l_l_r_r (_ : ℕ) : ℕ := 6
def rhoT_r_r_l_r_l_l_l_r (i : ℕ) : ℕ := if i < 419 then rhoT_r_r_l_r_l_l_l_r_l i else rhoT_r_r_l_r_l_l_l_r_r i
def rhoT_r_r_l_r_l_l_l (i : ℕ) : ℕ := if i < 418 then rhoT_r_r_l_r_l_l_l_l i else rhoT_r_r_l_r_l_l_l_r i
def rhoT_r_r_l_r_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_r_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_r_l_l_r_l (i : ℕ) : ℕ := if i < 421 then rhoT_r_r_l_r_l_l_r_l_l i else rhoT_r_r_l_r_l_l_r_l_r i
def rhoT_r_r_l_r_l_l_r_r_l (_ : ℕ) : ℕ := 14
def rhoT_r_r_l_r_l_l_r_r_r (_ : ℕ) : ℕ := 5
def rhoT_r_r_l_r_l_l_r_r (i : ℕ) : ℕ := if i < 423 then rhoT_r_r_l_r_l_l_r_r_l i else rhoT_r_r_l_r_l_l_r_r_r i
def rhoT_r_r_l_r_l_l_r (i : ℕ) : ℕ := if i < 422 then rhoT_r_r_l_r_l_l_r_l i else rhoT_r_r_l_r_l_l_r_r i
def rhoT_r_r_l_r_l_l (i : ℕ) : ℕ := if i < 420 then rhoT_r_r_l_r_l_l_l i else rhoT_r_r_l_r_l_l_r i
def rhoT_r_r_l_r_l_r_l_l_l (_ : ℕ) : ℕ := 19
def rhoT_r_r_l_r_l_r_l_l_r (_ : ℕ) : ℕ := 28
def rhoT_r_r_l_r_l_r_l_l (i : ℕ) : ℕ := if i < 425 then rhoT_r_r_l_r_l_r_l_l_l i else rhoT_r_r_l_r_l_r_l_l_r i
def rhoT_r_r_l_r_l_r_l_r_l (_ : ℕ) : ℕ := 20
def rhoT_r_r_l_r_l_r_l_r_r (_ : ℕ) : ℕ := 25
def rhoT_r_r_l_r_l_r_l_r (i : ℕ) : ℕ := if i < 427 then rhoT_r_r_l_r_l_r_l_r_l i else rhoT_r_r_l_r_l_r_l_r_r i
def rhoT_r_r_l_r_l_r_l (i : ℕ) : ℕ := if i < 426 then rhoT_r_r_l_r_l_r_l_l i else rhoT_r_r_l_r_l_r_l_r i
def rhoT_r_r_l_r_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_r_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_r_l_r_r_l (i : ℕ) : ℕ := if i < 429 then rhoT_r_r_l_r_l_r_r_l_l i else rhoT_r_r_l_r_l_r_r_l_r i
def rhoT_r_r_l_r_l_r_r_r_l (_ : ℕ) : ℕ := 23
def rhoT_r_r_l_r_l_r_r_r_r (_ : ℕ) : ℕ := 24
def rhoT_r_r_l_r_l_r_r_r (i : ℕ) : ℕ := if i < 431 then rhoT_r_r_l_r_l_r_r_r_l i else rhoT_r_r_l_r_l_r_r_r_r i
def rhoT_r_r_l_r_l_r_r (i : ℕ) : ℕ := if i < 430 then rhoT_r_r_l_r_l_r_r_l i else rhoT_r_r_l_r_l_r_r_r i
def rhoT_r_r_l_r_l_r (i : ℕ) : ℕ := if i < 428 then rhoT_r_r_l_r_l_r_l i else rhoT_r_r_l_r_l_r_r i
def rhoT_r_r_l_r_l (i : ℕ) : ℕ := if i < 424 then rhoT_r_r_l_r_l_l i else rhoT_r_r_l_r_l_r i
def rhoT_r_r_l_r_r_l_l_l_l (_ : ℕ) : ℕ := 17
def rhoT_r_r_l_r_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_r_r_l_l_l (i : ℕ) : ℕ := if i < 433 then rhoT_r_r_l_r_r_l_l_l_l i else rhoT_r_r_l_r_r_l_l_l_r i
def rhoT_r_r_l_r_r_l_l_r_l (_ : ℕ) : ℕ := 16
def rhoT_r_r_l_r_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_l_r_r_l_l_r (i : ℕ) : ℕ := if i < 435 then rhoT_r_r_l_r_r_l_l_r_l i else rhoT_r_r_l_r_r_l_l_r_r i
def rhoT_r_r_l_r_r_l_l (i : ℕ) : ℕ := if i < 434 then rhoT_r_r_l_r_r_l_l_l i else rhoT_r_r_l_r_r_l_l_r i
def rhoT_r_r_l_r_r_l_r_l_l (_ : ℕ) : ℕ := 6
def rhoT_r_r_l_r_r_l_r_l_r (_ : ℕ) : ℕ := 5
def rhoT_r_r_l_r_r_l_r_l (i : ℕ) : ℕ := if i < 437 then rhoT_r_r_l_r_r_l_r_l_l i else rhoT_r_r_l_r_r_l_r_l_r i
def rhoT_r_r_l_r_r_l_r_r_l (_ : ℕ) : ℕ := 13
def rhoT_r_r_l_r_r_l_r_r_r (_ : ℕ) : ℕ := 4
def rhoT_r_r_l_r_r_l_r_r (i : ℕ) : ℕ := if i < 439 then rhoT_r_r_l_r_r_l_r_r_l i else rhoT_r_r_l_r_r_l_r_r_r i
def rhoT_r_r_l_r_r_l_r (i : ℕ) : ℕ := if i < 438 then rhoT_r_r_l_r_r_l_r_l i else rhoT_r_r_l_r_r_l_r_r i
def rhoT_r_r_l_r_r_l (i : ℕ) : ℕ := if i < 436 then rhoT_r_r_l_r_r_l_l i else rhoT_r_r_l_r_r_l_r i
def rhoT_r_r_l_r_r_r_l_l_l (_ : ℕ) : ℕ := 18
def rhoT_r_r_l_r_r_r_l_l_r (_ : ℕ) : ℕ := 27
def rhoT_r_r_l_r_r_r_l_l (i : ℕ) : ℕ := if i < 441 then rhoT_r_r_l_r_r_r_l_l_l i else rhoT_r_r_l_r_r_r_l_l_r i
def rhoT_r_r_l_r_r_r_l_r_l (_ : ℕ) : ℕ := 21
def rhoT_r_r_l_r_r_r_l_r_r (_ : ℕ) : ℕ := 26
def rhoT_r_r_l_r_r_r_l_r (i : ℕ) : ℕ := if i < 443 then rhoT_r_r_l_r_r_r_l_r_l i else rhoT_r_r_l_r_r_r_l_r_r i
def rhoT_r_r_l_r_r_r_l (i : ℕ) : ℕ := if i < 442 then rhoT_r_r_l_r_r_r_l_l i else rhoT_r_r_l_r_r_r_l_r i
def rhoT_r_r_l_r_r_r_r_l_l (_ : ℕ) : ℕ := 7
def rhoT_r_r_l_r_r_r_r_l_r (_ : ℕ) : ℕ := 6
def rhoT_r_r_l_r_r_r_r_l (i : ℕ) : ℕ := if i < 445 then rhoT_r_r_l_r_r_r_r_l_l i else rhoT_r_r_l_r_r_r_r_l_r i
def rhoT_r_r_l_r_r_r_r_r_l (_ : ℕ) : ℕ := 22
def rhoT_r_r_l_r_r_r_r_r_r (_ : ℕ) : ℕ := 23
def rhoT_r_r_l_r_r_r_r_r (i : ℕ) : ℕ := if i < 447 then rhoT_r_r_l_r_r_r_r_r_l i else rhoT_r_r_l_r_r_r_r_r_r i
def rhoT_r_r_l_r_r_r_r (i : ℕ) : ℕ := if i < 446 then rhoT_r_r_l_r_r_r_r_l i else rhoT_r_r_l_r_r_r_r_r i
def rhoT_r_r_l_r_r_r (i : ℕ) : ℕ := if i < 444 then rhoT_r_r_l_r_r_r_l i else rhoT_r_r_l_r_r_r_r i
def rhoT_r_r_l_r_r (i : ℕ) : ℕ := if i < 440 then rhoT_r_r_l_r_r_l i else rhoT_r_r_l_r_r_r i
def rhoT_r_r_l_r (i : ℕ) : ℕ := if i < 432 then rhoT_r_r_l_r_l i else rhoT_r_r_l_r_r i
def rhoT_r_r_l (i : ℕ) : ℕ := if i < 416 then rhoT_r_r_l_l i else rhoT_r_r_l_r i
def rhoT_r_r_r_l_l_l_l_l_l (_ : ℕ) : ℕ := 40
def rhoT_r_r_r_l_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_l_l_l_l_l (i : ℕ) : ℕ := if i < 449 then rhoT_r_r_r_l_l_l_l_l_l i else rhoT_r_r_r_l_l_l_l_l_r i
def rhoT_r_r_r_l_l_l_l_r_l (_ : ℕ) : ℕ := 37
def rhoT_r_r_r_l_l_l_l_r_r (_ : ℕ) : ℕ := 8
def rhoT_r_r_r_l_l_l_l_r (i : ℕ) : ℕ := if i < 451 then rhoT_r_r_r_l_l_l_l_r_l i else rhoT_r_r_r_l_l_l_l_r_r i
def rhoT_r_r_r_l_l_l_l (i : ℕ) : ℕ := if i < 450 then rhoT_r_r_r_l_l_l_l_l i else rhoT_r_r_r_l_l_l_l_r i
def rhoT_r_r_r_l_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_l_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_l_l_l_r_l (i : ℕ) : ℕ := if i < 453 then rhoT_r_r_r_l_l_l_r_l_l i else rhoT_r_r_r_l_l_l_r_l_r i
def rhoT_r_r_r_l_l_l_r_r_l (_ : ℕ) : ℕ := 36
def rhoT_r_r_r_l_l_l_r_r_r (_ : ℕ) : ℕ := 7
def rhoT_r_r_r_l_l_l_r_r (i : ℕ) : ℕ := if i < 455 then rhoT_r_r_r_l_l_l_r_r_l i else rhoT_r_r_r_l_l_l_r_r_r i
def rhoT_r_r_r_l_l_l_r (i : ℕ) : ℕ := if i < 454 then rhoT_r_r_r_l_l_l_r_l i else rhoT_r_r_r_l_l_l_r_r i
def rhoT_r_r_r_l_l_l (i : ℕ) : ℕ := if i < 452 then rhoT_r_r_r_l_l_l_l i else rhoT_r_r_r_l_l_l_r i
def rhoT_r_r_r_l_l_r_l_l_l (_ : ℕ) : ℕ := 31
def rhoT_r_r_r_l_l_r_l_l_r (_ : ℕ) : ℕ := 30
def rhoT_r_r_r_l_l_r_l_l (i : ℕ) : ℕ := if i < 457 then rhoT_r_r_r_l_l_r_l_l_l i else rhoT_r_r_r_l_l_r_l_l_r i
def rhoT_r_r_r_l_l_r_l_r_l (_ : ℕ) : ℕ := 32
def rhoT_r_r_r_l_l_r_l_r_r (_ : ℕ) : ℕ := 27
def rhoT_r_r_r_l_l_r_l_r (i : ℕ) : ℕ := if i < 459 then rhoT_r_r_r_l_l_r_l_r_l i else rhoT_r_r_r_l_l_r_l_r_r i
def rhoT_r_r_r_l_l_r_l (i : ℕ) : ℕ := if i < 458 then rhoT_r_r_r_l_l_r_l_l i else rhoT_r_r_r_l_l_r_l_r i
def rhoT_r_r_r_l_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_l_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_l_l_r_r_l (i : ℕ) : ℕ := if i < 461 then rhoT_r_r_r_l_l_r_r_l_l i else rhoT_r_r_r_l_l_r_r_l_r i
def rhoT_r_r_r_l_l_r_r_r_l (_ : ℕ) : ℕ := 35
def rhoT_r_r_r_l_l_r_r_r_r (_ : ℕ) : ℕ := 26
def rhoT_r_r_r_l_l_r_r_r (i : ℕ) : ℕ := if i < 463 then rhoT_r_r_r_l_l_r_r_r_l i else rhoT_r_r_r_l_l_r_r_r_r i
def rhoT_r_r_r_l_l_r_r (i : ℕ) : ℕ := if i < 462 then rhoT_r_r_r_l_l_r_r_l i else rhoT_r_r_r_l_l_r_r_r i
def rhoT_r_r_r_l_l_r (i : ℕ) : ℕ := if i < 460 then rhoT_r_r_r_l_l_r_l i else rhoT_r_r_r_l_l_r_r i
def rhoT_r_r_r_l_l (i : ℕ) : ℕ := if i < 456 then rhoT_r_r_r_l_l_l i else rhoT_r_r_r_l_l_r i
def rhoT_r_r_r_l_r_l_l_l_l (_ : ℕ) : ℕ := 39
def rhoT_r_r_r_l_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_l_r_l_l_l (i : ℕ) : ℕ := if i < 465 then rhoT_r_r_r_l_r_l_l_l_l i else rhoT_r_r_r_l_r_l_l_l_r i
def rhoT_r_r_r_l_r_l_l_r_l (_ : ℕ) : ℕ := 38
def rhoT_r_r_r_l_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_l_r_l_l_r (i : ℕ) : ℕ := if i < 467 then rhoT_r_r_r_l_r_l_l_r_l i else rhoT_r_r_r_l_r_l_l_r_r i
def rhoT_r_r_r_l_r_l_l (i : ℕ) : ℕ := if i < 466 then rhoT_r_r_r_l_r_l_l_l i else rhoT_r_r_r_l_r_l_l_r i
def rhoT_r_r_r_l_r_l_r_l_l (_ : ℕ) : ℕ := 8
def rhoT_r_r_r_l_r_l_r_l_r (_ : ℕ) : ℕ := 7
def rhoT_r_r_r_l_r_l_r_l (i : ℕ) : ℕ := if i < 469 then rhoT_r_r_r_l_r_l_r_l_l i else rhoT_r_r_r_l_r_l_r_l_r i
def rhoT_r_r_r_l_r_l_r_r_l (_ : ℕ) : ℕ := 35
def rhoT_r_r_r_l_r_l_r_r_r (_ : ℕ) : ℕ := 6
def rhoT_r_r_r_l_r_l_r_r (i : ℕ) : ℕ := if i < 471 then rhoT_r_r_r_l_r_l_r_r_l i else rhoT_r_r_r_l_r_l_r_r_r i
def rhoT_r_r_r_l_r_l_r (i : ℕ) : ℕ := if i < 470 then rhoT_r_r_r_l_r_l_r_l i else rhoT_r_r_r_l_r_l_r_r i
def rhoT_r_r_r_l_r_l (i : ℕ) : ℕ := if i < 468 then rhoT_r_r_r_l_r_l_l i else rhoT_r_r_r_l_r_l_r i
def rhoT_r_r_r_l_r_r_l_l_l (_ : ℕ) : ℕ := 30
def rhoT_r_r_r_l_r_r_l_l_r (_ : ℕ) : ℕ := 29
def rhoT_r_r_r_l_r_r_l_l (i : ℕ) : ℕ := if i < 473 then rhoT_r_r_r_l_r_r_l_l_l i else rhoT_r_r_r_l_r_r_l_l_r i
def rhoT_r_r_r_l_r_r_l_r_l (_ : ℕ) : ℕ := 33
def rhoT_r_r_r_l_r_r_l_r_r (_ : ℕ) : ℕ := 28
def rhoT_r_r_r_l_r_r_l_r (i : ℕ) : ℕ := if i < 475 then rhoT_r_r_r_l_r_r_l_r_l i else rhoT_r_r_r_l_r_r_l_r_r i
def rhoT_r_r_r_l_r_r_l (i : ℕ) : ℕ := if i < 474 then rhoT_r_r_r_l_r_r_l_l i else rhoT_r_r_r_l_r_r_l_r i
def rhoT_r_r_r_l_r_r_r_l_l (_ : ℕ) : ℕ := 9
def rhoT_r_r_r_l_r_r_r_l_r (_ : ℕ) : ℕ := 8
def rhoT_r_r_r_l_r_r_r_l (i : ℕ) : ℕ := if i < 477 then rhoT_r_r_r_l_r_r_r_l_l i else rhoT_r_r_r_l_r_r_r_l_r i
def rhoT_r_r_r_l_r_r_r_r_l (_ : ℕ) : ℕ := 34
def rhoT_r_r_r_l_r_r_r_r_r (_ : ℕ) : ℕ := 25
def rhoT_r_r_r_l_r_r_r_r (i : ℕ) : ℕ := if i < 479 then rhoT_r_r_r_l_r_r_r_r_l i else rhoT_r_r_r_l_r_r_r_r_r i
def rhoT_r_r_r_l_r_r_r (i : ℕ) : ℕ := if i < 478 then rhoT_r_r_r_l_r_r_r_l i else rhoT_r_r_r_l_r_r_r_r i
def rhoT_r_r_r_l_r_r (i : ℕ) : ℕ := if i < 476 then rhoT_r_r_r_l_r_r_l i else rhoT_r_r_r_l_r_r_r i
def rhoT_r_r_r_l_r (i : ℕ) : ℕ := if i < 472 then rhoT_r_r_r_l_r_l i else rhoT_r_r_r_l_r_r i
def rhoT_r_r_r_l (i : ℕ) : ℕ := if i < 464 then rhoT_r_r_r_l_l i else rhoT_r_r_r_l_r i
def rhoT_r_r_r_r_l_l_l_l_l (_ : ℕ) : ℕ := 41
def rhoT_r_r_r_r_l_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_r_l_l_l_l (i : ℕ) : ℕ := if i < 481 then rhoT_r_r_r_r_l_l_l_l_l i else rhoT_r_r_r_r_l_l_l_l_r i
def rhoT_r_r_r_r_l_l_l_r_l (_ : ℕ) : ℕ := 38
def rhoT_r_r_r_r_l_l_l_r_r (_ : ℕ) : ℕ := 9
def rhoT_r_r_r_r_l_l_l_r (i : ℕ) : ℕ := if i < 483 then rhoT_r_r_r_r_l_l_l_r_l i else rhoT_r_r_r_r_l_l_l_r_r i
def rhoT_r_r_r_r_l_l_l (i : ℕ) : ℕ := if i < 482 then rhoT_r_r_r_r_l_l_l_l i else rhoT_r_r_r_r_l_l_l_r i
def rhoT_r_r_r_r_l_l_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_r_l_l_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_r_l_l_r_l (i : ℕ) : ℕ := if i < 485 then rhoT_r_r_r_r_l_l_r_l_l i else rhoT_r_r_r_r_l_l_r_l_r i
def rhoT_r_r_r_r_l_l_r_r_l (_ : ℕ) : ℕ := 37
def rhoT_r_r_r_r_l_l_r_r_r (_ : ℕ) : ℕ := 8
def rhoT_r_r_r_r_l_l_r_r (i : ℕ) : ℕ := if i < 487 then rhoT_r_r_r_r_l_l_r_r_l i else rhoT_r_r_r_r_l_l_r_r_r i
def rhoT_r_r_r_r_l_l_r (i : ℕ) : ℕ := if i < 486 then rhoT_r_r_r_r_l_l_r_l i else rhoT_r_r_r_r_l_l_r_r i
def rhoT_r_r_r_r_l_l (i : ℕ) : ℕ := if i < 484 then rhoT_r_r_r_r_l_l_l i else rhoT_r_r_r_r_l_l_r i
def rhoT_r_r_r_r_l_r_l_l_l (_ : ℕ) : ℕ := 42
def rhoT_r_r_r_r_l_r_l_l_r (_ : ℕ) : ℕ := 51
def rhoT_r_r_r_r_l_r_l_l (i : ℕ) : ℕ := if i < 489 then rhoT_r_r_r_r_l_r_l_l_l i else rhoT_r_r_r_r_l_r_l_l_r i
def rhoT_r_r_r_r_l_r_l_r_l (_ : ℕ) : ℕ := 43
def rhoT_r_r_r_r_l_r_l_r_r (_ : ℕ) : ℕ := 48
def rhoT_r_r_r_r_l_r_l_r (i : ℕ) : ℕ := if i < 491 then rhoT_r_r_r_r_l_r_l_r_l i else rhoT_r_r_r_r_l_r_l_r_r i
def rhoT_r_r_r_r_l_r_l (i : ℕ) : ℕ := if i < 490 then rhoT_r_r_r_r_l_r_l_l i else rhoT_r_r_r_r_l_r_l_r i
def rhoT_r_r_r_r_l_r_r_l_l (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_r_l_r_r_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_r_l_r_r_l (i : ℕ) : ℕ := if i < 493 then rhoT_r_r_r_r_l_r_r_l_l i else rhoT_r_r_r_r_l_r_r_l_r i
def rhoT_r_r_r_r_l_r_r_r_l (_ : ℕ) : ℕ := 46
def rhoT_r_r_r_r_l_r_r_r_r (_ : ℕ) : ℕ := 47
def rhoT_r_r_r_r_l_r_r_r (i : ℕ) : ℕ := if i < 495 then rhoT_r_r_r_r_l_r_r_r_l i else rhoT_r_r_r_r_l_r_r_r_r i
def rhoT_r_r_r_r_l_r_r (i : ℕ) : ℕ := if i < 494 then rhoT_r_r_r_r_l_r_r_l i else rhoT_r_r_r_r_l_r_r_r i
def rhoT_r_r_r_r_l_r (i : ℕ) : ℕ := if i < 492 then rhoT_r_r_r_r_l_r_l i else rhoT_r_r_r_r_l_r_r i
def rhoT_r_r_r_r_l (i : ℕ) : ℕ := if i < 488 then rhoT_r_r_r_r_l_l i else rhoT_r_r_r_r_l_r i
def rhoT_r_r_r_r_r_l_l_l_l (_ : ℕ) : ℕ := 40
def rhoT_r_r_r_r_r_l_l_l_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_r_r_l_l_l (i : ℕ) : ℕ := if i < 497 then rhoT_r_r_r_r_r_l_l_l_l i else rhoT_r_r_r_r_r_l_l_l_r i
def rhoT_r_r_r_r_r_l_l_r_l (_ : ℕ) : ℕ := 39
def rhoT_r_r_r_r_r_l_l_r_r (_ : ℕ) : ℕ := 1000
def rhoT_r_r_r_r_r_l_l_r (i : ℕ) : ℕ := if i < 499 then rhoT_r_r_r_r_r_l_l_r_l i else rhoT_r_r_r_r_r_l_l_r_r i
def rhoT_r_r_r_r_r_l_l (i : ℕ) : ℕ := if i < 498 then rhoT_r_r_r_r_r_l_l_l i else rhoT_r_r_r_r_r_l_l_r i
def rhoT_r_r_r_r_r_l_r_l_l (_ : ℕ) : ℕ := 9
def rhoT_r_r_r_r_r_l_r_l_r (_ : ℕ) : ℕ := 8
def rhoT_r_r_r_r_r_l_r_l (i : ℕ) : ℕ := if i < 501 then rhoT_r_r_r_r_r_l_r_l_l i else rhoT_r_r_r_r_r_l_r_l_r i
def rhoT_r_r_r_r_r_l_r_r_l (_ : ℕ) : ℕ := 36
def rhoT_r_r_r_r_r_l_r_r_r (_ : ℕ) : ℕ := 7
def rhoT_r_r_r_r_r_l_r_r (i : ℕ) : ℕ := if i < 503 then rhoT_r_r_r_r_r_l_r_r_l i else rhoT_r_r_r_r_r_l_r_r_r i
def rhoT_r_r_r_r_r_l_r (i : ℕ) : ℕ := if i < 502 then rhoT_r_r_r_r_r_l_r_l i else rhoT_r_r_r_r_r_l_r_r i
def rhoT_r_r_r_r_r_l (i : ℕ) : ℕ := if i < 500 then rhoT_r_r_r_r_r_l_l i else rhoT_r_r_r_r_r_l_r i
def rhoT_r_r_r_r_r_r_l_l_l (_ : ℕ) : ℕ := 41
def rhoT_r_r_r_r_r_r_l_l_r (_ : ℕ) : ℕ := 50
def rhoT_r_r_r_r_r_r_l_l (i : ℕ) : ℕ := if i < 505 then rhoT_r_r_r_r_r_r_l_l_l i else rhoT_r_r_r_r_r_r_l_l_r i
def rhoT_r_r_r_r_r_r_l_r_l (_ : ℕ) : ℕ := 44
def rhoT_r_r_r_r_r_r_l_r_r (_ : ℕ) : ℕ := 49
def rhoT_r_r_r_r_r_r_l_r (i : ℕ) : ℕ := if i < 507 then rhoT_r_r_r_r_r_r_l_r_l i else rhoT_r_r_r_r_r_r_l_r_r i
def rhoT_r_r_r_r_r_r_l (i : ℕ) : ℕ := if i < 506 then rhoT_r_r_r_r_r_r_l_l i else rhoT_r_r_r_r_r_r_l_r i
def rhoT_r_r_r_r_r_r_r_l_l (_ : ℕ) : ℕ := 10
def rhoT_r_r_r_r_r_r_r_l_r (_ : ℕ) : ℕ := 9
def rhoT_r_r_r_r_r_r_r_l (i : ℕ) : ℕ := if i < 509 then rhoT_r_r_r_r_r_r_r_l_l i else rhoT_r_r_r_r_r_r_r_l_r i
def rhoT_r_r_r_r_r_r_r_r_l (_ : ℕ) : ℕ := 45
def rhoT_r_r_r_r_r_r_r_r_r (_ : ℕ) : ℕ := 46
def rhoT_r_r_r_r_r_r_r_r (i : ℕ) : ℕ := if i < 511 then rhoT_r_r_r_r_r_r_r_r_l i else rhoT_r_r_r_r_r_r_r_r_r i
def rhoT_r_r_r_r_r_r_r (i : ℕ) : ℕ := if i < 510 then rhoT_r_r_r_r_r_r_r_l i else rhoT_r_r_r_r_r_r_r_r i
def rhoT_r_r_r_r_r_r (i : ℕ) : ℕ := if i < 508 then rhoT_r_r_r_r_r_r_l i else rhoT_r_r_r_r_r_r_r i
def rhoT_r_r_r_r_r (i : ℕ) : ℕ := if i < 504 then rhoT_r_r_r_r_r_l i else rhoT_r_r_r_r_r_r i
def rhoT_r_r_r_r (i : ℕ) : ℕ := if i < 496 then rhoT_r_r_r_r_l i else rhoT_r_r_r_r_r i
def rhoT_r_r_r (i : ℕ) : ℕ := if i < 480 then rhoT_r_r_r_l i else rhoT_r_r_r_r i
def rhoT_r_r (i : ℕ) : ℕ := if i < 448 then rhoT_r_r_l i else rhoT_r_r_r i
def rhoT_r (i : ℕ) : ℕ := if i < 384 then rhoT_r_l i else rhoT_r_r i
def rhoT (i : ℕ) : ℕ := if i < 256 then rhoT_l i else rhoT_r i
def rho (i : Fin 512) : ℕ := rhoT (i : ℕ)

theorem rho_init : rho (enc T.init) = 65 := by decide

theorem rho_goal : ∀ s : State (Fin 9), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

/-- The potential induction for the length. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 9)) (π : List (Action (Fin 9))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- A shortest plan, of length 65. -/
def plan : List (Action (Fin 9)) := [
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨0, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨7, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨2, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 65 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 65 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 65 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 65` on `9` variables.** -/
theorem T_minLen : minLen T = 65 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 9 := by decide

end EngCert9
end Strips11

#print axioms Strips11.EngCert9.T_minLen
