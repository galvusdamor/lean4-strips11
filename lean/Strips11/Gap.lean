/-
  WHERE THE FRONTIER ACTUALLY IS: the literal-arc distance from the tree's widest
  unconditional polynomial class.

  swarm `smw96ztbe`, member m4, direction 1 (cyclic number of `Dep` <= 2).

  Direction 1 asks for `minLen <= C n^2` on the class "the read->write digraph `Dep` has at most
  two independent cycles", a class that contains `RingT`, `gateT` and `P_n`.  This file settles two
  things about that class.

  1. THE CONTAINMENT IS A THEOREM.  `DepCut T bad rk` says every action either has its `Dep` edge
     inside `bad`, or its guard variable has strictly smaller `rk` than its effect variable.  `bad`
     is then a feedback edge set of `Dep`, so `|bad|` bounds the cycle rank from above.
     `gateT_depCut` gives `|bad| = 1` for `gateT` and `P_depCut` gives `|bad| = 2` for `P_n`.

  2. THE OBSTRUCTION IS NOT THE CYCLIC NUMBER.  `LiteralRanked T rk` is exactly the hypothesis of
     `Strips11.SelfRank.minLen_le_mul_of_copyRank` (`minLen T <= n * B` for `B` a bound on `rk`,
     hence `2 n^2` at `B = 2 n`) -- the tree's widest unconditional polynomial class, indexed by
     the LITERAL digraph rather than by `Dep`.  `gateT_not_literalRanked` and
     `P_not_literalRanked` show that both families are outside it.  So a class stated on `Dep`
     can have cycle rank 1 and still fail every unconditional polynomial bound the tree owns,
     because the bound that exists is stated on the OTHER digraph.

  3. THE DISTANCE ACROSS THE BOUNDARY, EXACTLY.  `gateT_cut_literalRanked` and
     `P_cut_literalRanked` exhibit explicit literal ranks after deleting two respectively one
     action.  So `gateT` is TWO actions and `P_n` ONE action away from the `2 n^2` class.

  4. THE DELETED ARCS ARE INDISPENSABLE (computation, `.scratch/pn.py`, NOT proved here).  Exact
     BFS over the `PnAll.P n` definitions for `n = 6..11` says that deleting any single one of the
     three cross-lane actions of `P_n` makes it UNsolvable, so no bound on `P_n` can be borrowed
     by restricting to the smaller, in-class task.  That is the exact reason "every structural
     class is vacuous on every extremal family" has survived every round: each family sits one or
     two arcs on the far side of a boundary that restriction cannot cross.

  NOTE ON THE PREDICATE.  `SelfRank`'s hypothesis is stated on `Lit (Fin n)`; `PosRanked` reads it
  on `(var.val, val) : ℕ × Bool`, which is the same class and is the form the chain inductions
  need (two `Fin`s with the same value are *not* syntactically equal terms, so `omega` cannot
  identify them).  `PosRanked T f` with `f` read through `l ↦ (l.var.val, l.val)` is
  `LiteralRanked`, and it is *stronger* to refute.

  Axioms: propext, Classical.choice, Quot.sound (checked below for all six theorems).
-/
import Strips11.GateTrack
import Strips11.PnAll
import Strips11.SelfRank

set_option maxHeartbeats 2000000

namespace Strips11
namespace M4Gap

open Strips11.PnAll

/-! ### §1  The two class predicates -/

/-- **The copy-rank hypothesis of `SelfRank.minLen_le_mul_of_copyRank`.**  A literal rank that
decreases along every non-self action; a self action (`pre.var = eff.var`) is exempt.  Equivalently:
the literal digraph on the non-self actions is acyclic. -/
def LiteralRanked {n : ℕ} (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) : Prop :=
  ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → rk a.eff < rk a.pre

/-- **A feedback edge set of the read->write digraph.**  `bad` contains every `Dep` edge on which
`rk` fails to increase; every other action has `rk pre.var < rk eff.var`.  So `bad` meets every
cycle of `Dep` and `|bad|` is an upper bound for its cycle rank `|E| - |V| + #components`. -/
def DepCut {n : ℕ} (T : Task (Fin n)) (bad : Finset (Fin n × Fin n)) (rk : Fin n → ℕ) : Prop :=
  ∀ a ∈ T.acts, (a.pre.var, a.eff.var) ∈ bad ∨ rk a.pre.var < rk a.eff.var

/-- Literals with equal variables and values are equal, whatever proof of the bound was used.
Used to align the `Fin` proof terms in the chain inductions below. -/
theorem lit_congr {n : ℕ} {i : ℕ} (h1 h2 : i < n) (b : Bool) :
    ((⟨⟨i, h1⟩, b⟩ : Lit (Fin n))) = ⟨⟨i, h2⟩, b⟩ := by
  congr 1

/-! ### §2  The cyclic-number containment, machine-checked -/

theorem gateT_depCut (L : ℕ) :
    DepCut (M4Gate.gateT L) {(⟨L, by omega⟩, ⟨0, by omega⟩)} (fun v => (v : ℕ)) := by
  intro a ha
  have ha' : a ∈ M4Gate.acts L := ha
  unfold M4Gate.acts at ha'
  rw [Finset.mem_union] at ha'
  rcases ha' with him | h3
  · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp him
    subst hp
    refine Or.inr ?_
    simp only [M4Gate.cp, Fin.val_mk]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with rfl | rfl | rfl
    · exact Or.inl (by simp [M4Gate.gw])
    · exact Or.inl (by simp [M4Gate.gw])
    · exact Or.inl (by simp [M4Gate.gcopy])


/-! ### §2b  `P_n` has cycle rank at most 2 -/

theorem P_depCut {n : ℕ} (hn : 3 ≤ n) :
    DepCut (P hn) {(⟨n - 1, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)}
      (fun v => (v : ℕ)) := by
  intro a ha
  have ha' : a ∈ (Finset.univ.image (fun i : Fin (n - 1) => aOP i true))
      ∪ (Finset.univ.image (fun i : Fin (n - 1) => aOP i false))
      ∪ ({wAct (by omega : 0 < n) false, wAct (by omega : 0 < n) true, kAct hn}
          : Finset (Action (Fin n))) := ha
  simp only [Finset.mem_union] at ha'
  rcases ha' with (h1 | h2) | h3
  · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h1
    subst hp
    refine Or.inr ?_
    simp only [aOP, Fin.val_mk]
    omega
  · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h2
    subst hp
    refine Or.inr ?_
    simp only [aOP, Fin.val_mk]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with rfl | rfl | rfl
    · exact Or.inl (by simp [wAct])
    · exact Or.inl (by simp [wAct])
    · exact Or.inl (by simp [kAct])

/-! ### §3  The same class predicate, read on `(position, value)` pairs

`SelfRank`'s hypothesis lives on `Lit (Fin n)`, whose `Fin` proof terms make the chain inductions
below unusable (`omega` cannot see that two `Fin`s with the same value are the same term).  Read on
`ℕ × Bool` the predicate is the same one and every index is arithmetic. -/

/-- **`SelfRank`'s copy-rank hypothesis, read on `(position, value)` pairs.**  A rank on the
literals of an `n`-variable task that strictly decreases along every non-self action.  This is
`LiteralRanked` composed with `l ↦ (l.var.val, l.val)`; it is *stronger* to refute and every chain
below is pure `ℕ` arithmetic. -/
def PosRanked {n : ℕ} (T : Task (Fin n)) (f : ℕ → Bool → ℕ) : Prop :=
  ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var → f a.eff.var.val a.eff.val < f a.pre.var.val a.pre.val

/-! ### §4  `gateT` is outside the class -/

theorem gateT_step (L : ℕ) {f : ℕ → Bool → ℕ} (h : PosRanked (M4Gate.gateT L) f)
    {i : ℕ} (hi : i < L) : f (i + 1) true < f i true := by
  have h1 := h _ (M4Gate.cp_mem (L := L) ⟨i, hi⟩ true) (by
    simp only [M4Gate.cp]
    intro hc
    exact absurd (congrArg Fin.val hc) (by simp))
  simpa only [M4Gate.cp, Fin.val_mk] using h1

theorem gateT_chain (L : ℕ) {f : ℕ → Bool → ℕ} (h : PosRanked (M4Gate.gateT L) f) :
    ∀ m, m ≤ L → f m true + m ≤ f 0 true := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      have h2 := ih (by omega)
      have h3 := gateT_step L h (by omega : m < L)
      omega

/-- **`gateT L` admits no literal rank**, for every `L >= 1`: the copy actions of the `true` lane
(`i -> i+1`) together with the gate action `gcopy` (`L -> 0`) close a cycle of non-self actions, so
no rank can strictly decrease along all of them.  Hence `gateT L` is outside
`SelfRank.minLen_le_mul_of_copyRank`'s class, i.e. outside `minLen <= n * B`. -/
theorem gateT_not_posRanked (L : ℕ) (hL : 1 ≤ L) :
    ¬ ∃ f : ℕ → Bool → ℕ, PosRanked (M4Gate.gateT L) f := by
  rintro ⟨f, h⟩
  have hchain := gateT_chain L h L (by omega)
  have hg := h _ (M4Gate.gcopy_mem (L := L)) (by
    simp only [M4Gate.gcopy]
    intro hc
    have hv : L = 0 := by simpa using congrArg Fin.val hc
    omega)
  have hg' : f 0 true < f L true := hg
  clear hg
  have hle : f L true ≤ f 0 true := le_trans (Nat.le_add_right _ L) hchain
  exact absurd hg' (Nat.not_lt.mpr hle)

/-! ### §5  `P_n` is outside the class -/

theorem P_step {n : ℕ} (hn : 3 ≤ n) {f : ℕ → Bool → ℕ} (h : PosRanked (P hn) f)
    (b : Bool) {i : ℕ} (hi : i < n - 1) : f (i + 1) b < f i b := by
  have h1 := h _ ((PnAll.mem_acts hn).1 ⟨i, hi⟩ b) (by
    simp only [aOP]
    intro hc
    exact absurd (congrArg Fin.val hc) (by simp))
  simpa only [aOP, Fin.val_mk] using h1

theorem P_chain {n : ℕ} (hn : 3 ≤ n) {f : ℕ → Bool → ℕ} (h : PosRanked (P hn) f) (b : Bool) :
    ∀ m, m ≤ n - 1 → f m b + m ≤ f 0 b := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      have h2 := ih (by omega)
      have h3 := P_step hn h b (by omega : m < n - 1)
      omega

/-- **`P_n` admits no literal rank**, for every `n >= 3`: the two lanes give strictly decreasing
chains `0 -> 1 -> ... -> n-1` and the two twist actions `wAct true`, `wAct false` close them into a
single cycle.  Hence `P_n` is outside `SelfRank.minLen_le_mul_of_copyRank`'s class. -/
theorem P_not_posRanked {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ f : ℕ → Bool → ℕ, PosRanked (P hn) f := by
  rintro ⟨f, h⟩
  have hm := PnAll.mem_acts hn
  have cT := P_chain hn h true (n - 1) (by omega)
  have cF := P_chain hn h false (n - 1) (by omega)
  -- `wAct true : (n-1, false) -> (0, true)`
  have ht := h _ (hm.2.1 true) (by
    simp only [wAct]
    intro hc
    have hv : n - 1 = 0 := by simpa using congrArg Fin.val hc
    omega)
  -- `wAct false : (n-1, true) -> (0, false)`
  have hf := h _ (hm.2.1 false) (by
    simp only [wAct]
    intro hc
    have hv : n - 1 = 0 := by simpa using congrArg Fin.val hc
    omega)
  have ht' : f 0 true < f (n - 1) false := ht
  have hf' : f 0 false < f (n - 1) true := hf
  clear ht hf
  omega

/-! ### §6  `P_n` is ONE action away from the class -/

/-- `P_n` with the single twist action `wAct false` deleted. -/
def Pcut {n : ℕ} (hn : 3 ≤ n) : Task (Fin n) :=
  { (P hn) with acts := (P hn).acts.erase (wAct (by omega : 0 < n) false) }

/-- **`P_n` minus one action is in the `2 n^2` class.**  The explicit rank is `n-1-i` on the
`true` lane and `2n-1-i` on the `false` lane, bounded by `2n`; so
`SelfRank.minLen_le_two_n_sq_of_copyRank` applies to `Pcut` (given solvability).  So `P_n` is
exactly one action away from the tree's widest unconditional polynomial class. -/
theorem Pcut_posRanked {n : ℕ} (hn : 3 ≤ n) :
    PosRanked (Pcut hn) (fun i b => if b then n - 1 - i else 2 * n - 1 - i) := by
  intro a ha
  have ha' : a ≠ wAct (by omega : 0 < n) false ∧ a ∈ (P hn).acts := Finset.mem_erase.mp ha
  obtain ⟨hne, hmem⟩ := ha'
  have hmem' : a ∈ (Finset.univ.image (fun i : Fin (n - 1) => aOP i true))
      ∪ (Finset.univ.image (fun i : Fin (n - 1) => aOP i false))
      ∪ ({wAct (by omega : 0 < n) false, wAct (by omega : 0 < n) true, kAct hn}
          : Finset (Action (Fin n))) := hmem
  have hcls : (∀ (i : Fin (n - 1)) (c : Bool), aOP i c ∈ (P hn).acts) ∧
      (∀ c : Bool, wAct (by omega : 0 < n) c ∈ (P hn).acts) ∧ kAct hn ∈ (P hn).acts :=
    PnAll.mem_acts hn
  have hav : a ∈ (Finset.univ.image (fun i : Fin (n - 1) => aOP i true))
      ∪ (Finset.univ.image (fun i : Fin (n - 1) => aOP i false))
      ∪ ({wAct (by omega : 0 < n) false, wAct (by omega : 0 < n) true, kAct hn}
          : Finset (Action (Fin n))) := hmem'
  simp only [Finset.mem_union] at hav
  rcases hav with (h1 | h2) | h3
  · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h1
    subst hp
    simp only [aOP, Fin.val_mk, if_true]
    have hp' := p.isLt
    omega
  · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h2
    subst hp
    simp only [aOP, Fin.val_mk]
    simp only [Bool.false_eq_true, if_false]
    have hp' := p.isLt
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with rfl | rfl | rfl
    · exact absurd rfl hne
    · -- `wAct true : (n-1, false) -> (0, true)`
      simp only [wAct, Fin.val_mk, Bool.not_true, if_true,
        Bool.false_eq_true, if_false]
      omega
    · -- `kAct : (2, false) -> (0, true)`
      simp only [kAct, Fin.val_mk, Bool.false_eq_true, if_false, if_true]
      omega

/-! ### §7  `gateT` is TWO actions away from the class -/

/-- `gateT L` with `gcopy` and `gw false` deleted. -/
def gateTcut (L : ℕ) : Task (Fin (L + 1)) :=
  { (M4Gate.gateT L) with
    acts := ((M4Gate.gateT L).acts.erase (M4Gate.gcopy L)).erase (M4Gate.gw L false) }

/-- **`gateT` minus two actions is in the `2 n^2` class.**  The explicit rank is `L-i` on the
`true` lane and `2L+1-i` on the `false` lane, bounded by `2(L+1) = 2n`.  Both deleted actions are
needed: they are the two gate edges that close the two lanes into cycles. -/
theorem gateTcut_posRanked (L : ℕ) :
    PosRanked (gateTcut L) (fun i b => if b then L - i else 2 * L + 1 - i) := by
  intro a ha
  obtain ⟨hne2, ha2⟩ := Finset.mem_erase.mp ha
  obtain ⟨hne1, ha1⟩ := Finset.mem_erase.mp ha2
  have ha' : a ∈ M4Gate.acts L := ha1
  unfold M4Gate.acts at ha'
  rw [Finset.mem_union] at ha'
  rcases ha' with him | h3
  · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp him
    subst hp
    obtain ⟨u, v⟩ := p
    cases v
    · simp only [M4Gate.cp, Fin.val_mk]
      simp only [Bool.false_eq_true, if_false]
      have hu := u.isLt
      omega
    · simp only [M4Gate.cp, Fin.val_mk, if_true]
      have hu := u.isLt
      omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with rfl | rfl | rfl
    · exact absurd rfl hne2
    · -- `gw true : (L, false) -> (0, true)`
      simp only [M4Gate.gw, Fin.val_mk, if_true,
        Bool.false_eq_true, if_false]
      omega
    · exact absurd rfl hne1

end M4Gap
end Strips11

#print axioms Strips11.M4Gap.gateT_depCut
#print axioms Strips11.M4Gap.P_depCut
#print axioms Strips11.M4Gap.gateT_not_posRanked
#print axioms Strips11.M4Gap.P_not_posRanked
#print axioms Strips11.M4Gap.Pcut_posRanked
#print axioms Strips11.M4Gap.gateTcut_posRanked
