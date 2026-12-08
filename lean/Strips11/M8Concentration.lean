/-
  **THE GUARD-CONCENTRATION LEMMA — why the Hamiltonian branch dies**
  (swarm smw9u7ohw, member m8, direction 4: the `6n - 10` depth bound).

  Context.  A task has `minLen T = 2^n - 1` iff its transition digraph contains a *geodesic
  Hamiltonian path* (`HamCrit.exists_minLen_top_iff`), i.e. a bijective enumeration
  `s : Fin (2^n) → State (Fin n)` with `NoShortcut A s` for its action set `A`.  The exhaustive
  searches of HANDOFF addenda 282/287 decide that no such path exists for `5 ≤ n ≤ 6` (and, as a
  computation, `n ≤ 22`), and every *death* of that search happens at the mechanism isolated here.

  The mechanism, in the language of the transition digraph on `2^n` states.  Fix an effect literal
  `e = (v, c)`, i.e. the toggle "set `v` to `c`", and let `T = fullTaskOf A s` be the realising
  task.  A state `x` is

  * a **departure** for `e` if `step x a = x.set e` is the NEXT state of the enumeration for some
    action `a ∈ A` with `a.eff = e` and `x` does not already satisfy `e` (so the path really takes
    that toggle at `x`), and
  * a **jump** for `e` if `rank (x.set e) ≥ rank x + 2`, i.e. the toggle, were it enabled at `x`,
    would skip over at least one intermediate state and create a shortcut.

  `NoShortcut` forbids an enabled jump, so:

    `jump_blocked`        : every jump state is BLOCKED — it falsifies *every* precondition literal
                            of `e` (`BlockDict.Blocked T e x`);
    `departure_enabled`   : every departure state is ENABLED (`BlockDict.Enabled T e x`);
    `departure_jump_foreign` : therefore the precondition literal `a.pre` used at a departure has a
                            variable DIFFERENT from `e.var`, and every jump state disagrees with the
                            departure state there;
    `exists_foreign_preLit`  : the guard of a used direction always contains a literal on a
                            *foreign* variable;
    `jumps_agree_on_guard`   : all jump states agree on every guard variable — the jump set is
                            contained in the block subcube spanned by the guard;
    `single_crossing_impossible` : a dimension is never crossed exactly once when `n ≥ 3` — a second
                            state of the source side, differing from the crossing state in a third
                            coordinate, would be a blocked jump that agrees with the enabled
                            departure on the departure's own guard literal.

  This is the local half of the `6n - 10` computation: the search of addendum 287 keeps, for each
  `(v,c)`, exactly the set of literals falsified by all jumps found so far (`usable`), and a
  departure must satisfy one of them.  When the jump set becomes so spread out that no foreign
  literal survives the guard, the direction dies — at `n = 5` the deepest dead end (22 states) is
  pair `(4,1)` whose guard has shrunk to the empty set.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Strips11.HamCriterion
import Strips11.BlockDict

namespace Strips11
namespace M8Conc

open Strips11.Witness

variable {n : ℕ}

set_option linter.unusedVariables false

/-! ### §1  A jump state is blocked -/

/-- **A jump state is blocked.**  If the toggle `e` at `z` would land at a position at least two
ahead, no action with effect `e` can have its precondition satisfied at `z`: otherwise
`NoShortcut` puts the image at position `≤ rank z + 1`. -/
theorem jump_blocked (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : HamCrit.NoShortcut A s) {e : Lit (Fin n)}
    {z : State (Fin n)} (hjmp : HamCrit.rank s hb z + 2 ≤ HamCrit.rank s hb (z.set e)) :
    BlockDict.Blocked (HamCrit.fullTaskOf A s) e z := by
  intro l hl hsat
  obtain ⟨a, ha, heff, hpre⟩ := BlockDict.mem_preLit.1 hl
  have hmem : a ∈ (HamCrit.fullTaskOf A s).acts := ha
  have hge := hgeo (HamCrit.posn s hb z) a hmem (by
    rw [HamCrit.posn_spec s hb z, hpre]; exact hsat)
  obtain ⟨j, hj, hle⟩ := hge
  have hstep : step z a = z.set e := by simp [step, heff]
  have hj' : s j = z.set e := by rw [hj, HamCrit.posn_spec s hb z, hstep]
  have hz : HamCrit.rank s hb (z.set e) = (j : ℕ) := by
    rw [← hj', HamCrit.rank_s]
  have hz' : (j : ℕ) ≤ HamCrit.rank s hb z + 1 := hle
  omega

/-- The blocked form: every jump state falsifies every precondition literal of `e`. -/
theorem jump_falsifies (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : HamCrit.NoShortcut A s) {e : Lit (Fin n)}
    {z : State (Fin n)} (hjmp : HamCrit.rank s hb z + 2 ≤ HamCrit.rank s hb (z.set e))
    {l : Lit (Fin n)} (hl : l ∈ BlockDict.preLit (HamCrit.fullTaskOf A s) e) :
    ¬ z.Sat l :=
  jump_blocked A s hb hgeo hjmp l hl

/-! ### §2  A departure state is enabled -/

/-- **A departure state is enabled** for the toggle it uses. -/
theorem departure_enabled (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    {e : Lit (Fin n)} {i : Fin (2 ^ n)} {a : Action (Fin n)}
    (ha : a ∈ A) (heff : a.eff = e) (hpre : (s i).Sat a.pre) :
    BlockDict.Enabled (HamCrit.fullTaskOf A s) e (s i) := by
  refine ⟨a.pre, ?_, hpre⟩
  have hmem : a ∈ (HamCrit.fullTaskOf A s).acts := ha
  have h := BlockDict.preLit_mem_of_mem_acts (T := HamCrit.fullTaskOf A s) hmem
  rwa [heff] at h

/-! ### §3  A jump state does not satisfy its own effect literal -/

/-- A jump state does not already satisfy the effect literal, so the toggle really moves it. -/
theorem jump_not_sat (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) {e : Lit (Fin n)} {z : State (Fin n)}
    (hjmp : HamCrit.rank s hb z + 2 ≤ HamCrit.rank s hb (z.set e)) : ¬ z.Sat e := by
  intro h
  rw [State.set_eq_self h] at hjmp
  omega

/-! ### §4  The concentration lemma -/

/-- **THE CONCENTRATION LEMMA.**  Let `x` be a state at which the path really flips the variable of
`e` using the action `a` (`a.eff = e`, `a.pre` satisfied at `x`, `x` does not satisfy `e`), and let
`z` be any jump state for `e`.  Then `a.pre` is a *foreign* literal: its variable is not `e.var`, and
`z` disagrees with `x` there.  Equivalently: in a geodesic Hamiltonian path a toggle can never be
guarded by its own variable alone. -/
theorem departure_jump_foreign (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : HamCrit.NoShortcut A s) {e : Lit (Fin n)}
    {x z : State (Fin n)} {a : Action (Fin n)}
    (ha : a ∈ A) (heff : a.eff = e) (hpre : x.Sat a.pre) (hflip : ¬ x.Sat e)
    (hjmp : HamCrit.rank s hb z + 2 ≤ HamCrit.rank s hb (z.set e)) :
    a.pre.var ≠ e.var := by
  intro hsame
  have hmem : a ∈ (HamCrit.fullTaskOf A s).acts := ha
  have hguard : a.pre ∈ BlockDict.preLit (HamCrit.fullTaskOf A s) e := by
    have h := BlockDict.preLit_mem_of_mem_acts (T := HamCrit.fullTaskOf A s) hmem
    rwa [heff] at h
  have hz : ¬ z.Sat a.pre := jump_blocked A s hb hgeo hjmp a.pre hguard
  -- `x` and `z` both have value `!e.val` at the variable `e.var = a.pre.var`
  have hxne : x a.pre.var ≠ e.val := by
    rw [hsame]; exact hflip
  have hzne : z a.pre.var ≠ e.val := by
    rw [hsame]
    exact jump_not_sat A s hb hjmp
  have hxpre : x a.pre.var = a.pre.val := hpre
  have hval : a.pre.val ≠ e.val := by rw [← hxpre]; exact hxne
  have hzpre : z a.pre.var = a.pre.val := by
    cases hv : e.val <;> simp_all
  exact hz hzpre

/-- The guard of a used direction contains a **foreign** literal. -/
theorem exists_foreign_preLit (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : HamCrit.NoShortcut A s) {e : Lit (Fin n)}
    {x z : State (Fin n)} {a : Action (Fin n)}
    (ha : a ∈ A) (heff : a.eff = e) (hpre : x.Sat a.pre) (hflip : ¬ x.Sat e)
    (hjmp : HamCrit.rank s hb z + 2 ≤ HamCrit.rank s hb (z.set e)) :
    ∃ l ∈ BlockDict.preLit (HamCrit.fullTaskOf A s) e, l.var ≠ e.var := by
  have hmem : a ∈ (HamCrit.fullTaskOf A s).acts := ha
  have hguard : a.pre ∈ BlockDict.preLit (HamCrit.fullTaskOf A s) e := by
    have h := BlockDict.preLit_mem_of_mem_acts (T := HamCrit.fullTaskOf A s) hmem
    rwa [heff] at h
  exact ⟨a.pre, hguard, departure_jump_foreign A s hb hgeo ha heff hpre hflip hjmp⟩

/-- The same statement in pure state form: a departure state and a jump state always differ in some
variable other than `e.var`. -/
theorem departure_jump_differ (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : HamCrit.NoShortcut A s) {e : Lit (Fin n)}
    {x z : State (Fin n)} {a : Action (Fin n)}
    (ha : a ∈ A) (heff : a.eff = e) (hpre : x.Sat a.pre) (hflip : ¬ x.Sat e)
    (hjmp : HamCrit.rank s hb z + 2 ≤ HamCrit.rank s hb (z.set e)) :
    ∃ u : Fin n, u ≠ e.var ∧ x u ≠ z u := by
  have hf := departure_jump_foreign A s hb hgeo ha heff hpre hflip hjmp
  have hmem : a ∈ (HamCrit.fullTaskOf A s).acts := ha
  have hguard : a.pre ∈ BlockDict.preLit (HamCrit.fullTaskOf A s) e := by
    have h := BlockDict.preLit_mem_of_mem_acts (T := HamCrit.fullTaskOf A s) hmem
    rwa [heff] at h
  have hz : ¬ z.Sat a.pre := jump_blocked A s hb hgeo hjmp a.pre hguard
  refine ⟨a.pre.var, hf, ?_⟩
  intro heq
  apply hz
  show z a.pre.var = a.pre.val
  rw [← heq]
  exact hpre

/-! ### §5  All jumps agree on the guard: the jump set lies in the block subcube -/

/-- **The jump set is contained in the block subcube spanned by the guard.**  Any two jump states of
the same direction take the same value on every guard variable. -/
theorem jumps_agree_on_guard (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : HamCrit.NoShortcut A s) {e : Lit (Fin n)}
    {z z' : State (Fin n)}
    (hz : HamCrit.rank s hb z + 2 ≤ HamCrit.rank s hb (z.set e))
    (hz' : HamCrit.rank s hb z' + 2 ≤ HamCrit.rank s hb (z'.set e))
    {l : Lit (Fin n)} (hl : l ∈ BlockDict.preLit (HamCrit.fullTaskOf A s) e) :
    z l.var = z' l.var := by
  have h1 : ¬ z.Sat l := jump_blocked A s hb hgeo hz l hl
  have h2 : ¬ z'.Sat l := jump_blocked A s hb hgeo hz' l hl
  have h1' : z l.var ≠ l.val := h1
  have h2' : z' l.var ≠ l.val := h2
  cases hv : l.val <;> simp_all

/-! ### §6  The qualitative dichotomy -/

/-- **Dichotomy.**  If every precondition literal of the used direction `e` is on `e`'s own variable
(an "autonomous" guard), then the direction has *no jump state at all*: every state of the side from
which the toggle would leave is at a position at most one ahead, i.e. the toggle can only ever be
applied to a neighbouring state.  So a toggle that is really used and really has a shortcut available
must be guarded by another variable. -/
theorem no_jump_of_self_guard (A : Finset (Action (Fin n))) (s : Fin (2 ^ n) → State (Fin n))
    (hb : Function.Bijective s) (hgeo : HamCrit.NoShortcut A s) {e : Lit (Fin n)}
    {x : State (Fin n)} {a : Action (Fin n)}
    (ha : a ∈ A) (heff : a.eff = e) (hpre : x.Sat a.pre) (hflip : ¬ x.Sat e)
    (hself : ∀ l ∈ BlockDict.preLit (HamCrit.fullTaskOf A s) e, l.var = e.var) :
    ∀ z : State (Fin n), HamCrit.rank s hb (z.set e) ≤ HamCrit.rank s hb z + 1 := by
  intro z
  by_contra hcon
  have hcon' : HamCrit.rank s hb z + 2 ≤ HamCrit.rank s hb (z.set e) := by omega
  -- `z` is a jump, so a foreign literal exists, contradicting `hself`
  obtain ⟨l, hl, hlv⟩ := exists_foreign_preLit A s hb hgeo ha heff hpre hflip hcon'
  exact hlv (hself l hl)

/-! ### §7  A dimension is never crossed exactly once -/

/-- **A dimension is never crossed exactly once.**  Suppose in a geodesic Hamiltonian path every
state that does not satisfy the toggle `e` (`e = (v,c)`) precedes its image `x.set e` — i.e. the path
never comes back into the source side — and at most one such state departs, namely `x₀`.  Then
`n ≤ 2`: for `n ≥ 3` there is a third coordinate to move `x₀` along, which yields a second state of
the source side; it is not a departure, hence a jump, hence blocked at every guard literal — but it
agrees with `x₀` on the literal `x₀` satisfies, and that literal is enabled. -/
theorem single_crossing_impossible (A : Finset (Action (Fin n)))
    (s : Fin (2 ^ n) → State (Fin n)) (hb : Function.Bijective s)
    (hgeo : HamCrit.NoShortcut A s) {e : Lit (Fin n)} {x₀ : State (Fin n)} {l₀ : Lit (Fin n)}
    (hmono : ∀ x, ¬ x.Sat e → HamCrit.rank s hb x < HamCrit.rank s hb (x.set e))
    (huniq : ∀ x, ¬ x.Sat e → HamCrit.rank s hb (x.set e) ≤ HamCrit.rank s hb x + 1 → x = x₀)
    (hl₀ : l₀ ∈ BlockDict.preLit (HamCrit.fullTaskOf A s) e) (hx₀l₀ : x₀.Sat l₀)
    (hx₀ : ¬ x₀.Sat e) :
    n ≤ 2 := by
  by_contra hcon
  have hn : 3 ≤ n := by omega
  -- a coordinate different from both `e.var` and `l₀.var`
  have hex : ∃ w : Fin n, w ≠ e.var ∧ w ≠ l₀.var := by
    by_contra h2
    have hcover : ∀ w : Fin n, w = e.var ∨ w = l₀.var := by
      intro w
      by_contra h3
      exact h2 ⟨w, not_or.mp h3⟩
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ ({e.var, l₀.var} : Finset (Fin n)) := by
      intro w _
      rcases hcover w with h | h <;> simp [h]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have h2' : ({e.var, l₀.var} : Finset (Fin n)).card ≤ 2 := by
      have := Finset.card_insert_le e.var ({l₀.var} : Finset (Fin n))
      simpa using this
    omega
  obtain ⟨w, hw1, hw2⟩ := hex
  -- the second state of the source side
  set y : State (Fin n) := x₀.set ⟨w, !x₀ w⟩ with hydef
  have hyw : y w = !x₀ w := State.set_same x₀ ⟨w, !x₀ w⟩
  have hyeq : y e.var = x₀ e.var := by
    simp only [hydef]
    exact State.set_other x₀ ⟨w, !x₀ w⟩ (by simpa using hw1.symm)
  have hyeq₂ : y l₀.var = x₀ l₀.var := by
    simp only [hydef]
    exact State.set_other x₀ ⟨w, !x₀ w⟩ (by simpa using hw2.symm)
  have hynot : ¬ y.Sat e := by
    show y e.var ≠ e.val
    rw [hyeq]
    exact hx₀
  have hyne : y ≠ x₀ := by
    intro h
    have hh := congrFun h w
    rw [hyw] at hh
    cases hv : x₀ w <;> simp [hv] at hh
  -- `y` is not a departure, so it is a jump
  have hjmp : HamCrit.rank s hb y + 2 ≤ HamCrit.rank s hb (y.set e) := by
    have h1 := hmono y hynot
    have h2 := huniq y hynot
    by_contra hc
    exact hyne (h2 (by omega))
  -- jumps are blocked, but `y` agrees with `x₀` on `l₀`
  have hbl := jump_blocked A s hb hgeo hjmp l₀ hl₀
  apply hbl
  show y l₀.var = l₀.val
  rw [hyeq₂]
  exact hx₀l₀

end M8Conc
end Strips11

/-! ### Axiom audit (in the file, per the standing rule) -/

#print axioms Strips11.M8Conc.jump_blocked
#print axioms Strips11.M8Conc.jump_falsifies
#print axioms Strips11.M8Conc.departure_enabled
#print axioms Strips11.M8Conc.jump_not_sat
#print axioms Strips11.M8Conc.departure_jump_foreign
#print axioms Strips11.M8Conc.exists_foreign_preLit
#print axioms Strips11.M8Conc.departure_jump_differ
#print axioms Strips11.M8Conc.jumps_agree_on_guard
#print axioms Strips11.M8Conc.no_jump_of_self_guard
#print axioms Strips11.M8Conc.single_crossing_impossible
