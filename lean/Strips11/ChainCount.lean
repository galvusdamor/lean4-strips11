/-
  **A CASCADE-FREE LOWER BOUND, AND THE COPY-CHAIN TECHNIQUE IS CAPPED AT `tri(n-1)`**
  (swarm smw59yv3o, member m6; addendum 175).

      pair_aux            :  x != y, every action writing y copies x  =>
                             for EVERY valid plan  dif(run s pi) x y + chg y <= chg x + dif s x y
      (chg counts steps that CHANGE v's value; `M7.cascade` needs a SHORTEST plan, this does not)
      chain_bound         :  on a copy chain,  L(L+1) <= 2*|pi|        -- for EVERY plan
      ringT_minLen_second :  2*minLen(RingT) = L(L+1) = n(n-1)/2     -- a SECOND, cascade-free proof
      chain_bound_cap     :  a chain in n variables has L <= n-1, so every chain bound obeys
                             L(L+1) <= n(n-1)  -- the technique is CAPPED at tri(n-1)
      no_chain_certifies_P8 :  in 8 variables chain bounds give <= 56, but minLen P_8 = 49 needs 98
      Weaken.T3_violates  :  ONE non-copy y-writer destroys the pair inequality (4-step plan,
                             chg y = 2 > chg x = 1), so change actions cannot be handled pair-by-pair

  CONSEQUENCE, and it is a route closure: a copy-vs-change split of the cascade argument cannot certify
  the exact law for the families that matter (`P_n`, the closed track).  `d1`'s lead direction is dead in
  its chain-based form.  Note `chain_bound` is a LOWER-bound tool, so its cap limits the certification of
  exact laws, not upper bounds.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  A SECOND, CASCADE-FREE PROOF OF THE EXACT RING LAW  `minLen (ringT L) = L(L+1)/2`,
  for EVERY solving plan,  AND THE CEILING OF EVERY CHAIN / CASCADE ARGUMENT.

  (swarm smw59yv3o, member m6, direction 7: "why RingT is tight".)

  THE INVARIANT.  For two variables `x ≠ y` such that every action writing `y` COPIES `x`
  (`a.pre.var = x` and `a.pre.val = a.eff.val`), let

      chg s π v   = the number of steps of `π` that CHANGE the value of `v`,
      dif s x y   = `1` when `s x ≠ s y`, `0` when they agree.

  Then for every plan valid from `s`  (`pair_aux`)

      dif (run s π) x y + chg s π y  ≤  chg s π x + dif s x y .

  One step: a step writing `y` can only CHANGE `y` when `x` and `y` differ (it copies `x`), and
  it makes them agree, so it pays 1 into both sides; a step writing `x` changes `x` by at most
  one and flips `dif`, also harmless; any other step changes nothing.  Hence, when the initial
  state agrees at `x, y` and the goal separates them  (`count_pair`),

      chg T.init π y + 1 ≤ chg T.init π x

  for EVERY solving plan `π`.  (`M7.cascade` proves the same shape with WRITE counts, but needs
  `π` to be a shortest plan -- its hypothesis every step is effective.)  Chaining this along a
  copy chain `v_0 ← v_1 ← ... ← v_L` gives `chg (v_i) π ≥ L - i`, so

      ∑_{i ≤ L} chg (v_i) π  ≥  L(L+1)/2 ,

  and since one step changes at most one variable and the `v_i` are distinct, `∑ chg ≤ |π|`.

      chain_bound        :  L(L+1) ≤ 2 * π.length   for EVERY solving plan of any task carrying
                           such a copy chain -- no shortestness, no effectiveness, no rank.
      minLen_chain_lower :  L(L+1)/2 ≤ minLen T     (hypothesis on goal literals)
      chain_one_class    :  chain + closing `D`-edge ⟹ all chain variables are mutually
                           `Dep`-reachable, i.e. the chain lies in ONE strongly connected
                           component of `D` (`ringT_one_class`: `ringT L` is one `D`-class).

  THE EXACT LAW, SECOND PROOF  (§5):  `ringT_lower_any` gives `L(L+1) ≤ 2 * π.length` for every
  solving plan of the closed copy ring, and `ringT_minLen_second` gives
  `2 * minLen (ringT L) = L*(L+1)`, i.e. `minLen = n(n-1)/2`: the same law as
  `M7Ring.ringT_minLen`, now without `M7.cascade`.

  THE CEILING  (§7):  a chain of `L+1` distinct variables inside `n` variables has `L ≤ n-1`, so
  the triangular bound it certifies never exceeds `n(n-1)/2`  (`chain_bound_cap`).  `ringT` with
  `L = n-1` ATTAINS the ceiling, so the technique cannot be improved by picking a better chain.
  Machine-checked exclusions of the families above the ceiling, using the tree's certified
  values:  any chain bound in 8 variables is at most `8*7 = 56`, while `minLen P_8 = 49` needs
  `98` (`no_chain_certifies_P8`) and the closed track at `n = 8` has `minLen = 44`, needing `88`
  (`no_chain_certifies_closedTrack8`).  So no chain/cascade invariant can certify those families:
  they need a different mechanism.  The structural reason is that the ladder of inequalities
  needs the goal to SEPARATE every consecutive chain pair, which the goal of `P_8` (it agrees at
  the pair `(2,3)`) and the closed track's custom initial state do not do.

  §8 adds the witness that ONE y-writer which does not copy `x` destroys the pair inequality, so
  the change actions of a single-class task cannot be handled pair-by-pair.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.

  Independent numerical check of the RingT values by my own BFS: `ringt.py`.
-/
import Strips11.ACap
import Strips11.RingT
import Strips11.Pn8
import Strips11.RingMax

namespace Strips11
namespace ChainCount

universe u
variable {V : Type u} [DecidableEq V]

/-! ### §1  The two counters -/

/-- The number of steps of `π` (run from `s`) that **change** the value of `v`. -/
def chg (s : State V) : List (Action V) → V → ℕ
  | [], _ => 0
  | a :: t, v => (if (step s a) v = s v then 0 else 1) + chg (step s a) t v

/-- The number of steps of `π` that **write** the variable `v`. -/
def wcv (v : V) : List (Action V) → ℕ
  | [] => 0
  | a :: t => (if a.eff.var = v then 1 else 0) + wcv v t

/-- `1` when `s` gives `x` and `y` different values, `0` when they agree. -/
def dif (s : State V) (x y : V) : ℕ := if s x = s y then 0 else 1

theorem dif_le_one (s : State V) (x y : V) : dif s x y ≤ 1 := by
  unfold dif; split <;> omega

theorem dif_of_eq (s : State V) {x y : V} (h : s x = s y) : dif s x y = 0 := by
  unfold dif; rw [if_pos h]

theorem dif_of_ne (s : State V) {x y : V} (h : s x ≠ s y) : dif s x y = 1 := by
  unfold dif; rw [if_neg h]

theorem chg_zero (s : State V) (v : V) : chg s [] v = 0 := rfl

theorem wcv_zero (v : V) : wcv (V := V) v [] = 0 := rfl

/-- A change is a write: the number of changes is at most the number of writes. -/
theorem chg_le_wcv (v : V) : ∀ (s : State V) (π : List (Action V)), chg s π v ≤ wcv v π
  | s, [] => Nat.zero_le _
  | s, a :: t => by
      have ih : chg (step s a) t v ≤ wcv v t := chg_le_wcv v (step s a) t
      have e1 : chg s (a :: t) v
          = (if (step s a) v = s v then 0 else 1) + chg (step s a) t v := rfl
      have e2 : wcv v (a :: t) = (if a.eff.var = v then 1 else 0) + wcv v t := rfl
      rw [e1, e2]
      by_cases ha : a.eff.var = v
      · have h1 : (if (step s a) v = s v then 0 else 1) ≤ 1 := by split <;> omega
        rw [if_pos ha]
        omega
      · have h2 : (step s a) v = s v :=
          State.set_other s a.eff (by intro h; exact ha h.symm)
        have h3 : (if (step s a) v = s v then 0 else 1) = 0 := by rw [h2]; simp
        rw [if_neg ha, h3]
        omega

/-- At most one variable of an injectively indexed family is the one an action writes. -/
theorem sum_indicator_le_one {L : ℕ} (c : Fin (L + 1) → V) (hinj : Function.Injective c) (p : V) :
    (∑ i : Fin (L + 1), (if p = c i then 1 else 0)) ≤ 1 := by
  classical
  by_cases hex : ∃ i : Fin (L + 1), p = c i
  · obtain ⟨i₀, hi₀⟩ := hex
    have hzero : ∀ b ∈ (Finset.univ : Finset (Fin (L + 1))).erase i₀,
        (if p = c b then 1 else 0) = 0 := by
      intro b hb
      rw [if_neg]
      intro hbc
      have hbi : b = i₀ := hinj (by rw [← hbc, hi₀])
      exact (Finset.ne_of_mem_erase hb) hbi
    have hsplit : (∑ i : Fin (L + 1), (if p = c i then 1 else 0))
        = (if p = c i₀ then 1 else 0)
          + ∑ b ∈ (Finset.univ : Finset (Fin (L + 1))).erase i₀,
              (if p = c b then 1 else 0) :=
      (Finset.add_sum_erase (Finset.univ : Finset (Fin (L + 1)))
        (fun i => (if p = c i then 1 else 0)) (Finset.mem_univ i₀)).symm
    rw [hsplit, Finset.sum_eq_zero hzero, hi₀, if_pos rfl]
    omega
  · have hzero : ∀ i : Fin (L + 1), (if p = c i then 1 else 0) = 0 := by
      intro i
      rw [if_neg]
      intro h
      exact hex ⟨i, h⟩
    rw [Finset.sum_eq_zero (fun i _ => hzero i)]
    omega

/-- The chain's variables are written at most once per step in total. -/
theorem sum_wcv_le_length {L : ℕ} (c : Fin (L + 1) → V) (hinj : Function.Injective c) :
    ∀ π : List (Action V), (∑ i : Fin (L + 1), wcv (c i) π) ≤ π.length
  | [] => by simp [wcv]
  | a :: t => by
      have ih : (∑ i : Fin (L + 1), wcv (c i) t) ≤ t.length := sum_wcv_le_length c hinj t
      have hsplit : (∑ i : Fin (L + 1), wcv (c i) (a :: t))
          = (∑ i : Fin (L + 1), (if a.eff.var = c i then 1 else 0))
            + ∑ i : Fin (L + 1), wcv (c i) t := by
        rw [Finset.sum_congr rfl
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin (L + 1)))) =>
            (show wcv (c i) (a :: t) = (if a.eff.var = c i then 1 else 0) + wcv (c i) t from rfl)),
          Finset.sum_add_distrib]
      rw [hsplit, List.length_cons]
      have h1 := sum_indicator_le_one c hinj a.eff.var
      omega

/-! ### §2  The one-step inequality -/

/-- **The one-step inequality.**  A step that writes `y` cannot change `y` unless `x` and `y`
differ, and it then makes them agree; a step that writes `x` changes `x` at most once.  So the
quantity `dif + (changes of y) - (changes of x)` never decreases. -/
theorem step_key {x y : V} (hxy : x ≠ y) {T : Task V}
    (hcopy : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.pre.val = a.eff.val)
    {a : Action V} (ha : a ∈ T.acts) {s : State V} (happ : s.Sat a.pre) :
    (if (step s a) y = s y then 0 else 1) + dif (step s a) x y
      ≤ (if (step s a) x = s x then 0 else 1) + dif s x y := by
  by_cases hy : a.eff.var = y
  · -- the step writes `y`: it copies `x`
    obtain ⟨hpre, hval⟩ := hcopy a ha hy
    have hsx : s x = a.eff.val := by
      have h := happ
      simp only [State.Sat] at h
      rw [hpre, hval] at h
      exact h
    have hxe : a.eff.var ≠ x := by rw [hy]; exact fun h => hxy h.symm
    have hx' : (step s a) x = s x := State.set_other s a.eff (by intro h; exact hxe h.symm)
    have hy' : (step s a) y = s x := by
      rw [← hy]
      exact Eq.trans (State.set_same s a.eff) hsx.symm
    have hcx : (if (step s a) x = s x then 0 else 1) = 0 := by rw [hx']; simp
    have hd' : dif (step s a) x y = 0 := by
      unfold dif; rw [hx', hy']; simp
    rw [hcx, hd']
    by_cases heq : s y = s x
    · have hchange : (step s a) y = s y := by rw [hy', heq]
      rw [if_pos hchange]
      have hd : dif s x y = 0 := dif_of_eq s heq.symm
      rw [hd]
    · have hchange : ¬ ((step s a) y = s y) := by rw [hy']; exact fun h => heq h.symm
      rw [if_neg hchange]
      have hd : dif s x y = 1 := dif_of_ne s (fun h => heq h.symm)
      rw [hd]
  · by_cases hx : a.eff.var = x
    · -- the step writes `x`, not `y`
      have hy' : (step s a) y = s y := State.set_other s a.eff (by intro h; exact hy h.symm)
      have hcy : (if (step s a) y = s y then 0 else 1) = 0 := by rw [hy']; simp
      rw [hcy]
      by_cases hcx : (step s a) x = s x
      · rw [if_pos hcx]
        have hd : dif (step s a) x y = dif s x y := by unfold dif; rw [hcx, hy']
        rw [hd]
      · rw [if_neg hcx]
        have hd1 : dif (step s a) x y ≤ 1 := dif_le_one _ _ _
        omega
    · -- the step writes neither `x` nor `y`
      have hx' : (step s a) x = s x := State.set_other s a.eff (by intro h; exact hx h.symm)
      have hy' : (step s a) y = s y := State.set_other s a.eff (by intro h; exact hy h.symm)
      have hcx : (if (step s a) x = s x then 0 else 1) = 0 := by rw [hx']; simp
      have hcy : (if (step s a) y = s y then 0 else 1) = 0 := by rw [hy']; simp
      have hd : dif (step s a) x y = dif s x y := by unfold dif; rw [hx', hy']
      rw [hcx, hcy, hd]

/-! ### §3  The pair invariant and the pair bound -/

/-- **The copy-pair invariant, by CHANGE counts.**  For every plan valid from `s`,

    `dif (run s π) x y + chg y ≤ chg x + dif s x y`

whenever every action writing `y` copies `x`.  No shortestness, no effectiveness. -/
theorem pair_aux {x y : V} (hxy : x ≠ y) {T : Task V}
    (hcopy : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.pre.val = a.eff.val) :
    ∀ (s : State V) (π : List (Action V)), T.Valid s π →
      dif (run s π) x y + chg s π y ≤ chg s π x + dif s x y
  | s, [], _ => by
      have h : run s ([] : List (Action V)) = s := rfl
      rw [h, chg_zero, chg_zero]
      omega
  | s, a :: t, hv => by
      have ha : a ∈ T.acts := hv.1
      have happ : s.Sat a.pre := hv.2.1
      have htail : T.Valid (step s a) t := hv.2.2
      have ih := pair_aux hxy hcopy (step s a) t htail
      have hk := step_key hxy hcopy ha happ
      have hrun : run s (a :: t) = run (step s a) t := rfl
      have e1 : chg s (a :: t) y
          = (if (step s a) y = s y then 0 else 1) + chg (step s a) t y := rfl
      have e2 : chg s (a :: t) x
          = (if (step s a) x = s x then 0 else 1) + chg (step s a) t x := rfl
      rw [hrun, e1, e2]
      omega

/-- **The pair bound.**  If the initial state agrees at `x, y`, the goal separates them and every
action writing `y` copies `x`, then EVERY solving plan changes `y` at most `changes of x - 1`
times. -/
theorem count_pair {x y : V} (hxy : x ≠ y) {T : Task V}
    (hcopy : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.pre.val = a.eff.val)
    (hinit : T.init x = T.init y)
    {π : List (Action V)} (hπ : T.Solves π)
    (hgoal : (run T.init π) x ≠ (run T.init π) y) :
    chg T.init π y + 1 ≤ chg T.init π x := by
  have h := pair_aux hxy hcopy T.init π hπ.1
  have h1 : dif T.init x y = 0 := dif_of_eq _ hinit
  have h2 : dif (run T.init π) x y = 1 := dif_of_ne _ hgoal
  rw [h1, h2] at h
  omega

/-! ### §4  The chain bound -/

/-- **The copy-chain lower bound.**  Let `c 0, c 1, ..., c L` be distinct variables such that
every action writing `c (i+1)` copies `c i`, the initial state agrees along the chain, and the
final state (of a solving plan `π`) separates every consecutive pair.  Then EVERY solving plan
has length at least `L(L+1)/2`.

Nothing here needs `π` to be shortest: the bound holds for all plans. -/
theorem chain_bound {L : ℕ} {T : Task V} (c : Fin (L + 1) → V) (hinj : Function.Injective c)
    (hcopy : ∀ (i : Fin L) (a : Action V), a ∈ T.acts → a.eff.var = c i.succ →
      a.pre.var = c i.castSucc ∧ a.pre.val = a.eff.val)
    (hinit : ∀ i : Fin L, T.init (c i.castSucc) = T.init (c i.succ))
    {π : List (Action V)} (hπ : T.Solves π)
    (hgoal : ∀ i : Fin L, (run T.init π) (c i.castSucc) ≠ (run T.init π) (c i.succ)) :
    L * (L + 1) ≤ 2 * π.length := by
  -- one copy edge: one more change of the predecessor than of the successor
  have hstep : ∀ i : Fin L, chg T.init π (c i.succ) + 1 ≤ chg T.init π (c i.castSucc) := by
    intro i
    exact count_pair (x := c i.castSucc) (y := c i.succ)
      (fun h => hgoal i (by rw [h])) (hcopy i) (hinit i) hπ (hgoal i)
  -- telescoping: `chg (c i) ≥ L - i`
  have hmain : ∀ (k : ℕ) (i : Fin (L + 1)), i.val + k ≤ L → k ≤ chg T.init π (c i) := by
    intro k
    induction k with
    | zero => intro i _; omega
    | succ k ih =>
        intro i hi
        have hil : i.val < L := by omega
        have hstep' := hstep ⟨i.val, hil⟩
        have hsucc_val : (Fin.succ ⟨i.val, hil⟩ : Fin (L + 1)).val = i.val + 1 := rfl
        have hcast : (Fin.castSucc ⟨i.val, hil⟩ : Fin (L + 1)) = i := Fin.ext rfl
        rw [hcast] at hstep'
        have hprev := ih (Fin.succ ⟨i.val, hil⟩) (by rw [hsucc_val]; omega)
        omega
  have hge : ∀ i : Fin (L + 1), L - i.val ≤ chg T.init π (c i) := by
    intro i
    exact hmain (L - i.val) i (by omega)
  have hsum1 : (∑ i : Fin (L + 1), (L - i.val)) ≤ ∑ i : Fin (L + 1), chg T.init π (c i) :=
    Finset.sum_le_sum (fun i _ => hge i)
  have hsum2 : (∑ i : Fin (L + 1), chg T.init π (c i)) ≤ π.length :=
    calc (∑ i : Fin (L + 1), chg T.init π (c i))
        ≤ ∑ i : Fin (L + 1), wcv (c i) π :=
          Finset.sum_le_sum (fun i _ => chg_le_wcv (c i) T.init π)
      _ ≤ π.length := sum_wcv_le_length c hinj π
  have harith : 2 * (∑ i : Fin (L + 1), (L - i.val)) = L * (L + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => L - i) (L + 1)]
    exact M7Ring.two_mul_sum_sub L
  omega

/-! ### §5  The closed copy ring: the exact law, cascade-free -/

/-- The copy chain of `ringT L`: variable `i` is written only by copying variable `i-1`. -/
theorem ringT_copy_chain (L : ℕ) (i : Fin L) (a : Action (Fin (L + 1)))
    (ha : a ∈ (M7Ring.ringT L).acts) (heff : a.eff.var = i.succ) :
    a.pre.var = i.castSucc ∧ a.pre.val = a.eff.val := by
  have h := M7Ring.copy_of_mem L ha (m := i.val + 1) (by omega) (by omega) heff
  refine ⟨?_, ?_⟩
  · rw [h]
    exact Fin.ext (by simp)
  · rw [h]

/-- **The exact law, from the change-count bound, for EVERY solving plan** of the closed copy
ring: `L(L+1) ≤ 2 |π|`.  (`RingT.ringT_lower` obtains the same inequality only for a SHORTEST
plan, and through the copy-pair cascade.) -/
theorem ringT_lower_any (L : ℕ) {π : List (Action (Fin (L + 1)))}
    (hπ : (M7Ring.ringT L).Solves π) : L * (L + 1) ≤ 2 * π.length := by
  have hgoal : ∀ i : Fin L, (run (M7Ring.ringT L).init π) (Fin.castSucc i)
      ≠ (run (M7Ring.ringT L).init π) (Fin.succ i) := by
    intro i
    have h1 : (run (M7Ring.ringT L).init π) (Fin.castSucc i)
        = M7Ring.tgt L (Fin.castSucc i) :=
      hπ.2 _ (M7Ring.mem_goal_iff L _ _ |>.mpr rfl)
    have h2 : (run (M7Ring.ringT L).init π) (Fin.succ i)
        = M7Ring.tgt L (Fin.succ i) :=
      hπ.2 _ (M7Ring.mem_goal_iff L _ _ |>.mpr rfl)
    rw [h1, h2]
    have e1 : M7Ring.tgt L (Fin.castSucc i) = M7Ring.alt (L - i.val) := rfl
    have e2 : M7Ring.tgt L (Fin.succ i) = M7Ring.alt (L - (i.val + 1)) := rfl
    rw [e1, e2]
    have hk : L - (i.val + 1) = L - i.val - 1 := by omega
    rw [hk]
    have hk2 : L - i.val = (L - i.val - 1) + 1 := by omega
    rw [hk2]
    exact M7Ring.alt_ne _
  refine chain_bound (T := M7Ring.ringT L) (c := fun i => i) Function.injective_id ?_ ?_ hπ hgoal
  · intro i a ha heff
    exact ringT_copy_chain L i a ha heff
  · intro i
    rfl

/-- **The exact law, second proof.**  `2 * minLen (ringT L) = L(L+1)`, i.e.
`minLen = n(n-1)/2` with `n = L+1`; the lower half now comes from the change-count argument
(`ringT_lower_any`), the upper half is the explicit wave plan of `M7Ring`.  Neither half uses
`M7.cascade`. -/
theorem ringT_minLen_second (L : ℕ) : 2 * Witness.minLen (M7Ring.ringT L) = L * (L + 1) := by
  refine le_antisymm (M7Ring.ringT_upper L) ?_
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec (T := M7Ring.ringT L) ⟨_, M7Ring.ringT_solves L⟩
  have h := ringT_lower_any L hπ
  omega

/-- The lower half alone, in `minLen` form. -/
theorem ringT_lower_second (L : ℕ) : L * (L + 1) ≤ 2 * Witness.minLen (M7Ring.ringT L) := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec (T := M7Ring.ringT L) ⟨_, M7Ring.ringT_solves L⟩
  have h := ringT_lower_any L hπ
  omega


/-! ### §6  The chain theorem at the level of `minLen`, and inside one `D`-class -/

/-- **Copy chains force triangular length.**  If a task on `n` variables carries `L+1` distinct
variables `c 0, ..., c L` such that (i) every action writing `c (i+1)` COPIES `c i`, (ii) the
initial state agrees along the chain, and (iii) the goal separates every consecutive pair, then

    L(L+1)/2 ≤ minLen T .

This is the lower-bound mirror image of the acyclic cap `minLen ≤ tri(|effVars|)`:
a copy chain of `L` edges forces a triangular plan length however the rest of the task looks.
Sharp at `ringT`.  Axioms: propext, Classical.choice, Quot.sound. -/
theorem minLen_chain_lower {n L : ℕ} {T : Task (Fin n)} (c : Fin (L + 1) → Fin n)
    (hinj : Function.Injective c)
    (hcopy : ∀ (i : Fin L) (a : Action (Fin n)), a ∈ T.acts → a.eff.var = c i.succ →
      a.pre.var = c i.castSucc ∧ a.pre.val = a.eff.val)
    (hinit : ∀ i : Fin L, T.init (c i.castSucc) = T.init (c i.succ))
    (hgoal : ∀ i : Fin L, ∃ b : Bool,
      (⟨c i.castSucc, b⟩ : Lit (Fin n)) ∈ T.goal ∧ (⟨c i.succ, !b⟩ : Lit (Fin n)) ∈ T.goal)
    (hsol : T.Solvable) :
    L * (L + 1) ≤ 2 * Witness.minLen T := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
  have hsep : ∀ i : Fin L, (run T.init π) (c i.castSucc) ≠ (run T.init π) (c i.succ) := by
    intro i
    obtain ⟨b, hb1, hb2⟩ := hgoal i
    have e1 : (run T.init π) (c i.castSucc) = b := hπ.2 _ hb1
    have e2 : (run T.init π) (c i.succ) = !b := hπ.2 _ hb2
    rw [e1, e2]
    cases b <;> simp
  have h := chain_bound (T := T) c hinj hcopy hinit hπ hsep
  omega

/-- **The chain lives in one strongly connected component of `D`.**  If consecutive chain
variables are joined by dependency edges (`c i → c (i+1)`: some action reads `c i` and writes
`c (i+1)`) and there is a closing edge `c L → c 0`, then every chain variable reaches every
other one in the read→write digraph: the whole chain is a single `D`-SCC, so `minLen_chain_lower`
bounds one maximal intra-class run of a justification chain. -/
theorem chain_one_class {n L : ℕ} {T : Task (Fin n)} (c : Fin (L + 1) → Fin n)
    (hdep : ∀ i : Fin L, ACap.Dep T (c i.castSucc) (c i.succ))
    (hclose : ACap.Dep T (c ⟨L, by omega⟩) (c ⟨0, by omega⟩)) :
    ∀ i j : Fin (L + 1), ACap.DepReach T (c i) (c j) := by
  -- align the `Fin` wrappers with plain numerals (always rewrite WHOLE `Fin` values)
  have ecs : ∀ (m : ℕ) (hm : m < L),
      (Fin.castSucc (⟨m, hm⟩ : Fin L) : Fin (L + 1)) = ⟨m, by omega⟩ :=
    fun m hm => Fin.ext rfl
  have esu : ∀ (m : ℕ) (hm : m < L),
      (Fin.succ (⟨m, hm⟩ : Fin L) : Fin (L + 1)) = ⟨m + 1, by omega⟩ :=
    fun m hm => Fin.ext rfl
  -- reachability along the chain from `a` to `b`, for `a ≤ b`
  have key : ∀ (a b : ℕ) (ha : a ≤ L) (hb : b ≤ L), a ≤ b →
      ACap.DepReach T (c ⟨a, by omega⟩) (c ⟨b, by omega⟩) := by
    intro a b ha hb hab
    have hk : ∃ k, b = a + k := ⟨b - a, by omega⟩
    obtain ⟨k, rfl⟩ := hk
    induction k with
    | zero =>
        have e : (⟨a + 0, by omega⟩ : Fin (L + 1)) = ⟨a, by omega⟩ := rfl
        rw [e]
        exact ACap.depReach_refl T _
    | succ k ih =>
        have hstep : ACap.DepReach T (c ⟨a + k, by omega⟩) (c ⟨a + k + 1, by omega⟩) := by
          have h := hdep ⟨a + k, by omega⟩
          rw [ecs (a + k) (by omega), esu (a + k) (by omega)] at h
          exact ACap.dep_single h
        have hprev : ACap.DepReach T (c ⟨a, by omega⟩) (c ⟨a + k, by omega⟩) :=
          ih (by omega) (by omega)
        have hcomb := ACap.depReach_trans hprev hstep
        have e : (⟨a + (k + 1), by omega⟩ : Fin (L + 1)) = ⟨a + k + 1, by omega⟩ := rfl
        rw [e]
        exact hcomb
  intro i j
  have h0j : ACap.DepReach T (c ⟨0, by omega⟩) (c j) := by
    have h := key 0 j.val (by omega) (by omega) (by omega)
    have ej : (⟨j.val, by omega⟩ : Fin (L + 1)) = j := Fin.ext rfl
    rw [ej] at h
    exact h
  have hi0 : ACap.DepReach T (c i) (c ⟨0, by omega⟩) := by
    have h1 : ACap.DepReach T (c i) (c ⟨L, by omega⟩) := by
      have h := key i.val L (by omega) (by omega) (by omega)
      have ei : (⟨i.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext rfl
      rw [ei] at h
      exact h
    exact ACap.depReach_trans h1 (ACap.dep_single hclose)
  exact ACap.depReach_trans hi0 h0j

/-! ### §7  The ceiling of every chain / cascade argument, and where it stops -/

/-- A chain of `L+1` distinct variables inside `n` variables has at most `n-1` edges. -/
theorem chain_edges_le {n L : ℕ} (c : Fin (L + 1) → Fin n) (hinj : Function.Injective c) :
    L + 1 ≤ n := by
  have h := Fintype.card_le_of_injective c hinj
  simpa using h

/-- Arithmetic core of the ceiling: `L + 1 ≤ n` implies `L(L+1) ≤ n(n-1)`. -/
theorem cap_arith {n L : ℕ} (h : L + 1 ≤ n) : L * (L + 1) ≤ n * (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = L + 1 + k := ⟨n - (L + 1), by omega⟩
  have e : L + 1 + k - 1 = L + k := by omega
  rw [e]
  nlinarith [Nat.zero_le k, Nat.zero_le L]

/-- **THE CEILING OF CHAIN ARGUMENTS.**  Whatever copy chain a task on `n` variables carries,
the triangular bound it certifies, `L(L+1)/2`, never exceeds `n(n-1)/2` -- the acyclic cap
itself.  So no chain/cascade invariant, however cleverly the chain is chosen, can certify a
lower bound above `tri(n-1)`; and `ringT` (with `L = n-1`) ATTAINS the ceiling, so it cannot be
improved by choosing a better chain. -/
theorem chain_bound_cap {n L : ℕ} (c : Fin (L + 1) → Fin n) (hinj : Function.Injective c) :
    L * (L + 1) ≤ n * (n - 1) :=
  cap_arith (chain_edges_le c hinj)

/-- Consequently every conclusion of `minLen_chain_lower` in `n` variables is at most
`n(n-1)/2`:  the chain technique is capped by the acyclic value. -/
theorem chain_method_ceiling {n L : ℕ} (c : Fin (L + 1) → Fin n)
    (hinj : Function.Injective c) :
    L * (L + 1) ≤ n * (n - 1) :=
  chain_bound_cap c hinj

/-- **No chain certifies `P_8`.**  In `n = 8` variables every chain bound is at most
`8 * 7 = 56 = 2 * 28`, while `minLen P_8 = 49` needs `2 * 49 = 98`.  So the cascade/chain
technique — and every copy-chain generalisation of it — is permanently out of reach of the
published quadratic family, at the very instance where the acyclic cap is exceeded. -/
theorem no_chain_certifies_P8 {L : ℕ} (c : Fin (L + 1) → Fin 8)
    (hinj : Function.Injective c) :
    L * (L + 1) < 2 * Witness.minLen Strips11.Pn8.P8 := by
  have h := chain_bound_cap c hinj
  have h2 : Witness.minLen Strips11.Pn8.P8 = 49 := Strips11.Pn8.P8_minLen
  rw [h2]
  calc L * (L + 1) ≤ 8 * (8 - 1) := h
    _ < 2 * 49 := by norm_num

/-- **No chain certifies the closed track at `n = 8`** (`minLen = 44 > 28`). -/
theorem no_chain_certifies_closedTrack8 {L : ℕ} (c : Fin (L + 1) → Fin 8)
    (hinj : Function.Injective c) :
    L * (L + 1) < 2 * Witness.minLen Strips11.M8Ring.N8.T := by
  have h := chain_bound_cap c hinj
  have h2 : Witness.minLen Strips11.M8Ring.N8.T = 44 := Strips11.M8Ring.N8.T_minLen
  rw [h2]
  calc L * (L + 1) ≤ 8 * (8 - 1) := h
    _ < 2 * 44 := by norm_num


/-- The goal-literal hypothesis of `minLen_chain_lower` fires on `ringT`: consecutive variables
carry opposite goal values (the goal alternates along the chain). -/
theorem ringT_goal_alternates (L : ℕ) (i : Fin L) :
    ∃ b : Bool, (⟨Fin.castSucc i, b⟩ : Lit (Fin (L + 1))) ∈ (M7Ring.ringT L).goal ∧
      (⟨Fin.succ i, !b⟩ : Lit (Fin (L + 1))) ∈ (M7Ring.ringT L).goal := by
  refine ⟨M7Ring.tgt L (Fin.castSucc i), M7Ring.mem_goal_iff L _ _ |>.mpr rfl, ?_⟩
  refine M7Ring.mem_goal_iff L _ _ |>.mpr ?_
  have e1 : M7Ring.tgt L (Fin.castSucc i) = M7Ring.alt (L - i.val) := rfl
  have e2 : M7Ring.tgt L (Fin.succ i) = M7Ring.alt (L - i.val - 1) := by
    have hv : (Fin.succ i).val = i.val + 1 := rfl
    show M7Ring.alt (L - (Fin.succ i).val) = M7Ring.alt (L - i.val - 1)
    rw [hv]
    congr 1
  rw [e2, e1]
  have h2 : M7Ring.alt (L - i.val - 1) = !M7Ring.alt (L - i.val) := by
    have h := M7Ring.alt_succ (L - i.val - 1)
    have hk : L - i.val = (L - i.val - 1) + 1 := by omega
    rw [← hk] at h
    rw [h]
    simp
  exact h2

/-- **The general `minLen` theorem fires on the closed copy ring.**  The exact lower half of
`ringT L` from the goal-literal form of the chain theorem (not from `M7.cascade`). -/
theorem ringT_lower_third (L : ℕ) : L * (L + 1) ≤ 2 * Witness.minLen (M7Ring.ringT L) :=
  minLen_chain_lower (T := M7Ring.ringT L) (c := fun i => i) Function.injective_id
    (fun i a ha heff => ringT_copy_chain L i a ha heff)
    (fun i => rfl) (ringT_goal_alternates L) ⟨_, M7Ring.ringT_solves L⟩

/-- **The chain of `ringT` is inside ONE `D`-class**: every pair of its variables is mutually
reachable in the read→write digraph (`Dep T u v` = some action reads `u` and writes `v`). -/
theorem ringT_one_class (L : ℕ) (i j : Fin (L + 1)) :
    ACap.DepReach (M7Ring.ringT L) i j := by
  refine chain_one_class (T := M7Ring.ringT L) (c := fun i => i) ?_ ?_ i j
  · -- consecutive dependency edges: the action writing `i+1` reads `i`
    intro i
    refine ⟨M7Ring.writeFrom L true i.succ, M7Ring.writeFrom_mem L true _, ?_, ?_⟩
    · rw [M7Ring.writeFrom_pos L (by simp)]
      exact Fin.ext (by simp)
    · rw [M7Ring.writeFrom_pos L (by simp)]
  · -- the closing edge: the gate reads the last variable and writes `0`
    have hg : M7Ring.writeFrom L true (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) = M7Ring.gateOne L := by
      rw [M7Ring.writeFrom_zero L rfl]
      rfl
    refine ⟨M7Ring.gateOne L, ?_, ?_, ?_⟩
    · rw [← hg]
      exact M7Ring.writeFrom_mem L true _
    · rfl
    · rfl


/-! ### §8  The copy hypothesis is not weakenable: ONE change action destroys the pair invariant

  `T3`: `init = 000`, goal `x = 1, y = 0, z = 1`, five actions `a₁..a₅`; `a₂` and `a₃` are the only
  y-writers that copy `x`, and `a₅` (`y = true → y := false`) is the ONE y-writer that does not.
  The plan `a₁ a₂ a₄ a₅` solves the task (machine-checked) and changes `y` twice and `x` once, so
  `chg y + 1 ≤ chg x` FAILS: the pair invariant of §1-§3 cannot be weakened to "all y-writers but
  one copy `x`".  My own BFS says the plan is the unique shortest one (`minLen T3 = 4`, computed,
  not machine-checked here), so the failure is not an artefact of a long plan; on a shortest plan
  every step is effective, so it is equally a failure of the WRITE-count inequality
  `wc y + 1 ≤ wc x`.  -/

namespace Weaken

/-- The variables `x, y, z` of the witness task. -/
def x3 : Fin 3 := ⟨0, by decide⟩
def y3 : Fin 3 := ⟨1, by decide⟩
def z3 : Fin 3 := ⟨2, by decide⟩

/-- The actions.  `a₂`, `a₃` write `y` by COPYING `x`; `a₅` is the one y-writer that does not
(it is the self-write `y = true → y := false`). -/
def a1 : Action (Fin 3) := ⟨⟨y3, false⟩, ⟨x3, true⟩⟩
def a2 : Action (Fin 3) := ⟨⟨x3, true⟩, ⟨y3, true⟩⟩
def a3 : Action (Fin 3) := ⟨⟨x3, false⟩, ⟨y3, false⟩⟩
def a4 : Action (Fin 3) := ⟨⟨y3, true⟩, ⟨z3, true⟩⟩
def a5 : Action (Fin 3) := ⟨⟨y3, true⟩, ⟨y3, false⟩⟩

def acts3 : Finset (Action (Fin 3)) := {a1, a2, a3, a4, a5}

/-- `init = 000`, goal `x = 1, y = 0, z = 1`. -/
def T3 : Task (Fin 3) :=
  { init := fun _ => false
    goal := {(⟨x3, true⟩ : Lit (Fin 3)), (⟨y3, false⟩ : Lit (Fin 3)), (⟨z3, true⟩ : Lit (Fin 3))}
    acts := acts3 }

/-- The witness plan `a₁, a₂, a₄, a₅`. -/
def pi3 : List (Action (Fin 3)) := [a1, a2, a4, a5]

theorem T3_init_agrees : T3.init x3 = T3.init y3 := rfl

theorem T3_valid : T3.Valid T3.init pi3 := by decide

theorem T3_solves : T3.Solves pi3 := by decide

/-- **The pair bound FAILS** although all y-writers but one copy `x`: `y` changes twice while `x`
changes once, so `chg y + 1 ≤ chg x` is false. -/
theorem T3_violates : ¬ (chg T3.init pi3 y3 + 1 ≤ chg T3.init pi3 x3) := by decide

/-- The single offending action is a y-writer that does not copy `x`. -/
theorem a5_not_copy : a5 ∈ T3.acts ∧ a5.eff.var = y3 ∧ ¬ (a5.pre.var = x3 ∧ a5.pre.val = a5.eff.val) := by
  refine ⟨?_, rfl, ?_⟩
  · decide
  · decide

end Weaken

end ChainCount
end Strips11

#print axioms Strips11.ChainCount.chg_le_wcv
#print axioms Strips11.ChainCount.sum_wcv_le_length
#print axioms Strips11.ChainCount.step_key
#print axioms Strips11.ChainCount.pair_aux
#print axioms Strips11.ChainCount.count_pair
#print axioms Strips11.ChainCount.chain_bound
#print axioms Strips11.ChainCount.ringT_lower_any
#print axioms Strips11.ChainCount.ringT_minLen_second
#print axioms Strips11.ChainCount.ringT_lower_second

#print axioms Strips11.ChainCount.minLen_chain_lower
#print axioms Strips11.ChainCount.chain_one_class
#print axioms Strips11.ChainCount.chain_method_ceiling
#print axioms Strips11.ChainCount.ringT_goal_alternates
#print axioms Strips11.ChainCount.ringT_lower_third
#print axioms Strips11.ChainCount.ringT_one_class
#print axioms Strips11.ChainCount.Weaken.T3_solves
#print axioms Strips11.ChainCount.Weaken.T3_violates
#print axioms Strips11.ChainCount.chain_bound_cap
#print axioms Strips11.ChainCount.no_chain_certifies_P8
#print axioms Strips11.ChainCount.no_chain_certifies_closedTrack8
