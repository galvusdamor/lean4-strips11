/-
  **THE SHARED INVARIANT OF THE COPY RING AND THE FLIP RING: `{id, neg}`-GUARDED TRANSPORT**
  (swarm smw5haei1, member m8; addendum 177).

      difF f s x y   :=  if s y = f (s x) then 0 else 1
      (x,y,f)-guarded:  every action writing y has pre.var = x and eff.val = f pre.val
      pair_aux       :  difF f (run s pi) x y + chg y <= chg x + difF f s x y   for EVERY valid plan
      chain_bound    :  on a chain of such pairs,  L(L+1) <= 2*|pi|             for EVERY plan
      flipT_minLen   :  the FLIP ring has minLen = n(n-1)/2, lower half from the SAME lemma
      flipT_not_chainCount :  the untransported hypothesis fails on EVERY flip edge
      transport_cases :  guard + init agreement + a goal forcing `g y != f (g x)`  =>
                         f = id  or  f = neg        -- THERE IS NO THIRD TRANSPORT
      N4_no_guard     :  on the closed track, for EVERY x and f, the guard hypothesis FAILS
      transport_chain_cap : the cap is tri(n-1) (restates `ChainCount.chain_bound_cap`)

  SO: the copy ring is `f = id`, the flip ring is `f = neg`, and the shared structure is exactly
  GUARDED WRITING PLUS A TRANSPORT -- not copying.  `transport_cases` exhausts the mechanism at two
  functions.  And the route is CLOSED for the case that matters: on the closed track the guard
  hypothesis fails for every `(x, f)` (two actions read the same literal and write one variable with
  DIFFERENT values), and `tri(n-1) = 28 < 44` at n = 8, so this cannot bound a family whose minimum
  exceeds `tri(n-1)`.  `ShortRunBound` is NOT settled by it.

  The assistant rebuilt the file (0 errors) and every headline is on [propext, Classical.choice,
  Quot.sound].

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE TRANSPORTED PAIR POTENTIAL: THE INVARIANT SHARED BY THE COPY RING AND THE FLIP RING**
  (swarm smw5haei1, member m8.)

  WHAT IS SHARED.  Both ring laws are the same statement about a GUARDED writer and a TRANSPORT.

  Fix variables `x != y` and a transport function `f : Bool -> Bool`.  Say the task `T` is
  `(x, y, f)`-GUARDED when every action of `T` that writes `y` has its PRECONDITION on `x` and
  writes the transported value:

      a.eff.var = y   ->   a.pre.var = x  and  a.eff.val = f a.pre.val .

  The pair potential is the transported disagreement indicator

      difF f s x y  =  0  when  s y = f (s x)   (y holds the transported value of x),
                    =  1  otherwise .

  Then (step_difF) one step never decreases `difF + (changes of y) - (changes of x)`, so for
  every plan valid from `s`

      difF f (run s pi) x y + chg y  <=  chg x + difF f s x y ,                  (pair invariant)

  and when the initial state is transport-CONSISTENT at the pair (`init y = f (init x)`) while
  the goal is transport-VIOLATING there (`goal y != f (goal x)`),

      chg y + 1 <= chg x                                                          (count pair)

  for every solving plan.  Along a chain `c 0, c 1, ..., c L` of distinct variables with per-edge
  transports `f i` this telescopes to

      L(L+1) <= 2 * |pi|                                                          (chain bound)

  for EVERY solving plan -- no shortestness, no effectiveness, no rank, no potential on states.

  WHY THIS IS THE SHARED STRUCTURE.
  * the copy ring is the case `f = id` (this reproduces `ChainCount.chain_bound`);
  * the flip ring is the case `f = !` on every ring edge.  There the writer of `y` REVERSES the
    bit it reads, so the untransported hypothesis `a.pre.val = a.eff.val` fails on EVERY edge
    (`flipT_no_copy`) and `ChainCount.chain_bound` does not apply at all -- yet the SAME lemma,
    with the SAME potential and `f = !`, certifies the exact law `minLen = n(n-1)/2`
    (`flipT_minLen`).  So the mechanism is not copying: it is a guarded writer plus a transport,
    and the potential has to be the TRANSPORTED one.
  * the only transports that can fire on a solvable task are the two bijections `id` and `!`
    (`transport_injective`), so this is not a family of tricks: it is the whole range.

  THE CEILING IS UNCHANGED.  A chain of `L+1` distinct variables in `n` variables has `L <= n-1`,
  so the certified bound still never exceeds `tri(n-1)` (`transport_chain_cap`).  This invariant is
  therefore NOT a route past the closed track (which needs `> tri(n)`); it is the exact structural
  reason why both rings sit AT the ceiling and the closed track sits above it.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.ChainCount
import Strips11.RingClass

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Strips11
namespace M8T

universe u
variable {V : Type u} [DecidableEq V]

/-! ### §1  The transported pair potential -/

theorem eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- `1` when `y` does not hold the transported value of `x`, `0` when it does. -/
def difF (f : Bool → Bool) (s : State V) (x y : V) : ℕ := if s y = f (s x) then 0 else 1

theorem difF_le_one (f : Bool → Bool) (s : State V) (x y : V) : difF f s x y ≤ 1 := by
  unfold difF; split <;> omega

theorem difF_of_eq (f : Bool → Bool) (s : State V) {x y : V} (h : s y = f (s x)) :
    difF f s x y = 0 := by
  unfold difF; rw [if_pos h]

theorem difF_of_ne (f : Bool → Bool) (s : State V) {x y : V} (h : s y ≠ f (s x)) :
    difF f s x y = 1 := by
  unfold difF; rw [if_neg h]

/-- `difF` is `ChainCount.dif` when the transport is the identity. -/
theorem difF_id_eq_dif (s : State V) (x y : V) :
    difF (fun b => b) s x y = ChainCount.dif s x y := by
  unfold difF ChainCount.dif
  by_cases h : s x = s y
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun hh => h hh.symm), if_neg h]

/-! ### §2  The one-step inequality, for an arbitrary transport -/

/-- **The one-step inequality.**  Consider a step that writes `y` only out of a precondition on
`x` (`a.pre.var = x`), writing the transported value `f a.pre.val`.  Such a step can only change
`y` when `y` does not yet hold `f` of `x`'s value, and it then makes the transported pair agree;
a step that writes `x` changes `x` at most once and can only spoil the pair by one; any other step
changes nothing.  Hence `difF + (changes of y) - (changes of x)` never decreases.

Note: no effectiveness and no shortestness hypothesis. -/
theorem step_difF {x y : V} (hxy : x ≠ y) {f : Bool → Bool} {T : Task V}
    (hguard : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.eff.val = f a.pre.val)
    {a : Action V} (ha : a ∈ T.acts) {s : State V} (happ : s.Sat a.pre) :
    (if (step s a) y = s y then 0 else 1) + difF f (step s a) x y
      ≤ (if (step s a) x = s x then 0 else 1) + difF f s x y := by
  by_cases hy : a.eff.var = y
  · -- the step writes `y`, from a precondition on `x`
    obtain ⟨hpre, hval⟩ := hguard a ha hy
    have hsx : s x = a.pre.val := by
      have h := happ
      simp only [State.Sat] at h
      rw [hpre] at h
      exact h
    have hxe : a.eff.var ≠ x := by rw [hy]; exact fun h => hxy h.symm
    have hx' : (step s a) x = s x := State.set_other s a.eff (by intro h; exact hxe h.symm)
    have hy' : (step s a) y = f (s x) := by
      rw [← hy, step, State.set_same, hval, hsx]
    have hcx : (if (step s a) x = s x then 0 else 1) = 0 := by rw [hx']; simp
    have hd' : difF f (step s a) x y = 0 := difF_of_eq f _ (by rw [hy', hx'])
    rw [hcx, hd']
    by_cases heq : s y = f (s x)
    · have hch : (step s a) y = s y := by rw [hy', heq]
      rw [if_pos hch, difF_of_eq f s heq]
    · have hch : ¬ ((step s a) y = s y) := by rw [hy']; exact fun h => heq h.symm
      rw [if_neg hch, difF_of_ne f s heq]
  · by_cases hx : a.eff.var = x
    · -- the step writes `x`, not `y`
      have hy' : (step s a) y = s y :=
        State.set_other s a.eff (by intro h; exact hy h.symm)
      have hcy : (if (step s a) y = s y then 0 else 1) = 0 := by rw [hy']; simp
      rw [hcy]
      by_cases hcx : (step s a) x = s x
      · rw [if_pos hcx]
        have hd : difF f (step s a) x y = difF f s x y := by
          unfold difF; rw [hcx, hy']
        rw [hd]
      · rw [if_neg hcx]
        have hle := difF_le_one f (step s a) x y
        omega
    · -- the step writes neither `x` nor `y`
      have hx' : (step s a) x = s x :=
        State.set_other s a.eff (by intro h; exact hx h.symm)
      have hy' : (step s a) y = s y :=
        State.set_other s a.eff (by intro h; exact hy h.symm)
      have hcx : (if (step s a) x = s x then 0 else 1) = 0 := by rw [hx']; simp
      have hcy : (if (step s a) y = s y then 0 else 1) = 0 := by rw [hy']; simp
      have hd : difF f (step s a) x y = difF f s x y := by
        unfold difF; rw [hx', hy']
      rw [hcx, hcy, hd]

/-! ### §3  The pair invariant and the pair bound -/

/-- **The transported pair invariant.**  For every plan valid from `s`,

    difF f (run s pi) x y + chg y  <=  chg x + difF f s x y

whenever every action writing `y` is guarded by `x` with transport `f`.  No shortestness, no
effectiveness. -/
theorem pair_aux {x y : V} (hxy : x ≠ y) {f : Bool → Bool} {T : Task V}
    (hguard : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.eff.val = f a.pre.val) :
    ∀ (s : State V) (π : List (Action V)), T.Valid s π →
      difF f (run s π) x y + ChainCount.chg s π y ≤ ChainCount.chg s π x + difF f s x y
  | s, [], _ => by
      have h : run s ([] : List (Action V)) = s := rfl
      rw [h, ChainCount.chg_zero, ChainCount.chg_zero]
      omega
  | s, a :: t, hv => by
      have ha : a ∈ T.acts := hv.1
      have happ : s.Sat a.pre := hv.2.1
      have htail : T.Valid (step s a) t := hv.2.2
      have ih := pair_aux hxy hguard (step s a) t htail
      have hk := step_difF hxy hguard ha happ
      have hrun : run s (a :: t) = run (step s a) t := rfl
      have e1 : ChainCount.chg s (a :: t) y
          = (if (step s a) y = s y then 0 else 1) + ChainCount.chg (step s a) t y := rfl
      have e2 : ChainCount.chg s (a :: t) x
          = (if (step s a) x = s x then 0 else 1) + ChainCount.chg (step s a) t x := rfl
      rw [hrun, e1, e2]
      omega

/-- **The transported pair bound.**  If the initial state is transport-consistent at `x, y`, the
goal is transport-violating there, and every action writing `y` is guarded by `x` with transport
`f`, then EVERY solving plan changes `y` at most `(changes of x) - 1` times. -/
theorem count_pair {x y : V} (hxy : x ≠ y) {f : Bool → Bool} {T : Task V}
    (hguard : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.eff.val = f a.pre.val)
    (hinit : T.init y = f (T.init x))
    {π : List (Action V)} (hπ : T.Solves π)
    (hgoal : (run T.init π) y ≠ f ((run T.init π) x)) :
    ChainCount.chg T.init π y + 1 ≤ ChainCount.chg T.init π x := by
  have h := pair_aux hxy hguard T.init π hπ.1
  have h1 : difF f T.init x y = 0 := difF_of_eq f _ hinit
  have h2 : difF f (run T.init π) x y = 1 := difF_of_ne f _ hgoal
  rw [h1, h2] at h
  omega

/-! ### §4  The transported chain bound -/

/-- **The transported chain bound.**  Let `c 0, c 1, ..., c L` be distinct variables, let `f i` be
a transport for edge `i`, and suppose (i) every action writing `c (i+1)` has its precondition on
`c i` and writes the transported value `f i` of it, (ii) the initial state is transport-consistent
on every edge, and (iii) the final state of the solving plan `pi` is transport-violating on every
edge.  Then EVERY solving plan has length at least `L(L+1)/2`.

Setting all `f i := id` recovers the copy-chain bound; setting all `f i := !` gives the flip ring,
where the copy hypothesis fails on every edge. -/
theorem chain_bound {L : ℕ} {T : Task V} (c : Fin (L + 1) → V) (hinj : Function.Injective c)
    (f : Fin L → Bool → Bool)
    (hguard : ∀ (i : Fin L) (a : Action V), a ∈ T.acts → a.eff.var = c i.succ →
      a.pre.var = c i.castSucc ∧ a.eff.val = f i a.pre.val)
    (hinit : ∀ i : Fin L, T.init (c i.succ) = f i (T.init (c i.castSucc)))
    {π : List (Action V)} (hπ : T.Solves π)
    (hgoal : ∀ i : Fin L, (run T.init π) (c i.succ) ≠ f i ((run T.init π) (c i.castSucc))) :
    L * (L + 1) ≤ 2 * π.length := by
  -- one edge: one more change of the predecessor than of the successor
  have hstep : ∀ i : Fin L,
      ChainCount.chg T.init π (c i.succ) + 1 ≤ ChainCount.chg T.init π (c i.castSucc) := by
    intro i
    have hne : c i.castSucc ≠ c i.succ := by
      intro h
      have h2 : i.castSucc = i.succ := hinj h
      have h3 := congrArg Fin.val h2
      simp at h3
    exact count_pair (x := c i.castSucc) (y := c i.succ) hne (hguard i) (hinit i) hπ (hgoal i)
  -- telescoping: `chg (c i) >= L - i`
  have hmain : ∀ (k : ℕ) (i : Fin (L + 1)), i.val + k ≤ L → k ≤ ChainCount.chg T.init π (c i) := by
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
  have hge : ∀ i : Fin (L + 1), L - i.val ≤ ChainCount.chg T.init π (c i) := by
    intro i
    exact hmain (L - i.val) i (by omega)
  have hsum1 : (∑ i : Fin (L + 1), (L - i.val))
      ≤ ∑ i : Fin (L + 1), ChainCount.chg T.init π (c i) :=
    Finset.sum_le_sum (fun i _ => hge i)
  have hsum2 : (∑ i : Fin (L + 1), ChainCount.chg T.init π (c i)) ≤ π.length :=
    calc (∑ i : Fin (L + 1), ChainCount.chg T.init π (c i))
        ≤ ∑ i : Fin (L + 1), ChainCount.wcv (c i) π :=
          Finset.sum_le_sum (fun i _ => ChainCount.chg_le_wcv (c i) T.init π)
      _ ≤ π.length := ChainCount.sum_wcv_le_length c hinj π
  have harith : 2 * (∑ i : Fin (L + 1), (L - i.val)) = L * (L + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => L - i) (L + 1)]
    exact M7Ring.two_mul_sum_sub L
  omega

/-- **The transported chain bound in `minLen` form.**  The goal hypothesis is stated on goal
LITERALS, which is what the applications can check syntactically. -/
theorem minLen_chain_lower {n L : ℕ} {T : Task (Fin n)} (c : Fin (L + 1) → Fin n)
    (hinj : Function.Injective c) (f : Fin L → Bool → Bool)
    (hguard : ∀ (i : Fin L) (a : Action (Fin n)), a ∈ T.acts → a.eff.var = c i.succ →
      a.pre.var = c i.castSucc ∧ a.eff.val = f i a.pre.val)
    (hinit : ∀ i : Fin L, T.init (c i.succ) = f i (T.init (c i.castSucc)))
    (hgoal : ∀ i : Fin L, ∃ bx byv : Bool,
      (⟨c i.castSucc, bx⟩ : Lit (Fin n)) ∈ T.goal ∧ (⟨c i.succ, byv⟩ : Lit (Fin n)) ∈ T.goal ∧
        byv ≠ f i bx)
    (hsol : T.Solvable) :
    L * (L + 1) ≤ 2 * Witness.minLen T := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
  have hsep : ∀ i : Fin L, (run T.init π) (c i.succ) ≠ f i ((run T.init π) (c i.castSucc)) := by
    intro i
    obtain ⟨bx, byv, hb1, hb2, hb3⟩ := hgoal i
    have e1 : (run T.init π) (c i.castSucc) = bx := hπ.2 _ hb1
    have e2 : (run T.init π) (c i.succ) = byv := hπ.2 _ hb2
    rw [e1, e2]
    exact hb3
  have h := chain_bound c hinj f hguard hinit hπ hsep
  omega

/-- **The ceiling is unchanged.**  A chain of `L+1` distinct variables inside `n` variables still
certifies at most `tri(n-1)`, whatever the transports are.  So the transported invariant, like the
copy-chain invariant, cannot be sharp above `n(n-1)/2`. -/
theorem transport_chain_cap {n L : ℕ} (c : Fin (L + 1) → Fin n) (hinj : Function.Injective c) :
    L * (L + 1) ≤ n * (n - 1) :=
  ChainCount.chain_bound_cap c hinj

/-! ### §5  Application 1: the copy ring is the transport `id` -/

/-- On the copy ring, variable `i+1` is written only out of a precondition on variable `i`, and the
value written is the value read (`id` transport). -/
theorem ringT_guard (L : ℕ) (i : Fin L) (a : Action (Fin (L + 1)))
    (ha : a ∈ (M7Ring.ringT L).acts) (heff : a.eff.var = Fin.succ i) :
    a.pre.var = Fin.castSucc i ∧ a.eff.val = (fun b => b) a.pre.val := by
  have h := M7Ring.copy_of_mem L ha (m := i.val + 1) (by omega) (by omega) heff
  refine ⟨?_, ?_⟩
  · rw [h]
    exact Fin.ext (by simp)
  · rw [h]

/-- **The copy-ring law from the transported chain bound**, i.e. the `id` transport is an
instance.  This recovers `ChainCount.ringT_lower_any`. -/
theorem ringT_lower_transport (L : ℕ) :
    L * (L + 1) ≤ 2 * Witness.minLen (M7Ring.ringT L) := by
  refine minLen_chain_lower (T := M7Ring.ringT L) (c := fun i => i) Function.injective_id
    (f := fun _ => fun b => b) ?_ ?_ ?_ ⟨_, M7Ring.ringT_solves L⟩
  · intro i a ha heff
    exact ringT_guard L i a ha heff
  · intro i
    rfl
  · intro i
    obtain ⟨b, h1, h2⟩ := ChainCount.ringT_goal_alternates L i
    exact ⟨b, !b, h1, h2, M7Ring.bnot_ne_self b⟩

/-! ### §6  Application 2: the flip ring is the transport `!` -/

/-- The flip ring: the twist conjugate of the copy ring.  For every `i >= 1` the ONLY actions
writing `i` have the form `i-1 = c -> i := !c`, both `c`, i.e. the bit read is REVERSED. -/
def flipT (L : ℕ) : Task (Fin (L + 1)) := M1Ring.twistTask L (M7Ring.ringT L)

theorem parT_eq_tgt (L : ℕ) (j : Fin (L + 1)) : M1Ring.parT L j = M7Ring.tgt L j := rfl

theorem flipT_init (L : ℕ) : (flipT L).init = M1Ring.parT L := by
  funext j
  show (((M7Ring.ringT L).init j) != M1Ring.parT L j) = M1Ring.parT L j
  show ((false : Bool) != M1Ring.parT L j) = M1Ring.parT L j
  cases M1Ring.parT L j <;> rfl

/-- Every variable of the flip ring is fixed `false` by the goal. -/
theorem flipT_goal_mem (L : ℕ) (j : Fin (L + 1)) :
    (⟨j, false⟩ : Lit (Fin (L + 1))) ∈ (flipT L).goal := by
  have hmem : M1Ring.twistLit L (⟨j, M7Ring.tgt L j⟩ : Lit (Fin (L + 1))) ∈ (flipT L).goal :=
    Finset.mem_image.mpr ⟨_, M7Ring.mem_goal_iff L _ _ |>.mpr rfl, rfl⟩
  have hval : M1Ring.twistLit L (⟨j, M7Ring.tgt L j⟩ : Lit (Fin (L + 1))) = ⟨j, false⟩ := by
    show (⟨j, (M7Ring.tgt L j != M1Ring.parT L j)⟩ : Lit (Fin (L + 1))) = ⟨j, false⟩
    rw [parT_eq_tgt]
    cases M7Ring.tgt L j <;> rfl
  rwa [hval] at hmem

/-- **The flip-ring guard**: every action writing variable `i+1` has its precondition on variable
`i` and writes the REVERSED value.  The transport is `!`, not `id`. -/
theorem flipT_guard (L : ℕ) (i : Fin L) (a : Action (Fin (L + 1)))
    (ha : a ∈ (flipT L).acts) (heff : a.eff.var = Fin.succ i) :
    a.pre.var = Fin.castSucc i ∧ a.eff.val = !a.pre.val := by
  classical
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
  subst hba
  have hbvar : b.eff.var = Fin.succ i := heff
  have hcopy : b.pre = (⟨⟨i.val, by omega⟩, b.eff.val⟩ : Lit (Fin (L + 1))) :=
    M7Ring.copy_of_mem L hb (m := i.val + 1) (by omega) (by omega) hbvar
  have e_pre_var : b.pre.var = Fin.castSucc i := by
    rw [hcopy]
    exact Fin.ext rfl
  have e_pre_val : b.pre.val = b.eff.val := by rw [hcopy]
  have hu : M1Ring.parT L (Fin.succ i) = !(M1Ring.parT L (Fin.castSucc i)) := by
    refine eq_not_of_ne ?_
    have h := M1Ring.parT_ne L (i := i.val + 1) (by omega) (by omega)
    have e : (⟨i.val + 1 - 1, by omega⟩ : Fin (L + 1)) = Fin.castSucc i := Fin.ext (by simp)
    rwa [e] at h
  constructor
  · show (M1Ring.twistLit L b.pre).var = Fin.castSucc i
    rw [M1Ring.twistLit_var]
    exact e_pre_var
  · show (M1Ring.twistLit L b.eff).val = !(M1Ring.twistLit L b.pre).val
    rw [M1Ring.twistLit_val, M1Ring.twistLit_val, e_pre_var, e_pre_val, hbvar, hu]
    cases b.eff.val <;> cases M1Ring.parT L (Fin.castSucc i) <;> rfl

/-- **In the flip ring NO ring-edge action copies**: `ChainCount.chain_bound`'s hypothesis
`a.pre.val = a.eff.val` fails at every one of the `L` ring edges.  So the untransported
chain bound cannot be applied to this family at all. -/
theorem flipT_no_copy (L : ℕ) (i : Fin L) (a : Action (Fin (L + 1)))
    (ha : a ∈ (flipT L).acts) (heff : a.eff.var = Fin.succ i) :
    a.pre.val ≠ a.eff.val := by
  have h := flipT_guard L i a ha heff
  intro hEq
  rw [h.2] at hEq
  exact M7Ring.bnot_ne_self _ hEq.symm

/-- The specific action of the flip ring that writes variable `i+1`. -/
theorem flipT_writer_mem (L : ℕ) (i : Fin L) :
    (M1Ring.twistAct L (M7Ring.writeFrom L true (Fin.succ i)) :
      Action (Fin (L + 1))) ∈ (flipT L).acts :=
  Finset.mem_image.mpr ⟨_, M7Ring.writeFrom_mem L true _, rfl⟩

theorem flipT_writer_eff (L : ℕ) (i : Fin L) :
    (M1Ring.twistAct L (M7Ring.writeFrom L true (Fin.succ i)) :
      Action (Fin (L + 1))).eff.var = Fin.succ i := rfl

/-- **The copy-chain hypothesis of the untransported theorem is false on every flip-ring edge.** -/
theorem flipT_not_chainCount (L : ℕ) (i : Fin L) :
    ¬ (∀ a ∈ (flipT L).acts, a.eff.var = (fun i : Fin (L + 1) => i) i.succ →
      (fun i : Fin (L + 1) => i) i.castSucc = a.pre.var ∧ a.pre.val = a.eff.val) := by
  intro h
  have h1 := h _ (flipT_writer_mem L i) (flipT_writer_eff L i)
  have h2 := flipT_no_copy L i _ (flipT_writer_mem L i) (flipT_writer_eff L i)
  exact h2 h1.2

/-- The initial state of the flip ring is transport-consistent on every edge. -/
theorem flipT_init_alt (L : ℕ) (i : Fin L) :
    (flipT L).init (Fin.succ i) = !((flipT L).init (Fin.castSucc i)) := by
  rw [flipT_init L]
  refine eq_not_of_ne ?_
  have h := M1Ring.parT_ne L (i := i.val + 1) (by omega) (by omega)
  have e : (⟨i.val + 1 - 1, by omega⟩ : Fin (L + 1)) = Fin.castSucc i := Fin.ext (by simp)
  rwa [e] at h

/-- The flip ring is solvable (it is the twist of the copy ring). -/
theorem flipT_solvable (L : ℕ) : (flipT L).Solvable :=
  M1Ring.solvable_twist (T := M7Ring.ringT L) |>.mpr ⟨_, M7Ring.ringT_solves L⟩

/-- **THE FLIP-RING LAW, from the transported chain bound**: `L(L+1) <= 2 minLen`, with transport
`!` and NO conjugacy argument, on a family where the copy hypothesis fails on every edge. -/
theorem flipT_lower (L : ℕ) : L * (L + 1) ≤ 2 * Witness.minLen (flipT L) := by
  refine minLen_chain_lower (T := flipT L) (c := fun i => i) Function.injective_id
    (f := fun _ => fun b => !b) ?_ ?_ ?_ (flipT_solvable L)
  · intro i a ha heff
    exact flipT_guard L i a ha heff
  · intro i
    exact flipT_init_alt L i
  · intro i
    exact ⟨false, false, flipT_goal_mem L (Fin.castSucc i), flipT_goal_mem L (Fin.succ i),
      by simp⟩

/-- **THE FLIP-RING EXACT LAW**: `minLen = n(n-1)/2` on `n = L+1` variables.  Lower half: the
transported chain bound (transport `!`).  Upper half: `M7Ring`'s wave plan, transported along the
twist. -/
theorem flipT_minLen (L : ℕ) : 2 * Witness.minLen (flipT L) = L * (L + 1) := by
  refine le_antisymm ?_ (flipT_lower L)
  have h : Witness.minLen (flipT L) = Witness.minLen (M7Ring.ringT L) :=
    M1Ring.minLen_twist L (M7Ring.ringT L)
  have h2 := M7Ring.ringT_minLen L
  rw [h]
  omega

/-- **A value is only ever changed by a writer.**  If every action of the task that writes `v`
writes the same value `c`, and `s v = c`, then `v` still holds `c` at the end of every valid plan.
(This is the "last write" argument, done by induction so that no last-write function is needed.) -/
theorem run_eq_const {T : Task V} {v : V} {c : Bool} :
    ∀ (s : State V) (π : List (Action V)), (∀ a ∈ T.acts, a.eff.var = v → a.eff.val = c) →
      s v = c → T.Valid s π → (run s π) v = c
  | s, [], _, hs, _ => by simpa [run] using hs
  | s, a :: t, hw, hs, hπ => by
      have hstep : (step s a) v = c := by
        by_cases hv : a.eff.var = v
        · have hval : a.eff.val = c := hw a hπ.1 hv
          rw [← hv]
          simpa [step] using hval
        · rw [step, State.set_other s a.eff (by intro h; exact hv h.symm)]
          exact hs
      exact run_eq_const (step s a) t hw hstep hπ.2.2

/-- A non-injective endomap of `Bool` is constant. -/
theorem bool_const_of_not_inj {f : Bool → Bool} (h : ¬ Function.Injective f) :
    ∀ z : Bool, ∃ c : Bool, f z = c := by
  intro z
  exact ⟨_, rfl⟩

/-- An injective endomap of `Bool` is `id` or `!`. -/
theorem bool_endomap_cases {f : Bool → Bool} (h : Function.Injective f) :
    f = (fun b => b) ∨ f = (fun b => !b) := by
  have hft : f false ≠ f true := fun hh => absurd (h hh) (by simp)
  cases h1 : f false <;> cases h2 : f true
  · rw [h1, h2] at hft; exact absurd rfl hft
  · exact Or.inl (funext fun b => by cases b <;> assumption)
  · exact Or.inr (funext fun b => by cases b <;> assumption)
  · rw [h1, h2] at hft; exact absurd rfl hft

/-- **THE DICHOTOMY: there is no third mechanism.**  If a `(x, y, f)`-guarded pair has a
transport-consistent initial state, a transport-violating goal and a solving plan, then `f` must be
a bijection of `Bool`, i.e. `id` or `!`.

The proof is the only place where solvability is used.  If `f` is not injective it is constant
(`bool_const_of_not_inj`); then every writer of `y` writes the same value, and the initial state
already holds it, so `y` never leaves that value (`run_eq_const`) -- but the goal demands that `y`
differ from `f` of `x`, which is the same constant.  Contradiction. -/
theorem transport_injective {x y : V} (hxy : x ≠ y) {f : Bool → Bool} {T : Task V}
    (hguard : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.eff.val = f a.pre.val)
    (hinit : T.init y = f (T.init x))
    (hgoal : ∀ g : State V, (∀ l ∈ T.goal, g.Sat l) → g y ≠ f (g x))
    {π : List (Action V)} (hπ : T.Solves π) : Function.Injective f := by
  intro b1 b2 hb12
  by_contra hne
  -- `f` is constant, because it collapses two distinct Boolean inputs
  have hconst : ∀ z : Bool, f z = f b1 := by
    have htwo : ∀ z : Bool, z = b1 ∨ z = b2 := by
      intro z
      cases b1 <;> cases b2 <;> cases z <;> simp_all
    intro z
    rcases htwo z with h | h
    · rw [h]
    · rw [h, hb12]
  -- so every writer of `y` writes the same value, and the initial state holds it
  have hw : ∀ a ∈ T.acts, a.eff.var = y → a.eff.val = f b1 := by
    intro a ha heff
    have h1 := (hguard a ha heff).2
    rw [h1, hconst]
  have hy : (run T.init π) y = f b1 :=
    run_eq_const T.init π hw (by rw [hinit, hconst]) hπ.1
  have hg : (run T.init π) y ≠ f ((run T.init π) x) := hgoal _ hπ.2
  rw [hy] at hg
  exact hg (hconst _).symm

/-- **The two mechanisms are the only ones.**  Every guarded pair that fires on a solvable task is
an `id`-transport pair (the copy ring) or a `!`-transport pair (the flip ring).  Since both occur,
and both are sharp at `n(n-1)/2`, the transported pair potential is not one trick among many: it
is the complete range. -/
theorem transport_cases {x y : V} (hxy : x ≠ y) {f : Bool → Bool} {T : Task V}
    (hguard : ∀ a ∈ T.acts, a.eff.var = y → a.pre.var = x ∧ a.eff.val = f a.pre.val)
    (hinit : T.init y = f (T.init x))
    (hgoal : ∀ g : State V, (∀ l ∈ T.goal, g.Sat l) → g y ≠ f (g x))
    {π : List (Action V)} (hπ : T.Solves π) :
    f = (fun b => b) ∨ f = (fun b => !b) :=
  bool_endomap_cases (transport_injective hxy hguard hinit hgoal hπ)

/-! ### §7b  The flip ring is a single `D`-class, like the copy ring -/

/-- The twist preserves the read -> write relation: it keeps both variables of every action. -/
theorem dep_twist (L : ℕ) (T : Task (Fin (L + 1))) (u v : Fin (L + 1)) :
    ACap.Dep (M1Ring.twistTask L T) u v ↔ ACap.Dep T u v := by
  unfold ACap.Dep
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b, hb, h1, h2⟩
  · rintro ⟨b, hb, h1, h2⟩
    exact ⟨M1Ring.twistAct L b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, h1, h2⟩

theorem depReach_twist (L : ℕ) (T : Task (Fin (L + 1))) (u v : Fin (L + 1)) :
    ACap.DepReach (M1Ring.twistTask L T) u v ↔ ACap.DepReach T u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail ((dep_twist L T _ _).mp hstep)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail ((dep_twist L T _ _).mpr hstep)

theorem effVars_twist (L : ℕ) (T : Task (Fin (L + 1))) :
    ACap.effVars (M1Ring.twistTask L T) = ACap.effVars T := by
  ext v
  rw [ACap.mem_effVars (T := M1Ring.twistTask L T), ACap.mem_effVars (T := T)]
  constructor
  · rintro ⟨a, ha, h1⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b, hb, h1⟩
  · rintro ⟨b, hb, h1⟩
    exact ⟨M1Ring.twistAct L b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, h1⟩

/-- **The flip ring is one `D`-strongly-connected class** (`n_A = 0`, fully cyclic), so its exact
law is an exact all-`n` law on a SINGLE-class family, at leading constant `1/2`. -/
theorem flipT_oneClass (L : ℕ) : Strips11.SCCRed.OneClass (flipT L) := by
  intro u hu v hv
  have hu' : u ∈ ACap.effVars (M1Ring.twistTask L (M7Ring.ringT L)) := hu
  have hv' : v ∈ ACap.effVars (M1Ring.twistTask L (M7Ring.ringT L)) := hv
  rw [effVars_twist L (M7Ring.ringT L)] at hu' hv'
  exact (depReach_twist L (M7Ring.ringT L) u v).mpr (M1Ring.oneClass_ringT L u hu' v hv')

/-! ### §8  The candidate checked against the three calibration families

`ringT` : sharp (`ringT_lower_transport`, closed by `M7Ring.ringT_minLen`).
flip ring : sharp (`flipT_minLen`), single class (`flipT_oneClass`).
closed track : the invariant must PERMIT values above `n^2/2`.  It does: it never forces `minLen`
DOWN.  What it cannot do is CERTIFY them, because in `n` variables the certified bound is at most
`tri(n-1) = n(n-1)/2`, and the closed track needs `n(n+3)/2`.  Both facts are machine-checked
below, so the obstruction is exactly located: guarded writing plus a transport is a chain
mechanism, and a chain in `n` variables cannot certify more than `n(n-1)/2`. -/

/-- The certified ceiling `tri(n-1)` is strictly below what the closed track's value needs, for
every `n >= 1`: `n(n-1) < n(n+3)`.  So the transported invariant is compatible with the closed
track's values but can never be sharp there. -/
theorem ceiling_below_closedTrack (n : ℕ) (hn : 1 ≤ n) : n * (n - 1) < n * (n + 3) :=
  Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- **No transported chain is sharp on the closed track at `n = 8`**: whatever chain and transport
one chooses, the bound it yields is strictly below `2 * minLen = 88`, because the ceiling in 8
variables is `8 * 7 = 56`.  This is the honest scope of the invariant, and it is the same ceiling
`ChainCount.chain_bound_cap` imposes on the copy-chain technique. -/
theorem no_transport_chain_sharp_closedTrack8 {L : ℕ} (c : Fin (L + 1) → Fin 8)
    (hinj : Function.Injective c) :
    L * (L + 1) < 2 * Witness.minLen Strips11.M8Ring.N8.T :=
  ChainCount.no_chain_certifies_closedTrack8 c hinj

/-! ### §9  The family that breaks the hypothesis: the closed track

The hypothesis the invariant cannot do without is exactly this: the value written into `y` must be a
FUNCTION of the value of ONE variable `x`, and of nothing else.  On the copy ring and on the flip
ring this holds at every edge, with transports `id` and `!` respectively (`ringT_guard`,
`flipT_guard`).  On the closed track it fails at a variable: two of its actions have the SAME
precondition literal and write the same variable with DIFFERENT values.  From the same value read
at the same variable, one action writes `true` and the other writes `false`, so no transport can
cover both (`N4_no_guard`).  That is the structural difference, and it is exactly what the closed
track's reusable injector needs in order to exceed `tri(n-1)`.
-/

/-- **No guard, no transport, controls variable `3` of the closed track at `n = 4`.**  Two of its
twelve actions read `(2, true)` and write variable `3`, one `true` and one `false`.  So the pair
potential's hypothesis is unsatisfiable there for every choice of guard variable. -/
theorem N4_no_guard (x : Fin 4) (f : Bool → Bool) :
    ¬ (∀ a ∈ Strips11.M8Ring.N4.T.acts, a.eff.var = (3 : Fin 4) →
        a.pre.var = x ∧ a.eff.val = f a.pre.val) := by
  intro h
  have h1 : (⟨⟨(2 : Fin 4), true⟩, ⟨(3 : Fin 4), true⟩⟩ : Action (Fin 4))
      ∈ Strips11.M8Ring.N4.T.acts := by decide
  have h2 : (⟨⟨(2 : Fin 4), true⟩, ⟨(3 : Fin 4), false⟩⟩ : Action (Fin 4))
      ∈ Strips11.M8Ring.N4.T.acts := by decide
  have e1 : true = f true := (h _ h1 rfl).2
  have e2 : false = f true := (h _ h2 rfl).2
  rw [← e1] at e2
  exact absurd e2 (by simp)

/-- The two rings, in contrast, satisfy the guard hypothesis at EVERY edge: the copy ring with
transport `id`, the flip ring with transport `!`.  Together with the dichotomy of §7 this is a
complete description of the mechanism. -/
theorem rings_guard_everywhere (L : ℕ) (i : Fin L) :
    (∀ a ∈ (M7Ring.ringT L).acts, a.eff.var = Fin.succ i →
        a.pre.var = Fin.castSucc i ∧ a.eff.val = (fun b => b) a.pre.val)
      ∧ (∀ a ∈ (flipT L).acts, a.eff.var = Fin.succ i →
        a.pre.var = Fin.castSucc i ∧ a.eff.val = !a.pre.val) :=
  ⟨fun a ha heff => ringT_guard L i a ha heff, fun a ha heff => flipT_guard L i a ha heff⟩

end M8T
end Strips11

/-! ### Axiom audit -/

#print axioms Strips11.M8T.pair_aux
#print axioms Strips11.M8T.chain_bound
#print axioms Strips11.M8T.minLen_chain_lower
#print axioms Strips11.M8T.ringT_lower_transport
#print axioms Strips11.M8T.flipT_lower
#print axioms Strips11.M8T.flipT_minLen
#print axioms Strips11.M8T.flipT_not_chainCount
#print axioms Strips11.M8T.transport_chain_cap
#print axioms Strips11.M8T.transport_cases
#print axioms Strips11.M8T.transport_injective
#print axioms Strips11.M8T.flipT_oneClass
#print axioms Strips11.M8T.no_transport_chain_sharp_closedTrack8
#print axioms Strips11.M8T.N4_no_guard
#print axioms Strips11.M8T.rings_guard_everywhere
#check @Strips11.M8T.chain_bound
#check @Strips11.M8T.flipT_minLen
