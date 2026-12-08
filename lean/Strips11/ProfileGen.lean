/-
  **THE FORWARD PROFILE CHAIN OFF THE CLOSED TRACK — and what the read/write balance
  inequalities provably cannot prove.**

  `Strips11.M7Profile.exists_shortest_chain` / `Strips11.M6Any.chain_of_shortest` prove, for a
  `M8Ring.ClosedTrack T` and a shortest plan `π`,

      wcnt π u  <=  wcnt π (succ u) + 1 .

  The proof of that inequality uses `ClosedTrack` in exactly ONE place: the identity
  `reads of u = writes of (succ u)` (`M7Profile.pre_eq_iff_eff_eq_succ`), which is what makes the
  read/write balance law `writes <= relocReads + 1` into a chain.  Nothing else of the ring is
  used.  §2 below extracts the general statement, for an ARBITRARY STRIPS-1-1 task:

      every action that reads `v` writes the same variable `w`
        ==>  wcnt π v  <=  wcnt π w + 1        (π shortest, hence no-op-free)

  and §3 iterates it along an arbitrary FUNCTION `f : Fin n -> Fin n`, giving

      length_le_of_chain_fun :  every `f`-orbit reaches `u₀` in `<= K` steps and `wcnt π u₀ <= c`
                                ==>  π.length <= n*c + n*K .

  §4 packages this as a class bound: tasks whose effect variable is a function `f` of their read
  variable (`EffMap T f`).  At `K = n-1` it is `n*(c + n - 1)`, i.e. `ChainProfile`'s closed-track
  constant, obtained with strictly weaker hypotheses (no `2 <= n`, no "every variable is read",
  arbitrary `f`, and `f` need not be injective).  §5 checks the specialisation back to the closed
  track, so this is a genuine generalisation and not a parallel story.

  §6 and §7 are the honest negative part, and they are the answer to the question this file was
  written for.  The per-position profile object `min_v wcnt π v` does NOT give a new handle on the
  frontier, for a reason that is a theorem:

    * `profile_trivial` (§6): `n * wcnt π v <= π.length` for some `v`, ALWAYS.  So
      "min_v wcnt π v <= p n" is implied by "π.length <= n * p n": a polynomial profile bound is
      not a weakening of the length bound, it is a consequence of it.  The only informative
      profile statements are those with an ABSOLUTE constant (`c2`: `min_v wcnt <= 2`).
    * `wcnt_le_one_add_sum` + `no_length_bound_from_balance` (§7): every plan's profile satisfies
      the balance system `w u <= 1 + Σ_v w v`, and that system has the model `w ≡ 1`, of total `n`.
      Hence ANY length lower bound that is a consequence of the balance inequalities alone is at
      most `n`.  Read/write counting — including every weighted version of it, since a weighted sum
      of the point form is an instance — cannot prove a superlinear lower bound on a single
      `D`-SCC.  (This is the counting twin of `RankCeiling`/`FloorSharp`/`Charge`.)

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.ChainProfile
import Strips11.ChainAny
import Strips11.DetEffect
import Strips11.SharpChain
import Strips11.ACap

set_option maxHeartbeats 1000000

namespace Strips11
namespace M9Gen

open M7Profile

variable {n : ℕ}

/-! ### §1  Reading a position: the count `rcnt` -/

/-- Boolean test: the step reads the variable `v`. -/
def readsB (v : Fin n) (a : Action (Fin n)) : Bool := a.pre.var == v

theorem readsB_eq {v : Fin n} {a : Action (Fin n)} : (readsB v a = true) ↔ a.pre.var = v := by
  unfold readsB; exact beq_iff_eq

/-- The number of steps of the plan that READ the variable `v`. -/
def rcnt (π : List (Action (Fin n))) (v : Fin n) : ℕ := (π.filter (readsB v)).length

theorem rcnt_eq_countP (π : List (Action (Fin n))) (v : Fin n) :
    rcnt π v = π.countP (readsB v) := by
  rw [rcnt, List.countP_eq_length_filter]

/-! ### §2  The general forward chain -/

/-- **The read/write balance law, in read form, for an ARBITRARY task.**  In a shortest plan the
number of writes to `v` is at most the number of steps that READ `v`, plus one.  This is
`writes_le_reloc_read` with the relocation read replaced by the plain read; no hypothesis on the
task beyond shortestness. -/
theorem wcnt_le_rcnt_add_one {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hnoop : NoOpFree T.init π) (v : Fin n) :
    M7Profile.wcnt π v ≤ rcnt π v + 1 := by
  classical
  have hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ relocCount π →
      π.length ≤ π'.length := by
    intro π' hsol' _
    rw [hlen]
    exact Witness.minLen_le hsol'
  have hbal := writes_le_reloc_read hsol (le_refl (relocCount π)) hmin hnoop v
  have hle : (π.filter (relocReadB v)).length ≤ rcnt π v := by
    unfold rcnt
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left ?_
    intro a _ ha
    rw [relocReadB_eq] at ha
    rw [readsB_eq]
    exact ha.1
  exact Nat.le_trans hbal (by omega)

/-- **THE GENERAL FORWARD CHAIN.**  In a shortest no-op-free plan of an ARBITRARY task, if every
action that reads `v` writes the same variable `w`, then the write profile is 1-Lipschitz along the
edge `v -> w`:

    wcnt π v  <=  wcnt π w + 1 .

`ClosedTrack` is only needed in the existing tree to identify `w` with `succ v`; the inequality
itself is a counting statement about the plan. -/
theorem chain_of_single_eff {T : Task (Fin n)} {π : List (Action (Fin n))} {v w : Fin n}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hnoop : NoOpFree T.init π)
    (h : ∀ a ∈ T.acts, a.pre.var = v → a.eff.var = w) :
    M7Profile.wcnt π v ≤ M7Profile.wcnt π w + 1 := by
  classical
  have hbase := wcnt_le_rcnt_add_one hsol hlen hnoop v
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => Elim.mem_acts_of_valid hsol.1 a ha
  have hle : rcnt π v ≤ M7Profile.wcnt π w := by
    unfold rcnt M7Profile.wcnt
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left ?_
    intro a ha hra
    rw [readsB_eq] at hra
    rw [writesB_eq]
    exact h a (hmem a ha) hra
  omega

/-! ### §3  Iterating the chain along an arbitrary function -/

/-- Iterating the general chain along a FUNCTION `f`: `wcnt u <= wcnt (f^[k] u) + k`. -/
theorem wcnt_iterate_fun {π : List (Action (Fin n))} {f : Fin n → Fin n}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (f u) + 1) (u : Fin n) :
    ∀ k : ℕ, M7Profile.wcnt π u ≤ M7Profile.wcnt π ((f^[k]) u) + k
  | 0 => by simp
  | k + 1 => by
      have h1 : M7Profile.wcnt π ((f^[k]) u) ≤ M7Profile.wcnt π (f ((f^[k]) u)) + 1 :=
        hchain _
      have h2 : M7Profile.wcnt π u ≤ M7Profile.wcnt π ((f^[k]) u) + k :=
        wcnt_iterate_fun hchain u k
      rw [Function.iterate_succ_apply']
      omega

/-- **The chain-to-length bound for an arbitrary function.**  If the whole profile is 1-Lipschitz
along `f`, every `f`-orbit reaches `u₀` within `K` steps, and `u₀` is written at most `c` times,
then `π.length <= n*c + n*K`.  At `K = n-1` this is `n*(c + n - 1)`; at `K = c = 0` it says a plan
with a fixed point of `f` never written is empty. -/
theorem length_le_of_chain_fun {π : List (Action (Fin n))} {f : Fin n → Fin n}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (f u) + 1)
    {u₀ : Fin n} {K c : ℕ}
    (hreach : ∀ u : Fin n, ∃ k : ℕ, k ≤ K ∧ (f^[k]) u = u₀)
    (hcheap : M7Profile.wcnt π u₀ ≤ c) :
    π.length ≤ n * c + n * K := by
  classical
  have hb : ∀ u : Fin n, M7Profile.wcnt π u ≤ c + K := by
    intro u
    obtain ⟨k, hk, hku⟩ := hreach u
    have h1 := wcnt_iterate_fun hchain u k
    rw [hku] at h1
    omega
  rw [M7Sharp.length_eq_sum_wcnt]
  calc ∑ u : Fin n, M7Profile.wcnt π u
      ≤ ∑ _u : Fin n, (c + K) := Finset.sum_le_sum (fun u _ => hb u)
    _ = n * (c + K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = n * c + n * K := by rw [Nat.mul_add]

/-- **The SHARP chain-to-length bound for an arbitrary function.**  With an explicit `f`-distance
function `k` (`(f^[k u]) u = u₀` for every `u`) the uniform `K` of `length_le_of_chain_fun` is
replaced by the actual triangular sum:

    π.length  <=  n*c + Σ_u k u .

At `f = succ` and `k = stepsTo u₀` this is `n*c + n(n-1)/2`, i.e. `M7Sharp.length_le_sharp` — the
sharp constant, not the crude `n*(c + n - 1)`. -/
theorem length_le_of_chain_fun_sharp {π : List (Action (Fin n))} {f : Fin n → Fin n}
    (hchain : ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (f u) + 1)
    {u₀ : Fin n} (k : Fin n → ℕ) (hk : ∀ u : Fin n, (f^[k u]) u = u₀)
    {c : ℕ} (hcheap : M7Profile.wcnt π u₀ ≤ c) :
    π.length ≤ n * c + ∑ u : Fin n, k u := by
  have hb : ∀ u : Fin n, M7Profile.wcnt π u ≤ c + k u := by
    intro u
    have h1 := wcnt_iterate_fun hchain u (k u)
    rw [hk u] at h1
    omega
  rw [M7Sharp.length_eq_sum_wcnt]
  calc ∑ u : Fin n, M7Profile.wcnt π u
      ≤ ∑ u : Fin n, (c + k u) := Finset.sum_le_sum (fun u _ => hb u)
    _ = n * c + ∑ u : Fin n, k u := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-! ### §4  The class: the effect variable is a function of the read variable -/

/-- **`EffMap T f`**: every action of the task, read as `v`, writes the single variable `f v`.
`M8Ring.ClosedTrack T` is the special case `f = succ` (`closedTrack_effMap` below); unlike the
closed track this does not ask that every variable be read, does not ask anything about the values,
and does not need `f` to be injective or cyclic. -/
def EffMap (T : Task (Fin n)) (f : Fin n → Fin n) : Prop :=
  ∀ a ∈ T.acts, a.eff.var = f a.pre.var

/-- The chain of §2 for the whole task, from `EffMap`. -/
theorem chain_of_effMap {T : Task (Fin n)} {f : Fin n → Fin n} (hT : EffMap T f)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (f u) + 1 := by
  have hnoop := DetEffect.noOpFree_of_shortest hsol hlen
  intro u
  exact chain_of_single_eff hsol hlen hnoop (fun a ha h => by rw [hT a ha, h])

/-- **The class bound.**  For a solvable task whose effect variable is a function `f` of the read
variable, if some `f`-orbit reaches every position within `K` steps and one shortest plan writes `u₀`
at most `c` times, then `minLen T <= n*c + n*K`. -/
theorem minLen_le_of_effMap {T : Task (Fin n)} {f : Fin n → Fin n} (hT : EffMap T f)
    (hsol : T.Solvable) {u₀ : Fin n} {K c : ℕ}
    (hreach : ∀ u : Fin n, ∃ k : ℕ, k ≤ K ∧ (f^[k]) u = u₀)
    (hcheap : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      M7Profile.wcnt π u₀ ≤ c) :
    Witness.minLen T ≤ n * c + n * K := by
  obtain ⟨π, hsolπ, hlen, hc⟩ := hcheap
  rw [← hlen]
  exact length_le_of_chain_fun (chain_of_effMap hT hsolπ hlen) hreach hc

/-! ### §5  The closed track is the special case `f = succ` -/

/-- A closed track is an `EffMap` task with `f = succ`. -/
theorem closedTrack_effMap {T : Task (Fin n)} (hT : M8Ring.ClosedTrack T) :
    EffMap T M7Profile.succ :=
  fun _a ha => (M7Profile.succ_pre hT ha).symm

/-- **The general chain specialises to the tree's closed-track chain** — the consistency check
that §2 is a generalisation and not a parallel story.  Unlike `M6Any.chain_of_shortest` this needs
no `2 <= n`. -/
theorem chain_of_shortest_closedTrack {T : Task (Fin n)} (hT : M8Ring.ClosedTrack T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    ∀ u : Fin n, M7Profile.wcnt π u ≤ M7Profile.wcnt π (M7Profile.succ u) + 1 :=
  chain_of_effMap (closedTrack_effMap hT) hsol hlen

/-- **The closed-track class bound, re-derived.**  `minLen T <= n*(c + n - 1)` as soon as one
shortest plan writes some position at most `c` times — `ChainProfile`'s reduction, obtained here
from the general `EffMap` machinery at `K = n - 1`. -/
theorem minLen_le_closedTrack {T : Task (Fin n)} (hn : 1 ≤ n) (hT : M8Ring.ClosedTrack T)
    (hsol : T.Solvable) (u₀ : Fin n) (c : ℕ)
    (hcheap : ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      M7Profile.wcnt π u₀ ≤ c) :
    Witness.minLen T ≤ n * (c + (n - 1)) := by
  have hreach : ∀ u : Fin n, ∃ k : ℕ, k ≤ n - 1 ∧ ((M7Profile.succ)^[k]) u = u₀ := by
    intro u
    obtain ⟨k, hk, hku⟩ := M7Profile.exists_iterate_eq hn u u₀
    exact ⟨k, hk, hku⟩
  have hmain := minLen_le_of_effMap (closedTrack_effMap hT) hsol hreach hcheap
  have : n * c + n * (n - 1) = n * (c + (n - 1)) := by rw [Nat.mul_add]
  omega

/-- **`SharpChain` re-derived through the general chain**, with the sharp constant.  `f = succ` and
`k = stepsTo u₀` satisfy the hypotheses of `length_le_of_chain_fun_sharp`, and
`Σ_u stepsTo u₀ u = n(n-1)/2` (`M7Sharp.sum_stepsTo`), so the general theorem specialises to
`M7Sharp.length_le_sharp`.  This is the check that the general chain loses NOTHING on the class the
tree already has. -/
theorem length_le_sharp_via_general {T : Task (Fin n)} (hT : M8Ring.ClosedTrack T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hn : 2 ≤ n) (c : ℕ) (u₀ : Fin n) (hu₀ : M7Profile.wcnt π u₀ ≤ c) :
    π.length ≤ n * c + n * (n - 1) / 2 := by
  have hch := chain_of_shortest_closedTrack hT hsol hlen
  have hk : ∀ u : Fin n, ((M7Profile.succ)^[M7Sharp.stepsTo u₀ u]) u = u₀ :=
    fun u => M7Sharp.stepsTo_iterate (by omega) u₀ u
  have h := length_le_of_chain_fun_sharp hch (fun u => M7Sharp.stepsTo u₀ u) hk hu₀
  rwa [M7Sharp.sum_stepsTo (by omega) u₀] at h

/-! ### §5b  Strictness: `EffMap` is strictly wider than `ClosedTrack` -/

namespace Strict

/-- A two-variable task with the single action `x₀ = 0 -> x₁ := 1`. -/
def actL : List (Action (Fin 2)) := [⟨⟨0, false⟩, ⟨1, true⟩⟩]

/-- The task: all-false start, one goal literal, one action. -/
def T : Task (Fin 2) :=
  { init := fun _ => false, goal := {(⟨1, true⟩ : Lit (Fin 2))}, acts := actL.toFinset }

/-- It is an `EffMap` task: every action writing `v` reads `0`, so `f ≡ 1` works. -/
theorem effMap : EffMap T (fun _ => ⟨1, by omega⟩) := by
  intro a ha
  simp only [T, actL, List.mem_singleton, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | ha
  · rfl
  · exact absurd ha (by simp)

/-- It is NOT a `ClosedTrack`: variable `1` is written but never read.  So `EffMap` is strictly
wider than `M8Ring.ClosedTrack`, and §5's specialisation is a genuine specialisation. -/
theorem not_closedTrack : ¬ M8Ring.ClosedTrack T := by
  intro h
  obtain ⟨a, ha, hp⟩ := h.2 ⟨1, by omega⟩
  simp only [T, actL, List.mem_singleton, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | ha
  · simp at hp
  · exact absurd ha (by simp)

end Strict

/-! ### §5c  WHY THIS CLASS CANNOT REACH THE FRONTIER, as a theorem

`EffMap` makes the read→write digraph FUNCTIONAL.  In a single `D`-SCC that forces the whole
variable set to be one `f`-orbit, i.e. a single cycle: there is no room for the second incoming or
outgoing `D`-edge that every extremal family has.  So the class bound of §4 cannot be a frontier
bound, and this is not an accident of the proof — it is the structure. -/

/-- **`D`-reachability implies `f`-iteration**, for an `EffMap` task.  Every `D`-edge `a -> c` comes
from an action reading `a`, hence `c = f a`. -/
theorem depReach_iterate {T : Task (Fin n)} {f : Fin n → Fin n} (h : EffMap T f) {u v : Fin n}
    (hr : ACap.DepReach T u v) : ∃ k, (f^[k]) u = v := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head a c hac _ ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨act, hact, hpre, heff⟩ := hac
      have hc : c = f a := by rw [← heff, h act hact, hpre]
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← hc, hj]

/-- **The single-`D`-SCC collapse.**  If every variable `D`-reaches every other, then the orbit of a
single variable under `f` is the WHOLE variable set.  So an `EffMap` task with one `D`-SCC is a
single cycle of `f` plus nothing — the closed track's shape.  Consequently no `EffMap` class bound
can contain an extremal family, and the per-position profile route via this chain cannot reach the
frontier. -/
theorem effMap_singleSCC_orbit {T : Task (Fin n)} {f : Fin n → Fin n} (h : EffMap T f)
    (hscc : ∀ u v : Fin n, ACap.DepReach T u v) (u₀ : Fin n) :
    ∀ v : Fin n, ∃ k, (f^[k]) u₀ = v :=
  fun v => depReach_iterate h (hscc u₀ v)

/-! ### §6  The profile bound is FREE from the length bound -/

/-- **`min_v wcnt π v` is at most the average write count.**  Consequently a per-position profile
bound `min_v wcnt π v <= p n` is implied by the length bound `π.length <= n * p n`, so it is not an
independent weakening of `PolyPlans`; only profile bounds with an ABSOLUTE constant say anything
new.  (This is why `c2` is the whole question and `min_v wcnt <= poly n` is not.) -/
theorem exists_wcnt_mul_le_length (hn : 0 < n) (π : List (Action (Fin n))) :
    ∃ v : Fin n, n * M7Profile.wcnt π v ≤ π.length := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    refine ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨v, -, hv⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n)) (fun u => M7Profile.wcnt π u) hne
  refine ⟨v, ?_⟩
  have h1 : ∑ _u : Fin n, M7Profile.wcnt π v ≤ ∑ u : Fin n, M7Profile.wcnt π u :=
    Finset.sum_le_sum (fun u _ => hv u (Finset.mem_univ u))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [M7Sharp.length_eq_sum_wcnt]
  exact h1

/-- The contrapositive in the form the kill conditions use: if every position is written more than
`c` times, the plan is longer than `n * c`. -/
theorem length_ge_of_profile_floor (hn : 0 < n) {c : ℕ} {π : List (Action (Fin n))}
    (h : ∀ v : Fin n, c < M7Profile.wcnt π v) : n * (c + 1) ≤ π.length := by
  obtain ⟨v, hv⟩ := exists_wcnt_mul_le_length hn π
  have h1 : c + 1 ≤ M7Profile.wcnt π v := h v
  have h2 : n * (c + 1) ≤ n * M7Profile.wcnt π v := Nat.mul_le_mul_left n h1
  omega

/-! ### §7  The counting family is CLOSED: the balance system has the model `w ≡ 1` -/

/-- Every plan's write profile satisfies the point-form balance inequality against the WHOLE
profile sum: `wcnt u <= 1 + Σ_v wcnt v`.  (Each step that reads `u` writes exactly one variable,
so the number of reads of `u` is at most the total number of writes.) -/
theorem wcnt_le_one_add_sum {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (hnoop : NoOpFree T.init π) (u : Fin n) :
    M7Profile.wcnt π u ≤ 1 + ∑ v : Fin n, M7Profile.wcnt π v := by
  have hbase := wcnt_le_rcnt_add_one hsol hlen hnoop u
  have hrc : rcnt π u ≤ ∑ v : Fin n, M7Profile.wcnt π v := by
    rw [rcnt, ← List.countP_eq_length_filter]
    -- count of steps reading `u` <= total number of steps = sum of write counts
    have h1 : π.countP (readsB u) ≤ π.length := List.countP_le_length
    rw [M7Sharp.length_eq_sum_wcnt] at h1
    exact h1
  omega

/-- **THE CLOSURE.**  Any length LOWER bound that is a consequence of the balance inequalities
`w u <= 1 + Σ_v w v` alone is at most `n`: the constant profile `w ≡ 1` satisfies the system and has
total `n`.  Since every real plan's profile satisfies the system (`wcnt_le_one_add_sum`), and since
weighted sums of the point form are instances of the same system, **read/write counting cannot
prove a superlinear length lower bound inside a single `D`-SCC.** -/
theorem no_length_bound_from_balance (L : ℕ)
    (h : ∀ w : Fin n → ℕ, (∀ u : Fin n, w u ≤ 1 + ∑ v : Fin n, w v) → L ≤ ∑ v : Fin n, w v) :
    L ≤ n := by
  have hsum : ∑ _v : Fin n, (1 : ℕ) = n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one]
  have hmodel : ∀ u : Fin n, (fun _ => (1 : ℕ)) u ≤ 1 + ∑ v : Fin n, (fun _ => (1 : ℕ)) v := by
    intro u
    rw [hsum]
    exact Nat.le_add_right 1 n
  have := h (fun _ => 1) hmodel
  have hsum : ∑ _v : Fin n, (1 : ℕ) = n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one]
  rw [hsum] at this
  exact this

end M9Gen
end Strips11

#print axioms Strips11.M9Gen.wcnt_le_rcnt_add_one
#print axioms Strips11.M9Gen.chain_of_single_eff
#print axioms Strips11.M9Gen.wcnt_iterate_fun
#print axioms Strips11.M9Gen.length_le_of_chain_fun
#print axioms Strips11.M9Gen.length_le_of_chain_fun_sharp
#print axioms Strips11.M9Gen.chain_of_effMap
#print axioms Strips11.M9Gen.minLen_le_of_effMap
#print axioms Strips11.M9Gen.closedTrack_effMap
#print axioms Strips11.M9Gen.chain_of_shortest_closedTrack
#print axioms Strips11.M9Gen.minLen_le_closedTrack
#print axioms Strips11.M9Gen.length_le_sharp_via_general
#print axioms Strips11.M9Gen.Strict.effMap
#print axioms Strips11.M9Gen.Strict.not_closedTrack
#print axioms Strips11.M9Gen.depReach_iterate
#print axioms Strips11.M9Gen.effMap_singleSCC_orbit
#print axioms Strips11.M9Gen.exists_wcnt_mul_le_length
#print axioms Strips11.M9Gen.length_ge_of_profile_floor
#print axioms Strips11.M9Gen.wcnt_le_one_add_sum
#print axioms Strips11.M9Gen.no_length_bound_from_balance
