/-
  CANONICAL (WEIGHT-MINIMAL) SHORTEST PLANS.

  The tree's edits of a shortest plan up to now have all been *deletions* (`exists_shorter_of_agree`,
  splicing) or *relocations*; the one edit that keeps the length is the swap of two adjacent
  independent steps (`Strips11.M13Core.run_swap`).  Here the swap route is completed:

  * `solves_swap_prefix` -- adjacent steps may be swapped under the three CROSS conditions only
    (`SwapOk`), without the two intra conditions of `M13Core.Indep`;
  * `wsum` is the positional weight `Σ_i i · w (eff of step i)`, and `wsum_swap_lt` says a swap of an
    adjacent pair with `w a.eff < w b.eff` strictly DECREASES it;
  * `exists_noImp` -- every solving plan of minimal length can be replaced by a minimal-length plan
    of no larger weight in which **no adjacent pair with `a.eff.var ≠ b.eff.var` and
    `w a.eff.var < w b.eff.var` is cross-independent**: it is either `a.eff.var = b.pre.var`
    (the earlier step produces the later one's guard) or `a.pre.var = b.eff.var` (the later step
    overwrites the earlier one's guard).

  Why this matters: the tree's refeed law `M2Delta.wcnt_le_source` charges every write to a write of
  the guard variable and fails exactly at a GATE (`M2Delta` §S4, `M8Collision.gate_pair_of_same_reader`);
  the canonical form above charges it to a write of a guard variable OR to a step that READS the
  variable.  Gates are absorbed.  See `wcnt_le_reads_add_guards`.

  PRIOR ART, stated so the delta is checkable.  The *inequality* obtained this way is NOT new for
  `NoSelf` tasks: `Strips11.GateFree.wcnt_le_rcnt` with `M5Gate.noBadPair_of_minLen` already gives
  `wcnt v ≤ rcnt v + 1` for EVERY shortest plan of every `NoSelf` task (`rcnt` = number of steps
  reading `v`), which is stronger than the reads-plus-guards charge proved here.  What is new is
  (i) the TECHNIQUE -- minimising the positional weight over the set of shortest plans, which turns
  the existential freedom of `PolyPlans`' ∃-plan form into a structural hypothesis on one plan, and
  no theorem in the tree does this (searched: no `wsum`/argmin-over-plans declaration exists), and
  (ii) the ∃-plan form: `exists_wcnt_le_cntPairs` needs no `NoSelf` hypothesis and no class law.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide` over
  tasks.
-/
import Strips11.CoreComm
import Strips11.FlipProfile

set_option maxHeartbeats 1000000

namespace Strips11
namespace M2Swap

variable {n : ℕ}

/-! ### 1  Swapping adjacent steps under the cross conditions only -/

/-- **The cross-commutation hypothesis on the adjacent pair `a` (earlier), `b` (later).**
`a` and `b` write different variables, `a` does not touch `b`'s guard and `b` does not touch
`a`'s guard.  (These are exactly the three conditions a swap of `a ;; b` to `b ;; a` needs;
`M13Core.Indep` asks in addition that the two guards differ, which is not needed.) -/
def SwapOk (a b : Action (Fin n)) : Prop :=
  a.eff.var ≠ b.eff.var ∧ a.eff.var ≠ b.pre.var ∧ a.pre.var ≠ b.eff.var

/-- Swapping an adjacent pair preserves the reached state. -/
theorem run_swap_adj (s : State (Fin n)) (a b : Action (Fin n)) (t : List (Action (Fin n)))
    (h : a.eff.var ≠ b.eff.var) :
    run s (a :: b :: t) = run s (b :: a :: t) := by
  simp only [run]
  rw [M13Core.step_comm s a b h]

/-- The same behind any prefix. -/
theorem run_swap_prefix (a b : Action (Fin n)) (h : a.eff.var ≠ b.eff.var)
    (σ τ : List (Action (Fin n))) (s : State (Fin n)) :
    run s (σ ++ a :: b :: τ) = run s (σ ++ b :: a :: τ) := by
  induction σ generalizing s with
  | nil => simpa using run_swap_adj s a b τ h
  | cons c σ' ih =>
      simp only [List.cons_append, run]
      exact ih (step s c)

/-- Swapping an adjacent `SwapOk` pair preserves applicability. -/
theorem valid_swap_adj (T : Task (Fin n)) (s : State (Fin n)) (a b : Action (Fin n))
    (t : List (Action (Fin n))) (h : SwapOk a b) :
    T.Valid s (a :: b :: t) → T.Valid s (b :: a :: t) := by
  obtain ⟨h1, h2, h3⟩ := h
  intro hv
  simp only [Task.Valid] at hv ⊢
  obtain ⟨ha, hpa, hb, hpb, hrest⟩ := hv
  exact ⟨hb, (M13Core.sat_step_other s a b.pre h2).1 hpb,
    ha, (M13Core.sat_step_other s b a.pre h3.symm).2 hpa,
    (M13Core.step_comm s a b h1).symm ▸ hrest⟩

/-- **The swap lemma**: an adjacent `SwapOk` pair may be swapped inside any plan, preserving
validity, the goal and the length. -/
theorem solves_swap_prefix (T : Task (Fin n)) (a b : Action (Fin n)) (h : SwapOk a b)
    (σ τ : List (Action (Fin n))) (hs : T.Solves (σ ++ a :: b :: τ)) :
    T.Solves (σ ++ b :: a :: τ) := by
  have h1 := h.1
  obtain ⟨hv, hg⟩ := hs
  have hvσ : T.Valid T.init σ :=
    ((Bounds.valid_append T T.init σ (a :: b :: τ)).1 hv).1
  have hvrest : T.Valid (run T.init σ) (a :: b :: τ) :=
    ((Bounds.valid_append T T.init σ (a :: b :: τ)).1 hv).2
  have hvrest' : T.Valid (run T.init σ) (b :: a :: τ) := valid_swap_adj T _ a b τ h hvrest
  refine ⟨(Bounds.valid_append T T.init σ (b :: a :: τ)).2 ⟨hvσ, hvrest'⟩, ?_⟩
  intro l hl
  rw [← run_swap_prefix a b h1 σ τ T.init]
  exact hg l hl

#print axioms Strips11.M2Swap.run_swap_prefix
#print axioms Strips11.M2Swap.solves_swap_prefix

/-! ### 2  The positional weight and the canonical form -/

/-- Positional weight of a plan: `Σ_i i * w (variable written by step i)`, started at index `k`. -/
def wsumFrom (w : Fin n → ℕ) (k : ℕ) : List (Action (Fin n)) → ℕ
  | [] => 0
  | a :: t => k * w a.eff.var + wsumFrom w (k + 1) t

/-- Positional weight of a plan. -/
def wsum (w : Fin n → ℕ) (π : List (Action (Fin n))) : ℕ := wsumFrom w 0 π

/-- **A swap of an adjacent pair strictly decreases the positional weight** when the later step
writes a heavier variable than the earlier one: the heavy weight moves one position to the left. -/
theorem wsumFrom_swap_lt (w : Fin n → ℕ) (a b : Action (Fin n))
    (hab : w a.eff.var < w b.eff.var) (σ τ : List (Action (Fin n))) :
    ∀ k : ℕ, wsumFrom w k (σ ++ b :: a :: τ) < wsumFrom w k (σ ++ a :: b :: τ) := by
  induction σ with
  | nil =>
      intro k
      simp only [List.nil_append, wsumFrom, Nat.succ_mul]
      omega
  | cons c σ' ih =>
      intro k
      simp only [List.cons_append, wsumFrom]
      have := ih (k + 1)
      omega

theorem wsum_swap_lt (w : Fin n → ℕ) (a b : Action (Fin n))
    (hab : w a.eff.var < w b.eff.var) (σ τ : List (Action (Fin n))) :
    wsum w (σ ++ b :: a :: τ) < wsum w (σ ++ a :: b :: τ) :=
  wsumFrom_swap_lt w a b hab σ τ 0

/-- **No improving swap**: every adjacent pair whose later step writes a strictly heavier variable
is blocked, i.e. linked by a guard/effect coincidence. -/
def NoImp (w : Fin n → ℕ) (π : List (Action (Fin n))) : Prop :=
  ∀ (σ τ : List (Action (Fin n))) (a b : Action (Fin n)), π = σ ++ a :: b :: τ →
    a.eff.var ≠ b.eff.var → w a.eff.var < w b.eff.var →
      a.eff.var = b.pre.var ∨ a.pre.var = b.eff.var

/-- **THE CANONICAL FORM.**  Every solving plan of minimal length can be replaced by one of the
same length and no larger positional weight in which no improving swap is left. -/
theorem exists_noImp (T : Task (Fin n)) (w : Fin n → ℕ) :
    ∀ (K : ℕ) (π : List (Action (Fin n))), wsum w π = K → T.Solves π →
      π.length = Witness.minLen T →
      ∃ π' : List (Action (Fin n)), T.Solves π' ∧ π'.length = Witness.minLen T ∧
        wsum w π' ≤ K ∧ NoImp w π' := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
      intro π hK hsol hlen
      by_cases h : ∃ (σ τ : List (Action (Fin n))) (a b : Action (Fin n)),
          π = σ ++ a :: b :: τ ∧ w a.eff.var < w b.eff.var ∧ SwapOk a b
      · obtain ⟨σ, τ, a, b, rfl, hlt, hsw⟩ := h
        have hsol' : T.Solves (σ ++ b :: a :: τ) := solves_swap_prefix T a b hsw σ τ hsol
        have hlen' : (σ ++ b :: a :: τ).length = Witness.minLen T := by
          rw [← hlen]; simp
        have hlt' : wsum w (σ ++ b :: a :: τ) < K := by
          rw [← hK]; exact wsum_swap_lt w a b hlt σ τ
        obtain ⟨π', hsol'', hlen'', hle, hno⟩ :=
          ih (wsum w (σ ++ b :: a :: τ)) hlt' (σ ++ b :: a :: τ) rfl hsol' hlen'
        exact ⟨π', hsol'', hlen'', le_trans hle (le_of_lt hlt'), hno⟩
      · push Not at h
        refine ⟨π, hsol, hlen, by rw [hK], ?_⟩
        intro σ τ a b heq hne hlt
        by_contra hcon
        push Not at hcon
        exact h σ τ a b heq hlt ⟨hne, hcon.1, hcon.2⟩

#print axioms Strips11.M2Swap.wsum_swap_lt

/-! ### 3  The counting corollary: the gate-free refeed law -/

/-- Adjacent steps write different variables.  True in every shortest plan
(`FlipProfile.head_not_write` through `adjDiff_of_prefInj`). -/
def AdjDiff : List (Action (Fin n)) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a.eff.var ≠ b.eff.var ∧ AdjDiff (b :: t)

/-- The canonical-form pair condition in list form. -/
def PairOk (w : Fin n → ℕ) : List (Action (Fin n)) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t =>
      ((a.eff.var ≠ b.eff.var → w a.eff.var < w b.eff.var →
        a.eff.var = b.pre.var ∨ a.pre.var = b.eff.var)) ∧ PairOk w (b :: t)

/-- Charge counter of a plan for the variable `v`: for every adjacent pair, whether the earlier
step READS `v` or WRITES the variable the later step reads. -/
def cntPairs (v : Fin n) : List (Action (Fin n)) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t =>
      (if a.pre.var = v then 1 else 0) + (if a.eff.var = b.pre.var then 1 else 0)
        + cntPairs v (b :: t)

/-- Prefix injectivity passes to the tail of a plan. -/
theorem prefInj_tail (s : State (Fin n)) (a : Action (Fin n)) (t : List (Action (Fin n)))
    (h : FlipProfile.PrefInj s (a :: t)) : FlipProfile.PrefInj (step s a) t := by
  intro i j hi hj heq
  have h' := h (i + 1) (j + 1) (by simp; omega) (by simp; omega)
    (by simp only [List.take_succ_cons, run]; exact heq)
  omega

/-- Distinct prefix states force adjacent steps to write different variables. -/
theorem adjDiff_of_prefInj (s : State (Fin n)) :
    ∀ (π : List (Action (Fin n))), FlipProfile.PrefInj s π → AdjDiff π
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: t, h =>
      ⟨FlipProfile.head_not_write h,
        adjDiff_of_prefInj (step s a) (b :: t) (prefInj_tail s a (b :: t) h)⟩

/-- `NoImp` in list form. -/
theorem pairOk_of_noImp (w : Fin n → ℕ) :
    ∀ (L : ℕ) (π : List (Action (Fin n))), π.length = L → NoImp w π → PairOk w π := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
      intro π hL h
      match π with
      | [] => trivial
      | [a] => trivial
      | a :: b :: t =>
          refine ⟨fun hne hlt => h [] t a b rfl hne hlt, ?_⟩
          exact ih (b :: t).length (by simp at hL ⊢; omega) (b :: t) rfl
            (fun σ τ a' b' heq hne hlt => h (a :: σ) τ a' b' (by simp [heq]) hne hlt)

/-- The one-pair arithmetic of the charge. -/
theorem head_ind_le (v : Fin n) (a b : Action (Fin n)) (hne : a.eff.var ≠ b.eff.var)
    (hp : a.eff.var ≠ b.eff.var → (if a.eff.var = v then 2 else 1) < (if b.eff.var = v then 2 else 1) →
      a.eff.var = b.pre.var ∨ a.pre.var = b.eff.var) :
    (if b.eff.var = v then 1 else 0) ≤
      (if a.pre.var = v then 1 else 0) + (if a.eff.var = b.pre.var then 1 else 0) := by
  by_cases hb : b.eff.var = v
  · rw [if_pos hb]
    by_cases ha : a.pre.var = v
    · rw [if_pos ha]; omega
    · rw [if_neg ha]
      have he : ¬ (a.eff.var = v) := fun h => hne (h.trans hb.symm)
      have hlt : (if a.eff.var = v then 2 else 1) < (if b.eff.var = v then 2 else 1) := by
        rw [if_neg he, if_pos hb]; omega
      rcases hp hne hlt with h1 | h1
      · rw [if_pos h1]
      · exact absurd (h1.trans hb) ha
  · rw [if_neg hb]; omega

/-- **The counting step**: in a plan with no adjacent equal writes and the canonical pair
condition, the number of `v`-writes is at most the charge count plus a free slot for the head. -/
theorem wcnt_le_cntPairs_aux (v : Fin n) :
    ∀ (a : Action (Fin n)) (t : List (Action (Fin n))), AdjDiff (a :: t) →
      PairOk (fun x => if x = v then 2 else 1) (a :: t) →
      M2Delta.wcnt (a :: t) v ≤ cntPairs v (a :: t) + (if a.eff.var = v then 1 else 0)
  | a, [], _, _ => by
      by_cases h : a.eff.var = v <;>
        simp [M2Delta.wcnt_nil, M2Delta.wcnt_cons', cntPairs, h]
  | a, b :: t, hnd, hp => by
      have ih := wcnt_le_cntPairs_aux v b t hnd.2 hp.2
      have hhead := head_ind_le v a b hnd.1 hp.1
      rw [M2Delta.wcnt_cons', cntPairs]
      calc M2Delta.wcnt (b :: t) v + (if a.eff.var = v then 1 else 0)
          ≤ (cntPairs v (b :: t) + (if b.eff.var = v then 1 else 0))
              + (if a.eff.var = v then 1 else 0) := Nat.add_le_add_right ih _
        _ ≤ (cntPairs v (b :: t) + ((if a.pre.var = v then 1 else 0)
              + (if a.eff.var = b.pre.var then 1 else 0))) + (if a.eff.var = v then 1 else 0) :=
            Nat.add_le_add_right (Nat.add_le_add_left hhead _) _
        _ = ((if a.pre.var = v then 1 else 0) + (if a.eff.var = b.pre.var then 1 else 0)
              + cntPairs v (b :: t)) + (if a.eff.var = v then 1 else 0) := by omega

/-- **THE GATE-FREE REFEED LAW.**  For every variable `v` there is a shortest plan in which every
write of `v` but at most one is charged to an adjacent pair whose earlier step either READS `v` or
WRITES the variable that the later step reads.  (`M2Delta.wcnt_le_source` is the special case with
one source per position and no gate; there the second class is a single variable.) -/
theorem exists_wcnt_le_cntPairs (T : Task (Fin n)) (v : Fin n) (hsol : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      M2Delta.wcnt π v ≤ 1 + cntPairs v π := by
  obtain ⟨π₀, hsol₀, hlen₀⟩ := Witness.minLen_spec hsol
  obtain ⟨π, hsol', hlen', -, hno⟩ := exists_noImp T (fun x => if x = v then 2 else 1)
    (wsum (fun x => if x = v then 2 else 1) π₀) π₀ rfl hsol₀ hlen₀
  have hpj : FlipProfile.PrefInj T.init π := FlipProfile.prefInj_of_shortest hsol' hlen'
  have hnd : AdjDiff π := adjDiff_of_prefInj T.init π hpj
  have hpk : PairOk (fun x => if x = v then 2 else 1) π :=
    pairOk_of_noImp (fun x => if x = v then 2 else 1) π.length π rfl hno
  rcases π with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact ⟨[], hsol', hlen', by simp [M2Delta.wcnt_nil, cntPairs]⟩
  · refine ⟨[a], hsol', hlen', ?_⟩
    by_cases h : a.eff.var = v <;>
      simp [M2Delta.wcnt_nil, M2Delta.wcnt_cons', cntPairs, h]
  · refine ⟨a :: b :: t, hsol', hlen', ?_⟩
    have h := wcnt_le_cntPairs_aux v a (b :: t) hnd hpk
    by_cases hx : a.eff.var = v
    · rw [M2Delta.wcnt_cons', cntPairs, if_pos hx] at h ⊢
      omega
    · rw [M2Delta.wcnt_cons', cntPairs, if_neg hx] at h ⊢
      omega

#print axioms Strips11.M2Swap.exists_wcnt_le_cntPairs
#print axioms Strips11.M2Swap.exists_noImp
#print axioms Strips11.M2Swap.pairOk_of_noImp
#print axioms Strips11.M2Swap.prefInj_tail
#print axioms Strips11.M2Swap.adjDiff_of_prefInj
#print axioms Strips11.M2Swap.head_ind_le
#print axioms Strips11.M2Swap.wcnt_le_cntPairs_aux
#print axioms Strips11.M2Swap.run_swap_adj
#print axioms Strips11.M2Swap.valid_swap_adj

end M2Swap
end Strips11
