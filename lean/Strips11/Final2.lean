/-
  **WHERE THE LAPS LIVE: the chain-level localisation of the profile problem, and the two
  polynomial weakenings of the standing targets**  (swarm `smwf8s5kq`, member m12).

  NOT a proof of `PolyPlans` and NOT a refutation.  Two things are delivered.

  ## 1. THE LAP LOCALISATION (new structural content)

  `M10Cycle` proved at the *variable* level that `> n` writes of `v` force a `Dep'`-cycle through
  `v`.  Here the same mechanism is carried out at the *chain* level and made quantitative:

      chainPos          : the `k`-th step of the justification chain through `i` (a total map
                          `Fin (lev π i) → Fin π.length`, because `rIter` is defined below `lev`)
      chainPos_inj      : the iterates of `justR` from one step are pairwise DISTINCT
      dep_cycle_of_repeat : two chain positions carrying the SAME variable exhibit a `Dep'`-cycle
                          through it (no shortness, no `NoSelf`, no task hypothesis — only
                          `T.Valid T.init π`)
      lev_le_n_add_cycPos : lev π i ≤ n + #{chain positions at `Dep'`-cyclic variables}
      laps_le_cycPos      : laps π i ≤ #{chain positions at `Dep'`-cyclic variables}
      lev_le_n_add_cycWrites : lev π i ≤ n + Σ_{u cyclic} wcnt π u
      lev_le_n_of_acyclicD'  : no `Dep'`-cycle at all ⟹ lev π i ≤ n  (consistency with
                          `M7Chain.wcnt_le_n_of_acyclicD'` and `M10Cycle.wcnt_le_n_of_noCycle`)

  The content of `laps_le_cycPos` is that the *laps of a chain are entirely supported by the
  variables of `Dep'`-cycles*: an off-cycle variable can occur at most once on a chain (a second
  occurrence is a closed `Dep'`-walk through it).  This is the sharp form of
  `Justify.lev_le_n_add_laps` (`lev ≤ n + laps`): it replaces the unconstrained `laps` by an
  explicit set of *positions*, which is what any charging argument must pay for.

  ## 2. THE POLYNOMIAL WEAKENINGS OF THE THREE STANDING TARGETS

  `Witness.PolyPlans` is `∃ p, IsPoly p ∧ …` (`Cost.lean`), and
  `Justify.PolyDepth`/`polyPlans_of_polyDepth` already record that ANY polynomial depth bound
  closes it.  The same observation applied to the two profile-shaped targets gives weaker
  hypotheses than the record's `c · n` forms:

      polyPlans_of_cyclic_bound (c k) :
        (∀ n ≥ 2, ∀ T, ∀ shortest π, ∀ v, `Dep'`-cyclic v → wcnt π v ≤ c·(n+1)^k)
          ⟹ Witness.PolyPlans
      polyPlans_of_sum_laps_poly (c k) :
        (∀ n ≥ 2, ∀ T, ∀ shortest π, ∀ v, ∃ G (deepest, fibre-covering) with
            Σ_{i∈G} laps π i ≤ c·(n+1)^k)  ⟹ Witness.PolyPlans

  * The first is weaker than the record's profile target `wcnt π v ≤ c·n` in two independent
    ways: off-cycle variables need nothing (they are already `≤ n`, `M10Cycle`), and the exponent
    is free.  The sharp constant `4` of `M8Gate.eng_writes_ge` is not needed to close
    `PolyPlans`; `n^3` on the cyclic variables would do.
  * The second is weaker than `M16Fiber.polyPlans_of_sum_laps` in the rate only.  The fibre
    argument consumes the sum solely through `wcnt π v ≤ #terms + Σ laps ≤ n + Σ laps`
    (`M16Fiber.wcnt_le_terms_add_sum_laps`), so the linear rate is unused.

  ## 3. WHAT IS *NOT* PROVED, stated so this is not overread

  No polynomial bound of any kind is proved here for a cyclic variable: the localisation says
  *which* positions carry the laps, not how many.  The engine family (`laps = 4n − 16`) shows the
  count is linear, so the localisation is TIGHT there and cannot be improved to a constant.

  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no `native_decide`, no
  `decide`.  Nothing here is copied into `lean/Strips11/`.
-/
import Strips11.M16Fiber
import Strips11.M10Cycle

set_option maxHeartbeats 800000

namespace Strips11
namespace Final2

open Strips11.Justify

variable {n : ℕ}

/-! ### §1  The position map of a justification chain -/

/-- The `k`-th step of the justification chain through `i`. -/
noncomputable def chainPos (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    Fin π.length :=
  (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))

theorem chainPos_spec (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    rIter π k.1 i = some (chainPos π i k) := by
  unfold chainPos
  exact (Option.some_get _).symm

theorem chainVars_eq_map (π : List (Action (Fin n))) (i : Fin π.length) :
    chainVars π i = List.ofFn (fun k : Fin (lev π i) => wvar π (chainPos π i k)) := by
  unfold chainVars chainPos
  rfl

/-- **The iterates of the justification map from a fixed step are pairwise distinct.** -/
theorem chainPos_inj (π : List (Action (Fin n))) (i : Fin π.length) :
    Function.Injective (chainPos π i) := by
  intro a b hab
  have ha := chainPos_spec π i a
  have hb := chainPos_spec π i b
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hsum : a.1 + (b.1 - a.1) = b.1 := by omega
    have h1 : rIter π (b.1 - a.1) (chainPos π i a) = some (chainPos π i a) := by
      have h := rIter_add π a.1 (b.1 - a.1) i
      rw [hsum, ha, hb] at h
      rw [← hab] at h
      exact h.symm
    have h2 := rIter_le (π := π) (b.1 - a.1) h1
    omega
  · have hsum : b.1 + (a.1 - b.1) = a.1 := by omega
    have h1 : rIter π (a.1 - b.1) (chainPos π i b) = some (chainPos π i b) := by
      have h := rIter_add π b.1 (a.1 - b.1) i
      rw [hsum, hb, ha] at h
      rw [hab] at h
      exact h.symm
    have h2 := rIter_le (π := π) (a.1 - b.1) h1
    omega

/-- **A repeat of a variable on a justification chain exhibits a `Dep'`-cycle through it.** -/
theorem dep_cycle_of_repeat {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i : Fin π.length} {a b : Fin (lev π i)} (hab : a.1 < b.1)
    (hrep : wvar π (chainPos π i a) = wvar π (chainPos π i b)) :
    Relation.TransGen (SelfRank.Dep' T) (wvar π (chainPos π i a)) (wvar π (chainPos π i a)) := by
  have ha := chainPos_spec π i a
  have hb := chainPos_spec π i b
  have hk : 0 < b.1 - a.1 := by omega
  have hsum : a.1 + (b.1 - a.1) = b.1 := by omega
  have h1 : rIter π (b.1 - a.1) (chainPos π i a) = some (chainPos π i b) := by
    have h := rIter_add π a.1 (b.1 - a.1) i
    rw [hsum, ha, hb] at h
    exact h.symm
  have h2 := M10Cycle.transGen_of_rIter hval (b.1 - a.1) hk h1
  rw [← hrep] at h2
  exact h2

/-! ### §2  The cyclic variables -/

/-- The variables lying on a `Dep'`-cycle. -/
noncomputable def cyclicSet (T : Task (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => Relation.TransGen (SelfRank.Dep' T) v v)

theorem mem_cyclicSet {T : Task (Fin n)} {v : Fin n} :
    v ∈ cyclicSet T ↔ Relation.TransGen (SelfRank.Dep' T) v v := by
  classical
  simp [cyclicSet]

/-- The positions of the chain through `i` that carry a `Dep'`-cyclic variable. -/
noncomputable def cycPos (T : Task (Fin n)) (π : List (Action (Fin n))) (i : Fin π.length) :
    Finset (Fin (lev π i)) := by
  classical
  exact Finset.univ.filter (fun k => wvar π (chainPos π i k) ∈ cyclicSet T)

/-- The positions of the chain through `i` that carry a non-cyclic variable. -/
noncomputable def acycPos (T : Task (Fin n)) (π : List (Action (Fin n))) (i : Fin π.length) :
    Finset (Fin (lev π i)) := by
  classical
  exact Finset.univ.filter (fun k => wvar π (chainPos π i k) ∉ cyclicSet T)

theorem cycPos_add_acycPos {T : Task (Fin n)} {π : List (Action (Fin n))} (i : Fin π.length) :
    (cycPos T π i).card + (acycPos T π i).card = lev π i := by
  classical
  have h1 : (cycPos T π i) ∪ (acycPos T π i) = Finset.univ := by
    ext k
    simp only [cycPos, acycPos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases h : wvar π (chainPos π i k) ∈ cyclicSet T <;> simp [h]
  have h2 : Disjoint (cycPos T π i) (acycPos T π i) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [cycPos, acycPos, Finset.mem_filter] at hk hk'
    exact hk'.2 hk.2
  have h3 := Finset.card_union_of_disjoint h2
  rw [h1] at h3
  have h4 : (Finset.univ : Finset (Fin (lev π i))).card = lev π i := by simp
  omega

/-- **LOCALISATION OF LAPS.**  Every off-cycle position of a chain carries a *distinct* variable,
so the chain length is at most `n` plus the number of positions at cyclic variables. -/
theorem lev_le_n_add_cycPos {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (i : Fin π.length) :
    lev π i ≤ n + (cycPos T π i).card := by
  classical
  have hinj : Set.InjOn (fun k : Fin (lev π i) => wvar π (chainPos π i k))
      ↑(acycPos T π i) := by
    intro k hk k' hk' heq
    have heq' : wvar π (chainPos π i k) = wvar π (chainPos π i k') := heq
    have hk2 : k ∈ acycPos T π i := hk
    have hk2' : k' ∈ acycPos T π i := hk'
    simp only [acycPos, Finset.mem_filter] at hk2 hk2'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hk2.2 (mem_cyclicSet.mpr (dep_cycle_of_repeat hval hlt heq'))
    · refine hk2.2 ?_
      rw [heq']
      exact mem_cyclicSet.mpr (dep_cycle_of_repeat hval hlt heq'.symm)
  have hcard : (acycPos T π i).card ≤ n := by
    have himg : ((acycPos T π i).image (fun k => wvar π (chainPos π i k))).card
        = (acycPos T π i).card := Finset.card_image_of_injOn hinj
    rw [← himg]
    have hle := Finset.card_le_card (Finset.subset_univ
      ((acycPos T π i).image (fun k => wvar π (chainPos π i k))))
    simpa using hle
  have h := cycPos_add_acycPos (T := T) (π := π) i
  omega

/-- **THE LAP LOCALISATION.**  The number of laps of a chain is at most the number of its
positions that carry a `Dep'`-cyclic variable: repeats can only happen off the independent set of
non-cyclic variables.  This is the sharp form of `Justify.lev_le_n_add_laps` in which the laps are
*paid for* by cyclic positions. -/
theorem laps_le_cycPos {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (i : Fin π.length) :
    laps π i ≤ (cycPos T π i).card := by
  classical
  have hinj : Set.InjOn (fun k : Fin (lev π i) => wvar π (chainPos π i k))
      ↑(acycPos T π i) := by
    intro k hk k' hk' heq
    have heq' : wvar π (chainPos π i k) = wvar π (chainPos π i k') := heq
    have hk2 : k ∈ acycPos T π i := hk
    have hk2' : k' ∈ acycPos T π i := hk'
    simp only [acycPos, Finset.mem_filter] at hk2 hk2'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hk2.2 (mem_cyclicSet.mpr (dep_cycle_of_repeat hval hlt heq'))
    · refine hk2.2 ?_
      rw [heq']
      exact mem_cyclicSet.mpr (dep_cycle_of_repeat hval hlt heq'.symm)
  -- the non-cyclic positions inject into the set of distinct chain variables
  have himgcard : ((acycPos T π i).image (fun k => wvar π (chainPos π i k))).card
      = (acycPos T π i).card := Finset.card_image_of_injOn hinj
  have hsub : ((acycPos T π i).image (fun k => wvar π (chainPos π i k)))
      ⊆ (chainVars π i).toFinset := by
    intro v hv
    obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hv
    rw [List.mem_toFinset, chainVars_eq_map, List.mem_ofFn]
    exact ⟨k, rfl⟩
  have hle : (acycPos T π i).card ≤ (chainVars π i).dedup.length := by
    rw [← himgcard, ← List.card_toFinset]
    exact Finset.card_le_card hsub
  have hsum := cycPos_add_acycPos (T := T) (π := π) i
  have hlaps : laps π i = lev π i - (chainVars π i).dedup.length := rfl
  omega

/-- **The chain length is at most `n` plus the writes of cyclic variables in the chain.** -/
theorem lev_le_n_add_cycWrites {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (i : Fin π.length) :
    lev π i ≤ n + ∑ u ∈ cyclicSet T, M2Delta.wcnt π u := by
  classical
  have himgcard : ((cycPos T π i).image (chainPos π i)).card = (cycPos T π i).card :=
    Finset.card_image_of_injective _ (chainPos_inj π i)
  have hsub : ((cycPos T π i).image (chainPos π i))
      ⊆ Finset.univ.filter (fun j : Fin π.length => wvar π j ∈ cyclicSet T) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hk2 : k ∈ cycPos T π i := hk
    simp only [cycPos, Finset.mem_filter] at hk2
    exact hk2.2
  have hmaps : Set.MapsTo (wvar π)
      ↑(Finset.univ.filter (fun j : Fin π.length => wvar π j ∈ cyclicSet T))
      ↑(cyclicSet T) := by
    intro j hj
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hj
  have hfib := Finset.card_eq_sum_card_fiberwise (f := wvar π)
    (s := Finset.univ.filter (fun j : Fin π.length => wvar π j ∈ cyclicSet T))
    (t := cyclicSet T) hmaps
  have hterm : ∀ b ∈ cyclicSet T,
      (Finset.univ.filter (fun j : Fin π.length => wvar π j ∈ cyclicSet T)).filter
        (fun a => wvar π a = b) = Finset.univ.filter (fun j : Fin π.length => wvar π j = b) := by
    intro b hb
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨by rw [h]; exact hb, h⟩
  have hsum : (Finset.univ.filter (fun j : Fin π.length => wvar π j ∈ cyclicSet T)).card
      = ∑ u ∈ cyclicSet T, M2Delta.wcnt π u := by
    rw [hfib]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [hterm b hb, M7Chain.wcnt_eq_card]
  have h1 := lev_le_n_add_cycPos (T := T) (π := π) hval i
  have h2 : (cycPos T π i).card ≤ ∑ u ∈ cyclicSet T, M2Delta.wcnt π u := by
    rw [← himgcard]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hsum)
  omega

/-- **Consistency: with no `Dep'`-cycle at all, every chain is short (`lev ≤ n`).**  This is the
chain-level mechanism behind `M10Cycle.wcnt_le_n_of_noCycle` and
`M7Chain.wcnt_le_n_of_acyclicD'`. -/
theorem lev_le_n_of_acyclicD' {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hac : SelfRank.AcyclicD' T) (hval : T.Valid T.init π) (i : Fin π.length) :
    lev π i ≤ n := by
  classical
  have hZ : cyclicSet T = ∅ := by
    ext v
    rw [mem_cyclicSet]
    simp [hac v]
  have h := lev_le_n_add_cycPos (T := T) (π := π) hval i
  have h0 : cycPos T π i = ∅ := by
    ext k
    simp [cycPos, hZ]
  rw [h0] at h
  simpa using h

/-! ### §3  The polynomial form of the form `p n = c (n+1)^k + n + 2` -/

theorem isPoly_form (c k : ℕ) :
    Witness.IsPoly (fun m => c * (m + 1) ^ k + m + 2) := by
  refine ⟨c + 3, k + 1, fun m => ?_⟩
  have hA : (m + 1) ^ k ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : 1 ≤ (m + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hC : m ≤ (m + 1) ^ (k + 1) := by
    have h2 : (m + 1) ^ 1 ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (m + 1) ^ 1 = m + 1 := pow_one _
    omega
  nlinarith [hA, hB, hC, Nat.mul_le_mul_left c hA]

/-- The small-`n` end of both profile routes: for `n ≤ 1` a shortest plan has length at most `1`. -/
theorem wcnt_le_small {T : Task (Fin n)} (hsol : T.Solvable) {π : List (Action (Fin n))}
    (hlen : π.length = Witness.minLen T) (v : Fin n) (hn : n ≤ 1) :
    M2Delta.wcnt π v ≤ 1 := by
  have hb := ClassMax.minLen_le_two_pow_sub_one T hsol
  have hw : M2Delta.wcnt π v ≤ π.length :=
    List.length_filter_le (fun a : Action (Fin n) => a.eff.var = v) π
  have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn
  omega

/-! ### §4  TARGET WEAKENING (a): a polynomial profile bound on the `Dep'`-CYCLIC variables only -/

/-- **THE CYCLIC-ONLY PROFILE TARGET.**  Off-cycle variables are already `1`-linear
(`M10Cycle.wcnt_le_n_of_noCycle`), so the whole profile problem lives on the variables that lie on a
`Dep'`-cycle.  This theorem says that on those, **any polynomial** bound suffices: it is enough to
show `wcnt π v ≤ c * (n+1)^k` for cyclic `v`, with no constraint on the exponent and no attempt at
the sharp linear constant.  (The record's target `wcnt π v ≤ 4 n` is the case `k = 1`, all
variables.) -/
theorem polyPlans_of_cyclic_bound (c k : ℕ)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ (T : Task (Fin n)), M2Delta.NoSelf T →
      ∀ (π : List (Action (Fin n))), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        Relation.TransGen (SelfRank.Dep' T) v v → M2Delta.wcnt π v ≤ c * (n + 1) ^ k) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun m => c * (m + 1) ^ k + m + 2, isPoly_form c k, fun n T hsol => ?_⟩
  by_cases hn : 2 ≤ n
  · -- the `∀`-plan form on the self-free class, at the uniform bound `c(n+1)^k + n`
    have hleft : ∀ (T : Task (Fin n)), M2Delta.NoSelf T →
        ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
          M2Delta.wcnt π v ≤ c * (n + 1) ^ k + n := by
      intro T hT π hπ hlen v
      by_cases hv : Relation.TransGen (SelfRank.Dep' T) v v
      · have h1 := h n hn T hT π hπ hlen v hv
        omega
      · have h2 := M10Cycle.wcnt_le_n_of_noCycle (T := T) (π := π) hπ.1
          (M16Fiber.justified_of_shortest hπ hlen) hv
        omega
    have hright := (M6SelfFree.profile_selfFree hn (fun _ => c * (n + 1) ^ k + n)).1 hleft
    obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    show M2Delta.wcnt π v ≤ c * (n + 1) ^ k + n + 2
    have := hright T π hπ hlen v
    omega
  · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    show M2Delta.wcnt π v ≤ c * (n + 1) ^ k + n + 2
    have h1 := wcnt_le_small (n := n) hsol hlen v (by omega)
    omega

/-! ### §5  TARGET WEAKENING (b): the sum-of-laps target at any polynomial rate -/

/-- **THE SUM-OF-LAPS TARGET, AT ANY POLYNOMIAL RATE.**  `M16Fiber.polyPlans_of_sum_laps` needs
`Σ_{i ∈ G} laps π i ≤ c * n`.  The fibre argument (`M16Fiber.wcnt_le_terms_add_sum_laps`) only ever
uses the sum through `wcnt π v ≤ #terms + Σ laps ≤ n + Σ laps`, so **any** polynomial bound on the
same sum gives `PolyPlans` — the linear rate and the constant are not needed. -/
theorem polyPlans_of_sum_laps_poly (c k : ℕ)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ (T : Task (Fin n)), M2Delta.NoSelf T →
      ∀ (π : List (Action (Fin n))), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v →
            ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, laps π i) ≤ c * (n + 1) ^ k) :
    Witness.PolyPlans := by
  rw [FlipProfile.polyPlans_iff_profile]
  refine ⟨fun m => c * (m + 1) ^ k + m + 2, isPoly_form c k, fun n T hsol => ?_⟩
  by_cases hn : 2 ≤ n
  · have hleft : ∀ (T : Task (Fin n)), M2Delta.NoSelf T →
        ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
          M2Delta.wcnt π v ≤ c * (n + 1) ^ k + n := by
      intro T hT π hπ hlen v
      obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hπ hlen v
      have h1 := M16Fiber.wcnt_le_terms_add_sum_laps (π := π) (v := v) (G := G) hG hcov
      have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
        have h2a := card_terms_le_written π (M16Fiber.justified_of_shortest hπ hlen)
        have h2b := card_written_le π
        omega
      omega
    have hright := (M6SelfFree.profile_selfFree hn (fun _ => c * (n + 1) ^ k + n)).1 hleft
    obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    show M2Delta.wcnt π v ≤ c * (n + 1) ^ k + n + 2
    have := hright T π hπ hlen v
    omega
  · obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hsol
    refine ⟨π, hπ, hlen, fun v => ?_⟩
    show M2Delta.wcnt π v ≤ c * (n + 1) ^ k + n + 2
    have h1 := wcnt_le_small (n := n) hsol hlen v (by omega)
    omega

/-! ### §6  The audit of §1–§5 -/

#print axioms chainPos_inj
#print axioms dep_cycle_of_repeat
#print axioms cycPos_add_acycPos
#print axioms lev_le_n_add_cycPos
#print axioms laps_le_cycPos
#print axioms lev_le_n_add_cycWrites
#print axioms lev_le_n_of_acyclicD'
#print axioms isPoly_form
#print axioms wcnt_le_small
#print axioms polyPlans_of_cyclic_bound
#print axioms polyPlans_of_sum_laps_poly

/-! ### §7  Two helpers for the polynomial packagings -/

/-- `m ↦ m + c (m+1)^k` is polynomial. -/
theorem isPoly_form_add (c k : ℕ) :
    Witness.IsPoly (fun m => m + c * (m + 1) ^ k) := by
  refine ⟨c + 1, k + 1, fun m => ?_⟩
  have hA : (m + 1) ^ k ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : 1 ≤ (m + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hC : m ≤ (m + 1) ^ (k + 1) := by
    have h2 : (m + 1) ^ 1 ≤ (m + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (m + 1) ^ 1 = m + 1 := pow_one _
    omega
  nlinarith [hA, hB, hC, Nat.mul_le_mul_left c hA]

/-- The justification depth of a solvable task is at most its shortest plan length. -/
theorem justDepth_le_minLen {T : Task (Fin n)} (hT : T.Solvable) :
    justDepth T ≤ Witness.minLen T := by
  obtain ⟨π, _hsol, hlen, _hjust, hdep⟩ := justDepth_spec T hT
  have h := depth_le_length π
  omega

/-- For `n ≤ 1` a shortest plan has length at most `1`. -/
theorem minLen_le_one {T : Task (Fin n)} (hT : T.Solvable) (hn : n ≤ 1) :
    Witness.minLen T ≤ 1 := by
  have hb := ClassMax.minLen_le_two_pow_sub_one T hT
  have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn
  omega

/-- For `n ≤ 1` a shortest plan has length at most `n`. -/
theorem minLen_le_n_of_le_one {T : Task (Fin n)} (hT : T.Solvable) (hn : n ≤ 1) :
    Witness.minLen T ≤ n := by
  have h0 : n = 0 ∨ n = 1 := by omega
  rcases h0 with h | h
  · subst h
    have hb := ClassMax.minLen_le_two_pow_sub_one T hT
    simpa using hb
  · subst h
    exact minLen_le_one hT le_rfl

/-! ### §8  TARGET WEAKENING (c): the max-lap target at any polynomial rate -/

/-- **THE MAX-LAP TARGET AT ANY POLYNOMIAL RATE.**  The *constant* lap bound is refuted fifteen
ways (`laps = 4n − 16` on the engine), but `Justify.polyPlans_of_lapBound` shows that a LINEAR lap
bound suffices.  Here is what the arithmetic actually gives: **any polynomial** lap bound suffices,
because `depth ≤ n + laps` and `π.length ≤ n * depth`. -/
theorem polyPlans_of_laps_poly (c k : ℕ)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ (T : Task (Fin n)), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
        (∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) ∧
        (∀ i : Fin π.length, laps π i ≤ c * (n + 1) ^ k)) :
    Witness.PolyPlans := by
  refine Justify.polyPlans_of_polyDepth ⟨fun m => m + c * (m + 1) ^ k, isPoly_form_add c k,
    fun n T hT => ?_⟩
  show justDepth T ≤ n + c * (n + 1) ^ k
  by_cases hn : 2 ≤ n
  · obtain ⟨π, hsol, hlen, hjust, hlap⟩ := h n hn T hT
    have h1 := Justify.justDepth_le_depth hT hsol hlen hjust
    have h2 := Justify.depth_le_n_add π (c * (n + 1) ^ k) hlap
    omega
  · have h1 := justDepth_le_minLen hT
    have h2 := minLen_le_n_of_le_one hT (by omega)
    omega

/-! ### §9  TARGET WEAKENING (d): a NEW sufficient condition from the localisation -/

/-- **A new sufficient condition: the total number of writes at `Dep'`-cyclic variables is linear.**
Every justification chain then has `lev ≤ n + Σ_{cyclic u} wcnt u ≤ n + C(n+1)`
(`lev_le_n_add_cycWrites`), so the depth — and hence the plan length, `≤ n · depth` — is polynomial.

This is NOT a consequence of the profile bound (`wcnt ≤ c n` for all `v` only gives
`Σ_cyclic ≤ c n²`) and implying it was never claimed; it is the statement the localisation actually
supports.  Measured exactly (all shortest plans, `cycwrites.py`): on the engine family
`Σ_cyclic = 10⌈L/2⌉ + 5` at `n = 5 + L`, i.e. `5n + O(1)` — the hypothesis holds with `C = 7`
(`Σ_cyclic/n ≤ 6.82` at `n = 11`), and on `Path6`/`Path7` it is `39 = 6.5n` and `49 = 7.0n`.  On the
asymptotic long-path family, where every variable is cyclic and `minLen ≈ 0.8 n²`, it fails, so this
is a class-level sufficient condition, not a route to `PolyPlans`. -/
theorem polyPlans_of_cycWrites_bound (C : ℕ)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ (T : Task (Fin n)) (π : List (Action (Fin n))),
      T.Solves π → π.length = Witness.minLen T →
        (∑ u ∈ cyclicSet T, M2Delta.wcnt π u) ≤ C * (n + 1)) :
    Witness.PolyPlans := by
  have hpoly : Witness.IsPoly (fun m => m + C * (m + 1)) := by
    have h := isPoly_form_add C 1
    simpa using h
  refine Justify.polyPlans_of_polyDepth ⟨fun m => m + C * (m + 1), hpoly, fun n T hT => ?_⟩
  show justDepth T ≤ n + C * (n + 1)
  by_cases hn : 2 ≤ n
  · obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
    have h1 := Justify.justDepth_le_depth hT hsol hlen hjust
    have h2 : depth π ≤ n + ∑ u ∈ cyclicSet T, M2Delta.wcnt π u :=
      Finset.sup_le (fun i _ => lev_le_n_add_cycWrites (T := T) (π := π) hsol.1 i)
    have h3 := h n hn T π hsol hlen
    omega
  · have h1 := justDepth_le_minLen hT
    have h2 := minLen_le_n_of_le_one hT (by omega)
    omega

#print axioms isPoly_form_add
#print axioms justDepth_le_minLen
#print axioms minLen_le_one
#print axioms minLen_le_n_of_le_one
#print axioms polyPlans_of_laps_poly
#print axioms polyPlans_of_cycWrites_bound

/-! ### §11  The four target statements, printed -/

#check @polyPlans_of_cyclic_bound
#check @polyPlans_of_sum_laps_poly
#check @polyPlans_of_laps_poly
#check @polyPlans_of_cycWrites_bound

end Final2
end Strips11
/-! ### §10  Citation audit — every tree lemma used, by qualified name -/

#check @Strips11.Justify.rIter
#check @Strips11.Justify.rIter_add
#check @Strips11.Justify.rIter_le
#check @Strips11.Justify.rIter_inj
#check @Strips11.Justify.lev
#check @Strips11.Justify.lev_min
#check @Strips11.Justify.lev_le_n_add_laps
#check @Strips11.Justify.chainVars
#check @Strips11.Justify.laps
#check @Strips11.Justify.exists_shortest_justified
#check @Strips11.Justify.length_le_n_mul_depth
#check @Strips11.Justify.card_terms_le
#check @Strips11.Justify.card_terms_le_written
#check @Strips11.Justify.card_written_le
#check @Strips11.M10Cycle.transGen_of_rIter
#check @Strips11.M10Cycle.wcnt_le_n_of_noCycle
#check @Strips11.M7Chain.wcnt_eq_card
#check @Strips11.M7Chain.termOf
#check @Strips11.M16Fiber.wcnt_le_terms_add_sum_laps
#check @Strips11.M16Fiber.polyPlans_of_sum_laps
#check @Strips11.FlipProfile.polyPlans_iff_profile
#check @Strips11.P4nRoute.polyPlans_of_noSelf_forall_const
#check @Strips11.SelfRank.Dep'
#check @Strips11.SelfRank.AcyclicD'
#check @Strips11.M2Delta.wcnt
#check @Strips11.Justify.polyPlans_of_lapBound
#check @Strips11.Justify.polyPlans_of_polyDepth
#check @Strips11.Witness.PolyPlans

