/-
  **THE FIBER BOUND IS SHARP: `wcnt ≤ #chains + Σ laps`** (member m16, swarm smwdmdh36).

  `M7Chain.fiber_card_le` bounds each `(v, terminal)` fiber of writes by `D + 1` *assuming* every
  chain of the plan has at most `D` laps, and `M7Chain.wcnt_le_mul_of_laps` then gives
  `wcnt π v ≤ n·(D+1)`.  This file removes the "every chain" hypothesis and replaces the maximum by
  the *chain that carries the fiber*, which is what the proof actually uses:

  * `fiber_card_le_laps` — for the deepest step `i₀` of a `(v, terminal)` fiber,
        `#{writes of v ending in terminal t} ≤ 1 + laps π i₀`.
    No hypothesis on the rest of the plan (only that `i₀` is deepest in its own fiber).

  This is the sharp form: the value `D` is needed only at the `#chains` deepest steps, one per
  fiber, and *summed*, not maximised.  Consequently a proof of `PolyPlans` through this technology
  needs only
        ∃ c, ∀ NoSelf shortest π ∀ v,  Σ_{i deepest in its (v,·) fiber} laps π i ≤ c·n ,
  i.e. a bound on the SUM of laps along the profile-carrying chains, not on the maximum lap count —
  the latter is FALSE (see `LapCex.lean`: the record's engine at `n = 6` has 4 laps in every
  shortest plan, and the maximum grows linearly, `4,12,12,20,20,28,…` at `n = 6..12`).

  Quantitative data for the repaired target (computation, `.scratch/sumlaps.py`): on the engine
  family the worst-v sum `Σ laps` is `5,17,17,29,29,41,41,53` at `n = 6..13`, i.e. at most
  `6n` — bounded, while the max lap count is unbounded.  That is the difference between the
  false target and a live one.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`.
-/
import Strips11.M7Chain
import Strips11.P4nRoute

namespace Strips11
namespace M16Fiber

open Strips11.Justify

variable {n : ℕ}

/-- **THE SHARP FIBER BOUND.**  If `i₀` is the deepest step of its `(v, terminal)` fiber, then that
fiber has at most `1 + laps π i₀` elements.  (`M7Chain.fiber_card_le` is the special case where a
global lap bound `D` is available; here the bound is the local `laps π i₀`, so nothing is assumed
about the other chains.) -/
theorem fiber_card_le_laps {π : List (Action (Fin n))} {v : Fin n} {t : Fin π.length}
    {i₀ : Fin π.length}
    (hi₀pair : wvar π i₀ = v ∧ M7Chain.termOf π i₀ = t)
    (hmax : ∀ i : Fin π.length, wvar π i = v → M7Chain.termOf π i = t → lev π i ≤ lev π i₀) :
    (Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t)).card
      ≤ 1 + laps π i₀ := by
  classical
  set F := Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t) with hF
  rcases Finset.eq_empty_or_nonempty F with hemp | hne
  · rw [hemp]; simp
  have hmaxF : ∀ i ∈ F, lev π i ≤ lev π i₀ := by
    intro i hi
    have h := hi; rw [hF] at h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact hmax i h.1 h.2
  set S := Finset.univ.filter (fun k : Fin (lev π i₀) =>
    wvar π ((rIter π k.1 i₀).get (Option.isSome_iff_ne_none.mpr (lev_min π i₀ k.2))) = v) with hS
  have hcard : F.card ≤ S.card := by
    have hinj : Set.InjOn (fun i : Fin π.length => lev π i₀ - lev π i) ↑F := by
      intro i hi i' hi' heq
      have hiF : i ∈ F := by simpa using hi
      have hi'F : i' ∈ F := by simpa using hi'
      have hl : lev π i ≤ lev π i₀ := hmaxF i hiF
      have hl' : lev π i' ≤ lev π i₀ := hmaxF i' hi'F
      have hpair : wvar π i = v ∧ M7Chain.termOf π i = t := by
        have h := hiF; rw [hF] at h; simpa using h
      have hpair' : wvar π i' = v ∧ M7Chain.termOf π i' = t := by
        have h := hi'F; rw [hF] at h; simpa using h
      have heq' : lev π i₀ - lev π i = lev π i₀ - lev π i' := heq
      have hleveq : lev π i = lev π i' := by omega
      exact M7Chain.eq_of_same_term_lev (hpair.2.trans hpair'.2.symm) hleveq
    have hmaps : Set.MapsTo (fun i : Fin π.length => lev π i₀ - lev π i) ↑F
        ↑(S.image (fun k : Fin (lev π i₀) => k.1)) := by
      intro i hi
      have hiF : i ∈ F := by simpa using hi
      have hl : lev π i ≤ lev π i₀ := hmaxF i hiF
      have hpair : wvar π i = v ∧ M7Chain.termOf π i = t := by
        have h := hiF; rw [hF] at h; simpa using h
      have hlt : lev π i₀ - lev π i < lev π i₀ := by have := lev_pos π i; omega
      refine Finset.mem_image.mpr ⟨⟨lev π i₀ - lev π i, hlt⟩, ?_, rfl⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      have hri : rIter π (lev π i₀ - lev π i) i₀ = some i :=
        M7Chain.rIter_self_of_le (hpair.2.trans hi₀pair.2.symm) hl
      show wvar π ((rIter π (lev π i₀ - lev π i) i₀).get _) = v
      rw [M7Chain.Option.get_eq hri]
      exact hpair.1
    have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [Finset.card_image_of_injective _ (fun a b h => Fin.ext h)] at h1
  have hScard : S.card = (chainVars π i₀).count v := by
    rw [hS, ← M7Chain.count_ofFn_eq_card (fun k : Fin (lev π i₀) =>
      wvar π ((rIter π k.1 i₀).get (Option.isSome_iff_ne_none.mpr (lev_min π i₀ k.2)))) v]
    rfl
  have hfin : (chainVars π i₀).count v ≤ 1 + laps π i₀ := M7Chain.count_chainVars_le_laps π i₀ v
  omega

/-- **The profile bound in terms of the deepest chains only**: `wcnt π v` is at most the number of
chains plus the TOTAL laps along the deepest `(v, terminal)` chains.  So the fibre technology needs a
bound on a sum of laps, one per profile-carrying chain — not a bound on the maximum lap count. -/
theorem wcnt_le_terms_add_sum_laps {π : List (Action (Fin n))} {v : Fin n}
    {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) :
    M2Delta.wcnt π v ≤
      (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card
        + ∑ i ∈ G, laps π i := by
  classical
  set A := Finset.univ.filter (fun i : Fin π.length => wvar π i = v) with hA
  set T := Finset.univ.filter (fun t : Fin π.length => justR π t = none) with hT
  have hmaps : Set.MapsTo (M7Chain.termOf π) ↑A ↑T := by
    intro i _
    rw [hT]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact M7Chain.termOf_isTerm π i
  have hfib := Finset.card_eq_sum_card_fiberwise (f := M7Chain.termOf π) (s := A) (t := T) hmaps
  have hwc : M2Delta.wcnt π v = A.card := by rw [M7Chain.wcnt_eq_card, hA]
  rw [hwc, hfib]
  -- each fiber is bounded by `1 + laps` of the deepest element that `G` provides for it
  have hbound : ∀ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤
      1 + ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g := by
    intro t _
    rcases Finset.eq_empty_or_nonempty {a ∈ A | M7Chain.termOf π a = t} with hemp | hne
    · rw [hemp]; simp
    · obtain ⟨a₀, ha₀⟩ := hne
      rw [Finset.mem_filter] at ha₀
      obtain ⟨ha₀A, ha₀t⟩ := ha₀
      have ha₀w : wvar π a₀ = v := by rw [hA] at ha₀A; simpa using ha₀A
      obtain ⟨g, hgG, hgt⟩ := hcover a₀ ha₀w
      obtain ⟨hgw, hgmax⟩ := hmem g hgG
      have hgt' : M7Chain.termOf π g = t := hgt.trans ha₀t
      have hmaxg : ∀ i : Fin π.length, wvar π i = v → M7Chain.termOf π i = t →
          lev π i ≤ lev π g := by
        intro i hi hti
        exact hgmax i hi (by rw [hti, hgt'])
      have hsharp := fiber_card_le_laps (π := π) (v := v) (t := t) (i₀ := g) ⟨hgw, hgt'⟩ hmaxg
      have hfeq : {a ∈ A | M7Chain.termOf π a = t}
          = Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t) := by
        rw [hA]
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfeq]
      have hgmem : g ∈ G.filter (fun g => M7Chain.termOf π g = t) := by
        rw [Finset.mem_filter]; exact ⟨hgG, hgt'⟩
      have hle : laps π g ≤ ∑ g' ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g' :=
        Finset.single_le_sum (f := fun g => laps π g) (fun _ _ => Nat.zero_le _) hgmem
      omega
  have hsum : ∑ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤
      T.card + ∑ t ∈ T, ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g := by
    have h1 : ∑ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card
        ≤ ∑ t ∈ T, (1 + ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g) :=
      Finset.sum_le_sum hbound
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1
  -- collapse the double sum: every `g ∈ G` has its terminal in `T`, and terminals are unique
  have hcollapse : ∑ t ∈ T, ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g
      = ∑ g ∈ G, laps π g := by
    have hstep : ∀ t : Fin π.length, (∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), laps π g)
        = ∑ g ∈ G, if M7Chain.termOf π g = t then laps π g else 0 := by
      intro t
      rw [Finset.sum_filter]
    have hgT : ∀ g ∈ G, M7Chain.termOf π g ∈ T := by
      intro g _
      rw [hT]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact M7Chain.termOf_isTerm π g
    simp only [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    rw [Finset.sum_ite_eq T (M7Chain.termOf π g) (fun _ => laps π g)]
    exact if_pos (hgT g hg)
  rw [hcollapse] at hsum
  omega

/-- **Every shortest plan is justified** (pair deletion gives a reader between two consecutive
writes of the same variable). -/
theorem justified_of_shortest {n : ℕ} {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none := by
  intro i hn hj
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hsol hlen
  have hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ relocCount π →
      π.length ≤ π'.length := by
    intro π' hπ' _
    rw [hlen]
    exact Witness.minLen_le hπ'
  obtain ⟨k, h1, h2, h3⟩ :=
    exists_read_between (R := relocCount π) hsol le_rfl hmin hnoop hn
  have hex : ∃ m, i.1 < m ∧ m < nxt π i ∧ preAt π m = some (wvar π i) := ⟨k.1, h1, h2, h3⟩
  have hsome : (justR π i).isSome := justR_isSome hex
  rw [hj] at hsome
  simp at hsome

/-- **THE REPAIRED ROUTE TO `PolyPlans`.**  A bound on the *sum* of laps along the deepest chains
of the profile-carrying variables gives `PolyPlans`.  Concretely: if for every `NoSelf` shortest plan
`π` and every variable `v` one can point at a set `G` of deepest `v`-writers meeting every `(v,·)`
fiber with `Σ_{i∈G} laps π i ≤ c·n`, then `wcnt π v ≤ (c+1)·n` by
`wcnt_le_terms_add_sum_laps`, and `P4nRoute.polyPlans_of_noSelf_forall_const` closes `PolyPlans`.

Contrast with the (false) target of addendum 326: there `G` would have to consist of steps with
`laps ≤ D` for a constant `D`, uniformly.  Here only the SUM over `G` is bounded, one summand per
chain, which is what the fibre argument actually consumes. -/
theorem polyPlans_of_sum_laps (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, laps π i) ≤ c * n) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const (c + 1) (by omega) ?_
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hsol hlen v
  have h1 := wcnt_le_terms_add_sum_laps (π := π) (v := v) (G := G) hG hcov
  have h3 : (c + 1) * n = n + c * n := by ring
  have h2 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
    have h2a := card_terms_le_written π (justified_of_shortest hsol hlen)
    have h2b := card_written_le π
    omega
  omega

#print axioms fiber_card_le_laps
#print axioms wcnt_le_terms_add_sum_laps
#print axioms polyPlans_of_sum_laps

end M16Fiber
end Strips11
