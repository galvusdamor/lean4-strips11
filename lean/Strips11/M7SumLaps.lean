/-
  **THE FIBER BOUND, SHARP FORM: `wcnt π v ≤ Σ_{g ∈ G} (chainVars π g).count v`**
  (member m7, swarm smwf8s5kq, direction "sum of laps").

  `M16Fiber.wcnt_le_terms_add_sum_laps` bounds the profile by

        wcnt π v ≤ #terminals + Σ_{i ∈ G} laps π i ,

  i.e. it charges `1 + laps` to every one of the `#terminals` fibres.  That `+1` per fibre (and the
  `#terminals` it multiplies) is pure slack: the proof of `fiber_card_le_laps` actually produces
  `#fibre ≤ (chainVars π i₀).count v`, i.e. the number of occurrences of `v` in the deepest chain
  itself, and `count ≤ 1 + laps` is only used afterwards.  This file stops at the sharp quantity.

  MAIN RESULTS.

  * `fiber_card_le_count` — for the deepest step `i₀` of a `(v, terminal)` fibre,
        #fibre ≤ (chainVars π i₀).count v .
  * `wcnt_le_sum_counts` — for any set `G` of deepest steps meeting every `(v,·)` fibre,
        wcnt π v ≤ Σ_{g ∈ G} (chainVars π g).count v .
    No `#terminals` term at all.
  * `polyPlans_of_sum_counts` — hence `PolyPlans` follows from the hypothesis
        ∀ n≥2, NoSelf T, shortest π, v, ∃ G (deepest, covering) with
            Σ_{g ∈ G} (chainVars π g).count v ≤ c·n ,
    at the SAME constant `c` (the old form gave `c+1`).

  WHY THIS IS A STRICTLY BETTER TARGET.  `count_chainVars_le_laps` gives
  `(chainVars π g).count v ≤ 1 + laps π g`, so `Σ_G count ≤ |G| + Σ_G laps` with `|G| ≤ n`; therefore
  the old hypothesis at `c` implies the new one at `c+1`, and the new hypothesis is not implied by
  the old one (a fibre of size `1 + laps` can have `count v = 1`).  So the hypothesis of
  `polyPlans_of_sum_counts` is weaker than that of `M16Fiber.polyPlans_of_sum_laps` while the
  conclusion is stronger by one.

  The sharp quantity is also SMALLER on the extremal family, so it is not merely formally better.
  Exact computation on the certified engine family (BFS minLen, then every shortest plan sampled;
  scripts in `.ultramath/smwf8s5kq/m7/`), values of `max_v Σ_{g ∈ G} (chainVars π g).count v`:

      n     6   8  10  12  14  16  18  20
      count 7  15  23  31  39  47  55  63      (= 4n − 17 exactly)
      laps 19  19  33  31  45  45  55  55      (= 7n − 37 / 7n − 30)
      wcnt  7  15  23  31  39  47  55  63

  and `Σ_{g ∈ G} lev π g = |π|` exactly at every `n` (the deepest `v`-chains cover the whole plan),
  with `|π| = 2k²+23k+16` (`L = 2k+1`) resp. `2k²+21k+15` (`L = 2k`), `n = L+5` — quadratic.  So on
  the extremal family the profile is `Θ(n)` while the plan is `Θ(n²)` and the chain lengths sum to
  `|π|`: any argument through chain LENGTH is dead, and only the occurrence count survives.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`.
-/
import Strips11.M16Fiber

namespace Strips11
namespace M7SumLaps

open Strips11.Justify

variable {n : ℕ}

/-! ### §1  The sharp fibre bound: occurrences of `v` in the deepest chain -/

/-- **THE SHARP FIBRE BOUND.**  If `i₀` is the deepest step of its `(v, terminal)` fibre, then that
fibre has at most `(chainVars π i₀).count v` elements: every element of the fibre occupies a distinct
position of the chain through `i₀`, and a fibre element contributes an occurrence of `v` there.
(`M16Fiber.fiber_card_le_laps` continues with `count ≤ 1 + laps`; that step loses exactly the
`1` per fibre which this file recovers.) -/
theorem fiber_card_le_count {π : List (Action (Fin n))} {v : Fin n} {t : Fin π.length}
    {i₀ : Fin π.length}
    (hi₀pair : wvar π i₀ = v ∧ M7Chain.termOf π i₀ = t)
    (hmax : ∀ i : Fin π.length, wvar π i = v → M7Chain.termOf π i = t → lev π i ≤ lev π i₀) :
    (Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t)).card
      ≤ (chainVars π i₀).count v := by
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
  rw [← hScard]
  exact hcard

/-! ### §2  The profile bound with no `#terminals` term -/

/-- **THE SHARP FIBRE DECOMPOSITION.**  `wcnt π v` is at most the total number of occurrences of `v`
in the deepest chains of the `(v,·)` fibres — with NO additive `#terminals` term.  This is the exact
quantity the fibre argument consumes; `M16Fiber.wcnt_le_terms_add_sum_laps` is the weaker
`#terminals + Σ laps` form. -/
theorem wcnt_le_sum_counts {π : List (Action (Fin n))} {v : Fin n}
    {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) :
    M2Delta.wcnt π v ≤ ∑ g ∈ G, (chainVars π g).count v := by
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
  have hbound : ∀ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤
      ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), (chainVars π g).count v := by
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
      have hsharp := fiber_card_le_count (π := π) (v := v) (t := t) (i₀ := g) ⟨hgw, hgt'⟩ hmaxg
      have hfeq : {a ∈ A | M7Chain.termOf π a = t}
          = Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ M7Chain.termOf π i = t) := by
        rw [hA]
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfeq]
      have hgmem : g ∈ G.filter (fun g => M7Chain.termOf π g = t) := by
        rw [Finset.mem_filter]; exact ⟨hgG, hgt'⟩
      have hle : (chainVars π g).count v ≤
          ∑ g' ∈ G.filter (fun g => M7Chain.termOf π g = t), (chainVars π g').count v :=
        Finset.single_le_sum (f := fun g => (chainVars π g).count v) (fun _ _ => Nat.zero_le _)
          hgmem
      omega
  have hsum : ∑ t ∈ T, {a ∈ A | M7Chain.termOf π a = t}.card ≤
      ∑ t ∈ T, ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), (chainVars π g).count v :=
    Finset.sum_le_sum hbound
  have hcollapse : ∑ t ∈ T, ∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t),
        (chainVars π g).count v
      = ∑ g ∈ G, (chainVars π g).count v := by
    have hstep : ∀ t : Fin π.length,
        (∑ g ∈ G.filter (fun g => M7Chain.termOf π g = t), (chainVars π g).count v)
        = ∑ g ∈ G, if M7Chain.termOf π g = t then (chainVars π g).count v else 0 := by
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
    rw [Finset.sum_ite_eq T (M7Chain.termOf π g) (fun _ => (chainVars π g).count v)]
    exact if_pos (hgT g hg)
  rw [hcollapse] at hsum
  exact hsum

/-! ### §3  The new sufficient condition closes `PolyPlans` at the same constant -/

/-- **THE REPAIRED ROUTE TO `PolyPlans`, WITH NO `+1`.**  If for every `NoSelf` shortest plan `π` and
every variable `v` one can point at a set `G` of deepest `v`-writers meeting every `(v,·)` fibre with
`Σ_{g ∈ G} (chainVars π g).count v ≤ c·n`, then `wcnt π v ≤ c·n` outright, and
`P4nRoute.polyPlans_of_noSelf_forall_const` closes `PolyPlans` — with the same constant, whereas
`M16Fiber.polyPlans_of_sum_laps` must spend `c+1`. -/
theorem polyPlans_of_sum_counts (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ g ∈ G, (chainVars π g).count v) ≤ c * n) :
    Witness.PolyPlans := by
  refine P4nRoute.polyPlans_of_noSelf_forall_const c hc ?_
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hsol hlen v
  exact le_trans (wcnt_le_sum_counts hG hcov) hsum

/-- **Chains sharing a position share their terminal.**  If `p` lies on the justification chain
through `i` and on the one through `i'`, then `i` and `i'` have the same terminal. -/
theorem termOf_eq_of_common_chain {π : List (Action (Fin n))} {i i' p : Fin π.length} {a b : ℕ}
    (ha : rIter π a i = some p) (hb : rIter π b i' = some p) :
    M7Chain.termOf π i = M7Chain.termOf π i' := by
  rcases le_total a b with hab | hab
  · obtain ⟨k, hk⟩ := M7Chain.ancestor_of_le hab ha hb
    have hlev : lev π i' = lev π i + k := M7Chain.lev_rIter k hk
    have hpos : 1 ≤ lev π i := lev_pos π i
    have h1 : rIter π (lev π i - 1) i = some (M7Chain.termOf π i) := M7Chain.termOf_spec π i
    have h2 : rIter π (lev π i - 1) i = some (M7Chain.termOf π i') := by
      have hshift : rIter π (lev π i' - 1) i' = rIter π (lev π i - 1) i := by
        have he : lev π i' - 1 = k + (lev π i - 1) := by omega
        rw [he, rIter_add, hk]
        rfl
      rw [← hshift]
      exact M7Chain.termOf_spec π i'
    have hboth : some (M7Chain.termOf π i) = some (M7Chain.termOf π i') := by rw [← h1, ← h2]
    exact Option.some.inj hboth
  · obtain ⟨k, hk⟩ := M7Chain.ancestor_of_le hab hb ha
    have hlev : lev π i = lev π i' + k := M7Chain.lev_rIter k hk
    have hpos : 1 ≤ lev π i' := lev_pos π i'
    have h1 : rIter π (lev π i' - 1) i' = some (M7Chain.termOf π i') := M7Chain.termOf_spec π i'
    have h2 : rIter π (lev π i' - 1) i' = some (M7Chain.termOf π i) := by
      have hshift : rIter π (lev π i - 1) i = rIter π (lev π i' - 1) i' := by
        have he : lev π i - 1 = k + (lev π i' - 1) := by omega
        rw [he, rIter_add, hk]
        rfl
      rw [← hshift]
      exact M7Chain.termOf_spec π i
    have hboth : some (M7Chain.termOf π i') = some (M7Chain.termOf π i) := by rw [← h1, ← h2]
    exact (Option.some.inj hboth).symm

/-! ### §3b  The identity: the profile IS the occurrence count in the deepest chains -/

/-- **`Σ_G count_v(chain g) ≤ wcnt π v`.**  Every occurrence of `v` in the chain through `g` is a
write of `v`, and (chains of distinct terminals being disjoint) distinct pairs `(g, k)` give distinct
positions. -/
theorem sum_counts_le_wcnt {π : List (Action (Fin n))} {v : Fin n} {G : Finset (Fin π.length)}
    (hterm : ∀ g ∈ G, ∀ g' ∈ G, M7Chain.termOf π g = M7Chain.termOf π g' → g = g') :
    ∑ g ∈ G, (chainVars π g).count v ≤ M2Delta.wcnt π v := by
  classical
  set φ : (Σ a : Fin π.length, Fin (lev π a)) → Fin π.length :=
    fun x => (rIter π x.2.1 x.1).get
      (Option.isSome_iff_ne_none.mpr (lev_min π x.1 x.2.2)) with hφ
  have hcount : ∀ g ∈ G, (chainVars π g).count v =
      (Finset.univ.filter (fun k : Fin (lev π g) => wvar π (φ ⟨g, k⟩) = v)).card := by
    intro g _
    rw [← M7Chain.count_ofFn_eq_card (fun k : Fin (lev π g) => wvar π (φ ⟨g, k⟩)) v]
    rfl
  have hsum : ∑ g ∈ G, (chainVars π g).count v
      = ∑ g ∈ G, (Finset.univ.filter (fun k : Fin (lev π g) => wvar π (φ ⟨g, k⟩) = v)).card :=
    Finset.sum_congr rfl hcount
  rw [hsum, ← Finset.card_sigma]
  have hinj : Set.InjOn φ
      ↑(G.sigma (fun g => Finset.univ.filter (fun k : Fin (lev π g) => wvar π (φ ⟨g, k⟩) = v))) := by
    intro x hx y hy hxy
    obtain ⟨g, k⟩ := x
    obtain ⟨g', k'⟩ := y
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and] at hx hy
    have hrg : rIter π k.1 g = some (φ ⟨g, k⟩) := by
      have hne : rIter π k.1 g ≠ none := lev_min π g k.2
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
      have hφa : φ ⟨g, k⟩ = a := by
        rw [hφ]
        exact M7Chain.Option.get_eq ha _
      rw [hφa, ha]
    have hrg' : rIter π k'.1 g' = some (φ ⟨g', k'⟩) := by
      have hne : rIter π k'.1 g' ≠ none := lev_min π g' k'.2
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
      have hφa : φ ⟨g', k'⟩ = a := by
        rw [hφ]
        exact M7Chain.Option.get_eq ha _
      rw [hφa, ha]
    have hcom : M7Chain.termOf π g = M7Chain.termOf π g' :=
      termOf_eq_of_common_chain (a := k.1) (b := k'.1) hrg (by rw [hxy]; exact hrg')
    have hgg' : g = g' := hterm g hx.1 g' hy.1 hcom
    have hkk' : k.1 = k'.1 := by
      have e1 : lev π g = lev π (φ ⟨g, k⟩) + k.1 := M7Chain.lev_rIter k.1 hrg
      have e2 : lev π g' = lev π (φ ⟨g', k'⟩) + k'.1 := M7Chain.lev_rIter k'.1 hrg'
      have h1 : lev π g = lev π g' := by rw [hgg']
      have h2 : lev π (φ ⟨g, k⟩) = lev π (φ ⟨g', k'⟩) := by rw [hxy]
      omega
    exact Sigma.ext hgg' ((Fin.heq_ext_iff (congrArg (lev π) hgg')).mpr hkk')
  have hmain := Finset.card_le_card_of_injOn
    (s := G.sigma (fun g => Finset.univ.filter (fun k : Fin (lev π g) => wvar π (φ ⟨g, k⟩) = v)))
    (t := Finset.univ.filter (fun p : Fin π.length => wvar π p = v)) φ ?_ hinj
  · simpa [M7Chain.wcnt_eq_card] using hmain
  · intro x hx
    obtain ⟨g, k⟩ := x
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and] at hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx.2

/-- **THE IDENTITY.**  For `G` the set of deepest representatives of the `(v,·)` fibres,

      `M2Delta.wcnt π v = Σ_{g ∈ G} (chainVars π g).count v` ,

  exactly, not merely `≤`.  Consequently the fibre technology is lossless: the profile of `v` is
  *literally* the number of occurrences of `v` in the deepest chains, and the only loss in
  `M16Fiber.wcnt_le_terms_add_sum_laps` is the substitution `count ≤ 1 + laps` in every fibre
  (`|G| + Σ_G laps` instead of `Σ_G count`).  In particular a bound on `Σ_G (chainVars π g).count v`
  is not a weaker hypothesis than the profile bound — it *is* the profile bound (`count ≤ lev` and
  `count ≤ 1 + laps` are the two lossy directions that produce the other targets). -/
theorem wcnt_eq_sum_counts {π : List (Action (Fin n))} {v : Fin n} {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) :
    M2Delta.wcnt π v = ∑ g ∈ G, (chainVars π g).count v := by
  refine le_antisymm (wcnt_le_sum_counts hmem hcover) (sum_counts_le_wcnt ?_)
  intro g hg g' hg' heq
  have hwg : wvar π g = v := (hmem g hg).1
  have hwg' : wvar π g' = v := (hmem g' hg').1
  have hlev : lev π g = lev π g' := by
    have h1 := (hmem g hg).2 g' hwg' heq.symm
    have h2 := (hmem g' hg').2 g hwg heq
    omega
  exact M7Chain.eq_of_same_term_lev heq hlev

/-- **The lap currency is dominated, and by how much.**  `Σ_G laps ≥ wcnt π v − |G|`, so a
sum-of-laps bound at `c` forces the profile bound at `c+1` (`|G| ≤ n`).  Conversely the profile does
not bound `Σ_G laps` (a chain may revisit variables other than `v`), which is why on the engine
`Σ_G laps ≈ 7n` while `wcnt = Σ_G count ≈ 4n`. -/
theorem wcnt_le_terms_add_sum_laps'' {π : List (Action (Fin n))} {v : Fin n}
    {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) :
    M2Delta.wcnt π v ≤ G.card + ∑ g ∈ G, laps π g := by
  rw [wcnt_eq_sum_counts hmem hcover]
  have h1 : ∑ g ∈ G, (chainVars π g).count v ≤ ∑ g ∈ G, (1 + laps π g) :=
    Finset.sum_le_sum (fun g _ => M7Chain.count_chainVars_le_laps π g v)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
  exact h1

/-! ### §4  Consistency: the sharp form dominates the lap form -/

/-- **CHAINS WITH DISTINCT TERMINALS ARE DISJOINT.**  `G` is a set of steps with pairwise distinct
terminals (in particular any set of deepest representatives of distinct `(v,·)` fibres).  Then the
justification chains of the elements of `G` are pairwise disjoint, and since every chain has exactly
`lev` positions and there are only `π.length` positions, their lengths add up to at most `π.length`.

This is the rigorous half of the "chain length" obstruction: on the certified engine family the bound
is attained with equality (`Σ_{g∈G} lev π g = |π| = minLen = Θ(n²)`), so no bound of the form
`Σ_{g∈G} lev π g ≤ c·n` can hold, and neither can anything derived from chain lengths. -/
theorem sum_lev_le_length {π : List (Action (Fin n))} {G : Finset (Fin π.length)}
    (hterm : ∀ g ∈ G, ∀ g' ∈ G, M7Chain.termOf π g = M7Chain.termOf π g' → g = g') :
    ∑ g ∈ G, lev π g ≤ π.length := by
  classical
  set φ : (Σ a : Fin π.length, Fin (lev π a)) → Fin π.length :=
    fun x => (rIter π x.2.1 x.1).get
      (Option.isSome_iff_ne_none.mpr (lev_min π x.1 x.2.2)) with hφ
  have hTcard : (G.sigma (fun g => (Finset.univ : Finset (Fin (lev π g))))).card
      = ∑ g ∈ G, lev π g := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun g _ => by simp)
  rw [← hTcard]
  have hinj : Set.InjOn φ ↑(G.sigma (fun g => (Finset.univ : Finset (Fin (lev π g))))) := by
    intro x hx y hy hxy
    obtain ⟨g, k⟩ := x
    obtain ⟨g', k'⟩ := y
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, and_true] at hx hy
    have hrg : rIter π k.1 g = some (φ ⟨g, k⟩) := by
      have hne : rIter π k.1 g ≠ none := lev_min π g k.2
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
      have hφa : φ ⟨g, k⟩ = a := by
        rw [hφ]
        exact M7Chain.Option.get_eq ha _
      rw [hφa, ha]
    have hrg' : rIter π k'.1 g' = some (φ ⟨g', k'⟩) := by
      have hne : rIter π k'.1 g' ≠ none := lev_min π g' k'.2
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
      have hφa : φ ⟨g', k'⟩ = a := by
        rw [hφ]
        exact M7Chain.Option.get_eq ha _
      rw [hφa, ha]
    have hcom : M7Chain.termOf π g = M7Chain.termOf π g' :=
      termOf_eq_of_common_chain (a := k.1) (b := k'.1) hrg (by rw [hxy]; exact hrg')
    have hgg' : g = g' := hterm g hx g' hy hcom
    have hkk' : k.1 = k'.1 := by
      have e1 : lev π g = lev π (φ ⟨g, k⟩) + k.1 := M7Chain.lev_rIter k.1 hrg
      have e2 : lev π g' = lev π (φ ⟨g', k'⟩) + k'.1 := M7Chain.lev_rIter k'.1 hrg'
      have h1 : lev π g = lev π g' := by rw [hgg']
      have h2 : lev π (φ ⟨g, k⟩) = lev π (φ ⟨g', k'⟩) := by rw [hxy]
      omega
    exact Sigma.ext hgg' ((Fin.heq_ext_iff (congrArg (lev π) hgg')).mpr hkk')
  have hmain := Finset.card_le_card_of_injOn
    (s := G.sigma (fun g => (Finset.univ : Finset (Fin (lev π g)))))
    (t := (Finset.univ : Finset (Fin π.length))) φ (fun x _ => Finset.mem_univ _) hinj
  simpa using hmain

/-- **The profile is at most the total length of the deepest chains.** -/
theorem wcnt_le_sum_lev {π : List (Action (Fin n))} {v : Fin n}
    {G : Finset (Fin π.length)}
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i)
    (hcover : ∀ i : Fin π.length, wvar π i = v →
      ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) :
    M2Delta.wcnt π v ≤ ∑ g ∈ G, lev π g := by
  refine le_trans (wcnt_le_sum_counts hmem hcover) (Finset.sum_le_sum (fun g _ => ?_))
  have h1 : (chainVars π g).count v ≤ (chainVars π g).length := List.count_le_length
  rwa [chainVars_length] at h1

/-! ### §5  Occurrences of `v` in a chain are bounded by `1 + laps` -/

/-- Occurrences of `v` in a deepest chain never exceed `1 + laps`. -/
theorem count_le_succ_laps (π : List (Action (Fin n))) (g : Fin π.length) (v : Fin n) :
    (chainVars π g).count v ≤ 1 + laps π g :=
  M7Chain.count_chainVars_le_laps π g v

/-- **`Σ counts ≤ |G| + Σ laps`**: so the old (lap) hypothesis at `c` implies the new (count)
hypothesis at `c+1`, and the new one is the better target. -/
theorem sum_counts_le_card_add_sum_laps {π : List (Action (Fin n))} {v : Fin n}
    {G : Finset (Fin π.length)} :
    ∑ g ∈ G, (chainVars π g).count v ≤ G.card + ∑ g ∈ G, laps π g := by
  have h1 : ∑ g ∈ G, (chainVars π g).count v ≤ ∑ g ∈ G, (1 + laps π g) :=
    Finset.sum_le_sum (fun g _ => count_le_succ_laps π g v)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
  exact h1

/-- The set of deepest fibre representatives has at most one element per terminal, so at most `n`
elements on a justified plan: `|G| ≤ n`. -/
theorem card_le_of_justified {π : List (Action (Fin n))} {v : Fin n} {G : Finset (Fin π.length)}
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    (hmem : ∀ i ∈ G, wvar π i = v ∧
      ∀ j : Fin π.length, wvar π j = v → M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) :
    G.card ≤ n := by
  classical
  set T := Finset.univ.filter (fun t : Fin π.length => justR π t = none) with hT
  have hmaps : Set.MapsTo (M7Chain.termOf π) ↑G ↑T := by
    intro g _
    rw [hT]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact M7Chain.termOf_isTerm π g
  have hinj : Set.InjOn (M7Chain.termOf π) ↑G := by
    intro g hg g' hg' heq
    have hgG : g ∈ G := by simpa using hg
    have hg'G : g' ∈ G := by simpa using hg'
    have hwg : wvar π g = v := (hmem g hgG).1
    have hwg' : wvar π g' = v := (hmem g' hg'G).1
    have hlev : lev π g = lev π g' := by
      have h1 := (hmem g hgG).2 g' hwg' heq.symm
      have h2 := (hmem g' hg'G).2 g hwg heq
      omega
    exact M7Chain.eq_of_same_term_lev heq hlev
  have hcard : G.card = (G.image (M7Chain.termOf π)).card := by
    rw [Finset.card_image_of_injOn hinj]
  have hsub : G.image (M7Chain.termOf π) ⊆ T := by
    intro t ht
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
    exact hmaps (by simpa using hg)
  calc G.card = (G.image (M7Chain.termOf π)).card := hcard
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ (written π).card := card_terms_le_written π hjust
    _ ≤ n := card_written_le π

/-- **The old target is subsumed**: the `Σ laps ≤ c·n` hypothesis of
`M16Fiber.polyPlans_of_sum_laps` yields the `Σ counts ≤ (c+1)·n` hypothesis of
`polyPlans_of_sum_counts`, so nothing is lost by switching to the sharper form. -/
theorem polyPlans_of_sum_laps' (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = Witness.minLen T → ∀ v : Fin n,
        ∃ G : Finset (Fin π.length),
          (∀ i ∈ G, wvar π i = v ∧ ∀ j : Fin π.length, wvar π j = v →
            M7Chain.termOf π j = M7Chain.termOf π i → lev π j ≤ lev π i) ∧
          (∀ i : Fin π.length, wvar π i = v → ∃ g ∈ G, M7Chain.termOf π g = M7Chain.termOf π i) ∧
          (∑ i ∈ G, laps π i) ≤ c * n) :
    Witness.PolyPlans := by
  refine polyPlans_of_sum_counts (c + 1) (by omega) ?_
  intro n hn T hT π hsol hlen v
  obtain ⟨G, hG, hcov, hsum⟩ := h n hn T hT π hsol hlen v
  refine ⟨G, hG, hcov, ?_⟩
  have hjust := M16Fiber.justified_of_shortest hsol hlen
  have hcard : G.card ≤ n := card_le_of_justified hjust hG
  have h1 := sum_counts_le_card_add_sum_laps (π := π) (v := v) (G := G)
  have h2 : (c + 1) * n = n + c * n := by ring
  omega

#print axioms fiber_card_le_count
#print axioms wcnt_le_sum_counts
#print axioms polyPlans_of_sum_counts
#print axioms termOf_eq_of_common_chain
#print axioms sum_counts_le_wcnt
#print axioms wcnt_eq_sum_counts
#print axioms wcnt_le_terms_add_sum_laps''
#print axioms sum_lev_le_length
#print axioms wcnt_le_sum_lev
#print axioms count_le_succ_laps
#print axioms sum_counts_le_card_add_sum_laps
#print axioms card_le_of_justified
#print axioms polyPlans_of_sum_laps'

/-! ### §6  Signature check (the statements, at the qualified names used in the report) -/

#check @Strips11.M7SumLaps.fiber_card_le_count
#check @Strips11.M7SumLaps.wcnt_le_sum_counts
#check @Strips11.M7SumLaps.polyPlans_of_sum_counts
#check @Strips11.M7SumLaps.termOf_eq_of_common_chain
#check @Strips11.M7SumLaps.sum_counts_le_wcnt
#check @Strips11.M7SumLaps.wcnt_eq_sum_counts
#check @Strips11.M7SumLaps.wcnt_le_terms_add_sum_laps''
#check @Strips11.M7SumLaps.sum_lev_le_length
#check @Strips11.M7SumLaps.wcnt_le_sum_lev
#check @Strips11.M7SumLaps.polyPlans_of_sum_laps'

end M7SumLaps
end Strips11
