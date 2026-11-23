import StripsOneOne.MXOrient
import Mathlib.Data.Nat.Choose.Sum

/-!
# Switches: walls removed, old pick-ups (§47, upper-bound path, round 9)

Continues `MXOrient.lean` (round 8: zero-player reach `≤ (S₀ + 1)(k + 2)²k⁴` given a switch bound
`S₀`, wall-free start assumed).  HD's `MXLiveHandle.lean` (round 9) shows that switches form
disjoint non-branching chains (`sw_sigma`, `sw_sigma_inj`), at most one per initial hole.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms).
* *Counting.*  `card_cofinite_le`: subsets of `E` missing at most `h` elements number
  `≤ (|E| + 1)^h`.
* *Walls.*  `wall_step`, `wall_mono` (a wall at `t` was a wall at every earlier time), `holeTg_ne`.
* *Walls allowed everywhere.*  **`import_window_w`**: `import_window` without any hypothesis on
  walls, bound `(k + |Hs| + 1)^|Hs| · k^(|Hs| + |U|)`.  Walls only disappear, so the doubly occupied
  adjacencies `D t` shrink, the occupied set `img t` (`|T| = |img t| + |D t|`) misses at most `|Hs|`
  adjacencies of `E`, equal occupied sets force equal `D`, equal wall partners and (by `fvs_rigid`
  on the non-wall movers) equal pointers.
* *Minor task: wall-free start removed.*  **`srun_window_w`**, **`zp_length_switch_w`**
  (`L ≤ (#switches + 1)(k + 3)²k⁴` for injective zero-player single-lock runs, any start),
  **`zp_dist_of_switches_w`** (arbitrary digraphs, any start: a switch bound `S₀` on injective
  prefixes gives reach `≤ (S₀ + 1)(k + 3)²k⁴` for every configuration of a zero-player trajectory
  and every cheapest run to it).
* *Old pick-ups.*  `impMoves` (moves of a window after its first that enter an adjacency not
  released inside the window), **`old_import_window`** (any injective single-lock run, walls allowed:
  `q - p ≤ (k + J + 2)^(J + 1) k^(2J + 2)`, `J = |impMoves|`), **`imp_is_pickup`** (zero-player: every
  import move is the second move of a bounce), **`pickup_window`** (zero-player windows are
  exponential only in their *old pick-ups*; with HD's chains, each switch chain contributes at most
  one old pick-up per window, so a window touching `j` chains has length `poly^j`).

**Paper (ro/sec47/paths.md, UB-19).**  The switch bound is reduced to the *ruler pattern*: an
exponential run needs windows touching unboundedly many chains, with two re-activations of slot
`j - 1` between consecutive re-activations of slot `j`.  After the complete mirror of the
freezing switch's epoch the configuration is the historical one right after the parking bounce,
modified only at the switch router, and the frozen head refuses there (`parked_unready`); so a
re-activation needs the replay to diverge through the switch router or a live handle.  Chain length
is open.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe HandleProbe FanIn

variable {k m : ℕ}

section Count

/-- Subsets of `E` missing at most `h` elements: at most `(|E| + 1)^h` of them. -/
theorem card_cofinite_le {α : Type*} [DecidableEq α] (E : Finset α) (h : ℕ) :
    (E.powerset.filter (fun S => E.card ≤ S.card + h)).card ≤ (E.card + 1) ^ h := by
  classical
  have hinj : (E.powerset.filter (fun S => E.card ≤ S.card + h)).card ≤
      (E.powerset.filter (fun C => C.card ≤ h)).card := by
    refine Finset.card_le_card_of_injOn (fun S => E \ S) ?_ ?_
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hS.1]
      omega
    · intro S hS S' hS' e
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS hS'
      have := congrArg (fun C => E \ C) e
      simp only [Finset.sdiff_sdiff_eq_self hS.1, Finset.sdiff_sdiff_eq_self hS'.1] at this
      exact this
  refine hinj.trans ?_
  have hsub : E.powerset.filter (fun C => C.card ≤ h) ⊆
      (Finset.range (h + 1)).biUnion (fun c => E.powersetCard c) := by
    intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    rw [Finset.mem_biUnion]
    exact ⟨C.card, Finset.mem_range.2 (by omega), Finset.mem_powersetCard.2 ⟨hC.1, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simp only [Finset.card_powersetCard]
  calc ∑ c ∈ Finset.range (h + 1), E.card.choose c
      ≤ ∑ c ∈ Finset.range (h + 1), E.card ^ c * 1 ^ (h - c) * h.choose c := by
        apply Finset.sum_le_sum
        intro c hc
        have h1 : 1 ≤ h.choose c := Nat.choose_pos (by rw [Finset.mem_range] at hc; omega)
        have h2 : E.card.choose c ≤ E.card ^ c := Nat.choose_le_pow _ _
        simp only [one_pow, mul_one]
        calc E.card.choose c ≤ E.card ^ c := h2
          _ = E.card ^ c * 1 := (Nat.mul_one _).symm
          _ ≤ E.card ^ c * h.choose c := Nat.mul_le_mul_left _ h1
    _ = (E.card + 1) ^ h := (add_pow _ _ _).symm

end Count

section Walls

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- One step back: a wall at `t + 1` was a wall at `t` (walls are never created). -/
lemma wall_step (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {t : ℕ} (htL : t + 1 ≤ L) {a b : Fin k}
    (hab : a ≠ b) (h1 : holeTg I (conf (t + 1)) a = b) (h2 : holeTg I (conf (t + 1)) b = a) :
    holeTg I (conf t) a = b ∧ holeTg I (conf t) b = a := by
  have key : ∀ u u', u ≠ u' → holeTg I (conf (t + 1)) u = u' →
      holeTg I (conf (t + 1)) u' = u → ∀ s, o t ≠ some (u, s) := by
    intro u u' huu e1 e2 s hos
    have hst := h t (by omega)
    rw [hos] at hst
    have hu1 : conf (t + 1) u = s := conf_succ_mover h (by omega) hos
    have hu' : conf (t + 1) u' = conf t u' := conf_succ_other h (by omega) (fun s' e => by
      rw [hos] at e; exact huu (Prod.mk.inj (Option.some.inj e)).1)
    obtain ⟨x, hx, -⟩ := not_freeSt (hnf (t + 1) htL u)
    obtain ⟨y, hy, -⟩ := not_freeSt (hnf (t + 1) htL u')
    rw [holeTg_eq hx] at e1
    rw [holeTg_eq hy] at e2
    have e := hS (conf (t + 1) u) y x (conf (t + 1) u') hx (hI _ _ hy)
      (by rw [e2, hown (t + 1) htL]) (by rw [e1, hown (t + 1) htL])
    apply hst.1.2.2 u' (Ne.symm huu)
    rw [← hu1, e, hI _ _ hy, hu']
  have ea : conf (t + 1) a = conf t a := conf_succ_other h (by omega) (key a b hab h1 h2)
  have eb : conf (t + 1) b = conf t b := conf_succ_other h (by omega) (key b a (Ne.symm hab) h2 h1)
  constructor
  · unfold holeTg at h1 ⊢; rw [← ea]; exact h1
  · unfold holeTg at h2 ⊢; rw [← eb]; exact h2

/-- Walls persist backwards: a wall at `t` was a wall at every `t' ≤ t`. -/
lemma wall_mono (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {t' t : ℕ} (htt : t' ≤ t) (htL : t ≤ L)
    {a b : Fin k} (hab : a ≠ b) (h1 : holeTg I (conf t) a = b) (h2 : holeTg I (conf t) b = a) :
    holeTg I (conf t') a = b ∧ holeTg I (conf t') b = a := by
  induction t, htt using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ t ht ih =>
    obtain ⟨c1, c2⟩ := wall_step hI hS h hown hnf htL hab h1 h2
    exact ih (by omega) c1 c2

lemma holeTg_ne (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {t : ℕ} (ht : t ≤ L) (z : Fin k) :
    holeTg I (conf t) z ≠ z := by
  obtain ⟨s', hs', hne⟩ := not_freeSt (hnf t ht z)
  rw [holeTg_eq hs']
  rw [hown t ht] at hne
  exact hne

end Walls

section ImportW

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Windows that import few holes are short — walls allowed.**  As `import_window`, but with no
hypothesis on walls: single locks, owners, no free states, all steps moves, no repeated
configuration; every move of `[p, q)` enters an adjacency released earlier in the window or one
of `Hs` (by a router of `U`).  Then `q - p ≤ (k + |Hs| + 1)^|Hs| · k^(|Hs| + |U|)`.

Walls (two routers on twinned states) are never created (`wall_mono`), so the set `D t` of doubly
occupied adjacencies only shrinks; the occupied set `img t` (of size `|T| - |D t|`) therefore
misses at most `|Hs|` adjacencies of `E`, and equal occupied sets force equal `D`, equal wall
partners, and (by `fvs_rigid` on the non-wall movers) equal pointers. -/
theorem import_window_w (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) (Hs : Finset (Sym2 (Fin k))) (U : Finset (Fin k))
    (himp : ∀ τ, p ≤ τ → τ < q →
      (s(mv τ, holeTg I (conf (τ + 1)) (mv τ)) ∈ Hs ∧ mv τ ∈ U) ∨
      ∃ τ', p ≤ τ' ∧ τ' < τ ∧
        s(mv τ', holeTg I (conf τ') (mv τ')) = s(mv τ, holeTg I (conf (τ + 1)) (mv τ))) :
    q - p ≤ (k + Hs.card + 1) ^ Hs.card * k ^ (Hs.card + U.card) := by
  classical
  rcases Nat.eq_or_lt_of_le hpq with e | hlt
  · subst e; simp
  have hk : 0 < k := Fin.pos (mv p)
  set T := (Finset.Ico p q).image mv with hT
  set E := T.image (fun z => s(z, holeTg I (conf p) z)) ∪ Hs with hE
  have hEc : E.card ≤ T.card + Hs.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  have hmT : ∀ τ, p ≤ τ → τ < q → mv τ ∈ T := fun τ a c =>
    Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨a, c⟩)
  -- pointer adjacencies of movers stay in `E`
  have hadj : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, s(z, holeTg I (conf t) z) ∈ E := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro h1 h2 z hz
      by_cases hm : ∃ τ, p ≤ τ ∧ τ < t ∧ mv τ = z
      · obtain ⟨τ₀, a1, a2, a3⟩ := hm
        obtain ⟨τ, c1, c2, c3, c4⟩ := exists_last (P := fun x => mv x = z) a2 a3
        have hpc : holeTg I (conf t) z = holeTg I (conf (τ + 1)) z :=
          ptr_const h mv hmv (by omega) (by omega) (fun d d1 d2 => c4 d (by omega) d2)
        rw [hpc, ← c3]
        rcases himp τ (by omega) (by omega) with ⟨hH, -⟩ | ⟨τ', d1, d2, de⟩
        · exact Finset.mem_union_right _ hH
        · rw [← de]
          exact ih τ' (by omega) d1 (by omega) _ (hmT τ' d1 (by omega))
      · push Not at hm
        rw [ptr_const h mv hmv h1 (by omega) (fun d d1 d2 => hm d d1 d2)]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  -- discovery potential and parents
  set ρ := fv mv p q with hρ
  have hTw : ∀ z ∈ T, ∃ t, p ≤ t ∧ t < q ∧ mv t = z := by
    intro z hz
    obtain ⟨t, ht, e⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_Ico] at ht
    exact ⟨t, ht.1, ht.2, e⟩
  have hρinj : ∀ a ∈ T, ∀ b ∈ T, ρ a = ρ b → a = b := by
    intro a ha b hb e
    obtain ⟨ta, a1, a2, a3⟩ := hTw a ha
    obtain ⟨tb, b1, b2, b3⟩ := hTw b hb
    have sa := fv_spec (q := q) a1 a2 a3
    have sb := fv_spec (q := q) b1 b2 b3
    rw [← sa.2.2, ← sb.2.2]
    exact congrArg mv e
  have hpar : ∀ z ∈ T, z ∉ U → (eNb T E ρ z).Nonempty := by
    intro z hz hzU
    obtain ⟨t, a1, a2, a3⟩ := hTw z hz
    obtain ⟨f1, f2, f3⟩ := fv_spec (q := q) a1 a2 a3
    set f := fv mv p q z with hf
    rcases himp f f1 (by omega) with ⟨-, hU⟩ | ⟨τ', d1, d2, de⟩
    · rw [f3] at hU; exact absurd hU hzU
    · have hne : mv τ' ≠ z := by
        intro e
        have := (fv_spec (q := q) d1 (by omega) e).2.1
        omega
      rw [f3] at de
      rcases Sym2.eq_iff.1 de with ⟨e1, -⟩ | ⟨e1, e2⟩
      · exact absurd e1 hne
      · refine ⟨mv τ', Finset.mem_filter.2 ⟨hmT τ' d1 (by omega), hne, ?_, ?_⟩⟩
        · have := hadj τ' d1 (by omega) _ (hmT τ' d1 (by omega))
          rw [e2, Sym2.eq_swap] at this
          exact this
        · have := (fv_spec (mv := mv) (q := q) (x := mv τ') d1 (by omega) rfl).2.1
          show fv mv p q (mv τ') < f
          omega
  set F := T.filter (fun z => 2 ≤ (eNb T E ρ z).card) with hF
  have hFc : F.card ≤ Hs.card + U.card := fvs_count hEc hpar
  have hcert : ∀ z ∈ T, z ∉ F → ∀ w₁ ∈ T, w₁ ∉ F → ∀ w₂ ∈ T, w₂ ∉ F → w₁ ≠ z → w₂ ≠ z →
      s(z, w₁) ∈ E → s(z, w₂) ∈ E → ρ w₁ ≤ ρ z → ρ w₂ ≤ ρ z → w₁ = w₂ := by
    intro z hz hzF w₁ hw₁ _ w₂ hw₂ _ n1 n2 e1 e2 r1 r2
    have l1 : ρ w₁ < ρ z := lt_of_le_of_ne r1 (fun e => n1 (hρinj _ hw₁ _ hz e))
    have l2 : ρ w₂ < ρ z := lt_of_le_of_ne r2 (fun e => n2 (hρinj _ hw₂ _ hz e))
    have hc : (eNb T E ρ z).card ≤ 1 := by
      by_contra hc
      exact hzF (Finset.mem_filter.2 ⟨hz, by omega⟩)
    exact Finset.card_le_one.1 hc _ (Finset.mem_filter.2 ⟨hw₁, n1, e1, l1⟩) _
      (Finset.mem_filter.2 ⟨hw₂, n2, e2, l2⟩)
  have hpt : ∀ t, t ≤ L → ∀ z, ∃ s', I.twin (conf t z) = some s' ∧
      holeTg I (conf t) z = I.owner s' := by
    intro t ht z
    obtain ⟨s', htw, -⟩ := not_freeSt (hnf t ht z)
    exact ⟨s', htw, holeTg_eq htw⟩
  -- occupied adjacencies, fibres and doubly occupied adjacencies (walls)
  set fA : ℕ → Fin k → Sym2 (Fin k) := fun t z => s(z, holeTg I (conf t) z) with hfA
  set img : ℕ → Finset (Sym2 (Fin k)) := fun t => T.image (fA t) with himgd
  set D : ℕ → Finset (Sym2 (Fin k)) := fun t =>
    (img t).filter (fun e => 2 ≤ (T.filter (fun z => fA t z = e)).card) with hDd
  have hfib : ∀ t, t ≤ L → ∀ e, (T.filter (fun z => fA t z = e)).card ≤ 2 := by
    intro t ht e
    by_cases hne : (T.filter (fun z => fA t z = e)).Nonempty
    · obtain ⟨z, hz⟩ := hne
      have hz' := (Finset.mem_filter.1 hz).2
      have hsub : T.filter (fun z => fA t z = e) ⊆ {z, holeTg I (conf t) z} := by
        intro w hw
        have hw' := (Finset.mem_filter.1 hw).2
        rw [← hz'] at hw'
        rcases Sym2.eq_iff.1 hw' with ⟨e1, -⟩ | ⟨e1, -⟩
        · rw [e1]; simp
        · rw [e1]; simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
  have hcardT : ∀ t, t ≤ L → T.card = (img t).card + (D t).card := by
    intro t ht
    rw [Finset.card_eq_sum_card_image (fA t) T]
    have : ∀ e ∈ img t, (T.filter (fun z => fA t z = e)).card =
        1 + if 2 ≤ (T.filter (fun z => fA t z = e)).card then 1 else 0 := by
      intro e he
      have h2 := hfib t ht e
      have h1 : 0 < (T.filter (fun z => fA t z = e)).card := by
        obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 he
        exact Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨hz, hze⟩⟩
      split_ifs <;> omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_boole]
    simp [hDd]
  -- a wall among `T` gives a doubly occupied adjacency
  have hwallD : ∀ t, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → holeTg I (conf t) a = b →
      holeTg I (conf t) b = a → fA t a ∈ D t := by
    intro t a ha b hb hab e1 e2
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ ha, ?_⟩
    have hsub : ({a, b} : Finset (Fin k)) ⊆ T.filter (fun z => fA t z = fA t a) := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Finset.mem_filter.2 ⟨ha, rfl⟩
      · rw [Finset.mem_singleton] at hw
        subst hw
        refine Finset.mem_filter.2 ⟨hb, ?_⟩
        simp only [hfA, e1, e2, Sym2.eq_swap]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at this
    exact this
  -- members of a doubly occupied adjacency point along it
  have hDmem : ∀ t, ∀ e ∈ D t, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ holeTg I (conf t) a = b ∧
      holeTg I (conf t) b = a ∧ e = s(a, b) := by
    intro t e he
    obtain ⟨-, h2⟩ := Finset.mem_filter.1 he
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.1 (show 1 < (T.filter (fun z => fA t z = e)).card by omega)
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    have hfe : fA t a = fA t b := by rw [ha2, hb2]
    rcases Sym2.eq_iff.1 hfe with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact absurd e1 hab
    · refine ⟨a, ha1, b, hb1, hab, e2, e1.symm, ?_⟩
      rw [← ha2]; simp only [hfA, e2]
  have hDfix : ∀ t, ∀ e ∈ D t, ∀ z, z ∈ e → fA t z = e := by
    intro t e he z hz
    obtain ⟨a, -, b, -, -, e1, e2, rfl⟩ := hDmem t e he
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · simp only [hfA, e1]
    · simp only [hfA, e2, Sym2.eq_swap]
  have hDmono : ∀ t' t, p ≤ t' → t' ≤ t → t ≤ L → D t ⊆ D t' := by
    intro t' t _ htt htL e he
    obtain ⟨a, ha, b, hb, hab, e1, e2, rfl⟩ := hDmem t e he
    obtain ⟨c1, c2⟩ := wall_mono hI hS h hown hnf htt htL hab e1 e2
    have := hwallD t' a ha b hb hab c1 c2
    simpa only [hfA, c1] using this
  have himgmono : ∀ t, p ≤ t → t ≤ L → (img p).card ≤ (img t).card := by
    intro t h1 h2
    have c1 := hcardT p (by omega)
    have c2 := hcardT t h2
    have c3 := Finset.card_le_card (hDmono p t le_rfl h1 h2)
    omega
  set key : ℕ → Finset (Sym2 (Fin k)) × (Fin k → Fin k) := fun t =>
    (img t, fun z => if z ∈ F then holeTg I (conf t) z else z) with hkey
  set Cod := (E.powerset.filter (fun S => E.card ≤ S.card + Hs.card)) ×ˢ
    (Fintype.piFinset (fun z : Fin k => if z ∈ F then (Finset.univ : Finset (Fin k)) else {z}))
    with hCod
  have hmem : ∀ t, p ≤ t → t ≤ q → key t ∈ Cod := by
    intro t h1 h2
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact hadj t h1 h2 z hz
    · have c1 : E.card ≤ (img p).card + Hs.card :=
        Finset.card_union_le _ _
      have c2 := himgmono t h1 (by omega)
      show E.card ≤ (img t).card + Hs.card
      omega
    · rw [Fintype.mem_piFinset]
      intro z
      by_cases hz : z ∈ F <;> simp [hkey, hz]
  have hdet' : ∀ t₁ t₂, p ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ q → key t₁ = key t₂ → conf t₁ = conf t₂ := by
    intro t₁ t₂ a1 a12 b2 he
    rw [hkey, Prod.mk.injEq] at he
    obtain ⟨himg, hFf⟩ := he
    have hFe : ∀ z ∈ F, holeTg I (conf t₁) z = holeTg I (conf t₂) z := by
      intro z hz
      have := congrFun hFf z
      simpa [hz] using this
    -- equal doubly occupied sets
    have hDeq : D t₂ = D t₁ := by
      refine Finset.eq_of_subset_of_card_le (hDmono t₁ t₂ a1 a12 (by omega)) ?_
      have c1 := hcardT t₁ (by omega)
      have c2 := hcardT t₂ (by omega)
      have : (img t₁).card = (img t₂).card := by rw [himg]
      omega
    have h12 : ∀ z ∈ T, fA t₁ z ∈ D t₁ → fA t₂ z = fA t₁ z := fun z _ hz =>
      hDfix t₂ _ (by rw [hDeq]; exact hz) z (Sym2.mem_mk_left _ _)
    have h21 : ∀ z ∈ T, fA t₂ z ∈ D t₂ → fA t₁ z = fA t₂ z := fun z _ hz =>
      hDfix t₁ _ (by rw [← hDeq]; exact hz) z (Sym2.mem_mk_left _ _)
    set T' := T.filter (fun z => fA t₁ z ∉ D t₁) with hT'
    have hT'2 : ∀ z ∈ T', fA t₂ z ∉ D t₂ := by
      intro z hz h2
      obtain ⟨hzT, hz1⟩ := Finset.mem_filter.1 hz
      exact hz1 (by rw [h21 z hzT h2, ← hDeq]; exact h2)
    have himg' : T'.image (fun z => holeTg I (conf t₁) z |> fun w => s(z, w)) =
        T'.image (fun z => holeTg I (conf t₂) z |> fun w => s(z, w)) := by
      have e1 : T'.image (fA t₁) = (img t₁).filter (fun e => e ∉ D t₁) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_filter, hT', himgd]
        constructor
        · rintro ⟨z, ⟨hz, hzD⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, hzD⟩
        · rintro ⟨⟨z, hz, rfl⟩, hzD⟩; exact ⟨z, ⟨hz, hzD⟩, rfl⟩
      have e2 : T'.image (fA t₂) = (img t₂).filter (fun e => e ∉ D t₂) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_filter, himgd]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, (Finset.mem_filter.1 hz).1, rfl⟩, hT'2 z hz⟩
        · rintro ⟨⟨z, hz, rfl⟩, hzD⟩
          refine ⟨z, Finset.mem_filter.2 ⟨hz, fun h1 => hzD ?_⟩, rfl⟩
          rw [h12 z hz h1, hDeq]; exact h1
      show T'.image (fA t₁) = T'.image (fA t₂)
      rw [e1, e2, ← himg, hDeq]
    have hT'T : T' ⊆ T := Finset.filter_subset _ _
    have hall := fvs_rigid (T := T') (F := F) (adj := fun a b => s(a, b) ∈ E) (ρ := ρ)
      (fun z hz hzF w₁ hw₁ hw₁F w₂ hw₂ hw₂F => hcert z (hT'T hz) hzF w₁ (hT'T hw₁) hw₁F w₂
        (hT'T hw₂) hw₂F)
      (fun z hz => hadj t₁ a1 (by omega) z (hT'T hz))
      (fun z hz => hadj t₂ (by omega) b2 z (hT'T hz)) himg'
      (fun a ha b hb hab e1 e2 => (Finset.mem_filter.1 ha).2
        (hwallD t₁ a (hT'T ha) b (hT'T hb) hab e1 e2))
      (fun a ha b hb hab e1 e2 => hT'2 a ha (hwallD t₂ a (hT'T ha) b (hT'T hb) hab e1 e2))
      hFe
    have hallT : ∀ z ∈ T, holeTg I (conf t₁) z = holeTg I (conf t₂) z := by
      intro z hz
      by_cases hzD : fA t₁ z ∈ D t₁
      · have := h12 z hz hzD
        simp only [hfA] at this
        exact (Sym2.congr_right.1 this).symm
      · exact hall z (Finset.mem_filter.2 ⟨hz, hzD⟩)
    funext z
    by_cases hz : z ∈ T
    · obtain ⟨s₁, h₁, e₁⟩ := hpt t₁ (by omega) z
      obtain ⟨s₂, h₂, e₂⟩ := hpt t₂ (by omega) z
      exact hS _ _ _ _ h₁ h₂ (by rw [hown t₁ (by omega), hown t₂ (by omega)])
        (by rw [← e₁, ← e₂]; exact hallT z hz)
    · have hno : ∀ d, p ≤ d → d < q → mv d ≠ z := fun d d1 d2 e => hz (e ▸ hmT d d1 d2)
      rw [conf_const_mv h mv hmv a1 (by omega) (fun d d1 d2 => hno d d1 (by omega)),
        conf_const_mv h mv hmv (by omega : p ≤ t₂) (by omega)
          (fun d d1 d2 => hno d d1 (by omega))]
  have hcard : (Finset.Ico p q).card ≤ Cod.card := by
    apply Finset.card_le_card_of_injOn key
    · intro t ht
      rw [Finset.coe_Ico, Set.mem_Ico] at ht
      exact hmem t ht.1 ht.2.le
    · intro a ha b hb hab
      rw [Finset.coe_Ico, Set.mem_Ico] at ha hb
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hinj a b hlt (by omega) (hdet' a b ha.1 hlt.le hb.2.le hab)
      · exact hinj b a hlt (by omega) (hdet' b a hb.1 hlt.le ha.2.le hab.symm)
  rw [Nat.card_Ico, hCod, Finset.card_product, card_piFinset_F] at hcard
  have hTk : T.card ≤ k := by simpa using Finset.card_le_univ T
  have c1 : (E.powerset.filter (fun S => E.card ≤ S.card + Hs.card)).card ≤
      (k + Hs.card + 1) ^ Hs.card :=
    (card_cofinite_le E Hs.card).trans (Nat.pow_le_pow_left (by omega) _)
  have c2 : k ^ F.card ≤ k ^ (Hs.card + U.card) := Nat.pow_le_pow_right hk hFc
  exact hcard.trans (Nat.mul_le_mul c1 c2)

end ImportW

section SRunW

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The S-run bound without the wall-free start: `(k + 3)² · k⁴`. -/
def srunW (k : ℕ) : ℕ := (k + 3) ^ 2 * k ^ 4

/-- **S-runs are short, walls allowed** (`srun_window` without the wall-free start). -/
theorem srun_window_w (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    (hns : ∀ b, p < b → b + 1 < q → Bnc L mv b →
      gap (Bnc L mv) b ≤ b ∧ p ≤ b - gap (Bnc L mv) b ∧
        entA I conf mv (b + 1) = relA I conf mv (b - gap (Bnc L mv) b)) :
    q - p ≤ srunW k := by
  classical
  rcases Nat.eq_or_lt_of_le hpq with e | hlt
  · subst e; simp
  have hk : 0 < k := Fin.pos (mv p)
  set Hs : Finset (Sym2 (Fin k)) := {entA I conf mv p, entA I conf mv (p + 1)} with hHs
  set U : Finset (Fin k) := {mv p, mv (p + 1)} with hU
  have hHc : Hs.card ≤ 2 := Finset.card_le_two
  have hUc : U.card ≤ 2 := Finset.card_le_two
  have hw := import_window_w hI hS h hown mv hmv hnf hinj hpq hqL Hs U ?_
  · unfold srunW
    refine hw.trans (Nat.mul_le_mul ?_ ?_)
    · calc (k + Hs.card + 1) ^ Hs.card ≤ (k + 3) ^ Hs.card :=
            Nat.pow_le_pow_left (by omega) _
        _ ≤ (k + 3) ^ 2 := Nat.pow_le_pow_right (by omega) hHc
    · exact Nat.pow_le_pow_right hk (by omega)
  · intro τ h1 h2
    by_cases hτ : τ ≤ p + 1
    · left
      rcases Nat.eq_or_lt_of_le h1 with e | hl
      · subst e; exact ⟨by simp [hHs, entA], by simp [hU]⟩
      · have e : τ = p + 1 := by omega
        subst e; exact ⟨by simp [hHs, entA], by simp [hU]⟩
    · right
      by_cases hb : mv τ = mv (τ - 1)
      · obtain ⟨g1, g2, g3⟩ := hns (τ - 1) (by omega) (by omega)
          ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact hb⟩
        have hg := one_le_gap (bnc := Bnc L mv) (τ - 1)
        refine ⟨τ - 1 - gap (Bnc L mv) (τ - 1), g2, by omega, ?_⟩
        rw [show τ - 1 + 1 = τ by omega] at g3
        exact g3.symm
      · refine ⟨τ - 1, by omega, by omega, ?_⟩
        have := entA_cont hI h hret hseq hown mv hmv (τ := τ - 1) (by omega)
          (by rw [show τ - 1 + 1 = τ by omega]; exact hb)
        rw [show τ - 1 + 1 = τ by omega] at this
        exact this.symm

open Classical in
/-- **Zero-player length in switches, walls allowed** (`zp_length_switch` without the wall-free
start): `L ≤ (#switches + 1) · (k + 3)² k⁴` for injective zero-player single-lock runs. -/
theorem zp_length_switch_w (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    L ≤ (((Finset.range (L - 1)).filter (fun t => Sw I conf L mv (t + 1))).card + 1) *
      srunW k := by
  refine seg_count (fun t => Sw I conf L mv (t + 1)) (srunW k) L ?_ L le_rfl
  intro p q hpq hqL hno
  set c := Nat.findGreatest (fun b => Sw I conf L mv b) p with hc
  have hcp : c ≤ p := Nat.findGreatest_le p
  have hns : ∀ b, c < b → b + 1 < q → Bnc L mv b →
      gap (Bnc L mv) b ≤ b ∧ c ≤ b - gap (Bnc L mv) b ∧
        entA I conf mv (b + 1) = relA I conf mv (b - gap (Bnc L mv) b) := by
    intro b h1 h2 hb
    have hnsw : ¬ Sw I conf L mv b := by
      by_cases hbp : b ≤ p
      · exact Nat.findGreatest_is_greatest h1 hbp
      · have := hno (b - 1) (by omega) (by omega)
        rwa [show b - 1 + 1 = b by omega] at this
    have hx : gap (Bnc L mv) b ≤ b ∧
        entA I conf mv (b + 1) = relA I conf mv (b - gap (Bnc L mv) b) := by
      by_contra hx
      exact hnsw ⟨hb, hx⟩
    refine ⟨hx.1, ?_, hx.2⟩
    by_cases hc0 : c = 0
    · rw [hc0]; exact Nat.zero_le _
    · have hcs : Sw I conf L mv c := Nat.findGreatest_of_ne_zero hc.symm hc0
      have hfr := gap_free (bnc := Bnc L mv) (t := b)
      by_contra hlt
      exact hfr c (by omega) h1 hcs.1
  have := srun_window_w hI hS h hret hseq hown mv hmv hnf hinj (p := c) (q := q) (by omega) hqL
    hns
  omega

open Classical in
/-- **End-to-end for arbitrary digraphs given a switch bound, any start** (`zp_dist_of_switches`
without the wall-free start): along a zero-player trajectory (single locks, owners, no free
states, return property), a switch bound `S₀` on injective prefixes gives reach
`≤ (S₀ + 1)(k + 3)² k⁴` for every configuration of the trajectory and every cheapest run to it. -/
theorem zp_dist_of_switches_w (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L) (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (S₀ : ℕ)
    (hW : ∀ L', L' ≤ L → (∀ a b, a < b → b ≤ L' → conf a ≠ conf b) →
      ((Finset.range (L' - 1)).filter (fun t => Sw I conf L' mv (t + 1))).card ≤ S₀)
    {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ (S₀ + 1) * srunW k ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ (S₀ + 1) * srunW k := by
  have hreach := reach_of_inj_bound h hseq mv hmv ((S₀ + 1) * srunW k) fun L' hL' hinj => by
    have hl := zp_length_switch_w (L := L') hI hS (isRun_mono h hL') (retProp_mono hret hL')
      (fun t ht => hseq t (by omega)) (fun t ht => hown t (by omega)) mv
      (fun t ht => hmv t (by omega)) (fun t ht => hnf t (by omega)) hinj
    exact hl.trans (Nat.mul_le_mul_right _ (by have := hW L' hL' hinj; omega))
  have hex : ∃ N, N ≤ (S₀ + 1) * srunW k ∧ Reach I (conf 0) (conf j) N := by
    by_cases hjP : j ≤ (S₀ + 1) * srunW k
    · exact ⟨j, hjP, reach_prefix h mv hmv hj⟩
    · obtain ⟨j', hj', e⟩ := hreach j hj
      exact ⟨j', hj', by rw [e]; exact reach_prefix h mv hmv (by omega)⟩
  refine ⟨hex, ?_⟩
  intro conf' o' L' hs h0 hL
  obtain ⟨N, hN, hr⟩ := hex
  exact (hs.2 N (by rw [h0, hL]; exact hr)).trans hN

end SRunW

section OldPickups

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
/-- The **import moves** of a window `[p, q)` after its first move: moves `τ ∈ (p, q)` entering an
adjacency that no move of `[p, τ)` released (an *old* hole, present at the window start). -/
noncomputable def impMoves (I : Inst k m) (conf : ℕ → Conf k m) (mv : ℕ → Fin k) (p q : ℕ) :
    Finset ℕ :=
  (Finset.Ico (p + 1) q).filter (fun τ =>
    ¬ ∃ τ', p ≤ τ' ∧ τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ)

/-- The window bound in the number `J` of import moves. -/
def impB (k J : ℕ) : ℕ := (k + J + 2) ^ (J + 1) * k ^ (2 * J + 2)

lemma impB_mono {k J J' : ℕ} (hk : 0 < k) (hJ : J ≤ J') : impB k J ≤ impB k J' := by
  unfold impB
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hk (by omega))
  calc (k + J + 2) ^ (J + 1) ≤ (k + J' + 2) ^ (J + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (k + J' + 2) ^ (J' + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **A window is long only if it re-uses many old holes** (any single-lock injective run, walls
allowed).  `q - p ≤ (k + J + 2)^(J + 1) · k^(2J + 2)` where `J = |impMoves p q|` is the number of
moves after the first that enter an adjacency not released inside the window. -/
theorem old_import_window (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) :
    q - p ≤ impB k (impMoves I conf mv p q).card := by
  classical
  rcases Nat.eq_or_lt_of_le hpq with e | hlt
  · subst e; simp
  have hk : 0 < k := Fin.pos (mv p)
  set Imp := impMoves I conf mv p q with hImp
  set Hs : Finset (Sym2 (Fin k)) := insert (entA I conf mv p) (Imp.image (entA I conf mv))
    with hHs
  set U : Finset (Fin k) := insert (mv p) (Imp.image mv) with hU
  have hHc : Hs.card ≤ Imp.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  have hUc : U.card ≤ Imp.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  have hw := import_window_w hI hS h hown mv hmv hnf hinj hpq hqL Hs U ?_
  · refine hw.trans ?_
    unfold impB
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hk (by omega))
    calc (k + Hs.card + 1) ^ Hs.card ≤ (k + Imp.card + 2) ^ Hs.card :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (k + Imp.card + 2) ^ (Imp.card + 1) := Nat.pow_le_pow_right (by omega) hHc
  · intro τ h1 h2
    rcases Nat.eq_or_lt_of_le h1 with e | hl
    · subst e; left; exact ⟨by simp [hHs, entA], by simp [hU]⟩
    · by_cases hex : ∃ τ', p ≤ τ' ∧ τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ
      · right
        obtain ⟨τ', a1, a2, a3⟩ := hex
        exact ⟨τ', a1, a2, a3⟩
      · left
        have hm : τ ∈ Imp := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h2⟩, hex⟩
        refine ⟨?_, ?_⟩
        · show entA I conf mv τ ∈ Hs
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)

/-- **In zero-player runs only pick-ups import.**  An import move `τ > p` of a zero-player run
(return property) is the second move of a bounce: a continuation enters the adjacency released by
the move before it (`entA_cont`). -/
lemma imp_is_pickup (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {p q τ : ℕ} (hqL : q ≤ L)
    (hτ : τ ∈ impMoves I conf mv p q) : mv τ = mv (τ - 1) ∧ Bnc L mv (τ - 1) := by
  classical
  obtain ⟨hr, hno⟩ := Finset.mem_filter.1 hτ
  rw [Finset.mem_Ico] at hr
  by_contra hb
  have hne : mv (τ - 1 + 1) ≠ mv (τ - 1) := by
    rw [show τ - 1 + 1 = τ by omega]
    intro e; exact hb ⟨e, ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact e⟩⟩
  have := entA_cont hI h hret hseq hown mv hmv (τ := τ - 1) (by omega) hne
  rw [show τ - 1 + 1 = τ by omega] at this
  exact hno ⟨τ - 1, by omega, by omega, this.symm⟩

/-- **Zero-player windows: cost exponential only in old pick-ups.**  In an injective zero-player
single-lock run, a window `[p, q)` has `q - p ≤ (k + J + 2)^(J + 1) k^(2J + 2)`, where `J` counts
the bounces `τ - 1` in the window whose pick-up `τ` takes an *old* hole (not released inside the
window).  Non-switch bounces whose previous bounce lies in the window never count, and by HD's
non-branching (`sw_sigma`, `sw_sigma_inj`) each switch chain contributes at most one old pick-up per
window (its later members consume holes frozen inside the window): **`J ≤ 1 + #(switch chains
active in the window)`**. -/
theorem pickup_window (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) :
    q - p ≤ impB k ((impMoves I conf mv p q).filter (fun τ => Bnc L mv (τ - 1))).card := by
  classical
  have hw := old_import_window hI hS h hown mv hmv hnf hinj hpq hqL
  have he : (impMoves I conf mv p q).filter (fun τ => Bnc L mv (τ - 1)) =
      impMoves I conf mv p q := by
    apply Finset.filter_true_of_mem
    intro τ hτ
    exact (imp_is_pickup hI h hret hseq hown mv hmv hqL hτ).2
  rw [he]; exact hw

end OldPickups

end ZeroPlayer
end MX
