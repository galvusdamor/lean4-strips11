import StripsOneOne.MXBreakout

/-!
# Revisits repeat configurations (§47, upper-bound path, round 5)

Continues `MXBreakout.lean`.

**Formal results** (namespace `MX.ZeroPlayer`).
* **`revisit_repeat`** (no symmetry needed): let `v` bounce at `t₀`, let its last earlier move `τ`
  lie in the epoch before `t₀`, and let no bounce occur until the mirror has run back to `τ + 1`.
  Then the next move is `v`'s *transit* back into its pre-`τ` state, and the configuration after
  it is exactly `conf τ`: `mv (2t₀ - τ + 1) = v` and `conf (2t₀ - τ + 2) = conf τ`.
  (The mirror restores `conf (τ + 1)` up to `v`; the forced continuation re-enters the state `v`
  left at `τ`.)  Only the hole headings differ, and configurations do not record them.
* **`rv_repeat`**: every genuine revisit bounce (`IsRV`, not first, not last) forces a
  configuration repeat.  **`rv_card_le_two`**: in a run without repeated configurations at most
  two bounces are `IsRV` (the first and the last).
* **`sym_zp_bounces`, `sym_zp_length`** — *closed theorem*: a zero-player single-lock run with the
  return property, no free states, owners respected, every step a move, symmetric token digraphs
  and **no repeated configuration** has at most `2 (2k + 2) M` bounces and length
  `L ≤ (2 (2k + 2) M + 1) · M`, `M` the bounce-free window bound (`epoch_bound`).
* **`reach_of_inj_bound`**, **`sym_zp_reach`**: for an arbitrary zero-player run of this kind
  (repeats allowed) every configuration of the run already occurs at a time
  `≤ (2 (2k + 2) M + 1) · M` — with `det_exact` the cheapest distance to it is polynomial.
* General digraphs: `IsDrop` (epoch shorter than the previous one), **`drop_bounce_chain`**
  (`#bounces ≤ #(IsRV ∨ IsDrop) · (2k + 2) M`), **`drop_oneway`** (in an injective run every drop
  before `L - 2` is a one-way stop), **`zp_length_drop`** (injective:
  `L ≤ ((W + 2)(2k + 2) M + 1) · M`, `W` = number of drops).
* **`SccSym`** (inside every strongly connected part of the arc relation all arcs are two-way):
  `path_run`, **`oneway_once`**, `oneway_card` (at most `m` one-way moves), `drop_src_lt`,
  **`drop_card_scc`** (`W ≤ m + 1`), **`scc_zp_length`** (`L ≤ ((m + 3)(2k + 2) M + 1) · M`),
  **`scc_zp_reach`**.

**Consequence for the hardness path.**  Revisits (the travelling hole passing the bouncing router
twice in one epoch, HD's "round the island cycle") never occur in the injective prefix, so in a
cheapest/zero-player run epochs shrink only at **one-way arcs** (`gap_drop`).  Symmetric and
SCC-symmetric token digraphs are polynomial; an exponential family must stop mirrors
exponentially often at **one-way arcs inside strongly connected parts** of token digraphs (e.g.
rotor triangles).  **Open:** bound such drops (`ro/sec47/paths.md`, UB-11..UB-13).
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

section Revisit

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Revisit ⇒ transit ⇒ repeat.**  Let `v = mv t₀` bounce at `t₀` and let `τ < t₀` be its last
earlier move (`v` idle in `(τ, t₀)`), with no bounce in `[τ, t₀)` (the epoch) nor in
`(t₀, 2t₀ - τ]` (the mirror).  Then the move at `2t₀ - τ + 1` is `v`'s transit back into the
state it left at `τ`, and the configuration after it equals `conf τ`. -/
theorem revisit_repeat (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t₀ τ : ℕ} (hτ : τ < t₀) (hmvτ : mv τ = mv t₀)
    (hvlast : ∀ τ', τ < τ' → τ' < t₀ → mv τ' ≠ mv t₀)
    (hfree₀ : ∀ τ', τ ≤ τ' → τ' < t₀ → mv (τ' + 1) ≠ mv τ')
    (hb : mv (t₀ + 1) = mv t₀)
    (hfree : ∀ τ', t₀ < τ' → τ' ≤ 2 * t₀ - τ → mv (τ' + 1) ≠ mv τ')
    (hL : 2 * t₀ - τ + 1 < L) :
    mv (2 * t₀ - τ + 1) = mv t₀ ∧ conf (2 * t₀ - τ + 2) = conf τ := by
  have hτ2 : τ + 2 ≤ t₀ := by
    by_contra hc
    have := hfree₀ τ le_rfl hτ
    rw [show τ + 1 = t₀ by omega, hmvτ] at this
    exact this rfl
  set v := mv t₀ with hvdef
  set n := t₀ - τ - 1 with hn
  obtain ⟨hm, hc, hs⟩ := mirror hI h hret hseq hown mv hmv (t := t₀) (n := n) (by omega)
    (by omega) hb
    (fun τ' a b => by
      have := hfree₀ (τ' - 1) (by omega) (by omega)
      rwa [show τ' - 1 + 1 = τ' by omega] at this)
    (fun τ' a b => hvlast τ' (by omega) b)
    (fun i a b => by
      have := hfree (t₀ + i) (by omega) (by omega)
      rwa [show t₀ + i + 1 = t₀ + 1 + i by omega] at this) n le_rfl
  rw [show t₀ - n = τ + 1 by omega] at hm hc hs
  set w := mv (τ + 1) with hwdef
  -- the step after the mirror is a continuation
  have hne : mv (2 * t₀ - τ + 1) ≠ mv (2 * t₀ - τ) := by
    have := hfree (2 * t₀ - τ) (by omega) le_rfl
    exact this
  have hc1 := cont_of_ne hI h hret hseq mv hmv (t := 2 * t₀ - τ) (by omega) hne
  rw [show 2 * t₀ - τ = t₀ + 1 + n by omega, hm, hs, show t₀ + 1 + n + 2 = 2 * t₀ - τ + 2 by omega,
    show t₀ + 1 + n + 1 = 2 * t₀ - τ + 1 by omega] at hc1
  -- the continuation at `τ`
  have hne' : mv (τ + 1) ≠ mv τ := hfree₀ τ le_rfl hτ
  have hc2 := cont_of_ne hI h hret hseq mv hmv (t := τ) (by omega) hne'
  rw [hmvτ] at hc2
  have hB : conf (2 * t₀ - τ + 2) (mv (2 * t₀ - τ + 1)) = conf τ v := by
    have e := hI _ _ hc1
    rw [hc2] at e
    exact (Option.some.inj e).symm
  have hmover : mv (2 * t₀ - τ + 1) = v := by
    have e1 := hown (2 * t₀ - τ + 2) (by omega) (mv (2 * t₀ - τ + 1))
    rw [hB, hown τ (by omega)] at e1
    exact e1.symm
  refine ⟨hmover, ?_⟩
  have hst := conf_step h mv hmv (t := 2 * t₀ - τ + 1) hL
  rw [hB, hmover, show 2 * t₀ - τ + 1 = t₀ + 2 + n by omega, hc] at hst
  rw [show 2 * t₀ - τ + 2 = t₀ + 2 + n + 1 by omega, hst, Function.update_idem]
  have hst' := conf_step h mv hmv (t := τ) (by omega)
  rw [hmvτ] at hst'
  rw [hst', Function.update_idem, Function.update_eq_self]

/-- The last time in `[a, b)` at which a decidable predicate holds, if it holds at `a`. -/
lemma exists_last {P : ℕ → Prop} [DecidablePred P] {a b : ℕ} (hab : a < b) (ha : P a) :
    ∃ c, a ≤ c ∧ c < b ∧ P c ∧ ∀ d, c < d → d < b → ¬ P d := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, by omega, ha, fun d h1 h2 => by omega⟩
  | succ b hab ih =>
    by_cases hb : P b
    · exact ⟨b, by omega, by omega, hb, fun d h1 h2 => by omega⟩
    · obtain ⟨c, h1, h2, h3, h4⟩ := ih
      refine ⟨c, h1, by omega, h3, fun d hd1 hd2 => ?_⟩
      rcases Nat.lt_or_ge d b with hlt | hge
      · exact h4 d hd1 hlt
      · rw [show d = b by omega]; exact hb

/-- **A genuine revisit bounce forces a configuration repeat.**  If the bounce `t` is `IsRV`
through its third clause (the router `v` bouncing at the previous bounce `t₀ = t - gap t` also
moved inside the mirror window, within its epoch), then some configuration repeats before
`t + 1`: the mirror runs back to `v`'s last earlier move `τ` and `v`'s transit restores
`conf τ` (`revisit_repeat`). -/
theorem rv_repeat (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t : ℕ} (hbt : Bnc L mv t) (hg : gap (Bnc L mv) t ≤ t)
    (hrv : ∃ τ, t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) t ≤ τ ∧ τ < t - gap (Bnc L mv) t ∧
      t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) (t - gap (Bnc L mv) t) ≤ τ ∧
      mv τ = mv (t - gap (Bnc L mv) t)) :
    ∃ a b, a < b ∧ b ≤ t + 1 ∧ conf a = conf b := by
  classical
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set g₀ := gap (Bnc L mv) t₀ with hg₀def
  have hg1 : 1 ≤ g := one_le_gap (bnc := Bnc L mv) t
  have hb₀ : Bnc L mv t₀ := gap_bnc hg
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  have hfr₀ := gap_free (bnc := Bnc L mv) (t := t₀)
  obtain ⟨τ₁, h1, h2, h3, h4⟩ := hrv
  obtain ⟨τ, hτ1, hτ2, hτ3, hτ4⟩ := exists_last (P := fun x => mv x = mv t₀) h2 h4
  have htL := hbt.1
  have key := revisit_repeat hI h hret hseq hown mv hmv (t₀ := t₀) (τ := τ) hτ2 hτ3
    (fun τ' a b => hτ4 τ' a b)
    (fun τ' a b e => hfr₀ τ' (by omega) b ⟨by omega, e⟩) hb₀.2
    (fun τ' a b e => hfr τ' (by omega) (by omega) ⟨by omega, e⟩) (by omega)
  exact ⟨τ, 2 * t₀ - τ + 2, by omega, by omega, key.2.symm⟩

open Classical in
/-- **Injective runs have at most two `IsRV` bounces** (the first bounce and the bounce at
`L - 2`): genuine revisits force repeats (`rv_repeat`). -/
theorem rv_card_le_two (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    ((Finset.range (L - 1)).filter (IsRV L mv)).card ≤ 2 := by
  classical
  set A := (Finset.range (L - 1)).filter (fun t => Bnc L mv t ∧ t < gap (Bnc L mv) t) with hA
  have hsub : (Finset.range (L - 1)).filter (IsRV L mv) ⊆ insert (L - 2) A := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htr, hbt, hc⟩ := ht
    rcases hc with hc | hc | hc
    · exact Finset.mem_insert_of_mem (by rw [hA, Finset.mem_filter, Finset.mem_range]; exact
        ⟨htr, hbt, hc⟩)
    · rw [show t = L - 2 by omega]; exact Finset.mem_insert_self _ _
    · exfalso
      by_cases hg : gap (Bnc L mv) t ≤ t
      · obtain ⟨a, b, hab, hb, e⟩ := rv_repeat hI h hret hseq hown mv hmv hbt hg hc
        exact hinj a b hab (by have := hbt.1; omega) e
      · obtain ⟨τ, h1, h2, -⟩ := hc
        omega
  have hA1 : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hA, Finset.mem_filter] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := gap_le (bnc := Bnc L mv) b
      exact gap_free (bnc := Bnc L mv) (t := b) a (by omega) hlt ha.2.1
    · have := gap_le (bnc := Bnc L mv) a
      exact gap_free (bnc := Bnc L mv) (t := a) b (by omega) hlt hb.2.1
  calc ((Finset.range (L - 1)).filter (IsRV L mv)).card ≤ (insert (L - 2) A).card :=
        Finset.card_le_card hsub
    _ ≤ A.card + 1 := Finset.card_insert_le _ _
    _ ≤ 2 := by omega

end Revisit

/-! ### Symmetric digraphs: the closed theorem -/

section Symmetric

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma isRun_mono (h : IsRun I conf o L) {L' : ℕ} (hL : L' ≤ L) : IsRun I conf o L' :=
  fun t ht => h t (by omega)

lemma retProp_mono (h : RetProp I conf o L) {L' : ℕ} (hL : L' ≤ L) : RetProp I conf o L' :=
  fun z a b hb => h z a b (by omega)

/-- **Symmetric digraphs: bounces.**  A zero-player single-lock run with the return property,
owners respected, no free states, every step a move, symmetric token digraphs, bounce-free
windows of at most `M` moves, and **no repeated configuration**, has at most `2 (2k + 2) M`
bounces (`sym_bounce_chain` + `rv_card_le_two`). -/
theorem sym_zp_bounces (hsym : ∀ s s', I.edge s s' → I.edge s' s)
    (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M)
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    ((Finset.range (L - 1)).filter (Bnc L mv)).card ≤ 2 * ((2 * k + 2) * M) := by
  classical
  have h1 := sym_bounce_chain hsym hI hS h hret hseq hown mv hmv hnf M hep
  have h2 := rv_card_le_two hI h hret hseq hown mv hmv hinj
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-- **Symmetric digraphs are polynomial (injective zero-player runs).**  Under the hypotheses of
`sym_zp_bounces`, `L ≤ (2 (2k + 2) M + 1) · M`; with `epoch_bound`, `M ≤ (k + 1) k²` for the
component of the travelling hole. -/
theorem sym_zp_length (hsym : ∀ s s', I.edge s s' → I.edge s' s)
    (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M)
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    L ≤ (2 * ((2 * k + 2) * M) + 1) * M := by
  classical
  have h1 := zp_length hI h hret hseq mv hmv M hep
  have hB : (Finset.range (L - 1)).filter (fun t => mv (t + 1) = mv t) =
      (Finset.range (L - 1)).filter (Bnc L mv) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Bnc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  rw [hB] at h1
  have h2 := sym_zp_bounces hsym hI hS h hret hseq hown mv hmv hnf M hep hinj
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

/-- **Reach from an injective-prefix bound.**  If every injective prefix of a zero-player run of
moves has length `≤ P`, then every configuration of the run occurs at a time `≤ P` (cut at the
first repeat; nothing new appears afterwards by `zp_repeat`). -/
theorem reach_of_inj_bound (h : IsRun I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) (P : ℕ)
    (trunc : ∀ L', L' ≤ L → (∀ a b, a < b → b ≤ L' → conf a ≠ conf b) → L' ≤ P) :
    ∀ j, j ≤ L → ∃ j', j' ≤ P ∧ conf j = conf j' := by
  classical
  by_cases hrep : ∃ b, b ≤ L ∧ ∃ a, a < b ∧ conf a = conf b
  · obtain ⟨hbL, a, hab, e⟩ := Nat.find_spec hrep
    have hb1 : Nat.find hrep - 1 ≤ P :=
      trunc (Nat.find hrep - 1) (by omega) (fun a' b' hab' hb' e' =>
        Nat.find_min hrep (m := b') (by omega) ⟨by omega, a', hab', e'⟩)
    obtain ⟨s₀, -⟩ := hmv 0 (by omega)
    have hex : ∀ t, ∃ p : Fin k × Fin m, t < L → o t = some p := by
      intro t
      by_cases ht : t < L
      · obtain ⟨s, hs⟩ := hmv t ht
        exact ⟨(mv t, s), fun _ => hs⟩
      · exact ⟨(mv t, s₀), fun h' => absurd h' ht⟩
    choose ref href using hex
    intro j hj
    obtain ⟨j', hj', e'⟩ := zp_repeat h hseq href hab e j hj
    exact ⟨j', by omega, e'⟩
  · push Not at hrep
    have := trunc L le_rfl (fun a b hab hb e => hrep b hb a hab e)
    intro j hj
    exact ⟨j, by omega, rfl⟩

/-- **Symmetric digraphs: every configuration of a zero-player run is reached early.**  For a
zero-player run of moves (repeats allowed) with symmetric token digraphs, single locks, the
return property, no free states and bounce-free windows `≤ M`, every configuration of the run
occurs at some time `≤ (2 (2k + 2) M + 1) · M` (`reach_of_inj_bound` + `sym_zp_length`).  With
`det_exact` the cheapest distance to any configuration of the trajectory is polynomial. -/
theorem sym_zp_reach (hsym : ∀ s s', I.edge s s' → I.edge s' s)
    (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M) :
    ∀ j, j ≤ L → ∃ j', j' ≤ (2 * ((2 * k + 2) * M) + 1) * M ∧ conf j = conf j' :=
  reach_of_inj_bound h hseq mv hmv _ fun L' hL' hinj =>
    sym_zp_length (L := L') hsym hI hS (isRun_mono h hL') (retProp_mono hret hL')
      (fun t ht => hseq t (by omega)) (fun t ht => hown t (by omega)) mv
      (fun t ht => hmv t (by omega)) (fun t ht => hnf t (by omega)) M
      (fun p q hpq hq hc => hep p q hpq (by omega) hc) hinj

end Symmetric

/-! ### General digraphs: only one-way drops remain -/

section Drop

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A *drop* bounce: the epoch ending at the bounce `t` is shorter than the previous one. -/
def IsDrop (L : ℕ) (mv : ℕ → Fin k) (t : ℕ) : Prop :=
  Bnc L mv t ∧ gap (Bnc L mv) t ≤ t ∧
    gap (Bnc L mv) t < gap (Bnc L mv) (t - gap (Bnc L mv) t)

open Classical in
/-- **Bounces ≤ (revisits + drops) · (2k + 2) · M** (any digraphs).  Between revisit and drop
bounces the epoch length never decreases, M-bounces keep it and are never consecutive except in
streaks (`mb_gap_lt`, `streak_le_k`): potential `(2k + 2)(M - gap) + 2(k - streak) + [not M]`. -/
theorem drop_bounce_chain (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M) :
    ((Finset.range (L - 1)).filter (Bnc L mv)).card ≤
      ((Finset.range (L - 1)).filter (fun t => IsRV L mv t ∨ IsDrop L mv t)).card *
        ((2 * k + 2) * M) := by
  have hM1 : ∀ t, Bnc L mv t → 1 ≤ M := fun t ht =>
    (one_le_gap (bnc := Bnc L mv) t).trans (gap_le_M hI h hret hseq mv hmv M hep ht)
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have : ((Finset.range (L - 1)).filter (Bnc L mv)).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ ht => by
        have := hM1 t ht; omega)
    omega
  have key := chain_count (bnc := Bnc L mv) (H := fun t => IsRV L mv t ∨ IsDrop L mv t)
    (fun t => (2 * k + 2) * (M - gap (Bnc L mv) t) + 2 * (k - streak (Bnc L mv) t) +
      (if IsMB L mv t then 0 else 1))
    ((2 * k + 2) * (M - 1) + 2 * k + 1)
    (fun t ht => by rcases ht with ht | ht; exacts [ht.1, ht.1]) ?_ ?_ (L - 1)
  · refine key.trans (Nat.mul_le_mul_left _ ?_)
    have : (2 * k + 2) * M = (2 * k + 2) * (M - 1) + (2 * k + 2) := by
      rw [show M = M - 1 + 1 by omega, Nat.mul_succ]; simp
    omega
  · intro t hbt
    have hg1 := one_le_gap (bnc := Bnc L mv) t
    have := Nat.mul_le_mul_left (2 * k + 2) (show M - gap (Bnc L mv) t ≤ M - 1 by omega)
    split_ifs <;> omega
  · intro t hbt hnH
    have hgM := gap_le_M hI h hret hseq mv hmv M hep hbt
    have hg1 := one_le_gap (bnc := Bnc L mv) t
    have hg : gap (Bnc L mv) t ≤ t := by
      by_contra hc; exact hnH (Or.inl ⟨hbt, Or.inl (by omega)⟩)
    have hnrv : ∀ τ, t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) t ≤ τ → τ < t - gap (Bnc L mv) t →
        t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) (t - gap (Bnc L mv) t) ≤ τ →
        mv τ ≠ mv (t - gap (Bnc L mv) t) := fun τ h1 h2 h3 e =>
      hnH (Or.inl ⟨hbt, Or.inr (Or.inr ⟨τ, h1, h2, h3, e⟩)⟩)
    refine ⟨hg, ?_⟩
    set g := gap (Bnc L mv) t with hgdef
    set t₀ := t - g with ht₀
    set g₀ := gap (Bnc L mv) t₀ with hg₀def
    have hb₀ : Bnc L mv t₀ := gap_bnc hg
    have hg₀M := gap_le_M hI h hret hseq mv hmv M hep hb₀
    have hg₀1 := one_le_gap (bnc := Bnc L mv) t₀
    rcases Nat.lt_trichotomy g g₀ with hlt | heq | hgt
    · exact absurd (Or.inr ⟨hbt, hg, hlt⟩) hnH
    · have hMB : IsMB L mv t := by
        refine ⟨hg, heq.le, fun τ h1 h2 e => hnrv τ (by omega) h2 (by omega) e⟩
      simp only [hMB, ↓reduceIte]
      rcases Nat.lt_or_ge g 2 with hg2 | hg2
      · have hge1 : g = 1 := by omega
        have hb0 : Bnc L mv (t - 1) := by have := gap_bnc hg; rwa [← hgdef, hge1] at this
        have hst : streak (Bnc L mv) t = streak (Bnc L mv) (t - 1) + 1 := by
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          rw [show t' + 1 - 1 = t' by omega] at hb0 ⊢
          exact streak_succ_of hb0
        have hk := streak_le_k hS hret hown mv hmv hnf (t := t) (by have := hbt.1; omega)
        have e1 : M - g₀ = M - g := by omega
        rw [e1, show t₀ = t - 1 by omega]
        split_ifs <;> omega
      · have hMB₀ : ¬ IsMB L mv t₀ := fun hc => by
          have : g < g₀ := mb_gap_lt hI hS h hret hseq hown mv hmv hnf hbt hMB hc hg2
          omega
        simp only [hMB₀, ↓reduceIte]
        rw [streak_eq_zero_of_gap hg2, streak_eq_zero_of_gap (bnc := Bnc L mv) (t := t₀)
          (by omega), ← heq]
        omega
    · have hg₀1' : 1 ≤ g₀ := hg₀1
      have hg2 : 2 ≤ g := by omega
      have hs0 := streak_eq_zero_of_gap (bnc := Bnc L mv) (t := t) hg2
      rw [hs0]
      have h1 := Nat.mul_le_mul_left (2 * k + 2) (show (M - g) + 1 ≤ M - g₀ by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      split_ifs <;> omega

/-- **In an injective run every drop is a one-way stop.**  If the epoch ending at the bounce `t`
is shorter than the previous one, then the router `w = mv (t₀ - gap t)` whose move would have
been undone next is not the bouncing router `v = mv t₀` and its forward arc is one-way
(`gap_drop'`; the revisit alternative forces a repeat by `rv_repeat`). -/
theorem drop_oneway (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t : ℕ} (hd : IsDrop L mv t) (hend : t + 2 < L) :
    mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t) ≠ mv (t - gap (Bnc L mv) t) ∧
      ¬ I.edge (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1)
          (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)))
        (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t)
          (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t))) := by
  obtain ⟨hbt, hg, hlt⟩ := hd
  rcases gap_drop' hI hS h hret hseq hown mv hmv hnf hbt hg hlt hend with ⟨τ, h1, h2, h3⟩ | hr
  · exfalso
    obtain ⟨a, b, hab, hb, e⟩ := rv_repeat hI h hret hseq hown mv hmv hbt hg
      ⟨τ, h1, h2, by omega, h3⟩
    exact hinj a b hab (by omega) e
  · exact hr

open Classical in
/-- **Injective zero-player runs: length from one-way drops.**  Any digraphs: with `W` the number
of drop bounces (each a one-way stop, `drop_oneway`),
`#bounces ≤ (W + 2)(2k + 2) M` and `L ≤ ((W + 2)(2k + 2) M + 1) · M`. -/
theorem zp_length_drop (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M)
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    ((Finset.range (L - 1)).filter (Bnc L mv)).card ≤
        (((Finset.range (L - 1)).filter (IsDrop L mv)).card + 2) * ((2 * k + 2) * M) ∧
      L ≤ ((((Finset.range (L - 1)).filter (IsDrop L mv)).card + 2) * ((2 * k + 2) * M) + 1) *
        M := by
  have h1 := drop_bounce_chain hI hS h hret hseq hown mv hmv hnf M hep
  have h2 := rv_card_le_two hI h hret hseq hown mv hmv hinj
  have h3 : ((Finset.range (L - 1)).filter (fun t => IsRV L mv t ∨ IsDrop L mv t)).card ≤
      ((Finset.range (L - 1)).filter (IsDrop L mv)).card + 2 := by
    rw [Finset.filter_or]
    exact (Finset.card_union_le _ _).trans (by omega)
  have hB := h1.trans (Nat.mul_le_mul_right _ h3)
  refine ⟨hB, ?_⟩
  have h4 := zp_length hI h hret hseq mv hmv M hep
  have hBe : (Finset.range (L - 1)).filter (fun t => mv (t + 1) = mv t) =
      (Finset.range (L - 1)).filter (Bnc L mv) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Bnc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  rw [hBe] at h4
  exact h4.trans (Nat.mul_le_mul_right _ (by omega))

end Drop

/-! ### One-way arcs between strongly connected parts are used once -/

section SccSym

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **SCC-symmetric digraphs**: every arc inside a strongly connected part of the arc relation
is two-way (an arc `s → s'` with a path back from `s'` to `s` has the reverse arc).  Symmetric
digraphs and acyclic ones qualify; a rotor cycle of length `≥ 3` does not. -/
def SccSym (I : Inst k m) : Prop :=
  ∀ s s', I.edge s s' → Relation.ReflTransGen I.edge s' s → I.edge s' s

/-- Symmetric digraphs are SCC-symmetric. -/
lemma sccSym_of_symm (hsym : ∀ s s', I.edge s s' → I.edge s' s) : SccSym I :=
  fun s s' he _ => hsym s s' he

/-- A token's states along a run follow arcs of its digraph. -/
lemma path_run (h : IsRun I conf o L) (w : Fin k) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) :
    Relation.ReflTransGen I.edge (conf a w) (conf b w) := by
  induction b, hab using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ b hab ih =>
    refine (ih (by omega)).trans ?_
    have hs := h b (by omega)
    cases hob : o b with
    | none => rw [hob] at hs; rw [hs]
    | some p =>
      obtain ⟨i, s'⟩ := p
      rw [hob] at hs
      by_cases hiw : w = i
      · subst hiw
        rw [hs.2, Function.update_self]
        exact Relation.ReflTransGen.single hs.1.1
      · rw [hs.2, Function.update_of_ne hiw]

/-- **A one-way arc of an SCC-symmetric digraph is crossed once**: after `w` moves along an arc
`σ → σ'` without reverse arc, it never sits on `σ` again. -/
lemma oneway_once (hsc : SccSym I) (h : IsRun I conf o L) {w : Fin k} {σ' : Fin m}
    {s₁ s₂ : ℕ} (h12 : s₁ < s₂) (hs₂ : s₂ ≤ L) (hmove : o s₁ = some (w, σ'))
    (hone : ¬ I.edge σ' (conf s₁ w)) : conf s₂ w ≠ conf s₁ w := by
  intro e
  have hst := h s₁ (by omega)
  rw [hmove] at hst
  have hp := path_run h w (a := s₁ + 1) (b := s₂) (by omega) hs₂
  rw [conf_succ_mover h (by omega) hmove, e] at hp
  exact hone (hsc _ _ hst.1.1 hp)

open Classical in
/-- **SCC-symmetric digraphs: at most `m` one-way moves** in any run of moves (one per source
state, `oneway_once`). -/
theorem oneway_card (hsc : SccSym I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) :
    ((Finset.range L).filter
      (fun s => ¬ I.edge (conf (s + 1) (mv s)) (conf s (mv s)))).card ≤ m := by
  have := Finset.card_le_card_of_injOn (fun s => conf s (mv s))
    (s := (Finset.range L).filter (fun s => ¬ I.edge (conf (s + 1) (mv s)) (conf s (mv s))))
    (t := (Finset.univ : Finset (Fin m))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using this
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
  have hw : mv a = mv b := by
    have e1 := hown a (by omega) (mv a)
    have e2 := hown b (by omega) (mv b)
    simp only at hab
    rw [hab] at e1
    exact e1.symm.trans e2
  have key : ∀ a b, a < L → b < L → a < b → mv a = mv b →
      ¬ I.edge (conf (a + 1) (mv a)) (conf a (mv a)) → conf a (mv a) ≠ conf b (mv b) := by
    intro a b ha hb hlt hw' hone e
    obtain ⟨s, hs⟩ := hmv a ha
    have hcs := conf_succ_mover h ha hs
    rw [hcs] at hone
    exact oneway_once hsc h hlt (by omega) hs hone ((congrArg (conf b) hw').trans e.symm)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key a b ha.1 hb.1 hlt hw ha.2 hab
  · exact key b a hb.1 ha.1 hlt hw.symm hb.2 hab.symm

/-- The one-way move behind a drop lies strictly inside the epoch before the previous bounce,
so it strictly increases with the drop. -/
lemma drop_src_lt {L : ℕ} {mv : ℕ → Fin k} {t₁ t₂ : ℕ} (hd₁ : IsDrop L mv t₁)
    (hd₂ : IsDrop L mv t₂) (h12 : t₁ < t₂) :
    t₁ - gap (Bnc L mv) t₁ - gap (Bnc L mv) t₁ < t₂ - gap (Bnc L mv) t₂ - gap (Bnc L mv) t₂ := by
  obtain ⟨hb₁, hg₁, hlt₁⟩ := hd₁
  obtain ⟨hb₂, hg₂, hlt₂⟩ := hd₂
  have hgl₁ := gap_le (bnc := Bnc L mv) (t₁ - gap (Bnc L mv) t₁)
  have hgo₁ := one_le_gap (bnc := Bnc L mv) t₁
  have hgo₂ := one_le_gap (bnc := Bnc L mv) t₂
  have hfr₂ := gap_free (bnc := Bnc L mv) (t := t₂)
  set g₂ := gap (Bnc L mv) t₂ with hg₂d
  set t₀ := t₂ - g₂ with ht₀
  have hfr₀ := gap_free (bnc := Bnc L mv) (t := t₀)
  have hgl₀ := gap_le (bnc := Bnc L mv) t₀
  have h1 : t₁ ≤ t₀ := by
    by_contra hc
    exact hfr₂ t₁ (by omega) h12 hb₁
  rcases Nat.eq_or_lt_of_le h1 with e | hlt
  · rw [← e] at hlt₂
    omega
  · have : t₁ < t₀ + 1 - gap (Bnc L mv) t₀ := by
      by_contra hc
      exact hfr₀ t₁ (by omega) hlt hb₁
    omega

open Classical in
/-- **SCC-symmetric digraphs: at most `m + 1` drops** in an injective zero-player run (each drop
before `L - 2` is a one-way stop, `drop_oneway`, at a one-way move that strictly increases with
the drop, `drop_src_lt`; at most `m` such moves, `oneway_card`). -/
theorem drop_card_scc (hsc : SccSym I) (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    ((Finset.range (L - 1)).filter (IsDrop L mv)).card ≤ m + 1 := by
  set D := (Finset.range (L - 1)).filter (fun t => IsDrop L mv t ∧ t + 2 < L) with hD
  have hsub : (Finset.range (L - 1)).filter (IsDrop L mv) ⊆ insert (L - 2) D := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    by_cases hend : t + 2 < L
    · exact Finset.mem_insert_of_mem (by rw [hD, Finset.mem_filter, Finset.mem_range]; exact
        ⟨ht.1, ht.2, hend⟩)
    · rw [show t = L - 2 by omega]; exact Finset.mem_insert_self _ _
  have hDc : D.card ≤ m := by
    refine (Finset.card_le_card_of_injOn
      (fun t => t - gap (Bnc L mv) t - gap (Bnc L mv) t) ?_ ?_).trans
      (oneway_card hsc h hown mv hmv)
    · intro t ht
      rw [hD, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ht
      obtain ⟨-, hd, hend⟩ := ht
      have hone := (drop_oneway hI hS h hret hseq hown mv hmv hnf hinj hd hend).2
      rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
      exact ⟨by simp only; omega, hone⟩
    · intro a ha b hb hab
      rw [hD, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := drop_src_lt ha.2.1 hb.2.1 hlt
        simp only at hab
        omega
      · have := drop_src_lt hb.2.1 ha.2.1 hlt
        simp only at hab
        omega
  calc ((Finset.range (L - 1)).filter (IsDrop L mv)).card ≤ (insert (L - 2) D).card :=
        Finset.card_le_card hsub
    _ ≤ D.card + 1 := Finset.card_insert_le _ _
    _ ≤ m + 1 := by omega

/-- **SCC-symmetric digraphs are polynomial (injective zero-player runs).**  If inside every
strongly connected part of every token digraph all arcs are two-way, a zero-player single-lock
run with the return property, no free states, owners respected, every step a move, bounce-free
windows `≤ M` and no repeated configuration has `L ≤ ((m + 3)(2k + 2) M + 1) · M`. -/
theorem scc_zp_length (hsc : SccSym I) (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M)
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    L ≤ ((m + 3) * ((2 * k + 2) * M) + 1) * M := by
  classical
  have h1 := (zp_length_drop hI hS h hret hseq hown mv hmv hnf M hep hinj).2
  have h2 := drop_card_scc hsc hI hS h hret hseq hown mv hmv hnf hinj
  refine h1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (by omega)) 1))

/-- **SCC-symmetric digraphs: every configuration of a zero-player run is reached early**, at a
time `≤ ((m + 3)(2k + 2) M + 1) · M` (`reach_of_inj_bound` + `scc_zp_length`). -/
theorem scc_zp_reach (hsc : SccSym I) (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M) :
    ∀ j, j ≤ L → ∃ j', j' ≤ ((m + 3) * ((2 * k + 2) * M) + 1) * M ∧ conf j = conf j' :=
  reach_of_inj_bound h hseq mv hmv _ fun L' hL' hinj =>
    scc_zp_length (L := L') hsc hI hS (isRun_mono h hL') (retProp_mono hret hL')
      (fun t ht => hseq t (by omega)) (fun t ht => hown t (by omega)) mv
      (fun t ht => hmv t (by omega)) (fun t ht => hnf t (by omega)) M
      (fun p q hpq hq hc => hep p q hpq (by omega) hc) hinj

end SccSym

end ZeroPlayer
end MX
