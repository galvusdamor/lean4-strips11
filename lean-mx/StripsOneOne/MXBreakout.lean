import StripsOneOne.MXBounceBound

/-!
# Bounces versus breakouts in zero-player runs (§47, upper-bound path)

Continues `MXBounceBound.lean`.  Bounces of a zero-player single-lock run split into
*M-bounces* (inside the mirror of the previous epoch, `IsMB`) and *F-bounces* (breakouts and the
first bounce, `IsFB`).  **`bounce_chain`**: `#bounces ≤ #F-bounces · (M + k + 1)`, `M` the
bounce-free window bound; with `zp_length` (**`zp_length_fb`**):
`L ≤ (#F · (M + k + 1) + 1) · M`.

Tools: `gap` (time since the last bounce), `streak` (consecutive bounces), the pure counting
lemma `chain_count`, the streak bound `streak_le_k`, and `mirror_chain_drop` (in a chain of
M-bounces the epoch length drops strictly, from `pickup_not_full`).

**Where epochs shrink** (section `Drop`).
* `move_ne`, `last_entry` (helpers).
* **`mirror_oneway`**: a bounce in the middle of a mirror (the next mirror move by `w ≠ v` due)
  needs `w`'s forward arc to be **one-way** (no arc back): otherwise the undo move is legal and
  not a back-move, contradicting zero-player.
* **`pickup_not_revisit`**: no pick-up right after the bouncing router's own earlier move.
* **`gap_drop`, `gap_drop'`**: an epoch is shorter than the previous one only if the previous
  bouncing router `v` was passed twice in the mirror window (*revisit*) or the next router to be
  undone used a one-way arc; **`mb_partial_oneway`**: partial M-bounces need one-way arcs.
* Symmetric digraphs (`∀ s s', edge s s' → edge s' s`; these satisfy "no induced directed
  triangle"): **`sym_drop`** (epochs shrink only at revisits), **`sym_mb_complete`** (every
  M-bounce ends a complete mirror), **`sym_mm_streak`** (no two M-bounces in a row except
  back-to-back bounces of one router), and **`sym_bounce_chain`**:
  `#bounces ≤ #revisit-bounces · (2k + 2) · M` (`IsRV`: the previous bouncing router was passed
  twice by the travelling hole in the mirror window; also counts first and last bounce).
* **`refusal_moved`** (no walls): the router refusing the hole released by a bounce's first move
  has moved since it last left that hole, or left it through a one-way arc;
  **`sym_refusal_moved`**: with symmetric digraphs it has moved.  (Formal core of HD-5's
  "second refusal at a router needs a move in between".)

**Open.**  Bound the revisit bounces (symmetric case) resp. the F-bounces (general case)
polynomially; see `ro/sec47/paths.md`, UB-10.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### Gaps and streaks of a predicate on times -/

section Gap

variable (bnc : ℕ → Prop) [DecidablePred bnc]

/-- Time since the last `bnc`-time: `gap bnc t = 1` if `bnc (t - 1)`, else one more than at
`t - 1`; `gap bnc 0 = 1`.  The epoch before `t` is `[t + 1 - gap t, t]`, and if `gap t ≤ t` then
`t - gap t` is the last `bnc`-time before `t` (`gap_bnc`, `gap_free`). -/
def gap : ℕ → ℕ
  | 0 => 1
  | t + 1 => if bnc t then 1 else gap t + 1

/-- The number of consecutive `bnc`-times right before `t`. -/
def streak : ℕ → ℕ
  | 0 => 0
  | t + 1 => if bnc t then streak t + 1 else 0

variable {bnc}

/-- `gap` after a `bnc`-time. -/
theorem gap_succ_of {t : ℕ} (h : bnc t) : gap bnc (t + 1) = 1 := by simp [gap, h]

/-- `gap` after a non-`bnc`-time. -/
theorem gap_succ_of_not {t : ℕ} (h : ¬ bnc t) : gap bnc (t + 1) = gap bnc t + 1 := by
  simp [gap, h]

/-- `streak` after a `bnc`-time. -/
theorem streak_succ_of {t : ℕ} (h : bnc t) : streak bnc (t + 1) = streak bnc t + 1 := by
  simp [streak, h]

/-- `streak` after a non-`bnc`-time. -/
theorem streak_succ_of_not {t : ℕ} (h : ¬ bnc t) : streak bnc (t + 1) = 0 := by
  simp [streak, h]

/-- The gap is positive. -/
theorem one_le_gap (t : ℕ) : 1 ≤ gap bnc t := by
  cases t with
  | zero => simp [gap]
  | succ t => by_cases h : bnc t <;> simp [gap, h]

/-- The gap is at most `t + 1`. -/
theorem gap_le (t : ℕ) : gap bnc t ≤ t + 1 := by
  induction t with
  | zero => simp [gap]
  | succ t ih =>
    by_cases h : bnc t
    · rw [gap_succ_of h]; omega
    · rw [gap_succ_of_not h]; omega

/-- If `gap t ≤ t`, then `t - gap t` is a `bnc`-time. -/
theorem gap_bnc {t : ℕ} (h : gap bnc t ≤ t) : bnc (t - gap bnc t) := by
  induction t with
  | zero => simp [gap] at h
  | succ t ih =>
    by_cases hb : bnc t
    · rw [gap_succ_of hb]; simpa using hb
    · rw [gap_succ_of_not hb] at h ⊢
      rw [show t + 1 - (gap bnc t + 1) = t - gap bnc t by omega]
      exact ih (by omega)

/-- No `bnc`-time strictly inside the epoch `[t + 1 - gap t, t)`. -/
theorem gap_free {t : ℕ} : ∀ τ, t + 1 - gap bnc t ≤ τ → τ < t → ¬ bnc τ := by
  induction t with
  | zero => intro τ _ h; omega
  | succ t ih =>
    intro τ h1 h2
    by_cases hb : bnc t
    · rw [gap_succ_of hb] at h1; omega
    · rw [gap_succ_of_not hb] at h1
      rcases Nat.lt_or_ge τ t with hlt | hge
      · exact ih τ (by omega) hlt
      · rw [show τ = t by omega]; exact hb

/-- A positive streak means the gap is one. -/
theorem gap_eq_one_of_streak {t : ℕ} (h : 1 ≤ streak bnc t) : gap bnc t = 1 := by
  cases t with
  | zero => simp [streak] at h
  | succ t =>
    by_cases hb : bnc t
    · exact gap_succ_of hb
    · rw [streak_succ_of_not hb] at h; omega

/-- A gap of at least two means the streak is zero. -/
theorem streak_eq_zero_of_gap {t : ℕ} (h : 2 ≤ gap bnc t) : streak bnc t = 0 := by
  by_contra hne
  have := gap_eq_one_of_streak (bnc := bnc) (t := t) (by omega)
  omega

/-- The streak is at most `t`. -/
theorem streak_le (t : ℕ) : streak bnc t ≤ t := by
  induction t with
  | zero => simp [streak]
  | succ t ih =>
    by_cases hb : bnc t
    · rw [streak_succ_of hb]; omega
    · rw [streak_succ_of_not hb]; omega

/-- The `streak t` times right before `t` are `bnc`-times. -/
theorem streak_bnc {t : ℕ} : ∀ i, i < streak bnc t → bnc (t - 1 - i) := by
  induction t with
  | zero => intro i h; simp [streak] at h
  | succ t ih =>
    intro i hi
    by_cases hb : bnc t
    · rw [streak_succ_of hb] at hi
      rcases i with _ | i
      · simpa using hb
      · have := ih i (by omega)
        rwa [show t + 1 - 1 - (i + 1) = t - 1 - i by omega]
    · rw [streak_succ_of_not hb] at hi; omega

/-- Counting a filter over `range (N + 1)`. -/
lemma card_filter_range_succ' (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    ((Finset.range (N + 1)).filter p).card =
      ((Finset.range N).filter p).card + if p N then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- **Chain counting.**  Let `H ⊆ bnc` and let a potential `P ≤ C` on `bnc`-times drop strictly
from the previous `bnc`-time `t - gap t` to every `bnc`-time `t ∉ H`.  Then the `bnc`-times are at
most `(C + 1)` times the `H`-times: every maximal chain of non-`H` times hangs off an `H`-time
(or is empty) and has at most `C` members. -/
theorem chain_count {bnc H : ℕ → Prop} [DecidablePred bnc] [DecidablePred H] (P : ℕ → ℕ)
    (C : ℕ) (hH : ∀ t, H t → bnc t) (hP : ∀ t, bnc t → P t ≤ C)
    (hstep : ∀ t, bnc t → ¬ H t → gap bnc t ≤ t ∧ P t < P (t - gap bnc t)) (N : ℕ) :
    ((Finset.range N).filter bnc).card ≤ ((Finset.range N).filter H).card * (C + 1) := by
  have key : ∀ N, ((Finset.range N).filter bnc).card +
      (if gap bnc N ≤ N then P (N - gap bnc N) else 0) ≤
        ((Finset.range N).filter H).card * (C + 1) := by
    intro N
    induction N with
    | zero => simp [gap]
    | succ N ih =>
      rw [card_filter_range_succ', card_filter_range_succ']
      by_cases hb : bnc N
      · rw [gap_succ_of hb]
        simp only [hb, ↓reduceIte, show 1 ≤ N + 1 by omega, show N + 1 - 1 = N by omega]
        by_cases hh : H N
        · simp only [hh, ↓reduceIte]
          have := hP N hb
          rw [Nat.add_mul]
          split_ifs at ih <;> omega
        · simp only [hh, ↓reduceIte, Nat.add_zero]
          obtain ⟨hg, hlt⟩ := hstep N hb hh
          simp only [hg, ↓reduceIte] at ih
          omega
      · have hh : ¬ H N := fun e => hb (hH N e)
        rw [gap_succ_of_not hb]
        simp only [hb, hh, ↓reduceIte, Nat.add_zero, Nat.add_le_add_iff_right,
          show N + 1 - (gap bnc N + 1) = N - gap bnc N by omega]
        exact ih
  have := key N
  omega

end Gap

/-! ### Bounces, M-bounces and F-bounces of a run -/

section Run

/-- A *bounce* at `t`: the moves at `t` and `t + 1` are made by the same token. -/
def Bnc (L : ℕ) (mv : ℕ → Fin k) (t : ℕ) : Prop := t + 1 < L ∧ mv (t + 1) = mv t

/-- Bounces are decidable. -/
instance (L : ℕ) (mv : ℕ → Fin k) : DecidablePred (Bnc L mv) :=
  fun t => inferInstanceAs (Decidable (t + 1 < L ∧ mv (t + 1) = mv t))

/-- An *M-bounce* (mirror bounce) at `t`: with `t₀ = t - gap t` the previous bounce and
`n = gap t - 1` the length of the epoch since, the mirror window `[t₀ - n, t₀)` lies inside the
epoch before `t₀` (`gap t ≤ gap t₀`) and contains no move of the router `mv t₀` bouncing at
`t₀`.  A bounce right after a bounce (`gap t = 1`) is always an M-bounce if `t ≥ 1`. -/
def IsMB (L : ℕ) (mv : ℕ → Fin k) (t : ℕ) : Prop :=
  gap (Bnc L mv) t ≤ t ∧ gap (Bnc L mv) t ≤ gap (Bnc L mv) (t - gap (Bnc L mv) t) ∧
    ∀ τ, t - gap (Bnc L mv) t - (gap (Bnc L mv) t - 1) ≤ τ → τ < t - gap (Bnc L mv) t →
      mv τ ≠ mv (t - gap (Bnc L mv) t)

/-- An *F-bounce* (breakout, or the first bounce): a bounce that is not an M-bounce. -/
def IsFB (L : ℕ) (mv : ℕ → Fin k) (t : ℕ) : Prop := Bnc L mv t ∧ ¬ IsMB L mv t

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Epochs are bounded by `M`.**  If every bounce-free window has at most `M` moves (`hep`, as in
`zp_length`), then the epoch ending at a bounce `t` has `gap t ≤ M`. -/
theorem gap_le_M (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M)
    {t : ℕ} (hbt : Bnc L mv t) : gap (Bnc L mv) t ≤ M := by
  have hgl := gap_le (bnc := Bnc L mv) t
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  have htL := hbt.1
  have := hep (t + 1 - gap (Bnc L mv) t) (t + 1) (by omega) (by omega) ?_
  · omega
  intro τ h1 h2 i s hot'
  obtain ⟨s₀, hot⟩ := hmv τ (by omega)
  have hi : i = mv (τ + 1) := by
    obtain ⟨s₁, hot₁⟩ := hmv (τ + 1) (by omega)
    rw [hot₁] at hot'
    exact ((Prod.mk.inj (Option.some.inj hot')).1).symm
  rcases seq_step hI h hret (by omega) (hseq τ (by omega)) hot hot' with e | hc
  · exact absurd ⟨by omega, hi.symm.trans e⟩ (hfr τ h1 (by omega))
  · exact hc

/-- **Streak bound.**  In a single-lock run with the return property and no free states, at most
`k` bounces occur in a row: during a streak one router moves alone, so its states are pairwise
distinct (`RetProp`), and with single locks distinct states point at distinct tokens. -/
theorem streak_le_k (hS : EarSingleLock I) (hret : RetProp I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {t : ℕ} (htL : t < L) :
    streak (Bnc L mv) t ≤ k := by
  classical
  set s := streak (Bnc L mv) t with hs
  have hsl : s ≤ t := streak_le t
  have hconst : ∀ j, j ≤ s → mv (t - j) = mv t := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hb := streak_bnc (bnc := Bnc L mv) (t := t) j (by omega)
      rw [show t - (j + 1) = t - 1 - j by omega, ← hb.2, show t - 1 - j + 1 = t - j by omega]
      exact ih (by omega)
  set v := mv t with hv
  have hconst' : ∀ τ, t - s ≤ τ → τ ≤ t → mv τ = v := fun τ h1 h2 => by
    have := hconst (t - τ) (by omega)
    rwa [show t - (t - τ) = τ by omega] at this
  have hdist : ∀ a b, t - s ≤ a → a < b → b ≤ t → conf b v ≠ conf a v := by
    intro a b ha hab hb e
    obtain ⟨s₀, hoa⟩ := hmv a (by omega)
    rw [hconst' a ha (by omega)] at hoa
    obtain ⟨τ, h1, h2, i, x, hτ, hiv, -⟩ := hret v a b (by omega) e a le_rfl hab s₀ hoa
    obtain ⟨x', hτ'⟩ := hmv τ (by omega)
    rw [hτ'] at hτ
    have : mv τ = i := (Prod.mk.inj (Option.some.inj hτ)).1
    exact hiv (by rw [← this]; exact hconst' τ (by omega) (by omega))
  let f : ℕ → Option (Fin k) := fun i => (I.twin (conf (t - i) v)).map I.owner
  have hinj : Set.InjOn f (Finset.range (s + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    obtain ⟨xi, hxi, -⟩ := not_freeSt (hnf (t - i) (by omega) v)
    obtain ⟨xj, hxj, -⟩ := not_freeSt (hnf (t - j) (by omega) v)
    simp only [f, hxi, hxj, Option.map_some, Option.some.injEq] at hij
    have hc : conf (t - i) v = conf (t - j) v :=
      hS _ _ _ _ hxi hxj (by rw [hown _ (by omega), hown _ (by omega)]) hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hdist (t - j) (t - i) (by omega) (by omega) (by omega) hc
    · exact hdist (t - i) (t - j) (by omega) (by omega) (by omega) hc.symm
  have := Finset.card_le_card_of_injOn f (s := Finset.range (s + 1))
    (t := (Finset.univ : Finset (Option (Fin k)))) (fun _ _ => Finset.mem_coe.2
      (Finset.mem_univ _)) hinj
  simp only [Finset.card_range, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at this
  omega

/-- **Mirror chains shorten.**  Three bounces at `t`, `t₀ = t + 1 + n`, `t₂ = t₀ + 1 + n`
(`n ≥ 1`), with no bounce in between, the epoch before `t` covering `[t - n, t)` without a move of
`mv t`, and `[t + 1, t₀)` without a move of `mv t₀`: impossible (single locks).  This is
`pickup_not_full` with all its hypotheses discharged by `mirror` and `no_double_return`. -/
theorem mirror_chain_drop (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {t n : ℕ} (hn1 : 1 ≤ n) (hnt : n ≤ t) (hL : t + 1 + n + 1 + n + 1 < L)
    (hb₁ : mv (t + 1) = mv t)
    (hfree₁ : ∀ τ, t - n ≤ τ → τ < t → mv (τ + 1) ≠ mv τ)
    (hv₁ : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hb₂ : mv (t + 1 + n + 1) = mv (t + 1 + n))
    (hfree₂ : ∀ τ, t + 1 ≤ τ → τ < t + 1 + n → mv (τ + 1) ≠ mv τ)
    (hv₂ : ∀ τ, t + 1 ≤ τ → τ < t + 1 + n → mv τ ≠ mv (t + 1 + n))
    (hb₃ : mv (t + 1 + n + 1 + n + 1) = mv (t + 1 + n + 1 + n))
    (hfree₃ : ∀ τ, t + 1 + n + 1 ≤ τ → τ < t + 1 + n + 1 + n → mv (τ + 1) ≠ mv τ) :
    False := by
  have hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1) := fun τ a b => by
    have := hfree₁ (τ - 1) (by omega) (by omega)
    rwa [show τ - 1 + 1 = τ by omega] at this
  have hfwd : ∀ j, 1 ≤ j → j ≤ n → mv (t + 1 + j) ≠ mv (t + j) := fun j a b => by
    have := hfree₂ (t + j) (by omega) (by omega)
    rwa [show t + j + 1 = t + 1 + j by omega] at this
  have hback' : ∀ τ, t + 1 + n - n < τ → τ ≤ t + 1 + n → mv τ ≠ mv (τ - 1) := fun τ a b => by
    have := hfree₂ (τ - 1) (by omega) (by omega)
    rwa [show τ - 1 + 1 = τ by omega] at this
  have hfwd₂ : ∀ j, 1 ≤ j → j ≤ n → mv (t + 1 + n + 1 + j) ≠ mv (t + 1 + n + j) :=
    fun j a b => by
      have := hfree₃ (t + 1 + n + j) (by omega) (by omega)
      rwa [show t + 1 + n + j + 1 = t + 1 + n + 1 + j by omega] at this
  -- the mirror after the bounce at `t`
  obtain ⟨hm₁, -, hs₁⟩ := mirror hI h hret hseq hown mv hmv (t := t) (n := n) hnt (by omega) hb₁
    hback hv₁ hfwd n le_rfl
  -- the mirror after the bounce at `t + 1 + n`
  obtain ⟨hm₂, -, hs₂⟩ := mirror hI h hret hseq hown mv hmv (t := t + 1 + n) (n := n) (by omega)
    (by omega) hb₂ hback' (fun τ a b => hv₂ τ (by omega) b) hfwd₂ n le_rfl
  rw [show t + 1 + n - n = t + 1 by omega, hb₁] at hm₂ hs₂
  -- the pick-up at `t + 1 + n`
  obtain ⟨s₁, hos₁⟩ := hmv (t + 2 + n) (by omega)
  have hmv₁ : mv (t + 2 + n) = mv (t - n) := by
    rw [show t + 2 + n = t + 1 + n + 1 by omega, hb₂, hm₁]
  rw [hmv₁] at hos₁
  obtain ⟨a₁, hoa₁⟩ := hmv (t + 1 + n) (by omega)
  rw [hm₁] at hoa₁
  have hnd₁ := (no_double_return h hret (t := t + 1 + n) (by omega) hoa₁
    (by rw [show t + 1 + n + 1 = t + 2 + n by omega]; exact hos₁)).1
  rw [hs₁] at hnd₁
  obtain ⟨x₁, htw₁, hxo₁⟩ := not_freeSt (hnf (t + 2 + n + 1) (by omega) (mv (t - n)))
  rw [conf_succ_mover h (by omega) hos₁] at htw₁ hxo₁
  rw [owner_mover h (by omega) hos₁] at hxo₁
  -- the pick-up at `t + 1 + n + 1 + n`
  obtain ⟨s₂, hos₂⟩ := hmv (t + 1 + n + 2 + n) (by omega)
  have hmv₂ : mv (t + 1 + n + 2 + n) = mv t := by
    rw [show t + 1 + n + 2 + n = t + 1 + n + 1 + n + 1 by omega, hb₃, hm₂]
  rw [hmv₂] at hos₂
  obtain ⟨a₂, hoa₂⟩ := hmv (t + 1 + n + 1 + n) (by omega)
  rw [hm₂] at hoa₂
  have hnd₂ := (no_double_return h hret (t := t + 1 + n + 1 + n) (by omega) hoa₂
    (by rw [show t + 1 + n + 1 + n + 1 = t + 1 + n + 2 + n by omega]; exact hos₂)).1
  have hs₂' : conf (t + 1 + n + 1 + n) (mv t) = conf (t + 2) (mv t) := by
    rw [hs₂]
  rw [hs₂'] at hnd₂
  obtain ⟨x₂, htw₂, hxo₂⟩ := not_freeSt (hnf (t + 1 + n + 2 + n + 1) (by omega) (mv t))
  rw [conf_succ_mover h (by omega) hos₂] at htw₂ hxo₂
  rw [owner_mover h (by omega) hos₂] at hxo₂
  exact pickup_not_full hI hS h hret hseq hown mv hmv (t := t) (n := n) (i := n) hn1 le_rfl hnt
    (by omega) hb₁ hback hv₁ hfwd hos₁ hnd₁ htw₁ hxo₁ hv₂ hfwd₂ hos₂ hnd₂ htw₂ hxo₂

/-- **M-chains shorten strictly.**  If `t` and its previous bounce `t₀ = t - gap t` are both
M-bounces and `gap t ≥ 2`, then `gap t < gap t₀`: a full second mirror ending in a pick-up is
impossible (`mirror_chain_drop`). -/
theorem mb_gap_lt (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {t : ℕ} (hbt : Bnc L mv t) (hMB : IsMB L mv t)
    (hMB₀ : IsMB L mv (t - gap (Bnc L mv) t)) (hg2 : 2 ≤ gap (Bnc L mv) t) :
    gap (Bnc L mv) t < gap (Bnc L mv) (t - gap (Bnc L mv) t) := by
  obtain ⟨hg, hgg, hv₂⟩ := hMB
  obtain ⟨hg₀, hgg₀, hv₁⟩ := hMB₀
  have hb₀ := gap_bnc hg
  have hb₁ := gap_bnc hg₀
  have hgl₁ := gap_le (bnc := Bnc L mv)
    (t - gap (Bnc L mv) t - gap (Bnc L mv) (t - gap (Bnc L mv) t))
  have hfr₁ := gap_free (bnc := Bnc L mv)
    (t := t - gap (Bnc L mv) t - gap (Bnc L mv) (t - gap (Bnc L mv) t))
  have hfr₀ := gap_free (bnc := Bnc L mv) (t := t - gap (Bnc L mv) t)
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  generalize gap (Bnc L mv)
    (t - gap (Bnc L mv) t - gap (Bnc L mv) (t - gap (Bnc L mv) t)) = g₁ at *
  generalize gap (Bnc L mv) (t - gap (Bnc L mv) t) = g₀ at *
  generalize gap (Bnc L mv) t = g at *
  by_contra hlt
  have hgeq : g₀ = g := by omega
  subst hgeq
  obtain ⟨n, rfl⟩ : ∃ n, g₀ = n + 1 := ⟨g₀ - 1, by omega⟩
  obtain ⟨t₁, rfl⟩ : ∃ t₁, t = t₁ + 1 + n + 1 + n := ⟨t - (n + 1) - (n + 1), by omega⟩
  have e₀ : t₁ + 1 + n + 1 + n - (n + 1) = t₁ + 1 + n := by omega
  have e₁ : t₁ + 1 + n - (n + 1) = t₁ := by omega
  simp only [e₀] at *
  simp only [e₁] at *
  unfold Bnc at hb₀ hb₁ hbt hfr₀ hfr₁ hfr
  refine mirror_chain_drop hI hS h hret hseq hown mv hmv hnf (t := t₁) (n := n) (by omega)
    (by omega) (by omega) hb₁.2
    (fun τ a b e => hfr₁ τ (by omega) b ⟨by omega, e⟩)
    (fun τ a b => hv₁ τ (by omega) b)
    hb₀.2
    (fun τ a b e => hfr₀ τ (by omega) b ⟨by omega, e⟩)
    (fun τ a b => hv₂ τ (by omega) b)
    hbt.2
    (fun τ a b e => hfr τ (by omega) b ⟨by omega, e⟩)

open Classical in
/-- **Bounces ≤ F-bounces · (M + k + 1).**  In a zero-player single-lock run with the return
property, owners respected and no free states, in which every step is a move and every
bounce-free window has at most `M` moves (`hep`, as in `zp_length`), the number of bounces is at
most `(M + k + 1)` times the number of F-bounces (breakouts and the first bounce, `IsFB`).
Potential: `(gap t - 1) + (k - streak t) + [t not M]`, at most `M + k` on bounces and strictly
decreasing along M-bounces (`streak_le_k` for back-to-back bounces, `mb_gap_lt` otherwise). -/
theorem bounce_chain (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M) :
    ((Finset.range (L - 1)).filter (fun t => mv (t + 1) = mv t)).card ≤
      ((Finset.range (L - 1)).filter (IsFB L mv)).card * (M + k + 1) := by
  have hB : (Finset.range (L - 1)).filter (fun t => mv (t + 1) = mv t) =
      (Finset.range (L - 1)).filter (Bnc L mv) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Bnc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  rw [hB]
  refine chain_count
    (fun t => (gap (Bnc L mv) t - 1) + (k - streak (Bnc L mv) t) + (if IsMB L mv t then 0 else 1))
    (M + k) (fun t ht => ht.1) ?_ ?_ (L - 1)
  · intro t hbt
    have h1 := gap_le_M hI h hret hseq mv hmv M hep hbt
    have h2 := one_le_gap (bnc := Bnc L mv) t
    split_ifs <;> omega
  · intro t hbt hnF
    have hMB : IsMB L mv t := by
      by_contra hc
      exact hnF ⟨hbt, hc⟩
    refine ⟨hMB.1, ?_⟩
    have hg1 := one_le_gap (bnc := Bnc L mv) t
    simp only [hMB, ↓reduceIte]
    rcases Nat.lt_or_ge (gap (Bnc L mv) t) 2 with hg | hg
    · -- a bounce right after a bounce: the streak grows
      have hge1 : gap (Bnc L mv) t = 1 := by omega
      have ht1 : 1 ≤ t := by have := hMB.1; omega
      have hb0 : Bnc L mv (t - 1) := by have := gap_bnc hMB.1; rwa [hge1] at this
      have hst : streak (Bnc L mv) t = streak (Bnc L mv) (t - 1) + 1 := by
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rw [show t' + 1 - 1 = t' by omega] at hb0 ⊢
        exact streak_succ_of hb0
      have hk := streak_le_k hS hret hown mv hmv hnf (t := t) (by have := hbt.1; omega)
      rw [hge1]
      split_ifs <;> omega
    · -- a later M-bounce: the gap drops
      have hs0 := streak_eq_zero_of_gap hg
      have hgg := hMB.2.1
      have hs0' := streak_eq_zero_of_gap (bnc := Bnc L mv) (t := t - gap (Bnc L mv) t) (by omega)
      rw [hs0, hs0']
      by_cases hMB₀ : IsMB L mv (t - gap (Bnc L mv) t)
      · have := mb_gap_lt hI hS h hret hseq hown mv hmv hnf hbt hMB hMB₀ hg
        simp only [hMB₀, ↓reduceIte]
        omega
      · simp only [hMB₀, ↓reduceIte]
        omega

open Classical in
/-- **Length from breakouts.**  Under the hypotheses of `bounce_chain`,
`L ≤ (#F · (M + k + 1) + 1) · M` (with `zp_length`). -/
theorem zp_length_fb (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M) :
    L ≤ (((Finset.range (L - 1)).filter (IsFB L mv)).card * (M + k + 1) + 1) * M := by
  have h1 := zp_length hI h hret hseq mv hmv M hep
  have h2 := bounce_chain hI hS h hret hseq hown mv hmv hnf M hep
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

end Run

/-! ### Where epochs shrink: one-way arcs, revisits, symmetric digraphs -/

section Drop

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A move changes the mover's state (return property). -/
lemma move_ne (hret : RetProp I conf o L) {τ : ℕ} (hτ : τ < L)
    {j : Fin k} {s : Fin m} (hot : o τ = some (j, s)) : conf τ j ≠ conf (τ + 1) j := by
  intro e
  obtain ⟨t', h1, h2, i, x, hτ', hij, -⟩ := hret j τ (τ + 1) (by omega) e.symm τ le_rfl
    (by omega) s hot
  have : t' = τ := by omega
  subst this
  rw [hot] at hτ'
  exact hij ((Prod.mk.inj (Option.some.inj hτ')).1).symm

/-- The last entry of `j` into `s` before `b`, if `j` was elsewhere at `a ≤ b` and is on `s` at
`b`; after it `j` stays on `s` up to `b`. -/
lemma last_entry (h : IsRun I conf o L) {j : Fin k} {s : Fin m} {a : ℕ} (ha : conf a j ≠ s) :
    ∀ b, a ≤ b → b ≤ L → conf b j = s → ∃ e, a ≤ e ∧ e < b ∧ o e = some (j, s) ∧
      ∀ τ, e < τ → τ ≤ b → conf τ j = s := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _ e; exact absurd e ha
  | succ b hab ih =>
    intro hbL hb
    by_cases hcb : conf b j = s
    · obtain ⟨e, h1, h2, h3, h4⟩ := ih (by omega) hcb
      refine ⟨e, h1, by omega, h3, fun τ hτ1 hτ2 => ?_⟩
      rcases Nat.lt_or_ge τ (b + 1) with hlt | hge
      · exact h4 τ hτ1 (by omega)
      · rw [show τ = b + 1 by omega]; exact hb
    · refine ⟨b, hab, by omega, ?_, fun τ hτ1 hτ2 => by rw [show τ = b + 1 by omega]; exact hb⟩
      have hs := h b (by omega)
      cases hob : o b with
      | none => rw [hob] at hs; exact absurd (hs ▸ hb) hcb
      | some p =>
        obtain ⟨i, s'⟩ := p
        rw [hob] at hs
        by_cases hij : j = i
        · subst hij
          rw [hs.2, Function.update_self] at hb
          rw [hb]
        · rw [hs.2, Function.update_of_ne hij] at hb
          exact absurd hb hcb

/-- **One-way arcs stop mirrors.**  In the situation of `mirror` (bounce of `v = mv t` at `t`,
`n` mirror steps), let the next mirror move be due: its mover `w = mv (t - n - 1)` (a move of the
epoch, `≠ v`) would re-enter the state `σ` it left at `t - n - 1`.  If the mirror mover of step
`n` bounces instead (`mv (t + 2 + n) = mv (t + 1 + n)`), then `w`'s forward arc is **one-way**:
`D_w` has no arc back from its forward target to `σ`.  (Otherwise the move back into `σ` is legal
after the mirror move and is not a back-move — the mirror mover entered and left the twin of
`σ` since — so the run would not be zero-player there.) -/
theorem mirror_oneway (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hnt : n + 1 ≤ t) (htL : t + 3 + n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n - 1 < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i))
    (hw : mv (t - n - 1) ≠ mv t) (hbn : mv (t + 2 + n) = mv (t + 1 + n)) :
    ¬ I.edge (conf (t - n) (mv (t - n - 1))) (conf (t - n - 1) (mv (t - n - 1))) := by
  intro hed
  obtain ⟨hm, hc, hs⟩ := mirror hI h hret hseq hown mv hmv (n := n) (by omega) (by omega) hb
    (fun τ a b => hback τ (by omega) b) hv hfwd n le_rfl
  set w := mv (t - n - 1) with hwdef
  set x := mv (t - n) with hxdef
  set σ := conf (t - n - 1) w with hσ
  set ξ := conf (t - n + 1) x with hξ
  have hxw : x ≠ w := hback (t - n) (by omega) (by omega)
  have htw : I.twin ξ = some σ := by
    have := cont_of_ne hI h hret hseq mv hmv (t := t - n - 1) (by omega)
      (by rw [show t - n - 1 + 1 = t - n by omega]; exact hxw)
    rwa [show t - n - 1 + 1 = t - n by omega, show t - n - 1 + 2 = t - n + 1 by omega] at this
  have hox : o (t - n) = some (x, ξ) := by
    obtain ⟨s₀, hs₀⟩ := hmv (t - n) (by omega)
    rw [hs₀, hξ, conf_succ_mover h (by omega) hs₀]
  have hwmv : o (t - n - 1) = some (w, conf (t - n) w) := by
    obtain ⟨s₀, hs₀⟩ := hmv (t - n - 1) (by omega)
    have := conf_succ_mover h (by omega) hs₀
    rw [show t - n - 1 + 1 = t - n by omega] at this
    rw [hs₀, this]
  have hwne : σ ≠ conf (t - n) w := by
    have := move_ne hret (τ := t - n - 1) (by omega) hwmv
    rwa [show t - n - 1 + 1 = t - n by omega] at this
  have hxT : conf (t + 1 + n) x = ξ := hs
  -- the move back into `σ` is legal at `t + 2 + n`
  have hwT : conf (t + 2 + n) w = conf (t - n) w := by rw [hc, Function.update_of_ne hw]
  have hcan : I.CanMove (conf (t + 2 + n)) w σ := by
    refine ⟨by rw [hwT]; exact hed, hown (t - n - 1) (by omega) w, ?_⟩
    intro j hj e
    rw [hI _ _ htw] at e
    have hjξ : conf (t + 2 + n) j = ξ := (Option.some.inj e).symm
    have hjx : j = x := by
      rw [← hown (t + 2 + n) (by omega) j, hjξ, hξ, hown (t - n + 1) (by omega)]
    subst hjx
    obtain ⟨s₁, hs₁⟩ := hmv (t + 1 + n) (by omega)
    rw [hm] at hs₁
    have := move_ne hret (τ := t + 1 + n) (by omega) hs₁
    rw [hxT, show t + 1 + n + 1 = t + 2 + n by omega, hjξ] at this
    exact this rfl
  have hne : o (t + 2 + n) ≠ some (w, σ) := by
    obtain ⟨s₁, hs₁⟩ := hmv (t + 2 + n) (by omega)
    rw [hs₁]; intro e
    have := (Prod.mk.inj (Option.some.inj e)).1
    rw [hbn, hm] at this
    exact hxw this
  obtain ⟨a, ha, haσ, hno⟩ := hseq (t + 2 + n) (by omega) w σ hcan hne
  have ha1 : t - n < a := by
    by_contra hc'
    exact hno (t - n) (by omega) (by omega) x ξ hox htw
  have ha2 : a ≤ t + 1 + n := by
    by_contra hc'
    have : a = t + 2 + n := by omega
    subst this
    rw [hwT] at haσ
    exact hwne haσ.symm
  obtain ⟨e, he1, he2, he3, he4⟩ := last_entry h (a := t - n) (Ne.symm hwne) a (by omega)
    (by omega) haσ
  have hxne : conf (t - n) x ≠ ξ := move_ne hret (by omega) hox
  obtain ⟨ex, hx1, hx2, hx3, hx4⟩ := last_entry h (a := t - n) hxne (t + 1 + n) (by omega)
    (by omega) hxT
  rcases Nat.lt_or_ge ex a with hexa | hexa
  · rcases Nat.lt_trichotomy e ex with hlt | heq | hgt
    · have hwσ := he4 ex hlt (by omega)
      have hst := h ex (by omega)
      rw [hx3] at hst
      exact hst.1.2.2 w (Ne.symm hxw) (by rw [hwσ, htw])
    · subst heq
      rw [he3] at hx3
      exact hxw ((Prod.mk.inj (Option.some.inj hx3)).1).symm
    · have hxξ := hx4 e hgt (by omega)
      have hst := h e (by omega)
      rw [he3] at hst
      exact hst.1.2.2 x hxw (by rw [hxξ, hI _ _ htw])
  · exact hno ex hexa (by omega) x ξ hx3 htw

/-- **A pick-up is impossible right after a revisit.**  In the situation of `mirror`, if the
bouncing router `v = mv t` also moved just before the mirror window (`mv (t - n - 1) = v`, a
continuation step of the epoch), the mirror mover of step `n ≥ 1` cannot bounce: by
`mirror_pickup` it would pick up the hole parked by `v`, so `v`'s pre-bounce state and the state
`v` left at `t - n - 1` would both point at the mirror mover — equal by single locks, although
`v` moved in between. -/
theorem pickup_not_revisit (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hn1 : 1 ≤ n) (hnt : n + 1 ≤ t) (htL : t + 2 + n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n - 1 < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i))
    (hrev : mv (t - n - 1) = mv t)
    {s x₁ : Fin m} (hot : o (t + 2 + n) = some (mv (t - n), s))
    (hsa : s ≠ conf (t - n + 1) (mv (t - n))) (htw : I.twin s = some x₁)
    (hxw : I.owner x₁ ≠ mv (t - n)) : False := by
  have hp := mirror_pickup hI h hret hseq hown mv hmv hn1 (by omega) htL hb
    (fun τ a b => hback τ (by omega) b) hv hfwd hot hsa htw hxw
  set v := mv t with hvdef
  set x := mv (t - n) with hxdef
  have hxv : x ≠ mv (t - n - 1) := hback (t - n) (by omega) (by omega)
  have hcont : I.twin (conf (t - n + 1) x) = some (conf (t - n - 1) v) := by
    have := cont_of_ne hI h hret hseq mv hmv (t := t - n - 1) (by omega)
      (by rw [show t - n - 1 + 1 = t - n by omega]; exact hxv)
    rwa [show t - n - 1 + 1 = t - n by omega, show t - n - 1 + 2 = t - n + 1 by omega,
      hrev] at this
  have heq : x₁ = conf (t - n - 1) v := by
    refine hS _ _ s (conf (t - n + 1) x) (hI _ _ htw) (hI _ _ hcont) ?_ ?_
    · rw [← hp, hown t (by omega), hown (t - n - 1) (by omega)]
    · rw [owner_mover h (by omega) hot, hown (t - n + 1) (by omega)]
  have hconst : conf t v = conf (t - n) v :=
    conf_const h (by omega) (by omega) (fun τ h1 h2 s' e => hv τ h1 h2 (by
      obtain ⟨s'', hs''⟩ := hmv τ (by omega)
      rw [hs''] at e; exact ((Prod.mk.inj (Option.some.inj e)).1)))
  have hmove : o (t - n - 1) = some (v, conf (t - n) v) := by
    obtain ⟨s₀, hs₀⟩ := hmv (t - n - 1) (by omega)
    have := conf_succ_mover h (by omega) hs₀
    rw [show t - n - 1 + 1 = t - n by omega, hrev] at this
    rw [hs₀, hrev, this]
  have := move_ne hret (τ := t - n - 1) (by omega) hmove
  rw [show t - n - 1 + 1 = t - n by omega, ← hconst, hp, heq] at this
  exact this rfl

/-- **Epoch lengths drop only at revisits or one-way arcs.**  Let `t₀` and `t₀ + 1 + n` be
consecutive bounces, the epoch before `t₀` being longer than `n + 1` (no bounce in
`[t₀ - n - 1, t₀)`).  Then either the bouncing router `v = mv t₀` moved in the mirror window
`[t₀ - n, t₀)` (it was visited twice by the travelling hole), or the router `mv (t₀ - n - 1) ≠ v`
whose move would have been undone next used a **one-way arc** at `t₀ - n - 1`. -/
theorem gap_drop (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {t₀ n : ℕ} (hnt : n + 1 ≤ t₀) (hb₀ : Bnc L mv t₀) (hb : Bnc L mv (t₀ + 1 + n))
    (hfree : ∀ τ, t₀ < τ → τ < t₀ + 1 + n → ¬ Bnc L mv τ)
    (hfree₀ : ∀ τ, t₀ - n - 1 ≤ τ → τ < t₀ → ¬ Bnc L mv τ) (hend : t₀ + 3 + n < L) :
    (∃ τ, t₀ - n ≤ τ ∧ τ < t₀ ∧ mv τ = mv t₀) ∨
      (mv (t₀ - n - 1) ≠ mv t₀ ∧
        ¬ I.edge (conf (t₀ - n) (mv (t₀ - n - 1))) (conf (t₀ - n - 1) (mv (t₀ - n - 1)))) := by
  by_contra H
  push Not at H
  obtain ⟨hv, hw⟩ := H
  have htL : t₀ + 2 + n < L := by have := hb.1; omega
  have hbb : mv (t₀ + 1) = mv t₀ := hb₀.2
  have hback : ∀ τ, t₀ - n - 1 < τ → τ ≤ t₀ → mv τ ≠ mv (τ - 1) := by
    intro τ h1 h2 e
    exact hfree₀ (τ - 1) (by omega) (by omega)
      ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact e⟩
  have hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t₀ + 1 + i) ≠ mv (t₀ + i) := by
    intro i h1 h2 e
    exact hfree (t₀ + i) (by omega) (by omega)
      ⟨by omega, by rw [show t₀ + i + 1 = t₀ + 1 + i by omega]; exact e⟩
  have hbn : mv (t₀ + 2 + n) = mv (t₀ + 1 + n) := by
    have := hb.2; rwa [show t₀ + 1 + n + 1 = t₀ + 2 + n by omega] at this
  by_cases hrev : mv (t₀ - n - 1) = mv t₀
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact hfree₀ (t₀ - 1) (by omega) (by omega)
        ⟨by omega, by rw [show t₀ - 1 + 1 = t₀ by omega]; simpa using hrev.symm⟩
    · obtain ⟨hm, -, hs⟩ := mirror hI h hret hseq hown mv hmv (t := t₀) (n := n) (by omega)
        (by omega) hbb (fun τ a b => hback τ (by omega) b) hv hfwd n le_rfl
      obtain ⟨s, hos⟩ := hmv (t₀ + 2 + n) htL
      rw [hbn, hm] at hos
      obtain ⟨a, hoa⟩ := hmv (t₀ + 1 + n) (by omega)
      rw [hm] at hoa
      have hos' : o (t₀ + 1 + n + 1) = some (mv (t₀ - n), s) := by
        rw [show t₀ + 1 + n + 1 = t₀ + 2 + n by omega]; exact hos
      have hsa := (no_double_return h hret (by omega) hoa hos').1
      rw [hs] at hsa
      have hcs : conf (t₀ + 2 + n + 1) (mv (t₀ - n)) = s := conf_succ_mover h htL hos
      obtain ⟨x₁, htw, hxo⟩ := not_freeSt (hnf (t₀ + 2 + n + 1) (by omega) (mv (t₀ - n)))
      rw [hcs] at htw hxo
      rw [owner_mover h htL hos] at hxo
      exact pickup_not_revisit hI hS h hret hseq hown mv hmv (t := t₀) (n := n) hn (by omega)
        htL hbb hback hv hfwd hrev hos hsa htw hxo
  · exact mirror_oneway hI h hret hseq hown mv hmv (t := t₀) (n := n) hnt hend hbb hback hv hfwd
      hrev hbn (hw hrev)

/-- `gap_drop` in terms of `gap`: if the epoch ending at the bounce `t` is shorter than the one
before (`gap t < gap t₀`, `t₀ = t - gap t`), then `v = mv t₀` moved in the mirror window
`[t₀ + 1 - gap t, t₀)` or the router `mv (t₀ - gap t) ≠ v` used a one-way arc at `t₀ - gap t`. -/
theorem gap_drop' (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {t : ℕ} (hbt : Bnc L mv t) (hg : gap (Bnc L mv) t ≤ t)
    (hlt : gap (Bnc L mv) t < gap (Bnc L mv) (t - gap (Bnc L mv) t)) (hend : t + 2 < L) :
    (∃ τ, t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) t ≤ τ ∧ τ < t - gap (Bnc L mv) t ∧
        mv τ = mv (t - gap (Bnc L mv) t)) ∨
      (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t) ≠ mv (t - gap (Bnc L mv) t) ∧
        ¬ I.edge (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1)
            (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)))
          (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t)
            (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)))) := by
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  have hg1 : 1 ≤ g := one_le_gap (bnc := Bnc L mv) t
  have hgl₀ := gap_le (bnc := Bnc L mv) t₀
  have hb₀ : Bnc L mv t₀ := gap_bnc hg
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  have hfr₀ := gap_free (bnc := Bnc L mv) (t := t₀)
  have key := gap_drop hI hS h hret hseq hown mv hmv hnf (t₀ := t₀) (n := g - 1) (by omega) hb₀
    (by rw [show t₀ + 1 + (g - 1) = t by omega]; exact hbt)
    (fun τ h1 h2 => hfr τ (by omega) (by omega))
    (fun τ h1 h2 => hfr₀ τ (by omega) h2) (by omega)
  rw [show t₀ - (g - 1) - 1 = t₀ - g by omega, show t₀ - (g - 1) = t₀ - g + 1 by omega] at key
  rcases key with ⟨τ, h1, h2, h3⟩ | hr
  · exact Or.inl ⟨τ, by omega, h2, h3⟩
  · exact Or.inr hr

/-- **Partial M-bounces need one-way arcs.**  If an M-bounce `t` ends a mirror that stopped short
of the start of the previous epoch (`gap t < gap t₀`), then the router whose move would have been
undone next is not `v = mv t₀` and its forward arc is one-way. -/
theorem mb_partial_oneway (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {t : ℕ} (hbt : Bnc L mv t) (hMB : IsMB L mv t)
    (hlt : gap (Bnc L mv) t < gap (Bnc L mv) (t - gap (Bnc L mv) t)) (hend : t + 2 < L) :
    mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t) ≠ mv (t - gap (Bnc L mv) t) ∧
      ¬ I.edge (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1)
          (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)))
        (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t)
          (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t))) := by
  obtain ⟨hg, -, hv⟩ := hMB
  rcases gap_drop' hI hS h hret hseq hown mv hmv hnf hbt hg hlt hend with ⟨τ, h1, h2, h3⟩ | hr
  · have hg1 := one_le_gap (bnc := Bnc L mv) t
    exact absurd h3 (hv τ (by omega) h2)
  · exact hr

/-- **Symmetric digraphs: epochs shrink only at revisits.**  If every `D_y` is symmetric, an
epoch ending at the bounce `t` is shorter than the previous one only if the router `v` bouncing
at `t₀ = t - gap t` was visited twice in the previous epoch, inside the mirror window. -/
theorem sym_drop (hsym : ∀ s s', I.edge s s' → I.edge s' s)
    (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {t : ℕ} (hbt : Bnc L mv t) (hg : gap (Bnc L mv) t ≤ t)
    (hlt : gap (Bnc L mv) t < gap (Bnc L mv) (t - gap (Bnc L mv) t)) (hend : t + 2 < L) :
    ∃ τ, t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) t ≤ τ ∧ τ < t - gap (Bnc L mv) t ∧
      mv τ = mv (t - gap (Bnc L mv) t) := by
  rcases gap_drop' hI hS h hret hseq hown mv hmv hnf hbt hg hlt hend with hl | ⟨-, hr⟩
  · exact hl
  · exfalso
    apply hr
    set τ := t - gap (Bnc L mv) t - gap (Bnc L mv) t
    obtain ⟨s, hs⟩ := hmv τ (by omega)
    have hst := h τ (by omega)
    rw [hs] at hst
    rw [conf_succ_mover h (by omega) hs]
    exact hsym _ _ hst.1.1

/-- **Symmetric digraphs: M-bounces are complete.**  With symmetric digraphs every M-bounce
happens at the end of a *complete* mirror of the previous epoch (`gap t = gap t₀`). -/
theorem sym_mb_complete (hsym : ∀ s s', I.edge s s' → I.edge s' s)
    (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {t : ℕ} (hbt : Bnc L mv t) (hMB : IsMB L mv t) (hend : t + 2 < L) :
    gap (Bnc L mv) t = gap (Bnc L mv) (t - gap (Bnc L mv) t) := by
  obtain ⟨hg, hle, hv⟩ := hMB
  by_contra hne
  obtain ⟨τ, h1, h2, h3⟩ := sym_drop hsym hI hS h hret hseq hown mv hmv hnf hbt hg
    (lt_of_le_of_ne hle hne) hend
  have hg1 := one_le_gap (bnc := Bnc L mv) t
  exact hv τ (by omega) h2 h3

/-- **Symmetric digraphs: no two M-bounces in a row** (except back-to-back bounces of one
router, `gap t = 1`).  Combined with `sym_mb_complete` and `mb_gap_lt`. -/
theorem sym_mm_streak (hsym : ∀ s s', I.edge s s' → I.edge s' s)
    (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {t : ℕ} (hbt : Bnc L mv t) (hMB : IsMB L mv t)
    (hMB₀ : IsMB L mv (t - gap (Bnc L mv) t)) (hend : t + 2 < L) :
    gap (Bnc L mv) t = 1 := by
  by_contra hne
  have hg1 := one_le_gap (bnc := Bnc L mv) t
  have h1 := mb_gap_lt hI hS h hret hseq hown mv hmv hnf hbt hMB hMB₀ (by omega)
  have h2 := sym_mb_complete hsym hI hS h hret hseq hown mv hmv hnf hbt hMB hend
  omega

/-- A *revisit bounce* (or the first or the last bounce): the router `v` bouncing at the
previous bounce `t₀ = t - gap t` also moved inside the mirror window `[t₀ + 1 - gap t, t₀)` of
the epoch before `t₀` (the travelling hole passed `v` twice there). -/
def IsRV (L : ℕ) (mv : ℕ → Fin k) (t : ℕ) : Prop :=
  Bnc L mv t ∧ (t < gap (Bnc L mv) t ∨ L ≤ t + 2 ∨
    ∃ τ, t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) t ≤ τ ∧ τ < t - gap (Bnc L mv) t ∧
      t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) (t - gap (Bnc L mv) t) ≤ τ ∧
      mv τ = mv (t - gap (Bnc L mv) t))

open Classical in
/-- **Symmetric digraphs: bounces ≤ revisits · (2k + 2) · M.**  If every `D_y` is symmetric, the
number of bounces of a zero-player single-lock run is at most `(2k + 2) · M` times the number of
revisit bounces (`IsRV`: the previous bouncing router was passed twice by the travelling hole in
the mirror window).  Potential `(2k + 2)(M - gap t) + 2(k - streak t) + [t not M]`: between
revisits epochs never shrink (`sym_drop`), M-bounces are complete (`sym_mb_complete`) and do not
follow each other except in streaks (`sym_mm_streak`, `streak_le_k`). -/
theorem sym_bounce_chain (hsym : ∀ s s', I.edge s s' → I.edge s' s)
    (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M) :
    ((Finset.range (L - 1)).filter (Bnc L mv)).card ≤
      ((Finset.range (L - 1)).filter (IsRV L mv)).card * ((2 * k + 2) * M) := by
  have hM1 : ∀ t, Bnc L mv t → 1 ≤ M := fun t ht =>
    (one_le_gap (bnc := Bnc L mv) t).trans (gap_le_M hI h hret hseq mv hmv M hep ht)
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have : ((Finset.range (L - 1)).filter (Bnc L mv)).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ ht => by
        have := hM1 t ht; omega)
    omega
  have key := chain_count (bnc := Bnc L mv) (H := IsRV L mv)
    (fun t => (2 * k + 2) * (M - gap (Bnc L mv) t) + 2 * (k - streak (Bnc L mv) t) +
      (if IsMB L mv t then 0 else 1))
    ((2 * k + 2) * (M - 1) + 2 * k + 1) (fun t ht => ht.1) ?_ ?_ (L - 1)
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
      by_contra hc; exact hnH ⟨hbt, Or.inl (by omega)⟩
    have hend : t + 2 < L := by
      by_contra hc; exact hnH ⟨hbt, Or.inr (Or.inl (by omega))⟩
    have hnrv : ∀ τ, t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) t ≤ τ → τ < t - gap (Bnc L mv) t →
        t - gap (Bnc L mv) t + 1 - gap (Bnc L mv) (t - gap (Bnc L mv) t) ≤ τ →
        mv τ ≠ mv (t - gap (Bnc L mv) t) := fun τ h1 h2 h3 e =>
      hnH ⟨hbt, Or.inr (Or.inr ⟨τ, h1, h2, h3, e⟩)⟩
    refine ⟨hg, ?_⟩
    set g := gap (Bnc L mv) t with hgdef
    set t₀ := t - g with ht₀
    set g₀ := gap (Bnc L mv) t₀ with hg₀def
    have hb₀ : Bnc L mv t₀ := gap_bnc hg
    have hg₀M := gap_le_M hI h hret hseq mv hmv M hep hb₀
    have hg₀1 := one_le_gap (bnc := Bnc L mv) t₀
    rcases Nat.lt_trichotomy g g₀ with hlt | heq | hgt
    · exfalso
      obtain ⟨τ, h1, h2, h3⟩ := sym_drop hsym hI hS h hret hseq hown mv hmv hnf hbt hg hlt hend
      exact hnrv τ h1 h2 (by omega) h3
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
        have hk := streak_le_k hS hret hown mv hmv hnf (t := t) (by omega)
        have e1 : M - g₀ = M - g := by omega
        rw [e1, show t₀ = t - 1 by omega]
        split_ifs <;> omega
      · have hMB₀ : ¬ IsMB L mv t₀ := fun hc =>
          absurd (sym_mm_streak hsym hI hS h hret hseq hown mv hmv hnf hbt hMB hc hend) (by omega)
        simp only [hMB₀, ↓reduceIte]
        rw [streak_eq_zero_of_gap hg2, streak_eq_zero_of_gap (bnc := Bnc L mv) (t := t₀)
          (by omega), ← heq]
        omega
    · have hs0 := streak_eq_zero_of_gap (bnc := Bnc L mv) (t := t) (by omega)
      rw [hs0]
      have h1 := Nat.mul_le_mul_left (2 * k + 2) (show (M - g) + 1 ≤ M - g₀ by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      split_ifs <;> omega

/-- **A refusing router moved, or its arc is one-way.**  Let `v` bounce at `t` (first move out of
`σ = conf t v`, pointing at `u`, whose state `ξ` is twinned with `σ`).  If `u` left `ξ` at time
`d` and is at time `t + 1` still where that move took it, then `D_u` has no arc back into `ξ`:
otherwise `u` could take the hole `v` just released, a legal non-back move next to the bounce
(no walls).  So a router refuses a hole only if it moved since it left that hole, or it left
through a one-way arc. -/
theorem refusal_moved (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hnp : ∀ τ, τ ≤ L → ∀ j, ¬ InPair I (conf τ) j)
    {t d : ℕ} (htL : t + 2 < L) (hdt : d ≤ t) {v u : Fin k} {a s₀ ξ : Fin m}
    (hov : o t = some (v, a)) (hb : ∃ s, o (t + 1) = some (v, s)) (huv : u ≠ v)
    (htw : I.twin (conf t v) = some ξ) (hu : I.owner ξ = u)
    (hmd : o d = some (u, s₀)) (hdep : conf d u = ξ)
    (hstay : conf (t + 1) u = conf (d + 1) u) : ¬ I.edge (conf (d + 1) u) ξ := by
  intro hed
  set σ := conf t v with hσ
  have htw' : I.twin ξ = some σ := hI _ _ htw
  have hσv : I.owner σ = v := hown t (by omega) v
  have hdne : conf d u ≠ conf (d + 1) u := move_ne hret (by omega) hmd
  have hcan : I.CanMove (conf (t + 1)) u ξ := by
    refine ⟨by rw [hstay]; exact hed, hu, ?_⟩
    intro j hj e
    rw [htw'] at e
    have hjσ : conf (t + 1) j = σ := (Option.some.inj e).symm
    have hjv : j = v := by rw [← hown (t + 1) (by omega) j, hjσ, hσv]
    subst hjv
    have := move_ne hret (by omega) hov
    rw [← hσ, hjσ] at this
    exact this rfl
  have hne : o (t + 1) ≠ some (u, ξ) := by
    obtain ⟨s, hs⟩ := hb
    rw [hs]; intro e
    exact huv ((Prod.mk.inj (Option.some.inj e)).1).symm
  obtain ⟨a₀, ha₀, hua, hno⟩ := hseq (t + 1) htL u ξ hcan hne
  have ha₀t : a₀ ≤ t := by
    by_contra hc
    have : a₀ = t + 1 := by omega
    subst this
    rw [hstay, ← hdep] at hua
    exact hdne hua.symm
  have hva : conf a₀ v ≠ σ := by
    intro e
    refine hnp a₀ (by omega) u ⟨v, huv.symm, ?_, ?_⟩
    · rw [mem_bstates]
      exact ⟨by rw [hua, hu], σ, by rw [hua, htw'], hσv⟩
    · rw [mem_bstates]
      exact ⟨by rw [e, hσv], ξ, by rw [e, htw], hu⟩
  obtain ⟨e, he1, he2, he3, -⟩ := last_entry h hva t ha₀t (by omega) rfl
  exact hno e he1 (by omega) v σ he3 htw

/-- **Symmetric digraphs: refusal needs a move.**  With symmetric digraphs, the router refusing
the hole released at a bounce has moved since it last left that hole. -/
theorem sym_refusal_moved (hsym : ∀ s s', I.edge s s' → I.edge s' s)
    (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hnp : ∀ τ, τ ≤ L → ∀ j, ¬ InPair I (conf τ) j)
    {t d : ℕ} (htL : t + 2 < L) (hdt : d ≤ t) {v u : Fin k} {a s₀ ξ : Fin m}
    (hov : o t = some (v, a)) (hb : ∃ s, o (t + 1) = some (v, s)) (huv : u ≠ v)
    (htw : I.twin (conf t v) = some ξ) (hu : I.owner ξ = u)
    (hmd : o d = some (u, s₀)) (hdep : conf d u = ξ) :
    conf (t + 1) u ≠ conf (d + 1) u := by
  intro hstay
  apply refusal_moved hI h hret hseq hown hnp htL hdt hov hb huv htw hu hmd hdep hstay
  have hst := h d (by omega)
  rw [hmd] at hst
  rw [conf_succ_mover h (by omega) hmd, ← hdep]
  exact hsym _ _ hst.1.1

end Drop

end ZeroPlayer
end MX
