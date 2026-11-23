import StripsOneOne.MXDrop
import StripsOneOne.MXBitProbe

/-!
# Shields of drops (§47, upper-bound path, round 7)

Continues `MXDrop.lean`.  Zero-player single-lock injective runs are polynomial in the number `W`
of *drops* (mirrors stopped at a one-way arc, `zp_length_inj`).  This file formalises the
drop/pull-in matching and what happens to a drop afterwards: its loop reversal does not survive
the next bounce, an unshielded re-arm ends the run, and a breakout after a drop restores the
configuration of the stick move behind a new one-way door.

Notation for a drop `t`: `g = gap t`, `t₀ = t - g` (bounce of `v = mv t₀`, `X → A → Z`),
`s = t₀ - g` (stick move of `w = mv s`, one-way `σ → σ'`), drop bouncer `x = mv t`
(`β → α → γ`, `β = twin σ`, `γ = twin X`).

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms).
* *Matching.*  `drop_mirror`, `drop_conf` (`conf (t + 1) = conf (s + 1)[v ↦ Z]`),
  **`drop_stick_gt`** (for drops `t₁ < t₂` the later stick move comes after `t₁`, except the
  chained case `s₂ = t₀₁ + 1`), `drop_stick_adv`, `Rearms` (first re-entry of the stick router into
  its stick state), `rearms_unique`, **`drop_rearm_between`** (two drops through one stick state are
  separated by a re-arming pull-in bounce), **`drop_card_rearm`**: `#drops ≤ m + #pullIns`.
* *Shield.*  **`unexec`**: if `b` is the next bounce after the drop and its mirror is
  bounce-free, then `x` undoes its pick-up at `2b - t`,
  `conf (2b - t + 1) = conf (s + 1)[v ↦ Z][mv b ↦ ·]`, and `x` cannot go on to `β`.
  **`unexec_rearm`**: if `b` is the re-arm, `conf (2b - t + 1) = conf s[v ↦ Z]`;
  **`unexec_rearm_bounce`**: then `x` must bounce (else `conf s` repeats); **`rearm_halt`**
  (single locks): and it cannot — *an unshielded re-arm with bounce-free mirror ends the run*.
* *After a drop.*  `mirror_inj` (mirror in injective runs), `twin_of_nf`, **`drop_pickup`**
  (`twin γ = X`), **`post_drop`** (re-execution, transit `v : Z → A` at `t + g`, no pick-up right
  after it), `gap_eq_of`, **`post_drop_chain`** (a bounce inside the re-execution is at `t + g - 1`
  and is the drop's own re-arm), **`chain_halt`** (that self re-arm ends the run).  So the next
  bounce after a drop is its own re-arm or a *breakout* — never another drop
  (**`drop_next_bounce`**).  **`relay_release`** (HD-11's relay): if the bounce before a drop is the
  re-arm of an earlier drop `X`, the drop's transit releases `X`'s stick hole again.
* *Breakouts.*  **`breakout_return`**: a breakout `b` after the drop, complete mirror, then a
  continuation: it is `v : Z → X` and `conf (2b - t + 2) = conf (s + 1)[mv b ↦ ·]` (back at the
  stick configuration, loop orientation restored, only the breakout router changed);
  **`breakout_door`**: that move of `v` is one-way (`bounce_gap`); **`oneway_cut`**: a one-way move
  in an epoch forces the next bounce to be a drop.
* *End-to-end, conditional.*  `dropP`, **`zp_dist_of_drops`**: for arbitrary digraphs, a drop
  bound `W₀` on injective prefixes gives reach `≤ ((W₀ + 2)(2k + 2)M + 1)M`, `M = (k + 1)k²`, for
  every configuration of a zero-player trajectory and every cheapest run to it.

**Paper (ro/sec47/paths.md, UB-16, UB-17).**  After a drop the epochs form a path through the
re-executed loop (*core*) growing at two ends (the `z`-end behind `v`'s handle, the `x`-end
behind `x`); the loop reversal is visible only at the `z`-end.  **Open:** a polynomial bound on
re-arming pull-ins (equivalently drops); remaining cases: re-arm mirrors interrupted by an
M-bounce, and the `x`-end pick-up after a breakout.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

section Stick

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The mirror behind a drop.**  For a drop `t` of an injective zero-player run
(`g = gap t`, `t₀ = t - g` the previous bounce, `s = t₀ - g` the stick move) the bouncer
`v = mv t₀` is idle in `[s + 1, t₀)` and the mirror of `t₀` runs for `g - 1` steps. -/
theorem drop_mirror (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t : ℕ} (hd : IsDrop L mv t) :
    (∀ τ, t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1 ≤ τ → τ < t - gap (Bnc L mv) t →
        mv τ ≠ mv (t - gap (Bnc L mv) t)) ∧
    ∀ i, i ≤ gap (Bnc L mv) t - 1 →
      mv (t - gap (Bnc L mv) t + 1 + i) = mv (t - gap (Bnc L mv) t - i) ∧
      conf (t - gap (Bnc L mv) t + 2 + i) =
        Function.update (conf (t - gap (Bnc L mv) t - i)) (mv (t - gap (Bnc L mv) t))
          (conf (t - gap (Bnc L mv) t + 2) (mv (t - gap (Bnc L mv) t))) ∧
      conf (t - gap (Bnc L mv) t + 1 + i) (mv (t - gap (Bnc L mv) t - i)) =
        conf (t - gap (Bnc L mv) t - i + 1) (mv (t - gap (Bnc L mv) t - i)) := by
  obtain ⟨hbt, hg, hlt⟩ := hd
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set g₀ := gap (Bnc L mv) t₀ with hg₀def
  have hg1 : 1 ≤ g := one_le_gap (bnc := Bnc L mv) t
  have hgl₀ : g₀ ≤ t₀ + 1 := gap_le (bnc := Bnc L mv) t₀
  have hb₀ : Bnc L mv t₀ := gap_bnc hg
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  have hfr₀ := gap_free (bnc := Bnc L mv) (t := t₀)
  have htL := hbt.1
  have hlt' : g < g₀ := hlt
  have hj₀ : gap (Bnc L mv) (t - gap (Bnc L mv) t) = g₀ := rfl
  have hi₀ : t - gap (Bnc L mv) t = t₀ := rfl
  have hg₀' : gap (Bnc L mv) t = g := rfl
  have hv : ∀ τ, t₀ - (g - 1) ≤ τ → τ < t₀ → mv τ ≠ mv t₀ := by
    intro τ h1 h2 e
    obtain ⟨a, b, hab, hb, e'⟩ := rv_repeat hI h hret hseq hown mv hmv hbt hg
      ⟨τ, by omega, h2, by omega, e⟩
    exact hinj a b hab (by omega) e'
  refine ⟨fun τ h1 h2 => hv τ (by omega) h2, ?_⟩
  exact mirror hI h hret hseq hown mv hmv (t := t₀) (n := g - 1) (by omega)
    (by omega) hb₀.2
    (fun τ a b e => hfr₀ (τ - 1) (by omega) (by omega)
      ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact e⟩) hv
    (fun i a b e => hfr (t₀ + i) (by omega) (by omega)
      ⟨by omega, by rw [show t₀ + i + 1 = t₀ + 1 + i by omega]; exact e⟩)

/-- **The configuration right after a drop's first move** is the configuration right after the
stick move, with only the previous bouncer `v` changed (to the state it bounced into):
`conf (t + 1) = conf (s + 1)[v ↦ conf (t₀ + 2) v]`. -/
theorem drop_conf (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t : ℕ} (hd : IsDrop L mv t) :
    conf (t + 1) = Function.update (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1))
      (mv (t - gap (Bnc L mv) t))
      (conf (t - gap (Bnc L mv) t + 2) (mv (t - gap (Bnc L mv) t))) := by
  have hg1 : 1 ≤ gap (Bnc L mv) t := one_le_gap (bnc := Bnc L mv) t
  have hg := hd.2.1
  have hlt := hd.2.2
  have hgl := gap_le (bnc := Bnc L mv) (t - gap (Bnc L mv) t)
  obtain ⟨-, hM⟩ := drop_mirror hI h hret hseq hown mv hmv hinj hd
  obtain ⟨-, hc, -⟩ := hM (gap (Bnc L mv) t - 1) le_rfl
  rw [show t - gap (Bnc L mv) t + 2 + (gap (Bnc L mv) t - 1) = t + 1 by omega,
    show t - gap (Bnc L mv) t - (gap (Bnc L mv) t - 1) =
      t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1 by omega] at hc
  exact hc

/-- **Stick moves come after the previous drop.**  For two drops `t₁ < t₂` of an injective
zero-player run (`t₂ + 2 < L`), the stick move `s₂ = t₂ - 2 gap t₂` of the later one lies after
the earlier drop, `s₂ > t₁`, except in the *chained* case: `t₂` comes right after `t₁`
(`t₂ - gap t₂ = t₁`) and its stick move is the second move of the bounce `t₁ - gap t₁` behind
`t₁` (`s₂ = t₁ - gap t₁ + 1`).  (A stick move strictly inside the mirror of `t₁` would undo a
forward move, so its arc would be two-way, contradicting `drop_oneway`.) -/
theorem drop_stick_gt (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t₁ t₂ : ℕ} (hd₁ : IsDrop L mv t₁) (hd₂ : IsDrop L mv t₂) (h12 : t₁ < t₂)
    (hend : t₂ + 2 < L) :
    t₁ < t₂ - gap (Bnc L mv) t₂ - gap (Bnc L mv) t₂ ∨
      (t₂ - gap (Bnc L mv) t₂ = t₁ ∧
        t₂ - gap (Bnc L mv) t₂ - gap (Bnc L mv) t₂ = t₁ - gap (Bnc L mv) t₁ + 1) := by
  have hone := drop_oneway hI hS h hret hseq hown mv hmv hnf hinj hd₂ hend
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
  · -- chained case
    rw [← e] at hlt₂ hgl₀
    rcases Nat.lt_or_ge (t₀ - g₂) (t₁ - gap (Bnc L mv) t₁ + 2) with hc | hc
    · right; exact ⟨e.symm, by omega⟩
    · exfalso
      set g₁ := gap (Bnc L mv) t₁ with hg₁d
      set u₀ := t₁ - g₁ with hu₀
      set i := t₀ - g₂ - (u₀ + 1) with hi
      have hi1 : 1 ≤ i := by omega
      have hig : i ≤ g₁ - 1 := by omega
      obtain ⟨hv, hM⟩ := drop_mirror hI h hret hseq hown mv hmv hinj ⟨hb₁, hg₁, hlt₁⟩
      obtain ⟨hm, hc', hs⟩ := hM i hig
      have hs₂ : t₀ - g₂ = u₀ + 1 + i := by omega
      have hwv : mv (u₀ - i) ≠ mv u₀ := hv (u₀ - i) (by omega) (by omega)
      obtain ⟨x, hox⟩ := hmv (u₀ - i) (by omega)
      have hst := h (u₀ - i) (by omega)
      rw [hox] at hst
      have hx : conf (u₀ - i + 1) (mv (u₀ - i)) = x := conf_succ_mover h (by omega) hox
      have e1 : conf (t₀ - g₂ + 1) (mv (t₀ - g₂)) = conf (u₀ - i) (mv (u₀ - i)) := by
        rw [hs₂, hm, show u₀ + 1 + i + 1 = u₀ + 2 + i by omega, hc',
          Function.update_of_ne hwv]
      have e2 : conf (t₀ - g₂) (mv (t₀ - g₂)) = x := by
        rw [hs₂, hm, hs, hx]
      apply hone.2
      rw [e1, e2]
      exact hst.1.1
  · left
    have : t₁ < t₀ + 1 - gap (Bnc L mv) t₀ := by
      by_contra hc
      exact hfr₀ t₁ (by omega) hlt hb₁
    omega

/-- After a drop the stick router sits on its advanced state `σ' ≠ σ`. -/
theorem drop_stick_adv (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t : ℕ} (hd : IsDrop L mv t) (hend : t + 2 < L) :
    conf (t + 1) (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)) =
        conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1)
          (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)) ∧
      conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1)
          (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)) ≠
        conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t)
          (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)) := by
  have hone := drop_oneway hI hS h hret hseq hown mv hmv hnf hinj hd hend
  have hc := drop_conf hI h hret hseq hown mv hmv hinj hd
  set s := t - gap (Bnc L mv) t - gap (Bnc L mv) t with hsd
  refine ⟨by rw [hc, Function.update_of_ne hone.1], ?_⟩
  intro e
  obtain ⟨x, hox⟩ := hmv s (by omega)
  have hst := h s (by omega)
  rw [hox] at hst
  have hx : conf (s + 1) (mv s) = x := conf_succ_mover h (by omega) hox
  apply hone.2
  rw [e]
  have := hst.1.1
  rw [← hx, e] at this
  exact this

/-- `τ` **re-arms** the drop `t`: it is the first move after `t` that puts the stick router back
on its stick state. -/
def Rearms (o : ℕ → Option (Fin k × Fin m)) (conf : ℕ → Conf k m) (L : ℕ) (mv : ℕ → Fin k)
    (t τ : ℕ) : Prop :=
  t < τ ∧ o τ = some (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t),
      conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t)
        (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t))) ∧
    ∀ t', t < t' → t' < τ → o t' ≠ o τ

/-- First re-entries are unique. -/
lemma rearms_unique {mv : ℕ → Fin k} {t τ₁ τ₂ : ℕ} (h₁ : Rearms o conf L mv t τ₁)
    (h₂ : Rearms o conf L mv t τ₂) : τ₁ = τ₂ := by
  obtain ⟨a₁, b₁, c₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂⟩ := h₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact c₂ τ₁ a₁ hlt (by rw [b₁, b₂])
  · exact c₁ τ₂ a₂ hlt (by rw [b₁, b₂])

/-- **Drops through the same stick state are separated by a re-arming pull-in.**  If two drops
`t₁ < t₂` of an injective zero-player run (`t₂ + 2 < L`) have the same stick state, then the first
re-entry `τ` of the stick router into it after `t₁` exists, lies before the later stick move
(`τ < s₂ < t₂`), and is the second move of a bounce (`drop_rearm`): a *pull-in* consuming the
hole parked by `t₁`. -/
theorem drop_rearm_between (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t₁ t₂ : ℕ} (hd₁ : IsDrop L mv t₁) (hd₂ : IsDrop L mv t₂) (h12 : t₁ < t₂)
    (hend : t₂ + 2 < L)
    (hσ : conf (t₂ - gap (Bnc L mv) t₂ - gap (Bnc L mv) t₂)
        (mv (t₂ - gap (Bnc L mv) t₂ - gap (Bnc L mv) t₂)) =
      conf (t₁ - gap (Bnc L mv) t₁ - gap (Bnc L mv) t₁)
        (mv (t₁ - gap (Bnc L mv) t₁ - gap (Bnc L mv) t₁))) :
    ∃ τ, Rearms o conf L mv t₁ τ ∧ t₁ + 2 ≤ τ ∧ τ < t₂ - gap (Bnc L mv) t₂ - gap (Bnc L mv) t₂ ∧
      mv (τ - 1) = mv τ := by
  classical
  have hone₁ := drop_oneway hI hS h hret hseq hown mv hmv hnf hinj hd₁ (by omega)
  have hadv := drop_stick_adv hI hS h hret hseq hown mv hmv hnf hinj hd₁ (by omega)
  have hst := drop_stick_gt hI hS h hret hseq hown mv hmv hnf hinj hd₁ hd₂ h12 hend
  have hb₀ : Bnc L mv (t₁ - gap (Bnc L mv) t₁) := gap_bnc hd₁.2.1
  set s₁ := t₁ - gap (Bnc L mv) t₁ - gap (Bnc L mv) t₁ with hs₁
  set s₂ := t₂ - gap (Bnc L mv) t₂ - gap (Bnc L mv) t₂ with hs₂
  set w := mv s₁ with hw
  set σ := conf s₁ w with hσd
  have hww : mv s₂ = w := by
    have e1 := hown s₂ (by omega) (mv s₂)
    have e2 := hown s₁ (by omega) w
    rw [hσ] at e1
    exact e1.symm.trans e2
  have hgt : t₁ < s₂ := by
    rcases hst with hst | ⟨-, hst⟩
    · exact hst
    · exfalso
      apply hone₁.1
      rw [← hww, hst]
      exact hb₀.2
  have hσ₂ : conf s₂ w = σ := by rw [← hww]; exact hσ
  have hne₁ : conf (t₁ + 1) w ≠ σ := by rw [hadv.1]; exact hadv.2
  have hex : ∃ j, t₁ + 1 ≤ j ∧ conf j w = σ := ⟨s₂, by omega, hσ₂⟩
  set j := Nat.find hex with hjd
  have hj1 : t₁ + 1 ≤ j := (Nat.find_spec hex).1
  have hj2 : conf j w = σ := (Nat.find_spec hex).2
  have hjmin : ∀ j', t₁ + 1 ≤ j' → j' < j → conf j' w ≠ σ := fun j' a b c =>
    Nat.find_min hex b ⟨a, c⟩
  have hjs : j ≤ s₂ := Nat.find_min' hex ⟨by omega, hσ₂⟩
  have hj2' : t₁ + 2 ≤ j := by
    by_contra hc
    exact hne₁ (by rw [show t₁ + 1 = j by omega]; exact hj2)
  have hjs' : j < s₂ ∨ j = s₂ := Nat.lt_or_eq_of_le hjs
  obtain ⟨y, hoy⟩ := hmv (j - 1) (by omega)
  have hmw : mv (j - 1) = w := by
    by_contra hc
    have := conf_succ_other h (t := j - 1) (x := w) (by omega) (fun s e => hc (by
      rw [hoy] at e; exact (Prod.mk.inj (Option.some.inj e)).1))
    rw [show j - 1 + 1 = j by omega] at this
    exact hjmin (j - 1) (by omega) (by omega) (this ▸ hj2)
  have hy : y = σ := by
    have := conf_succ_mover h (t := j - 1) (by omega) hoy
    rw [show j - 1 + 1 = j by omega, hmw, hj2] at this
    exact this.symm
  have hoτ : o (j - 1) = some (w, σ) := by rw [hoy, hmw, hy]
  have hR : Rearms o conf L mv t₁ (j - 1) := by
    refine ⟨by omega, hoτ, ?_⟩
    intro t' h1 h2 e
    rw [hoτ] at e
    have := conf_succ_mover h (t := t') (by omega) e
    exact hjmin (t' + 1) (by omega) (by omega) this
  have hτs : j - 1 < s₂ := by omega
  obtain ⟨hτ2, hb⟩ := drop_rearm hI h hret hseq hown mv hmv hinj hd₁ (τ := j - 1) (by omega)
    (by omega) hoτ (fun t' a b e => hR.2.2 t' a b (by rw [e, hoτ]))
  exact ⟨j - 1, hR, hτ2, hτs, hb⟩

open Classical in
/-- The **re-arming pull-ins** of a run: first re-entries of a stick router into the stick state
of an earlier drop (each the second move of a bounce, `drop_rearm`). -/
noncomputable def pullIns (o : ℕ → Option (Fin k × Fin m)) (conf : ℕ → Conf k m) (L : ℕ)
    (mv : ℕ → Fin k) : Finset ℕ :=
  (Finset.range L).filter (fun τ => ∃ t, t + 2 < L ∧ IsDrop L mv t ∧ Rearms o conf L mv t τ)

open Classical in
/-- **Drops are matched injectively with pull-ins: `W ≤ m + #pull-ins`.**  In an injective
zero-player run, every drop (before `L - 2`) that is followed by a later drop through the same
stick state is re-armed in between (`drop_rearm_between`), distinct such drops have distinct
re-arming pull-ins (different stick states give different moves; equal stick states give
disjoint intervals), and the remaining drops have pairwise distinct stick states. -/
theorem drop_card_rearm (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    ((Finset.range (L - 2)).filter (IsDrop L mv)).card ≤ m + (pullIns o conf L mv).card := by
  set D := (Finset.range (L - 2)).filter (IsDrop L mv) with hD
  set σf : ℕ → Fin m := fun t => conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t)
    (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)) with hσf
  set D' := D.filter (fun t => ∃ t₂ ∈ D, t < t₂ ∧ σf t₂ = σf t) with hD'
  have memD : ∀ t, t ∈ D ↔ t + 2 < L ∧ IsDrop L mv t := by
    intro t; rw [hD, Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
  have hsub : D' ⊆ D := Finset.filter_subset _ _
  -- drops without a later drop through the same stick state
  have h1 : (D \ D').card ≤ m := by
    have := Finset.card_le_card_of_injOn σf (s := D \ D') (t := (Finset.univ : Finset (Fin m)))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    · simpa using this
    intro a ha b hb hab
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ha.2 (by rw [hD', Finset.mem_filter]; exact ⟨ha.1, b, hb.1, hlt, hab.symm⟩)
    · exact hb.2 (by rw [hD', Finset.mem_filter]; exact ⟨hb.1, a, ha.1, hlt, hab⟩)
  -- the re-arm of a drop with a later drop through the same stick state
  have hre : ∀ a ∈ D', ∀ b ∈ D, a < b → σf b = σf a →
      ∃ τ, Rearms o conf L mv a τ ∧ τ < b := by
    intro a ha b hb hab he
    have ha' := (memD a).1 (hsub ha)
    have hb' := (memD b).1 hb
    obtain ⟨τ, hR, -, hτ, -⟩ := drop_rearm_between hI hS h hret hseq hown mv hmv hnf hinj
      ha'.2 hb'.2 hab hb'.1 he
    exact ⟨τ, hR, by omega⟩
  have hex : ∀ a ∈ D', ∃ τ, Rearms o conf L mv a τ := by
    intro a ha
    obtain ⟨-, b, hb, hab, he⟩ := (Finset.mem_filter.1 ha)
    obtain ⟨τ, hR, -⟩ := hre a ha b hb hab he
    exact ⟨τ, hR⟩
  let f : ℕ → ℕ := fun a => if hh : ∃ τ, Rearms o conf L mv a τ then Classical.choose hh else 0
  have hf : ∀ a ∈ D', Rearms o conf L mv a (f a) := by
    intro a ha
    have hh := hex a ha
    simp only [f, hh, ↓reduceDIte]
    exact Classical.choose_spec hh
  have h2 : D'.card ≤ (pullIns o conf L mv).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      have ha' := Finset.mem_coe.1 ha
      obtain ⟨-, b, hb, hab, he⟩ := (Finset.mem_filter.1 ha')
      obtain ⟨τ, hR, hτb⟩ := hre a ha' b hb hab he
      have e := rearms_unique (hf a ha') hR
      have hb' := (memD b).1 hb
      have ha'' := (memD a).1 (hsub ha')
      rw [Finset.mem_coe, pullIns, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, a, ha''.1, ha''.2, hf a ha'⟩
    · intro a ha b hb hab
      have ha' := Finset.mem_coe.1 ha
      have hb' := Finset.mem_coe.1 hb
      have Ra := hf a ha'
      have Rb := hf b hb'
      rw [← hab] at Rb
      have hσe : σf a = σf b := by
        have e := Ra.2.1.symm.trans Rb.2.1
        exact (Prod.mk.inj (Option.some.inj e)).2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨τ, hR, hτb⟩ := hre a ha' b (hsub hb') hlt hσe.symm
        have := rearms_unique Ra hR
        have := Rb.1
        omega
      · obtain ⟨τ, hR, hτb⟩ := hre b hb' a (hsub ha') hlt hσe
        have := rearms_unique Rb hR
        have := Ra.1
        omega
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

end Stick

/-! ### The shield: a bounce right after a drop un-executes it -/

section Unexec

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Un-execution.**  Let `t` be a drop of an injective zero-player run (`g = gap t`,
`t₀ = t - g`, `s = t₀ - g`, previous bouncer `v = mv t₀`, drop bouncer `x = mv t`), and let `b > t`
be the **next bounce** (no bounce in `(t, b)`), whose mirror runs bounce-free for `n = b - t - 1`
steps.  Then the mirror of `b` undoes everything after the drop's first move:
* the move at `2b - t` is `x` undoing its pick-up (`mv (2b - t) = x`), and
* **`conf (2b - t + 1) = conf (s + 1)[v ↦ conf (t₀ + 2) v][mv b ↦ conf (b + 2) (mv b)]`**:
  the configuration right after the stick move, with only `v` (bounced) and the new bouncer
  changed;
* `x` cannot go on undoing (`o (2b - t + 1) ≠ (x, conf t x)`): the twin of its pre-drop state is
  the stick state `σ`, which the stick router has not re-entered since the drop unless `b` itself
  is the re-arming pull-in — and then the stick router sits on `σ`.

So a drop survives the next bounce only in the configuration of the stick move: a bounce that
follows a drop with no bounce in between erases the loop reversal (*shield* = a bounce strictly
between a drop and its re-arm). -/
theorem unexec (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (htb : t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t < L) :
    mv (2 * b - t) = mv t ∧
      conf (2 * b - t + 1) =
        Function.update
          (Function.update (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1))
            (mv (t - gap (Bnc L mv) t)) (conf (t - gap (Bnc L mv) t + 2) (mv (t - gap (Bnc L mv) t))))
          (mv b) (conf (b + 2) (mv b)) ∧
      (2 * b - t + 1 < L → o (2 * b - t + 1) ≠ some (mv t, conf t (mv t))) := by
  classical
  have hdc := drop_conf hI h hret hseq hown mv hmv hinj hd
  obtain ⟨hbt, -, hxw, htw⟩ := drop_hole hI h hret hseq hown mv hmv hinj hd
  set n := b - t - 1 with hn
  -- the new bouncer is idle after the drop (else a revisit, i.e. a repeat)
  have hv : ∀ τ, b - n ≤ τ → τ < b → mv τ ≠ mv b := by
    intro τ₁ h1 h2 e₁
    obtain ⟨τ, hτ1, hτ2, hτ3, hτ4⟩ := exists_last (P := fun x => mv x = mv b) h2 e₁
    have key := revisit_repeat hI h hret hseq hown mv hmv (t₀ := b) (τ := τ) hτ2 hτ3
      (fun τ' a c => hτ4 τ' a c) (fun τ' a c => hnob τ' (by omega) (by omega)) hbb.2
      (fun τ' a c => by
        have := hfwd (τ' - b) (by omega) (by omega)
        rwa [show b + 1 + (τ' - b) = τ' + 1 by omega, show b + (τ' - b) = τ' by omega] at this)
      (by omega)
    exact hinj τ (2 * b - τ + 2) (by omega) (by omega) key.2.symm
  obtain ⟨hm, hc, -⟩ := mirror hI h hret hseq hown mv hmv (t := b) (n := n) (by omega) (by omega)
    hbb.2 (fun τ a c => by
      have := hnob (τ - 1) (by omega) (by omega)
      rwa [show τ - 1 + 1 = τ by omega] at this) hv hfwd n le_rfl
  rw [show b - n = t + 1 by omega, show b + 1 + n = 2 * b - t by omega] at hm
  rw [show b - n = t + 1 by omega, show b + 2 + n = 2 * b - t + 1 by omega, hdc] at hc
  refine ⟨by rw [hm, hbt], hc, ?_⟩
  intro hL' hot
  set x := mv t with hx
  set s := t - gap (Bnc L mv) t - gap (Bnc L mv) t with hsd
  set w := mv s with hw
  set σ := conf s w with hσ
  -- some move in `[t, 2b - t + 1)` entered the stick state `σ`
  have hent : ∃ t', t ≤ t' ∧ t' < 2 * b - t + 1 ∧ ∃ j, o t' = some (j, σ) := by
    by_contra hno
    push Not at hno
    refine back_move_false h hret (a := t) (t := 2 * b - t + 1) (by omega) hL' rfl hot ?_
    intro t' h1 h2 j y hy hty
    have : y = σ := twin_inj hI hty htw
    exact hno t' h1 h2 j (this ▸ hy)
  set τ := Nat.find hent with hτd
  have hτ1 : t ≤ τ := (Nat.find_spec hent).1
  have hτ2 : τ < 2 * b - t + 1 := (Nat.find_spec hent).2.1
  obtain ⟨j, hoj⟩ : ∃ j, o τ = some (j, σ) := (Nat.find_spec hent).2.2
  have hτmin : ∀ t', t ≤ t' → t' < τ → ∀ j, o t' ≠ some (j, σ) := fun t' a c j e =>
    Nat.find_min hent c ⟨a, by omega, j, e⟩
  have hjw : j = w := by rw [← owner_mover h (by omega) hoj, hσ, hown s (by omega)]
  rw [hjw] at hoj
  have htτ : t < τ := by
    rcases Nat.eq_or_lt_of_le hτ1 with e | hlt
    · exfalso
      rw [← e] at hoj
      obtain ⟨y, hy⟩ := hmv t (by omega)
      rw [hy] at hoj
      exact hxw (Prod.mk.inj (Option.some.inj hoj)).1
    · exact hlt
  obtain ⟨hτ2', hbτ⟩ := drop_rearm hI h hret hseq hown mv hmv hinj hd (τ := τ) htτ (by omega)
    hoj (fun t' a c => hτmin t' (by omega) c w)
  have hmτ : mv τ = w := by
    obtain ⟨y, hy⟩ := hmv τ (by omega)
    rw [hoj] at hy
    exact (Prod.mk.inj (Option.some.inj hy)).1.symm
  rcases Nat.lt_trichotomy (τ - 1) b with hlt | heq | hgt
  · exact hnob (τ - 1) (by omega) hlt (by rw [show τ - 1 + 1 = τ by omega]; exact hbτ.symm)
  · -- `b` is the re-arming pull-in: the stick router sits on `σ`, blocking `x`
    have hmb : mv b = w := by rw [← heq, hbτ, hmτ]
    have hwσ : conf (2 * b - t + 1) w = σ := by
      rw [hc, ← hmb, Function.update_self]
      have := conf_succ_mover h (t := τ) (by omega) hoj
      rw [show τ + 1 = b + 2 by omega] at this
      rw [hmb]; exact this
    have hst := h (2 * b - t + 1) hL'
    rw [hot] at hst
    exact hst.1.2.2 w (Ne.symm hxw) (by rw [htw, hwσ])
  · have := hfwd (τ - 1 - b) (by omega) (by omega)
    rw [show b + 1 + (τ - 1 - b) = τ by omega, show b + (τ - 1 - b) = τ - 1 by omega] at this
    exact this hbτ.symm

/-- **Un-execution by the re-arming pull-in.**  If the next bounce `b` after a drop `t` is the
pull-in that re-arms it (`mv b` re-enters the stick state at `b + 1`), and its mirror runs
bounce-free, then the run returns to the configuration **just before the stick move, with only
the previous bouncer `v` changed**: `conf (2b - t + 1) = conf s[v ↦ conf (t₀ + 2) v]` — the drop
and everything after it are erased, except `v`'s slow hop. -/
theorem unexec_rearm (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (htb : t < b) (hbb : Bnc L mv b)
    (hR : Rearms o conf L mv t (b + 1))
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t < L) :
    conf (2 * b - t + 1) =
      Function.update (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t))
        (mv (t - gap (Bnc L mv) t)) (conf (t - gap (Bnc L mv) t + 2) (mv (t - gap (Bnc L mv) t))) := by
  obtain ⟨-, hc, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd htb hbb hnob hfwd hL
  have hone := drop_oneway hI hS h hret hseq hown mv hmv hnf hinj hd (by omega)
  set s := t - gap (Bnc L mv) t - gap (Bnc L mv) t with hsd
  set v := mv (t - gap (Bnc L mv) t) with hv
  have hmb : mv b = mv s := by
    have e := hR.2.1
    obtain ⟨y, hy⟩ := hmv (b + 1) (by omega)
    rw [e] at hy
    rw [← hbb.2]; exact (Prod.mk.inj (Option.some.inj hy)).1.symm
  have hσ : conf (b + 2) (mv b) = conf s (mv s) := by
    rw [hmb]; exact conf_succ_mover h (t := b + 1) (by omega) hR.2.1
  rw [hc, hσ, hmb, Function.update_comm (Ne.symm hone.1)]
  congr 1
  have hst := conf_step h mv hmv (t := s) (by omega)
  rw [hst, Function.update_idem, Function.update_eq_self]

end Unexec

/-! ### Breakouts after a drop restore the stick configuration -/

section Breakout

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Mirror in injective runs.**  A bounce `b` with `n` bounce-free moves before and after it:
the bouncer is idle in `[b - n, b)` (else a revisit, i.e. a repeat), so `mirror` applies. -/
theorem mirror_inj (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {b n : ℕ} (hnb : n ≤ b) (hL : b + 1 + n < L) (hbb : mv (b + 1) = mv b)
    (hpre : ∀ τ, b - n ≤ τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (b + 1 + i) ≠ mv (b + i)) :
    (∀ τ, b - n ≤ τ → τ < b → mv τ ≠ mv b) ∧
    ∀ i, i ≤ n → mv (b + 1 + i) = mv (b - i) ∧
      conf (b + 2 + i) = Function.update (conf (b - i)) (mv b) (conf (b + 2) (mv b)) ∧
      conf (b + 1 + i) (mv (b - i)) = conf (b - i + 1) (mv (b - i)) := by
  classical
  have hv : ∀ τ, b - n ≤ τ → τ < b → mv τ ≠ mv b := by
    intro τ₁ h1 h2 e₁
    obtain ⟨τ, hτ1, hτ2, hτ3, hτ4⟩ := exists_last (P := fun x => mv x = mv b) h2 e₁
    have key := revisit_repeat hI h hret hseq hown mv hmv (t₀ := b) (τ := τ) hτ2 hτ3
      (fun τ' a c => hτ4 τ' a c) (fun τ' a c => hpre τ' (by omega) c) hbb
      (fun τ' a c => by
        have := hfwd (τ' - b) (by omega) (by omega)
        rwa [show b + 1 + (τ' - b) = τ' + 1 by omega, show b + (τ' - b) = τ' by omega] at this)
      (by omega)
    exact hinj τ (2 * b - τ + 2) (by omega) (by omega) key.2.symm
  refine ⟨hv, mirror hI h hret hseq hown mv hmv hnb hL hbb (fun τ a c => ?_) hv hfwd⟩
  have := hpre (τ - 1) (by omega) (by omega)
  rwa [show τ - 1 + 1 = τ by omega] at this

/-- A token on a non-free state has a twin with a different owner. -/
lemma twin_of_nf (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {t : ℕ} (ht : t ≤ L)
    (j : Fin k) : ∃ x, I.twin (conf t j) = some x ∧ I.owner x ≠ I.owner (conf t j) := by
  have hf := hnf t ht j
  cases hc : I.twin (conf t j) with
  | none => exact absurd (fun s' e => by rw [hc] at e; cases e) hf
  | some x =>
    refine ⟨x, rfl, fun e => hf fun s' e' => ?_⟩
    rw [hc] at e'
    rw [← Option.some.inj e']; exact e

/-- **The drop's pick-up.**  The drop bouncer `x = mv t` enters, at `t + 1`, the twin of the state
`X = conf t₀ v` that the previous bouncer `v = mv t₀` left (`mirror_pickup`): `x` takes the hole
`v` parked. -/
theorem drop_pickup (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t) (hend : t + 2 < L) :
    I.twin (conf (t + 2) (mv t)) = some (conf (t - gap (Bnc L mv) t) (mv (t - gap (Bnc L mv) t))) := by
  obtain ⟨hbt, hg, hlt⟩ := hd
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set g₀ := gap (Bnc L mv) t₀ with hg₀def
  have hgl₀ : g₀ ≤ t₀ + 1 := gap_le (bnc := Bnc L mv) t₀
  have hb₀ : Bnc L mv t₀ := gap_bnc hg
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  have hfr₀ := gap_free (bnc := Bnc L mv) (t := t₀)
  have hlt' : g < g₀ := hlt
  obtain ⟨hv, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := t₀) (n := g - 1) (by omega)
    (by omega) hb₀.2
    (fun τ a c e => hfr₀ τ (by omega) c ⟨by omega, e⟩)
    (fun i a c e => hfr (t₀ + i) (by omega) (by omega)
      ⟨by omega, by rw [show t₀ + i + 1 = t₀ + 1 + i by omega]; exact e⟩)
  obtain ⟨hm, -, hs⟩ := hM (g - 1) le_rfl
  rw [show t₀ + 1 + (g - 1) = t by omega] at hm hs
  set x := mv t with hx
  obtain ⟨α, hoα⟩ := hmv t (by omega)
  obtain ⟨γ, hoγ⟩ := hmv (t + 1) (by omega)
  rw [hbt.2] at hoγ
  have hγ : conf (t + 2) x = γ := conf_succ_mover h (by omega) hoγ
  obtain ⟨X', hX', hXo⟩ := twin_of_nf hnf (t := t + 2) (by omega) x
  rw [hγ] at hX' hXo
  have hne := (no_double_return h hret (by omega) hoα hoγ).1
  have hpk := mirror_pickup hI h hret hseq hown mv hmv (t := t₀) (n := g - 1) (by omega)
    (by omega) (by omega) hb₀.2
    (fun τ a c => by
      have := hfr₀ (τ - 1) (by omega) (by omega)
      intro e; exact this ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact e⟩) hv
    (fun i a c e => hfr (t₀ + i) (by omega) (by omega)
      ⟨by omega, by rw [show t₀ + i + 1 = t₀ + 1 + i by omega]; exact e⟩)
    (s := γ) (x := X')
    (by rw [show t₀ + 2 + (g - 1) = t + 1 by omega, ← hm]; exact hoγ)
    (by rw [← hm] at hs ⊢; rw [← hs]; exact hne) hX'
    (by
      have e := owner_mover h (t := t + 1) (by omega) hoγ
      rw [e] at hXo; rw [← hm]; exact hXo)
  rw [hγ, hX', hpk]

/-- **After a drop: re-execution and transit.**  Let `t` be a drop (`g = gap t ≥ 2`) with no
bounce among the next `g - 1` moves.  Then the run re-executes the loop and the previous bouncer
`v = mv t₀` *transits* at `t + g`: `mv (t + g) = v` and
`conf (t + g + 1) = conf (t₀ + 1)[x ↦ conf (t + 2) x]` (the loop reversed, `v` back on its
middle state).  Moreover `v` does **not** bounce right after its transit (the pick-up at the end
of this mirror would be the stick router's, `mirror_pickup`): the next bounce after a drop is a
drop (inside the re-execution) or a *breakout* past the transit. -/
theorem post_drop (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (hnob : ∀ τ, t < τ → τ < t + gap (Bnc L mv) t → mv (τ + 1) ≠ mv τ)
    (hL : t + gap (Bnc L mv) t + 1 < L) :
    mv (t + gap (Bnc L mv) t) = mv (t - gap (Bnc L mv) t) ∧
      conf (t + gap (Bnc L mv) t + 1) =
        Function.update (conf (t - gap (Bnc L mv) t + 1)) (mv t) (conf (t + 2) (mv t)) ∧
      mv (t + gap (Bnc L mv) t + 1) ≠ mv (t + gap (Bnc L mv) t) := by
  have hone := drop_oneway hI hS h hret hseq hown mv hmv hnf hinj hd (by omega)
  obtain ⟨-, -, -, htw⟩ := drop_hole hI h hret hseq hown mv hmv hinj hd
  have hg := hd.2.1
  have hb₀ : Bnc L mv (t - gap (Bnc L mv) t) := gap_bnc hg
  have hbt := hd.1
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  obtain ⟨hv, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := t) (n := g - 1) (by omega)
    (by omega) hbt.2
    (fun τ a c e => hfr τ (by omega) c ⟨by omega, e⟩)
    (fun i a c => by rw [show t + 1 + i = t + i + 1 by omega]; exact hnob (t + i) (by omega) (by omega))
  obtain ⟨hm, hc, hs⟩ := hM (g - 1) le_rfl
  rw [show t + 1 + (g - 1) = t + g by omega, show t - (g - 1) = t₀ + 1 by omega, hb₀.2] at hm
  rw [show t + 2 + (g - 1) = t + g + 1 by omega, show t - (g - 1) = t₀ + 1 by omega] at hc
  rw [show t + 1 + (g - 1) = t + g by omega, show t - (g - 1) = t₀ + 1 by omega, hb₀.2,
    show t₀ + 1 + 1 = t₀ + 2 by omega] at hs
  refine ⟨hm, hc, ?_⟩
  intro e
  set v := mv t₀ with hvd
  obtain ⟨A', hoA⟩ := hmv (t + g) (by omega)
  obtain ⟨S, hoS⟩ := hmv (t + g + 1) hL
  rw [e, hm] at hoS
  rw [hm] at hoA
  have hS' : conf (t + g + 2) v = S := conf_succ_mover h (t := t + g + 1) hL hoS
  obtain ⟨X', hX', hXo⟩ := twin_of_nf hnf (t := t + g + 2) (by omega) v
  rw [hS', owner_mover h hL hoS] at hXo
  rw [hS'] at hX'
  have hne := (no_double_return h hret (by omega) hoA (by rw [show t + g + 1 = t + g + 1 by rfl]; exact hoS)).1
  have hpk := mirror_pickup hI h hret hseq hown mv hmv (t := t) (n := g - 1) (by omega) (by omega)
    (by omega) hbt.2
    (fun τ a c => by
      have := hfr (τ - 1) (by omega) (by omega)
      intro e'; exact this ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact e'⟩) hv
    (fun i a c => by rw [show t + 1 + i = t + i + 1 by omega]; exact hnob (t + i) (by omega) (by omega))
    (s := S) (x := X')
    (by rw [show t + 2 + (g - 1) = t + g + 1 by omega, show t - (g - 1) = t₀ + 1 by omega, hb₀.2]
        exact hoS)
    (by rw [show t - (g - 1) = t₀ + 1 by omega, show t₀ + 1 + 1 = t₀ + 2 by omega, hb₀.2, ← hs]
        exact hne)
    hX' (by rw [show t - (g - 1) = t₀ + 1 by omega, hb₀.2]; exact hXo)
  -- the picked-up hole is the stick hole: `S` would be the stick state, owned by the stick router
  rw [← hpk] at hX'
  have hSσ := twin_inj hI hX' htw
  apply hone.1
  have e1 := owner_mover h hL hoS
  rw [hSσ, hown _ (by omega)] at e1
  exact e1

/-- **A breakout after a drop restores the stick configuration.**  Let `t` be a drop
(`g = gap t ≥ 2`, stick move `s = t - 2g`, previous bouncer `v = mv t₀`), let the next bounce `b`
be a breakout (`b > t + g`: past `v`'s transit, `post_drop`), let its mirror run bounce-free back
over the drop (`unexec`), and let the step after that be a continuation.  Then that step is `v`
re-entering its pre-bounce state `X = conf t₀ v` (the hole `x` released when undoing its
pick-up), and
**`conf (2b - t + 2) = conf (s + 1)[mv b ↦ conf (b + 2) (mv b)]`**:
the run is back at the configuration right after the stick move, the breakout router being the
only difference.  The loop orientation, `v` and the drop bouncer are restored; the stick router
stays advanced (`σ'`), its hole parked and unready (`parked_unready`), and the travelling hole is
now `v`'s handle released towards its tail.  (If instead the step is a bounce, it is the drop
bouncer picking up the breakout's parked hole, `mirror_pickup`.) -/
theorem breakout_return (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (htb : t + gap (Bnc L mv) t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t + 1 < L) (hcont : mv (2 * b - t + 1) ≠ mv (2 * b - t)) :
    mv (2 * b - t + 1) = mv (t - gap (Bnc L mv) t) ∧
      conf (2 * b - t + 2) =
        Function.update (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1)) (mv b)
          (conf (b + 2) (mv b)) := by
  obtain ⟨hmx, hc, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd (by omega) hbb hnob hfwd
    (by omega)
  obtain ⟨hvb, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  obtain ⟨-, -, hs3⟩ := hM (b - t - 1) le_rfl
  rw [show b + 1 + (b - t - 1) = 2 * b - t by omega, show b - (b - t - 1) = t + 1 by omega,
    hd.1.2] at hs3
  obtain ⟨htg, -, -⟩ := post_drop hI hS h hret hseq hown mv hmv hnf hinj hd hg2
    (fun τ a c => hnob τ a (by omega)) (by omega)
  have hpk := drop_pickup hI h hret hseq hown mv hmv hnf hinj hd hg2 (by omega)
  obtain ⟨hidle, -⟩ := drop_mirror hI h hret hseq hown mv hmv hinj hd
  have hg := hd.2.1
  have hlt0 := hd.2.2
  have hgl0 := gap_le (bnc := Bnc L mv) (t - gap (Bnc L mv) t)
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set v := mv t₀ with hvd
  set s := t₀ - g with hsd
  have huv : mv b ≠ v := fun e => hvb (t + g) (by omega) (by omega) (htg.trans e.symm)
  have hcn := cont_of_ne hI h hret hseq mv hmv (t := 2 * b - t) (by omega) hcont
  rw [hmx, hs3] at hcn
  rw [show 2 * b - t + 2 = 2 * b - t + 1 + 1 by omega] at hcn
  have hX := twin_inj hI hcn hpk
  have hy : mv (2 * b - t + 1) = v := by
    have e := hown (2 * b - t + 1 + 1) (by omega) (mv (2 * b - t + 1))
    rw [hX, hown t₀ (le_trans (Nat.sub_le t g) (by omega))] at e
    exact e.symm
  refine ⟨hy, ?_⟩
  have hst := conf_step h mv hmv (t := 2 * b - t + 1) hL
  have hvX : conf (s + 1) v = conf t₀ v := by
    have := conf_const_mv h mv hmv (z := v) (a := s + 1) (b := t₀) (by omega)
      (le_trans (Nat.sub_le t g) (by omega)) (fun τ a c => hidle τ a c)
    exact this.symm
  rw [show 2 * b - t + 2 = 2 * b - t + 1 + 1 by omega, hst, hX, hy, hc]
  funext z
  by_cases hz : z = v
  · subst hz
    rw [Function.update_self, Function.update_of_ne (Ne.symm huv), hvX]
  · rw [Function.update_of_ne hz]
    by_cases hzb : z = mv b
    · subst hzb; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hzb, Function.update_of_ne hzb, Function.update_of_ne hz]

/-- **After an un-execution by the re-arm, the drop bouncer must bounce.**  In the situation of
`unexec_rearm` (the next bounce `b` after the drop `t` is its re-arming pull-in, mirror
bounce-free, `g ≥ 2`), the step after the un-execution is again a move of the drop bouncer
`x = mv t`: the continuation would be `v` re-entering `X = conf t₀ v` (the hole `x` just
released), which restores `conf s` exactly — a repeat. -/
theorem unexec_rearm_bounce (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t) (htb : t < b)
    (hbb : Bnc L mv b) (hR : Rearms o conf L mv t (b + 1))
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t + 1 < L) :
    mv (2 * b - t + 1) = mv t := by
  have hc := unexec_rearm hI hS h hret hseq hown mv hmv hnf hinj hd htb hbb hR hnob hfwd
    (by omega)
  obtain ⟨hmx, -, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd htb hbb hnob hfwd (by omega)
  obtain ⟨-, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  obtain ⟨-, -, hs3⟩ := hM (b - t - 1) le_rfl
  rw [show b + 1 + (b - t - 1) = 2 * b - t by omega, show b - (b - t - 1) = t + 1 by omega,
    hd.1.2] at hs3
  have hpk := drop_pickup hI h hret hseq hown mv hmv hnf hinj hd hg2 (by omega)
  have hone := drop_oneway hI hS h hret hseq hown mv hmv hnf hinj hd (by omega)
  obtain ⟨hidle, -⟩ := drop_mirror hI h hret hseq hown mv hmv hinj hd
  have hg := hd.2.1
  have hlt0 := hd.2.2
  have hgl0 := gap_le (bnc := Bnc L mv) (t - gap (Bnc L mv) t)
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set v := mv t₀ with hvd
  set s := t₀ - g with hsd
  by_contra hne
  have hcont : mv (2 * b - t + 1) ≠ mv (2 * b - t) := by rw [hmx]; exact hne
  have hcn := cont_of_ne hI h hret hseq mv hmv (t := 2 * b - t) (by omega) hcont
  rw [hmx, hs3, show 2 * b - t + 2 = 2 * b - t + 1 + 1 by omega] at hcn
  have hX := twin_inj hI hcn hpk
  have hy : mv (2 * b - t + 1) = v := by
    have e := hown (2 * b - t + 1 + 1) (by omega) (mv (2 * b - t + 1))
    rw [hX, hown t₀ (le_trans (Nat.sub_le t g) (by omega))] at e
    exact e.symm
  have hvX : conf s v = conf t₀ v := by
    have := conf_const_mv h mv hmv (z := v) (a := s) (b := t₀) (by omega)
      (le_trans (Nat.sub_le t g) (by omega)) (fun τ a c => by
        rcases Nat.eq_or_lt_of_le a with e | hlt
        · rw [← e]; exact hone.1
        · exact hidle τ (by omega) c)
    exact this.symm
  have hst := conf_step h mv hmv (t := 2 * b - t + 1) hL
  rw [hX, hy, hc, Function.update_idem, ← hvX, Function.update_eq_self] at hst
  exact hinj s (2 * b - t + 1 + 1) (by omega) (by omega) hst.symm

/-- The gap after a bounce `t` with no bounce in `(t, b)`. -/
lemma gap_eq_of {bnc : ℕ → Prop} [DecidablePred bnc] {t b : ℕ} (ht : bnc t) (htb : t < b)
    (hno : ∀ τ, t < τ → τ < b → ¬ bnc τ) : gap bnc b = b - t := by
  induction b, htb using Nat.le_induction with
  | base => rw [gap_succ_of ht]; omega
  | succ b hb ih =>
    rw [gap_succ_of_not (hno b (by omega) (by omega)), ih (fun τ a c => hno τ a (by omega))]
    omega

/-- **The only drop right after a drop is its own re-arm.**  Let `t` be a drop
(`g = gap t ≥ 3`) and `b` the next bounce, inside the re-execution (`b < t + g`, `b + 2 < L`).
Then `b = t + g - 1` (the stick move of `b` must be one-way, and inside the re-execution only `v`'s
second bounce move can be, `drop_stick_gt`), and the move at `b + 1` is the stick router `w`
re-entering its stick state: **`b` is the re-arming pull-in of `t`** (`mirror_pickup`: the hole
picked up during the re-execution is the one the drop parked).  So a drop is shielded by another
drop never *immediately*: the next bounce after a drop is its own re-arm (which un-executes it,
`unexec_rearm`) or a breakout past the transit (`post_drop`, `breakout_return`). -/
theorem post_drop_chain (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg3 : 3 ≤ gap (Bnc L mv) t) (htb : t < b)
    (hbb : Bnc L mv b) (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hbg : b < t + gap (Bnc L mv) t) (hL : b + 2 < L) :
    b + 1 = t + gap (Bnc L mv) t ∧ Rearms o conf L mv t (b + 1) := by
  classical
  have hgb : gap (Bnc L mv) b = b - t := gap_eq_of hd.1 htb
    (fun τ a c hb' => hnob τ a c hb'.2)
  have hdb : IsDrop L mv b := by
    refine ⟨hbb, by omega, ?_⟩
    rw [hgb, show b - (b - t) = t by omega]
    omega
  have hst := drop_stick_gt hI hS h hret hseq hown mv hmv hnf hinj hd hdb htb hL
  rw [hgb, show b - (b - t) = t by omega] at hst
  have hb1 : b + 1 = t + gap (Bnc L mv) t := by
    rcases hst with hst | ⟨-, hst⟩
    · omega
    · have := hd.2.1; omega
  refine ⟨hb1, ?_⟩
  obtain ⟨hxt, -, hxw, htw⟩ := drop_hole hI h hret hseq hown mv hmv hinj hd
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  set g := gap (Bnc L mv) t with hgdef
  set s := t - g - g with hsd
  set w := mv s with hw
  set σ := conf s w with hσ
  -- the mirror of the drop's epoch (the re-execution) up to `b`
  obtain ⟨hv, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := t) (n := g - 2)
    (by have := hd.2.1; omega) (by omega) hd.1.2
    (fun τ a c e => hfr τ (by omega) c ⟨by omega, e⟩)
    (fun i a c => by rw [show t + 1 + i = t + i + 1 by omega]; exact hnob (t + i) (by omega) (by omega))
  obtain ⟨hm, -, hs⟩ := hM (g - 2) le_rfl
  rw [show t + 1 + (g - 2) = b by omega] at hm hs
  obtain ⟨A', hoA⟩ := hmv b (by omega)
  obtain ⟨S, hoS⟩ := hmv (b + 1) (by omega)
  rw [hbb.2] at hoS
  have hS' : conf (b + 2) (mv b) = S := conf_succ_mover h (t := b + 1) (by omega) hoS
  obtain ⟨X', hX', hXo⟩ := twin_of_nf hnf (t := b + 2) (by omega) (mv b)
  rw [hS'] at hX' hXo
  rw [owner_mover h (t := b + 1) (by omega) hoS] at hXo
  have hne := (no_double_return h hret (by omega) hoA hoS).1
  have hpk := mirror_pickup hI h hret hseq hown mv hmv (t := t) (n := g - 2) (by omega)
    (by have := hd.2.1; omega) (by omega) hd.1.2
    (fun τ a c => by
      have := hfr (τ - 1) (by omega) (by omega)
      intro e'; exact this ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact e'⟩) hv
    (fun i a c => by rw [show t + 1 + i = t + i + 1 by omega]; exact hnob (t + i) (by omega) (by omega))
    (s := S) (x := X')
    (by rw [show t + 2 + (g - 2) = b + 1 by omega, ← hm]; exact hoS)
    (by rw [← hm] at hs ⊢; rw [← hs]; exact hne) hX' (by rw [← hm]; exact hXo)
  rw [← hpk] at hX'
  have hSσ : S = σ := twin_inj hI hX' htw
  have hmw : mv b = w := by
    rw [← owner_mover h (t := b + 1) (by omega) hoS, hSσ, hσ, hown s (by omega)]
  have hob : o (b + 1) = some (w, σ) := by rw [hoS, hmw, hSσ]
  refine ⟨by omega, hob, ?_⟩
  -- no earlier re-entry: the first one would be a bounce inside `(t, b)`
  intro t' h1 h2 e
  rw [hob] at e
  have hex : ∃ j, t < j ∧ j < b + 1 ∧ o j = some (w, σ) := ⟨t', h1, h2, e⟩
  set j := Nat.find hex with hjd
  obtain ⟨hj1, hj2, hj3⟩ : t < j ∧ j < b + 1 ∧ o j = some (w, σ) := Nat.find_spec hex
  have hjmin : ∀ t'', t < t'' → t'' < j → o t'' ≠ some (w, σ) := fun t'' a c e' =>
    Nat.find_min hex c ⟨a, by omega, e'⟩
  obtain ⟨hj2', hbj⟩ := drop_rearm hI h hret hseq hown mv hmv hinj hd (τ := j) hj1 (by omega)
    hj3 hjmin
  exact hnob (j - 1) (by omega) (by omega) (by rw [show j - 1 + 1 = j by omega]; exact hbj.symm)

/-- **A self re-arm ends the run.**  If the next bounce `b` after a drop `t` (`g = gap t ≥ 3`)
falls inside the re-execution (`b < t + g`, so it is the drop's own re-arm, `post_drop_chain`)
and its mirror runs bounce-free, then the run stops right after the un-execution:
`L ≤ 2b - t + 1`.  After the un-execution (`unexec_rearm`) the drop bouncer `x` must bounce
(`unexec_rearm_bounce`), and by `mirror_pickup` it would have to pick up the hole the re-arm's
first move released — but that hole heads the previous bouncer `v` (it is the hole `v` would have
taken at its transit), not `x`. -/
theorem chain_halt (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg3 : 3 ≤ gap (Bnc L mv) t) (htb : t < b)
    (hbb : Bnc L mv b) (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hbg : b < t + gap (Bnc L mv) t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i)) :
    L ≤ 2 * b - t + 1 := by
  by_contra hLc
  push Not at hLc
  obtain ⟨hb1, hR⟩ := post_drop_chain hI hS h hret hseq hown mv hmv hnf hinj hd hg3 htb hbb hnob
    hbg (by omega)
  have hxb := unexec_rearm_bounce hI hS h hret hseq hown mv hmv hnf hinj hd (by omega) htb hbb hR
    hnob hfwd hLc
  obtain ⟨hmx, -, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd htb hbb hnob hfwd (by omega)
  obtain ⟨hvb, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  obtain ⟨-, -, hs3⟩ := hM (b - t - 1) le_rfl
  rw [show b + 1 + (b - t - 1) = 2 * b - t by omega, show b - (b - t - 1) = t + 1 by omega,
    hd.1.2] at hs3
  obtain ⟨hidle, hD⟩ := drop_mirror hI h hret hseq hown mv hmv hinj hd
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  have hg := hd.2.1
  have hlt0 := hd.2.2
  have hgl0 := gap_le (bnc := Bnc L mv) (t - gap (Bnc L mv) t)
  have hb₀ : Bnc L mv (t - gap (Bnc L mv) t) := gap_bnc hg
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set v := mv t₀ with hvd
  set x := mv t with hx
  -- the re-execution up to `b`
  obtain ⟨-, hT⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := t) (n := g - 2)
    (by omega) (by omega) hd.1.2
    (fun τ a c e => hfr τ (by omega) c ⟨by omega, e⟩)
    (fun i a c => by rw [show t + 1 + i = t + i + 1 by omega]; exact hnob (t + i) (by omega) (by omega))
  obtain ⟨hTm, -, hTs⟩ := hT (g - 2) le_rfl
  rw [show t + 1 + (g - 2) = b by omega, show t - (g - 2) = t₀ + 2 by omega] at hTm hTs
  obtain ⟨hDm, hDc, -⟩ := hD 1 (by omega)
  rw [show t₀ + 1 + 1 = t₀ + 2 by omega] at hDm
  rw [show t₀ + 2 + 1 = t₀ + 3 by omega] at hDc
  set u := mv (t₀ - 1) with hu
  have huv : u ≠ v := hidle (t₀ - 1) (by omega) (by omega)
  have hxv : x ≠ v := by
    have := (drop_hole hI h hret hseq hown mv hmv hinj hd).2.1
    rw [← hx] at this
    rw [this]; exact hidle _ (by omega) (by omega)
  -- the state `u` left at `b` is the one it left at `t₀ - 1`; `v` took its twin at `t₀`
  have hub : conf b (mv b) = conf (t₀ - 1) u := by
    rw [hTm, hTs, hDm, show t₀ + 2 + 1 = t₀ + 3 by omega, hDc, Function.update_of_ne huv]
  have hcv := cont_of_ne hI h hret hseq mv hmv (t := t₀ - 1) (by omega) (by
    rw [show t₀ - 1 + 1 = t₀ by omega]; exact fun e => huv e.symm)
  rw [show t₀ - 1 + 2 = t₀ + 1 by omega, show t₀ - 1 + 1 = t₀ by omega] at hcv
  -- `x` bounces at `2b - t + 1`; it would pick up the hole `u` released at `b`
  obtain ⟨S₀, hoS₀⟩ := hmv (2 * b - t) (by omega)
  obtain ⟨S, hoS⟩ := hmv (2 * b - t + 1) hLc
  rw [hmx] at hoS₀
  rw [hxb] at hoS
  have hSc : conf (2 * b - t + 2) x = S := conf_succ_mover h (t := 2 * b - t + 1) hLc hoS
  obtain ⟨X', hX', hXo⟩ := twin_of_nf hnf (t := 2 * b - t + 2) (by omega) x
  rw [hSc] at hX' hXo
  rw [owner_mover h (t := 2 * b - t + 1) hLc hoS] at hXo
  have hne := (no_double_return h hret (by omega) hoS₀ hoS).1
  have hpk := mirror_pickup hI h hret hseq hown mv hmv (t := b) (n := b - t - 1) (by omega)
    (by omega) (by omega) hbb.2
    (fun τ a c => by
      have := hnob (τ - 1) (by omega) (by omega)
      rwa [show τ - 1 + 1 = τ by omega] at this) hvb hfwd
    (s := S) (x := X')
    (by rw [show b + 2 + (b - t - 1) = 2 * b - t + 1 by omega,
          show b - (b - t - 1) = t + 1 by omega, hd.1.2]; exact hoS)
    (by rw [show b - (b - t - 1) = t + 1 by omega, hd.1.2, ← hs3]; exact hne)
    hX' (by rw [show b - (b - t - 1) = t + 1 by omega, hd.1.2]; exact hXo)
  rw [← hpk, hub] at hX'
  have hSA := twin_inj hI hX' (hI _ _ hcv)
  have e1 := owner_mover h (t := 2 * b - t + 1) hLc hoS
  rw [hSA, hown (t₀ + 1) (by omega)] at e1
  exact hxv e1.symm

/-- **An unshielded re-arm ends the run (single locks).**  Let the next bounce `b ≥ t + 2` after a
drop `t` (`g = gap t ≥ 2`) be the drop's re-arming pull-in (`Rearms t (b + 1)`, i.e. *no bounce
shields the drop*), and let its mirror run bounce-free.  Then `L ≤ 2b - t + 1`: after the
un-execution the drop bouncer `x` must bounce (`unexec_rearm_bounce`); by `mirror_pickup` it would
pick up the hole the stick router `w` released at `b`, so `w`'s state at `b` would be twinned with a
state of `x` — by single locks that is the stick state itself, which `w` only re-enters at
`b + 1`.  Hence in a run that goes on, **every re-arm is shielded**: some bounce lies strictly
between the drop and its re-arm, or the re-arm's mirror is interrupted. -/
theorem rearm_halt (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t) (htb : t + 2 ≤ b)
    (hbb : Bnc L mv b) (hR : Rearms o conf L mv t (b + 1))
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i)) :
    L ≤ 2 * b - t + 1 := by
  by_contra hLc
  push Not at hLc
  have hxb := unexec_rearm_bounce hI hS h hret hseq hown mv hmv hnf hinj hd hg2 (by omega) hbb hR
    hnob hfwd hLc
  obtain ⟨hmx, -, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd (by omega) hbb hnob hfwd
    (by omega)
  obtain ⟨hvb, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  obtain ⟨-, -, hs3⟩ := hM (b - t - 1) le_rfl
  rw [show b + 1 + (b - t - 1) = 2 * b - t by omega, show b - (b - t - 1) = t + 1 by omega,
    hd.1.2] at hs3
  obtain ⟨-, -, -, htw⟩ := drop_hole hI h hret hseq hown mv hmv hinj hd
  have hadv := drop_stick_adv hI hS h hret hseq hown mv hmv hnf hinj hd (by omega)
  set x := mv t with hx
  set s := t - gap (Bnc L mv) t - gap (Bnc L mv) t with hsd
  set w := mv s with hw
  set σ := conf s w with hσ
  have hmb : mv b = w := by
    obtain ⟨y, hy⟩ := hmv (b + 1) (by omega)
    rw [hR.2.1] at hy
    rw [← hbb.2]; exact (Prod.mk.inj (Option.some.inj hy)).1.symm
  obtain ⟨S₀, hoS₀⟩ := hmv (2 * b - t) (by omega)
  obtain ⟨S, hoS⟩ := hmv (2 * b - t + 1) hLc
  rw [hmx] at hoS₀
  rw [hxb] at hoS
  have hSc : conf (2 * b - t + 2) x = S := conf_succ_mover h (t := 2 * b - t + 1) hLc hoS
  obtain ⟨X', hX', hXo⟩ := twin_of_nf hnf (t := 2 * b - t + 2) (by omega) x
  rw [hSc] at hX' hXo
  have hSx : I.owner S = x := owner_mover h (t := 2 * b - t + 1) hLc hoS
  rw [hSx] at hXo
  have hne := (no_double_return h hret (by omega) hoS₀ hoS).1
  have hpk := mirror_pickup hI h hret hseq hown mv hmv (t := b) (n := b - t - 1) (by omega)
    (by omega) (by omega) hbb.2
    (fun τ a c => by
      have := hnob (τ - 1) (by omega) (by omega)
      rwa [show τ - 1 + 1 = τ by omega] at this) hvb hfwd
    (s := S) (x := X')
    (by rw [show b + 2 + (b - t - 1) = 2 * b - t + 1 by omega,
          show b - (b - t - 1) = t + 1 by omega, hd.1.2]; exact hoS)
    (by rw [show b - (b - t - 1) = t + 1 by omega, hd.1.2, ← hs3]; exact hne)
    hX' (by rw [show b - (b - t - 1) = t + 1 by omega, hd.1.2]; exact hXo)
  rw [← hpk, hmb] at hX'
  -- single locks: `w`'s state at `b` is twinned into `x`, like the stick state
  have hwσ : conf b w = σ := hS _ _ _ _ (hI _ _ hX') (hI _ _ htw)
    (by rw [hown b (by omega), hown s (by omega)])
    (by rw [hSx, hown t (by omega)])
  obtain ⟨e, h1, h2, h3, -⟩ := last_entry h (j := w) (s := σ) (a := t + 1)
    (by rw [hadv.1]; exact hadv.2) b (by omega) (by omega) hwσ
  exact hR.2.2 e (by omega) (by omega) (by rw [h3, hR.2.1])

/-- **One-way moves cut the next mirror.**  If the epoch before a bounce `b` contains a one-way
move at `s*` (`b - gap b < s* < b`; the mover's arc has no reverse), then the mirror of `b` cannot
reach it: some bounce occurs within the next `b - s*` steps, so the next bounce is a **drop** (its
gap is `≤ b - s* < gap b`) — or the run ends first. -/
theorem oneway_cut (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {b s' : ℕ} (hbb : Bnc L mv b) (hs1 : b - gap (Bnc L mv) b < s') (hs2 : s' < b)
    (hone : ¬ I.edge (conf (s' + 1) (mv s')) (conf s' (mv s'))) (hL : 2 * b - s' + 1 < L) :
    ∃ i, 1 ≤ i ∧ i ≤ b - s' ∧ mv (b + 1 + i) = mv (b + i) := by
  by_contra hno
  push Not at hno
  have hfr := gap_free (bnc := Bnc L mv) (t := b)
  obtain ⟨hv, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - s') (by omega)
    (by omega) hbb.2 (fun τ a c e => hfr τ (by omega) c ⟨by omega, e⟩) hno
  obtain ⟨hm, hc, hs⟩ := hM (b - s') le_rfl
  rw [show b - (b - s') = s' by omega] at hm hc hs
  have hne : mv s' ≠ mv b := hv s' (by omega) hs2
  obtain ⟨y, hoy⟩ := hmv (b + 1 + (b - s')) (by omega)
  have hst := h (b + 1 + (b - s')) (by omega)
  rw [hoy] at hst
  have hy : conf (b + 1 + (b - s') + 1) (mv (b + 1 + (b - s'))) = y :=
    conf_succ_mover h (by omega) hoy
  rw [show b + 1 + (b - s') + 1 = b + 2 + (b - s') by omega, hc, hm,
    Function.update_of_ne hne] at hy
  apply hone
  have := hst.1.1
  rw [← hy, hm, hs] at this
  exact this

/-- **The return through `v` is a one-way door.**  In the situation of `breakout_return`, the
move of `v` at `2b - t + 1` (from its bounce target `Z` back to its pre-bounce state `X`) is
one-way: `D_v` has no arc `X → Z` (`bounce_gap` at `v`'s bounce).  Hence (`oneway_cut`) the
mirror of the next epoch cannot pass back through `v`: **after a breakout return the next-but-one
bounce is a drop** (or the run ends), and the drop's loop is sealed behind two parked holes (the
stick hole at `w` and the handle at `v`). -/
theorem breakout_door (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (htb : t + gap (Bnc L mv) t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t + 1 < L) (hcont : mv (2 * b - t + 1) ≠ mv (2 * b - t)) :
    ¬ I.edge (conf (2 * b - t + 1 + 1) (mv (2 * b - t + 1)))
      (conf (2 * b - t + 1) (mv (2 * b - t + 1))) := by
  obtain ⟨hy, hc2⟩ := breakout_return hI hS h hret hseq hown mv hmv hnf hinj hd hg2 htb hbb hnob
    hfwd hL hcont
  obtain ⟨-, hc, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd (by omega) hbb hnob hfwd
    (by omega)
  obtain ⟨hvb, -⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  obtain ⟨htg, -, -⟩ := post_drop hI hS h hret hseq hown mv hmv hnf hinj hd hg2
    (fun τ a c => hnob τ a (by omega)) (by omega)
  obtain ⟨hidle, -⟩ := drop_mirror hI h hret hseq hown mv hmv hinj hd
  have hg := hd.2.1
  have hlt0 := hd.2.2
  have hgl0 := gap_le (bnc := Bnc L mv) (t - gap (Bnc L mv) t)
  have hb₀ : Bnc L mv (t - gap (Bnc L mv) t) := gap_bnc hg
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set v := mv t₀ with hvd
  have huv : mv b ≠ v := fun e => hvb (t + g) (by omega) (by omega) (htg.trans e.symm)
  rw [hy, show 2 * b - t + 1 + 1 = 2 * b - t + 2 by omega, hc2, Function.update_of_ne huv.symm,
    hc, Function.update_of_ne huv.symm, Function.update_self]
  have hvX : conf (t₀ - g + 1) v = conf t₀ v := by
    have := conf_const_mv h mv hmv (z := v) (a := t₀ - g + 1) (b := t₀) (by omega)
      (le_trans (Nat.sub_le t g) (by omega)) (fun τ a c => hidle τ a c)
    exact this.symm
  rw [hvX]
  obtain ⟨A, hoA⟩ := hmv t₀ (by omega)
  obtain ⟨Z, hoZ⟩ := hmv (t₀ + 1) (by omega)
  rw [hb₀.2] at hoZ
  have hZ : conf (t₀ + 2) v = Z := conf_succ_mover h (t := t₀ + 1) (by omega) hoZ
  rw [hZ]
  have hfreeA : ¬ FreeSt I A := by
    have := hnf (t₀ + 1) (by omega) v
    rwa [conf_succ_mover h (t := t₀) (by omega) hoA] at this
  exact bounce_gap h hret (t := t₀) (by omega) (hseq t₀ (by omega)) hoA hoZ
    (no_double_return h hret (by omega) hoA hoZ).2 hfreeA

/-- **No drop right after a drop, except the self re-arm.**  If the next bounce `b` after a drop
`t` (`gap t ≥ 3`, `b + 2 < L`) is itself a drop, then it is `t`'s own re-arming pull-in at
`t + gap t - 1` (`post_drop_chain`).  So in every "drop economy" each drop is followed by a
breakout (or its self re-arm, which ends the run by `chain_halt` when its mirror is bounce-free). -/
theorem drop_next_bounce (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg3 : 3 ≤ gap (Bnc L mv) t) (htb : t < b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ) (hdb : IsDrop L mv b) (hL : b + 2 < L) :
    b + 1 = t + gap (Bnc L mv) t ∧ Rearms o conf L mv t (b + 1) := by
  have hgb : gap (Bnc L mv) b = b - t := gap_eq_of hd.1 htb (fun τ a c hb' => hnob τ a c hb'.2)
  have hlt := hdb.2.2
  rw [hgb, show b - (b - t) = t by omega] at hlt
  exact post_drop_chain hI hS h hret hseq hown mv hmv hnf hinj hd hg3 htb hdb.1 hnob (by omega) hL

/-- **A relay re-releases the stick hole it pulled in.**  Let the bounce `t₀ = t - gap t` before a
drop `t` be the re-arming pull-in of an earlier drop `X` (`Rearms X (t₀ + 1)`: the pull-in router
`v = mv t₀` is `X`'s stick router and its handle is `X`'s stick state `σ_X`), and let `t`'s
re-execution run bounce-free.  Then at the transit `t + g` the router `v` leaves `σ_X` again
(`conf (t + g) v = σ_X`, `mv (t + g) = v`): the re-arm of `X` lasts only until the relay's output,
which is `X`'s stick hole released towards `X`'s loop entry (HD-11's domino relay). -/
theorem relay_release (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {X t : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (hR : Rearms o conf L mv X (t - gap (Bnc L mv) t + 1))
    (hnob : ∀ τ, t < τ → τ < t + gap (Bnc L mv) t → mv (τ + 1) ≠ mv τ)
    (hL : t + gap (Bnc L mv) t + 1 < L) :
    mv (t + gap (Bnc L mv) t) = mv (X - gap (Bnc L mv) X - gap (Bnc L mv) X) ∧
      conf (t + gap (Bnc L mv) t) (mv (X - gap (Bnc L mv) X - gap (Bnc L mv) X)) =
        conf (X - gap (Bnc L mv) X - gap (Bnc L mv) X)
          (mv (X - gap (Bnc L mv) X - gap (Bnc L mv) X)) := by
  obtain ⟨htg, -, -⟩ := post_drop hI hS h hret hseq hown mv hmv hnf hinj hd hg2 hnob hL
  have hg := hd.2.1
  have hb₀ : Bnc L mv (t - gap (Bnc L mv) t) := gap_bnc hg
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  obtain ⟨-, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := t) (n := gap (Bnc L mv) t - 1)
    (by omega) (by omega) hd.1.2
    (fun τ a c e => hfr τ (by omega) c ⟨by omega, e⟩)
    (fun i a c => by
      rw [show t + 1 + i = t + i + 1 by omega]; exact hnob (t + i) (by omega) (by omega))
  obtain ⟨-, -, hs⟩ := hM (gap (Bnc L mv) t - 1) le_rfl
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  rw [show t + 1 + (g - 1) = t + g by omega, show t - (g - 1) = t₀ + 1 by omega, hb₀.2,
    show t₀ + 1 + 1 = t₀ + 1 + 1 by rfl] at hs
  have hvw : mv t₀ = mv (X - gap (Bnc L mv) X - gap (Bnc L mv) X) := by
    obtain ⟨y, hy⟩ := hmv (t₀ + 1) (by omega)
    rw [hR.2.1] at hy
    rw [← hb₀.2]; exact (Prod.mk.inj (Option.some.inj hy)).1.symm
  refine ⟨htg.trans hvw, ?_⟩
  have hc1 := conf_succ_mover h (t := t₀ + 1) (by omega) hR.2.1
  rw [hvw] at hs
  rw [hs]; exact hc1

end Breakout

/-! ### End-to-end, conditional on the drop count -/

section Dist

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The polynomial bound for `W₀` drops: `((W₀ + 2)(2k + 2) M + 1) M`, `M = (k + 1) k²`. -/
def dropP (k W₀ : ℕ) : ℕ := ((W₀ + 2) * ((2 * k + 2) * zpM k) + 1) * zpM k

open Classical in
/-- **End-to-end for arbitrary digraphs, given a drop bound.**  Along a zero-player trajectory
(single locks, owners, no free states, return property), if every injective prefix has at most
`W₀` drops, then every configuration `conf j` of the trajectory is reachable from `conf 0` in
`≤ dropP k W₀` moves, and every cheapest run to it is that short.  (`scc_zp_dist` is the case
`W₀ = m + 1`; by `drop_card_rearm`, `W₀ ≤ m + 1 + #pull-ins`, so a polynomial bound on re-arming
pull-ins in injective prefixes closes the zero-player case.) -/
theorem zp_dist_of_drops (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L) (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) (W₀ : ℕ)
    (hW : ∀ L', L' ≤ L → (∀ a b, a < b → b ≤ L' → conf a ≠ conf b) →
      ((Finset.range (L' - 1)).filter (IsDrop L' mv)).card ≤ W₀)
    {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ dropP k W₀ ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ dropP k W₀ := by
  have hreach := reach_of_inj_bound h hseq mv hmv (dropP k W₀) fun L' hL' hinj => by
    have hl := zp_length_inj (L := L') hI hS (isRun_mono h hL') (retProp_mono hret hL')
      (fun t ht => hseq t (by omega)) (fun t ht => hown t (by omega)) mv
      (fun t ht => hmv t (by omega)) (fun t ht => hnf t (by omega)) hinj
    have hw := hW L' hL' hinj
    refine hl.trans ?_
    unfold dropP
    apply Nat.mul_le_mul_right
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    omega
  have hex : ∃ N, N ≤ dropP k W₀ ∧ Reach I (conf 0) (conf j) N := by
    by_cases hjP : j ≤ dropP k W₀
    · exact ⟨j, hjP, reach_prefix h mv hmv hj⟩
    · obtain ⟨j', hj', e⟩ := hreach j hj
      exact ⟨j', hj', by rw [e]; exact reach_prefix h mv hmv (by omega)⟩
  refine ⟨hex, ?_⟩
  intro conf' o' L' hs h0 hL
  obtain ⟨N, hN, hr⟩ := hex
  exact (hs.2 N (by rw [h0, hL]; exact hr)).trans hN

end Dist

end ZeroPlayer
end MX
