import StripsOneOne.MXZeroPlayer
import StripsOneOne.MXFreeze
import StripsOneOne.MXLadderProbe

/-!
# Bounces of zero-player hole systems: the mirror (§47, upper-bound path, round 3)

Continues `MXZeroPlayer.lean`.  A zero-player single-lock run is a sequence of epochs (one hole
travelling) separated by bounces, and its length is `≤ (B + 1)(k + 1)k²` (`zp_length`,
`epoch_bound`).  This file shows what happens right after a bounce and reduces the bounce count
to the *breakouts* of the travelling hole from its own mirror image.

**Formal results** (namespace `MX.ZeroPlayer`).
* **`mirror`**: after a bounce of `v` at `t`, as long as no further bounce occurs, the run is the
  mirror image of the epoch before it: `mv (t + 1 + i) = mv (t - i)` and
  `conf (t + 2 + i) = conf (t - i)[v ↦ conf (t + 2) v]` (the hole undoes the epoch move by move;
  `v`'s new pointer is the only difference).  `cont_of_ne`, `conf_step` are helpers.
* **`mirror_pickup`**: a bounce during or at the end of a mirror (the mirror mover bouncing from
  the state it had in the forward pass) picks up exactly the hole parked by the bounce that
  started the mirror, at its head.  `mirror_interrupt` is the weaker partner-location form.
* **`pickup_not_full`** (single locks): a mirror pick-up is never followed by a pick-up at the end
  of a *complete* second mirror.  Hence in a chain of consecutive mirror bounces the epoch length
  drops strictly after the first bounce: such chains have at most `(epoch length) + O(k)` bounces.
* **`bounce_irrev`** (the first move of a bounce is not undone before the twin's owner re-enters;
  mirrors stop at the activation of the epoch) and **`return_triangle`** (passing back through a
  reflection router that has not moved since its bounce `q → a → z` needs the arc `z → q`, a
  directed triangle without chord `q → z` in its digraph).
* **`zp_repeat`** (with `refConf_of_run`, `localDet_of_seq`, `reach_cut`, `nMoves_all`): in a
  zero-player run of moves, once a configuration repeats nothing new ever appears.  With
  `det_exact`: cheapest distances to configurations of a zero-player trajectory are first
  occurrences inside the injective prefix; the trace is a chain (`seq_step`), so order-ideal
  (visibility) pruning is vacuous in zero-player mode.
* **`jump_commute`, `switch_length`** (general runs): a non-continuation step of another token
  commutes with its predecessor; every run of moves has `≤ (S + 1) · M` moves, `S` the number of
  non-continuation steps (bounces and jumps), `M` the continuation-window bound.

**Paper consequence (ro/sec47/paths.md, UB-8/UB-9).**  Call a bounce *M* if it happens inside
the valid mirror of the previous epoch, *F* (after a breakout) otherwise.  M-chains are short
(`mirror_pickup`, `pickup_not_full`), so `B ≤ (F + 1)(ℓ + k + 1)` with `ℓ ≤ (k + 1)k²` the epoch
bound.  Every breakout is a *lineage pass*: the hole leaves the mirror by entering the far end of
a consumed slow hole (`bounce_irrev`), through a reflection router, which needs a directed
triangle if the router has not moved since (`return_triangle`).  **Open**: bound the number of
breakouts (lineage passes) polynomially.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

section Mirror

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- In a zero-player run with the return property, a step that is not a bounce is a
continuation: the new mover enters the twin of the state the previous mover left. -/
lemma cont_of_ne (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {t : ℕ} (htL : t + 1 < L)
    (hne : mv (t + 1) ≠ mv t) : I.twin (conf (t + 2) (mv (t + 1))) = some (conf t (mv t)) := by
  obtain ⟨s₀, hot⟩ := hmv t (by omega)
  obtain ⟨s₁, hot'⟩ := hmv (t + 1) htL
  rcases seq_step hI h hret htL (hseq t htL) hot hot' with e | hc
  · exact absurd e hne
  · rw [show t + 2 = t + 1 + 1 by omega, conf_succ_mover h htL hot']; exact hc

/-- The configuration after a move: only the mover changes. -/
lemma conf_step (h : IsRun I conf o L) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {t : ℕ} (htL : t < L) :
    conf (t + 1) = Function.update (conf t) (mv t) (conf (t + 1) (mv t)) := by
  obtain ⟨s, hot⟩ := hmv t htL
  have hs := h t htL
  rw [hot] at hs
  rw [hs.2, Function.update_self]

/-- **Mirror theorem.**  Let `v` bounce at time `t` (`mv (t + 1) = mv t = v`), let the `n` moves
before it be continuations (`t - n` is at or after the start of the epoch) in which `v` does
not move, and let the `n` moves after the bounce be no bounces.  Then the run after the bounce
is the mirror image of the run before it: the move at `t + 1 + i` is made by the mover of time
`t - i`, and the configuration at `t + 2 + i` is the configuration at `t - i` with only `v`
changed (to where it bounced).  So after a bounce the travelling hole undoes the epoch move by
move, the bouncing router `v` being the only difference. -/
theorem mirror (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hnt : n ≤ t) (htL : t + 1 + n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i)) :
    ∀ i, i ≤ n → mv (t + 1 + i) = mv (t - i) ∧
      conf (t + 2 + i) = Function.update (conf (t - i)) (mv t) (conf (t + 2) (mv t)) ∧
      conf (t + 1 + i) (mv (t - i)) = conf (t - i + 1) (mv (t - i)) := by
  set v := mv t with hvdef
  set Y := conf (t + 2) v with hY
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simpa using hb, ?_, by simp⟩
    simp only [Nat.sub_zero, Nat.add_zero]
    funext w
    by_cases hw : w = v
    · subst hw; simp [hY]
    · rw [Function.update_of_ne hw]
      have h1 : conf (t + 1) w = conf t w := conf_succ_other h (by omega) (fun s e => hw (by
        obtain ⟨s', hs'⟩ := hmv t (by omega)
        rw [hs'] at e; exact ((Prod.mk.inj (Option.some.inj e)).1).symm))
      have h2 : conf (t + 1 + 1) w = conf (t + 1) w := conf_succ_other h (by omega) (fun s e => hw (by
        obtain ⟨s', hs'⟩ := hmv (t + 1) (by omega)
        rw [hs'] at e
        rw [← hb]; exact ((Prod.mk.inj (Option.some.inj e)).1).symm))
      rw [show t + 2 = t + 1 + 1 by omega, h2, h1]
  | succ i ih =>
    intro hi
    obtain ⟨ihm, ihc, ihs⟩ := ih (by omega)
    set w := mv (t - i) with hw
    set w' := mv (t - (i + 1)) with hw'
    have hw'v : w' ≠ v := hv (t - (i + 1)) (by omega) (by omega)
    -- the continuation at `t + 2 + i`
    have hne : mv (t + 1 + i + 1) ≠ mv (t + 1 + i) := by
      have := hfwd (i + 1) (by omega) hi
      rwa [show t + 1 + (i + 1) = t + 1 + i + 1 by omega,
        show t + (i + 1) = t + 1 + i by omega] at this
    have hc1 := cont_of_ne hI h hret hseq mv hmv (t := t + 1 + i) (by omega) hne
    rw [ihm, ihs] at hc1
    -- the continuation at `t - i` (inside the epoch)
    have hne' : mv (t - (i + 1) + 1) ≠ mv (t - (i + 1)) := by
      have := hback (t - i) (by omega) (by omega)
      rwa [show t - i - 1 = t - (i + 1) by omega, show t - i = t - (i + 1) + 1 by omega] at this
    have hc2 := cont_of_ne hI h hret hseq mv hmv (t := t - (i + 1)) (by omega) hne'
    rw [show t - (i + 1) + 1 = t - i by omega, show t - (i + 1) + 2 = t - i + 1 by omega] at hc2
    -- so the mirror move enters the state `w'` had at `t - (i + 1)`
    have hB : conf (t + 1 + i + 2) (mv (t + 1 + i + 1)) = conf (t - (i + 1)) w' := by
      have e := hI _ _ hc1
      rw [hc2] at e
      exact (Option.some.inj e).symm
    have hmover : mv (t + 1 + i + 1) = w' := by
      have e1 := hown (t + 1 + i + 2) (by omega) (mv (t + 1 + i + 1))
      rw [hB, hown (t - (i + 1)) (by omega)] at e1
      exact e1.symm
    refine ⟨by rw [show t + 1 + (i + 1) = t + 1 + i + 1 by omega]; exact hmover, ?_, ?_⟩
    · have hst := conf_step h mv hmv (t := t + 1 + i + 1) (by omega)
      rw [show t + 1 + i + 1 + 1 = t + 1 + i + 2 by omega, hB, hmover,
        show t + 1 + i + 1 = t + 2 + i by omega, ihc] at hst
      rw [show t + 2 + (i + 1) = t + 1 + i + 2 by omega, hst]
      have hst' := conf_step h mv hmv (t := t - (i + 1)) (by omega)
      rw [show t - (i + 1) + 1 = t - i by omega] at hst'
      funext x
      by_cases hxv : x = v
      · subst hxv
        rw [Function.update_of_ne (Ne.symm hw'v), Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hxv]
        by_cases hxw : x = w'
        · subst hxw; rw [Function.update_self]
        · rw [Function.update_of_ne hxw, Function.update_of_ne hxv, hst',
            Function.update_of_ne hxw]
    · rw [show t + 1 + (i + 1) = t + 2 + i by omega, ihc, Function.update_of_ne hw'v,
        show t - (i + 1) + 1 = t - i by omega]

/-- **Interrupting a mirror needs a partner on the mirrored segment.**  In the situation of
`mirror` (mirror run for `n ≥ 1` steps), suppose the move at `t + 2 + n` is a bounce: the mirror
mover `w = mv (t - n)` moves again, into a non-free state `s` (twinned with `x`) different from
the state it entered at `t - n`.  Then the owner of `x` (the far end of the parked hole `w`
consumes) is one of the movers `mv (t - j)`, `j ≤ n`: the bouncing router `v` or a router of the
segment just mirrored.  So a mirror runs to the start of the epoch unless a parked hole between
two routers of the mirrored segment (or heading from `v`) is picked up. -/
theorem mirror_interrupt (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hn1 : 1 ≤ n) (hnt : n ≤ t) (htL : t + 2 + n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i))
    {s x : Fin m} (hot : o (t + 2 + n) = some (mv (t - n), s))
    (hsa : s ≠ conf (t - n + 1) (mv (t - n))) (htw : I.twin s = some x)
    (hxw : I.owner x ≠ mv (t - n)) :
    ∃ j, j ≤ n ∧ I.owner x = mv (t - j) := by
  obtain ⟨hm, hc, -⟩ := mirror hI h hret hseq hown mv hmv hnt (by omega) hb hback hv hfwd n le_rfl
  have hwv : mv (t - n) ≠ mv t := hv (t - n) le_rfl (by omega)
  obtain ⟨a, hoa⟩ := hmv (t - n) (by omega)
  have ha : conf (t - n + 1) (mv (t - n)) = a := conf_succ_mover h (by omega) hoa
  have hsame : conf (t + 1 + n + 1) (mv (t - n)) = conf (t - n) (mv (t - n)) := by
    rw [show t + 1 + n + 1 = t + 2 + n by omega, hc, Function.update_of_ne hwv]
  obtain ⟨τ, h1, h2, s', hτ⟩ := fresh_partner hI h hret (t := t - n) (t' := t + 1 + n)
    (by omega) (by omega) (hseq (t - n) (by omega)) (hown (t - n) (by omega)) hoa hsame
    (by rw [show t + 1 + n + 1 = t + 2 + n by omega]; exact hot) (by rw [← ha]; exact hsa)
    htw hxw
  obtain ⟨s'', hτ'⟩ := hmv τ (by omega)
  have hmτ : I.owner x = mv τ := by
    rw [hτ'] at hτ; exact ((Prod.mk.inj (Option.some.inj hτ)).1).symm
  rcases Nat.lt_or_ge t τ with hlt | hge
  · obtain ⟨hm', -, -⟩ := mirror hI h hret hseq hown mv hmv (n := τ - t - 1) (by omega)
      (by omega) hb (fun τ' a b => hback τ' (by omega) b) (fun τ' a b => hv τ' (by omega) b)
      (fun i a b => hfwd i a (by omega)) (τ - t - 1) le_rfl
    refine ⟨τ - t - 1, by omega, ?_⟩
    rw [hmτ, ← hm', show t + 1 + (τ - t - 1) = τ by omega]
  · exact ⟨t - τ, by omega, by rw [hmτ, show t - (t - τ) = τ by omega]⟩

lemma twin_inj (hI : I.SymmTwin) {y s x : Fin m} (h1 : I.twin y = some s)
    (h2 : I.twin s = some x) : y = x := by
  have := hI _ _ h1
  rw [h2] at this
  exact (Option.some.inj this).symm

/-- The last departure of `z` from `x` before `b`. -/
lemma last_departure {z : Fin k} {x : Fin m} {a : ℕ} (ha : conf a z = x) :
    ∀ b, a ≤ b → conf b z ≠ x → ∃ d, a ≤ d ∧ d < b ∧ conf d z = x ∧
      ∀ τ, d < τ → τ ≤ b → conf τ z ≠ x := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro hne; exact absurd ha hne
  | succ b hab ih =>
    intro hne
    by_cases hb : conf b z = x
    · exact ⟨b, hab, by omega, hb, fun τ h1 h2 => by rw [show τ = b + 1 by omega]; exact hne⟩
    · obtain ⟨d, h1, h2, h3, h4⟩ := ih hb
      refine ⟨d, h1, by omega, h3, fun τ hτ1 hτ2 => ?_⟩
      rcases Nat.lt_or_ge τ (b + 1) with hlt | hge
      · exact h4 τ hτ1 (by omega)
      · rw [show τ = b + 1 by omega]; exact hne

/-- **Mirror pick-up.**  In the situation of `mirror` (bounce of `v = mv t` at `t`, mirror run
for `n ≥ 1` steps), suppose the mirror mover `p = mv (t - n)` bounces at `t + 2 + n`, into a
non-free state `s` (twinned with `x`) other than the one it entered at `t - n`.  Then `x` is the
state `v` left at its blocked move `t`: **the only parked hole that can be picked up during or at
the end of a mirror is the hole parked by the bounce that started it**, at its head (so `v`
pointed at `p` before the bounce).  Consecutive bounces separated only by mirror moves therefore
hop one and the same slow walker.

Proof: the move into `s` was already legal at `t - n` (same states, by the mirror), so it was a
back-move there; being taken at `t + 2 + n`, the owner `X` of `x` entered `x` in between and left
it again.  Its last departure is followed by a continuation (the window contains no other
bounce), i.e. by `p` entering `s` — after which the final move into `s` would be a back-move —
unless that departure is `v`'s blocked move at `t`. -/
theorem mirror_pickup (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hn1 : 1 ≤ n) (hnt : n ≤ t) (htL : t + 2 + n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i))
    {s x : Fin m} (hot : o (t + 2 + n) = some (mv (t - n), s))
    (hsa : s ≠ conf (t - n + 1) (mv (t - n))) (htw : I.twin s = some x)
    (hxw : I.owner x ≠ mv (t - n)) : conf t (mv t) = x := by
  set P := mv (t - n) with hP
  set V := mv t with hV
  set X := I.owner x with hX
  have hPV : P ≠ V := hv (t - n) le_rfl (by omega)
  obtain ⟨hmn, hcn, -⟩ := mirror hI h hret hseq hown mv hmv hnt (by omega) hb hback hv hfwd n le_rfl
  have hstepT := h (t + 2 + n) htL
  rw [hot] at hstepT
  have hXT : conf (t + 2 + n) X ≠ x := by
    intro e
    exact hstepT.1.2.2 X hxw (by rw [htw, e])
  by_contra hne
  have hVc : conf (t - n) V = conf t V :=
    (conf_const h (by omega) (by omega) (fun τ h1 h2 s' e => hv τ h1 h2 (by
      obtain ⟨s'', hs''⟩ := hmv τ (by omega)
      rw [hs''] at e; exact ((Prod.mk.inj (Option.some.inj e)).1)))).symm
  have hX0 : conf (t - n) X ≠ x := by
    by_cases hXV : X = V
    · rw [hXV, hVc]; exact hne
    · have := hXT; rwa [hcn, Function.update_of_ne hXV] at this
  have hPT : conf (t + 2 + n) P = conf (t - n) P := by rw [hcn, Function.update_of_ne hPV]
  have hcan0 : I.CanMove (conf (t - n)) P s := by
    refine ⟨by rw [← hPT]; exact hstepT.1.1, hstepT.1.2.1, ?_⟩
    intro j hj e
    rw [htw] at e
    have hjx : conf (t - n) j = x := (Option.some.inj e).symm
    have : X = j := by rw [hX, ← hjx, hown (t - n) (by omega)]
    rw [this] at hX0
    exact hX0 hjx
  obtain ⟨a₁, hoa⟩ := hmv (t - n) (by omega)
  have ha₁ : conf (t - n + 1) P = a₁ := conf_succ_mover h (by omega) hoa
  have hne0 : o (t - n) ≠ some (P, s) := by
    rw [hoa]; intro e
    exact hsa (by rw [ha₁]; exact ((Prod.mk.inj (Option.some.inj e)).2).symm)
  obtain ⟨a₀, ha₀, hca₀, hno₀⟩ := hseq (t - n) (by omega) P s hcan0 hne0
  -- some move in `[t - n, t + 2 + n)` entered `x`
  have hentry : ∃ τ, t - n ≤ τ ∧ τ < t + 2 + n ∧ conf (τ + 1) X = x := by
    by_contra hnoent
    push Not at hnoent
    refine back_move_false h hret (a := a₀) (t := t + 2 + n) (by omega) htL hca₀ hot ?_
    intro t' h1 h2 j y hy hty
    rcases Nat.lt_or_ge t' (t - n) with hlt | hge
    · exact hno₀ t' h1 hlt j y hy hty
    · have hyx : y = x := twin_inj hI hty htw
      subst hyx
      have hjX : j = X := by rw [hX, owner_mover h (by omega) hy]
      subst hjX
      exact hnoent t' hge h2 (conf_succ_mover h (by omega) hy)
  obtain ⟨τ, hτ1, hτ2, hτx⟩ := hentry
  obtain ⟨d, hd1, hd2, hdx, hdafter⟩ := last_departure hτx (t + 2 + n) (by omega) hXT
  have hmvd : mv d = X := by
    by_contra hmd
    have := conf_succ_other h (t := d) (by omega) (x := X) (fun s' e => hmd (by
      obtain ⟨s'', hs''⟩ := hmv d (by omega)
      rw [hs''] at e; exact ((Prod.mk.inj (Option.some.inj e)).1)))
    exact hdafter (d + 1) (by omega) (by omega) (by rw [this, hdx])
  rcases Nat.lt_or_ge (d + 1) (t + 2 + n) with hlt | hge
  · -- the departure is followed by a continuation, i.e. by `P` entering `s`
    have hnd : mv (d + 1) ≠ mv d := by
      rcases Nat.lt_or_ge d t with hdt | hdt
      · have := hback (d + 1) (by omega) (by omega)
        rwa [show d + 1 - 1 = d by omega] at this
      · rcases Nat.eq_or_lt_of_le hdt with e | hdt'
        · exfalso; subst e; exact hne (by rw [hV, hmvd]; exact hdx)
        · have := hfwd (d - t) (by omega) (by omega)
          rwa [show t + 1 + (d - t) = d + 1 by omega, show t + (d - t) = d by omega] at this
    have hc := cont_of_ne hI h hret hseq mv hmv (t := d) (by omega) hnd
    rw [hmvd, hdx] at hc
    have hs' : conf (d + 2) (mv (d + 1)) = s := by
      have e1 := hI _ _ hc
      have e2 := hI _ _ htw
      rw [e1] at e2
      exact Option.some.inj e2
    have hmP : mv (d + 1) = P := by
      have := hown (d + 2) (by omega) (mv (d + 1))
      rw [hs', hstepT.1.2.1] at this
      exact this.symm
    rw [hmP] at hs'
    refine back_move_false h hret (a := d + 2) (t := t + 2 + n) (by omega) htL hs' hot ?_
    intro t' h1 h2 j y hy hty
    have hyx : y = x := twin_inj hI hty htw
    subst hyx
    have hjX : j = X := by rw [hX, owner_mover h (by omega) hy]
    subst hjX
    exact hdafter (t' + 1) (by omega) (by omega) (conf_succ_mover h (by omega) hy)
  · -- the departure is the step just before the final bounce: a move of `P`
    have hd : d = t + 1 + n := by omega
    rw [hd, hmn] at hmvd
    exact hxw hmvd.symm

/-- **A pick-up is never followed by a full-mirror pick-up** (single locks).  Let `v = mv t`
bounce at `t`, and let the mirror mover `w = mv (t - i)` pick up the parked hole at `t + 1 + i`
(an `M`-bounce, `mirror_pickup`).  The new epoch `[t + 1, t + 1 + i]` is then mirrored after
`w`'s bounce; it cannot happen that this second mirror runs completely and ends with a pick-up
by `v` (the activation router of the new epoch).  Indeed, the first pick-up makes `w`'s bounce
target point at `v`, the second makes `w`'s pre-bounce state point at `v`; with single locks
these are the same state, and a bounce never returns to its starting state
(`no_double_return`).  Consequently, in a chain of consecutive mirror bounces the epoch
length drops strictly at every bounce after the first one (a full mirror keeps it, a partial
one shortens it), so such a chain has at most `(epoch length) + 1` bounces. -/
theorem pickup_not_full (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hnt : n ≤ t) (hL : t + 1 + i + 2 + i < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ j, 1 ≤ j → j ≤ i → mv (t + 1 + j) ≠ mv (t + j))
    {s₁ x₁ : Fin m} (hot₁ : o (t + 2 + i) = some (mv (t - i), s₁))
    (hsa₁ : s₁ ≠ conf (t - i + 1) (mv (t - i))) (htw₁ : I.twin s₁ = some x₁)
    (hxw₁ : I.owner x₁ ≠ mv (t - i))
    (hv₂ : ∀ τ, t + 1 ≤ τ → τ < t + 1 + i → mv τ ≠ mv (t + 1 + i))
    (hfwd₂ : ∀ j, 1 ≤ j → j ≤ i → mv (t + 1 + i + 1 + j) ≠ mv (t + 1 + i + j))
    {s₂ x₂ : Fin m} (hot₂ : o (t + 1 + i + 2 + i) = some (mv t, s₂))
    (hsa₂ : s₂ ≠ conf (t + 2) (mv t)) (htw₂ : I.twin s₂ = some x₂)
    (hxw₂ : I.owner x₂ ≠ mv t) : False := by
  have hp₁ := mirror_pickup hI h hret hseq hown mv hmv (t := t) (n := i) hi1 (by omega) (by omega)
    hb (fun τ a b => hback τ (by omega) b) (fun τ a b => hv τ (by omega) b) hfwd hot₁ hsa₁ htw₁
    hxw₁
  obtain ⟨hm, -, -⟩ := mirror hI h hret hseq hown mv hmv (t := t) (n := i) (by omega) (by omega)
    hb (fun τ a b => hback τ (by omega) b) (fun τ a b => hv τ (by omega) b) hfwd i le_rfl
  have hmv₁ : mv (t + 2 + i) = mv (t - i) := by
    obtain ⟨s', hs'⟩ := hmv (t + 2 + i) (by omega)
    rw [hot₁] at hs'
    exact ((Prod.mk.inj (Option.some.inj hs')).1).symm
  set w := mv (t - i) with hw
  have hb₂ : mv (t + 1 + i + 1) = mv (t + 1 + i) := by
    rw [hm, show t + 1 + i + 1 = t + 2 + i by omega, hmv₁]
  have hp₂ := mirror_pickup hI h hret hseq hown mv hmv (t := t + 1 + i) (n := i) hi1 (by omega)
    (by omega) hb₂
    (fun τ a b => by
      have := hfwd (τ - (t + 1)) (by omega) (by omega)
      rwa [show t + 1 + (τ - (t + 1)) = τ by omega, show t + (τ - (t + 1)) = τ - 1 by omega]
        at this)
    (fun τ a b => hv₂ τ (by omega) b) hfwd₂
    (by rw [show t + 1 + i - i = t + 1 by omega, hb]; exact hot₂)
    (by rw [show t + 1 + i - i + 1 = t + 2 by omega, show t + 1 + i - i = t + 1 by omega, hb];
        exact hsa₂)
    htw₂ (by rw [show t + 1 + i - i = t + 1 by omega, hb]; exact hxw₂)
  rw [hm] at hp₂
  -- `w`'s pre-bounce state `x₂` and its bounce target `s₁` both point at `v`
  have hown₁ : I.owner s₁ = w := owner_mover h (by omega) hot₁
  have hown₂ : I.owner x₂ = w := by rw [← hp₂, hown (t + 1 + i) (by omega)]
  have hv₁ : I.owner x₁ = mv t := by rw [← hp₁, hown t (by omega)]
  have hv₂' : I.owner s₂ = mv t := owner_mover h (by omega) hot₂
  have heq : x₂ = s₁ := hS x₂ s₁ s₂ x₁ (hI _ _ htw₂) htw₁ (by rw [hown₁, hown₂])
    (by rw [hv₁, hv₂'])
  obtain ⟨a, hoa⟩ := hmv (t + 1 + i) (by omega)
  rw [hm] at hoa
  have hot₁' : o (t + 1 + i + 1) = some (w, s₁) := by
    rw [show t + 1 + i + 1 = t + 2 + i by omega]; exact hot₁
  have := (no_double_return h hret (by omega) hoa hot₁').1
  rw [hp₂] at this
  exact this heq.symm

/-- **Bounces cannot be mirrored.**  After a bounce of `y` at `τ` (leaving `q = conf τ y`), `y`
does not re-enter `q` before the owner of the twin of `q` has entered it: the first move of a
bounce is irreversible (the released hole heads away from `y`).  This is why a mirror stops at
the activation of the epoch: it reverses the second move of the previous bounce, but not the
first one, and the travelling hole turns into the parked hole's past instead. -/
theorem bounce_irrev (h : IsRun I conf o L) (hret : RetProp I conf o L) {y : Fin k} {τ σ : ℕ}
    (hτσ : τ ≤ σ) (hσL : σ < L) (hot : o σ = some (y, conf τ y))
    (hno : ∀ t', τ ≤ t' → t' < σ → ∀ j x, o t' = some (j, x) → I.twin x ≠ some (conf τ y)) :
    False :=
  back_move_false h hret hτσ hσL rfl hot hno

/-- **Passing back through a reflection needs a directed triangle.**  If `y` bounced at `τ`
(`q → a → z`, `a` not free) and later moves from `z` straight back into `q`, then `D_y`
contains the directed triangle `q → a → z → q` without the chord `q → z`.  (When the travelling
hole follows a parked hole's trail backwards it must pass the reflection points of that trail
this way, unless the router moved in between.) -/
theorem return_triangle (h : IsRun I conf o L) (hret : RetProp I conf o L) {τ σ : ℕ}
    (hτσ : τ + 1 < σ) (hσL : σ < L) (hseq : SeqAt I conf o τ) {y : Fin k} {a z : Fin m}
    (hot : o τ = some (y, a)) (hot' : o (τ + 1) = some (y, z)) (hza : z ≠ a)
    (hfree : ¬ FreeSt I a) (hz : conf σ y = z) (hos : o σ = some (y, conf τ y)) :
    I.edge (conf τ y) a ∧ I.edge a z ∧ ¬ I.edge (conf τ y) z ∧ I.edge z (conf τ y) := by
  have h1 := h τ (by omega)
  rw [hot] at h1
  have h2 := h (τ + 1) (by omega)
  rw [hot'] at h2
  have h3 := h σ hσL
  rw [hos] at h3
  refine ⟨h1.1.1, ?_, bounce_gap h hret (by omega) hseq hot hot' hza hfree, ?_⟩
  · have := h2.1.1; rwa [conf_succ_mover h (by omega) hot] at this
  · have := h3.1.1; rwa [hz] at this

end Mirror

/-! ### Zero-player trajectories: nothing new after the first repeat -/

section Repeat

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A run whose steps are all moves `ref t` is the reference trajectory of `ref`. -/
lemma refConf_of_run (h : IsRun I conf o L) {ref : ℕ → Fin k × Fin m}
    (href : ∀ t, t < L → o t = some (ref t)) : ∀ t, t ≤ L → refConf (conf 0) ref t = conf t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hs := h t (by omega)
    rw [href t (by omega)] at hs
    rcases hr : ref t with ⟨i, s⟩
    rw [hr] at hs
    show Function.update (refConf (conf 0) ref t) (ref t).1 (ref t).2 = conf (t + 1)
    rw [ih (by omega), hs.2, hr]

/-- A zero-player run is locally deterministic along its own moves. -/
lemma localDet_of_seq (h : IsRun I conf o L) {ref : ℕ → Fin k × Fin m}
    (href : ∀ t, t < L → o t = some (ref t)) {j : ℕ} (hjL : j < L) (hseq : SeqAt I conf o j) :
    LocalDet I (conf 0) ref j := by
  intro i s hcan hne
  have hc := refConf_of_run h href
  rw [hc j (by omega)] at hcan
  have hne' : o j ≠ some (i, s) := by
    rw [href j hjL]; intro e; exact hne (Option.some.inj e).symm
  obtain ⟨a, haj, ha, hno⟩ := hseq i s hcan hne'
  refine ⟨a, haj, by rw [hc a (by omega)]; exact ha, ?_⟩
  intro j'' h1 h2
  exact hno j'' h1 h2 (ref j'').1 (ref j'').2 (by rw [href j'' (by omega)])

lemma nMoves_all {o : ℕ → Option (Fin k × Fin m)} {n : ℕ} (hall : ∀ t, t < n → o t ≠ none) :
    nMoves o n = n := by
  classical
  unfold nMoves
  rw [Finset.filter_true_of_mem (fun t ht => hall t (Finset.mem_range.1 ht)), Finset.card_range]

/-- Cutting a loop out of an all-moves run. -/
lemma reach_cut (h : IsRun I conf o L) (hall : ∀ t, t < L → o t ≠ none) {a b j : ℕ}
    (hab : a < b) (hbj : b ≤ j) (hjL : j ≤ L) (hrep : conf a = conf b) :
    Reach I (conf 0) (conf j) (j - (b - a)) := by
  classical
  set d := b - a with hd
  refine ⟨fun t => if t ≤ a then conf t else conf (t + d),
    fun t => if t < a then o t else o (t + d), j - d, ?_, by simp, ?_, ?_⟩
  · intro t ht
    by_cases hta : t < a
    · have hs := h t (by omega)
      simp only [hta, ↓reduceIte, show t ≤ a by omega, show t + 1 ≤ a by omega]
      exact hs
    · have hs := h (t + d) (by omega)
      have e1 : (if t ≤ a then conf t else conf (t + d)) = conf (t + d) := by
        by_cases hta' : t ≤ a
        · have : t = a := by omega
          subst this; simp only [hta', ↓reduceIte]; rw [hrep, show t + d = b by omega]
        · simp only [hta', ↓reduceIte]
      simp only [hta, ↓reduceIte, show ¬ (t + 1 ≤ a) by omega]
      rw [e1, show t + 1 + d = t + d + 1 by omega]
      exact hs
  · by_cases hja : j - d ≤ a
    · have : j = b := by omega
      subst this; simp only [hja, ↓reduceIte]; rw [show j - d = a by omega, hrep]
    · simp only [hja, ↓reduceIte]; rw [show j - d + d = j by omega]
  · apply nMoves_all
    intro t ht
    by_cases hta : t < a
    · simp only [hta, ↓reduceIte]; exact hall t (by omega)
    · simp only [hta, ↓reduceIte]; exact hall (t + d) (by omega)

/-- **Nothing new after the first repeat.**  Let a zero-player run with the return property
consist of moves only.  If some configuration repeats (`conf a = conf b`, `a < b`), then every
configuration of the run already occurred before time `b`.  (A cheapest run to `conf j` is a
`RetProp` run from `conf 0`, hence by the determinism engine a prefix of this run; cutting the
loop `[a, b)` makes it shorter, so `conf j` occurred earlier.)  Together with `det_exact`: the
cheapest distance to a configuration of a zero-player trajectory is its first-occurrence index,
and all of these lie in the injective prefix — so in zero-player mode the visibility principle
is vacuous (the trace is a chain, `seq_step`) and only the length of the injective prefix
matters.  In particular the strictly periodic ping-pong of an arena can never complete a
period inside the relevant part of the run. -/
theorem zp_repeat (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) {ref : ℕ → Fin k × Fin m}
    (href : ∀ t, t < L → o t = some (ref t)) {a b : ℕ} (hab : a < b)
    (hrep : conf a = conf b) : ∀ j, j ≤ L → ∃ j', j' < b ∧ conf j = conf j' := by
  have hall : ∀ t, t < L → o t ≠ none := fun t ht => by rw [href t ht]; simp
  have hdet : ∀ j < L, LocalDet I (conf 0) ref j := fun j hj => localDet_of_seq h href hj (hseq j hj)
  have hc := refConf_of_run h href
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL
    by_cases hjb : j < b
    · exact ⟨j, hjb, rfl⟩
    obtain ⟨conf', o', L', hs, h0, hL, hN⟩ :=
      exists_shortest (reach_cut h hall hab (by omega) hjL hrep)
    have hpre := (det_prefix (T := L) hs.1 hs.retProp h0 hdet L' le_rfl (by omega)).1
    set N := nMoves o' L' with hNdef
    have hjN : conf j = conf N := by rw [← hL, hpre, hc N (by omega)]
    obtain ⟨j', hj', e⟩ := ih N (by omega) (by omega)
    exact ⟨j', hj', hjN.trans e⟩

end Repeat

/-! ### General runs: switches -/

section Switch

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Jumps commute.**  If the move at `t + 1` is made by a different token than the move at
`t` and is not a continuation of it (does not enter the twin of the state the first mover
left), the two moves can be exchanged: both orders are legal and lead to the same
configuration.  So in any run (in particular in a cheapest run) every step can be arranged to be
a *continuation* or a *bounce* of its predecessor, except at the steps where a depth-first
linearisation of the trace has to back-track (*jumps*, one per pending branch). -/
theorem jump_commute (hI : I.SymmTwin) (h : IsRun I conf o L) {t : ℕ} (htL : t + 1 < L)
    {i i' : Fin k} {s s' : Fin m} (hot : o t = some (i, s)) (hot' : o (t + 1) = some (i', s'))
    (hii : i ≠ i') (hjump : I.twin s' ≠ some (conf t i)) :
    I.CanMove (conf t) i' s' ∧ I.CanMove (Function.update (conf t) i' s') i s ∧
      conf (t + 2) = Function.update (Function.update (conf t) i' s') i s := by
  have h1 := h t (by omega)
  rw [hot] at h1
  have h2 := h (t + 1) htL
  rw [hot'] at h2
  have hc2 : I.CanMove (Function.update (conf t) i s) i' s' := by rw [← h1.2]; exact h2.1
  have ht2 : I.twin s ≠ some s' := by
    intro e
    have := hc2.2.2 i hii
    rw [Function.update_self] at this
    exact this (hI _ _ e)
  obtain ⟨c1, c2, e⟩ := LadderProbe.swap_moves hii h1.1 hc2 hjump ht2
  refine ⟨c1, c2, ?_⟩
  rw [show t + 2 = t + 1 + 1 by omega, h2.2, h1.2, e]

open Classical in
/-- **Length = (switches + 1) × window bound** for arbitrary runs.  Let every step be a move (of
`mv t`).  If every window of consecutive continuations has at most `M` moves (e.g. `M` from
`epoch_bound`), the run has at most `(S + 1) · M` moves, `S` the number of *switches*: steps
`t + 1` that are not continuations of `t` (bounces or jumps).  In a zero-player run the
switches are exactly the bounces (`seq_step`, `zp_length`); in general a cheapest run can be
linearised depth-first (`jump_commute`), and its switches are bounces plus back-tracking jumps. -/
theorem switch_length (h : IsRun I conf o L) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M) :
    L ≤ (((Finset.range (L - 1)).filter
      (fun t => I.twin (conf (t + 2) (mv (t + 1))) ≠ some (conf t (mv t)))).card + 1) * M := by
  refine seg_count _ M L ?_ L le_rfl
  intro p q hpq hqL hnb
  refine hep p q hpq hqL ?_
  intro t h1 h2 i s hot'
  have hc := hnb t h1 h2
  push Not at hc
  obtain ⟨s₁, hot₁⟩ := hmv (t + 1) (by omega)
  rw [hot₁] at hot'
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hot')
  rw [← e2, ← conf_succ_mover h (by omega) hot₁, show t + 1 + 1 = t + 2 by omega]
  exact hc

end Switch

end ZeroPlayer
end MX
