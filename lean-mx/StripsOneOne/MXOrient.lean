import StripsOneOne.MXFanIn
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Orientation of drops; S-runs and switches (§47, upper-bound path, round 8)

Continues `MXShield.lean` (and uses `MXFanIn`, `MXHandleProbe`).  Notation of a drop `t`:
`g = gap t ≥ 2`, `t₀ = t - g` (bounce of `v`, `X → A → Z`), `s = t₀ - g` (stick move of `w`,
`σ → σ'`), drop bouncer `x = mv t` with states `β = conf t x` (twin `σ`), `α = conf (t + 1) x`
(**O1**, `x`'s state before the stick move), `γ = conf (t + 2) x` (**O2**, twin `X`).

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms).
* *Orientation.*  `drop_orient` (the states of a drop: `conf s x = α`, `twin β = σ`, `twin γ = X`,
  arc `α → γ`, no arc `β → γ`, `γ ∉ {α, β}`, `x ∉ {v, w}`); **`orient_reset`** (next bounce `b` with
  bounce-free mirror: `x` goes `γ → α` at `2b - t`, and the following move never puts `x` back on
  `γ`: it is a continuation or an `x`-pick-up into `S ∉ {α, γ}` with `twin S = conf b (mv b)`);
  `reentry_cases` (general: every re-entry of a router into a state is a *recall* — right after the
  twin's owner leaves — or the second move of a bounce; the wire alternates) and **`gamma_reentry`**
  (O1 → O2 changes after a drop are recalls right after `v` leaves `X`, or `x`-bounces).
* *Doors.*  `gap_ge`, **`oneway_drop`** (a one-way move inside an epoch forces a drop within one
  more bounce), **`door_drop`** (after a breakout return the next-but-one bounce is a drop).
* *Re-arms.*  **`rearm_shielded`** (a re-arm with a bounce between drop and re-arm is not an
  M-pick-up: `¬ IsMB ∨ gap = 1`), **`rearm_cases`** (every re-arm is shielded, or the next bounce
  after its drop with interrupted mirror — the interrupter is HD's relay drop —, or ends the run).
* *S-runs (the main result).*  `eNb`, **`fvs_count`** (pure counting: `|E| ≤ |T| + j` and an earlier
  neighbour for every token outside `U` ⇒ at most `j + |U|` closing tokens); **`import_window`**
  (injective window, no walls: if every move enters an adjacency released earlier in the window
  or one of `Hs` (by a router of `U`), then `q - p ≤ (k + |Hs|)^|Hs| · k^(|Hs| + |U|)`);
  `entA`/`relA` (entered/released adjacency), **`Sw`** (a *switch*: a bounce whose pick-up does not
  consume the hole released by the previous bounce's first move), `entA_cont`, `wall_back` (walls
  are never created), **`srun_window`** (between switches every window is `≤ srunB k = (k+2)²k⁴`),
  **`drop_not_switch`**, **`zp_length_switch`**: injective zero-player run with wall-free start has
  `L ≤ (#switches + 1)(k + 2)²k⁴`; **`zp_dist_of_switches`**: end-to-end for arbitrary digraphs —
  a switch bound `S₀` on injective prefixes gives reach `≤ (S₀ + 1)(k + 2)²k⁴` for every
  configuration of a zero-player trajectory and every cheapest run to it.

**Paper (ro/sec47/paths.md, UB-18).**  Drops, M-bounces, relays (loophole (a)), x-end pick-ups
(loophole (b)) and fan-in all live inside S-runs, whose holes are the frozen ones plus two moving
ones; so W is no longer the right quantity.  **Open:** a polynomial bound on switches (pick-ups of
holes parked at least two bounces earlier, e.g. shielded re-arms).
-/

namespace MX
namespace ZeroPlayer

open SlideProbe HandleProbe FanIn

variable {k m : ℕ}

section Orient

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The states of a drop.**  For a drop `t` (`g = gap t ≥ 2`, `t₀ = t - g`, `s = t₀ - g`,
`x = mv t`, `v = mv t₀`, `w = mv s`):
* `α := conf (t + 1) x` is `x`'s state before the stick move (`conf s x = α`): **O1**;
* `β := conf t x` is twinned with the stick state `σ = conf s w`;
* `γ := conf (t + 2) x` is twinned with `X = conf t₀ v` (the pick-up): **O2**;
* `D_x` has the arc `α → γ` but not `β → γ` (`bounce_gap`), and `γ ∉ {α, β}`;
* `x ≠ v`, `x ≠ w`. -/
theorem drop_orient (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t) (hend : t + 2 < L) :
    mv t ≠ mv (t - gap (Bnc L mv) t) ∧
      mv t ≠ mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t) ∧
      conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t) (mv t) = conf (t + 1) (mv t) ∧
      I.twin (conf t (mv t)) = some (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t)
        (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t))) ∧
      I.twin (conf (t + 2) (mv t)) =
        some (conf (t - gap (Bnc L mv) t) (mv (t - gap (Bnc L mv) t))) ∧
      I.edge (conf (t + 1) (mv t)) (conf (t + 2) (mv t)) ∧
      ¬ I.edge (conf t (mv t)) (conf (t + 2) (mv t)) ∧
      conf (t + 2) (mv t) ≠ conf (t + 1) (mv t) ∧ conf (t + 2) (mv t) ≠ conf t (mv t) := by
  obtain ⟨hbt, hxs, hxw, htw⟩ := drop_hole hI h hret hseq hown mv hmv hinj hd
  obtain ⟨hidle, -⟩ := drop_mirror hI h hret hseq hown mv hmv hinj hd
  have hdc := drop_conf hI h hret hseq hown mv hmv hinj hd
  have hpk := drop_pickup hI h hret hseq hown mv hmv hnf hinj hd hg2 hend
  have hg := hd.2.1
  have hlt0 := hd.2.2
  have hgl0 := gap_le (bnc := Bnc L mv) (t - gap (Bnc L mv) t)
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set s := t₀ - g with hsd
  set x := mv t with hx
  have hxv : x ≠ mv t₀ := by
    rw [hxs]; exact hidle _ (by omega) (by omega)
  obtain ⟨α, hoα⟩ := hmv t (by omega)
  obtain ⟨γ, hoγ⟩ := hmv (t + 1) (by omega)
  rw [hbt] at hoγ
  have hα : conf (t + 1) x = α := conf_succ_mover h (by omega) hoα
  have hγ : conf (t + 1 + 1) x = γ := conf_succ_mover h (by omega) hoγ
  have hnd := no_double_return h hret (by omega) hoα hoγ
  have hfreeA : ¬ FreeSt I α := by rw [← hα]; exact hnf (t + 1) (by omega) x
  have hgap := bounce_gap h hret (t := t) (by omega) (hseq t (by omega)) hoα hoγ hnd.2 hfreeA
  have hstep := h (t + 1) (by omega)
  rw [hoγ] at hstep
  have hsx : conf s x = conf (t + 1) x := by
    rw [hdc, Function.update_of_ne hxv]
    have := conf_succ_other h (t := s) (x := x) (by omega) (fun s' e => by
      obtain ⟨y, hy⟩ := hmv s (by omega)
      rw [hy] at e
      exact hxw (Prod.mk.inj (Option.some.inj e)).1.symm)
    exact this.symm
  refine ⟨hxv, hxw, hsx, htw, hpk, ?_, ?_, ?_, ?_⟩
  · rw [show t + 2 = t + 1 + 1 by omega, hγ]; exact hstep.1.1
  · rw [show t + 2 = t + 1 + 1 by omega, hγ]; exact hgap
  · rw [show t + 2 = t + 1 + 1 by omega, hγ, hα]; exact hnd.2
  · rw [show t + 2 = t + 1 + 1 by omega, hγ]; exact hnd.1

/-- **Reset of the orientation.**  Let `b ≥ t + 2` be the next bounce after a drop `t`
(`g = gap t ≥ 2`) and let its mirror run bounce-free back over the drop (`unexec`).  Then at
`2b - t` the drop bouncer `x` leaves `γ` (it sits on `γ = conf (t + 2) x` at `2b - t`) and returns
to `α = conf (t + 1) x`: **O2 → O1**.  The next move is either a continuation (then
`breakout_return` / `breakout_door` apply when `b` is a breakout) or a bounce of `x` into a state
`S ∉ {α, γ}` twinned with the state of the breakout router `mv b` at `b` (*the `x`-end pick-up*,
case (b2)): in no case does `x` go straight back to `γ`. -/
theorem orient_reset (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t) (htb : t + 2 ≤ b)
    (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t < L) :
    mv (2 * b - t) = mv t ∧ conf (2 * b - t) (mv t) = conf (t + 2) (mv t) ∧
      conf (2 * b - t + 1) (mv t) = conf (t + 1) (mv t) ∧
      (2 * b - t + 1 < L → ∀ S, o (2 * b - t + 1) = some (mv t, S) →
        S ≠ conf (t + 2) (mv t) ∧ S ≠ conf (t + 1) (mv t) ∧
        I.twin S = some (conf b (mv b))) := by
  obtain ⟨hmx, hc, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd (by omega) hbb hnob hfwd hL
  obtain ⟨hvb, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  obtain ⟨-, -, hs3⟩ := hM (b - t - 1) le_rfl
  rw [show b + 1 + (b - t - 1) = 2 * b - t by omega, show b - (b - t - 1) = t + 1 by omega,
    hd.1.2] at hs3
  obtain ⟨hxv, -, -, -, -, -, -, -, -⟩ := drop_orient hI h hret hseq hown mv hmv hnf hinj hd hg2
    (by omega)
  have hdc := drop_conf hI h hret hseq hown mv hmv hinj hd
  set x := mv t with hx
  have hxb : x ≠ mv b := by
    rw [hx, ← hd.1.2]; exact hvb (t + 1) (by omega) (by omega)
  have hα : conf (2 * b - t + 1) x = conf (t + 1) x := by
    rw [hc, Function.update_of_ne hxb, Function.update_of_ne hxv, hdc,
      Function.update_of_ne hxv]
  refine ⟨hmx, by rw [hs3], hα, ?_⟩
  intro hL' S hoS
  obtain ⟨S₀, hoS₀⟩ := hmv (2 * b - t) (by omega)
  rw [hmx] at hoS₀
  have hnd := no_double_return h hret (by omega) hoS₀ hoS
  have hS₀ : conf (2 * b - t + 1) x = S₀ := conf_succ_mover h (by omega) hoS₀
  refine ⟨?_, ?_, ?_⟩
  · intro e; apply hnd.1; rw [e, hs3]
  · intro e; apply hnd.2; rw [e, ← hα, hS₀]
  · have hSc : conf (2 * b - t + 2) x = S := conf_succ_mover h (t := 2 * b - t + 1) hL' hoS
    obtain ⟨X', hX', hXo⟩ := twin_of_nf hnf (t := 2 * b - t + 2) (by omega) x
    rw [hSc] at hX' hXo
    rw [owner_mover h (t := 2 * b - t + 1) hL' hoS] at hXo
    have hpk := mirror_pickup hI h hret hseq hown mv hmv (t := b) (n := b - t - 1) (by omega)
      (by omega) (by omega) hbb.2
      (fun τ a c => by
        have := hnob (τ - 1) (by omega) (by omega)
        rwa [show τ - 1 + 1 = τ by omega] at this) hvb hfwd
      (s := S) (x := X')
      (by rw [show b + 2 + (b - t - 1) = 2 * b - t + 1 by omega,
            show b - (b - t - 1) = t + 1 by omega, hd.1.2]; exact hoS)
      (by rw [show b - (b - t - 1) = t + 1 by omega, hd.1.2, ← hs3]; exact hnd.1)
      hX' (by rw [show b - (b - t - 1) = t + 1 by omega, hd.1.2]; exact hXo)
    rw [hX', hpk]

/-- Gaps are at least the bounce-free stretch before them. -/
lemma gap_ge {bnc : ℕ → Prop} [DecidablePred bnc] {c b : ℕ} (hcb : c ≤ b)
    (hno : ∀ τ, c ≤ τ → τ < b → ¬ bnc τ) : b - c + 1 ≤ gap bnc b := by
  induction b, hcb using Nat.le_induction with
  | base => simpa using one_le_gap (bnc := bnc) c
  | succ b hb ih =>
    rw [gap_succ_of_not (hno b hb (by omega))]
    have := ih (fun τ a c => hno τ a (by omega))
    omega

/-- **A one-way move inside an epoch yields a drop within one more bounce.**  If `s'` is a
one-way move, `b'` the first bounce after it (no bounce in `[s' - 1, b')`), then some bounce
occurs in `(b', 2b' - s']`, and the first one is a **drop** (`oneway_cut` + `gap_eq_of`). -/
theorem oneway_drop (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {b' s' : ℕ} (hs1 : 1 ≤ s') (hs2 : s' < b') (hbb : Bnc L mv b')
    (hno : ∀ τ, s' - 1 ≤ τ → τ < b' → ¬ Bnc L mv τ)
    (hone : ¬ I.edge (conf (s' + 1) (mv s')) (conf s' (mv s'))) (hL : 2 * b' - s' + 1 < L) :
    ∃ b'', b' < b'' ∧ b'' ≤ 2 * b' - s' ∧ IsDrop L mv b'' ∧
      ∀ τ, b' < τ → τ < b'' → ¬ Bnc L mv τ := by
  classical
  have hgb := gap_ge (bnc := Bnc L mv) (c := s' - 1) (b := b') (by omega) hno
  obtain ⟨i, hi1, hi2, hbi⟩ := oneway_cut hI h hret hseq hown mv hmv hinj hbb (by omega) hs2
    hone hL
  have hex : ∃ j, b' < j ∧ Bnc L mv j := ⟨b' + i, by omega, ⟨by omega, by
    rw [show b' + i + 1 = b' + 1 + i by omega]; exact hbi⟩⟩
  set b'' := Nat.find hex with hb''
  obtain ⟨h1, h2⟩ : b' < b'' ∧ Bnc L mv b'' := Nat.find_spec hex
  have hmin : ∀ τ, b' < τ → τ < b'' → ¬ Bnc L mv τ := fun τ a c e =>
    Nat.find_min hex c ⟨a, e⟩
  have hle : b'' ≤ b' + i := Nat.find_min' hex ⟨by omega, ⟨by omega, by
    rw [show b' + i + 1 = b' + 1 + i by omega]; exact hbi⟩⟩
  have hg'' : gap (Bnc L mv) b'' = b'' - b' := gap_eq_of hbb h1 hmin
  refine ⟨b'', h1, by omega, ⟨h2, by omega, ?_⟩, hmin⟩
  rw [hg'', show b'' - (b'' - b') = b' by omega]
  omega

/-- **After a breakout return the next-but-one bounce is a drop.**  In the situation of
`breakout_return` (drop `t`, breakout `b`, bounce-free complete mirror, continuation
`v : Z → X` at `s' = 2b - t + 1`, which is one-way by `breakout_door`), let `b'` be the first bounce
after `s'`.  Then the first bounce after `b'` comes within `b' - s'` steps and is a drop. -/
theorem door_drop (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b b' : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (htb : t + gap (Bnc L mv) t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hcont : mv (2 * b - t + 1) ≠ mv (2 * b - t))
    (hb' : 2 * b - t + 1 < b') (hbb' : Bnc L mv b')
    (hno' : ∀ τ, 2 * b - t + 1 ≤ τ → τ < b' → ¬ Bnc L mv τ)
    (hL : 2 * b' - (2 * b - t + 1) + 1 < L) :
    ∃ b'', b' < b'' ∧ b'' ≤ 2 * b' - (2 * b - t + 1) ∧ IsDrop L mv b'' ∧
      ∀ τ, b' < τ → τ < b'' → ¬ Bnc L mv τ := by
  have hone := breakout_door hI hS h hret hseq hown mv hmv hnf hinj hd hg2 htb hbb hnob hfwd
    (by omega) hcont
  refine oneway_drop hI h hret hseq hown mv hmv hinj (s' := 2 * b - t + 1) (by omega) hb' hbb'
    (fun τ a c hb => ?_) hone hL
  rcases Nat.eq_or_lt_of_le a with e | hlt
  · rw [show 2 * b - t + 1 - 1 = 2 * b - t by omega] at e
    subst e
    exact hcont hb.2
  · exact hno' τ (by omega) c hb

/-- **Re-entries are recalls or pick-ups.**  Zero-player run with the return property.  If `y`
sits on `s` at `a` and enters `s` again at `e > a` (twin `x` owned by `z ≠ y`), then `z` entered
`x` at some `e' ∈ (a, d)` and left it for the last time before `e` at `d ∈ (a, e)` (the wire
alternates), and either `e = d + 1` (*recall*: `y` takes the hole the moment `z` releases it) or
the move at `e - 1` is also a move of `y` (*pick-up*: `y` consumes the parked hole by the second
move of a bounce, `consume_bounce`). -/
theorem reentry_cases (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {y : Fin k} {s x : Fin m} {a e : ℕ} (heL : e < L) (hae : a < e) (ha : conf a y = s)
    (hoe : o e = some (y, s)) (htw : I.twin s = some x) (hxy : I.owner x ≠ y) :
    ∃ d e', a < e' ∧ e' < d ∧ d < e ∧ o e' = some (I.owner x, x) ∧
      conf d (I.owner x) = x ∧ (∀ τ, d < τ → τ ≤ e → conf τ (I.owner x) ≠ x) ∧
      (d + 1 = e ∨ ∃ a', o (e - 1) = some (y, a')) := by
  classical
  set z := I.owner x with hz
  have hne : conf e y ≠ s := by
    have := move_ne hret heL hoe
    rwa [conf_succ_mover h heL hoe] at this
  obtain ⟨d₀, h1, h2, h3, h4⟩ := last_departure ha e hae.le hne
  have hex : ∃ t', d₀ ≤ t' ∧ t' < e ∧ ∃ j x'', o t' = some (j, x'') ∧ I.twin x'' = some s := by
    by_contra hno
    push Not at hno
    exact back_move_false h hret (a := d₀) (t := e) h2.le heL h3 hoe
      (fun t' a c j x'' e' => hno t' a c j x'' e')
  obtain ⟨t', ht1, ht2, j, x'', hot', htw'⟩ := hex
  have hx'' : x'' = x := twin_inj hI htw' htw
  subst hx''
  have hj : j = z := by rw [hz, owner_mover h (by omega) hot']
  subst hj
  have hsy : I.owner s = y := owner_mover h heL hoe
  have ht1' : d₀ < t' := by
    rcases Nat.eq_or_lt_of_le ht1 with e' | hlt
    · exfalso
      subst e'
      have hstep := h d₀ (by omega)
      rw [hot'] at hstep
      exact hstep.1.2.2 y (fun e' => hxy e'.symm) (by rw [h3, hI _ _ htw])
    · exact hlt
  have hze : conf e z ≠ x'' := by
    intro e'
    have hstep := h e heL
    rw [hoe] at hstep
    exact hstep.1.2.2 z hxy (by rw [htw, e'])
  have hz1 : conf (t' + 1) z = x'' := conf_succ_mover h (by omega) hot'
  obtain ⟨d, d1, d2, d3, d4⟩ := last_departure hz1 e (by omega) hze
  refine ⟨d, t', by omega, by omega, d2, hot', d3, d4, ?_⟩
  rcases Nat.lt_or_ge (d + 1) e with hlt | hge
  · right
    exact consume_bounce hI h hseq hown heL (e := t') (d := d) (by omega) hlt hot' htw hsy d4
      (fun t'' a c => h4 t'' (by omega) c) hoe
  · left; omega

/-- **O1 → O2 changes are recalls or pick-ups.**  After a drop `t` (`g ≥ 2`), every later entry
of the drop bouncer `x` into `γ = conf (t + 2) x` (at `e > t + 2`) is preceded by an entry of the
previous bouncer `v` into `X = conf t₀ v` and its departure from `X` at some `d ∈ (t + 2, e)`, and
either `x` recalls the hole at once (`e = d + 1`: the travelling hole crosses the wire `{v, x}`
from `v` to `x`, i.e. the core is crossed in the drop's direction without a drop) or `x` consumes
it by the second move of a bounce of `x`. -/
theorem gamma_reentry (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t e : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t) (hte : t + 2 < e) (heL : e < L)
    (hoe : o e = some (mv t, conf (t + 2) (mv t))) :
    ∃ d e', t + 2 < e' ∧ e' < d ∧ d < e ∧
      o e' = some (mv (t - gap (Bnc L mv) t), conf (t - gap (Bnc L mv) t) (mv (t - gap (Bnc L mv) t))) ∧
      conf d (mv (t - gap (Bnc L mv) t)) = conf (t - gap (Bnc L mv) t) (mv (t - gap (Bnc L mv) t)) ∧
      mv d = mv (t - gap (Bnc L mv) t) ∧
      (d + 1 = e ∨ mv (e - 1) = mv t) := by
  obtain ⟨hxv, -, -, -, hpk, -, -, -, -⟩ := drop_orient hI h hret hseq hown mv hmv hnf hinj hd hg2
    (by omega)
  set v := mv (t - gap (Bnc L mv) t) with hv
  set X := conf (t - gap (Bnc L mv) t) v with hX
  have hXo : I.owner X = v := hown _ (by omega) v
  obtain ⟨d, e', h1, h2, h3, h4, h5, h6, h7⟩ := reentry_cases hI h hret hseq hown (a := t + 2)
    heL hte rfl hoe hpk (by rw [hXo]; exact Ne.symm hxv)
  rw [hXo] at h4 h5 h6
  refine ⟨d, e', h1, h2, h3, h4, h5, ?_, ?_⟩
  · -- `v` moves at `d`: it is on `X` at `d` and off it at `d + 1`
    obtain ⟨y, hy⟩ := hmv d (by omega)
    by_contra hne
    have := conf_succ_other h (t := d) (x := v) (by omega) (fun s e'' => by
      rw [hy] at e''; exact hne (Prod.mk.inj (Option.some.inj e'')).1)
    exact h6 (d + 1) (by omega) (by omega) (this.trans h5)
  · rcases h7 with e'' | ⟨a', ha'⟩
    · left; exact e''
    · right
      obtain ⟨y, hy⟩ := hmv (e - 1) (by omega)
      rw [hy] at ha'
      exact (Prod.mk.inj (Option.some.inj ha')).1

/-- **A shielded re-arm is not a mirror pick-up.**  Let `b + 1` re-arm the drop `t`
(`Rearms t (b + 1)`, so `b` is a bounce of the stick router `w`, `drop_rearm`) and let some bounce
lie strictly between `t` and `b` (a *shield*).  Then `b` is **not an M-bounce** with a non-trivial
mirror: `¬ IsMB b ∨ gap b = 1`.  (An M-pick-up consumes exactly the hole parked by the previous
bounce `b₋ > t`, `mirror_pickup`; here the consumed hole is the stick hole `{w, x}`, so `x` would sit
on `β = twin σ` at `b₋` — but `x` left `β` at the drop and can re-enter it only after `w` re-entered
`σ`, which happens first at `b + 1`.)  So every shielded re-arm is a breakout (F-bounce) or a
streak bounce. -/
theorem rearm_shielded (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b c : ℕ} (hd : IsDrop L mv t) (hR : Rearms o conf L mv t (b + 1)) (hbL : b + 2 < L)
    (htc : t < c) (hcb : c < b) (hc : Bnc L mv c) :
    ¬ IsMB L mv b ∨ gap (Bnc L mv) b = 1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨hgb, hgle, hidle⟩, hg1⟩ := hcon
  obtain ⟨hbt, -, hxw, htw⟩ := drop_hole hI h hret hseq hown mv hmv hinj hd
  obtain ⟨-, hbb⟩ := drop_rearm hI h hret hseq hown mv hmv hinj hd (τ := b + 1) (by omega)
    (by omega) hR.2.1 (fun t' a c e => hR.2.2 t' a c (by rw [e, hR.2.1]))
  rw [show b + 1 - 1 = b by omega] at hbb
  have hg1' := one_le_gap (bnc := Bnc L mv) b
  have hgb2 : 2 ≤ gap (Bnc L mv) b := by omega
  have hfr := gap_free (bnc := Bnc L mv) (t := b)
  set g := gap (Bnc L mv) b with hgdef
  set b₀ := b - g with hb₀
  set n := g - 1 with hn
  have hb₀b : Bnc L mv b₀ := gap_bnc hgb
  have hfr₀ := gap_free (bnc := Bnc L mv) (t := b₀)
  have hgl₀ := gap_le (bnc := Bnc L mv) b₀
  have hcb₀ : c ≤ b₀ := by
    by_contra hcc
    exact hfr c (by omega) hcb hc
  set x := mv t with hx
  set s := t - gap (Bnc L mv) t - gap (Bnc L mv) t with hsd
  set w := mv s with hw
  set σ := conf s w with hσ
  have hback : ∀ τ, b₀ - n < τ → τ ≤ b₀ → mv τ ≠ mv (τ - 1) := by
    intro τ h1 h2 e
    exact hfr₀ (τ - 1) (by omega) (by omega) ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact e⟩
  have hv : ∀ τ, b₀ - n ≤ τ → τ < b₀ → mv τ ≠ mv b₀ := fun τ a c => hidle τ (by omega) c
  have hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (b₀ + 1 + i) ≠ mv (b₀ + i) := by
    intro i a c e
    exact hfr (b₀ + i) (by omega) (by omega)
      ⟨by omega, by rw [show b₀ + i + 1 = b₀ + 1 + i by omega]; exact e⟩
  obtain ⟨hm, -, hs3⟩ := mirror hI h hret hseq hown mv hmv (t := b₀) (n := n) (by omega)
    (by omega) hb₀b.2 hback hv hfwd n le_rfl
  rw [show b₀ + 1 + n = b by omega] at hm hs3
  have hmb : mv b = w := by
    obtain ⟨y, hy⟩ := hmv (b + 1) (by omega)
    rw [hR.2.1] at hy
    rw [hbb]; exact (Prod.mk.inj (Option.some.inj hy)).1.symm
  obtain ⟨μ, hoμ⟩ := hmv b (by omega)
  have hob1 : o (b + 1) = some (mv b, σ) := by rw [hmb]; exact hR.2.1
  have hnd := no_double_return h hret (by omega) hoμ hob1
  have htw' : I.twin σ = some (conf t x) := hI _ _ htw
  have hβo : I.owner (conf t x) = x := hown t (by omega) x
  have hpk := mirror_pickup hI h hret hseq hown mv hmv (t := b₀) (n := n) (by omega) (by omega)
    (by omega) hb₀b.2 hback hv hfwd (s := σ) (x := conf t x)
    (by rw [show b₀ + 2 + n = b + 1 by omega, ← hm]; exact hob1)
    (by rw [← hs3, ← hm]; exact hnd.1) htw'
    (by rw [hβo, ← hm, hmb]; exact hxw)
  -- `x` sits on `β` at `b₀ > t`
  have hxb₀ : conf b₀ x = conf t x := by
    have e := hown b₀ (by omega) (mv b₀)
    rw [hpk, hβo] at e
    have := hpk
    rw [← e] at this
    exact this
  obtain ⟨α, hoα⟩ := hmv t (by omega)
  have hne : conf (t + 1) x ≠ conf t x := by
    have := move_ne hret (by omega) hoα
    exact fun e => this e.symm
  obtain ⟨e, he1, he2, hoe, -⟩ := last_entry h (j := x) (s := conf t x) (a := t + 1) hne b₀
    (by omega) (by omega) hxb₀
  refine back_move_false h hret (a := t) (t := e) (by omega) (by omega) rfl hoe ?_
  intro t' h1 h2 j y hy hty
  have hyσ : y = σ := twin_inj hI hty htw
  subst hyσ
  have hj : j = w := by rw [← owner_mover h (by omega) hy, hσ, hown s (by omega)]
  subst hj
  rcases Nat.eq_or_lt_of_le h1 with e' | hlt
  · subst e'
    rw [hoα] at hy
    exact hxw (Prod.mk.inj (Option.some.inj hy)).1
  · exact hR.2.2 t' hlt (by omega) (by rw [hy, hR.2.1])

/-- **Re-arm trichotomy.**  Every re-arming pull-in `b + 1` of a drop `t` (`gap t ≥ 2`) is
(1) *shielded* — then a breakout or streak bounce (`rearm_shielded`) — or (2) the next bounce after
the drop with its mirror **interrupted** by a bounce within `b - t - 1` steps (loophole (a)), or
(3) the end of the run (`rearm_halt`). -/
theorem rearm_cases (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (hR : Rearms o conf L mv t (b + 1)) (hbL : b + 2 < L) :
    ((∃ c, t < c ∧ c < b ∧ Bnc L mv c) ∧ (¬ IsMB L mv b ∨ gap (Bnc L mv) b = 1)) ∨
      ((∀ c, t < c → c < b → ¬ Bnc L mv c) ∧
        ∃ i, 1 ≤ i ∧ i ≤ b - t - 1 ∧ mv (b + 1 + i) = mv (b + i)) ∨
      L ≤ 2 * b - t + 1 := by
  by_cases hsh : ∃ c, t < c ∧ c < b ∧ Bnc L mv c
  · obtain ⟨c, h1, h2, h3⟩ := hsh
    exact Or.inl ⟨⟨c, h1, h2, h3⟩,
      rearm_shielded hI h hret hseq hown mv hmv hinj hd hR hbL h1 h2 h3⟩
  · push Not at hsh
    right
    obtain ⟨hbt, -, hxw, -⟩ := drop_hole hI h hret hseq hown mv hmv hinj hd
    obtain ⟨hτ, hbb⟩ := drop_rearm hI h hret hseq hown mv hmv hinj hd (τ := b + 1) hR.1
      (by omega) hR.2.1 (fun t' a c e => hR.2.2 t' a c (by rw [e, hR.2.1]))
    rw [show b + 1 - 1 = b by omega] at hbb
    have htb : t + 2 ≤ b := by
      rcases Nat.lt_or_ge b (t + 2) with hlt | hge
      · exfalso
        have hb : b = t + 1 := by omega
        subst hb
        have hmb : mv (t + 1 + 1) = mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t) := by
          obtain ⟨y, hy⟩ := hmv (t + 1 + 1) (by omega)
          rw [hR.2.1] at hy
          exact (Prod.mk.inj (Option.some.inj hy)).1.symm
        rw [← hbb, hbt] at hmb
        exact hxw hmb
      · exact hge
    by_cases hint : ∃ i, 1 ≤ i ∧ i ≤ b - t - 1 ∧ mv (b + 1 + i) = mv (b + i)
    · exact Or.inl ⟨hsh, hint⟩
    · push Not at hint
      right
      exact rearm_halt hI hS h hret hseq hown mv hmv hnf hinj hd hg2 htb ⟨by omega, hbb.symm⟩ hR
        (fun τ a c e => hsh τ a c ⟨by omega, e⟩) hint

end Orient

/-! ### S-runs: windows that import few holes are short -/

section SRun

open Classical in
/-- The earlier `E`-neighbours of `z` in `T` (potential `ρ`). -/
noncomputable def eNb (T : Finset (Fin k)) (E : Finset (Sym2 (Fin k))) (ρ : Fin k → ℕ)
    (z : Fin k) : Finset (Fin k) :=
  T.filter (fun w => w ≠ z ∧ s(z, w) ∈ E ∧ ρ w < ρ z)

open Classical in
/-- **Few closing tokens (pure counting).**  If `|E| ≤ |T| + j` and every `z ∈ T` outside `U` has
an earlier `E`-neighbour, then at most `j + |U|` tokens of `T` have two or more earlier neighbours.
(Each adjacency is counted once, at its later end: `Σ_z #earlier(z) ≤ |E|`, while
`Σ_z #earlier(z) ≥ |T| - |U| + #closing`.) -/
theorem fvs_count {T U : Finset (Fin k)} {E : Finset (Sym2 (Fin k))} {ρ : Fin k → ℕ} {j : ℕ}
    (hE : E.card ≤ T.card + j) (hpar : ∀ z ∈ T, z ∉ U → (eNb T E ρ z).Nonempty) :
    (T.filter (fun z => 2 ≤ (eNb T E ρ z).card)).card ≤ j + U.card := by
  classical
  set P := T.sigma (fun z => eNb T E ρ z) with hP
  have hPc : P.card = ∑ z ∈ T, (eNb T E ρ z).card := Finset.card_sigma _ _
  have hPE : P.card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun x => s(x.1, x.2)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, hP, Finset.mem_sigma] at hx
      have := (Finset.mem_filter.1 hx.2).2
      exact this.2.1
    · intro x hx y hy hxy
      rw [Finset.mem_coe, hP, Finset.mem_sigma] at hx hy
      have hx' := (Finset.mem_filter.1 hx.2).2
      have hy' := (Finset.mem_filter.1 hy.2).2
      rcases Sym2.eq_iff.1 hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sigma.ext e1 (heq_of_eq e2)
      · exfalso
        have h1 := hx'.2.2
        have h2 := hy'.2.2
        rw [e1, e2] at h1
        omega
  have hlow : ∑ z ∈ T, ((if z ∉ U then 1 else 0) + (if 2 ≤ (eNb T E ρ z).card then 1 else 0))
      ≤ ∑ z ∈ T, (eNb T E ρ z).card := by
    apply Finset.sum_le_sum
    intro z hz
    by_cases h2 : 2 ≤ (eNb T E ρ z).card <;> by_cases hU : z ∈ U <;> simp only [h2, hU,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    all_goals first
      | omega
      | (have := (hpar z hz hU).card_pos; omega)
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at hlow
  have hTU : T.card ≤ (T.filter (fun z => z ∉ U)).card + U.card := by
    have e := Finset.card_filter_add_card_filter_not (s := T) (fun z => z ∉ U)
    have hsub : T.filter (fun z => ¬ z ∉ U) ⊆ U := by
      intro z hz
      have := (Finset.mem_filter.1 hz).2
      push Not at this
      exact this
    have := Finset.card_le_card hsub
    simp only [Nat.cast_id] at *
    omega
  simp only [Nat.cast_id] at hlow
  omega

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Windows that import few holes are short.**  Single locks, owners, no free states, all steps
moves, **no repeated configuration**, no walls in the window.  Suppose every move of `[p, q)`
enters an adjacency that was *released* by an earlier move of the window, or enters an adjacency
of a given set `Hs` (an *imported* hole) and is made by a router of a given set `U`.  Then
`q - p ≤ (k + |Hs|)^|Hs| · k^(|Hs| + |U|)`.

Proof: the pointer adjacencies of the movers `T` stay inside `E` = their initial adjacencies plus
`Hs` (`|E| ≤ |T| + |Hs|`); ordering movers by first move, every mover outside `U` has an earlier
`E`-neighbour (the router that released the adjacency it first enters), so `fvs_count` gives at
most `|Hs| + |U|` closing tokens, a feedback certificate for `fvs_rigid`; the configuration is a
function of the occupied adjacencies (a `|T|`-subset of `E`) and the pointers of the closing
tokens. -/
theorem import_window (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) (Hs : Finset (Sym2 (Fin k))) (U : Finset (Fin k))
    (himp : ∀ τ, p ≤ τ → τ < q →
      (s(mv τ, holeTg I (conf (τ + 1)) (mv τ)) ∈ Hs ∧ mv τ ∈ U) ∨
      ∃ τ', p ≤ τ' ∧ τ' < τ ∧
        s(mv τ', holeTg I (conf τ') (mv τ')) = s(mv τ, holeTg I (conf (τ + 1)) (mv τ)))
    (hnw : ∀ t, p ≤ t → t ≤ q → ∀ a b, a ≠ b → holeTg I (conf t) a = b →
      holeTg I (conf t) b ≠ a) :
    q - p ≤ (k + Hs.card) ^ Hs.card * k ^ (Hs.card + U.card) := by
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
  -- no walls; pointers
  have hpt : ∀ t, t ≤ L → ∀ z, ∃ s', I.twin (conf t z) = some s' ∧
      holeTg I (conf t) z = I.owner s' := by
    intro t ht z
    obtain ⟨s', htw, -⟩ := not_freeSt (hnf t ht z)
    exact ⟨s', htw, holeTg_eq htw⟩
  have hEP : ∀ t, t ≤ L → ∀ z, EarPts I (conf t) z (holeTg I (conf t) z) := by
    intro t ht z
    obtain ⟨s', htw, he⟩ := hpt t ht z
    exact ⟨s', htw, he.symm⟩
  have hnwT : ∀ t, p ≤ t → t ≤ q → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → holeTg I (conf t) a = b →
      holeTg I (conf t) b ≠ a := fun t h1 h2 a _ b _ hab => hnw t h1 h2 a b hab
  have hnwP : ∀ t, p ≤ t → t ≤ q → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → EarPts I (conf t) a b →
      ¬ EarPts I (conf t) b a := by
    intro t h1 h2 a ha b hb hab ⟨s₁, h₁, e₁⟩ ⟨s₂, h₂, e₂⟩
    exact hnwT t h1 h2 a ha b hb hab (by rw [holeTg_eq h₁, e₁]) (by rw [holeTg_eq h₂, e₂])
  set key : ℕ → Finset (Sym2 (Fin k)) × (Fin k → Fin k) := fun t =>
    (T.image (fun z => s(z, holeTg I (conf t) z)),
      fun z => if z ∈ F then holeTg I (conf t) z else z) with hkey
  set Cod := (E.powersetCard T.card) ×ˢ
    (Fintype.piFinset (fun z : Fin k => if z ∈ F then (Finset.univ : Finset (Fin k)) else {z}))
    with hCod
  have hmem : ∀ t, p ≤ t → t ≤ q → key t ∈ Cod := by
    intro t h1 h2
    refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact hadj t h1 h2 z hz
    · exact Finset.card_image_of_injOn (ear_pair_injOn I (conf t) T _
        (fun z _ => hEP t (by omega) z) (hnwP t h1 h2))
    · rw [Fintype.mem_piFinset]
      intro z
      by_cases hz : z ∈ F <;> simp [hkey, hz]
  have hdet : ∀ t₁ t₂, p ≤ t₁ → t₁ ≤ q → p ≤ t₂ → t₂ ≤ q → key t₁ = key t₂ →
      conf t₁ = conf t₂ := by
    intro t₁ t₂ a1 b1 a2 b2 he
    rw [hkey, Prod.mk.injEq] at he
    obtain ⟨himg, hFf⟩ := he
    have hFe : ∀ z ∈ F, holeTg I (conf t₁) z = holeTg I (conf t₂) z := by
      intro z hz
      have := congrFun hFf z
      simpa [hz] using this
    have hall := fvs_rigid (adj := fun a b => s(a, b) ∈ E) hcert (hadj t₁ a1 b1) (hadj t₂ a2 b2)
      himg (hnwT t₁ a1 b1) (hnwT t₂ a2 b2) hFe
    funext z
    by_cases hz : z ∈ T
    · obtain ⟨s₁, h₁, e₁⟩ := hpt t₁ (by omega) z
      obtain ⟨s₂, h₂, e₂⟩ := hpt t₂ (by omega) z
      exact hS _ _ _ _ h₁ h₂ (by rw [hown t₁ (by omega), hown t₂ (by omega)])
        (by rw [← e₁, ← e₂]; exact hall z hz)
    · have hno : ∀ d, p ≤ d → d < q → mv d ≠ z := fun d d1 d2 e => hz (e ▸ hmT d d1 d2)
      rw [conf_const_mv h mv hmv a1 (by omega) (fun d d1 d2 => hno d d1 (by omega)),
        conf_const_mv h mv hmv a2 (by omega) (fun d d1 d2 => hno d d1 (by omega))]
  have hcard : (Finset.Ico p q).card ≤ Cod.card := by
    apply Finset.card_le_card_of_injOn key
    · intro t ht
      rw [Finset.coe_Ico, Set.mem_Ico] at ht
      exact hmem t ht.1 ht.2.le
    · intro a ha b hb hab
      rw [Finset.coe_Ico, Set.mem_Ico] at ha hb
      have hc := hdet a b ha.1 ha.2.le hb.1 hb.2.le hab
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hinj a b hlt (by omega) hc
      · exact hinj b a hlt (by omega) hc.symm
  rw [Nat.card_Ico, hCod, Finset.card_product, Finset.card_powersetCard, card_piFinset_F] at hcard
  have hTk : T.card ≤ k := by simpa using Finset.card_le_univ T
  have c1 : E.card.choose T.card ≤ (k + Hs.card) ^ Hs.card := by
    calc E.card.choose T.card ≤ (T.card + Hs.card).choose T.card := Nat.choose_le_choose _ hEc
      _ = (T.card + Hs.card).choose Hs.card := Nat.choose_symm_add
      _ ≤ (T.card + Hs.card) ^ Hs.card := Nat.choose_le_pow _ _
      _ ≤ (k + Hs.card) ^ Hs.card := Nat.pow_le_pow_left (by omega) _
  have c2 : k ^ F.card ≤ k ^ (Hs.card + U.card) := Nat.pow_le_pow_right hk hFc
  exact hcard.trans (Nat.mul_le_mul c1 c2)

/-- The adjacency entered by the move at `τ`. -/
noncomputable def entA (I : Inst k m) (conf : ℕ → Conf k m) (mv : ℕ → Fin k) (τ : ℕ) :
    Sym2 (Fin k) :=
  s(mv τ, holeTg I (conf (τ + 1)) (mv τ))

/-- The adjacency released by the move at `τ`. -/
noncomputable def relA (I : Inst k m) (conf : ℕ → Conf k m) (mv : ℕ → Fin k) (τ : ℕ) :
    Sym2 (Fin k) :=
  s(mv τ, holeTg I (conf τ) (mv τ))

/-- A **switch**: a bounce `b` whose pick-up (the move at `b + 1`) does *not* consume the hole
released by the first move of the previous bounce `b - gap b` (or the first bounce).  M-bounces,
drops, the `x`-end pick-up and relay re-arms are not switches; shielded re-arms are. -/
def Sw (I : Inst k m) (conf : ℕ → Conf k m) (L : ℕ) (mv : ℕ → Fin k) (b : ℕ) : Prop :=
  Bnc L mv b ∧ ¬ (gap (Bnc L mv) b ≤ b ∧
    entA I conf mv (b + 1) = relA I conf mv (b - gap (Bnc L mv) b))

/-- A continuation enters the adjacency the previous move released. -/
lemma entA_cont (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {τ : ℕ} (hτL : τ + 1 < L) (hne : mv (τ + 1) ≠ mv τ) :
    entA I conf mv (τ + 1) = relA I conf mv τ := by
  have hc := cont_of_ne hI h hret hseq mv hmv hτL hne
  have h1 : holeTg I (conf (τ + 1 + 1)) (mv (τ + 1)) = mv τ := by
    rw [holeTg_eq hc, hown τ (by omega)]
  have h2 : holeTg I (conf τ) (mv τ) = mv (τ + 1) := by
    rw [holeTg_eq (hI _ _ hc), hown (τ + 2) (by omega)]
  unfold entA relA
  rw [h1, h2, Sym2.eq_swap]

/-- **Walls are never created** (single locks, no free states): a wall at `t` was a wall at `0`. -/
lemma wall_back (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) :
    ∀ t, t ≤ L → ∀ a b, a ≠ b → holeTg I (conf t) a = b → holeTg I (conf t) b = a →
      holeTg I (conf 0) a = b ∧ holeTg I (conf 0) b = a := by
  intro t
  induction t with
  | zero => intro _ a b _ h1 h2; exact ⟨h1, h2⟩
  | succ t ih =>
    intro htL a b hab h1 h2
    -- the move at `t` is by neither `a` nor `b`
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
    have ca : ∀ s, o t ≠ some (a, s) := key a b hab h1 h2
    have cb : ∀ s, o t ≠ some (b, s) := key b a (Ne.symm hab) h2 h1
    have ea : conf (t + 1) a = conf t a := conf_succ_other h (by omega) ca
    have eb : conf (t + 1) b = conf t b := conf_succ_other h (by omega) cb
    apply ih (by omega) a b hab
    · unfold holeTg at h1 ⊢; rw [← ea]; exact h1
    · unfold holeTg at h2 ⊢; rw [← eb]; exact h2

/-- The S-run bound `(k + 2)² · k⁴`. -/
def srunB (k : ℕ) : ℕ := (k + 2) ^ 2 * k ^ 4

/-- **S-runs are short.**  Zero-player single-lock run, owners, no free states, all moves, no
repeated configuration, wall-free start.  Let `[p, q)` start at time `0` or at a bounce, and let
every bounce `b ∈ (p, q - 1)` be a non-switch whose previous bounce is in the window
(`p ≤ b - gap b`, automatic when `p` is a bounce).  Then `q - p ≤ (k + 2)² k⁴`: only the two
moves at `p`, `p + 1` import holes (`import_window` with `|Hs|, |U| ≤ 2`); every other move is a
continuation (`entA_cont`) or a non-switch pick-up. -/
theorem srun_window (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    (hw0 : ∀ a b, a ≠ b → holeTg I (conf 0) a = b → holeTg I (conf 0) b ≠ a)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    (hns : ∀ b, p < b → b + 1 < q → Bnc L mv b →
      gap (Bnc L mv) b ≤ b ∧ p ≤ b - gap (Bnc L mv) b ∧
        entA I conf mv (b + 1) = relA I conf mv (b - gap (Bnc L mv) b)) :
    q - p ≤ srunB k := by
  classical
  rcases Nat.eq_or_lt_of_le hpq with e | hlt
  · subst e; simp
  have hk : 0 < k := Fin.pos (mv p)
  set Hs : Finset (Sym2 (Fin k)) := {entA I conf mv p, entA I conf mv (p + 1)} with hHs
  set U : Finset (Fin k) := {mv p, mv (p + 1)} with hU
  have hHc : Hs.card ≤ 2 := Finset.card_le_two
  have hUc : U.card ≤ 2 := Finset.card_le_two
  have hw := import_window hS h hown mv hmv hnf hinj hpq hqL Hs U ?_ ?_
  · unfold srunB
    refine hw.trans (Nat.mul_le_mul ?_ ?_)
    · calc (k + Hs.card) ^ Hs.card ≤ (k + 2) ^ Hs.card :=
            Nat.pow_le_pow_left (by omega) _
        _ ≤ (k + 2) ^ 2 := Nat.pow_le_pow_right (by omega) hHc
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
  · intro t h1 h2 a b hab e1 e2
    obtain ⟨c1, c2⟩ := wall_back hI hS h hown hnf t (by omega) a b hab e1 e2
    exact hw0 a b hab c1 c2

/-- **Drops are not switches.**  The drop's pick-up consumes exactly the hole released by the
first move of the previous bounce `t₀ = t - gap t` (`drop_pickup`). -/
theorem drop_not_switch (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t) (hend : t + 2 < L) :
    ¬ Sw I conf L mv t := by
  rintro ⟨-, hn⟩
  apply hn
  refine ⟨hd.2.1, ?_⟩
  have hpk := drop_pickup hI h hret hseq hown mv hmv hnf hinj hd hg2 hend
  have hbt := hd.1.2
  unfold entA relA
  rw [hbt, show t + 1 + 1 = t + 2 by omega, holeTg_eq hpk, holeTg_eq (hI _ _ hpk),
    hown _ (by omega), hown _ (by omega), Sym2.eq_swap]

open Classical in
/-- **Zero-player length is polynomial in the number of switches.**  Zero-player single-lock run
(return property, owners, no free states, all moves), no repeated configuration, wall-free start:
`L ≤ (#switches + 1) · (k + 2)² k⁴`.  Every drop, M-bounce, relay re-arm, x-end pick-up and
non-switch breakout lies inside an S-run (`srun_window`); only switches cut. -/
theorem zp_length_switch (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    (hw0 : ∀ a b, a ≠ b → holeTg I (conf 0) a = b → holeTg I (conf 0) b ≠ a) :
    L ≤ (((Finset.range (L - 1)).filter (fun t => Sw I conf L mv (t + 1))).card + 1) *
      srunB k := by
  refine seg_count (fun t => Sw I conf L mv (t + 1)) (srunB k) L ?_ L le_rfl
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
  have := srun_window hI hS h hret hseq hown mv hmv hnf hinj hw0 (p := c) (q := q) (by omega) hqL
    hns
  omega

open Classical in
/-- **End-to-end for arbitrary digraphs, given a switch bound.**  Along a zero-player trajectory
(single locks, owners, no free states, return property, wall-free start), if every injective
prefix has at most `S₀` switches, then every configuration `conf j` of the trajectory is reachable
from `conf 0` in `≤ (S₀ + 1)(k + 2)² k⁴` moves, and every cheapest run to it is that short. -/
theorem zp_dist_of_switches (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L) (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hw0 : ∀ a b, a ≠ b → holeTg I (conf 0) a = b → holeTg I (conf 0) b ≠ a) (S₀ : ℕ)
    (hW : ∀ L', L' ≤ L → (∀ a b, a < b → b ≤ L' → conf a ≠ conf b) →
      ((Finset.range (L' - 1)).filter (fun t => Sw I conf L' mv (t + 1))).card ≤ S₀)
    {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ (S₀ + 1) * srunB k ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ (S₀ + 1) * srunB k := by
  have hreach := reach_of_inj_bound h hseq mv hmv ((S₀ + 1) * srunB k) fun L' hL' hinj => by
    have hl := zp_length_switch (L := L') hI hS (isRun_mono h hL') (retProp_mono hret hL')
      (fun t ht => hseq t (by omega)) (fun t ht => hown t (by omega)) mv
      (fun t ht => hmv t (by omega)) (fun t ht => hnf t (by omega)) hinj hw0
    exact hl.trans (Nat.mul_le_mul_right _ (by have := hW L' hL' hinj; omega))
  have hex : ∃ N, N ≤ (S₀ + 1) * srunB k ∧ Reach I (conf 0) (conf j) N := by
    by_cases hjP : j ≤ (S₀ + 1) * srunB k
    · exact ⟨j, hjP, reach_prefix h mv hmv hj⟩
    · obtain ⟨j', hj', e⟩ := hreach j hj
      exact ⟨j', hj', by rw [e]; exact reach_prefix h mv hmv (by omega)⟩
  refine ⟨hex, ?_⟩
  intro conf' o' L' hs h0 hL
  obtain ⟨N, hN, hr⟩ := hex
  exact (hs.2 N (by rw [h0, hL]; exact hr)).trans hN

end SRun

end ZeroPlayer
end MX
