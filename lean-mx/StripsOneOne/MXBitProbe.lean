import StripsOneOne.MXHandleProbe
import StripsOneOne.MXBreakout

/-!
# Bit probe: the drop macro and the two-bit test (§47, HD round 5)

Hardness side, round 5.  Task: a bit whose pull-in router `y` has ≥ 4 states, the carry's middle
state `a` never a rest state, the handle re-released inside the active phase after the lineage
pass.  UB round 5 (`MXRevisit.lean`) showed that the only zero-player mechanism left is the
**drop** (a mirror stopped by a one-way arc inside a strongly connected part of a token digraph),
so the bit was rebuilt around drops.  Result: the first carry works and is certified on an
explicit instance; a second carry through the same bit is blocked by the invariants below.  No
exponential family.

**Formal results** (namespace `MX.BitProbe`).
* **`drop_flip`** (*drop macro*): `v = mv t` bounces at `t` (`ρ → a → s`), the mirror runs `n ≥ 1`
  steps back to `p = mv (t - n)` and stops (the stick router before `p` refuses, `mirror_oneway`),
  `p` bounces, and the re-execution runs without bounce.  Then `p` takes exactly the hole `v`
  released (`mirror_pickup`), the move at `t + 2 + 2n` is `v` re-entering `a`, and
  **`conf (t + 3 + 2n) = conf (t + 1)[p ↦ ρ]`**: the configuration is that of the end of the epoch
  *as if `p` had accepted `ρ`* (virtual chord at `p`), while the travelling hole is now the handle
  `s`, released by `v` towards its tail.  A drop is a forward exit through the bouncer's handle;
  geometrically a *lollipop*: stick `w – p`, pointer loop `p → … → v → p` with diode at `p`.
* `DropAt` (bundled drop hypotheses), **`drop_arcs`**: at a drop the loop entry `p` has the undo arc
  `σ → π` and **no arc `σ → ρ`** (`σ` its stick state, `π` its prior state, `ρ` its pick-up).
* **`drop_one_orientation`**: two drops through the same stick state `σ`: the state `p` is undone
  into at the second is never the pick-up state of the first.  In the reversed loop `p` rests on
  that pick-up state, so **a lollipop drops in one orientation only**.
* **`drop_handle_fresh`**: after a drop the pull-in router `v` *rests on its carry middle state*
  `a` (`drop_flip`), so (`fresh_handle`) any later pull-in through `a` consumes a handle released
  after the drop.  HD-8's requirement "middle state never a rest state" is impossible for
  drop-driven carries; handle re-use needs `v` moved off `a` and the tail re-activated.
* **Explicit drop** (`exI`, 6 routers, 16 states; `ex_legal`, `ex_localDet`, `ex_first`, `ex_flip`
  by `decide`): the lollipop runs the drop macro in 10 moves, ending in
  `refConf 10 = (refConf 4)[p ↦ ρ]`; **`ex_exact`**: every cheapest run from the start to that
  configuration has exactly 10 moves (`det_exact`).  The macro's hypotheses are realisable.

**Paper (ro/sec47/paths.md, HD-9, HD-10).**  Chain of lollipop bits (handle of bit `i` = edge
`{v_i, w_{i+1}}`): one pass drops every armed bit (ripple carry).  Second use of a bit: entering
the reversed loop through the same stick forces `p` to accept the return (`σ → π` by
`drop_arcs`) and the stick to refuse it (`mirror_oneway`), so `p` moves twice and bounces — a
revisit, i.e. a configuration repeat (`revisit_repeat`), or a halt; refusing the entry instead
makes the stick bounce, and that mirror un-executes the sender's drop (its re-execution uses
two-way arcs only): it halts at the sender's pick-up (`mirror_pickup` would need the stick's
refuser as mover) or undoes the pick-up too, reverting the carry.
Resetting the loop through a fourth state `d` of `v` is a pure excursion; re-arming the stick
router is a pull-in bounce whose mirror again un-executes the preceding drop unless it is
stopped at a one-way arc whose next mover is the refuser of the carry-in wire — for the
natural wiring (re-arm = the previous bit's second exit) that is the previous bit's pull-in router,
which never follows a one-way move in that epoch.  So every bit
has period one (armed → drop → reset → re-arm): no frequency division.  Open candidate: a loop
with **two entries** `p, p₂` and a stick router with two stick states, whose drops alternate the
loop's orientation (consistent with `drop_one_orientation`); its stick re-arm is the open point.
-/

namespace MX
namespace BitProbe

open SlideProbe ZeroPlayer NestProbe HandleProbe

variable {k m : ℕ}

section Drop

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The drop macro.**  Let `v = mv t` bounce at `t` after `n ≥ 1` continuations in which it does
not move, and let the mirror run back to `p = mv (t - n)` (no bounce for `n` steps).  Suppose the
mirror stops there: `p` moves again right after undoing its move (a bounce of `p` at `t + 1 + n`;
the router before `p` refused), `p` moved only once in the epoch, and the next `n` moves are no
bounces.  Then
* `p` takes exactly the hole `v` released at `t` (`mirror_pickup`): its new state is twinned with
  `v`'s pre-bounce state;
* the run re-executes the loop `p → … → v`, and the move at `t + 2 + 2n` is `v` re-entering the
  state it entered at `t`;
* **`conf (t + 3 + 2n) = conf (t + 1)[p ↦ P]`**: the configuration is that of the end of the epoch
  *as if `p` had accepted the hole `v` sent it* — a virtual chord at `p` — while the travelling
  hole is no longer the refused one but the hole `v` took in its bounce, released again towards its
  tail (the handle is exchanged for the control). -/
theorem drop_flip (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hloop : ∀ a b, I.twin a = some b → I.owner b ≠ I.owner a)
    (htwin : ∀ s, ∃ x, I.twin s = some x)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hn1 : 1 ≤ n) (hnt : n ≤ t) (hL : t + 2 + 2 * n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i))
    (hb₂ : mv (t + 2 + n) = mv (t - n))
    (hp : ∀ τ, t - n < τ → τ < t → mv τ ≠ mv (t - n))
    (hfwd₂ : ∀ i, 1 ≤ i → i ≤ n → mv (t + 2 + n + i) ≠ mv (t + 1 + n + i)) :
    I.twin (conf (t + 3 + n) (mv (t - n))) = some (conf t (mv t)) ∧
      mv (t + 2 + 2 * n) = mv t ∧
      conf (t + 3 + 2 * n) =
        Function.update (conf (t + 1)) (mv (t - n)) (conf (t + 3 + n) (mv (t - n))) := by
  set v := mv t with hvdef
  set p := mv (t - n) with hpdef
  have hpv : p ≠ v := hv (t - n) le_rfl (by omega)
  have M1 := mirror hI h hret hseq hown mv hmv (t := t) (n := n) hnt (by omega) hb hback hv hfwd
  obtain ⟨hm_n, hc_n, hs_n⟩ := M1 n le_rfl
  -- `p`'s bounce move at `t + 2 + n`
  obtain ⟨S, hoS⟩ := hmv (t + 2 + n) (by omega)
  rw [hb₂] at hoS
  have hS : conf (t + 3 + n) p = S := by
    have := conf_succ_mover h (t := t + 2 + n) (by omega) hoS
    rwa [show t + 2 + n + 1 = t + 3 + n by omega] at this
  have hownS : I.owner S = p := owner_mover h (by omega) hoS
  obtain ⟨X, hX⟩ := htwin S
  -- the bounce target is not the state `p` entered at `t - n` (no back-move)
  have hsa : S ≠ conf (t - n + 1) p := by
    intro e
    have h1 : conf (t + 1 + n) p = S := by rw [e]; exact hs_n
    refine back_move_false h hret (a := t + 1 + n) (t := t + 2 + n) (by omega) (by omega) h1 hoS ?_
    intro t' h2 h3 j x hx htx
    have ht' : t' = t + 1 + n := by omega
    subst ht'
    obtain ⟨s', hs'⟩ := hmv (t + 1 + n) (by omega)
    rw [hs'] at hx
    have hj : j = p := by rw [← (Prod.mk.inj (Option.some.inj hx)).1, hm_n]
    have hxs : x = s' := ((Prod.mk.inj (Option.some.inj hx)).2).symm
    have hownx : I.owner x = p := by
      rw [hxs, owner_mover h (by omega) hs', hm_n]
    exact hloop x S htx (by rw [hownS, hownx])
  have hpick := mirror_pickup hI h hret hseq hown mv hmv (t := t) (n := n) hn1 hnt (by omega) hb
    hback hv hfwd hoS hsa hX (by have := hloop S X hX; rwa [hownS] at this)
  refine ⟨by rw [hS, hX, ← hpick], ?_⟩
  -- the second mirror (re-execution)
  have hbp : mv (t + 1 + n + 1) = mv (t + 1 + n) := by
    rw [show t + 1 + n + 1 = t + 2 + n by omega, hb₂, hm_n]
  have M2 := mirror hI h hret hseq hown mv hmv (t := t + 1 + n) (n := n - 1) (by omega) (by omega)
    hbp
    (fun τ a b => by
      have := hfwd (τ - t - 1) (by omega) (by omega)
      rwa [show t + 1 + (τ - t - 1) = τ by omega, show t + (τ - t - 1) = τ - 1 by omega] at this)
    (fun τ a b => by
      rw [hm_n]
      obtain ⟨e1, -, -⟩ := M1 (τ - t - 1) (by omega)
      rw [show t + 1 + (τ - t - 1) = τ by omega] at e1
      rw [e1]
      exact hp _ (by omega) (by omega))
    (fun i a b => by
      have := hfwd₂ i a (by omega)
      rw [show t + 1 + n + 1 + i = t + 2 + n + i by omega]; exact this)
  obtain ⟨hm2, hc2, hs2⟩ := M2 (n - 1) le_rfl
  rw [show t + 1 + n + 1 + (n - 1) = t + 1 + 2 * n by omega,
    show t + 1 + n - (n - 1) = t + 2 by omega] at hm2
  rw [show t + 1 + n + 2 + (n - 1) = t + 2 + 2 * n by omega,
    show t + 1 + n - (n - 1) = t + 2 by omega, hm_n,
    show t + 1 + n + 2 = t + 3 + n by omega] at hc2
  rw [show t + 1 + n + 1 + (n - 1) = t + 1 + 2 * n by omega,
    show t + 1 + n - (n - 1) + 1 = t + 3 by omega,
    show t + 1 + n - (n - 1) = t + 2 by omega] at hs2
  -- the first mirror at `i = 0, 1`
  obtain ⟨hm1, hc1, -⟩ := M1 1 hn1
  obtain ⟨-, hc0, -⟩ := M1 0 (by omega)
  simp only [Nat.sub_zero, Nat.add_zero] at hc0
  set u := mv (t - 1) with hudef
  have huv : u ≠ v := hv (t - 1) (by omega) (by omega)
  have hm1' : mv (t + 2) = u := by rw [show t + 2 = t + 1 + 1 by omega]; exact hm1
  have hu3 : conf (t + 3) u = conf (t - 1) u := by
    rw [show t + 3 = t + 2 + 1 by omega, hc1, Function.update_of_ne huv]
  -- the continuation at `t + 2 + 2n`
  have hne : mv (t + 1 + 2 * n + 1) ≠ mv (t + 1 + 2 * n) := by
    have := hfwd₂ n hn1 le_rfl
    rwa [show t + 2 + n + n = t + 1 + 2 * n + 1 by omega,
      show t + 1 + n + n = t + 1 + 2 * n by omega] at this
  have hcA := cont_of_ne hI h hret hseq mv hmv (t := t + 1 + 2 * n) (by omega) hne
  rw [hm1'] at hs2
  rw [hm2, hm1', hs2, hu3, show t + 1 + 2 * n + 2 = t + 3 + 2 * n by omega,
    show t + 1 + 2 * n + 1 = t + 2 + 2 * n by omega] at hcA
  -- the continuation at `t` (inside the epoch)
  have hne' : mv (t - 1 + 1) ≠ mv (t - 1) := by
    have := hback t (by omega) le_rfl
    rwa [show t - 1 + 1 = t by omega]
  have hcB := cont_of_ne hI h hret hseq mv hmv (t := t - 1) (by omega) hne'
  rw [show t - 1 + 2 = t + 1 by omega, show t - 1 + 1 = t by omega] at hcB
  have hstate : conf (t + 3 + 2 * n) (mv (t + 2 + 2 * n)) = conf (t + 1) v := by
    have e := hI _ _ hcA
    rw [hI _ _ hcB] at e
    exact (Option.some.inj e).symm
  have hW : mv (t + 2 + 2 * n) = v := by
    have e1 := hown (t + 3 + 2 * n) (by omega) (mv (t + 2 + 2 * n))
    rw [hstate, hown (t + 1) (by omega)] at e1
    exact e1.symm
  refine ⟨hW, ?_⟩
  have hst := conf_step h mv hmv (t := t + 2 + 2 * n) (by omega)
  rw [show t + 2 + 2 * n + 1 = t + 3 + 2 * n by omega] at hst
  rw [hst, hstate, hW, hc2, hc0, Function.update_comm hpv, Function.update_idem]
  have hst0 := conf_step h mv hmv (t := t) (by omega)
  rw [← hst0]

/-- A **drop** at time `t` with mirror length `n`: `v = mv t` bounces at `t` after `n ≥ 1`
continuations in which it does not move, the mirror runs `n` steps back to `p = mv (t - n)`
without bounce, and `p` moves again right after undoing its move (it bounces at `t + 1 + n`). -/
structure DropAt (L : ℕ) (mv : ℕ → Fin k) (t n : ℕ) : Prop where
  one_le : 1 ≤ n
  le_t : n ≤ t
  lt_L : t + 2 + n < L
  bnc : mv (t + 1) = mv t
  back : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1)
  idle : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t
  fwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i)
  bnc₂ : mv (t + 2 + n) = mv (t - n)

/-- **The loop entry reads one orientation.**  At a drop (`DropAt`), let `p = mv (t - n)` be the
router whose move the mirror undid last, `σ = conf (t - n + 1) p` the state it had entered (from
the stick), `π = conf (t - n) p` its state before, and `S = conf (t + 3 + n) p` the state it bounces
into (twinned with `v`'s pre-bounce state, `drop_flip`).  Then `D_p` has the arc `σ → π` and **no
arc `σ → S`**. -/
theorem drop_arcs (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hloop : ∀ a b, I.twin a = some b → I.owner b ≠ I.owner a)
    (htwin : ∀ s, ∃ x, I.twin s = some x)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hd : DropAt L mv t n) :
    I.edge (conf (t - n + 1) (mv (t - n))) (conf (t - n) (mv (t - n))) ∧
      ¬ I.edge (conf (t - n + 1) (mv (t - n))) (conf (t + 3 + n) (mv (t - n))) := by
  obtain ⟨hn1, hnt, hL, hb, hback, hv, hfwd, hb₂⟩ := hd
  set v := mv t with hvdef
  set p := mv (t - n) with hpdef
  have hpv : p ≠ v := hv (t - n) le_rfl (by omega)
  obtain ⟨hm_n, hc_n, hs_n⟩ :=
    mirror hI h hret hseq hown mv hmv (t := t) (n := n) hnt (by omega) hb hback hv hfwd n le_rfl
  obtain ⟨π', hoπ⟩ := hmv (t + 1 + n) (by omega)
  rw [hm_n] at hoπ
  have hπ : conf (t + 2 + n) p = π' := by
    have := conf_succ_mover h (t := t + 1 + n) (by omega) hoπ
    rwa [show t + 1 + n + 1 = t + 2 + n by omega] at this
  have hπ' : π' = conf (t - n) p := by
    rw [← hπ, hc_n, Function.update_of_ne hpv]
  obtain ⟨S, hoS⟩ := hmv (t + 2 + n) (by omega)
  rw [hb₂] at hoS
  have hS : conf (t + 3 + n) p = S := by
    have := conf_succ_mover h (t := t + 2 + n) (by omega) hoS
    rwa [show t + 2 + n + 1 = t + 3 + n by omega] at this
  have hstep := h (t + 1 + n) (by omega)
  rw [hoπ] at hstep
  refine ⟨?_, ?_⟩
  · have := hstep.1.1
    rwa [hs_n, hπ'] at this
  · have hoS' : o (t + 1 + n + 1) = some (p, S) := by
      rw [show t + 1 + n + 1 = t + 2 + n by omega]; exact hoS
    have hne := (no_double_return h hret (by omega) hoπ hoS').2
    have hfree : ¬ FreeSt I π' := by
      intro hf
      obtain ⟨x, hx⟩ := htwin π'
      exact hloop π' x hx (hf x hx)
    have := bounce_gap h hret (t := t + 1 + n) (by omega) (hseq _ (by omega)) hoπ hoS' hne hfree
    rw [hs_n, ← hS] at this; exact this

/-- **A lollipop drops in one orientation only.**  Two drops through the same loop entry `p` from
the same stick state `σ`: the state `p` is undone into at the second drop is never the state `S₁`
it bounced into at the first one.  (In the reversed orientation of the loop, `p` rests on `S₁`
— pointing at the first bouncer — and would have to be undone into it; `drop_arcs` forbids the arc
`σ → S₁`.)  So a loop entered through a fixed stick reads its orientation: one orientation drops
(forward exit through the bouncer's handle), the other cannot. -/
theorem drop_one_orientation (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hloop : ∀ a b, I.twin a = some b → I.owner b ≠ I.owner a)
    (htwin : ∀ s, ∃ x, I.twin s = some x)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t₁ n₁ t₂ n₂ : ℕ} (hd₁ : DropAt L mv t₁ n₁) (hd₂ : DropAt L mv t₂ n₂)
    (hσ : conf (t₂ - n₂ + 1) (mv (t₂ - n₂)) = conf (t₁ - n₁ + 1) (mv (t₁ - n₁))) :
    conf (t₂ - n₂) (mv (t₂ - n₂)) ≠ conf (t₁ + 3 + n₁) (mv (t₁ - n₁)) := by
  intro e
  have a₁ := (drop_arcs hI h hret hseq hown hloop htwin mv hmv hd₁).2
  have a₂ := (drop_arcs hI h hret hseq hown hloop htwin mv hmv hd₂).1
  rw [hσ, e] at a₂
  exact a₁ a₂

/-- **After a drop the pull-in router rests on its carry middle state.**  In the situation of
`drop_flip`, the bouncer `v` sits at `t + 3 + 2n` on the state `a = conf (t + 1) v` it passed
through at its bounce (`ρ → a → s`).  Hence (`fresh_handle`) any later pull-in bounce of `v`
through the same middle state `a` consumes a hole released **after** the drop: a handle can be
re-used for a second carry only if its tail region is active again after the drop. -/
theorem drop_handle_fresh (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hloop : ∀ a b, I.twin a = some b → I.owner b ≠ I.owner a)
    (htwin : ∀ s, ∃ x, I.twin s = some x)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hn1 : 1 ≤ n) (hnt : n ≤ t) (hL : t + 2 + 2 * n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i))
    (hb₂ : mv (t + 2 + n) = mv (t - n))
    (hp : ∀ τ, t - n < τ → τ < t → mv τ ≠ mv (t - n))
    (hfwd₂ : ∀ i, 1 ≤ i → i ≤ n → mv (t + 2 + n + i) ≠ mv (t + 1 + n + i))
    {z : Fin k} {s x : Fin m} {e d τ : ℕ} (hτL : τ < L) (hed : e ≤ d) (h1τ : 1 ≤ τ)
    (hent : o e = some (z, x)) (htw : I.twin s = some x) (hsy : I.owner s = mv t)
    (hzx : ∀ t', d < t' → t' ≤ τ → conf t' z ≠ x)
    (hys : ∀ t', e < t' → t' ≤ τ → conf t' (mv t) ≠ s)
    (hot₁ : o (τ - 1) = some (mv t, conf (t + 1) (mv t))) (hot : o τ = some (mv t, s))
    (hτ : t + 3 + 2 * n < τ) : t + 3 + 2 * n ≤ d := by
  obtain ⟨-, -, hc⟩ := drop_flip hI h hret hseq hown hloop htwin mv hmv hn1 hnt hL hb hback hv
    hfwd hb₂ hp hfwd₂
  have hpv : mv (t - n) ≠ mv t := hv (t - n) le_rfl (by omega)
  have hrest : conf (t + 3 + 2 * n) (mv t) = conf (t + 1) (mv t) := by
    rw [hc, Function.update_of_ne (Ne.symm hpv)]
  by_contra hlt
  push Not at hlt
  exact fresh_handle hI h hseq hown hτL hed h1τ hent htw hsy hzx hys hot₁ hot (t + 3 + 2 * n)
    hlt hτ hrest

end Drop

/-! ### An explicit drop (certified by `decide` and `det_exact`)

Six routers `x' = 0, w = 1, p = 2, r = 3, v = 4, z = 5`; eight adjacencies, each a pair of twin
states `2e, 2e + 1`: `e₀ = {x', w}` (states 0, 1), `σ = {w, p}` (2, 3), `π = {p, r}` (4, 5),
`a = {r, v}` (6, 7), `ρ = {v, p}` (8, 9), `s = {v, z}` (10, 11), `{x', p}` (12, 13),
`{z, r}` (14, 15).  Arcs: `w : σ → e₀` (one-way stick), `p : π → σ, σ → π, π → ρ` (no `σ → ρ`:
diode), `r : a ↔ π`, `v : ρ → a, a ↔ s` (no `ρ → s`).  Start: pointer loop `p → r → v → p`, `w`
on the stick `σ`, holes `e₀` (control) and `s` (handle at `v`).  The run is the drop macro with
`t = 3`, `n = 2`: `w` enters `e₀`; `p, r, v` go round the loop; `p` refuses `ρ`; `v` bounces into
`s`; `r, p` undo; `w` refuses `σ`; `p` picks up `ρ`; `r` re-executes; `v` re-enters `a` and releases
`s` to `z`.  Final configuration = configuration after step 3 with `p ↦ ρ` (`drop_flip`). -/

/-- Owners of the 16 states. -/
def exOwner : List (Fin 6) := [0, 1, 1, 2, 2, 3, 3, 4, 4, 2, 4, 5, 0, 2, 5, 3]

/-- Arcs of the token digraphs. -/
def exArcs : List (Fin 16 × Fin 16) :=
  [(2, 1), (4, 3), (3, 4), (4, 9), (6, 5), (5, 6), (8, 7), (7, 10), (10, 7)]

/-- The lollipop instance. -/
abbrev exI : Inst 6 16 where
  owner := fun s => exOwner.getD s.val 0
  twin := fun s => some (if s.val % 2 = 0 then s + 1 else s - 1)
  edge := fun a b => (a, b) ∈ exArcs

/-- Start configuration. -/
def exStart : List (Fin 16) := [12, 2, 4, 6, 8, 14]

/-- Start configuration as a function. -/
def exC₀ : Conf 6 16 := fun i => exStart.getD i.val 0

/-- The reference moves. -/
def exRef : ℕ → Fin 6 × Fin 16
  | 0 => (1, 1) | 1 => (2, 3) | 2 => (3, 5) | 3 => (4, 7) | 4 => (4, 10)
  | 5 => (3, 6) | 6 => (2, 4) | 7 => (2, 9) | 8 => (3, 5) | _ => (4, 7)

instance exCanMove_dec (c : Conf 6 16) (i : Fin 6) (s : Fin 16) : Decidable (exI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

lemma ex_localDet_iff (j : ℕ) : LocalDet exI exC₀ exRef j ↔
    ∀ i s, exI.CanMove (refConf exC₀ exRef j) i s → (i, s) ≠ exRef j →
      ∃ j' < j + 1, refConf exC₀ exRef j' i = s ∧
        ∀ j'' < j, j' ≤ j'' → exI.twin (exRef j'').2 ≠ some s := by
  unfold LocalDet
  constructor
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩

instance ex_localDet_dec (j : ℕ) : Decidable (LocalDet exI exC₀ exRef j) :=
  decidable_of_iff _ (ex_localDet_iff j).symm

theorem ex_legal : ∀ j < 10, exI.CanMove (refConf exC₀ exRef j) (exRef j).1 (exRef j).2 := by
  decide

theorem ex_localDet : ∀ j < 10, LocalDet exI exC₀ exRef j := by decide

theorem ex_first : ∀ j < 10, refConf exC₀ exRef j ≠ refConf exC₀ exRef 10 := by decide

/-- The end of the explicit drop is the configuration after step 3 (`t + 1 = 4`) with `p` moved to
`ρ` (state 9): `drop_flip` on the instance. -/
theorem ex_flip : refConf exC₀ exRef 10 = Function.update (refConf exC₀ exRef 4) 2 9 := by
  decide

/-- **The explicit drop is forced**: every cheapest run from the start to the end configuration of
the drop has exactly `10` moves (`det_exact`). -/
theorem ex_exact {conf : ℕ → Conf 6 16} {o : ℕ → Option (Fin 6 × Fin 16)} {L : ℕ}
    (hs : IsShortest exI conf o L) (h0 : conf 0 = exC₀)
    (hend : conf L = refConf exC₀ exRef 10) : nMoves o L = 10 :=
  det_exact hs h0 ex_localDet ex_legal hend ex_first

end BitProbe
end MX

#print axioms MX.BitProbe.drop_flip
#print axioms MX.BitProbe.drop_one_orientation
#print axioms MX.BitProbe.drop_handle_fresh
#print axioms MX.BitProbe.ex_exact
