import StripsOneOne.MXBounceBound

/-!
# Nest probe: closed regions, frozen routers, pull-ins and handles (§47, hardness path, round 3)

Hardness side of the zero-player question (`MXSlideProbe`: an exponential lower bound is a
zero-player hole system with an exponentially long injective prefix; `MXZeroPlayer`,
`MXBounceBound`: such a run is epochs separated by bounces, `B ≤ (F + 1)(ℓ + k + 1)` with `F` the
breakouts).  A counter needs *nested slow levels*: regions that are frozen and revived many
times.  This file pins down exactly how a frozen region can be revived.

**Formal results** (namespace `MX.NestProbe`).
* `PtrClosed I c S`: every router of `S` points into `S`; `ptrClosed_update`.
* **`closed_run`**: if `S` is pointer-closed after the move at `p` and contains both endpoints of
  the travelling hole, it stays pointer-closed and contains every mover as long as every step is
  a continuation or a bounce whose new pointer lies in `S`.  **`frozen_outside`**: routers outside
  `S` keep their state.  Taking `S` = the forward pointer reach of the two endpoints (the spine):
  *a cycle flip (a continuation) can never re-enable a parked hole heading a router off the
  spine* — the question of UB-7.
* **`pull_in`** (zero-player): a router outside `S` moves only after a bounce that re-points its
  router outside `S` (consumes a hole whose far end lies outside).
* **`handle_old`**: the first such bounce consumes a *handle*: a hole `{y, z}` (`y ∈ S`, `z ∉ S`)
  that was free on `z`'s side since `p` and on `y`'s side since `p + 1`; `z` has not moved since
  `p`.
* **`parked_by_bounce`**: a hole consumed later than immediately after its release was released by
  the first move of a bounce (its refused edge).
* **`no_handle_frozen`**: if at `p` no boundary state of an outside router is a never-used hole
  and no outside router's last departure from a boundary state was the first move of a bounce,
  then **no router outside `S` ever moves again**.  This kills UB-7's diode toggle reset formally
  (the routers of the opened cycle were last passed by continuations) and every design whose
  pushed-out region was last traversed without a refusal on its boundary.
* **`star_bounce`**: a bounce of a star router goes petal → hub → petal.

**Paper (ro/sec47/paths.md, HD-5, HD-6).**
* *Double call is a mirror.*  In zero-player mode a second call into a callee, started by a
  bounce at the caller's turnaround router, is (`mirror`) the move-by-move reversal of the last
  epoch of the first call: it runs back to the deepest bounce of the first call, not into a fresh
  copy of the callee.  Hanoi/Gray recursions `R_n = R_{n−1} X R_{n−1}` therefore cannot be
  realised by re-calling; the only fresh work comes from breakouts (lineage passes) and pull-ins.
* *Star-only systems*: routers alternate hub/petal arrivals (up/down); a down-going hole crossing a
  petal–petal edge is the only place a refusal can be resolved by a bounce; an up-going refusal
  halts the run.
* *Resettable bits need regenerated handles*: every revival of a frozen region consumes a handle,
  i.e. the refused edge of a bounce of one of its routers that happened while the region was
  active and whose head stayed on the spine; a counter must create such a handle in every active
  phase of every bit.  No such design is known; no exponential family is known.
* *Intra-token choices* cannot help a `det_exact` certificate (zero-player runs have none); a
  lower bound with choices must bound all runs (NCL style), which HD-1/HD-3 found blocked by
  weight one and gain = slack.
-/

namespace MX
namespace NestProbe

open SlideProbe ZeroPlayer

variable {k m : ℕ}

/-- `S` is **pointer-closed** at `c`: every router of `S` points at a router of `S`. -/
def PtrClosed (I : Inst k m) (c : Conf k m) (S : Finset (Fin k)) : Prop :=
  ∀ y ∈ S, holeTg I c y ∈ S

/-- Re-pointing one router of a closed set into the set keeps it closed. -/
lemma ptrClosed_update {I : Inst k m} {c : Conf k m} {S : Finset (Fin k)} (hc : PtrClosed I c S)
    {y : Fin k} {s : Fin m} (hy : holeTg I (Function.update c y s) y ∈ S) :
    PtrClosed I (Function.update c y s) S := by
  intro x hx
  by_cases hxy : x = y
  · subst hxy; exact hy
  · have : holeTg I (Function.update c y s) x = holeTg I c x := by
      unfold holeTg; rw [Function.update_of_ne hxy]
    rw [this]; exact hc x hx

section Closed

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Closed regions.**  Let every step of `[p, q)` be a move of `mv t`, and let every step after
the first be either a *continuation* (the mover enters the twin of the state the previous mover
left) or a *bounce* (the previous mover moves again) whose new pointer stays in `S`.  If `S` is
pointer-closed after the first move and contains the first mover and its old target (the two
endpoints of the travelling hole), then `S` stays pointer-closed and contains every mover. -/
theorem closed_run (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ} (hqL : q ≤ L)
    (mv : ℕ → Fin k) (hmv : ∀ t, p ≤ t → t < q → ∃ s, o t = some (mv t, s))
    (S : Finset (Fin k))
    (hstep : ∀ t, p ≤ t → t + 1 < q →
      I.twin (conf (t + 2) (mv (t + 1))) = some (conf t (mv t)) ∨
        (mv (t + 1) = mv t ∧ holeTg I (conf (t + 2)) (mv t) ∈ S))
    (hS1 : PtrClosed I (conf (p + 1)) S) (hS2 : mv p ∈ S)
    (hS3 : holeTg I (conf p) (mv p) ∈ S) :
    ∀ t, p + 1 ≤ t → t ≤ q →
      PtrClosed I (conf t) S ∧ mv (t - 1) ∈ S ∧ holeTg I (conf (t - 1)) (mv (t - 1)) ∈ S := by
  intro t hpt
  induction t, hpt using Nat.le_induction with
  | base => intro _; simpa using ⟨hS1, hS2, hS3⟩
  | succ t hpt ih =>
    intro htq
    obtain ⟨hcl, hm, hg⟩ := ih (by omega)
    obtain ⟨s, hot⟩ := hmv t (by omega) (by omega)
    have hc1 : conf (t + 1) = Function.update (conf t) (mv t) s := by
      have := h t (by omega); rw [hot] at this; exact this.2
    have hsucc : t + 1 - 1 = t := by omega
    rw [hsucc]
    -- the step at `t` relative to `t - 1`
    have hst := hstep (t - 1) (by omega) (by omega)
    rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at hst
    rcases hst with hcont | ⟨hb, hin⟩
    · -- continuation: `mv t` is the old target of `mv (t - 1)` and now points back at it
      have hmt : mv t = holeTg I (conf (t - 1)) (mv (t - 1)) := by
        have e := hI _ _ hcont
        rw [holeTg_eq e, conf_succ_mover h (by omega) hot, owner_mover h (by omega) hot]
      have hmtS : mv t ∈ S := hmt ▸ hg
      refine ⟨?_, hmtS, hcl _ hmtS⟩
      rw [hc1]
      apply ptrClosed_update hcl
      rw [← hc1, holeTg_eq hcont, hown (t - 1) (by omega)]
      exact hm
    · have hmtS : mv t ∈ S := hb ▸ hm
      refine ⟨?_, hmtS, hcl _ hmtS⟩
      rw [hc1]
      apply ptrClosed_update hcl
      rw [← hc1, hb]; exact hin

/-- Under the hypotheses of `closed_run`, every mover of `[p, q)` lies in `S`, so routers outside
`S` keep their state throughout `[p, q]`. -/
theorem frozen_outside (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ} (hqL : q ≤ L)
    (mv : ℕ → Fin k) (hmv : ∀ t, p ≤ t → t < q → ∃ s, o t = some (mv t, s))
    (S : Finset (Fin k))
    (hstep : ∀ t, p ≤ t → t + 1 < q →
      I.twin (conf (t + 2) (mv (t + 1))) = some (conf t (mv t)) ∨
        (mv (t + 1) = mv t ∧ holeTg I (conf (t + 2)) (mv t) ∈ S))
    (hS1 : PtrClosed I (conf (p + 1)) S) (hS2 : mv p ∈ S)
    (hS3 : holeTg I (conf p) (mv p) ∈ S) :
    (∀ t, p ≤ t → t < q → mv t ∈ S) ∧
      ∀ w, w ∉ S → ∀ t, p ≤ t → t ≤ q → conf t w = conf p w := by
  have hcr := closed_run hI h hown hqL mv hmv S hstep hS1 hS2 hS3
  have hin : ∀ t, p ≤ t → t < q → mv t ∈ S := by
    intro t h1 h2
    have := (hcr (t + 1) (by omega) (by omega)).2.1
    rwa [show t + 1 - 1 = t by omega] at this
  refine ⟨hin, ?_⟩
  intro w hw t h1 h2
  refine conf_const h h1 (by omega) ?_
  intro τ hτ1 hτ2 s hos
  obtain ⟨s', hos'⟩ := hmv τ hτ1 (by omega)
  rw [hos'] at hos
  have hwm : mv τ = w := (Prod.mk.inj (Option.some.inj hos)).1
  exact hw (hwm ▸ hin τ hτ1 (by omega))

/-- **Pull-in (zero-player form).**  In a zero-player run of moves with the return property,
let `S` be pointer-closed after the move at `p` and contain both endpoints of the hole travelling
at `p`.  If a router `w ∉ S` moves at some time `τ ≥ p`, then before that some *bounce* re-pointed
its router outside `S`: there is `t ≥ p` with `t + 1 ≤ τ`, `mv (t + 1) = mv t` and the new target
`holeTg (conf (t + 2)) (mv t) ∉ S`.  Continuations (in particular every cycle flip) never wake a
router outside a pointer-closed region; only a bounce consuming a hole whose far end lies outside
(a *pull-in* through a *handle*) does. -/
theorem pull_in (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {p τ : ℕ} (hpτ : p ≤ τ)
    (hτL : τ < L) (S : Finset (Fin k)) (hS1 : PtrClosed I (conf (p + 1)) S) (hS2 : mv p ∈ S)
    (hS3 : holeTg I (conf p) (mv p) ∈ S) {w : Fin k} (hw : w ∉ S) (hτ : mv τ = w) :
    ∃ t, p ≤ t ∧ t + 1 ≤ τ ∧ mv (t + 1) = mv t ∧ holeTg I (conf (t + 2)) (mv t) ∉ S := by
  by_contra hno
  push Not at hno
  have hstep : ∀ t, p ≤ t → t + 1 < τ + 1 →
      I.twin (conf (t + 2) (mv (t + 1))) = some (conf t (mv t)) ∨
        (mv (t + 1) = mv t ∧ holeTg I (conf (t + 2)) (mv t) ∈ S) := by
    intro t h1 h2
    obtain ⟨s₀, hot⟩ := hmv t (by omega)
    obtain ⟨s₁, hot'⟩ := hmv (t + 1) (by omega)
    rcases seq_step hI h hret (by omega) (hseq t (by omega)) hot hot' with e | hc
    · exact Or.inr ⟨e, hno t h1 (by omega) e⟩
    · left
      rw [show t + 2 = t + 1 + 1 by omega, conf_succ_mover h (by omega) hot']
      exact hc
  have := (frozen_outside hI h hown (q := τ + 1) (by omega) mv
    (fun t _ h2 => hmv t (by omega)) S hstep hS1 hS2 hS3).1 τ hpτ (by omega)
  exact hw (hτ ▸ this)

/-- **Handles are old.**  In the situation of `pull_in`, take the *first* bounce that re-points
outside `S` (at `t₀, t₀ + 1`, router `y = mv t₀`, new target `z ∉ S`).  Then `z` has not moved
since `p`, and at time `p` it already did not sit on the twin of `y`'s new state: the hole `{y, z}`
consumed by the pull-in was free on `z`'s side throughout `[p, t₀ + 1]`, and on `y`'s side
throughout `[p + 1, t₀ + 1]` (a router of the closed region never points outside).  A frozen
region is woken only through a hole it left behind before it froze. -/
theorem handle_old (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {p τ : ℕ} (hpτ : p ≤ τ)
    (hτL : τ < L) (S : Finset (Fin k)) (hS1 : PtrClosed I (conf (p + 1)) S) (hS2 : mv p ∈ S)
    (hS3 : holeTg I (conf p) (mv p) ∈ S) {w : Fin k} (hw : w ∉ S) (hτ : mv τ = w) :
    ∃ t₀, p ≤ t₀ ∧ t₀ + 1 ≤ τ ∧ mv (t₀ + 1) = mv t₀ ∧ mv t₀ ∈ S ∧
      ∃ x, I.twin (conf (t₀ + 2) (mv t₀)) = some x ∧ I.owner x ∉ S ∧
        (∀ t, p ≤ t → t ≤ t₀ + 1 → conf t (I.owner x) = conf p (I.owner x) ∧
          conf t (I.owner x) ≠ x) ∧
        ∀ t, p + 1 ≤ t → t ≤ t₀ + 1 → conf t (mv t₀) ≠ conf (t₀ + 2) (mv t₀) := by
  classical
  have hex := pull_in hI h hret hseq hown mv hmv hpτ hτL S hS1 hS2 hS3 hw hτ
  let P : ℕ → Prop := fun t =>
    p ≤ t ∧ t + 1 ≤ τ ∧ mv (t + 1) = mv t ∧ holeTg I (conf (t + 2)) (mv t) ∉ S
  have hP : ∃ t, P t := hex
  set t₀ := Nat.find hP with ht₀
  obtain ⟨h1, h2, h3, h4⟩ : P t₀ := Nat.find_spec hP
  have hmin : ∀ t, t < t₀ → ¬ P t := fun t ht => Nat.find_min hP ht
  -- before `t₀` every step is a continuation or a bounce re-pointing inside `S`
  have hstep : ∀ t, p ≤ t → t + 1 < t₀ + 1 →
      I.twin (conf (t + 2) (mv (t + 1))) = some (conf t (mv t)) ∨
        (mv (t + 1) = mv t ∧ holeTg I (conf (t + 2)) (mv t) ∈ S) := by
    intro t a1 a2
    obtain ⟨u₀, hu₀⟩ := hmv t (by omega)
    obtain ⟨u₁, hu₁⟩ := hmv (t + 1) (by omega)
    rcases seq_step hI h hret (by omega) (hseq t (by omega)) hu₀ hu₁ with e | hc
    · exact Or.inr ⟨e, by by_contra hn; exact hmin t (by omega) ⟨a1, by omega, e, hn⟩⟩
    · left; rw [show t + 2 = t + 1 + 1 by omega, conf_succ_mover h (by omega) hu₁]; exact hc
  obtain ⟨hin, hfz⟩ := frozen_outside (q := t₀ + 1) hI h hown (by omega) mv
    (fun t _ h2 => hmv t (by omega)) S hstep hS1 hS2 hS3
  have hyS : mv t₀ ∈ S := hin t₀ h1 (by omega)
  -- the second move of the bounce
  obtain ⟨s₁, hot'⟩ := hmv (t₀ + 1) (by omega)
  have hc2 : conf (t₀ + 2) (mv t₀) = s₁ := by
    rw [← h3, show t₀ + 2 = t₀ + 1 + 1 by omega]; exact conf_succ_mover h (by omega) hot'
  have hst := h (t₀ + 1) (by omega)
  rw [hot'] at hst
  cases htw : I.twin s₁ with
  | none =>
    exfalso; apply h4
    have : holeTg I (conf (t₀ + 2)) (mv t₀) = mv t₀ := by simp [holeTg, hc2, htw]
    rw [this]; exact hyS
  | some x =>
    have hzx : holeTg I (conf (t₀ + 2)) (mv t₀) = I.owner x := holeTg_eq (by rw [hc2, htw])
    have hzS : I.owner x ∉ S := by rw [← hzx]; exact h4
    refine ⟨t₀, h1, h2, h3, hyS, x, by rw [hc2, htw], hzS, ?_, ?_⟩
    swap
    · intro t a1 a2 hyt
      have hcl := (closed_run hI h hown (q := t₀ + 1) (by omega) mv
        (fun t _ h2 => hmv t (by omega)) S hstep hS1 hS2 hS3 t a1 a2).1
      have := hcl _ hyS
      rw [holeTg_eq (by rw [hyt, hc2, htw])] at this
      exact hzS this
    intro t a1 a2
    refine ⟨hfz _ hzS t a1 a2, ?_⟩
    intro hx
    have hne : I.owner x ≠ mv (t₀ + 1) := by
      intro e; apply hzS; rw [e, h3]; exact hyS
    apply hst.1.2.2 (I.owner x) hne
    rw [htw, hfz _ hzS (t₀ + 1) (by omega) le_rfl, ← hfz _ hzS t a1 a2, hx]

/-- **Parked holes are made by bounces.**  In a zero-player run with the return property, let
`y` enter `s` at `τ`, where `s` is twinned with `x` of `z ≠ y`, and let `d < τ` be the last
departure of `z` from `x` (`z` on `x` at `d`, never on `x` during `(d, τ]`).  Unless the entry is
the immediate continuation (`τ = d + 1`), `z` moved again at `d + 1`: the hole was released by the
first move of a bounce of `z` (its refused edge).  So the handle of a pull-in (`handle_old`) is
either a hole its tail never occupied, or the refused edge of a bounce of the tail; in particular
a frozen router whose last move was followed by a continuation (e.g. a router passed by a cycle
flip) can never be the tail of a handle. -/
theorem parked_by_bounce (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t) {y z : Fin k} {s x : Fin m} {d τ : ℕ}
    (hτL : τ < L) (hdτ : d + 1 < τ) (hot : o τ = some (y, s)) (htw : I.twin s = some x)
    (hzx : I.owner x = z) (hyz : y ≠ z) (hd : conf d z = x)
    (hafter : ∀ t, d < t → t ≤ τ → conf t z ≠ x) (hmv1 : o (d + 1) ≠ none) :
    ∃ s', o (d + 1) = some (z, s') := by
  -- `z` moves at `d`
  obtain ⟨s₀, hod⟩ : ∃ s₀, o d = some (z, s₀) := by
    by_contra hno
    push Not at hno
    exact hafter (d + 1) (by omega) (by omega)
      (by rw [conf_succ_other h (by omega) hno, hd])
  cases hod' : o (d + 1) with
  | none => exact absurd hod' hmv1
  | some p' =>
    obtain ⟨i, s'⟩ := p'
    rcases seq_step hI h hret (by omega) (hseq d (by omega)) hod hod' with e | hc
    · exact ⟨s', by rw [e]⟩
    · exfalso
      -- `i` entered the twin of `x`, i.e. `s`, so `i = y`
      have hd1 : conf d z = x := hd
      rw [hd1] at hc
      have hs' : s' = s := by
        have e := hI _ _ hc
        rw [hI _ _ htw] at e
        exact (Option.some.inj e).symm
      subst hs'
      have hiy : i = y := by
        rw [← owner_mover h (by omega) hod', owner_mover h (by omega) hot]
      subst hiy
      refine back_move_false h hret (a := d + 2) (t := τ) (by omega) hτL
        (by rw [show d + 2 = d + 1 + 1 by omega]; exact conf_succ_mover h (by omega) hod') hot ?_
      intro t' h1 h2 j w hw htw'
      have hwx : w = x := by
        have e := hI _ _ htw'
        rw [htw] at e
        exact (Option.some.inj e).symm
      subst hwx
      have hjz : j = z := by rw [← hzx, owner_mover h (by omega) hw]
      subst hjz
      exact hafter (t' + 1) (by omega) (by omega) (conf_succ_mover h (by omega) hw)

/-- **No handle, no revival.**  Zero-player run of moves with the return property; `S` is
pointer-closed after the move at `p` and contains both endpoints of the travelling hole.  Assume
that the boundary of `S` carries no *handle* at time `p`: for every router `z ∉ S` and every
state `x` of `z` twinned with a state of a router of `S`,
* (`hocc`) `z` sat on `x` at some time `≤ p` (no never-used boundary hole), and
* (`hnoH`) the last departure of `z` from `x` before `p` was not followed by another move of `z`
  (it was not the first move of a bounce, e.g. `z` was passed by a cycle flip).
Then no router outside `S` ever moves after `p`.  In particular a region pushed out by a carry
whose routers were last passed by continuations (UB-7's diode toggle: the opened cycle) is dead
forever: a resettable bit must leave a refused edge on its boundary when it freezes. -/
theorem no_handle_frozen (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {p : ℕ}
    (S : Finset (Fin k)) (hS1 : PtrClosed I (conf (p + 1)) S) (hS2 : mv p ∈ S)
    (hS3 : holeTg I (conf p) (mv p) ∈ S)
    (hocc : ∀ z, z ∉ S → ∀ x s, I.owner x = z → I.twin x = some s → I.owner s ∈ S →
      ∃ a ≤ p, conf a z = x)
    (hnoH : ∀ z, z ∉ S → ∀ x s, I.owner x = z → I.twin x = some s → I.owner s ∈ S →
      ∀ d, d < p → conf d z = x → (∀ t, d < t → t ≤ p → conf t z ≠ x) →
        ∀ s', o (d + 1) ≠ some (z, s')) :
    ∀ τ, p ≤ τ → τ < L → mv τ ∈ S := by
  intro τ hpτ hτL
  by_contra hw
  obtain ⟨t₀, h1, h2, h3, hyS, x, htw, hzS, hfz, -⟩ :=
    handle_old hI h hret hseq hown mv hmv hpτ hτL S hS1 hS2 hS3 hw rfl
  obtain ⟨s₁, hot'⟩ := hmv (t₀ + 1) (by omega)
  have hc2 : conf (t₀ + 2) (mv t₀) = s₁ := by
    rw [← h3, show t₀ + 2 = t₀ + 1 + 1 by omega]; exact conf_succ_mover h (by omega) hot'
  rw [hc2] at htw
  rw [h3] at hot'
  have htw' : I.twin x = some s₁ := hI _ _ htw
  have hs₁ : I.owner s₁ = mv t₀ := owner_mover h (by omega) hot'
  obtain ⟨a, hap, ha⟩ := hocc _ hzS x s₁ rfl htw' (by rw [hs₁]; exact hyS)
  have hpne : conf p (I.owner x) ≠ x := (hfz p le_rfl (by omega)).2
  obtain ⟨d, hd1, hd2, hd3, hd4⟩ := last_departure ha p hap hpne
  have hafter : ∀ t, d < t → t ≤ t₀ + 1 → conf t (I.owner x) ≠ x := by
    intro t a1 a2
    rcases Nat.lt_or_ge t (p + 1) with hlt | hge
    · exact hd4 t a1 (by omega)
    · exact (hfz t (by omega) a2).2
  have hyz : mv t₀ ≠ I.owner x := fun e => hzS (e ▸ hyS)
  obtain ⟨s', hs'⟩ := parked_by_bounce hI h hret hseq (by omega) (by omega) hot' htw rfl hyz hd3
    hafter (by obtain ⟨u, hu⟩ := hmv (d + 1) (by omega); rw [hu]; simp)
  exact hnoH _ hzS x s₁ rfl htw' (by rw [hs₁]; exact hyS) d hd2 hd3 hd4 s' hs'

/-- **Star bounces go petal → hub → petal.**  If every arc of `z` touches the hub `e` (no loops),
a bounce of `z` (two consecutive moves `σ → a → s`) has `a = e` and `σ, s ≠ e`: the travelling
hole arrives on the hub wire and the parked hole is picked up on a petal.  With `bounce_gap` the
refused edge (`σ`) is a petal, and the refusing neighbour refuses a petal arrival, so in a
star-only system every refused edge is petal–petal (cf. UB-6). -/
theorem star_bounce {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hret : RetProp I conf o L) (hloop : ∀ s, ¬ I.edge s s)
    {z : Fin k} {e : Fin m} (hhub : ∀ x y, I.owner y = z → I.edge x y → x = e ∨ y = e)
    {t : ℕ} (htL : t + 1 < L) {a s : Fin m} (hot : o t = some (z, a))
    (hot' : o (t + 1) = some (z, s)) : a = e ∧ conf t z ≠ e ∧ s ≠ e := by
  obtain ⟨hn1, hn2⟩ := no_double_return h hret htL hot hot'
  have h1 := h t (by omega)
  rw [hot] at h1
  have h2 := h (t + 1) htL
  rw [hot'] at h2
  have e1 := hhub _ _ h1.1.2.1 h1.1.1
  have hed2 : I.edge a s := by have := h2.1.1; rwa [conf_succ_mover h (by omega) hot] at this
  have e2 := hhub _ _ h2.1.2.1 hed2
  rcases e1 with e1 | e1
  · rcases e2 with e2 | e2
    · refine ⟨e2, ?_, ?_⟩
      · intro hc; apply hloop a; have := h1.1.1; rwa [hc, ← e2] at this
      · intro hs; exact hn2 (hs.trans e2.symm)
    · exact absurd (e2.trans e1.symm) hn1
  · refine ⟨e1, ?_, ?_⟩
    · intro hc; apply hloop a; have := h1.1.1; rwa [hc, ← e1] at this
    · intro hs; exact hn2 (hs.trans e1.symm)

end Closed

end NestProbe
end MX
#print axioms MX.NestProbe.no_handle_frozen
#print axioms MX.NestProbe.pull_in
