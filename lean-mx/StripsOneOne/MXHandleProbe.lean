import StripsOneOne.MXNestProbe

/-!
# Handle probe: parked holes are never ready, carry handles must be fresh (§47, HD round 4)

Hardness side, round 4.  Task: build the two-bit "handle" system of HD-6 (bit = region with a
rotor-triangle handle tail, pull-in router on the neighbour bit) and decide whether a bit can be
re-activated twice.  Result: the *cycle-toggle* bit (orientation O1/O2 of a cycle, a one-way arc
as diode, carry = bounce of the cycle router in front of the diode pulling in the next bit's
handle) can carry **at most once**, by a general invariant proved here: *parked holes are never
ready*.  No exponential family; the invariant is a constraint usable by the upper-bound path.

**Walker form.**  In the single-lock pointer regime every hole is a relay walker: a hole on
`{u, v}` heading `v` is processed by `v` iff `D_v` has the arc `π(v) → u`; then `π(v) := u` and the
hole moves on to `{v, π_old(v)}`.  Zero-player = exactly one processable hole at all times.

**Formal results** (namespace `MX.HandleProbe`).
* **`ready_taken`**: if `z` entered `x` at `e < t`, `y` (owner of the twin `s`) has not sat on `s`
  since, `z` is off `x` at `t`, and `y`'s state at `t` has an arc into `s`, then a zero-player run
  makes exactly the move `y → s` at `t` (it is legal and not a back-move).
* **`parked_unready`**: while the hole released by `z` waits at `y` (times `(d, τ)`), `y` never
  sits on a state of `D_y⁻¹(s)`.
* **`consume_bounce`**: a parked hole that is not taken immediately is consumed by the *second*
  move of a bounce of `y` (dual of `NestProbe.parked_by_bounce`).
* **`fresh_handle`**: if the consumption is a bounce `σ → a → s` (`τ - 1`, `τ`), then `y` did not
  sit on the intermediate state `a` at any time of `(d, τ)`; **`fresh_handle_bounce`**: if `y`
  sat on `a` at some `t₀ < τ`, the handle was released at `d ≥ t₀` by the first move of a bounce
  of its tail `z` — the tail region was active *after* `y`'s last rest on `a`.
* **`reexec`**: the mirror of a breakout epoch replays the epoch before the previous bounce
  forwards, configurations differing only at the two bouncing routers (mirror of a mirror =
  re-execution; it adds nothing beyond the bounce count).

**Paper consequences (ro/sec47/paths.md, HD-7, HD-8).**
* *Cycle-toggle bits carry once.*  The cycle router `u` in front of the diode bounces
  `z_u → p → x` at the carry (O2 visit); `p` is `u`'s rest state in O1.  By `fresh_handle_bounce`
  the next bit's handle must be released after the last O1 rest, i.e. while bit `i` rests in O2;
  in a counter bit `i + 1` moves only during carries of bit `i`, so this is impossible from the
  second carry on.  This replaces HD-6's hand obstacle ("`y` sits on a state accepting from
  `z`"), which is not general (in the natural cases the pull-in router's state after the lineage
  pass already refuses `z`, by zero-player at its earlier move).
* *Reset erases the carry.*  Resetting a bit consumes its own parked hole, i.e. (`consume_bounce`)
  a bounce, whose mirror undoes the epoch that contained the carry unless the refuser picks up
  `ρ` (`mirror_pickup`).
* *Hole conservation per bit* (boundary-edge alternation): a region's internal hole count
  alternates between two values, so handle regeneration is never short of fuel; the obstruction
  is ordering (`parked_unready`), not counting.
* *Open design space.*  A bit whose pull-in router `y` has the carry intermediate `a` outside all
  of its rest states and whose non-carry visits avoid `D_y⁻¹(z)` is not excluded; this needs a
  pull-in router with at least four states and a carry route arriving from a neighbour never used
  by the non-carry visit.
-/

namespace MX
namespace HandleProbe

open SlideProbe ZeroPlayer NestProbe

variable {k m : ℕ}

section Ready

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **A ready hole is taken at once.**  Let `z` have entered `x` at time `e < t` (so the
position `{s, x}`, `twin s = x`, `owner s = y`, was last *entered* by `z`), let `y` not have sat on
`s` since (during `(e, t]`), let `z` not sit on `x` at time `t`, and let `y`'s state at `t` have
an arc into `s`.  If the run is zero-player at `t`, the move at `t` is `y` entering `s`: the move
into `s` is legal and not a back-move (its twin was entered at `e`, and `y` was not on `s` since),
so it is the only legal forward move. -/
theorem ready_taken (hI : I.SymmTwin) (h : IsRun I conf o L) {t : ℕ} (htL : t < L)
    (hseq : SeqAt I conf o t) (hown : ∀ j, I.owner (conf t j) = j)
    {y z : Fin k} {s x : Fin m} {e : ℕ} (het : e < t)
    (hent : o e = some (z, x)) (htw : I.twin s = some x) (hsy : I.owner s = y)
    (hzt : conf t z ≠ x) (hys : ∀ t', e < t' → t' ≤ t → conf t' y ≠ s)
    (hed : I.edge (conf t y) s) : o t = some (y, s) := by
  by_contra hne
  have hxz : I.owner x = z := owner_mover h (by omega) hent
  have hcan : I.CanMove (conf t) y s := by
    refine ⟨hed, hsy, fun j _ hj => ?_⟩
    rw [htw] at hj
    have hjx : conf t j = x := (Option.some.inj hj).symm
    have : j = z := by rw [← hxz, ← hjx, hown j]
    subst this
    exact hzt hjx
  obtain ⟨a, hat, ha, hno⟩ := hseq y s hcan hne
  rcases le_or_gt a e with hae | hae
  · exact hno e hae het z x hent (hI _ _ htw)
  · exact hys a hae hat ha

/-- **Parked holes are never ready.**  Zero-player run with the return property.  Let `z` enter
`x` at `e`, sit on `x` at `d ≥ e` and be off `x` during `(d, τ]`; let `y` (owner of the twin `s`
of `x`) be off `s` during `(e, τ]`.  Then at every time `t ∈ (d, τ)` the state of `y` has **no
arc into `s`**: while the hole released by `z` waits at `y`, `y` never visits a state of
`D_y⁻¹(s)`. -/
theorem parked_unready (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {y z : Fin k} {s x : Fin m} {e d τ : ℕ} (hτL : τ < L) (hed : e ≤ d)
    (hent : o e = some (z, x)) (htw : I.twin s = some x) (hsy : I.owner s = y)
    (hzx : ∀ t', d < t' → t' ≤ τ → conf t' z ≠ x)
    (hys : ∀ t', e < t' → t' ≤ τ → conf t' y ≠ s) :
    ∀ t, d < t → t < τ → ¬ I.edge (conf t y) s := by
  intro t h1 h2 hedge
  have hot := ready_taken hI h (by omega) (hseq t (by omega)) (hown t (by omega)) (by omega)
    hent htw hsy (hzx t h1 h2.le) (fun t' a b => hys t' a (by omega)) hedge
  exact hys (t + 1) (by omega) (by omega) (conf_succ_mover h (by omega) hot)

/-- **Late consumption is a bounce.**  In the situation of `parked_unready`, if `y` finally enters
`s` at `τ > d + 1` (the hole was not taken immediately), then `y` also moved at `τ - 1`: the
parked hole is consumed by the *second* move of a bounce of `y`. -/
theorem consume_bounce (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {y z : Fin k} {s x : Fin m} {e d τ : ℕ} (hτL : τ < L) (hed : e ≤ d) (hdτ : d + 1 < τ)
    (hent : o e = some (z, x)) (htw : I.twin s = some x) (hsy : I.owner s = y)
    (hzx : ∀ t', d < t' → t' ≤ τ → conf t' z ≠ x)
    (hys : ∀ t', e < t' → t' ≤ τ → conf t' y ≠ s) (hot : o τ = some (y, s)) :
    ∃ a, o (τ - 1) = some (y, a) := by
  by_contra hno
  push Not at hno
  have hc : conf τ y = conf (τ - 1) y := by
    have := conf_succ_other h (t := τ - 1) (by omega) hno
    rwa [show τ - 1 + 1 = τ by omega] at this
  have hstep := h τ hτL
  rw [hot] at hstep
  have hedge : I.edge (conf (τ - 1) y) s := by rw [← hc]; exact hstep.1.1
  exact parked_unready hI h hseq hown hτL hed hent htw hsy hzx hys (τ - 1) (by omega) (by omega)
    hedge

/-- **Carry handles are fresh.**  If the parked hole of `parked_unready` is consumed by a bounce
`σ → a → s` of `y` at `τ - 1, τ`, then `y` did not sit on the intermediate state `a` at any time
of `(d, τ)`: every rest of `y` on `a` *precedes* the release of the hole it will pull in via `a`. -/
theorem fresh_handle (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {y z : Fin k} {s x a : Fin m} {e d τ : ℕ} (hτL : τ < L) (hed : e ≤ d) (h1τ : 1 ≤ τ)
    (hent : o e = some (z, x)) (htw : I.twin s = some x) (hsy : I.owner s = y)
    (hzx : ∀ t', d < t' → t' ≤ τ → conf t' z ≠ x)
    (hys : ∀ t', e < t' → t' ≤ τ → conf t' y ≠ s)
    (hot₁ : o (τ - 1) = some (y, a)) (hot : o τ = some (y, s)) :
    ∀ t₀, d < t₀ → t₀ < τ → conf t₀ y ≠ a := by
  intro t₀ h1 h2 hya
  have hcτ : conf τ y = a := by
    have := conf_succ_mover h (t := τ - 1) (by omega) hot₁
    rwa [show τ - 1 + 1 = τ by omega] at this
  have hstep := h τ hτL
  rw [hot] at hstep
  have hedge : I.edge a s := by rw [← hcτ]; exact hstep.1.1
  exact parked_unready hI h hseq hown hτL hed hent htw hsy hzx hys t₀ h1 h2 (by rw [hya]; exact hedge)

/-- **A rest on the intermediate state forces fresh activity of the handle tail.**  Same setting;
if `y` sat on the bounce's intermediate state `a` at some `t₀ ∈ (e, τ)`, then the handle was
released after `t₀` (`t₀ ≤ d`), and — unless it was taken immediately — by the first move of a
bounce of its tail `z` (`z` moves at `d` and at `d + 1`): **the tail region was active after
`y`'s last rest on `a`.** -/
theorem fresh_handle_bounce (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hmv : ∀ t, t < L → o t ≠ none)
    {y z : Fin k} {s x a : Fin m} {e d τ : ℕ} (hτL : τ < L) (hed : e ≤ d) (hdτ : d + 1 < τ)
    (hyz : y ≠ z) (hent : o e = some (z, x)) (hdz : conf d z = x)
    (htw : I.twin s = some x) (hsy : I.owner s = y)
    (hzx : ∀ t', d < t' → t' ≤ τ → conf t' z ≠ x)
    (hys : ∀ t', e < t' → t' ≤ τ → conf t' y ≠ s)
    (hot₁ : o (τ - 1) = some (y, a)) (hot : o τ = some (y, s))
    {t₀ : ℕ} (ht₀ : t₀ < τ) (hya : conf t₀ y = a) :
    t₀ ≤ d ∧ ∃ s', o (d + 1) = some (z, s') := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact fresh_handle hI h hseq hown hτL hed (by omega) hent htw hsy hzx hys hot₁ hot t₀ hlt ht₀
      hya
  · have hzy : I.owner x = z := owner_mover h (by omega) hent
    exact parked_by_bounce hI h hret hseq (y := y) (z := z) (s := s) (x := x) hτL hdτ hot htw hzy
      hyz hdz (fun t' a b => hzx t' a b) (hmv (d + 1) (by omega))

end Ready

section Reexec

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The mirror of a breakout epoch re-executes the epoch before it.**  Let `v₁ = mv t₁` bounce
at `t₁` after `n₁` bounce-free moves not moving `v₁` (so `mirror` applies), let the whole epoch
`(t₁ + 1, t₂]` be bounce-free and longer than the mirror (`t₁ + 1 + n₁ ≤ t₂`: complete mirror,
then a breakout), and let `v₂ = mv t₂` bounce at `t₂`, followed by `n` non-bounces, with `v₂` not
moving in the last `n` moves before `t₂` (`n ≤ t₂ - t₁ - 2`).  Then, once the second mirror has
undone the breakout part, it **replays the first epoch forwards**: with `j = t₂ - t₁ - 2 - i`,
`conf (t₂ + 2 + i) = conf (t₁ - j)[v₁ ↦ conf (t₁ + 2) v₁][v₂ ↦ conf (t₂ + 2) v₂]`.  So a
mirror of a mirror is a re-execution, differing only at the two bouncing routers (the
"compute–uncompute–recompute" pattern; it gains nothing beyond the bounce count, since the
replay is itself a bounce-free window of length ≤ `M`). -/
theorem reexec (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t₁ n₁ t₂ n : ℕ} (hn₁ : n₁ ≤ t₁) (ht₁₂ : t₁ + 1 + n₁ ≤ t₂) (hn : n + t₁ + 2 ≤ t₂)
    (hL : t₂ + 1 + n < L)
    (hb₁ : mv (t₁ + 1) = mv t₁) (hback₁ : ∀ τ, t₁ - n₁ < τ → τ ≤ t₁ → mv τ ≠ mv (τ - 1))
    (hv₁ : ∀ τ, t₁ - n₁ ≤ τ → τ < t₁ → mv τ ≠ mv t₁)
    (hep : ∀ τ, t₁ + 1 < τ → τ ≤ t₂ → mv τ ≠ mv (τ - 1))
    (hb₂ : mv (t₂ + 1) = mv t₂) (hv₂ : ∀ τ, t₂ - n ≤ τ → τ < t₂ → mv τ ≠ mv t₂)
    (hfwd₂ : ∀ i, 1 ≤ i → i ≤ n → mv (t₂ + 1 + i) ≠ mv (t₂ + i)) :
    ∀ i, i ≤ n → t₂ ≤ t₁ + 2 + n₁ + i →
      conf (t₂ + 2 + i) =
        Function.update
          (Function.update (conf (t₁ - (t₂ - t₁ - 2 - i))) (mv t₁) (conf (t₁ + 2) (mv t₁)))
          (mv t₂) (conf (t₂ + 2) (mv t₂)) := by
  intro i hi hj
  have m₁ := mirror hI h hret hseq hown mv hmv (t := t₁) (n := n₁) hn₁ (by omega) hb₁ hback₁ hv₁
    (fun i a b => by
      have := hep (t₁ + 1 + i) (by omega) (by omega)
      rwa [show t₁ + 1 + i - 1 = t₁ + i by omega] at this)
  have m₂ := mirror hI h hret hseq hown mv hmv (t := t₂) (n := n) (by omega) hL hb₂
    (fun τ a b => hep τ (by omega) b) hv₂ hfwd₂
  obtain ⟨-, hc₂, -⟩ := m₂ i hi
  obtain ⟨-, hc₁, -⟩ := m₁ (t₂ - t₁ - 2 - i) (by omega)
  rw [hc₂, show t₂ - i = t₁ + 2 + (t₂ - t₁ - 2 - i) by omega, hc₁]

end Reexec

end HandleProbe
end MX

#print axioms MX.HandleProbe.fresh_handle_bounce
#print axioms MX.HandleProbe.consume_bounce
#print axioms MX.HandleProbe.reexec
