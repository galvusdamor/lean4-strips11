import StripsOneOne.MXBitProbe

/-!
# Flip-flop probe: live drop outputs need history (§47, HD round 6)

Hardness side, round 6.  Task: the *two-entry loop* T flip-flop of HD-10 (entries `p, p₂` on one
pointer loop, stick router `w` with stick states `σ₁, σ₂`), certified by `decide`, then a 2-bit
counter.  Result: no flip-flop; the hand designs (traced on explicit instances, `ro/sec47/paths.md`
HD-11) are blocked by a general invariant proved here — **the output of a drop is live only if its
handle has a history**: the tail of the handle must have released it earlier, by the first move of
one of its own bounces.  In particular the first drop of a zero-player run can feed nothing except
its own loop entry.

**Formal results** (namespace `MX.FlipFlop`).
* **`live_tail`**: in the situation of `drop_flip` (bounce of `v = mv t` into the handle
  `s = conf (t + 2) v`, mirror stopped at the loop entry `p = mv (t - n)`, pick-up, bounce-free
  re-execution), if the move right after the drop is the *tail* `z ≠ p` taking the twin `x` of the
  handle (a live output), then that move was already a back-move at the bounce time `t + 1`:
  `z` sat on `x` at some time `≤ t + 1` and the handle was not entered since.  (Reason: by
  `drop_flip` the tail's state after the drop is its state at `t + 1`, where the handle was free; a
  non-back move into `x` would have been a second legal move at `t + 1`.)
* **`live_tail_bounce`**: moreover the last departure `d` of the tail from `x` before the drop is
  the **first move of a bounce of the tail** (`mv d = mv (d + 1) = z`, `d < t`), by
  `NestProbe.parked_by_bounce`: every live drop output is charged to an earlier refusal at the
  head `v` of a hole its tail released.
* **`first_drop_dead`**: if no bounce occurs before the drop, the only router that can take the
  re-released handle is the loop entry `p` (through a second adjacency `{v, p}`).
* **Explicit instance** `ex2I` (5 routers, 14 states; `ex2_legal`, `ex2_localDet`, `ex2_first`,
  `ex2_flip` by `decide`, **`ex2_exact`** by `det_exact`): `exI` with the handle replaced by a
  second adjacency `{v, p}` — the drop macro followed by the entry taking the re-released handle,
  the exceptional case of `first_drop_dead`, after which the zero-player run is over.

**Paper (ro/sec47/paths.md, HD-11).**
* *Drop economy / domino relay.*  By `live_tail_bounce` a handle with history is the refused hole
  of an earlier bounce; inside a pure drop economy that is the stick hole `σ_X` of an earlier drop
  `X`, so the bouncer of the consuming drop `Y` is `X`'s stick router (`v_Y = w_X`).  Traced
  (exploration tracer, history supplied by hand): `Y`'s output `σ_X` enters `p_X`; if `L_X` is in
  its post-drop orientation the control passes `L_X` (re-arming `w_X` on `σ_X` by a
  *continuation*), passes `L_Y` back (resetting `Y`), and `w_X`'s one-way stick move fires `X`.
  So a stick re-arm **can** be funded by another loop's drop (answer to the coordinator: the
  shield can be a drop), but the relay is 1:1 and `L_X` returns to the same orientation: it
  transmits every pulse and never divides.  If `L_X` is in its pre-drop orientation the stop at
  `p_X` offers two moves (the stick router accepts `σ_X` back through its two-way handle arc, and
  `p_X` can pick up) — not zero-player; without `p_X`'s pick-up arc the mirror resets `Y`, re-runs
  the traversal and leaves through the *same* handle of `X`: both bit values route the control
  identically.
* *Handle timing for alternating drops of one loop.*  The bouncer of the second drop rests on its
  handle's middle state throughout the first drop's orientation, so (`parked_unready`) the second
  handle is released after the first drop, by a refusal = a bounce of its tail; with
  `live_tail_bounce` every handle feeding a live output costs an earlier refusal.  This is why the
  two-entry loop cannot even be bootstrapped from a clean start: a certified run with two
  alternating drops needs a prior bounce history that a clean start does not have (`first_drop_dead`).
-/

namespace MX
namespace FlipFlop

open SlideProbe ZeroPlayer NestProbe HandleProbe BitProbe

variable {k m : ℕ}

section Live

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **A live drop output needs a released handle.**  In the situation of `drop_flip`, let the
move right after the drop (`t + 3 + 2n`) be a router `z` other than the loop entry `p = mv (t - n)`
entering the twin `x` of the handle `conf (t + 2) (mv t)` that the bouncer `v = mv t` took at its
bounce.  Then `z → x` was a back-move already at `t + 1`: `z` sat on `x` at some time `≤ t + 1` and
no move since entered the handle.  (The tail's state after the drop is its state at `t + 1`,
`drop_flip`, and the handle was free then.) -/
theorem live_tail (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hloop : ∀ a b, I.twin a = some b → I.owner b ≠ I.owner a)
    (htwin : ∀ s, ∃ x, I.twin s = some x)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hn1 : 1 ≤ n) (hnt : n ≤ t) (hL : t + 3 + 2 * n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i))
    (hb₂ : mv (t + 2 + n) = mv (t - n))
    (hp : ∀ τ, t - n < τ → τ < t → mv τ ≠ mv (t - n))
    (hfwd₂ : ∀ i, 1 ≤ i → i ≤ n → mv (t + 2 + n + i) ≠ mv (t + 1 + n + i))
    {z : Fin k} {x : Fin m} (hoz : o (t + 3 + 2 * n) = some (z, x))
    (htx : I.twin x = some (conf (t + 2) (mv t))) (hzp : z ≠ mv (t - n)) :
    BackAt I conf o (t + 1) z x := by
  obtain ⟨-, -, hc⟩ := drop_flip hI h hret hseq hown hloop htwin mv hmv hn1 hnt (by omega) hb
    hback hv hfwd hb₂ hp hfwd₂
  have hz : conf (t + 3 + 2 * n) z = conf (t + 1) z := by
    rw [hc, Function.update_of_ne hzp]
  have hstep := h (t + 3 + 2 * n) hL
  rw [hoz] at hstep
  have hcanZ := hstep.1
  -- the bounce move at `t + 1`
  obtain ⟨s₁, ho1⟩ := hmv (t + 1) (by omega)
  rw [hb] at ho1
  have hs₁ : conf (t + 2) (mv t) = s₁ := conf_succ_mover h (by omega) ho1
  obtain ⟨a, ho0⟩ := hmv t (by omega)
  have ha : conf (t + 1) (mv t) = a := conf_succ_mover h (by omega) ho0
  have hnd := (no_double_return h hret (by omega) ho0 ho1).2
  have hstep1 := h (t + 1) (by omega)
  rw [ho1] at hstep1
  have hown1 : I.owner s₁ = mv t := owner_mover h (by omega) ho1
  rw [hs₁] at htx
  have hcan : I.CanMove (conf (t + 1)) z x := by
    refine ⟨by rw [← hz]; exact hcanZ.1, hcanZ.2.1, fun j _ hj => ?_⟩
    rw [htx] at hj
    have e : conf (t + 1) j = s₁ := (Option.some.inj hj).symm
    have hj' : j = mv t := by rw [← hown (t + 1) (by omega) j, e, hown1]
    rw [hj', ha] at e
    exact hnd e.symm
  have hne : o (t + 1) ≠ some (z, x) := by
    rw [ho1]
    intro e
    have e1 := (Prod.mk.inj (Option.some.inj e)).1
    have e2 := (Prod.mk.inj (Option.some.inj e)).2
    have hox : I.owner x = z := hcanZ.2.1
    have := hloop x s₁ htx
    rw [hown1, hox, ← e1] at this
    exact this rfl
  exact hseq (t + 1) (by omega) z x hcan hne

/-- **Live outputs are paid by earlier refusals.**  In the situation of `live_tail`, the last
departure `d` of the tail `z` from `x` before the drop satisfies `d < t`, and `z` moves at `d`
*and* at `d + 1`: the handle was released by the first move of a bounce of its tail (its refused
edge, `NestProbe.parked_by_bounce`). -/
theorem live_tail_bounce (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hloop : ∀ a b, I.twin a = some b → I.owner b ≠ I.owner a)
    (htwin : ∀ s, ∃ x, I.twin s = some x)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hn1 : 1 ≤ n) (hnt : n ≤ t) (hL : t + 3 + 2 * n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i))
    (hb₂ : mv (t + 2 + n) = mv (t - n))
    (hp : ∀ τ, t - n < τ → τ < t → mv τ ≠ mv (t - n))
    (hfwd₂ : ∀ i, 1 ≤ i → i ≤ n → mv (t + 2 + n + i) ≠ mv (t + 1 + n + i))
    {z : Fin k} {x : Fin m} (hoz : o (t + 3 + 2 * n) = some (z, x))
    (htx : I.twin x = some (conf (t + 2) (mv t))) (hzp : z ≠ mv (t - n)) :
    ∃ d, d < t ∧ conf d z = x ∧ mv d = z ∧ mv (d + 1) = z ∧
      ∀ t', d < t' → t' ≤ t + 1 → conf t' z ≠ x := by
  classical
  obtain ⟨a, hat, hax, -⟩ := live_tail hI h hret hseq hown hloop htwin mv hmv hn1 hnt hL hb hback
    hv hfwd hb₂ hp hfwd₂ hoz htx hzp
  -- the bounce move at `t + 1` and the tail being off `x` then
  obtain ⟨s₁, ho1⟩ := hmv (t + 1) (by omega)
  rw [hb] at ho1
  have hs₁ : conf (t + 2) (mv t) = s₁ := conf_succ_mover h (by omega) ho1
  rw [hs₁] at htx
  have hstep1 := h (t + 1) (by omega)
  rw [ho1] at hstep1
  have hox : I.owner x = z := by
    have hstep := h (t + 3 + 2 * n) hL
    rw [hoz] at hstep
    exact hstep.1.2.1
  have hown1 : I.owner s₁ = mv t := owner_mover h (by omega) ho1
  have hzv : mv t ≠ z := by
    intro e
    have := hloop x s₁ htx
    rw [hown1, hox, e] at this
    exact this rfl
  have hoff : conf (t + 1) z ≠ x := by
    intro e
    exact hstep1.1.2.2 z (Ne.symm hzv) (by rw [hI _ _ htx, e])
  set d := Nat.findGreatest (fun d => conf d z = x) (t + 1) with hd
  have hdx : conf d z = x := Nat.findGreatest_spec (P := fun d => conf d z = x) hat hax
  have hdle : d ≤ t + 1 := Nat.findGreatest_le (t + 1)
  have hafter : ∀ t', d < t' → t' ≤ t + 1 → conf t' z ≠ x := fun t' h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun d => conf d z = x) h1 h2
  have hdt1 : d ≠ t + 1 := fun e => hoff (by rw [← e]; exact hdx)
  -- `z` moves at `d`
  have hmd : mv d = z := by
    by_contra hne
    have hno : ∀ s, o d ≠ some (z, s) := by
      intro s e
      obtain ⟨s', hs'⟩ := hmv d (by omega)
      rw [hs'] at e
      exact hne (Prod.mk.inj (Option.some.inj e)).1
    exact hafter (d + 1) (by omega) (by omega) (by rw [conf_succ_other h (by omega) hno, hdx])
  have hdt : d < t := by
    by_contra hge
    have e : d = t := by omega
    rw [e] at hmd
    exact hzv hmd
  have hmv1 : o (d + 1) ≠ none := by
    obtain ⟨s', hs'⟩ := hmv (d + 1) (by omega)
    rw [hs']; exact Option.some_ne_none _
  obtain ⟨s', hs'⟩ := parked_by_bounce hI h hret hseq (y := mv t) (z := z) (s := s₁) (x := x)
    (d := d) (τ := t + 1) (by omega) (by omega) ho1 (hI _ _ htx) hox hzv hdx hafter hmv1
  have hmd1 : mv (d + 1) = z := by
    obtain ⟨s'', hs''⟩ := hmv (d + 1) (by omega)
    rw [hs''] at hs'
    exact (Prod.mk.inj (Option.some.inj hs')).1
  exact ⟨d, hdt, hdx, hmd, hmd1, hafter⟩

/-- **The first drop feeds only its own entry.**  If no bounce occurs before the drop (`mv (d + 1)
≠ mv d` for `d < t`), then a router taking the twin of the re-released handle right after the drop
is the loop entry `p = mv (t - n)` (necessarily through a second adjacency `{v, p}`). -/
theorem first_drop_dead (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hloop : ∀ a b, I.twin a = some b → I.owner b ≠ I.owner a)
    (htwin : ∀ s, ∃ x, I.twin s = some x)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t n : ℕ} (hn1 : 1 ≤ n) (hnt : n ≤ t) (hL : t + 3 + 2 * n < L)
    (hb : mv (t + 1) = mv t)
    (hback : ∀ τ, t - n < τ → τ ≤ t → mv τ ≠ mv (τ - 1))
    (hv : ∀ τ, t - n ≤ τ → τ < t → mv τ ≠ mv t)
    (hfwd : ∀ i, 1 ≤ i → i ≤ n → mv (t + 1 + i) ≠ mv (t + i))
    (hb₂ : mv (t + 2 + n) = mv (t - n))
    (hp : ∀ τ, t - n < τ → τ < t → mv τ ≠ mv (t - n))
    (hfwd₂ : ∀ i, 1 ≤ i → i ≤ n → mv (t + 2 + n + i) ≠ mv (t + 1 + n + i))
    (hfirst : ∀ d, d < t → mv (d + 1) ≠ mv d)
    {z : Fin k} {x : Fin m} (hoz : o (t + 3 + 2 * n) = some (z, x))
    (htx : I.twin x = some (conf (t + 2) (mv t))) : z = mv (t - n) := by
  by_contra hzp
  obtain ⟨d, hdt, -, hmd, hmd1, -⟩ := live_tail_bounce hI h hret hseq hown hloop htwin mv hmv hn1
    hnt hL hb hback hv hfwd hb₂ hp hfwd₂ hoz htx hzp
  exact hfirst d hdt (by rw [hmd, hmd1])

end Live

/-! ### The exceptional case, realised (certified by `decide` and `det_exact`)

`exI` of `MXBitProbe` with its handle replaced by a second adjacency `s = {v, p}` (states 10, 11):
routers `x' = 0, w = 1, p = 2, r = 3, v = 4`; adjacencies `e₀ = {x', w}` (0, 1), `σ = {w, p}`
(2, 3), `π = {p, r}` (4, 5), `a = {r, v}` (6, 7), `ρ = {v, p}` (8, 9), `s = {v, p}` (10, 11),
`{x', p}` (12, 13).  Arcs as in `exI` plus `p : ρ → s`.  The run is the drop macro (moves 0–9),
after which the loop entry `p` — resting on its pick-up state `ρ`, never held before — takes the
re-released handle (move 10).  By `first_drop_dead` no other router could have continued the
run; here the run halts right after (`v` on `a` has no arc back into `ρ`). -/

/-- Owners of the 14 states. -/
def ex2Owner : List (Fin 5) := [0, 1, 1, 2, 2, 3, 3, 4, 4, 2, 4, 2, 0, 2]

/-- Arcs of the token digraphs. -/
def ex2Arcs : List (Fin 14 × Fin 14) :=
  [(2, 1), (4, 3), (3, 4), (4, 9), (9, 11), (6, 5), (5, 6), (8, 7), (7, 10), (10, 7)]

/-- The lollipop whose handle is a second adjacency to the loop entry. -/
abbrev ex2I : Inst 5 14 where
  owner := fun s => ex2Owner.getD s.val 0
  twin := fun s => some (if s.val % 2 = 0 then s + 1 else s - 1)
  edge := fun a b => (a, b) ∈ ex2Arcs

/-- Start configuration. -/
def ex2C₀ : Conf 5 14 := fun i => [12, 2, 4, 6, 8].getD i.val 0

/-- The reference moves. -/
def ex2Ref : ℕ → Fin 5 × Fin 14
  | 0 => (1, 1) | 1 => (2, 3) | 2 => (3, 5) | 3 => (4, 7) | 4 => (4, 10)
  | 5 => (3, 6) | 6 => (2, 4) | 7 => (2, 9) | 8 => (3, 5) | 9 => (4, 7) | _ => (2, 11)

instance ex2CanMove_dec (c : Conf 5 14) (i : Fin 5) (s : Fin 14) :
    Decidable (ex2I.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

lemma ex2_localDet_iff (j : ℕ) : LocalDet ex2I ex2C₀ ex2Ref j ↔
    ∀ i s, ex2I.CanMove (refConf ex2C₀ ex2Ref j) i s → (i, s) ≠ ex2Ref j →
      ∃ j' < j + 1, refConf ex2C₀ ex2Ref j' i = s ∧
        ∀ j'' < j, j' ≤ j'' → ex2I.twin (ex2Ref j'').2 ≠ some s := by
  unfold LocalDet
  constructor
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩

instance ex2_localDet_dec (j : ℕ) : Decidable (LocalDet ex2I ex2C₀ ex2Ref j) :=
  decidable_of_iff _ (ex2_localDet_iff j).symm

theorem ex2_legal : ∀ j < 11, ex2I.CanMove (refConf ex2C₀ ex2Ref j) (ex2Ref j).1 (ex2Ref j).2 := by
  decide

theorem ex2_localDet : ∀ j < 11, LocalDet ex2I ex2C₀ ex2Ref j := by decide

theorem ex2_first : ∀ j < 11, refConf ex2C₀ ex2Ref j ≠ refConf ex2C₀ ex2Ref 11 := by decide

/-- After the drop (`refConf 10 = (refConf 4)[p ↦ ρ]`, `drop_flip`) the entry `p` takes the
re-released handle; afterwards every legal move returns a router to a state it held at step 9 or
10 (a back-move under `RetProp`), so the zero-player run ends here. -/
theorem ex2_flip : refConf ex2C₀ ex2Ref 10 = Function.update (refConf ex2C₀ ex2Ref 4) 2 9 ∧
    refConf ex2C₀ ex2Ref 11 = Function.update (refConf ex2C₀ ex2Ref 10) 2 11 ∧
    ∀ i s, ¬ ex2I.CanMove (refConf ex2C₀ ex2Ref 11) i s ∨ refConf ex2C₀ ex2Ref 9 i = s ∨
      refConf ex2C₀ ex2Ref 10 i = s := by
  decide

/-- **The first drop's live output is certified**: every cheapest run from the start to the end
configuration has exactly `11` moves (`det_exact`). -/
theorem ex2_exact {conf : ℕ → Conf 5 14} {o : ℕ → Option (Fin 5 × Fin 14)} {L : ℕ}
    (hs : IsShortest ex2I conf o L) (h0 : conf 0 = ex2C₀)
    (hend : conf L = refConf ex2C₀ ex2Ref 11) : nMoves o L = 11 :=
  det_exact hs h0 ex2_localDet ex2_legal hend ex2_first

end FlipFlop
end MX

#print axioms MX.FlipFlop.live_tail
#print axioms MX.FlipFlop.live_tail_bounce
#print axioms MX.FlipFlop.first_drop_dead
#print axioms MX.FlipFlop.ex2_exact
