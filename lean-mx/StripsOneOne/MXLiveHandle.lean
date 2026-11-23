import StripsOneOne.MXPickup
import StripsOneOne.MXOrient

/-!
# Live handles, switch chains, and the clean start (§47, HD round 9)

Hardness side, round 9.  Task: decide the last open pattern of the zero-player single-lock
analysis — *pulses*, i.e. drops re-armed by non-relay pull-ins, whose forward epochs start with
lineage passes into *live handles* (a router `z` that sat on a state `ζ`, left it, and whose twin has
not been entered since: a stale stay, `BackAt`).  UB (round 8, `MXOrient.lean`) has meanwhile shown
`L ≤ (#switches + 1)(k + 2)²k⁴` (`zp_length_switch`), a *switch* (`Sw`) being a bounce whose pick-up
is not the hole released by the previous bounce's first move; pulses are switches.

**Verdict of this round.**  No exponential family.  The live-handle potential proposed in HD-15 is,
by itself, exactly the bounce count (circular); the non-circular object is the switch, and switches
have a rigid *chain* structure.  On a clean start the first switch chain dies at once.

**Formal results** (namespace `MX.LiveHandle`, no `sorry`, standard axioms).
* *Ledger.*  **`live_birth`**: a live handle that survives one step was born by the first move of a
  bounce (`cont_of_ne`); hence live-handle regenerations = bounces.
* *Switch chains.*  **`sw_sigma`**: if the hole parked by a bounce `b'` is still parked after the
  next bounce `σ` (its adjacency not re-entered in `(b', e]`, `e > σ`), then `σ` is a switch; so a
  switch `e` consuming a bounce-parked hole that is not its previous bounce's has an earlier switch
  `σ(e)`.  **`sw_sigma_inj`**: two such pick-ups never share `σ`.  Hence the switches form disjoint
  non-branching chains `b₀ < b₁ < …` (`σ(b_{i+1}) = b_i`) whose starts consume initial holes: a chain
  is one *frozen slot* — the partner frozen at `b_i` is re-activated at `b_{i+1}`.
* *Replay.*  **`replay_legal`**: if `conf T` agrees with a historical `conf τ` outside a set `D`, a
  legal move at `T` by `u ∉ D` not blocked at `τ` by `D` is the historical move `o τ` or a back-move
  at `τ` (a stale stay = live handle at `τ`).  New behaviour comes only from modified routers or
  from live handles.  **`restart_legal`** (`τ = 0`, `D = {v}`: no stale stays at time `0`),
  **`first_breakout`**: after the complete mirror of the first epoch the next move is by the first
  bouncer `v` or is the refuser's pick-up of the first parked hole — nobody else can move.
* *Explicit switch* (`swI`, 6 routers, 18 states; `decide`): `sw_legal`, `sw_localDet`, `sw_first`,
  **`sw_switch`** (the second bounce, a breakout of `v` followed by a pick-up of an initial hole, is a
  switch in UB's sense; the first parked hole is frozen), **`sw_end`** (afterwards only a back-move
  is legal; the frozen hole's head never had an accepting state), **`sw_exact`** (cheapest distance
  exactly 10, `det_exact`).

**Paper (ro/sec47/paths.md, HD-16, HD-17).**  A counter must be a *long switch chain*: one frozen
slot re-activated exponentially often, with (binary counter) two re-activations of a lower slot
between consecutive re-activations of a higher one.  Every re-activation of a frozen hole `P`
(head `h`) needs `h` to enter a state of `D_h⁻¹(P)` for the first time since the parking, as the
first move of a bounce; by `replay_legal` the ball reaches `h` along a new route only through
modified routers or live handles.  On a clean start the first epoch's complete mirror leaves only
`v` modified (`first_breakout`), the replay after the first switch re-executes epoch 1 in identical
router states, and the run dies at `v` (`swI`): a re-activation needs a history built by an S-run
whose lineage passes reach routers that moved after taking their initial holes.
-/

namespace MX
namespace LiveHandle

open SlideProbe ZeroPlayer Pickup

variable {k m : ℕ}

section Ledger

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Live handles are born by refusals.**  In a zero-player run with the return property, if the
move at `t + 1` does not enter the twin of the state the mover of `t` just left (the hole released
at `t` survives one step), then the moves at `t` and `t + 1` are by the same router: the hole was
released by the **first move of a bounce**.  So every live handle that is not consumed at once is
created by a bounce, and the number of live-handle regenerations is the number of bounces. -/
theorem live_birth (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {t : ℕ} (htL : t + 1 < L)
    (hsurv : I.twin (conf (t + 2) (mv (t + 1))) ≠ some (conf t (mv t))) :
    Bnc L mv t := by
  refine ⟨htL, ?_⟩
  by_contra hne
  exact hsurv (cont_of_ne hI h hret hseq mv hmv htL hne)

end Ledger

section Chains

variable {I : Inst k m} {conf : ℕ → Conf k m} {L : ℕ}

/-- **The bounce after a skipped parking is a switch.**  Let `b'` be a bounce, `σ` the next bounce
after it, and suppose the adjacency released by `b'`'s first move is not entered during `(b', e]`
for some `e > σ` (the hole parked by `b'` is still parked after `σ`'s pick-up, e.g. because it is
consumed only at `e + 1`).  Then `σ` is a **switch** (`Sw`): its pick-up is not the hole released
by its previous bounce `b'`.  So every switch `e` that consumes a hole parked by a bounce `b'` other
than its own previous bounce has an earlier switch `σ(e) = σ` attached to it. -/
theorem sw_sigma (mv : ℕ → Fin k) {b' σ e : ℕ} (hb' : Bnc L mv b') (hσ : Bnc L mv σ)
    (hbσ : b' < σ) (hno : ∀ τ, b' < τ → τ < σ → ¬ Bnc L mv τ) (hσe : σ < e)
    (hfresh : ∀ τ, b' < τ → τ ≤ e → entA I conf mv τ ≠ relA I conf mv b') :
    Sw I conf L mv σ := by
  refine ⟨hσ, ?_⟩
  rintro ⟨-, hc⟩
  have hg : gap (Bnc L mv) σ = σ - b' := gap_eq_of hb' hbσ hno
  rw [hg, show σ - (σ - b') = b' by omega] at hc
  exact hfresh (σ + 1) (by omega) (by omega) hc

/-- **Switch chains do not branch.**  Two pick-ups `e₁ + 1 ≠ e₂ + 1` that consume holes parked by
bounces `b₁', b₂'` (adjacency not re-entered until the pick-up) cannot have the same next bounce
`σ` after the parking bounce.  (Both parking bounces would be the last bounce before `σ`, hence
equal; then the earlier pick-up re-enters the adjacency before the later one.)  With `sw_sigma`:
`e ↦ σ(e)` is an injective map from switches consuming bounce-parked holes to earlier switches, so
the switches form disjoint chains `b₀ < b₁ < …` with `σ(b_{i+1}) = b_i`, each starting at a switch
that consumes an initial hole. -/
theorem sw_sigma_inj (mv : ℕ → Fin k) {b₁ b₂ σ e₁ e₂ : ℕ}
    (hb₁ : Bnc L mv b₁) (hb₂ : Bnc L mv b₂) (h1σ : b₁ < σ) (h2σ : b₂ < σ)
    (hno₁ : ∀ τ, b₁ < τ → τ < σ → ¬ Bnc L mv τ) (hno₂ : ∀ τ, b₂ < τ → τ < σ → ¬ Bnc L mv τ)
    (he : e₁ < e₂) (hσe : σ ≤ e₁)
    (hc₁ : entA I conf mv (e₁ + 1) = relA I conf mv b₁)
    (hfresh₂ : ∀ τ, b₂ < τ → τ ≤ e₂ → entA I conf mv τ ≠ relA I conf mv b₂) : False := by
  have hb : b₁ = b₂ := by
    rcases Nat.lt_trichotomy b₁ b₂ with hlt | heq | hgt
    · exact absurd hb₂ (hno₁ b₂ hlt h2σ)
    · exact heq
    · exact absurd hb₁ (hno₂ b₁ hgt h1σ)
  subst hb
  exact hfresh₂ (e₁ + 1) (by omega) (by omega) hc₁

end Chains

section Restart

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}

/-- **Replay principle.**  Let the configuration at `T` agree with the configuration at an earlier
reference time `τ` outside a set `D` of *modified* routers.  Then a legal move `(u, s)` at `T` by an
unmodified router `u ∉ D`, whose target is not blocked at `τ` by a modified router, was already
legal at `τ`; zero-player at `τ` makes it **the historical move `o τ`** or a **back-move at `τ`**
(a stale stay of `u` on `s`, i.e. a live handle `(u, s)` at `τ`).  So a trajectory that has come
back to a historical configuration up to `D` can only (i) replay history, (ii) move a modified
router or a router unblocked by one, or (iii) re-take a live handle that was stale at `τ` — the
lineage passes of HD-15 are exactly case (iii) (`lineage_back`). -/
theorem replay_legal {τ T : ℕ} (hseqτ : SeqAt I conf o τ) {D : Finset (Fin k)} {u : Fin k}
    {s : Fin m} (hagree : ∀ j, j ∉ D → conf T j = conf τ j) (hu : u ∉ D)
    (hcan : I.CanMove (conf T) u s) (hblk : ∀ j ∈ D, I.twin s ≠ some (conf τ j)) :
    o τ = some (u, s) ∨ BackAt I conf o τ u s := by
  have hcτ : I.CanMove (conf τ) u s := by
    refine ⟨?_, hcan.2.1, ?_⟩
    · have := hcan.1
      rwa [hagree u hu] at this
    · intro j hj
      by_cases hjD : j ∈ D
      · exact hblk j hjD
      · have := hcan.2.2 j hj
        rwa [hagree j hjD] at this
  by_cases ho : o τ = some (u, s)
  · exact Or.inl ho
  · exact Or.inr (hseqτ u s hcτ ho)

/-- **The clean start is dead.**  If at time `T` the configuration is the start configuration with
only `v` changed (`conf T = conf 0 [v ↦ Z]`, e.g. after the complete mirror of the first epoch),
then a legal move `(u, s)` at `T` by a router `u ≠ v` that does not enter the twin of `v`'s start
state is the first move of the run (or no move at all, `conf 0 u = s`): at time `0` there are no
stale stays.  So after the first complete mirror the only possible movers are `v`, the replay of
move `0`, and the owner of `twin (conf 0 v)` (the refuser of `v`'s first move, picking up the first
parked hole). -/
theorem restart_legal (hseq0 : SeqAt I conf o 0) {T : ℕ} {v u : Fin k} {Z s : Fin m}
    (hT : conf T = Function.update (conf 0) v Z) (huv : u ≠ v)
    (hcan : I.CanMove (conf T) u s) (hX : I.twin s ≠ some (conf 0 v)) :
    o 0 = some (u, s) ∨ conf 0 u = s := by
  classical
  rcases replay_legal (τ := 0) (D := {v}) hseq0
      (fun j hj => by
        rw [Finset.mem_singleton] at hj
        rw [hT, Function.update_of_ne hj])
      (by rw [Finset.mem_singleton]; exact huv) hcan
      (fun j hj => by rw [Finset.mem_singleton] at hj; subst hj; exact hX) with h1 | h1
  · exact Or.inl h1
  · obtain ⟨a, ha, hu, -⟩ := h1
    have : a = 0 := by omega
    subst this
    exact Or.inr hu

/-- **The first breakout.**  Suppose the first epoch has been mirrored completely: at `T` the
configuration is the start configuration with only the bouncer `v` changed, and the move at `T - 1`
was the first mover `q` undoing move `0` (`q` leaves its first target `h` back to its start state).
Then the move at `T` is by `v`, or it enters the twin of `v`'s start state (the refuser of `v`'s
first move picking up the first parked hole, a non-switch).  Nobody else can move: no router has a
stale stay at time `0`, and `q` cannot re-take `h` (`RetProp`).  On a clean start a breakout after
the first complete mirror therefore goes through `v` (`v` must be the provider of the start hole),
and every handle it then passes into is an initial hole whose far end is in its start state. -/
theorem first_breakout (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq0 : SeqAt I conf o 0) {T : ℕ} (hT1 : 1 ≤ T) (hTL : T < L) {v q u : Fin k}
    {Z hs s : Fin m} (hT : conf T = Function.update (conf 0) v Z)
    (ho0 : o 0 = some (q, hs)) (hqh : conf (T - 1) q = hs)
    (hoT1 : o (T - 1) = some (q, conf 0 q)) (hoT : o T = some (u, s)) :
    u = v ∨ I.twin s = some (conf 0 v) := by
  by_contra hc
  push Not at hc
  obtain ⟨huv, hX⟩ := hc
  have hst := h T hTL
  rw [hoT] at hst
  rcases restart_legal hseq0 hT huv hst.1 hX with h0 | h0
  · rw [ho0] at h0
    obtain ⟨hqu, hss⟩ := Prod.mk.inj (Option.some.inj h0)
    rw [← hqu, ← hss] at hoT
    have hT1' : conf (T + 1) q = conf (T - 1) q := by
      rw [conf_succ_mover h hTL hoT, hqh]
    obtain ⟨t', h1, h2, i, x, hox, hiu, -⟩ :=
      hret q (T - 1) (T + 1) (by omega) hT1' (T - 1) le_rfl (by omega) _ hoT1
    rcases Nat.lt_or_ge t' T with hlt | hge
    · have : t' = T - 1 := by omega
      rw [this, hoT1] at hox
      exact hiu (Prod.mk.inj (Option.some.inj hox)).1.symm
    · have : t' = T := by omega
      rw [this, hoT] at hox
      exact hiu (Prod.mk.inj (Option.some.inj hox)).1.symm
  · have hu : conf T u = s := by rw [hT, Function.update_of_ne huv, h0]
    exact move_ne hret hTL hoT (by rw [hu, conf_succ_mover h hTL hoT])

end Restart

/-! ### An explicit switch on a clean start (certified by `decide`)

Six routers `q = 0, r = 1, v = 2, x = 3, z₁ = 4, z₃ = 5`; nine adjacencies, states `2e, 2e + 1`:
`h₀ = {q, v}` (0, 1), `{q, r}` (2, 3), `{r, v}` (4, 5), `X = {v, x}` (6, 7), `I₁ = {v, z₁}` (8, 9),
`I₃ = {v, z₃}` (10, 11), `{x, z₁}` (12, 13), `{z₁, z₃}` (14, 15), `{z₃, x}` (16, 17).
Arcs: `q : 2 ↔ 0`, `r : 4 ↔ 3`, `v : 6 → 5 → 8 → 1 → 10` (a path: no chords).
Start: pointer path `q → r → v → x`, `x, z₁, z₃` on their triangle; holes `h₀`, `I₁`, `I₃`.
Run: `q` takes `h₀`, `r` and `v` follow, `x` refuses `X`; **bounce 1**: `v` takes `I₁`; complete
mirror (`r`, `q` undo); **breakout**: `v` takes `h₀` (the start hole's provider is `v` — the only
possibility, `restart_legal`); its lineage pass into `z₁` is dead; **bounce 2 = switch**: `v` takes
the initial hole `I₃`, the first parked hole `X` stays frozen at `x`; the replay (`q`, `r`) reaches
`v`, which refuses: the trajectory ends (only a back-move is legal). -/

/-- Owners of the 18 states. -/
def swOwner : List (Fin 6) := [0, 2, 0, 1, 1, 2, 2, 3, 2, 4, 2, 5, 3, 4, 4, 5, 5, 3]

/-- Arcs of the token digraphs. -/
def swArcs : List (Fin 18 × Fin 18) :=
  [(2, 0), (0, 2), (4, 3), (3, 4), (6, 5), (5, 8), (8, 1), (1, 10)]

/-- The instance. -/
abbrev swI : Inst 6 18 where
  owner := fun s => swOwner.getD s.val 0
  twin := fun s => some (if s.val % 2 = 0 then s + 1 else s - 1)
  edge := fun a b => (a, b) ∈ swArcs

/-- Start configuration. -/
def swStart : List (Fin 18) := [2, 4, 6, 12, 14, 16]

/-- Start configuration as a function. -/
def swC₀ : Conf 6 18 := fun i => swStart.getD i.val 0

/-- The reference moves. -/
def swRef : ℕ → Fin 6 × Fin 18
  | 0 => (0, 0) | 1 => (1, 3) | 2 => (2, 5) | 3 => (2, 8) | 4 => (1, 4)
  | 5 => (0, 2) | 6 => (2, 1) | 7 => (2, 10) | 8 => (0, 0) | _ => (1, 3)

instance swCanMove_dec (c : Conf 6 18) (i : Fin 6) (s : Fin 18) :
    Decidable (swI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

lemma sw_localDet_iff (j : ℕ) : LocalDet swI swC₀ swRef j ↔
    ∀ i s, swI.CanMove (refConf swC₀ swRef j) i s → (i, s) ≠ swRef j →
      ∃ j' < j + 1, refConf swC₀ swRef j' i = s ∧
        ∀ j'' < j, j' ≤ j'' → swI.twin (swRef j'').2 ≠ some s := by
  unfold LocalDet
  constructor
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩

instance sw_localDet_dec (j : ℕ) : Decidable (LocalDet swI swC₀ swRef j) :=
  decidable_of_iff _ (sw_localDet_iff j).symm

theorem sw_legal : ∀ j < 10, swI.CanMove (refConf swC₀ swRef j) (swRef j).1 (swRef j).2 := by
  decide

theorem sw_localDet : ∀ j < 10, LocalDet swI swC₀ swRef j := by decide

theorem sw_first : ∀ j < 10, refConf swC₀ swRef j ≠ refConf swC₀ swRef 10 := by decide

/-- **The second bounce is a switch** (`Sw`, UB's definition): its pick-up (state 10, adjacency
`I₃`) is not the hole released by the first move of the first bounce (state 6, adjacency `X`); the
first parked hole is frozen. -/
theorem sw_switch : Sw swI (refConf swC₀ swRef) 10 (fun t => (swRef t).1) 6 ∧
    Bnc 10 (fun t => (swRef t).1) 2 ∧
    ∀ τ < 6, 2 < τ → ¬ Bnc 10 (fun t => (swRef t).1) τ := by
  unfold Sw entA relA
  decide

/-- **The run is over, and the frozen hole is dead.**  At the end the only legal move is `r`'s
return into state 4, a back-move (it sat there at step 5 and nobody entered state 5 since); the
first parked hole `X` (state 7 for its head `x`) has never been offered to an `x`-state with an arc
into it. -/
theorem sw_end : (∀ i s, swI.CanMove (refConf swC₀ swRef 10) i s → (i, s) = (1, 4)) ∧
    refConf swC₀ swRef 5 1 = 4 ∧ (∀ j ≤ 10, refConf swC₀ swRef j 3 = 12) ∧
    (∀ a : Fin 18, ¬ swI.edge a 7) := by
  decide

/-- **Forced**: every cheapest run from the start to the end configuration has exactly `10` moves
(`det_exact`). -/
theorem sw_exact {conf : ℕ → Conf 6 18} {o : ℕ → Option (Fin 6 × Fin 18)} {L : ℕ}
    (hs : IsShortest swI conf o L) (h0 : conf 0 = swC₀)
    (hend : conf L = refConf swC₀ swRef 10) : nMoves o L = 10 :=
  det_exact hs h0 sw_localDet sw_legal hend sw_first

end LiveHandle
end MX
