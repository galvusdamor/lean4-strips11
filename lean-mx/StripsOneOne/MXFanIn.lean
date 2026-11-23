import StripsOneOne.MXShield
import StripsOneOne.MXFlipFlop

/-!
# Fan-in probe: relays re-arm by forced recall, no absorb (§47, HD round 7)

Hardness side, round 7.  Task: the last loophole of HD-11's domino relay — *fan-in*, a router `w`
that is the bouncer of two loops `Y, Y'` both using the stick hole `σ_X` of a loop `X` as handle —
and whether the absorb state H (`p_X` pointing out at `w`) can be turned back into the post-drop
orientation O2 by a relay through the other loop, so that one loop fires twice per pulse
(frequency multiplication / a counter).  Result: **no**.  The mechanism that kills it is a general
*recall* principle: a router that left a state by a two-way arc and has not moved since takes the
hole back the moment the other owner vacates it, and `SeqAt` makes this forced.

**Formal results** (namespace `MX.FanIn`, no `sorry`, standard axioms).
* `two_forward_false`: two legal non-back moves at one time contradict `SeqAt`.
* `idle_const`; **`reentry_forward`**: `w` sits on `A` throughout `[e, τ + 1]`, `D_w` has the arc
  `A → σ`, the other owner `p` of the adjacency enters `β = twin σ` at `e` and leaves it at `τ`; then
  `w ↦ σ` is legal at `τ + 1` and **not** a back-move.  **`reentry_forced`**: hence (zero-player)
  the move at `τ + 1` *is* `w` re-entering `σ`.
* **`no_absorb`**: in that situation `p` cannot have another forward move at `τ + 1` (e.g. its
  pick-up `π → γ` into a hole released towards it); `not_back_of_entry` supplies the non-back
  condition (some move entered `twin γ` after `p`'s last stay on `γ`).
* **`handle_blocked`**: while `p` sits on `β`, nobody else can enter `σ` — in H no loop with
  handle `σ_X`, in particular no fan-in partner `Y'`, can bounce into `σ_X`.
* `release_reentry` (pull-in `A → σ`, later release `σ → A`, idle): the forced re-entry in
  run form.  **`relay_forced_rearm`** (UB's notation, from `relay_release`, `post_drop`,
  `drop_mirror`): after a relay `Y` whose bounce re-armed `X`, while the stick router `w_X` waits on
  its pull-in middle state, every departure of `X`'s loop entry from `β_X` is immediately followed
  by `w_X` re-entering `σ_X`; `X` can neither drop nor be absorbed before that continuation.
* **Explicit absorb attempt** `ex3I` (`exI` with a two-way stick arc; `ex3_legal`,
  `ex3_localDet` for steps `< 7`, **`ex3_conflict`** by `decide`): the reference drop epoch is
  locally deterministic up to the mirror's arrival at `p`, and at step 7 the stick router's recall
  `e₀ → σ` competes with `p`'s pick-up — exactly `no_absorb`.

**Paper (ro/sec47/paths.md, HD-12, HD-13).**
* *Relay = cascade of recalls.*  In a relay `Y → X` (UB loophole (a): the re-arm mirror of `X` is
  interrupted by `Y`'s pick-up at the router `w`'s pre-pull-in state points at) every step after
  `Y`'s transit is a forced recall: `p_X` passes `X` (needs O2, else `no_absorb`), `w` recalls `σ_X`
  (`relay_forced_rearm`), the owner of `twin A_Y` recalls it (`reentry_forced` with roles swapped:
  it left by the two-way re-execution arc), `Y` is reset, `w`'s one-way stick move fires `X`.  So the
  control returns through the loop `Y` whose transit released `σ_X`; a fan-in partner `Y'` is never
  consulted, and in H it is blocked (`handle_blocked`).
* *Potential.*  `Φ` = number of loops in post-drop orientation.  A pulse running along a relay
  chain `Y → X₁ → … → X_n` makes `n + 1` drops and leaves `X₁ … X_{n-1}` in O1, so
  `#relay drops ≤ Φ₀ + 2·#pulses + #(non-relay O1 → O2 changes)`; fan-in does not enter.  Pulses
  and non-relay O1 → O2 changes come only from UB's remaining loophole (b) and chain starts.
-/

namespace MX
namespace FanIn

open SlideProbe ZeroPlayer NestProbe HandleProbe BitProbe

variable {k m : ℕ}

section Forced

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Two forward moves contradict zero-player.**  If two distinct moves are legal at time `t` and
neither is a back-move, `SeqAt` fails at `t`. -/
theorem two_forward_false {t : ℕ} (hseq : SeqAt I conf o t) {i j : Fin k} {s s' : Fin m}
    (hne : (i, s) ≠ (j, s'))
    (h1 : I.CanMove (conf t) i s) (h2 : I.CanMove (conf t) j s')
    (hb1 : ¬ BackAt I conf o t i s) (hb2 : ¬ BackAt I conf o t j s') : False := by
  by_cases e : o t = some (i, s)
  · exact hb2 (hseq j s' h2 (by rw [e]; intro e'; exact hne (Option.some.inj e')))
  · exact hb1 (hseq i s h1 e)

/-- A router that does not move in `(T, τ]` keeps the state it entered at `T`. -/
lemma idle_const (h : IsRun I conf o L) {w : Fin k} {A : Fin m} {T τ : ℕ} (hτL : τ < L)
    (hT : o T = some (w, A)) (hTτ : T ≤ τ)
    (hidle : ∀ t', T < t' → t' ≤ τ → ∀ s, o t' ≠ some (w, s)) :
    ∀ t', T + 1 ≤ t' → t' ≤ τ + 1 → conf t' w = A := by
  intro t' h1 h2
  induction t', h1 using Nat.le_induction with
  | base => exact conf_succ_mover h (by omega) hT
  | succ n hn ih =>
    rw [conf_succ_other h (by omega) (hidle n (by omega) (by omega))]
    exact ih (by omega)

/-- **The re-entry is a forward move.**  Let `w` sit on `A` throughout `[e, τ + 1]`, with an arc
`A → σ`, and let the other owner `p` of the adjacency (`β = twin σ`) enter `β` at `e` and leave it
at `τ`.  Then at `τ + 1` the move `w → σ` is legal and **not** a back-move (`p` entered `β` after
`w`'s last stay on `σ`, or `w` would have been on `σ` when `p` entered `β`). -/
theorem reentry_forward (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {w p : Fin k} {σ β A π : Fin m} {e τ : ℕ}
    (hτL : τ < L) (heτ : e ≤ τ)
    (hσ : I.owner σ = w) (htw : I.twin σ = some β) (hpw : p ≠ w)
    (hA : ∀ t', e ≤ t' → t' ≤ τ + 1 → conf t' w = A)
    (harc : I.edge A σ)
    (hent : o e = some (p, β))
    (hleave : o τ = some (p, π)) (hπβ : π ≠ β) :
    I.CanMove (conf (τ + 1)) w σ ∧ ¬ BackAt I conf o (τ + 1) w σ := by
  have hβp : I.owner β = p := owner_mover h (by omega) hent
  have hpπ : conf (τ + 1) p = π := conf_succ_mover h hτL hleave
  refine ⟨⟨by rw [hA (τ + 1) (by omega) le_rfl]; exact harc, hσ, ?_⟩, ?_⟩
  · intro j hj e'
    rw [htw] at e'
    have hjβ : conf (τ + 1) j = β := (Option.some.inj e').symm
    have hjp : j = p := by rw [← hown (τ + 1) (by omega) j, hjβ, hβp]
    rw [hjp, hpπ] at hjβ
    exact hπβ hjβ
  · rintro ⟨a, ha, haσ, hno⟩
    have hβσ : I.twin β = some σ := hI _ _ htw
    by_cases hae : a ≤ e
    · exact hno e hae (by omega) p β hent hβσ
    · have hAσ : A = σ := by rw [← hA a (by omega) ha, haσ]
      have hstep := h e (by omega)
      rw [hent] at hstep
      have := hstep.1.2.2 w (Ne.symm hpw)
      rw [hA e le_rfl (by omega), hAσ] at this
      exact this hβσ

/-- **Forced re-entry.**  In the situation of `reentry_forward`, if the run is zero-player at
`τ + 1`, the move at `τ + 1` is `w` re-entering `σ`: the departure of `p` from `β` is immediately
answered by `w` (no bounce of `p`, no other move). -/
theorem reentry_forced (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {w p : Fin k} {σ β A π : Fin m} {e τ : ℕ}
    (hτL : τ < L) (heτ : e ≤ τ) (hseq : SeqAt I conf o (τ + 1))
    (hσ : I.owner σ = w) (htw : I.twin σ = some β) (hpw : p ≠ w)
    (hA : ∀ t', e ≤ t' → t' ≤ τ + 1 → conf t' w = A)
    (harc : I.edge A σ)
    (hent : o e = some (p, β))
    (hleave : o τ = some (p, π)) (hπβ : π ≠ β) :
    o (τ + 1) = some (w, σ) := by
  obtain ⟨hcan, hnb⟩ :=
    reentry_forward hI h hown hτL heτ hσ htw hpw hA harc hent hleave hπβ
  by_contra hne
  exact hnb (hseq w σ hcan hne)

/-- A move into `γ` at `τ + 1` is not a back-move if some move at `f ≤ τ` entered the twin of `γ`
and the mover has not sat on `γ` since `f`. -/
lemma not_back_of_entry {p j : Fin k} {γ ρ : Fin m} {f τ : ℕ} (hfτ : f ≤ τ)
    (hof : o f = some (j, ρ)) (hργ : I.twin ρ = some γ)
    (hoff : ∀ a, f ≤ a → a ≤ τ + 1 → conf a p ≠ γ) : ¬ BackAt I conf o (τ + 1) p γ := by
  rintro ⟨a, ha, haγ, hno⟩
  by_cases hfa : f ≤ a
  · exact hoff a hfa ha haγ
  · exact hno f (by omega) (by omega) j ρ hof hργ

/-- **No absorb.**  In the situation of `reentry_forward`, `p` cannot *also* have a forward move
at `τ + 1` (for instance its pick-up `π → γ` into a hole `ρ` released towards it): two forward
moves contradict `SeqAt`.  Applied to a relay target in pre-drop orientation (HD-12): the mirror
of the target's bounce brings its entry `p` back off `β`, the stick router's forced re-entry and
`p`'s pick-up compete — so the zero-player run cannot pass a relay output through a loop in O1. -/
theorem no_absorb (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {w p : Fin k} {σ β A π γ : Fin m} {e τ : ℕ}
    (hτL : τ < L) (heτ : e ≤ τ) (hseq : SeqAt I conf o (τ + 1))
    (hσ : I.owner σ = w) (htw : I.twin σ = some β) (hpw : p ≠ w)
    (hA : ∀ t', e ≤ t' → t' ≤ τ + 1 → conf t' w = A)
    (harc : I.edge A σ)
    (hent : o e = some (p, β))
    (hleave : o τ = some (p, π)) (hπβ : π ≠ β)
    (hpick : I.CanMove (conf (τ + 1)) p γ) (hpnb : ¬ BackAt I conf o (τ + 1) p γ) : False := by
  obtain ⟨hcan, hnb⟩ :=
    reentry_forward hI h hown hτL heτ hσ htw hpw hA harc hent hleave hπβ
  exact two_forward_false hseq (fun e' => hpw (Prod.mk.inj e').1.symm) hcan hpick hnb hpnb

/-- **The handle is blocked while the entry holds it.**  While `p` sits on `β = twin σ`, no router
other than `p` can enter `σ`: in the absorb state H of HD-11 no loop whose handle is `σ_X` (in
particular a second loop sharing the bouncer `w`, *fan-in*) can bounce into it. -/
theorem handle_blocked {c : Conf k m} {w p : Fin k} {σ β : Fin m} (htw : I.twin σ = some β)
    (hpw : p ≠ w) (hp : c p = β) : ¬ I.CanMove c w σ := by
  rintro ⟨-, -, h3⟩
  exact h3 p hpw (by rw [hp, htw])

/-- **Pull-in / release / forced re-entry.**  Let `w` enter `σ` from `A` at `r` (a pull-in; this
gives the arc `A → σ`), leave `σ` back into `A` at `T > r` (the relay transit), and stay idle in
`(T, τ]`.  If the owner `p` of `β = twin σ` enters `β` at `e ∈ (T, τ]` and leaves it at `τ`, then
the next move is `w` re-entering `σ`. -/
theorem release_reentry (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {w p : Fin k} {σ β A π : Fin m} {r T e τ : ℕ}
    (hτL : τ < L) (hTe : T < e) (heτ : e ≤ τ) (hseq : SeqAt I conf o (τ + 1))
    (hor : o r = some (w, σ)) (hrA : conf r w = A)
    (hoT : o T = some (w, A))
    (hidle : ∀ t', T < t' → t' ≤ τ → ∀ s, o t' ≠ some (w, s))
    (htw : I.twin σ = some β) (hpw : p ≠ w)
    (hent : o e = some (p, β))
    (hleave : o τ = some (p, π)) (hπβ : π ≠ β) (hrL : r < L) :
    o (τ + 1) = some (w, σ) := by
  have hstep := h r hrL
  rw [hor] at hstep
  have harc : I.edge A σ := by rw [← hrA]; exact hstep.1.1
  have hσ : I.owner σ = w := hstep.1.2.1
  have hc := idle_const h hτL hoT (by omega) hidle
  exact reentry_forced hI h hown hτL heτ hseq hσ htw hpw
    (fun t' a b => hc t' (by omega) b) harc hent hleave hπβ

end Forced


section Relay

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **After a relay, the target's stick is re-armed by a forced continuation.**  Setting of
`relay_release`: the bounce `t₀ = t - g` before the drop `t` is the re-arming pull-in of an earlier
drop `X` (stick router `w = mv s_X`, stick state `σ_X = conf s_X w`, `s_X = X - 2 gap X`), and the
re-execution of `t` runs bounce-free, so `w` leaves `σ_X` at the transit `T = t + g`.  If afterwards
`w` stays idle, and the owner `p` of `β = twin σ_X` (the loop entry of `X`) enters `β` at
`e ∈ (T, τ]` and leaves it at `τ`, then the move at `τ + 1` is `w` re-entering `σ_X`.  So `p` never
bounces right after leaving `β` while `w` waits on its pull-in middle state: `X` cannot drop and
cannot be absorbed (`no_absorb`) before `w` has re-entered `σ_X` by this continuation. -/
theorem relay_forced_rearm (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {X t : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (hR : Rearms o conf L mv X (t - gap (Bnc L mv) t + 1))
    (hnob : ∀ τ, t < τ → τ < t + gap (Bnc L mv) t → mv (τ + 1) ≠ mv τ)
    {p : Fin k} {β π : Fin m} {e τ : ℕ}
    (hτL : τ + 2 < L) (hTe : t + gap (Bnc L mv) t < e) (heτ : e ≤ τ)
    (hidle : ∀ t', t + gap (Bnc L mv) t < t' → t' ≤ τ →
      mv t' ≠ mv (X - gap (Bnc L mv) X - gap (Bnc L mv) X))
    (htw : I.twin (conf (X - gap (Bnc L mv) X - gap (Bnc L mv) X)
      (mv (X - gap (Bnc L mv) X - gap (Bnc L mv) X))) = some β)
    (hent : o e = some (p, β)) (hleave : o τ = some (p, π)) (hπβ : π ≠ β) :
    o (τ + 1) = some (mv (X - gap (Bnc L mv) X - gap (Bnc L mv) X),
      conf (X - gap (Bnc L mv) X - gap (Bnc L mv) X)
        (mv (X - gap (Bnc L mv) X - gap (Bnc L mv) X))) := by
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set w := mv (X - gap (Bnc L mv) X - gap (Bnc L mv) X) with hwdef
  set σ := conf (X - gap (Bnc L mv) X - gap (Bnc L mv) X) w with hσdef
  have hgt := hd.2.1
  have hlt : g < gap (Bnc L mv) t₀ := hd.2.2
  have hgl₀ : gap (Bnc L mv) t₀ ≤ t₀ + 1 := gap_le (bnc := Bnc L mv) t₀
  obtain ⟨hTw, hTσ⟩ := relay_release hI hS h hret hseq hown mv hmv hnf hinj hd hg2 hR hnob
    (by omega)
  obtain ⟨hTv, hc, -⟩ := post_drop hI hS h hret hseq hown mv hmv hnf hinj hd hg2 hnob (by omega)
  -- the drop bouncer `mv t` is not the previous bouncer `mv t₀ = w`
  obtain ⟨hidle₀, hM⟩ := drop_mirror hI h hret hseq hown mv hmv hinj hd
  obtain ⟨hm, -, -⟩ := hM (g - 1) le_rfl
  rw [show t - g + 1 + (g - 1) = t by omega] at hm
  have hxv : mv t ≠ mv t₀ := by
    rw [hm]; exact hidle₀ _ (by omega) (by omega)
  have hwv : w = mv t₀ := hTw.symm.trans hTv
  -- the pull-in at `t₀ + 1` and the transit at `t + g`
  have hor : o (t₀ + 1) = some (w, σ) := hR.2.1
  obtain ⟨A', hoT⟩ := hmv (t + g) (by omega)
  rw [hTw] at hoT
  have hA' : A' = conf (t₀ + 1) w := by
    have e1 := conf_succ_mover h (t := t + g) (by omega) hoT
    rw [← e1, hc, Function.update_of_ne (fun e' => hxv (e'.symm.trans hwv))]
  rw [hA'] at hoT
  have hpw : p ≠ w := by
    intro e'
    have hβo := owner_mover h (by omega) hent
    have hσo := owner_mover h (by omega) hor
    have hloop := hnf (t₀ + 1 + 1) (by omega) w
    rw [conf_succ_mover h (by omega) hor] at hloop
    apply hloop
    intro x hx
    rw [htw] at hx
    rw [← Option.some.inj hx, hβo, e']
    exact hσo.symm
  exact release_reentry hI h hown (by omega) hTe heτ (hseq (τ + 1) hτL) hor rfl hoT
    (fun t' a b s e' => hidle t' a b (by
      obtain ⟨s', hs'⟩ := hmv t' (by omega)
      rw [hs'] at e'
      exact (Prod.mk.inj (Option.some.inj e')).1))
    htw hpw hent hleave hπβ (by omega)

/-! ### The absorb attempt, explicit (certified by `decide`)

`exI` of `MXBitProbe` (lollipop `x' = 0, w = 1, p = 2, r = 3, v = 4, z = 5`) with the stick arc made
**two-way** (`w : σ ↔ e₀`, states 2, 1), as after a relay transit (`w` left `σ_X` into its pull-in
middle state, from which it can return).  The control enters the loop in its pre-drop orientation
O1: `w` releases `σ`, `p, r, v` go round, `p` refuses `ρ`, `v` bounces into its handle, `r, p` undo.
At step 7 the stick router's re-entry `e₀ → σ` (`reentry_forward`) and `p`'s pick-up `π → ρ` are
both forward moves: the reference is locally deterministic before step 7 and **not** at step 7
(`no_absorb` on an instance). -/

/-- `exI` with a two-way stick. -/
abbrev ex3I : Inst 6 16 where
  owner := fun s => exOwner.getD s.val 0
  twin := fun s => some (if s.val % 2 = 0 then s + 1 else s - 1)
  edge := fun a b => (a, b) ∈ ((1, 2) :: exArcs : List (Fin 16 × Fin 16))

instance ex3CanMove_dec (c : Conf 6 16) (i : Fin 6) (s : Fin 16) :
    Decidable (ex3I.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

lemma ex3_localDet_iff (j : ℕ) : LocalDet ex3I exC₀ exRef j ↔
    ∀ i s, ex3I.CanMove (refConf exC₀ exRef j) i s → (i, s) ≠ exRef j →
      ∃ j' < j + 1, refConf exC₀ exRef j' i = s ∧
        ∀ j'' < j, j' ≤ j'' → ex3I.twin (exRef j'').2 ≠ some s := by
  unfold LocalDet
  constructor
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩

instance ex3_localDet_dec (j : ℕ) : Decidable (LocalDet ex3I exC₀ exRef j) :=
  decidable_of_iff _ (ex3_localDet_iff j).symm

theorem ex3_legal : ∀ j < 8, ex3I.CanMove (refConf exC₀ exRef j) (exRef j).1 (exRef j).2 := by
  decide

theorem ex3_localDet : ∀ j < 7, LocalDet ex3I exC₀ exRef j := by decide

/-- **The absorb attempt is not zero-player**: at step 7 the stick router's re-entry (`w ↦ σ`,
state 2) is legal besides the reference pick-up (`p ↦ ρ`, state 9), and it is not a back-move. -/
theorem ex3_conflict : ex3I.CanMove (refConf exC₀ exRef 7) 1 2 ∧
    exRef 7 = (2, 9) ∧ ¬ LocalDet ex3I exC₀ exRef 7 := by
  decide

end Relay

end FanIn
end MX

#print axioms MX.FanIn.reentry_forced
#print axioms MX.FanIn.no_absorb
#print axioms MX.FanIn.handle_blocked
#print axioms MX.FanIn.relay_forced_rearm
#print axioms MX.FanIn.ex3_conflict
