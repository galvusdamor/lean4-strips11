import StripsOneOne.MXFanIn

/-!
# x-end pick-ups (§47, HD round 8)

Hardness side, round 8.  Task: UB's last loophole (b) for the relay-drop count
(`#relay drops ≤ Φ₀ + 2·#pulses + #(non-relay O1 → O2 changes)`, HD-12/13): after a drop `t`
(UB-16 notation: `g = gap t`, `t₀ = t - g` bounce of `v : X → A → Z`, `s = t₀ - g` stick move,
drop bouncer `x = mv t : β → α → γ`) the next bounce is a breakout `b` (router `v_b`,
`Q_b → A_b → Z_b`); its mirror un-executes the drop (`unexec`), `x` undoes its pick-up at
`T = 2b - t`, and then either (b1) `v : Z → X` (`breakout_return`) or (b2) `x` bounces — the
**x-end pick-up**.  Could (b2) generate pulses or O1 → O2 changes repeatedly (a counter)?
Answer: **no** — (b2) is the generic "pick-up at the end of a complete mirror", a virtual
acceptance that changes nothing but `x`, destroys the drop's O2, and is followed by a forced
lineage pass.  Loop orientation O2 of the drop returns only through a pull-in of `v`.

**Formal results** (namespace `MX.Pickup`, no `sorry`, standard axioms).
* *Basic.*  **`twin_excl`** (twinned states are never occupied together once they are not),
  `stay_back`.
* *Door.*  **`xend_door`**: (b2) ⇒ `D_v` has no arc `Z → X` (otherwise `v`'s re-entry into `X` is a
  second forward move: non-back by twin exclusion, `x` held `γ = twin X` from `t + 1` to `T`);
  **`xend_static`**: `Z → X ∈ D_v` ⇒ the step after the un-execution is the breakout return.  The
  branch (b1)/(b2) is decided by **one static arc of `D_v`**.
* *Pick-up.*  **`xpick_hole`**: `twin δ = Q_b` (`x` takes exactly the breakout's refused hole, so `x`
  is its refuser) and `δ ≠ γ` (the drop's O2 is gone).  **`xpick_replay`**: if `x` is idle in the
  breakout epoch, the pick-up's mirror has no bounce before its last step (every arc it uses is the
  reverse of a mirror move, hence two-way; `mirror_oneway`).  **`xpick_conf`** (virtual
  acceptance): with the replay bounce-free, `mv (3b - 2t) = v_b` (its transit) and
  **`conf (3b - 2t + 1) = conf (b + 1)[x ↦ δ]`** — every router other than `x` is where it was
  right after the breakout's first move.  **`xpick_lineage`**: the next step is not a bounce (it
  would pick up `{x, v}`, owned by `v ≠ v_b`): it is the continuation into `twin Z_b`, a lineage
  pass into the breakout's own handle tail.
* *Seal.*  **`pullin_first`**, **`return_needs_pullin`**, **`xpick_sealed`**: after the pick-up, `x`
  is back on `γ` only after `v` re-entered `X` by the second move of a bounce (a pull-in of the hole
  `{x, v}` the pick-up parked).  **`lineage_back`** / **`lineage_dead`** (general): a lineage pass
  (tail `z` re-taking a handle that `v` pulled in and released, `z` idle meanwhile) was a back-move
  at the pull-in, so `z` had sat on the handle before; if not (e.g. the handle has been a hole since
  time `0`, as for the first bounce of every run) the pass is impossible.
* *Explicit.*  `pkI` (5 routers, 14 states; `decide`): `pk_legal`, `pk_localDet`, `pk_first`,
  **`pk_flip`** (`refConf 9 = (refConf 3)[q ↦ γ]`: a complete mirror followed by the refuser's
  pick-up and the replay = virtual acceptance), **`pk_end`** (afterwards the only legal move is a
  back-move: the first handle is dead), **`pk_exact`** (cheapest distance exactly 9, `det_exact`).

**Paper (ro/sec47/paths.md, HD-14, HD-15).**  Relative to just after the breakout's first move,
(b2) changes only `x` (onto `δ`, off `γ` and `α`), so it makes no O1 → O2 change and lowers Φ by
the drop's own loop; (b1) lowers Φ likewise (loop O1 behind the one-way door).  Hence the drop's O2
ends at the first complete un-execution in both branches, and it can come back only by a new drop
(a re-arm) or, after (b2), through a pull-in of `v` into `X` (`xpick_sealed`).  Loophole (b) adds
no term to the relay count; what remains is the number of pulses, i.e. of re-arming pull-ins that
are not relays, and every pull-in that leads to a lineage pass is paid for by an earlier refusal
(`lineage_back`).
-/

namespace MX
namespace Pickup

open SlideProbe ZeroPlayer NestProbe HandleProbe BitProbe FanIn

variable {k m : ℕ}

section Basic

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Twin exclusion.**  Two twinned states are never occupied at the same time once they are
not: if at time `a` not both `j` sits on `s` and `j'` on `s' = twin s`, the same holds at every
later time (a move into `s` needs `twin s` unoccupied, and symmetrically). -/
theorem twin_excl (h : IsRun I conf o L) {j j' : Fin k} {s s' : Fin m} (hjj : j ≠ j')
    (htw : I.twin s = some s') (htw' : I.twin s' = some s) {a : ℕ}
    (ha : ¬ (conf a j = s ∧ conf a j' = s')) :
    ∀ b, a ≤ b → b ≤ L → ¬ (conf b j = s ∧ conf b j' = s') := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; exact ha
  | succ b hab ih =>
    intro hbL ⟨h1, h2⟩
    have hs := h b (by omega)
    cases hob : o b with
    | none =>
      rw [hob] at hs
      rw [hs] at h1 h2
      exact ih (by omega) ⟨h1, h2⟩
    | some p =>
      obtain ⟨i, x⟩ := p
      rw [hob] at hs
      by_cases hij : i = j
      · subst hij
        rw [hs.2, Function.update_self] at h1
        rw [hs.2, Function.update_of_ne (Ne.symm hjj)] at h2
        subst h1
        exact hs.1.2.2 j' (Ne.symm hjj) (by rw [h2]; exact htw)
      · by_cases hij' : i = j'
        · subst hij'
          rw [hs.2, Function.update_self] at h2
          rw [hs.2, Function.update_of_ne hjj] at h1
          subst h2
          exact hs.1.2.2 j hjj (by rw [h1]; exact htw')
        · rw [hs.2, Function.update_of_ne (Ne.symm hij)] at h1
          rw [hs.2, Function.update_of_ne (Ne.symm hij')] at h2
          exact ih (by omega) ⟨h1, h2⟩

/-- A token on `γ` at `T` that did not enter `γ` during `[a, T)` was on `γ` throughout `[a, T]`. -/
lemma stay_back (h : IsRun I conf o L) {x : Fin k} {γ : Fin m} {a T : ℕ} (haT : a ≤ T)
    (hTL : T ≤ L) (hT : conf T x = γ) (hno : ∀ τ, a ≤ τ → τ < T → o τ ≠ some (x, γ)) :
    ∀ τ, a ≤ τ → τ ≤ T → conf τ x = γ := by
  have key : ∀ d, d ≤ T - a → conf (T - d) x = γ := by
    intro d
    induction d with
    | zero => intro _; simpa using hT
    | succ d ih =>
      intro hd
      have hτ1 := ih (by omega)
      have hs := h (T - (d + 1)) (by omega)
      rw [show T - (d + 1) + 1 = T - d by omega] at hs
      cases hob : o (T - (d + 1)) with
      | none => rw [hob] at hs; rw [← hs]; exact hτ1
      | some p =>
        obtain ⟨i, y⟩ := p
        rw [hob] at hs
        by_cases hix : i = x
        · subst hix
          rw [hs.2, Function.update_self] at hτ1
          subst hτ1
          exact absurd hob (hno _ (by omega) (by omega))
        · rw [hs.2, Function.update_of_ne (Ne.symm hix)] at hτ1
          exact hτ1
  intro τ h1 h2
  have := key (T - τ) (by omega)
  rwa [show T - (T - τ) = τ by omega] at this

end Basic


/-! ### The door decides the branch -/

section Door

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The x-end pick-up needs a shut door.**  Setting of `breakout_return` (drop `t`, `g = gap t ≥ 2`,
next bounce = breakout `b > t + g`, its mirror bounce-free back over the drop, so that the drop
bouncer `x = mv t` undoes its pick-up at `T = 2b - t`), but now the step after the un-execution is
a **bounce of `x`** (`mv (T + 1) = mv T`, the x-end pick-up, UB loophole (b)).  Then `D_v` has no
arc `Z → X` (`v = mv t₀` the drop's previous bouncer, `X = conf t₀ v`, `Z = conf (t₀ + 2) v`).
Proof: otherwise `v`'s re-entry into `X` would be a second legal move at `T + 1`, and it is not a
back-move — since `v` last sat on `X`, the drop bouncer entered `twin X = γ` (at `t + 1`), and by
twin exclusion `v` cannot have sat on `X` while `x` held `γ` (which it did until `T`). -/
theorem xend_door (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (htb : t + gap (Bnc L mv) t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t + 2 < L) (hpk : mv (2 * b - t + 1) = mv (2 * b - t)) :
    ¬ I.edge (conf (t - gap (Bnc L mv) t + 2) (mv (t - gap (Bnc L mv) t)))
      (conf (t - gap (Bnc L mv) t) (mv (t - gap (Bnc L mv) t))) := by
  intro hed
  obtain ⟨hmx, hc, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd (by omega) hbb hnob hfwd
    (by omega)
  obtain ⟨hvb, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  obtain ⟨-, -, hs3⟩ := hM (b - t - 1) le_rfl
  rw [show b + 1 + (b - t - 1) = 2 * b - t by omega, show b - (b - t - 1) = t + 1 by omega,
    hd.1.2] at hs3
  obtain ⟨htg, -, -⟩ := post_drop hI hS h hret hseq hown mv hmv hnf hinj hd hg2
    (fun τ a c => hnob τ a (by omega)) (by omega)
  have hpkd := drop_pickup hI h hret hseq hown mv hmv hnf hinj hd hg2 (by omega)
  obtain ⟨hidle₀, hDM⟩ := drop_mirror hI h hret hseq hown mv hmv hinj hd
  have hg := hd.2.1
  have hlt0 := hd.2.2
  have hgl0 := gap_le (bnc := Bnc L mv) (t - gap (Bnc L mv) t)
  have hb₀ : Bnc L mv (t - gap (Bnc L mv) t) := gap_bnc hg
  obtain ⟨hm, -, -⟩ := hDM (gap (Bnc L mv) t - 1) le_rfl
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set v := mv t₀ with hvd
  set x := mv t with hxd
  set T := 2 * b - t with hT
  rw [show t₀ + 1 + (g - 1) = t by omega] at hm
  have hxv : x ≠ v := by
    rw [hxd, hm]; exact hidle₀ _ (by omega) (by omega)
  have huv : mv b ≠ v := fun e => hvb (t + g) (by omega) (by omega) (htg.trans e.symm)
  set γ := conf (t + 2) x with hγ
  set X := conf t₀ v with hX
  have htwγ : I.twin γ = some X := hpkd
  have htwX : I.twin X = some γ := hI _ _ htwγ
  have hxT : conf T x = γ := by rw [hT, hs3]
  -- `v` sits on `Z` at `T + 1`
  have hvZ : conf (T + 1) v = conf (t₀ + 2) v := by
    rw [hT, hc, Function.update_of_ne (Ne.symm huv), Function.update_self]
  -- `x` left `γ` at `T`
  obtain ⟨α', hoT⟩ := hmv T (by omega)
  rw [hmx] at hoT
  have hxT1 : conf (T + 1) x ≠ γ := by
    rw [← hxT]; exact (move_ne hret (by omega) hoT).symm
  -- `v`'s re-entry into `X` is legal at `T + 1`
  have hXo : I.owner X = v := hown t₀ (by omega) v
  have hγo : I.owner γ = x := hown (t + 2) (by omega) x
  have hcan : I.CanMove (conf (T + 1)) v X := by
    refine ⟨by rw [hvZ]; exact hed, hXo, ?_⟩
    intro j hj e
    rw [htwX] at e
    have hjγ : conf (T + 1) j = γ := (Option.some.inj e).symm
    have hjx : j = x := by rw [← hown (T + 1) (by omega) j, hjγ, hγo]
    rw [hjx] at hjγ
    exact hxT1 hjγ
  have hne : o (T + 1) ≠ some (v, X) := by
    obtain ⟨y, hy⟩ := hmv (T + 1) (by omega)
    rw [hy, hpk, hmx]; intro e
    exact hxv (Prod.mk.inj (Option.some.inj e)).1
  obtain ⟨a, haT, hva, hno⟩ := hseq (T + 1) (by omega) v X hcan hne
  -- the entry of `x` into `γ` at `t + 1` forces `a > t + 1`
  obtain ⟨y₁, ho1⟩ := hmv (t + 1) (by omega)
  rw [hd.1.2] at ho1
  have hy₁ : y₁ = γ := by rw [hγ, show t + 2 = t + 1 + 1 by omega, conf_succ_mover h (by omega) ho1]
  rw [hy₁] at ho1
  have hat : t + 2 ≤ a := by
    by_contra hc'
    exact hno (t + 1) (by omega) (by omega) x γ ho1 htwγ
  -- and `a ≠ T + 1`: there `v` is on `Z ≠ X`
  obtain ⟨A, hoA⟩ := hmv t₀ (by omega)
  obtain ⟨Zs, hoZ⟩ := hmv (t₀ + 1) (by omega)
  rw [hb₀.2] at hoZ
  have hZX : conf (t₀ + 2) v ≠ X := by
    rw [show t₀ + 2 = t₀ + 1 + 1 by omega, conf_succ_mover h (by omega) hoZ]
    exact (no_double_return h hret (by omega) hoA hoZ).1
  have haT' : a ≤ T := by
    by_contra hc'
    have : a = T + 1 := by omega
    rw [this, hvZ] at hva
    exact hZX hva
  -- `x` is on `γ` throughout `[a, T]`
  have hxa : conf a x = γ := stay_back h haT' (by omega) hxT
    (fun τ h1 h2 e => hno τ h1 (by omega) x γ e htwγ) a le_rfl haT'
  -- twin exclusion from `t₀ + 1` on
  have hA : conf (t₀ + 1) v ≠ X := (move_ne hret (by omega) hoA).symm
  exact twin_excl h (Ne.symm hxv) htwX htwγ (a := t₀ + 1) (fun hh => hA hh.1) a (by omega)
    (by omega) ⟨hva, hxa⟩

/-- **The branch is static.**  In the setting of `xend_door`, if `D_v` has the arc `Z → X` then the
step after the un-execution is not a pick-up: it is `v`'s return `Z → X` and the run is back at
the stick configuration (`breakout_return`).  So whether a breakout after a drop ends in (b1) the
breakout return or (b2) an x-end pick-up (or a halt) is decided by a single arc of `D_v`. -/
theorem xend_static (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (htb : t + gap (Bnc L mv) t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t + 2 < L)
    (hed : I.edge (conf (t - gap (Bnc L mv) t + 2) (mv (t - gap (Bnc L mv) t)))
      (conf (t - gap (Bnc L mv) t) (mv (t - gap (Bnc L mv) t)))) :
    mv (2 * b - t + 1) = mv (t - gap (Bnc L mv) t) ∧
      conf (2 * b - t + 2) =
        Function.update (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1)) (mv b)
          (conf (b + 2) (mv b)) := by
  have hcont : mv (2 * b - t + 1) ≠ mv (2 * b - t) := fun e =>
    xend_door hI hS h hret hseq hown mv hmv hnf hinj hd hg2 htb hbb hnob hfwd hL e hed
  exact breakout_return hI hS h hret hseq hown mv hmv hnf hinj hd hg2 htb hbb hnob hfwd
    (by omega) hcont

end Door


/-! ### The pick-up: what is taken, the replay, the forced lineage pass -/

section Pick

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The x-end pick-up takes the breakout's refused hole.**  Setting of `xend_door`.  The drop
bouncer's new state `δ = conf (T + 2) x` is twinned with the breakout router's pre-bounce state
`Q_b = conf b (mv b)` (so `x` is the router that refused the breakout's first move), and `δ` is not
the post-drop state `γ = conf (t + 2) x`: the drop's loop orientation O2 (`x` on `γ`) is gone. -/
theorem xpick_hole (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (htb : t + gap (Bnc L mv) t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t + 2 < L) (hpk : mv (2 * b - t + 1) = mv (2 * b - t)) :
    mv (2 * b - t) = mv t ∧ conf (2 * b - t) (mv t) = conf (t + 2) (mv t) ∧
      I.twin (conf (2 * b - t + 2) (mv t)) = some (conf b (mv b)) ∧
      conf (2 * b - t + 2) (mv t) ≠ conf (t + 2) (mv t) := by
  obtain ⟨hmx, -, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd (by omega) hbb hnob hfwd
    (by omega)
  obtain ⟨hvb, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  obtain ⟨-, -, hs3⟩ := hM (b - t - 1) le_rfl
  rw [show b + 1 + (b - t - 1) = 2 * b - t by omega, show b - (b - t - 1) = t + 1 by omega,
    hd.1.2] at hs3
  set x := mv t with hxd
  set T := 2 * b - t with hT
  obtain ⟨α', hoT⟩ := hmv T (by omega)
  rw [hmx] at hoT
  obtain ⟨δ, ho⟩ := hmv (T + 1) (by omega)
  rw [hpk, hmx] at ho
  have hδ : conf (T + 2) x = δ := conf_succ_mover h (t := T + 1) (by omega) ho
  have hδγ : δ ≠ conf (t + 2) x := by
    rw [← hs3]; exact (no_double_return h hret (by omega) hoT ho).1
  obtain ⟨x', htw', hxo'⟩ := twin_of_nf hnf (t := T + 2) (by omega) x
  rw [hown (T + 2) (by omega) x] at hxo'
  have hpick := mirror_pickup hI h hret hseq hown mv hmv (t := b) (n := b - t - 1) (by omega)
    (by omega) (by omega) hbb.2
    (fun τ a c => by
      have := hnob (τ - 1) (by omega) (by omega)
      rwa [show τ - 1 + 1 = τ by omega] at this)
    hvb hfwd (s := δ) (x := x')
    (by rw [show b + 2 + (b - t - 1) = T + 1 by omega, show b - (b - t - 1) = t + 1 by omega,
          hd.1.2]; exact ho)
    (by rw [show b - (b - t - 1) = t + 1 by omega, hd.1.2]; exact hδγ)
    (by rw [← hδ]; exact htw')
    (by rw [show b - (b - t - 1) = t + 1 by omega, hd.1.2]; exact hxo')
  refine ⟨hmx, hs3, by rw [htw', hpick], by rw [hδ]; exact hδγ⟩

/-- **Virtual acceptance.**  Setting of `xend_door`, and the pick-up's mirror runs bounce-free for
`n = b - t - 1` steps (it replays the breakout epoch forwards; every arc it uses is the reverse of
a mirror move, hence two-way).  Then the replay ends with the breakout router's transit at
`2T - b = 3b - 2t`, and
**`conf (3b - 2t + 1) = conf (b + 1)[x ↦ δ]`**: every router other than the drop bouncer is
exactly where it was right after the breakout's first move — the run continues *as if `x` had
accepted the breakout's refused hole* (the `drop_flip` macro, at a complete mirror). -/
theorem xpick_conf (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (htb : t + gap (Bnc L mv) t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hpk : mv (2 * b - t + 1) = mv (2 * b - t))
    (hfwd₂ : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (2 * b - t + 1 + i) ≠ mv (2 * b - t + i))
    (hL : 3 * b - 2 * t + 1 < L) :
    mv (3 * b - 2 * t) = mv b ∧
      conf (3 * b - 2 * t + 1) =
        Function.update (conf (b + 1)) (mv t) (conf (2 * b - t + 2) (mv t)) ∧
      conf (3 * b - 2 * t) (mv b) = conf (b + 2) (mv b) := by
  obtain ⟨hmx, -, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd (by omega) hbb hnob hfwd
    (by omega)
  obtain ⟨-, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := 2 * b - t) (n := b - t - 1)
    (by omega) (by omega) hpk
    (fun τ a c => by
      have := hfwd (τ - b) (by omega) (by omega)
      rwa [show b + 1 + (τ - b) = τ + 1 by omega, show b + (τ - b) = τ by omega] at this)
    hfwd₂
  obtain ⟨hm, hc, hs⟩ := hM (b - t - 1) le_rfl
  rw [show 2 * b - t + 1 + (b - t - 1) = 3 * b - 2 * t by omega,
    show 2 * b - t - (b - t - 1) = b + 1 by omega, hbb.2] at hm hs
  rw [show 2 * b - t + 2 + (b - t - 1) = 3 * b - 2 * t + 1 by omega,
    show 2 * b - t - (b - t - 1) = b + 1 by omega, hmx] at hc
  rw [show b + 1 + 1 = b + 2 by omega] at hs
  exact ⟨hm, hc, hs⟩

/-- **Forced lineage pass.**  In the setting of `xpick_conf`, the step after the breakout router's
transit is **not** a bounce (a bounce there would pick up the hole the pick-up parked, `{x, v}`,
whose owner on the far side is `v ≠ mv b`; `mirror_pickup`), so it is the continuation into the
twin of the breakout's handle state `Z_b = conf (b + 2) (mv b)`: the control passes into the
breakout's own handle tail. -/
theorem xpick_lineage (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (htb : t + gap (Bnc L mv) t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hpk : mv (2 * b - t + 1) = mv (2 * b - t))
    (hfwd₂ : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (2 * b - t + 1 + i) ≠ mv (2 * b - t + i))
    (hL : 3 * b - 2 * t + 2 < L) :
    mv (3 * b - 2 * t + 1) ≠ mv b ∧
      I.twin (conf (3 * b - 2 * t + 2) (mv (3 * b - 2 * t + 1))) =
        some (conf (b + 2) (mv b)) := by
  obtain ⟨hm, -, hs⟩ := xpick_conf hI h hret hseq hown mv hmv hinj hd hg2 htb hbb hnob
    hfwd hpk hfwd₂ (by omega)
  obtain ⟨hmx, hs3, -, -⟩ := xpick_hole hI h hret hseq hown mv hmv hnf hinj hd hg2 htb hbb
    hnob hfwd (by omega) hpk
  obtain ⟨hvb, -⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  obtain ⟨hvx, -⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := 2 * b - t)
    (n := b - t - 1) (by omega) (by omega) hpk
    (fun τ a c => by
      have := hfwd (τ - b) (by omega) (by omega)
      rwa [show b + 1 + (τ - b) = τ + 1 by omega, show b + (τ - b) = τ by omega] at this)
    hfwd₂
  obtain ⟨htg, -, -⟩ := post_drop hI hS h hret hseq hown mv hmv hnf hinj hd hg2
    (fun τ a c => hnob τ a (by omega)) (by omega)
  have hpkd := drop_pickup hI h hret hseq hown mv hmv hnf hinj hd hg2 (by omega)
  have hg := hd.2.1
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set v := mv t₀ with hvd
  have huv : mv b ≠ v := fun e => hvb (t + g) (by omega) (by omega) (htg.trans e.symm)
  have hne : mv (3 * b - 2 * t + 1) ≠ mv b := by
    intro e
    obtain ⟨A', hoA⟩ := hmv (3 * b - 2 * t) (by omega)
    rw [hm] at hoA
    obtain ⟨s', ho⟩ := hmv (3 * b - 2 * t + 1) (by omega)
    rw [e] at ho
    have hsa : s' ≠ conf (b + 2) (mv b) := by
      rw [← hs]; exact (no_double_return h hret (by omega) hoA ho).1
    obtain ⟨x'', htw'', hxo''⟩ := twin_of_nf hnf (t := 3 * b - 2 * t + 2) (by omega) (mv b)
    have hs'' : conf (3 * b - 2 * t + 2) (mv b) = s' :=
      conf_succ_mover h (t := 3 * b - 2 * t + 1) (by omega) ho
    rw [hown _ (by omega)] at hxo''
    rw [hs''] at htw''
    have hpick := mirror_pickup hI h hret hseq hown mv hmv (t := 2 * b - t) (n := b - t - 1)
      (by omega) (by omega) (by omega) hpk
      (fun τ a c => by
        have := hfwd (τ - b - 1) (by omega) (by omega)
        rwa [show b + 1 + (τ - b - 1) = τ by omega,
          show b + (τ - b - 1) = τ - 1 by omega] at this)
      hvx hfwd₂ (s := s') (x := x'')
      (by rw [show 2 * b - t + 2 + (b - t - 1) = 3 * b - 2 * t + 1 by omega,
            show 2 * b - t - (b - t - 1) = b + 1 by omega, hbb.2]; exact ho)
      (by rw [show 2 * b - t - (b - t - 1) + 1 = b + 2 by omega,
            show 2 * b - t - (b - t - 1) = b + 1 by omega, hbb.2]; exact hsa)
      htw''
      (by rw [show 2 * b - t - (b - t - 1) = b + 1 by omega, hbb.2]; exact hxo'')
    -- the picked-up hole would be `{x, v}`: `s'` would be `X`, owned by `v`
    rw [hmx, hs3] at hpick
    rw [← hpick] at htw''
    have hsX := twin_inj hI htw'' hpkd
    have e1 := owner_mover h (t := 3 * b - 2 * t + 1) (by omega) ho
    rw [hsX, hown _ (by omega)] at e1
    exact huv e1.symm
  refine ⟨hne, ?_⟩
  have hcn := cont_of_ne hI h hret hseq mv hmv (t := 3 * b - 2 * t) (by omega) (by rw [hm]; exact hne)
  rw [hm, hs] at hcn
  exact hcn


/-- **The replay is bounce-free.**  Setting of `xend_door` (x-end pick-up at `T = 2b - t + 1`),
and the drop bouncer `x` does not move inside the breakout epoch (`(t + 1, b)`; otherwise the
pick-up's mirror is a revisit, UB-11).  Then the pick-up's mirror has **no bounce before its last
step**: every arc it uses is the reverse of a move of the breakout's mirror, i.e. a forward arc of
the run, hence two-way, and `mirror_oneway` excludes a bounce in front of a two-way arc.  (The last
step, in front of the breakout router's transit `Z_b → A_b`, is the only place where the replay can
be cut; there the bouncer would be `v` re-entering `X`, `mirror_pickup`.) -/
theorem xpick_replay (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (htb : t + 2 ≤ b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hpk : mv (2 * b - t + 1) = mv (2 * b - t))
    (hxi : ∀ τ, t + 1 < τ → τ < b → mv τ ≠ mv t)
    (hL : 3 * b - 2 * t + 2 < L) :
    ∀ i, 1 ≤ i → i ≤ b - t - 2 → mv (2 * b - t + 1 + i) ≠ mv (2 * b - t + i) := by
  obtain ⟨hmx, -, -⟩ := unexec hI h hret hseq hown mv hmv hinj hd (by omega) hbb hnob hfwd
    (by omega)
  obtain ⟨hvb, hM⟩ := mirror_inj hI h hret hseq hown mv hmv hinj (b := b) (n := b - t - 1)
    (by omega) (by omega) hbb.2 (fun τ a c => hnob τ (by omega) c) hfwd
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi1 hin hbn
  have hne := mirror_oneway hI h hret hseq hown mv hmv (t := 2 * b - t) (n := i - 1) (by omega)
    (by omega) hpk
    (fun τ a c => by
      have := hfwd (τ - b - 1) (by omega) (by omega)
      rwa [show b + 1 + (τ - b - 1) = τ by omega, show b + (τ - b - 1) = τ - 1 by omega] at this)
    (fun τ a c => by
      obtain ⟨hm', -, -⟩ := hM (τ - b - 1) (by omega)
      rw [show b + 1 + (τ - b - 1) = τ by omega] at hm'
      rw [hm', hmx]
      exact hxi _ (by omega) (by omega))
    (fun i' a c => ih i' (by omega) a (by omega))
    (by
      obtain ⟨hm', -, -⟩ := hM (b - t - 1 - i) (by omega)
      rw [show 2 * b - t - (i - 1) - 1 = b + 1 + (b - t - 1 - i) by omega, hm', hmx]
      exact hxi _ (by omega) (by omega))
    (by rw [show 2 * b - t + 2 + (i - 1) = 2 * b - t + 1 + i by omega,
          show 2 * b - t + 1 + (i - 1) = 2 * b - t + i by omega]; exact hbn)
  obtain ⟨hm', hc', hs'⟩ := hM (b - t - 1 - i) (by omega)
  rw [show 2 * b - t - (i - 1) - 1 = b + 1 + (b - t - 1 - i) by omega,
    show 2 * b - t - (i - 1) = b + 2 + (b - t - 1 - i) by omega, hm', hc', hs'] at hne
  have hwb : mv (b - (b - t - 1 - i)) ≠ mv b := hvb _ (by omega) (by omega)
  rw [Function.update_of_ne hwb] at hne
  obtain ⟨s', hos⟩ := hmv (b - (b - t - 1 - i)) (by omega)
  have hst := h (b - (b - t - 1 - i)) (by omega)
  rw [hos] at hst
  apply hne
  rw [conf_succ_mover h (by omega) hos]
  exact hst.1.1

end Pick

/-! ### Sealing: the drop's O2 returns only after a pull-in -/

section Seal

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **First re-entry after a refused release is a pull-in.**  Let `x` leave `γ` at `T` (towards
`v`, the owner of `X = twin γ`) and move again at `T + 1` (so `v` did not take the hole at once).
If `e > T` is the first time after `T` at which `v` enters `X`, then `e ≥ T + 2`, the move before
it is also a move of `v` (`e` is the **second move of a bounce of `v`**, a pull-in of the parked
hole `{x, v}`), and `x` is off `γ` throughout `(T, e]`. -/
theorem pullin_first (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {x v : Fin k} {γ X : Fin m} {T e : ℕ} (hxv : x ≠ v)
    (htw : I.twin γ = some X) (hxT : conf T x = γ) (hmvT : mv T = x)
    (hpk : mv (T + 1) = x) (hTe : T < e) (heL : e < L) (hoe : o e = some (v, X))
    (hfirst : ∀ τ, T < τ → τ < e → o τ ≠ some (v, X)) :
    T + 2 ≤ e ∧ mv (e - 1) = v ∧ ∀ τ, T < τ → τ ≤ e → conf τ x ≠ γ := by
  have he2 : T + 2 ≤ e := by
    by_contra hc
    have : e = T + 1 := by omega
    subst this
    obtain ⟨y, hy⟩ := hmv (T + 1) heL
    rw [hoe, hpk] at hy
    exact hxv (Prod.mk.inj (Option.some.inj hy)).1.symm
  obtain ⟨α', hoT⟩ := hmv T (by omega)
  rw [hmvT] at hoT
  have hγo : I.owner γ = x := by rw [← hxT]; exact hown T (by omega) x
  have hoff : ∀ τ, T < τ → τ ≤ e → conf τ x ≠ γ := by
    intro τ h1 h2 hτ
    obtain ⟨t', ht1, ht2, i, s, hos, hix, htws⟩ :=
      hret x T τ (by omega) (by rw [hτ, hxT]) T le_rfl h1 α' hoT
    rw [hxT] at htws
    have hsX := twin_inj hI htws htw
    subst hsX
    have hiv : i = v := by
      rw [← owner_mover h (by omega) hos, ← owner_mover h (by omega) hoe]
    subst hiv
    rcases Nat.eq_or_lt_of_le ht1 with e' | hlt
    · subst e'; rw [hoT] at hos; exact hix (Prod.mk.inj (Option.some.inj hos)).1.symm
    · exact hfirst t' hlt (by omega) hos
  refine ⟨he2, ?_, hoff⟩
  obtain ⟨y, hoy⟩ := hmv (e - 1) (by omega)
  have hoe' : o (e - 1 + 1) = some (v, X) := by rw [show e - 1 + 1 = e by omega]; exact hoe
  rcases seq_step hI h hret (t := e - 1) (by omega) (hseq (e - 1) (by omega)) hoy hoe' with
    hv | hc
  · exact hv.symm
  · exfalso
    have htwX : I.twin X = some γ := hI _ _ htw
    rw [htwX] at hc
    have hγ' : conf (e - 1) (mv (e - 1)) = γ := (Option.some.inj hc).symm
    have hmx : mv (e - 1) = x := by rw [← hown (e - 1) (by omega) (mv (e - 1)), hγ', hγo]
    rw [hmx] at hγ'
    exact hoff (e - 1) (by omega) (by omega) hγ'


/-- **A lineage pass re-takes a stale handle.**  Let `v` pull in the hole `{v, z}` at `p` (enter
`Z = twin ζ`), and let `z` take it back at `e + 1` (after `v` released it), with `z` idle in
`[p, e]`.  Then `z`'s move into `ζ` was already legal at `p`, so (zero-player) it was a
**back-move** there: `z` had sat on `ζ` before and nobody had entered `Z` since.  Every lineage
pass into a handle tail is paid for by an earlier stay of the tail on the handle (by
`parked_by_bounce`, left by the first move of a bounce = a refusal). -/
theorem lineage_back (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {v z : Fin k} {Z ζ : Fin m} {p e : ℕ} (hpe : p ≤ e) (heL : e + 2 < L) (hvz : v ≠ z)
    (htw : I.twin ζ = some Z) (hop : o p = some (v, Z)) (hoe : o (e + 1) = some (z, ζ))
    (hidle : ∀ τ, p ≤ τ → τ ≤ e → ∀ s, o τ ≠ some (z, s)) : BackAt I conf o p z ζ := by
  have hzS : conf (e + 1) z = conf p z := conf_const h (by omega) (by omega)
    (fun τ h1 h2 s => hidle τ h1 (by omega) s)
  have hst := h (e + 1) (by omega)
  rw [hoe] at hst
  have hZo : I.owner Z = v := owner_mover h (by omega) hop
  have hcan : I.CanMove (conf p) z ζ := by
    refine ⟨by rw [← hzS]; exact hst.1.1, hst.1.2.1, ?_⟩
    intro j hj e'
    rw [htw] at e'
    have hjZ : conf p j = Z := (Option.some.inj e').symm
    have hjv : j = v := by rw [← hown p (by omega) j, hjZ, hZo]
    rw [hjv] at hjZ
    exact move_ne hret (by omega) hop (by rw [hjZ, conf_succ_mover h (by omega) hop])
  exact hseq p (by omega) z ζ hcan (by
    rw [hop]; intro e'; exact hvz (Prod.mk.inj (Option.some.inj e')).1)

/-- **Dead handles.**  In the setting of `lineage_back`, if the tail `z` never sat on `ζ` up to the
pull-in (e.g. the handle has been a hole since time `0`), the lineage pass is impossible.  In
particular the handle of the first bounce of a zero-player run is dead. -/
theorem lineage_dead (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {v z : Fin k} {Z ζ : Fin m} {p e : ℕ} (hpe : p ≤ e) (heL : e + 2 < L) (hvz : v ≠ z)
    (htw : I.twin ζ = some Z) (hop : o p = some (v, Z)) (hoe : o (e + 1) = some (z, ζ))
    (hidle : ∀ τ, p ≤ τ → τ ≤ e → ∀ s, o τ ≠ some (z, s))
    (hnever : ∀ a, a ≤ p → conf a z ≠ ζ) : False := by
  obtain ⟨a, ha, hza, -⟩ := lineage_back h hret hseq hown hpe heL hvz htw hop hoe hidle
  exact hnever a ha hza


open Classical in
/-- **Returning to `γ` costs a pull-in.**  Let `x` leave `γ` at `T` towards `v` (owner of
`X = twin γ`) and move again at `T + 1`.  If `x` is back on `γ` at some `τ > T`, then in between
`v` entered `X` at some `e ∈ [T + 2, τ)` by the **second move of a bounce** (`mv (e - 1) = v`):
every return of `x` to `γ` is preceded by a pull-in of `v` into `X` consuming the parked hole
`{x, v}`. -/
theorem return_needs_pullin (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {x v : Fin k} {γ X : Fin m} {T τ : ℕ} (hxv : x ≠ v)
    (htw : I.twin γ = some X) (hXo : I.owner X = v) (hxT : conf T x = γ) (hmvT : mv T = x)
    (hpk : mv (T + 1) = x) (hTτ : T < τ) (hτL : τ < L) (hτ : conf τ x = γ) :
    ∃ e, T + 2 ≤ e ∧ e < τ ∧ o e = some (v, X) ∧ mv (e - 1) = v := by
  obtain ⟨α', hoT⟩ := hmv T (by omega)
  rw [hmvT] at hoT
  obtain ⟨t', ht1, ht2, i, s, hos, hix, htws⟩ :=
    hret x T τ (by omega) (by rw [hτ, hxT]) T le_rfl hTτ α' hoT
  rw [hxT] at htws
  have hsX := twin_inj hI htws htw
  subst hsX
  have hiv : i = v := by rw [← owner_mover h (by omega) hos, hXo]
  subst hiv
  have hex : ∃ e, T < e ∧ e < τ ∧ o e = some (i, s) := by
    refine ⟨t', ?_, ht2, hos⟩
    rcases Nat.eq_or_lt_of_le ht1 with e' | hlt
    · subst e'; rw [hoT] at hos; exact absurd (Prod.mk.inj (Option.some.inj hos)).1 hxv
    · exact hlt
  set e := Nat.find hex with he
  obtain ⟨he1, he2, he3⟩ := Nat.find_spec hex
  have hmin : ∀ τ', T < τ' → τ' < e → o τ' ≠ some (i, s) := fun τ' a c hc =>
    Nat.find_min hex c ⟨a, by omega, hc⟩
  obtain ⟨h1, h2, -⟩ := pullin_first hI h hret hseq hown mv hmv hxv htw hxT hmvT hpk he1
    (by omega) he3 hmin
  exact ⟨e, h1, he2, he3, h2⟩

/-- **After an x-end pick-up the drop's O2 is sealed.**  Setting of `xend_door`.  If the drop
bouncer `x` is ever back on its post-drop state `γ = conf (t + 2) x` after the pick-up, then in
between `v` re-entered its pre-bounce state `X = conf t₀ v` by the second move of a bounce (a
pull-in of the hole `{x, v}` parked by the pick-up).  Loop orientation O2 is restored only through
such pull-ins. -/
theorem xpick_sealed (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t b : ℕ} (hd : IsDrop L mv t) (hg2 : 2 ≤ gap (Bnc L mv) t)
    (htb : t + gap (Bnc L mv) t < b) (hbb : Bnc L mv b)
    (hnob : ∀ τ, t < τ → τ < b → mv (τ + 1) ≠ mv τ)
    (hfwd : ∀ i, 1 ≤ i → i ≤ b - t - 1 → mv (b + 1 + i) ≠ mv (b + i))
    (hL : 2 * b - t + 2 < L) (hpk : mv (2 * b - t + 1) = mv (2 * b - t))
    {τ : ℕ} (hTτ : 2 * b - t < τ) (hτL : τ < L) (hτ : conf τ (mv t) = conf (t + 2) (mv t)) :
    ∃ e, 2 * b - t + 2 ≤ e ∧ e < τ ∧
      o e = some (mv (t - gap (Bnc L mv) t), conf (t - gap (Bnc L mv) t) (mv (t - gap (Bnc L mv) t))) ∧
      mv (e - 1) = mv (t - gap (Bnc L mv) t) := by
  obtain ⟨hmx, hs3, -, -⟩ := xpick_hole hI h hret hseq hown mv hmv hnf hinj hd hg2 htb hbb hnob
    hfwd hL hpk
  have hpkd := drop_pickup hI h hret hseq hown mv hmv hnf hinj hd hg2 (by omega)
  obtain ⟨hidle₀, hDM⟩ := drop_mirror hI h hret hseq hown mv hmv hinj hd
  have hg := hd.2.1
  have hlt0 := hd.2.2
  have hgl0 := gap_le (bnc := Bnc L mv) (t - gap (Bnc L mv) t)
  obtain ⟨hm, -, -⟩ := hDM (gap (Bnc L mv) t - 1) le_rfl
  rw [show t - gap (Bnc L mv) t + 1 + (gap (Bnc L mv) t - 1) = t by omega] at hm
  have hxv : mv t ≠ mv (t - gap (Bnc L mv) t) := by
    rw [hm]; exact hidle₀ _ (by omega) (by omega)
  exact return_needs_pullin hI h hret hseq hown mv hmv hxv hpkd
    (hown _ (by omega) _) hs3 hmx (by rw [hpk, hmx]) hTτ hτL hτ

end Seal


/-! ### An explicit pick-up at a complete mirror (certified by `decide`)

The macro behind the x-end pick-up — a bounce whose mirror runs *completely* back, a pick-up of
the bounce's refused hole by its refuser, the replay, the transit — on a clean start, where the
first bounce's handle is dead (`lineage_dead`), so the run ends right after the transit.
Five routers `u₀ = 0, q = 1, r = 2, v = 3, z = 4`; seven adjacencies, states `2e, 2e + 1`:
`h₀ = {q, u₀}` (0, 1), `{q, r}` (2, 3), `{r, v}` (4, 5), `{v, q}` (6, 7), `{v, z}` (8, 9),
`{z, u₀}` (10, 11), `{u₀, r}` (12, 13).  Arcs: `q : 2 → 0, 0 → 2, 2 → 7` (no `0 → 7`),
`r : 4 ↔ 3`, `v : 6 → 5, 5 → 8, 8 → 5` (no `6 → 8`).  Start: pointer loop `q → r → v → q`, `u₀`
on `{u₀, r}`, `z` on `{z, u₀}`; holes `h₀` (control) and `{v, z}` (handle).
Run: `q` takes `h₀`; `r, v` go round; `q` refuses `{v, q}`; `v` bounces into its handle; `r, q`
undo (complete mirror, `u₀` refuses `h₀`); `q` picks up `{v, q}`; `r` replays; `v` transits and
releases the handle to `z`, which refuses: the trajectory ends. -/

/-- Owners of the 14 states. -/
def pkOwner : List (Fin 5) := [1, 0, 1, 2, 2, 3, 3, 1, 3, 4, 4, 0, 0, 2]

/-- Arcs of the token digraphs. -/
def pkArcs : List (Fin 14 × Fin 14) :=
  [(2, 0), (0, 2), (2, 7), (4, 3), (3, 4), (6, 5), (5, 8), (8, 5)]

/-- The instance. -/
abbrev pkI : Inst 5 14 where
  owner := fun s => pkOwner.getD s.val 0
  twin := fun s => some (if s.val % 2 = 0 then s + 1 else s - 1)
  edge := fun a b => (a, b) ∈ pkArcs

/-- Start configuration. -/
def pkStart : List (Fin 14) := [12, 2, 4, 6, 10]

/-- Start configuration as a function. -/
def pkC₀ : Conf 5 14 := fun i => pkStart.getD i.val 0

/-- The reference moves. -/
def pkRef : ℕ → Fin 5 × Fin 14
  | 0 => (1, 0) | 1 => (2, 3) | 2 => (3, 5) | 3 => (3, 8) | 4 => (2, 4)
  | 5 => (1, 2) | 6 => (1, 7) | 7 => (2, 3) | _ => (3, 5)

instance pkCanMove_dec (c : Conf 5 14) (i : Fin 5) (s : Fin 14) :
    Decidable (pkI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

lemma pk_localDet_iff (j : ℕ) : LocalDet pkI pkC₀ pkRef j ↔
    ∀ i s, pkI.CanMove (refConf pkC₀ pkRef j) i s → (i, s) ≠ pkRef j →
      ∃ j' < j + 1, refConf pkC₀ pkRef j' i = s ∧
        ∀ j'' < j, j' ≤ j'' → pkI.twin (pkRef j'').2 ≠ some s := by
  unfold LocalDet
  constructor
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩

instance pk_localDet_dec (j : ℕ) : Decidable (LocalDet pkI pkC₀ pkRef j) :=
  decidable_of_iff _ (pk_localDet_iff j).symm

theorem pk_legal : ∀ j < 9, pkI.CanMove (refConf pkC₀ pkRef j) (pkRef j).1 (pkRef j).2 := by
  decide

theorem pk_localDet : ∀ j < 9, LocalDet pkI pkC₀ pkRef j := by decide

theorem pk_first : ∀ j < 9, refConf pkC₀ pkRef j ≠ refConf pkC₀ pkRef 9 := by decide

/-- **Virtual acceptance at a complete mirror**: the end of the run is the configuration right
after the bounce's first move (step 2, `t + 1 = 3`) with the refuser `q` moved onto the refused
hole (state 7) — `xpick_conf` on an instance. -/
theorem pk_flip : refConf pkC₀ pkRef 9 = Function.update (refConf pkC₀ pkRef 3) 1 7 := by
  decide

/-- **The first handle is dead**: at the end the only legal move is `v`'s return into its handle
state (8), a back-move (`lineage_dead`: the tail `z` never sat on its handle state). -/
theorem pk_end : (∀ i s, pkI.CanMove (refConf pkC₀ pkRef 9) i s → (i, s) = (3, 8)) ∧
    pkI.CanMove (refConf pkC₀ pkRef 9) 3 8 ∧ refConf pkC₀ pkRef 4 3 = 8 := by
  decide

/-- **The macro is forced**: every cheapest run from the start to the end configuration has
exactly `9` moves (`det_exact`). -/
theorem pk_exact {conf : ℕ → Conf 5 14} {o : ℕ → Option (Fin 5 × Fin 14)} {L : ℕ}
    (hs : IsShortest pkI conf o L) (h0 : conf 0 = pkC₀)
    (hend : conf L = refConf pkC₀ pkRef 9) : nMoves o L = 9 :=
  det_exact hs h0 pk_localDet pk_legal hend pk_first

end Pickup
end MX

#print axioms MX.Pickup.twin_excl
#print axioms MX.Pickup.xend_door
#print axioms MX.Pickup.xend_static
#print axioms MX.Pickup.xpick_hole
#print axioms MX.Pickup.xpick_replay
#print axioms MX.Pickup.xpick_conf
#print axioms MX.Pickup.xpick_lineage
#print axioms MX.Pickup.return_needs_pullin
#print axioms MX.Pickup.xpick_sealed
#print axioms MX.Pickup.lineage_dead
#print axioms MX.Pickup.pk_exact
#print axioms MX.Pickup.pk_end
