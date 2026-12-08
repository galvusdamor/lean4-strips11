import StripsOneOne.MXFresh

/-!
# Confinement after the first bounce; zero-player single-lock runs are polynomial (§47, HD round 11)

Hardness side, round 11.  The task was to refute HD-19's conjecture ("one untouched pick-up per
injective prefix") by a second untouched pick-up behind a one-way hand-over, and then to build a
2-slot ruler.  The conjecture was already false on HD's own `swI` (`sw_two_untouched`; UB found the
streak `stI` independently), and UB-23 reduced the zero-player problem to *fresh-free windows*
(`zp_dist_of_fresh`: reach `≤ (m + 1)·impB k C` if every window without fresh entries imports `≤ C`
holes).  This file proves **`C = 13`**: every zero-player single-lock trajectory is polynomial.  So
there is no exponential zero-player family, and no `decide`-certifiable ruler.

**Formal results** (namespace `MX.Untouched`, no `sorry`, standard axioms).  Setting: zero-player
run (`SeqAt`, `RetProp`, owners, every step a move), first bounce `(b - 1, b)` by `v₁ = mv b`; `q`
enters `h₀` at time `0` (far end `p₀`), `x₁` is the head of the hole `X₁` released at `b - 1`.
* *Confinement.*  `unready_of_fresh` (a never-held target was never unblocked while its router sat
  on its pre-state); **`first_fresh`** (the first fresh move after `b` of a router `u ≠ v₁` enters
  the far side of `h₀` or of `X₁`); `IsP0`, `IsX1`, `Trio`; **`no_fresh`**, **`confined`**: a router
  outside the trio `{v₁, p₀, x₁}` holds at every time a state it held before the first bounce.
  **`untouched_trio`** (every untouched pick-up at `t ≥ b` is made by the trio, so streaks happen only
  there), **`dead_pocket`** (an untouched adjacency whose far end is outside the trio is never entered
  by that far end).
* *Imports of fresh-free windows.*  `ptrA` (pointer adjacency), `E1` (initial pointer adjacencies and
  `h₀`); **`ptr_epoch`** (before the first bounce every pointer lies in `E1`: continuations re-enter
  the released adjacency), **`ptr_nontrio`** (non-trio routers point into `E1` for ever),
  **`entA_nonfresh`** (a non-fresh entry enters `E1` or joins two trio routers), `first_change`,
  **`free_at`** (an adjacency entered without a release since `p` was free at `p`), **`imp_inj`**
  (imports enter distinct adjacencies), **`img_step` / `img_mono`** (the number of occupied
  adjacencies never decreases), `isP0_unique`, `isX1_unique`, `trio_card`, **`window_imports`** and
  **`fresh_window_13`** (every fresh-free window imports `≤ 4 + 9 = 13` holes: at most `4` adjacencies
  of `E1` are free at any time, at most `9` trio pairs).
* **`zp_dist_poly`**: along every zero-player trajectory (single locks, symmetric twins, return
  property, owners, no free states, every step a move; arbitrary digraphs, any start) every
  configuration is reachable from the start within `(m + 1)·impB k 13 = (m + 1)(k + 15)^14 k^28`
  moves, and every cheapest run to it is that short.
* `sw_two_untouched` (`decide`): `swI` makes two untouched pick-ups (moves 3 and 7) in an injective
  prefix, the second a link `h₀ → I₃` whose refusal is the dead far end of the picker's own first
  pick-up — no one-way arc needed.

**Paper (ro/sec47/paths.md, HD-20 … HD-22).**  Consequences for HD: by `det_exact` an exponential
lower bound for single-lock MX without free states had to be a zero-player trajectory with an
exponential injective prefix; `zp_dist_poly` excludes it.  Remaining hardness directions lie outside
this setting: intra-token choices (non-zero-player cheapest runs), parallel locks, free states.
-/

namespace MX
namespace Untouched

open SlideProbe ZeroPlayer Chain

variable {k m : ℕ}

section Confine

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **A fresh target is never ready earlier.**  If `u` enters `s` at `e` and never held `s` before,
then at no earlier time `τ` at which `u` sat on its time-`e` state was the move `u ↦ s` unblocked
(zero-player: it would have been a legal non-back move at `τ`). -/
theorem unready_of_fresh (h : IsRun I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    {e : ℕ} (he : e < L) {u : Fin k} {s : Fin m} (ho : o e = some (u, s))
    (hnew : ∀ a, a ≤ e → conf a u ≠ s) {τ : ℕ} (hτ : τ < e) (hσ : conf τ u = conf e u)
    (hfree : ∀ j, j ≠ u → I.twin s ≠ some (conf τ j)) : False := by
  have hst := h e he
  rw [ho] at hst
  have hcan : I.CanMove (conf τ) u s := ⟨by rw [hσ]; exact hst.1.1, hst.1.2.1, hfree⟩
  by_cases hoτ : o τ = some (u, s)
  · exact hnew (τ + 1) (by omega) (conf_succ_mover h (by omega) hoτ)
  · obtain ⟨a, ha, hua, -⟩ := hseq τ (by omega) u s hcan hoτ
    exact hnew a (by omega) hua

/-- **The first fresh move after the first bounce.**  Let the first bounce of a zero-player run be
`(b - 1, b)` (router `mv b`; no bounce before), and let `u ≠ mv b` make at `e > b` a *fresh* move
into `s` (a state it never held), its first fresh move after `b`.  Then `s` is the far side of the
time-`0` move (`twin s` is the state entered at time `0`: `u = p₀`, the far end of `h₀`) or the far
side of the state released by the first bounce (`twin s = conf (b - 1) (mv b)`: `u = x₁`). -/
theorem first_fresh (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {b : ℕ} (hb1 : 1 ≤ b) (hB : mv (b - 1) = mv b) (hfirst : ∀ t, t + 1 < b → mv (t + 1) ≠ mv t)
    {u : Fin k} (hu : u ≠ mv b) {e : ℕ} (hbe : b < e) (heL : e < L) {s : Fin m}
    (ho : o e = some (u, s)) (hnew : ∀ a, a ≤ e → conf a u ≠ s)
    (hmin : ∀ t, b < t → t < e → mv t = u → ∃ a, a ≤ t ∧ conf a u = conf (t + 1) u) :
    (∃ s₀, o 0 = some (mv 0, s₀) ∧ I.twin s = some s₀) ∨
      I.twin s = some (conf (b - 1) (mv b)) := by
  classical
  have hst := h e heL
  rw [ho] at hst
  have hos : I.owner s = u := hst.1.2.1
  -- step 1: `u` held its pre-state before the first bounce
  have hex : ∃ f, conf f u = conf e u := ⟨e, rfl⟩
  set f := Nat.find hex with hf
  have hfspec : conf f u = conf e u := Nat.find_spec hex
  have hfmin : ∀ f' < f, conf f' u ≠ conf e u := fun f' h' => Nat.find_min hex h'
  have hfe : f ≤ e := Nat.find_min' hex rfl
  have hfb : f + 1 ≤ b := by
    by_contra hc
    have hf1 : 1 ≤ f := by omega
    have hmvf : mv (f - 1) = u := by
      by_contra hc'
      have := conf_succ_other h (t := f - 1) (by omega) (x := u) (fun s' e' => by
        obtain ⟨s'', hs''⟩ := hmv (f - 1) (by omega)
        rw [hs''] at e'
        exact hc' (Prod.mk.inj (Option.some.inj e')).1)
      rw [Nat.sub_add_cancel hf1] at this
      exact hfmin (f - 1) (by omega) (by rw [← this]; exact hfspec)
    have hfb' : b < f - 1 := by
      rcases Nat.lt_or_ge (f - 1) (b + 1) with h1 | h1
      · exfalso
        rcases Nat.lt_or_ge (f - 1) b with h2 | h2
        · have : f - 1 = b - 1 := by omega
          rw [this, hB] at hmvf; exact hu hmvf.symm
        · have : f - 1 = b := by omega
          rw [this] at hmvf; exact hu hmvf.symm
      · omega
    obtain ⟨a, ha, hca⟩ := hmin (f - 1) hfb' (by omega) hmvf
    rw [Nat.sub_add_cancel hf1] at hca
    exact hfmin a (by omega) (by rw [hca]; exact hfspec)
  -- step 2: the twin of `s` was occupied at `f`
  by_cases hocc : ∃ j, j ≠ u ∧ I.twin s = some (conf f j)
  swap
  · push Not at hocc
    exact (unready_of_fresh h hseq heL ho hnew (by omega) hfspec hocc).elim
  obtain ⟨d, hdu, htw⟩ := hocc
  set x := conf f d with hx
  have hsx : I.twin x = some s := hI _ _ htw
  have hox : I.owner x = d := hown f (by omega) d
  -- step 3: `d` sat on `x` since time `0`, or entered it at time `0`
  by_cases h0 : conf 0 d = x
  · -- `d` must leave `x` before `e`
    have hde : conf e d ≠ x := fun hc => hst.1.2.2 d hdu (by rw [hc]; exact htw)
    have hmoves : ∃ t, t < L ∧ mv t = d := by
      by_contra hno
      push Not at hno
      have := conf_const_mv h mv hmv (Nat.zero_le e) heL.le (fun t _ h2 => hno t (by omega))
      exact hde (by rw [this, h0])
    set td := Nat.find hmoves with htd
    obtain ⟨htdL, hmtd⟩ := Nat.find_spec hmoves
    have htdmin : ∀ t < td, ¬ (t < L ∧ mv t = d) := fun t h' => Nat.find_min hmoves h'
    have htdb : td < b := by
      by_contra hc
      have hfz := frozen_forever h hret hseq hown mv hmv (F := b) (t₀ := b - 1) (by omega)
        hB (r := d) (fun t ht e' => htdmin t (by omega) ⟨by omega, e'⟩)
      exact hfz td htdL hmtd
    have hctd : conf td d = x := by
      rw [conf_const_mv h mv hmv (Nat.zero_le td) htdL.le
        (fun t _ h2 e' => htdmin t h2 ⟨by omega, e'⟩), h0]
    obtain ⟨y, hy⟩ := hmv td htdL
    rw [hmtd] at hy
    obtain ⟨y', hy'⟩ := hmv (td + 1) (by omega)
    rcases seq_step hI h hret (t := td) (by omega) (hseq td htdL) hy hy' with hb | hc
    · -- a bounce: it is the first bounce
      right
      have htdb' : td + 1 = b := by
        by_contra hc
        exact hfirst td (by omega) (by rw [hb, hmtd])
      have : b - 1 = td := by omega
      rw [this, ← hB, this, hmtd, hctd]
      exact htw
    · -- a continuation into `s`: contradiction
      exfalso
      rw [hctd] at hc
      have hy's : y' = s := by
        have := hI _ _ hc
        rw [hsx] at this
        exact (Option.some.inj this).symm
      have hmv1 : mv (td + 1) = u := by
        rw [← hos, ← hy's]; exact (owner_mover h (by omega) hy').symm
      rw [hmv1, hy's] at hy'
      exact hnew (td + 2) (by omega) (conf_succ_mover h (by omega) hy')
  · obtain ⟨t', -, ht'f, ho'⟩ := exists_entry h (Nat.zero_le f) (by omega) h0 rfl
    rcases Nat.eq_zero_or_pos t' with ht0 | ht0
    · subst ht0
      left
      refine ⟨x, ?_, htw⟩
      rw [ho']
      congr
      exact (mv_of_o hmv (by omega) ho').symm
    · exfalso
      obtain ⟨y, hy⟩ := hmv (t' - 1) (by omega)
      have ht1 : t' - 1 + 1 = t' := by omega
      rw [← ht1] at ho'
      rcases seq_step hI h hret (t := t' - 1) (by omega) (hseq (t' - 1) (by omega)) hy ho' with
        hb | hc
      · have hm' : mv t' = d := mv_of_o hmv (by omega) (by rw [ht1] at ho'; exact ho')
        exact hfirst (t' - 1) (by omega) (by rw [ht1, hm', hb])
      · have hcs : conf (t' - 1) (mv (t' - 1)) = s := by
          rw [hsx] at hc
          exact (Option.some.inj hc).symm
        have hmu : mv (t' - 1) = u := by
          rw [← hos, ← hcs]; exact (hown (t' - 1) (by omega) _).symm
        rw [hmu] at hcs
        exact hnew (t' - 1) (by omega) hcs

/-- `u` is the far end `p₀` of the time-`0` hole `h₀` (it owns the twin of the state entered at
time `0`). -/
def IsP0 (I : Inst k m) (o : ℕ → Option (Fin k × Fin m)) (mv : ℕ → Fin k) (u : Fin k) : Prop :=
  ∃ s s₀, o 0 = some (mv 0, s₀) ∧ I.twin s = some s₀ ∧ I.owner s = u

/-- `u` is the head `x₁` of the hole `X₁` released by the first bounce `(b - 1, b)` (it owns the
twin of the state its router left at `b - 1`). -/
def IsX1 (I : Inst k m) (conf : ℕ → Conf k m) (mv : ℕ → Fin k) (b : ℕ) (u : Fin k) : Prop :=
  ∃ s, I.twin s = some (conf (b - 1) (mv b)) ∧ I.owner s = u

/-- The *trio* of the first bounce: its router `v₁ = mv b`, `p₀` and `x₁`. -/
def Trio (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (mv : ℕ → Fin k)
    (b : ℕ) (u : Fin k) : Prop :=
  u = mv b ∨ IsP0 I o mv u ∨ IsX1 I conf mv b u

/-- **No fresh move outside the trio.**  After the first bounce, every move of a router outside
the trio enters a state the router held before. -/
theorem no_fresh (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {b : ℕ} (hb1 : 1 ≤ b) (hB : mv (b - 1) = mv b) (hfirst : ∀ t, t + 1 < b → mv (t + 1) ≠ mv t)
    {u : Fin k} (hu : ¬ Trio I conf o mv b u) :
    ∀ e, b < e → e < L → mv e = u → ∃ a, a ≤ e ∧ conf a u = conf (e + 1) u := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro hbe heL hme
    by_contra hc
    push Not at hc
    obtain ⟨s, hs⟩ := hmv e heL
    rw [hme] at hs
    have hcs : conf (e + 1) u = s := conf_succ_mover h heL hs
    have hnew : ∀ a, a ≤ e → conf a u ≠ s := fun a ha => by rw [← hcs]; exact hc a ha
    have hu1 : u ≠ mv b := fun e' => hu (Or.inl e')
    have hos : I.owner s = u := owner_mover h heL hs
    rcases first_fresh hI h hret hseq hown mv hmv hb1 hB hfirst hu1 hbe heL hs hnew
      (fun t h1 h2 h3 => ih t h2 h1 (by omega) h3) with ⟨s₀, h0, htw⟩ | htw
    · exact hu (Or.inr (Or.inl ⟨s, s₀, h0, htw, hos⟩))
    · exact hu (Or.inr (Or.inr ⟨s, htw, hos⟩))

/-- **Confinement.**  A router outside the trio of the first bounce holds, at every time, a state
it already held before the first bounce. -/
theorem confined (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {b : ℕ} (hb1 : 1 ≤ b) (hB : mv (b - 1) = mv b)
    (hfirst : ∀ t, t + 1 < b → mv (t + 1) ≠ mv t)
    {u : Fin k} (hu : ¬ Trio I conf o mv b u) :
    ∀ t, t ≤ L → ∃ τ, τ < b ∧ conf τ u = conf t u := by
  have hu1 : u ≠ mv b := fun e' => hu (Or.inl e')
  have hnf := no_fresh hI h hret hseq hown mv hmv hb1 hB hfirst hu
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htL
    rcases Nat.lt_or_ge t b with htb | htb
    · exact ⟨t, htb, rfl⟩
    · have ht1 : 1 ≤ t := by omega
      by_cases hm : mv (t - 1) = u
      · have hbt : b < t - 1 := by
          rcases Nat.lt_or_ge (t - 1) (b + 1) with h1 | h1
          · exfalso
            rcases Nat.lt_or_ge (t - 1) b with h2 | h2
            · have : t - 1 = b - 1 := by omega
              rw [this, hB] at hm; exact hu1 hm.symm
            · have : t - 1 = b := by omega
              rw [this] at hm; exact hu1 hm.symm
          · omega
        obtain ⟨a, ha, hca⟩ := hnf (t - 1) hbt (by omega) hm
        rw [Nat.sub_add_cancel ht1] at hca
        obtain ⟨τ, hτ, hcτ⟩ := ih a (by omega) (by omega)
        exact ⟨τ, hτ, hcτ.trans hca⟩
      · have := conf_succ_other h (t := t - 1) (by omega) (x := u) (fun s' e' => by
          rw [mv_of_o hmv (by omega) e'] at hm; exact hm rfl)
        rw [Nat.sub_add_cancel ht1] at this
        obtain ⟨τ, hτ, hcτ⟩ := ih (t - 1) (by omega) (by omega)
        exact ⟨τ, hτ, hcτ.trans this.symm⟩

/-- **Untouched pick-ups are made by the trio.**  After the first bounce, a router entering an
adjacency that has been free since time `0` belongs to the trio (with `untouched_new`: its state
before the entry is new, which `confined` forbids outside the trio).  So streaks of untouched
pick-ups happen only at `v₁`, `p₀` and `x₁`. -/
theorem untouched_trio (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {b : ℕ} (hb1 : 1 ≤ b) (hB : mv (b - 1) = mv b)
    (hfirst : ∀ t, t + 1 < b → mv (t + 1) ≠ mv t)
    {t : ℕ} (hbt : b ≤ t) (ht : t < L) {y : Fin k} {s : Fin m} (ho : o t = some (y, s))
    (hfree : ∀ a, a ≤ t → conf a y ≠ s ∧ ∀ j, I.twin s ≠ some (conf a j)) :
    Trio I conf o mv b y := by
  by_contra hy
  obtain ⟨τ, hτ, hcτ⟩ := confined hI h hret hseq hown mv hmv hb1 hB hfirst hy t ht.le
  exact untouched_new h hseq ht ho hfree τ (by omega) hcτ

/-- **Dead pockets.**  If an adjacency free since time `0` is entered at `t ≥ b` and its far end `w`
is outside the trio, then `w` never sits on its side of it, at any time: once released, the hole is
parked towards `w` for ever (and for the trio routers too, re-taking such a hole is a fresh entry,
so it never happens inside a fresh-free window). -/
theorem dead_pocket (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {b : ℕ} (hb1 : 1 ≤ b) (hB : mv (b - 1) = mv b)
    (hfirst : ∀ t, t + 1 < b → mv (t + 1) ≠ mv t)
    {t : ℕ} (hbt : b ≤ t) {s x : Fin m} (htw : I.twin s = some x)
    (hfree : ∀ a, a ≤ t → ∀ j, I.twin s ≠ some (conf a j)) {w : Fin k}
    (hwt : ¬ Trio I conf o mv b w) : ∀ t', t' ≤ L → conf t' w ≠ x := by
  intro t' ht' hc
  obtain ⟨τ, hτ, hcτ⟩ := confined hI h hret hseq hown mv hmv hb1 hB hfirst hwt t' ht'
  exact hfree τ (by omega) w (by rw [htw, hcτ, hc])

end Confine

section Imports

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The pointer adjacency of `j` at time `t`. -/
noncomputable def ptrA (I : Inst k m) (conf : ℕ → Conf k m) (t : ℕ) (j : Fin k) :
    Sym2 (Fin k) :=
  s(j, holeTg I (conf t) j)

/-- The adjacencies of the first epoch: the initial pointer adjacencies and `h₀`. -/
noncomputable def E1 (I : Inst k m) (conf : ℕ → Conf k m) (mv : ℕ → Fin k) :
    Finset (Sym2 (Fin k)) :=
  insert (entA I conf mv 0) (Finset.univ.image (ptrA I conf 0))

lemma ptrA_eq_of_conf {t t' : ℕ} {j : Fin k} (he : conf t j = conf t' j) :
    ptrA I conf t j = ptrA I conf t' j := by
  unfold ptrA holeTg; rw [he]

/-- **The first epoch stays in `E1`.**  Before the first bounce every move is a continuation, which
re-enters the adjacency the previous move released (`entA_cont`), so all pointer adjacencies lie in
the initial ones plus `h₀`. -/
theorem ptr_epoch (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {b : ℕ} (hbL : b < L) (hfirst : ∀ t, t + 1 < b → mv (t + 1) ≠ mv t) :
    ∀ τ, τ < b → ∀ j, ptrA I conf τ j ∈ E1 I conf mv := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro hτ j
    rcases Nat.eq_zero_or_pos τ with h0 | hpos
    · subst h0
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · have hτ1 : τ - 1 + 1 = τ := by omega
      by_cases hj : j = mv (τ - 1)
      · subst hj
        have hent : ptrA I conf τ (mv (τ - 1)) = entA I conf mv (τ - 1) := by
          unfold ptrA entA; rw [hτ1]
        rw [hent]
        rcases Nat.eq_zero_or_pos (τ - 1) with h1 | h1
        · rw [h1]; exact Finset.mem_insert_self _ _
        · have hc := entA_cont hI h hret (fun t ht => hseq t (by omega)) hown mv hmv
            (τ := τ - 1 - 1) (by omega) (by
              rw [show τ - 1 - 1 + 1 = τ - 1 by omega]
              have := hfirst (τ - 1 - 1) (by omega)
              rwa [show τ - 1 - 1 + 1 = τ - 1 by omega] at this)
          rw [show τ - 1 - 1 + 1 = τ - 1 by omega] at hc
          rw [hc]
          exact ih (τ - 1 - 1) (by omega) (by omega) _
      · have := conf_succ_other h (t := τ - 1) (by omega) (x := j) (fun s' e' => by
          rw [mv_of_o hmv (by omega) e'] at hj; exact hj rfl)
        rw [hτ1] at this
        rw [ptrA_eq_of_conf this]
        exact ih (τ - 1) (by omega) (by omega) j

/-- **Non-trio routers point into `E1` for ever** (`confined` + `ptr_epoch`). -/
theorem ptr_nontrio (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {b : ℕ} (hb1 : 1 ≤ b) (hbL : b < L) (hB : mv (b - 1) = mv b)
    (hfirst : ∀ t, t + 1 < b → mv (t + 1) ≠ mv t)
    {j : Fin k} (hj : ¬ Trio I conf o mv b j) {t : ℕ} (ht : t ≤ L) :
    ptrA I conf t j ∈ E1 I conf mv := by
  obtain ⟨τ, hτ, hcτ⟩ := confined hI h hret hseq hown mv hmv hb1 hB hfirst hj t ht
  rw [← ptrA_eq_of_conf hcτ]
  exact ptr_epoch hI h hret hseq hown mv hmv hbL hfirst τ hτ j

/-- **Where non-fresh entries go.**  A non-fresh move enters an adjacency of `E1`, unless both its
ends are trio routers.  (If the mover is outside the trio this is `ptr_nontrio`; if only the far end
`w` is, the mover re-enters a state it held, so by `RetProp` `w` entered the twin in between, and
then `w` pointed along the adjacency.) -/
theorem entA_nonfresh (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {b : ℕ} (hb1 : 1 ≤ b) (hbL : b < L) (hB : mv (b - 1) = mv b)
    (hfirst : ∀ t, t + 1 < b → mv (t + 1) ≠ mv t)
    {τ : ℕ} (hτ : τ < L) (hnf : ¬ IsFresh conf mv τ) :
    entA I conf mv τ ∈ E1 I conf mv ∨
      (Trio I conf o mv b (mv τ) ∧ Trio I conf o mv b (holeTg I (conf (τ + 1)) (mv τ))) := by
  by_cases hy : Trio I conf o mv b (mv τ)
  · by_cases hw : Trio I conf o mv b (holeTg I (conf (τ + 1)) (mv τ))
    · exact Or.inr ⟨hy, hw⟩
    · left
      unfold IsFresh at hnf
      push Not at hnf
      obtain ⟨a, ha, hca⟩ := hnf
      obtain ⟨s, hs⟩ := hmv τ hτ
      have hcs : conf (τ + 1) (mv τ) = s := conf_succ_mover h hτ hs
      obtain ⟨t, h1, h2, i, x, hox, hiy, htx⟩ :=
        hret (mv τ) a (τ + 1) (by omega) hca.symm τ ha (by omega) s hs
      rw [hca, hcs] at htx
      have hsx : I.twin s = some x := hI _ _ htx
      have hox' : I.owner x = i := owner_mover h (by omega) hox
      have hw' : holeTg I (conf (τ + 1)) (mv τ) = i := by
        rw [holeTg_eq (by rw [hcs]; exact hsx), hox']
      have hos : I.owner s = mv τ := owner_mover h hτ hs
      have hpt : ptrA I conf (t + 1) i = entA I conf mv τ := by
        unfold ptrA entA
        rw [hw', holeTg_eq (by rw [conf_succ_mover h (by omega) hox]; exact htx), hos,
          Sym2.eq_swap]
      rw [← hpt]
      exact ptr_nontrio hI h hret hseq hown mv hmv hb1 hbL hB hfirst (by rwa [← hw']) (by omega)
  · left
    exact ptr_nontrio hI h hret hseq hown mv hmv hb1 hbL hB hfirst hy (t := τ + 1) (by omega)

/-- The first move of `j` after `p`, when its pointer changed by `T`, releases its pointer
adjacency at `p`. -/
lemma first_change (h : IsRun I conf o L) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {p T : ℕ} (hpT : p ≤ T) (hTL : T ≤ L)
    {j : Fin k} (hne : holeTg I (conf p) j ≠ holeTg I (conf T) j) :
    ∃ t', p ≤ t' ∧ t' < T ∧ mv t' = j ∧ relA I conf mv t' = ptrA I conf p j := by
  have hc : conf T j ≠ conf p j := fun e => hne (by unfold holeTg; rw [e])
  obtain ⟨t, h1, h2, h3, s, h4⟩ := exists_exit h hpT hTL rfl hc
  have hm : mv t = j := mv_of_o hmv (by omega) h4
  refine ⟨t, h1, h2, hm, ?_⟩
  unfold relA ptrA holeTg
  rw [hm, h3]

/-- **An adjacency entered without a release since `p` was free at `p`.** -/
theorem free_at (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {p τ : ℕ} (hpτ : p ≤ τ) (hτ : τ < L)
    (hno : ¬ ∃ τ', p ≤ τ' ∧ τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ) :
    ∀ j, ptrA I conf p j ≠ entA I conf mv τ := by
  intro j hj
  set y := mv τ with hy
  obtain ⟨s, hs⟩ := hmv τ hτ
  have hK : holeTg I (conf τ) y ≠ holeTg I (conf (τ + 1)) y := fun e =>
    move_ne hret hτ hs (state_of_holeTg hS hown hnf (by omega) (by omega) e)
  by_cases hjy : j = y
  · rw [hjy] at hj
    have he : holeTg I (conf p) y = holeTg I (conf (τ + 1)) y := by
      unfold ptrA entA at hj; rw [← hy] at hj; exact Sym2.congr_right.1 hj
    obtain ⟨t', h1, h2, -, h4⟩ := first_change h mv hmv hpτ hτ.le
      (j := y) (by rw [he]; exact fun e => hK e.symm)
    exact hno ⟨t', h1, h2, h4.trans hj⟩
  · have hj' := hj
    unfold ptrA entA at hj'
    rw [← hy] at hj'
    rcases Sym2.eq_iff.1 hj' with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact hjy e1
    · -- `j` is the far end and pointed at `y` at `p`
      by_cases hw : holeTg I (conf (τ + 1)) j = y
      · have hwall := wall_mono (I := I) hI hS h hown hnf (t' := τ) (t := τ + 1) (by omega)
          (by omega) (a := y) (b := j) (Ne.symm hjy) e1.symm hw
        exact hK (hwall.1.trans e1)
      · obtain ⟨t', h1, h2, h3, h4⟩ := first_change h mv hmv (p := p) (T := τ + 1) (by omega) (by omega)
          (j := j) (by rw [e2]; exact fun e => hw e.symm)
        have ht' : t' ≠ τ := fun e => hjy (by rw [← h3, e])
        exact hno ⟨t', h1, by omega, by rw [h4, hj]⟩

/-- **Imports enter distinct adjacencies** (no injectivity needed). -/
theorem imp_inj (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {p q : ℕ} (hqL : q ≤ L) :
    Set.InjOn (entA I conf mv) (impMoves I conf mv p q : Set ℕ) := by
  classical
  have key : ∀ τ₁ τ₂, τ₁ ∈ impMoves I conf mv p q → τ₂ ∈ impMoves I conf mv p q → τ₁ < τ₂ →
      entA I conf mv τ₁ = entA I conf mv τ₂ → False := by
    intro τ₁ τ₂ h1 h2 hlt he
    obtain ⟨hr1, -⟩ := Finset.mem_filter.1 h1
    obtain ⟨hr2, hno2⟩ := Finset.mem_filter.1 h2
    rw [Finset.mem_Ico] at hr1 hr2
    refine free_at hI hS h hret hown mv hmv hnf (p := τ₁ + 1) (τ := τ₂) (by omega) (by omega)
      (fun ⟨τ', a1, a2, a3⟩ => hno2 ⟨τ', by omega, a2, a3⟩) (mv τ₁) ?_
    rw [← he]; rfl
  intro a ha b hb e
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1
  · exact key a b ha hb h1 e
  · exact key b a hb ha h1 e.symm

/-- **The number of occupied adjacencies never decreases** (an entry never lands on an occupied
adjacency; walls cannot form, `wall_mono`). -/
theorem img_step (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {t : ℕ} (ht : t < L) :
    (Finset.univ.image (ptrA I conf t)).card ≤ (Finset.univ.image (ptrA I conf (t + 1))).card := by
  classical
  set A := Finset.univ.image (ptrA I conf t)
  set B := Finset.univ.image (ptrA I conf (t + 1))
  set r := relA I conf mv t
  set e := entA I conf mv t
  have hoth : ∀ j, j ≠ mv t → ptrA I conf (t + 1) j = ptrA I conf t j := fun j hj =>
    ptrA_eq_of_conf (conf_succ_other h ht (fun s' e' => hj (mv_of_o hmv ht e').symm))
  have hsub : insert e (A.erase r) ⊆ B := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (mv t))
    · obtain ⟨hxr, hxA⟩ := Finset.mem_erase.1 hx
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hxA
      have hjm : j ≠ mv t := fun e' => hxr (by rw [← hj, e']; rfl)
      rw [← hj, ← hoth j hjm]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hnot : e ∉ A.erase r := by
    intro hx
    obtain ⟨hxr, hxA⟩ := Finset.mem_erase.1 hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hxA
    by_cases hjm : j = mv t
    · exact hxr (by rw [← hj, hjm]; rfl)
    · have hj' := hj
      unfold ptrA at hj'
      unfold e entA at hj'
      rcases Sym2.eq_iff.1 hj' with ⟨e1, -⟩ | ⟨e1, e2⟩
      · exact hjm e1
      · -- a wall `{mv t, j}` at `t + 1`
        have hw2 : holeTg I (conf (t + 1)) j = mv t := by
          rw [← e2]; unfold holeTg
          rw [conf_succ_other h ht (fun s' e' => hjm (mv_of_o hmv ht e').symm)]
        have hwall := wall_mono hI hS h hown hnf (t' := t) (t := t + 1) (by omega) (by omega)
          (a := mv t) (b := j) (Ne.symm hjm) e1.symm hw2
        apply hxr
        show e = r
        unfold e r entA relA
        rw [hwall.1, ← e1]
  calc A.card ≤ (A.erase r).card + 1 := by
        have := Finset.pred_card_le_card_erase (s := A) (a := r); omega
    _ = (insert e (A.erase r)).card := (Finset.card_insert_of_notMem hnot).symm
    _ ≤ B.card := Finset.card_le_card hsub

theorem img_mono (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) :
    ∀ t, t ≤ L →
      (Finset.univ.image (ptrA I conf 0)).card ≤ (Finset.univ.image (ptrA I conf t)).card := by
  intro t
  induction t with
  | zero => intro _; exact le_rfl
  | succ t ih =>
    intro ht
    exact (ih (by omega)).trans (img_step hI hS h hown mv hmv hnf (by omega))

lemma isP0_unique (hI : I.SymmTwin) (mv : ℕ → Fin k) {u u' : Fin k} (hu : IsP0 I o mv u)
    (hu' : IsP0 I o mv u') : u = u' := by
  obtain ⟨s, s₀, h0, ht, ho⟩ := hu
  obtain ⟨s', s₀', h0', ht', ho'⟩ := hu'
  rw [h0] at h0'
  have e0 : s₀ = s₀' := (Prod.mk.inj (Option.some.inj h0')).2
  subst e0
  have e1 := hI _ _ ht
  rw [hI _ _ ht'] at e1
  rw [← ho, ← ho', Option.some.inj e1]

lemma isX1_unique (hI : I.SymmTwin) (mv : ℕ → Fin k) {b : ℕ} {u u' : Fin k}
    (hu : IsX1 I conf mv b u) (hu' : IsX1 I conf mv b u') : u = u' := by
  obtain ⟨s, ht, ho⟩ := hu
  obtain ⟨s', ht', ho'⟩ := hu'
  have e1 := hI _ _ ht
  rw [hI _ _ ht'] at e1
  rw [← ho, ← ho', Option.some.inj e1]

open Classical in
/-- The trio has at most three members. -/
lemma trio_card (hI : I.SymmTwin) (mv : ℕ → Fin k) (b : ℕ) :
    (Finset.univ.filter (Trio I conf o mv b)).card ≤ 3 := by
  have hsub : Finset.univ.filter (Trio I conf o mv b) ⊆
      insert (mv b) (Finset.univ.filter (IsP0 I o mv) ∪ Finset.univ.filter (IsX1 I conf mv b)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu.2 with e | e | e
    · rw [e]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨by simp, e⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨by simp, e⟩))
  have c1 : (Finset.univ.filter (IsP0 I o mv)).card ≤ 1 := Finset.card_le_one.2 (fun a ha c hc =>
    isP0_unique hI mv (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hc).2)
  have c2 : (Finset.univ.filter (IsX1 I conf mv b)).card ≤ 1 := Finset.card_le_one.2 (fun a ha c hc =>
    isX1_unique hI mv (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hc).2)
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  have := Finset.card_union_le (Finset.univ.filter (IsP0 I o mv))
    (Finset.univ.filter (IsX1 I conf mv b))
  omega

open Classical in
/-- **Fresh-free windows import at most 13 holes.**  Zero-player single-lock run (return property,
owners, no free states, every step a move) with first bounce `(b - 1, b)`.  In a window `[p, q)`
without fresh entries in `(p, q)`, the imported adjacencies are distinct (`imp_inj`), free at `p`
(`free_at`), and lie in `E1` (at most `4` of whose adjacencies are free at any time: non-trio routers
occupy all but `3 + 1` of them, `img_mono`) or join two trio routers (at most `9` pairs). -/
theorem window_imports (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {b : ℕ} (hb1 : 1 ≤ b) (hbL : b < L) (hB : mv (b - 1) = mv b)
    (hfirst : ∀ t, t + 1 < b → mv (t + 1) ≠ mv t)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) (hff : ∀ τ, p < τ → τ < q → ¬ IsFresh conf mv τ) :
    (impMoves I conf mv p q).card ≤ 13 := by
  set T3 := Finset.univ.filter (Trio I conf o mv b) with hT3
  set N := Finset.univ.filter (fun j => ¬ Trio I conf o mv b j) with hN
  set Np := N.image (ptrA I conf p) with hNp
  set imgp := Finset.univ.image (ptrA I conf p) with himgp
  set img0 := Finset.univ.image (ptrA I conf 0) with himg0
  set E := E1 I conf mv with hE
  set TT := (T3 ×ˢ T3).image (fun x => s(x.1, x.2)) with hTT
  have hT3c : T3.card ≤ 3 := trio_card hI mv b
  have hNpE : Np ⊆ E := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact ptr_nontrio hI h hret hseq hown mv hmv hb1 hbL hB hfirst (Finset.mem_filter.1 hj).2 (hpq.trans hqL)
  have himgp : imgp.card ≤ Np.card + 3 := by
    have hsub : imgp ⊆ Np ∪ T3.image (ptrA I conf p) := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      by_cases hj : Trio I conf o mv b j
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨by simp, hj⟩))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨by simp, hj⟩))
    have := Finset.card_union_le Np (T3.image (ptrA I conf p))
    have := (Finset.card_image_le (s := T3) (f := ptrA I conf p))
    have := Finset.card_le_card hsub
    omega
  have hEc : E.card ≤ img0.card + 1 := Finset.card_insert_le _ _
  have h0p : img0.card ≤ imgp.card := img_mono hI hS h hown mv hmv hnf p (hpq.trans hqL)
  have hfree : (E \ Np).card ≤ 4 := by
    have := Finset.card_sdiff_add_card_eq_card hNpE
    omega
  have hTTc : TT.card ≤ 9 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact (Nat.mul_le_mul hT3c hT3c).trans (by norm_num)
  have himp : (impMoves I conf mv p q).image (entA I conf mv) ⊆ (E \ Np) ∪ TT := by
    intro x hx
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hr, hno⟩ := Finset.mem_filter.1 hτ
    rw [Finset.mem_Ico] at hr
    rcases entA_nonfresh hI h hret hseq hown mv hmv hb1 hbL hB hfirst (τ := τ) (by omega)
      (hff τ (by omega) hr.2) with hE' | ⟨t1, t2⟩
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hE', ?_⟩)
      intro hmem
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
      exact free_at hI hS h hret hown mv hmv hnf (p := p) (τ := τ) (by omega) (by omega) hno j hj
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(mv τ, holeTg I (conf (τ + 1)) (mv τ)),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨by simp, t1⟩, Finset.mem_filter.2 ⟨by simp, t2⟩⟩,
        rfl⟩)
  rw [← Finset.card_image_of_injOn (imp_inj hI hS h hret hown mv hmv hnf hqL)]
  refine (Finset.card_le_card himp).trans ((Finset.card_union_le _ _).trans ?_)
  omega

/-- **Every fresh-free window imports at most 13 holes** (with or without a bounce: without one,
every move after the first is a continuation and nothing is imported, `imp_is_pickup`). -/
theorem fresh_window_13 (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) (hff : ∀ τ, p < τ → τ < q → ¬ IsFresh conf mv τ) :
    (impMoves I conf mv p q).card ≤ 13 := by
  classical
  by_cases hb : ∃ t, t + 1 < L ∧ mv (t + 1) = mv t
  · set b₀ := Nat.find hb with hb₀
    obtain ⟨hb₀L, hb₀e⟩ := Nat.find_spec hb
    have hmin : ∀ t < b₀, ¬ (t + 1 < L ∧ mv (t + 1) = mv t) := fun t ht => Nat.find_min hb ht
    refine window_imports hI hS h hret hseq hown mv hmv hnf (b := b₀ + 1) (by omega) hb₀L
      (by rw [Nat.add_sub_cancel]; exact hb₀e.symm) (fun t ht e => hmin t (by omega) ⟨by omega, e⟩)
      hpq hqL hff
  · push Not at hb
    have : impMoves I conf mv p q = ∅ := by
      refine Finset.eq_empty_of_forall_notMem (fun τ hτ => ?_)
      obtain ⟨-, hB⟩ := imp_is_pickup hI h hret (fun t ht => hseq t (by omega)) hown mv hmv hqL hτ
      exact hb (τ - 1) hB.1 hB.2
    rw [this]; simp

/-- **Zero-player single-lock trajectories are polynomial.**  Along a zero-player trajectory
(single locks, symmetric twins, return property, owners, no free states, every step a move;
arbitrary digraphs, any start), every configuration `conf j` is reachable from `conf 0` within
`(m + 1) · impB k 13 = (m + 1)(k + 15)^14 k^28` moves, and every cheapest run to it is that short
(`zp_dist_of_fresh` with `C = 13`, `fresh_window_13`). -/
theorem zp_dist_poly (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ (m + 1) * impB k 13 ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ (m + 1) * impB k 13 :=
  zp_dist_of_fresh hI hS h hseq hown mv hmv hnf
    (fun _ _ hpq hqL hff => fresh_window_13 hI hS h hret hseq hown mv hmv hnf hpq hqL hff) hj

end Imports

/-! ### `swI` already makes two untouched pick-ups

HD-19's conjecture ("exactly one untouched pick-up per injective prefix") failed already on HD's own
certified `swI` (round 9): bounce 1 picks `I₁` (state 8) and the breakout picks `I₃` (state 10),
both adjacencies free since time `0`; the second pick-up is the link `h₀ → I₃` of `v = p₀`, whose
refusal comes from the dead far end of `v`'s own first pick-up (no one-way arc involved).  Both
pick-ups are made by the trio (`v` is `v₁` and `p₀`), as `untouched_trio` requires. -/

open LiveHandle in
theorem sw_two_untouched :
    (∀ a, a ≤ 3 → ∀ j : Fin 6, refConf swC₀ swRef a j ≠ 8 ∧ refConf swC₀ swRef a j ≠ 9) ∧
    (∀ a, a ≤ 7 → ∀ j : Fin 6, refConf swC₀ swRef a j ≠ 10 ∧ refConf swC₀ swRef a j ≠ 11) ∧
    swRef 2 = (2, 5) ∧ swRef 3 = (2, 8) ∧ swRef 6 = (2, 1) ∧ swRef 7 = (2, 10) ∧
    (∀ b < 11, ∀ a < b, refConf swC₀ swRef a ≠ refConf swC₀ swRef b) := by
  decide

end Untouched
end MX
