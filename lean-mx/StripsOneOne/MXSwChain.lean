import StripsOneOne.MXLiveHandle

/-!
# Switch chains on a clean start: who can move, what can be picked up (§47, HD round 10)

Hardness side, round 10.  (`MXChain.lean` already exists — §45 anchors, imported by
`StripsOneOne.lean` — so this file has a different name.)  Task: certify a switch chain of length 2,
or show it impossible; after UB-19 the decisive test is a 2-slot ruler.  Neither is reached; this
file proves the structural facts that every attempt ran into: in a zero-player run the start has no
history, and history can only be built from very few seeds.

**Formal results** (namespace `MX.Chain`, no `sorry`, standard axioms).
* *Fresh routers.*  **`fresh_step_rel`** (any reference time `τ`): the first move of a router after
  `τ` is either the re-take of a live handle at `τ` (a back-move at `τ`), or it comes right after the
  first move after `τ` of its `τ`-blocker, along that router's pointer at `τ`.  **`fresh_step`**
  (`τ = 0`, no live handles at time `0`), **`fresh_prefix`**: the first moves of the routers occupy an
  initial segment `0, 1, …, F − 1` of the run; **`frozen_forever`**: a router that has not moved by
  the first time some router moves twice never moves.  So the routers that ever move form the
  initial pointer path from the first mover; all other routers are walls and one-shot pockets.
* *Untouched holes.*  **`untouched_new`**: a router entering an adjacency that has been free since
  time `0` does so from a state it never held before; **`untouched_bounce`**: such an entry after
  time `0` is the second move of a bounce (a pick-up), made from a never-held state entered by the
  move right before.  With `sw_sigma` + `live_birth` (paper, HD-19): every switch chain starts with
  the pick-up of an untouched hole, the number of parked holes equals the number of untouched
  pick-ups so far, and **the first switch after the first bounce is an untouched pick-up from a
  never-held state**.
* *Explicit clean-start S-run* (`pcI`, 5 routers, 14 states, `decide`): `pc_legal`, `pc_localDet`,
  `pc_first`, **`pc_switches`** (bounces 3, 7, 10, 14; only the first is a switch, the others pick up
  the previous bounce's parked hole), **`pc_lineage`** (a lineage pass into a live handle created by
  the run itself: `q` re-takes the start hole it parked by its own bounce), **`pc_rejoin`** (the
  configurations are injective up to step 19, the lineage pass lands on the configuration of step
  4 and the run then retraces its beginning to the start configuration), **`pc_exact`** (cheapest
  distance exactly 19).

**Paper (ro/sec47/paths.md, HD-18, HD-19).**  A length-2 chain (and every ruler) needs a second
untouched pick-up.  After the first bounce the only never-held states are inherited from three
one-sided adjacencies (the refused hole `X₁` for its head, the start hole for its far end, the first
pick-up for its tail), and a pick-up from a never-held state needs the router that just handed the
travelling hole over to refuse its return; when that hand-over was a mirror undo or a replay of a
historical move (the only moves available on a clean start) the return arc exists.  Conjecture
(UB target): **a clean-start zero-player single-lock run has exactly one untouched pick-up in its
injective prefix**, hence at most one switch, hence polynomial reach by `zp_dist_of_switches_w`.
-/

namespace MX
namespace Chain

open SlideProbe ZeroPlayer Pickup LiveHandle

variable {k m : ℕ}

section Fresh

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **First moves after a reference time.**  Let `r = mv t` not move in `[τ, t)` (`τ < t`), and let
its move at `t` enter `e`.  Then either `(r, e)` was a back-move at `τ` (a live handle of `r` at
`τ`: the re-take of a stale stay, a lineage pass), or the move at `t - 1` is the **first move after
`τ`** of its router `j`, and `j` sat at time `τ` on the twin of `e` (a continuation along `j`'s
pointer at `τ`). -/
theorem fresh_step_rel (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {τ t : ℕ} (hτt : τ < t)
    (ht : t < L) (hfirst : ∀ t', τ ≤ t' → t' < t → mv t' ≠ mv t) {e : Fin m}
    (he : o t = some (mv t, e)) :
    BackAt I conf o τ (mv t) e ∨
      (τ ≤ t - 1 ∧ (∀ t', τ ≤ t' → t' < t - 1 → mv t' ≠ mv (t - 1)) ∧
        I.twin e = some (conf τ (mv (t - 1)))) := by
  classical
  set r := mv t with hr
  have hst := h t ht
  rw [he] at hst
  -- `r` is constant on `[τ, t]`
  have hrc : ∀ a, τ ≤ a → a ≤ t → conf a r = conf τ r := fun a h1 h2 =>
    conf_const_mv h mv hmv h1 (by omega) (fun t' h3 h4 => hfirst t' h3 (by omega))
  have hne : conf τ r ≠ e := by
    intro hc
    have h1 := move_ne hret ht he
    rw [conf_succ_mover h ht he, hrc t hτt.le le_rfl] at h1
    exact h1 hc
  by_cases hblk : ∃ j, j ≠ r ∧ I.twin e = some (conf τ j)
  · obtain ⟨j, hjr, htw⟩ := hblk
    -- `j` moved in `[τ, t)`
    have hjm : ∃ t', τ ≤ t' ∧ t' < t ∧ mv t' = j := by
      by_contra hno
      push Not at hno
      have hc : conf t j = conf τ j :=
        conf_const_mv h mv hmv hτt.le ht.le (fun t' h1 h2 e' => hno t' h1 h2 e')
      exact hst.1.2.2 j hjr (by rw [hc]; exact htw)
    let P : ℕ → Prop := fun t' => τ ≤ t' ∧ t' < t ∧ mv t' = j
    have hP : ∃ n, P (τ + n) := by
      obtain ⟨t', h1, h2, h3⟩ := hjm
      exact ⟨t' - τ, by simp only [P]; refine ⟨by omega, by omega, ?_⟩; rw [Nat.add_sub_cancel' h1]; exact h3⟩
    set n := Nat.find hP with hn
    have hspec : P (τ + n) := Nat.find_spec hP
    have hmin : ∀ n' < n, ¬ P (τ + n') := fun n' h' => Nat.find_min hP h'
    set tj := τ + n with htj
    obtain ⟨-, htjt, hmvj⟩ := hspec
    have hjfirst : ∀ t', τ ≤ t' → t' < tj → mv t' ≠ j := by
      intro t' h1 h2 e'
      exact hmin (t' - τ) (by omega) ⟨by omega, by omega, by rw [Nat.add_sub_cancel' h1]; exact e'⟩
    have hjc : conf tj j = conf τ j :=
      conf_const_mv h mv hmv (by omega) (by omega) (fun t' h1 h2 => hjfirst t' h1 h2)
    obtain ⟨sj, hsj⟩ := hmv tj (by omega)
    rw [hmvj] at hsj
    have hjmv : conf tj j ≠ conf (tj + 1) j := move_ne hret (by omega) hsj
    rw [hjc] at hjmv
    by_cases hlt : tj + 1 < t
    · have hcan : I.CanMove (conf (tj + 1)) r e := by
        refine ⟨?_, hst.1.2.1, ?_⟩
        · rw [hrc (tj + 1) (by omega) (by omega), ← hrc t hτt.le le_rfl]; exact hst.1.1
        · intro j' hj' hc
          rw [htw] at hc
          have hjj : j = j' := by
            have e1 := hown τ (by omega) j
            have e2 := hown (tj + 1) (by omega) j'
            rw [Option.some.inj hc] at e1
            rw [← e1, e2]
          subst hjj
          exact hjmv (Option.some.inj hc)
      by_cases ho : o (tj + 1) = some (r, e)
      · exfalso
        obtain ⟨s', hs'⟩ := hmv (tj + 1) (by omega)
        rw [hs'] at ho
        exact hfirst (tj + 1) (by omega) hlt (Prod.mk.inj (Option.some.inj ho)).1
      · obtain ⟨a, ha, hra, hno⟩ := hseq (tj + 1) (by omega) r e hcan ho
        by_cases haτ : τ ≤ a
        · exact absurd (by rw [← hrc a haτ (by omega)]; exact hra) hne
        · exact Or.inl ⟨a, by omega, hra, fun t' h1 h2 => hno t' h1 (by omega)⟩
    · right
      have htj1 : tj = t - 1 := by omega
      rw [← htj1, hmvj]
      exact ⟨by omega, fun t' h1 h2 => hjfirst t' h1 h2, htw⟩
  · push Not at hblk
    have hcan : I.CanMove (conf τ) r e :=
      ⟨by rw [← hrc t hτt.le le_rfl]; exact hst.1.1, hst.1.2.1, fun j hj hc => hblk j hj hc⟩
    by_cases ho : o τ = some (r, e)
    · exfalso
      obtain ⟨s', hs'⟩ := hmv τ (by omega)
      rw [hs'] at ho
      exact hfirst τ le_rfl hτt (Prod.mk.inj (Option.some.inj ho)).1
    · exact Or.inl (hseq τ (by omega) r e hcan ho)

/-- **Fresh routers join only in the prefix (one step).**  If `mv t` moves for the first time at
`t > 0`, then the move at `t - 1` is the first move of its router, and that router sat at time `0` on
the twin of the target of the move at `t` (there are no live handles at time `0`). -/
theorem fresh_step (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {t : ℕ} (hpos : 0 < t)
    (ht : t < L) (hfirst : ∀ t' < t, mv t' ≠ mv t) {e : Fin m} (he : o t = some (mv t, e)) :
    (∀ t' < t - 1, mv t' ≠ mv (t - 1)) ∧ I.twin e = some (conf 0 (mv (t - 1))) := by
  rcases fresh_step_rel h hret hseq hown mv hmv hpos ht (fun t' _ h2 => hfirst t' h2) he with
    hb | ⟨-, h1, h2⟩
  · exfalso
    obtain ⟨a, ha, hra, -⟩ := hb
    have ha0 : a = 0 := by omega
    subst ha0
    have h1 := move_ne hret ht he
    rw [conf_succ_mover h ht he,
      conf_const_mv h mv hmv (Nat.zero_le t) ht.le (fun t' _ h2 => hfirst t' h2)] at h1
    exact h1 hra
  · exact ⟨fun t' h3 => h1 t' (Nat.zero_le _) h3, h2⟩

/-- **Fresh prefix.**  If `mv t` moves for the first time at `t`, then every move at a time `u ≤ t`
is the first move of its router.  So the first moves of the routers occupy an initial segment
`0, 1, …, F - 1` of the run; by `fresh_step` its movers form the pointer path of the start
configuration from the first mover. -/
theorem fresh_prefix (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) :
    ∀ t, t < L → (∀ t' < t, mv t' ≠ mv t) → ∀ u ≤ t, ∀ t' < u, mv t' ≠ mv u := by
  intro t
  induction t with
  | zero => intro _ _ u hu t' ht'; omega
  | succ n ih =>
    intro ht hfirst u hu
    rcases Nat.lt_or_ge u (n + 1) with hlt | hge
    · obtain ⟨e, he⟩ := hmv (n + 1) ht
      have := (fresh_step h hret hseq hown mv hmv (Nat.succ_pos n) ht hfirst he).1
      exact ih (by omega) this u (by omega)
    · have : u = n + 1 := by omega
      subst this
      exact hfirst

/-- **Frozen for ever.**  Let `F < L` be a time at which a router moves for the second time (e.g.
the first bounce, or the first re-entry of the travelling hole into an already moved router).  A
router that does not move in `[0, F)` never moves.  Hence the routers that ever move are exactly the
movers of the first-move prefix, an initial pointer path. -/
theorem frozen_forever (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {F t₀ : ℕ}
    (ht₀ : t₀ < F) (hrep : mv t₀ = mv F) {r : Fin k} (hr : ∀ t < F, mv t ≠ r) :
    ∀ t < L, mv t ≠ r := by
  classical
  intro t ht hmt
  have hex : ∃ n, n < L ∧ mv n = r := ⟨t, ht, hmt⟩
  obtain ⟨hnL, hnr⟩ := Nat.find_spec hex
  set n := Nat.find hex
  have hmin : ∀ n' < n, ¬ (n' < L ∧ mv n' = r) := fun n' h' => Nat.find_min hex h'
  have hfirst : ∀ t' < n, mv t' ≠ mv n := by
    intro t' h1 e; rw [hnr] at e; exact hmin t' h1 ⟨by omega, e⟩
  have hFn : F < n := by
    by_contra hc
    rcases Nat.lt_or_ge n F with h1 | h1
    · exact hr n h1 hnr
    · have : n = F := by omega
      rw [this] at hnr
      exact hr t₀ ht₀ (hrep.trans hnr)
  exact fresh_prefix h hret hseq hown mv hmv n hnL hfirst F hFn.le t₀ ht₀ hrep

/-- **Untouched pick-ups need new states.**  If `y` enters `s` at `t` and the adjacency of `s` was
free at every time `≤ t` (an *untouched* hole: nobody sat on `s` or its twin since time `0`), then `y`
had never held its time-`t` state before `t`: at any earlier time with the same state the move was
legal, and `SeqAt` would have forced it (it cannot be a back-move).  So every chain start of
`sw_sigma` (a switch consuming an untouched hole) is made from a never-held state, entered by the
move right before (`untouched_bounce`). -/
theorem untouched_new (h : IsRun I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t) {t : ℕ}
    (ht : t < L) {y : Fin k} {s : Fin m} (ho : o t = some (y, s))
    (hfree : ∀ a, a ≤ t → conf a y ≠ s ∧ ∀ j, I.twin s ≠ some (conf a j)) :
    ∀ a < t, conf a y ≠ conf t y := by
  intro a hat hc
  have hst := h t ht
  rw [ho] at hst
  have hcan : I.CanMove (conf a) y s :=
    ⟨by rw [hc]; exact hst.1.1, hst.1.2.1, fun j _ => (hfree a hat.le).2 j⟩
  by_cases hoa : o a = some (y, s)
  · exact (hfree (a + 1) (by omega)).1 (conf_succ_mover h (by omega) hoa)
  · obtain ⟨a', ha', hy, -⟩ := hseq a (by omega) y s hcan hoa
    exact (hfree a' (by omega)).1 hy

/-- An untouched pick-up after time `0` is the second move of a bounce of its router. -/
theorem untouched_bounce (h : IsRun I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t) {t : ℕ}
    (ht : t < L) (hpos : 0 < t) {y : Fin k} {s : Fin m} (ho : o t = some (y, s))
    (hfree : ∀ a, a ≤ t → conf a y ≠ s ∧ ∀ j, I.twin s ≠ some (conf a j)) :
    o (t - 1) = some (y, conf t y) := by
  have hne := untouched_new h hseq ht ho hfree (t - 1) (by omega)
  have hst := h (t - 1) (by omega)
  have ht1 : t - 1 + 1 = t := by omega
  cases hot : o (t - 1) with
  | none => rw [hot, ht1] at hst; exact absurd (congrFun hst y).symm hne
  | some st =>
    obtain ⟨i, x⟩ := st
    rw [hot, ht1] at hst
    by_cases hiy : i = y
    · subst hiy; rw [hst.2, Function.update_self]
    · exact absurd (by rw [hst.2, Function.update_of_ne (Ne.symm hiy)]) (Ne.symm hne)

end Fresh

/-! ### A clean-start pick-up chain with a live-handle lineage pass (certified by `decide`)

Five routers `q = 0, r = 1, a = 2, v = 3, z = 4`; seven adjacencies, states `2e, 2e + 1`:
`e_q = {q, r}` (0, 1), `e₁ = {r, a}` (2, 3), `A = {a, v}` (4, 5), `X = {v, q}` (6, 7),
`h₀ = {q, a}` (8, 9), `Z = {v, z}` (10, 11), `{z, r}` (12, 13).  Start: initial pointer cycle
`q → r → a → v → q`, `z` frozen on `{z, r}`; holes `h₀` (start hole, a chord of the cycle) and `Z`.
Arcs: `q : e_q ↔ h₀, e_q ↔ X, X → h₀` (rotor triangle `h₀ → e_q → X → h₀`, no `h₀ → X`);
`r : e₁ ↔ e_q`; `a : A ↔ e₁, e₁ ↔ h₀` (no `A → h₀`); `v : X → A → Z → X`, `A → X` (no `X → Z`,
`Z → A`).
Run (24 moves, back to the start configuration):
prefix `q, r, a, v`; **B1** (3): `q` refuses `X`, `v` picks the untouched `Z`; complete mirror `a, r, q`;
**B2** (7): `a` refuses `h₀`, `q` picks `X` (end-of-mirror pick-up); replay `r, a`; **B3** (10): `v`
refuses `A`, `a` picks `h₀`; mirror `r, q`, `v` re-takes `X`; **B4** (14): `z` refuses `Z`, `v` picks
`A`; replay `q, r`, `a` undoes its pick-up; **lineage pass** (19): `q` re-takes its live handle `h₀`
(parked by its own bounce B2, entered and left by `a` since); `v, a, r, q` restore the start.
B2, B3, B4 are pick-ups of the previous bounce's parked hole (non-switches): a clean start supports
an S-run and a live-handle lineage pass, but only one untouched pick-up (B1), hence only one parked
hole at a time and no second switch. -/

/-- Owners of the 14 states. -/
def pcOwner : List (Fin 5) := [0, 1, 1, 2, 2, 3, 3, 0, 0, 2, 3, 4, 4, 1]

/-- Arcs of the token digraphs. -/
def pcArcs : List (Fin 14 × Fin 14) :=
  [(0, 8), (8, 0), (0, 7), (7, 0), (7, 8), (2, 1), (1, 2), (4, 3), (3, 4), (3, 9), (9, 3),
   (6, 5), (5, 10), (10, 6), (5, 6)]

/-- The instance. -/
abbrev pcI : Inst 5 14 where
  owner := fun s => pcOwner.getD s.val 0
  twin := fun s => some (if s.val % 2 = 0 then s + 1 else s - 1)
  edge := fun a b => (a, b) ∈ pcArcs

/-- Start configuration. -/
def pcStart : List (Fin 14) := [0, 2, 4, 6, 12]

/-- Start configuration as a function. -/
def pcC₀ : Conf 5 14 := fun i => pcStart.getD i.val 0

/-- The reference moves. -/
def pcRef : ℕ → Fin 5 × Fin 14
  | 0 => (0, 8) | 1 => (1, 1) | 2 => (2, 3) | 3 => (3, 5) | 4 => (3, 10) | 5 => (2, 4)
  | 6 => (1, 2) | 7 => (0, 0) | 8 => (0, 7) | 9 => (1, 1) | 10 => (2, 3) | 11 => (2, 9)
  | 12 => (1, 2) | 13 => (0, 0) | 14 => (3, 6) | 15 => (3, 5) | 16 => (0, 7) | 17 => (1, 1)
  | 18 => (2, 3) | 19 => (0, 8) | 20 => (3, 6) | 21 => (2, 4) | 22 => (1, 2) | _ => (0, 0)

instance pcCanMove_dec (c : Conf 5 14) (i : Fin 5) (s : Fin 14) :
    Decidable (pcI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

lemma pc_localDet_iff (j : ℕ) : LocalDet pcI pcC₀ pcRef j ↔
    ∀ i s, pcI.CanMove (refConf pcC₀ pcRef j) i s → (i, s) ≠ pcRef j →
      ∃ j' < j + 1, refConf pcC₀ pcRef j' i = s ∧
        ∀ j'' < j, j' ≤ j'' → pcI.twin (pcRef j'').2 ≠ some s := by
  unfold LocalDet
  constructor
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩

instance pc_localDet_dec (j : ℕ) : Decidable (LocalDet pcI pcC₀ pcRef j) :=
  decidable_of_iff _ (pc_localDet_iff j).symm

theorem pc_legal : ∀ j < 24, pcI.CanMove (refConf pcC₀ pcRef j) (pcRef j).1 (pcRef j).2 := by
  decide

theorem pc_localDet : ∀ j < 24, LocalDet pcI pcC₀ pcRef j := by decide

theorem pc_first : ∀ j < 19, refConf pcC₀ pcRef j ≠ refConf pcC₀ pcRef 19 := by decide

/-- **The lineage pass re-joins history.**  The configurations up to step `19` are pairwise
distinct, the lineage pass (move `19`) produces the configuration of step `4` (right after the first
bounce's first move), and the run then retraces its own beginning back to the start configuration
(`zp_repeat`: nothing new appears after a repeat). -/
theorem pc_rejoin : (∀ i < 20, ∀ j < i, refConf pcC₀ pcRef j ≠ refConf pcC₀ pcRef i) ∧
    refConf pcC₀ pcRef 20 = refConf pcC₀ pcRef 4 ∧ refConf pcC₀ pcRef 24 = pcC₀ := by decide

/-- **Bounces and switches of the injective prefix.**  The bounces are at `3, 7, 10, 14`; the first
is a switch (vacuously, UB's convention) and the other three are pick-ups of the hole parked by the
previous bounce (not switches): one untouched pick-up (B1, state 10), hence one parked hole at a
time. -/
theorem pc_switches :
    (∀ τ < 20, Bnc 20 (fun t => (pcRef t).1) τ ↔ (τ = 3 ∨ τ = 7 ∨ τ = 10 ∨ τ = 14)) ∧
    Sw pcI (refConf pcC₀ pcRef) 20 (fun t => (pcRef t).1) 3 ∧
    ¬ Sw pcI (refConf pcC₀ pcRef) 20 (fun t => (pcRef t).1) 7 ∧
    ¬ Sw pcI (refConf pcC₀ pcRef) 20 (fun t => (pcRef t).1) 10 ∧
    ¬ Sw pcI (refConf pcC₀ pcRef) 20 (fun t => (pcRef t).1) 14 := by
  unfold Sw entA relA
  decide

/-- **A live-handle lineage pass on a clean start.**  `q` sat on `h₀` (state 8) up to step 7 and left
it by the first move of its bounce B2; `a` entered the twin (state 9) at step 11 and left it at
step 18; at step 19 `q` re-takes `h₀` from `X` (state 7), a move that was a back-move at step 11. -/
theorem pc_lineage : refConf pcC₀ pcRef 7 0 = 8 ∧ pcRef 7 = (0, 0) ∧ pcRef 8 = (0, 7) ∧
    pcRef 11 = (2, 9) ∧ pcRef 18 = (2, 3) ∧ pcRef 19 = (0, 8) ∧ refConf pcC₀ pcRef 19 0 = 7 ∧
    (∀ j < 11, 7 < j → pcRef j ≠ (2, 9)) := by
  decide

/-- **Forced**: every cheapest run from the start to the configuration after the lineage pass's
predecessor has exactly `19` moves (`det_exact`). -/
theorem pc_exact {conf : ℕ → Conf 5 14} {o : ℕ → Option (Fin 5 × Fin 14)} {L : ℕ}
    (hs : IsShortest pcI conf o L) (h0 : conf 0 = pcC₀)
    (hend : conf L = refConf pcC₀ pcRef 19) : nMoves o L = 19 :=
  det_exact hs h0 (fun j hj => pc_localDet j (by omega))
    (fun j hj => pc_legal j (by omega)) hend pc_first

end Chain
end MX
