import StripsOneOne.MXDepth
import StripsOneOne.MXSwChain

/-!
# Freshness: untouched entries, streaks and links (§47, upper-bound path, round 11)

Continues `MXDepth.lean` (round 10: `zp_dist_of_untouched`, reach `≤ impB k V` with `V` the number
of *untouched* entries — moves after time `0` into an adjacency no earlier move released) and HD's
`MXSwChain.lean` (`untouched_new`, `untouched_bounce`).  Task of the round: formalise the freshness
forest of UB-21 and bound its chains, so that `V = O(1)` closes the zero-player case.  Outcome: the
forest is formal, but **`V = O(1)` is false** — untouched entries come in *streaks* — so the
`V`-route cannot give a polynomial bound; the round ends with a streak-insensitive reduction
(`zp_dist_of_fresh`).

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms).
* *Bridge.*  `exists_exit`, `mv_of_o`, `mem_untouched`, `mem_untouched_of`; **`untouched_free`** (an
  untouched entry enters an adjacency free since time `0`: HD's hypothesis of `untouched_new`).
* *Predecessor.*  **`untouched_prev`**: the move before an untouched entry `u` is by the same router
  `c`, enters the state `c` leaves at `u` (`entA (u-1) = relA u`), and that state was never held
  before; `untouched_state_inj`, `untouched_card_le` (`V ≤ m` — not `O(1)`).
* *Refusals.*  **`fresh_entry_blocked`** (a first-time entry into `μ` from `σ` needs the twin of `μ`
  occupied at every earlier stay on `σ`), **`fresh_unready`** (the far end of a hole entered untouched
  has no arc into it), **`fresh_refused`** (releasing such a hole before its far end moved is
  refused), **`untouched_streak`** (an untouched entry left at once forces a third move of the same
  router), **`streak_exit`** (a streak hands the travelling hole on only after leaving a hole that an
  earlier move parked towards it).
* *Freshness forest.*  **`untouched_cases`** (every untouched entry is a *streak* entry — `u - 1` is
  untouched or `0` — or a *link* — `relA u` was released earlier by its other end),
  **`untouched_src_inj`** (`u ↦ (relA u, mv u)` injective), **`untouched_rel_fibre`** (at most two
  untouched entries release one adjacency: fan-out ≤ 2, one streak child and one link child),
  **`link_prepared`** (in a link, `c` moved after the other end's entry into `A`).
* *Streak-insensitive reduction.*  `IsFresh` (entry into a never-held state), **`fresh_card`**
  (`≤ m` fresh entries), `untouched_pred_fresh`, **`zp_length_fresh`** (injective single-lock runs:
  if every window without fresh entries imports `≤ C` holes, `L ≤ (m + 1) · impB k C`),
  **`zp_dist_of_fresh`** (end-to-end for zero-player trajectories, arbitrary digraphs, any start).
* *Certified instances* (`decide`).  `stI` (5 routers, 16 states): **`st_untouched`** — a streak
  `c : 0 → 1 → 2 → 3` with two untouched pick-ups in a zero-player, injective, single-lock run
  (`st_run`, `st_ret`, `st_seq`, `st_own`, `st_nofree`, `st_inj`, `st_symm`, `st_single`); with `n`
  petals the same design gives `V = n - 2`.  `lkI` (6 routers, 16 states): **`lk_link`** — a link
  `h₀ → B` produced by first-time forward moves only (no mirror, no replay), `lk_end` (then the run
  halts).

**Paper (ro/sec47/paths.md, UB-22, UB-23).**  HD-19's conjecture "one untouched pick-up per
injective prefix" fails on streaks (`st_untouched`); UB-21's "≤ 3 non-branching chains" fails
(streak children); and even `ℓ ≤ 1` would only give `V ≤ (#roots + #links)·k`, still exponential in
`impB`.  The open quantity is the number of *parked* holes re-taken inside a fresh-free window
(equivalently LRU depth, `zp_dist_of_depth`): `zp_dist_of_fresh` with `C = O(1)` closes the
zero-player case.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe HandleProbe FanIn Chain

variable {k m : ℕ}

section Fresh

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A router that is on `x` at `a` and off `x` at `b` left `x` by a move in `[a, b)`. -/
lemma exists_exit (h : IsRun I conf o L) {z : Fin k} {x : Fin m} {a b : ℕ} (hab : a ≤ b)
    (hbL : b ≤ L) (ha : conf a z = x) (hb : conf b z ≠ x) :
    ∃ t, a ≤ t ∧ t < b ∧ conf t z = x ∧ ∃ s, o t = some (z, s) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd ha hb
  | succ b hab ih =>
    by_cases hbz : conf b z = x
    · by_cases hm : ∃ s, o b = some (z, s)
      · exact ⟨b, hab, by omega, hbz, hm⟩
      · push Not at hm
        exact absurd (by rw [conf_succ_other h (by omega) hm]; exact hbz) hb
    · obtain ⟨t, h1, h2, h3⟩ := ih (by omega) hbz
      exact ⟨t, h1, by omega, h3⟩

lemma mv_of_o {mv : ℕ → Fin k} (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {t : ℕ}
    (ht : t < L) {z : Fin k} {s : Fin m} (ho : o t = some (z, s)) : mv t = z := by
  obtain ⟨s', hs'⟩ := hmv t ht
  rw [hs'] at ho
  exact (Prod.mk.inj (Option.some.inj ho)).1

/-- **Untouched means free since time `0`.**  If no move before `u` released the adjacency entered
at `u` (single locks, owners, no free states, injective), then neither the mover's target state nor
its twin was occupied at any time `≤ u`: exactly the hypothesis of `untouched_new`. -/
theorem untouched_free (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {u : ℕ} (hu : u < L)
    (hun : ∀ τ', τ' < u → relA I conf mv τ' ≠ entA I conf mv u) {s : Fin m}
    (hos : o u = some (mv u, s)) :
    ∀ a, a ≤ u → conf a (mv u) ≠ s ∧ ∀ j, I.twin s ≠ some (conf a j) := by
  have hst := h u hu
  rw [hos] at hst
  have hcs : conf (u + 1) (mv u) = s := conf_succ_mover h hu hos
  obtain ⟨s', hs', hne⟩ := not_freeSt (hnf (u + 1) (by omega) (mv u))
  rw [hcs] at hs' hne
  have hos' : I.owner s = mv u := hst.1.2.1
  have hent : entA I conf mv u = s(mv u, I.owner s') := by
    unfold entA; rw [holeTg_eq (by rw [hcs]; exact hs')]
  have hcu : conf u (mv u) ≠ s := by
    intro e
    apply hinj u (u + 1) (by omega) (by omega)
    rw [hst.2, ← e, Function.update_eq_self]
  intro a ha
  refine ⟨fun e => ?_, fun j e => ?_⟩
  · obtain ⟨t, h1, h2, h3, s₁, h4⟩ := exists_exit h ha (by omega) e hcu
    have hmt := mv_of_o hmv (by omega) h4
    apply hun t h2
    rw [hent]
    unfold relA
    rw [hmt, holeTg_eq (by rw [h3]; exact hs')]
  · have hj : conf a j = s' := by rw [hs'] at e; exact (Option.some.inj e).symm
    have hjw : j = I.owner s' := by rw [← hj, hown a (by omega)]
    have hwc : I.owner s' ≠ mv u := by rw [← hos']; exact hne
    have hwu : conf u (I.owner s') ≠ s' := by
      intro e'
      exact hst.1.2.2 (I.owner s') hwc (by rw [e']; exact hs')
    rw [hjw] at hj
    obtain ⟨t, h1, h2, h3, s₁, h4⟩ := exists_exit h ha (by omega) hj hwu
    have hmt := mv_of_o hmv (by omega) h4
    apply hun t h2
    rw [hent]
    unfold relA
    rw [hmt, holeTg_eq (by rw [h3]; exact hI _ _ hs'), hos', Sym2.eq_swap]

lemma mem_untouched {mv : ℕ → Fin k} {u : ℕ} (hu : u ∈ untouched I conf mv L) :
    1 ≤ u ∧ u < L ∧ ∀ τ', τ' < u → relA I conf mv τ' ≠ entA I conf mv u := by
  classical
  unfold untouched at hu
  rw [Finset.mem_filter, Finset.mem_Ico] at hu
  exact ⟨hu.1.1, hu.1.2, fun τ' h1 h2 => hu.2 ⟨τ', h1, h2⟩⟩

lemma mem_untouched_of {mv : ℕ → Fin k} {u : ℕ} (h1 : 1 ≤ u) (h2 : u < L)
    (h3 : ∀ τ', τ' < u → relA I conf mv τ' ≠ entA I conf mv u) :
    u ∈ untouched I conf mv L := by
  classical
  unfold untouched
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨h1, h2⟩, fun ⟨τ', a, b⟩ => h3 τ' a b⟩

/-- **The predecessor of an untouched entry** (HD's `untouched_new` / `untouched_bounce` in UB
notation).  If `u` is an untouched entry, then the move at `u - 1` is by the same router `c`, it
entered the state `c` leaves at `u` (so `entA (u - 1) = relA u`), and `c` had never held that state
before. -/
theorem untouched_prev (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {u : ℕ}
    (hu : u ∈ untouched I conf mv L) :
    mv (u - 1) = mv u ∧ (∀ a, a < u → conf a (mv u) ≠ conf u (mv u)) ∧
      entA I conf mv (u - 1) = relA I conf mv u := by
  obtain ⟨h1, h2, h3⟩ := mem_untouched hu
  obtain ⟨s, hos⟩ := hmv u h2
  have hfr := untouched_free hI h hown mv hmv hnf hinj h2 h3 hos
  have hnew := untouched_new h hseq h2 hos hfr
  have hb := untouched_bounce h hseq h2 (by omega) hos hfr
  have hm := mv_of_o hmv (by omega) hb
  refine ⟨hm, hnew, ?_⟩
  unfold entA relA
  rw [hm, show u - 1 + 1 = u by omega]

/-- **Untouched entries are made from pairwise distinct states**: the state left at an untouched
entry was never held before, so `u ↦ conf u (mv u)` is injective on untouched entries. -/
theorem untouched_state_inj (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {u u' : ℕ}
    (hu : u ∈ untouched I conf mv L) (hu' : u' ∈ untouched I conf mv L)
    (he : conf u (mv u) = conf u' (mv u')) : u = u' := by
  obtain ⟨-, a2, -⟩ := mem_untouched hu
  obtain ⟨-, b2, -⟩ := mem_untouched hu'
  have hmm : mv u = mv u' := by
    rw [← hown u (by omega) (mv u), ← hown u' (by omega) (mv u'), he]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := (untouched_prev hI h hseq hown mv hmv hnf hinj hu').2.1 u hlt
    exact this (by
      calc conf u (mv u') = conf u (mv u) := by rw [hmm]
        _ = conf u' (mv u') := he)
  · have := (untouched_prev hI h hseq hown mv hmv hnf hinj hu).2.1 u' hlt
    exact this (by
      calc conf u' (mv u) = conf u' (mv u') := by rw [hmm]
        _ = conf u (mv u) := he.symm)

/-- **At most `m` untouched entries** (one never-held state each).  Note: this is *not* `O(1)`;
streaks (`untouched_streak`, the certified instance `stI`) realise `V = deg − 2`. -/
theorem untouched_card_le (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    (untouched I conf mv L).card ≤ m := by
  have hinjOn : Set.InjOn (fun u => conf u (mv u)) (untouched I conf mv L) :=
    fun a ha b hb e => untouched_state_inj hI h hseq hown mv hmv hnf hinj ha hb e
  rw [← Finset.card_image_of_injOn hinjOn]
  exact (Finset.card_le_univ _).trans (by simp)

/-- **Fresh entries need a blocker at every earlier stay.**  If `c` enters `μ` at `τ` and had never
held `μ` up to `τ`, then at every earlier time `a` at which `c` sat on its time-`τ` state, the twin
of `μ` was occupied (else the move was legal at `a`, not a back-move, and not taken). -/
theorem fresh_entry_blocked (h : IsRun I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    {τ : ℕ} (hτ : τ < L) {c : Fin k} {μ : Fin m} (hos : o τ = some (c, μ))
    (hnew : ∀ a, a ≤ τ → conf a c ≠ μ) {a : ℕ} (ha : a < τ) (hst : conf a c = conf τ c) :
    ∃ j, I.twin μ = some (conf a j) := by
  by_contra hno
  push Not at hno
  have hmove := h τ hτ
  rw [hos] at hmove
  have hcan : I.CanMove (conf a) c μ :=
    ⟨by rw [hst]; exact hmove.1.1, hmove.1.2.1, fun j _ => hno j⟩
  by_cases hoa : o a = some (c, μ)
  · exact hnew (a + 1) (by omega) (conf_succ_mover h (by omega) hoa)
  · obtain ⟨a', ha', hca, -⟩ := hseq a (by omega) c μ hcan hoa
    exact hnew a' (by omega) hca

/-- **The far end of a fresh hole is unready.**  If `c` enters `s` at `τ` and neither `s` nor its
twin `s'` was occupied up to `τ` (an untouched hole, `untouched_free`), then the far end
`w = owner s'` has no arc into `s'` from its time-`τ` state. -/
theorem fresh_unready (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {τ : ℕ} (hτ : τ < L) {c : Fin k}
    {s s' : Fin m}
    (hos : o τ = some (c, s)) (hfr : ∀ a, a ≤ τ → conf a c ≠ s ∧ ∀ j, I.twin s ≠ some (conf a j))
    (htw : I.twin s = some s') (hw : I.owner s' ≠ c) :
    ¬ I.edge (conf τ (I.owner s')) s' := by
  intro he
  have hcan : I.CanMove (conf τ) (I.owner s') s' := by
    refine ⟨he, rfl, fun j _ e => ?_⟩
    have hjs : conf τ j = s := by
      have := hI _ _ htw; rw [this] at e; exact (Option.some.inj e).symm
    have hjc : j = c := by
      rw [← hown τ hτ.le j, hjs, owner_mover h hτ hos]
    exact (hfr τ le_rfl).1 (by rw [← hjc]; exact hjs)
  have hne : o τ ≠ some (I.owner s', s') := by
    rw [hos]; intro e; exact hw (Prod.mk.inj (Option.some.inj e)).1.symm
  obtain ⟨a, ha, hca, -⟩ := hseq τ hτ _ _ hcan hne
  exact (hfr a ha).2 (I.owner s') (by rw [hca]; exact htw)

/-- **Releasing a fresh hole is refused.**  Let `c` enter the untouched-free state `s` at `τ`, sit on
it until it leaves at `τ' > τ`, and let the far end `w` of `s` not move in `[τ, τ']`.  Then the move
at `τ' + 1` is again by `c`: the continuation (`w` re-taking the hole) is impossible because `w` is
still on the state from which it refused the hole at `τ` (`fresh_unready`). -/
theorem fresh_refused (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {τ τ' : ℕ} (hττ' : τ < τ') (hτ'L : τ' + 1 < L) {s s' : Fin m}
    (hos : o τ = some (mv τ, s))
    (hfr : ∀ a, a ≤ τ → conf a (mv τ) ≠ s ∧ ∀ j, I.twin s ≠ some (conf a j))
    (htw : I.twin s = some s') (hwc : I.owner s' ≠ mv τ)
    (hon : conf τ' (mv τ) = s) (hmv' : mv τ' = mv τ)
    (hw : ∀ t, τ ≤ t → t ≤ τ' → mv t ≠ I.owner s') : mv (τ' + 1) = mv τ := by
  obtain ⟨x, hox⟩ := hmv τ' (by omega)
  obtain ⟨y, hoy⟩ := hmv (τ' + 1) hτ'L
  rw [hmv'] at hox
  rcases seq_step hI h hret hτ'L (hseq τ' (by omega)) hox hoy with e | hc
  · exact e
  · exfalso
    rw [hon] at hc
    have hys : y = s' := by
      have := hI _ _ hc; rw [htw] at this; exact (Option.some.inj this).symm
    have hown' : I.owner y = mv (τ' + 1) := owner_mover h hτ'L hoy
    rw [hys] at hown'
    have hst := h (τ' + 1) hτ'L
    rw [hoy] at hst
    have hconst : conf (τ' + 1) (I.owner s') = conf τ (I.owner s') :=
      conf_const_mv h mv hmv (by omega) (by omega) (fun t h1 h2 => hw t h1 (by omega))
    apply fresh_unready hI h hseq hown (by omega) hos hfr htw hwc
    have := hst.1.1
    rw [← hown', hys, hconst] at this
    exact this

/-- **Untouched streaks.**  If `c = mv τ` enters an untouched hole at `τ` (`hun`: no earlier
release) and moves again at `τ + 1`, then it moves again at `τ + 2`.  So after an untouched entry
the run continues only by further moves of the same router until it leaves a hole that was *not*
untouched (`streak_exit`). -/
theorem untouched_streak (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {τ : ℕ} (hτ : τ + 2 < L)
    (hun : ∀ τ', τ' < τ → relA I conf mv τ' ≠ entA I conf mv τ)
    (hb : mv (τ + 1) = mv τ) : mv (τ + 2) = mv τ := by
  obtain ⟨s, hos⟩ := hmv τ (by omega)
  have hfr := untouched_free hI h hown mv hmv hnf hinj (by omega) hun hos
  have hcs : conf (τ + 1) (mv τ) = s := conf_succ_mover h (by omega) hos
  obtain ⟨s', hs', hne⟩ := not_freeSt (hnf (τ + 1) (by omega) (mv τ))
  rw [hcs] at hs' hne
  have hos' : I.owner s = mv τ := owner_mover h (by omega) hos
  have hwc : I.owner s' ≠ mv τ := by rw [← hos']; exact hne
  refine fresh_refused hI h hret hseq hown mv hmv (τ := τ) (τ' := τ + 1) (by omega) (by omega)
    hos hfr hs' hwc hcs hb (fun t h1 h2 e => ?_)
  rcases Nat.eq_or_lt_of_le h1 with e' | e'
  · subst e'; exact hwc e.symm
  · have : t = τ + 1 := by omega
    subst this; rw [hb] at e; exact hwc e.symm

/-- **How a streak ends.**  Let `c` move at every time of `[τ, t)` (`t ≥ τ + 2`) and let `t` be a
move of another router.  Then the hole `c` entered at `t - 2` (and left at `t - 1`) was not
untouched: some earlier move released it.  So a streak of untouched pick-ups can hand the travelling
hole on only after `c` has re-entered a hole that an earlier move parked towards `c`. -/
theorem streak_exit (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {t : ℕ} (htL : t < L) (h2 : 2 ≤ t)
    (hsame : mv (t - 1) = mv (t - 2)) (hoth : mv t ≠ mv (t - 1)) :
    ∃ τ', τ' < t - 2 ∧ relA I conf mv τ' = entA I conf mv (t - 2) := by
  by_contra hno
  push Not at hno
  have := untouched_streak hI h hret hseq hown mv hmv hnf hinj (τ := t - 2) (by omega)
    (fun τ' a b => hno τ' a b) (by rw [show t - 2 + 1 = t - 1 by omega]; exact hsame)
  rw [show t - 2 + 2 = t by omega, ← hsame] at this
  exact hoth this

/-- **Streak or link.**  An untouched entry `u` (router `c`, released adjacency `A = relA u`) is
either a *streak* entry — `A` was itself entered untouched at `u - 1` (or `u - 1 = 0`, `A = h₀`) —
or a *link* — `A` had been released earlier, necessarily by its other end (`c` never held it). -/
theorem untouched_cases (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {u : ℕ}
    (hu : u ∈ untouched I conf mv L) :
    (u - 1 = 0 ∨ u - 1 ∈ untouched I conf mv L) ∨
      ∃ r, r < u - 1 ∧ relA I conf mv r = relA I conf mv u ∧ mv r ≠ mv u := by
  obtain ⟨h1, h2, -⟩ := mem_untouched hu
  obtain ⟨hm, hnew, hent⟩ := untouched_prev hI h hseq hown mv hmv hnf hinj hu
  by_cases h0 : u - 1 = 0
  · exact Or.inl (Or.inl h0)
  by_cases hex : ∃ r, r < u - 1 ∧ relA I conf mv r = entA I conf mv (u - 1)
  · obtain ⟨r, hr1, hr2⟩ := hex
    refine Or.inr ⟨r, hr1, by rw [hr2, hent], fun e => ?_⟩
    have hre : relA I conf mv r = relA I conf mv u := by rw [hr2, hent]
    unfold relA at hre
    rw [e] at hre
    have hh := Sym2.congr_right.1 hre
    exact hnew r (by omega) (state_of_holeTg hS hown hnf (by omega) (by omega) hh)
  · push Not at hex
    exact Or.inl (Or.inr (mem_untouched_of (by omega) (by omega) hex))

/-- **Source injectivity.**  Two untouched entries releasing the same adjacency are made by
different routers: `u ↦ (relA u, mv u)` is injective on untouched entries. -/
theorem untouched_src_inj (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {u u' : ℕ}
    (hu : u ∈ untouched I conf mv L) (hu' : u' ∈ untouched I conf mv L)
    (hr : relA I conf mv u = relA I conf mv u') (hm : mv u = mv u') : u = u' := by
  obtain ⟨-, a2, -⟩ := mem_untouched hu
  obtain ⟨-, b2, -⟩ := mem_untouched hu'
  unfold relA at hr
  rw [hm] at hr
  have hh := Sym2.congr_right.1 hr
  have hc := state_of_holeTg hS hown hnf (by omega) (by omega) hh
  refine untouched_state_inj hI h hseq hown mv hmv hnf hinj hu hu' ?_
  rw [hm]; exact hc

/-- **The freshness forest has fan-out two.**  At most two untouched entries release a given
adjacency (one per end).  With `untouched_prev` (the entry right before `u` is `c`'s first entry
into `relA u`) the parent of `u` — the first entry into `relA u` — has at most one *streak* child
(the next move, same router) and one *link* child (the other end). -/
theorem untouched_rel_fibre (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) (A : Sym2 (Fin k)) :
    ((untouched I conf mv L).filter (fun u => relA I conf mv u = A)).card ≤ 2 := by
  classical
  induction A using Sym2.ind with
  | h a b =>
    set F := (untouched I conf mv L).filter (fun u => relA I conf mv u = s(a, b)) with hF
    have hmaps : ∀ u ∈ F, mv u ∈ ({a, b} : Finset (Fin k)) := by
      intro u hu
      rw [hF, Finset.mem_filter] at hu
      have hmem : mv u ∈ s(a, b) := by rw [← hu.2]; unfold relA; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hmem with e | e <;> simp [e]
    have hinjOn : Set.InjOn mv F := by
      intro x hx y hy e
      rw [Finset.mem_coe, hF, Finset.mem_filter] at hx hy
      exact untouched_src_inj hI hS h hseq hown mv hmv hnf hinj hx.1 hy.1
        (by rw [hx.2, hy.2]) e
    exact (Finset.card_le_card_of_injOn mv hmaps hinjOn).trans Finset.card_le_two

/-- **A link needs preparation.**  Let `u` be an untouched entry of `c`, and let `f < u - 1` be an
entry of the other end into `A = relA u`.  Then `c` moved in `(f, u - 1)`: at time `f` the hole `A`
was free and `c` could not take it, so `c` reached the state with the arc into `A` only later.  (In a
link `d` takes `A` at `f`, `c` steps onto a state pointing into `A` while `d` holds it, `d` releases
`A`, `c` enters it for the first time and immediately picks up an untouched hole.) -/
theorem link_prepared (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {u f : ℕ}
    (hu : u ∈ untouched I conf mv L) (hf : f < u - 1)
    (hfe : entA I conf mv f = relA I conf mv u) (hfm : mv f ≠ mv u) :
    ∃ g, f < g ∧ g < u - 1 ∧ mv g = mv u := by
  obtain ⟨h1, h2, -⟩ := mem_untouched hu
  obtain ⟨hm, hnew, -⟩ := untouched_prev hI h hseq hown mv hmv hnf hinj hu
  set c := mv u with hc
  obtain ⟨x, hox⟩ := hmv (u - 1) (by omega)
  rw [hm] at hox
  have hxμ : x = conf u c := by
    have := conf_succ_mover h (by omega) hox
    rw [show u - 1 + 1 = u by omega] at this; exact this.symm
  rw [hxμ] at hox
  have hfresh : ∀ a, a ≤ u - 1 → conf a c ≠ conf u c := fun a ha => hnew a (by omega)
  have hγ : conf f c ≠ conf (u - 1) c := by
    intro e
    obtain ⟨j, hj⟩ := fresh_entry_blocked h hseq (τ := u - 1) (by omega) hox hfresh hf e
    -- the far end `d = mv f` sits on the twin of `μ` at `f`, but enters it at `f`
    set d := mv f with hd
    obtain ⟨sd, hosd⟩ := hmv f (by omega)
    have hcross := sym2_cross hfm (by unfold entA relA at hfe; exact hfe)
    obtain ⟨ν, hν, -⟩ := not_freeSt (hnf u (by omega) c)
    have hνd : I.owner ν = d := by
      have := hcross.2; rw [holeTg_eq hν] at this; exact this
    have hjν : conf f j = ν := by rw [hν] at hj; exact (Option.some.inj hj).symm
    have hjd : j = d := by rw [← hown f (by omega) j, hjν, hνd]
    obtain ⟨t₁, ht₁, -⟩ := not_freeSt (hnf (f + 1) (by omega) d)
    have hown₁ : I.owner t₁ = c := by
      have := hcross.1; rw [holeTg_eq ht₁] at this; exact this
    have hsame : conf (f + 1) d = ν :=
      hS _ _ _ _ ht₁ (hI _ _ hν) (by rw [hown (f + 1) (by omega), hνd])
        (by rw [hown₁, hown u (by omega)])
    apply hinj f (f + 1) (by omega) (by omega)
    have hst := h f (by omega)
    rw [hosd] at hst
    rw [hst.2]
    have hsd : sd = ν := by rw [← conf_succ_mover h (by omega) hosd]; exact hsame
    rw [hsd, ← hjν, hjd, Function.update_eq_self]
  obtain ⟨g, g1, g2, g3⟩ := exists_entry h (by omega) (by omega) hγ rfl
  have hmg := mv_of_o hmv (by omega) g3
  refine ⟨g, ?_, g2, hmg⟩
  rcases Nat.eq_or_lt_of_le g1 with e | e
  · subst e; exact absurd hmg hfm
  · exact e

end Fresh

section FreshWindows

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A **fresh entry**: the move at `τ` enters a state its router had never held up to `τ`. -/
def IsFresh (conf : ℕ → Conf k m) (mv : ℕ → Fin k) (τ : ℕ) : Prop :=
  ∀ a, a ≤ τ → conf a (mv τ) ≠ conf (τ + 1) (mv τ)

open Classical in
/-- **At most `m` fresh entries** (each enters a different state for the first time). -/
theorem fresh_card (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (mv : ℕ → Fin k) :
    ((Finset.range L).filter (IsFresh conf mv)).card ≤ m := by
  set F := (Finset.range L).filter (IsFresh conf mv) with hF
  have key : ∀ a ∈ F, ∀ b ∈ F, a < b → conf (a + 1) (mv a) = conf (b + 1) (mv b) → False := by
    intro a ha b hb hab e
    rw [hF, Finset.mem_filter, Finset.mem_range] at ha hb
    have hm : mv a = mv b := by
      rw [← hown (a + 1) (by omega) (mv a), ← hown (b + 1) (by omega) (mv b), e]
    exact hb.2 (a + 1) (by omega) (by
      calc conf (a + 1) (mv b) = conf (a + 1) (mv a) := by rw [hm]
        _ = conf (b + 1) (mv b) := e)
  have hinjOn : Set.InjOn (fun τ => conf (τ + 1) (mv τ)) F := by
    intro a ha b hb e
    by_contra hab
    rcases Nat.lt_or_gt_of_ne hab with h1 | h1
    · exact key a ha b hb h1 e
    · exact key b hb a ha h1 e.symm
  rw [← Finset.card_image_of_injOn hinjOn]
  exact (Finset.card_le_univ _).trans (by simp)

/-- **Untouched entries follow fresh entries** (`untouched_prev`): if `u` is untouched then the
move at `u - 1` is fresh.  So windows without fresh entries contain no untouched entry after their
second move, and every import of such a window re-takes a parked hole. -/
theorem untouched_pred_fresh (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {u : ℕ}
    (hu : u ∈ untouched I conf mv L) : IsFresh conf mv (u - 1) := by
  obtain ⟨h1, -, -⟩ := mem_untouched hu
  obtain ⟨hm, hnew, -⟩ := untouched_prev hI h hseq hown mv hmv hnf hinj hu
  intro a ha
  rw [hm, show u - 1 + 1 = u by omega]
  exact hnew a (by omega)

open Classical in
/-- **Fresh-free windows decide the length.**  In an injective single-lock run (owners, no free
states, every step a move), if every window `[p, q)` without fresh entries in `(p, q)` imports at
most `C` holes, then `L ≤ (m + 1) · impB k C`.  The run is cut at its `≤ m` fresh entries
(`fresh_card`).  Unlike the untouched count `V` (unbounded on streaks, `st_untouched`), this
hypothesis is insensitive to streaks: a fresh-free window contains no untouched entry after its
second move (`untouched_pred_fresh`), so its imports are re-takes of parked holes. -/
theorem zp_length_fresh (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {C : ℕ}
    (hwin : ∀ p q, p ≤ q → q ≤ L → (∀ τ, p < τ → τ < q → ¬ IsFresh conf mv τ) →
      (impMoves I conf mv p q).card ≤ C) :
    L ≤ (m + 1) * impB k C := by
  have hseg := seg_count (fun t => IsFresh conf mv (t + 1)) (impB k C) L (by
    intro p q hpq hqL hno
    rcases Nat.eq_or_lt_of_le hpq with e | hlt
    · subst e; simp
    have hk : 0 < k := Fin.pos (mv p)
    refine (old_import_window hI hS h hown mv hmv hnf hinj hpq hqL).trans (impB_mono hk ?_)
    refine hwin p q hpq hqL (fun τ h1 h2 => ?_)
    have := hno (τ - 1) (by omega) (by omega)
    rwa [show τ - 1 + 1 = τ by omega] at this) L le_rfl
  refine hseg.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ 1))
  refine le_trans ?_ (fresh_card hown mv)
  refine Finset.card_le_card_of_injOn (fun t => t + 1) ?_ (fun a _ b _ e => by simpa using e)
  intro t ht
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
  exact ⟨by omega, ht.2⟩

/-- **End-to-end from fresh-free windows** (arbitrary digraphs, any start).  Along a zero-player
trajectory (single locks, owners, no free states, every step a move) whose fresh-free windows import
at most `C` holes, every configuration `conf j` is reachable from `conf 0` within
`(m + 1) · impB k C` moves, and every cheapest run to it is that short. -/
theorem zp_dist_of_fresh (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {C : ℕ}
    (hwin : ∀ p q, p ≤ q → q ≤ L → (∀ τ, p < τ → τ < q → ¬ IsFresh conf mv τ) →
      (impMoves I conf mv p q).card ≤ C) {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ (m + 1) * impB k C ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ (m + 1) * impB k C := by
  have hreach := reach_of_inj_bound h hseq mv hmv ((m + 1) * impB k C) fun L' hL' hinj =>
    zp_length_fresh (L := L') hI hS (isRun_mono h hL') (fun t ht => hown t (by omega)) mv
      (fun t ht => hmv t (by omega)) (fun t ht => hnf t (by omega)) hinj
      (fun p q a b c => hwin p q a (by omega) c)
  have hex : ∃ N, N ≤ (m + 1) * impB k C ∧ Reach I (conf 0) (conf j) N := by
    by_cases hjP : j ≤ (m + 1) * impB k C
    · exact ⟨j, hjP, reach_prefix h mv hmv hj⟩
    · obtain ⟨j', hj', e⟩ := hreach j hj
      exact ⟨j', hj', by rw [e]; exact reach_prefix h mv hmv (by omega)⟩
  refine ⟨hex, ?_⟩
  intro conf' o' L' hs h0 hL
  obtain ⟨N, hN, hr⟩ := hex
  exact (hs.2 N (by rw [h0, hL]; exact hr)).trans hN

end FreshWindows

/-! ### A streak with two untouched pick-ups (certified by `decide`)

Five routers `c = 0`, `w₁ … w₄ = 1 … 4`; eight adjacencies `{c, wᵢ}` and the 4-cycle
`w₁ w₂ w₃ w₄`.  States: `c` has `0, 1, 2, 3` (towards `w₁ … w₄`); `wᵢ` has three states (towards `c`,
its successor and its predecessor on the cycle).  Arcs: only `c : 0 → 1 → 2 → 3` (one-way).  Start:
`c` on `0`, every `wᵢ` on its successor state (a pointer 4-cycle).  The run `c : 0 → 1 → 2 → 3` is
zero-player, injective, single-lock, owner-respecting, free-state free and has the return property,
and its moves at times `1` and `2` are **untouched pick-ups** — so "one untouched pick-up per
injective prefix" (HD-19) fails, and `V` is not `O(1)` (with `n` petals `V = n − 2`).  The run is
trivially short: untouched entries must be discounted for streaks. -/

/-- Owners of the 16 states. -/
def stOwner : List (Fin 5) := [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4]

/-- Twin table. -/
def stTwL : List (Fin 16) := [4, 7, 10, 13, 0, 9, 14, 1, 12, 5, 2, 15, 8, 3, 6, 11]

/-- Twin as a function. -/
def stTw (s : Fin 16) : Fin 16 := stTwL.getD s.val 0

/-- The instance. -/
abbrev stI : Inst 5 16 where
  owner := fun s => stOwner.getD s.val 0
  twin := fun s => some (stTw s)
  edge := fun a b => (a, b) ∈ ([(0, 1), (1, 2), (2, 3)] : List (Fin 16 × Fin 16))

/-- Start configuration. -/
def stC₀ : Conf 5 16 := fun i => ([0, 5, 8, 11, 14] : List (Fin 16)).getD i.val 0

/-- Reference moves. -/
def stRef : ℕ → Fin 5 × Fin 16
  | 0 => (0, 1) | 1 => (0, 2) | _ => (0, 3)

instance stCanMove_dec (c : Conf 5 16) (i : Fin 5) (s : Fin 16) :
    Decidable (stI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

lemma st_localDet_iff (j : ℕ) : LocalDet stI stC₀ stRef j ↔
    ∀ i s, stI.CanMove (refConf stC₀ stRef j) i s → (i, s) ≠ stRef j →
      ∃ j' < j + 1, refConf stC₀ stRef j' i = s ∧
        ∀ j'' < j, j' ≤ j'' → stI.twin (stRef j'').2 ≠ some s := by
  unfold LocalDet
  constructor
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩

instance st_localDet_dec (j : ℕ) : Decidable (LocalDet stI stC₀ stRef j) :=
  decidable_of_iff _ (st_localDet_iff j).symm

theorem st_legal : ∀ j < 3, stI.CanMove (refConf stC₀ stRef j) (stRef j).1 (stRef j).2 := by
  decide

theorem st_localDet : ∀ j < 3, LocalDet stI stC₀ stRef j := by decide

theorem st_symm : stI.SymmTwin := by
  have key : ∀ a : Fin 16, stTw (stTw a) = a := by decide
  intro a b e
  have e' : stTw a = b := Option.some.inj e
  show some (stTw b) = some a
  rw [← e', key]

theorem st_single : EarSingleLock stI := by
  have key : ∀ s₁ s₂ : Fin 16, stI.owner s₁ = stI.owner s₂ →
      stI.owner (stTw s₁) = stI.owner (stTw s₂) → s₁ = s₂ := by decide
  intro s₁ s₂ t₁ t₂ h1 h2 h3 h4
  have e1 : stTw s₁ = t₁ := Option.some.inj h1
  have e2 : stTw s₂ = t₂ := Option.some.inj h2
  exact key s₁ s₂ h3 (by rw [e1, e2]; exact h4)

theorem st_nofree : ∀ s, ¬ FreeSt stI s := by
  have key : ∀ s : Fin 16, stI.owner (stTw s) ≠ stI.owner s := by decide
  intro s hf
  exact key s (hf (stTw s) rfl)

theorem st_run : IsRun stI (refConf stC₀ stRef) (fun t => some (stRef t)) 3 := by
  intro t ht
  exact ⟨st_legal t ht, rfl⟩

theorem st_own : ∀ t, t ≤ 3 → ∀ j, stI.owner (refConf stC₀ stRef t j) = j := by
  have key : ∀ t < 4, ∀ j, stI.owner (refConf stC₀ stRef t j) = j := by decide
  exact fun t ht => key t (by omega)

theorem st_inj : ∀ a b, a < b → b ≤ 3 → refConf stC₀ stRef a ≠ refConf stC₀ stRef b := by
  have key : ∀ b < 4, ∀ a < b, refConf stC₀ stRef a ≠ refConf stC₀ stRef b := by decide
  exact fun a b h1 h2 => key b (by omega) a h1

theorem st_ret : RetProp stI (refConf stC₀ stRef) (fun t => some (stRef t)) 3 := by
  have h0 : ∀ t < 3, (stRef t).1 = 0 := by decide
  have hc : ∀ b < 4, ∀ a < b, refConf stC₀ stRef b 0 ≠ refConf stC₀ stRef a 0 := by decide
  intro z a b hb e t₀ h1 h2 s₀ ho
  have hz : z = 0 := by
    have e1 : stRef t₀ = (z, s₀) := Option.some.inj ho
    have e2 := h0 t₀ (by omega)
    rw [e1] at e2; exact e2
  subst hz
  exact absurd e (hc b (by omega) a (by omega))

theorem st_seq : ∀ t, t < 3 → SeqAt stI (refConf stC₀ stRef) (fun t => some (stRef t)) t :=
  fun t ht => seqAt_of_localDet (st_localDet t ht)

/-- **Two untouched pick-ups in a zero-player run** (`decide`): the moves at times `1` and `2`
enter adjacencies released by no earlier move.  All hypotheses of the zero-player theorems hold
(`st_run`, `st_ret`, `st_seq`, `st_own`, `st_nofree`, `st_inj`, `st_symm`, `st_single`). -/
theorem st_untouched :
    untouched stI (refConf stC₀ stRef) (fun t => (stRef t).1) 3 = {1, 2} := by
  have h1 : ∀ τ' < 1, relA stI (refConf stC₀ stRef) (fun t => (stRef t).1) τ' ≠
      entA stI (refConf stC₀ stRef) (fun t => (stRef t).1) 1 := by
    unfold relA entA holeTg; decide
  have h2 : ∀ τ' < 2, relA stI (refConf stC₀ stRef) (fun t => (stRef t).1) τ' ≠
      entA stI (refConf stC₀ stRef) (fun t => (stRef t).1) 2 := by
    unfold relA entA holeTg; decide
  ext u
  constructor
  · intro hu
    obtain ⟨a1, a2, -⟩ := mem_untouched hu
    have : u = 1 ∨ u = 2 := by omega
    rcases this with e | e <;> simp [e]
  · intro hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with e | e <;> subst e
    · exact mem_untouched_of le_rfl (by omega) h1
    · exact mem_untouched_of (by omega) (by omega) h2


/-! ### A root link made of forward moves (certified by `decide`)

Pentagon `d – p – c – q – y – d` (`d = 0, p = 1, c = 2, q = 3, y = 4`), each router holding its
clockwise edge, chord `A = {d, c}` and pendant `B = {c, b}` (`b = 5`, frozen on `{b, d}`) free.
States: `d : P 0, A 1, Y 2, {b,d} 3`; `p : P 4, E 5`; `c : E 6, Q 7, A 8, B 9`; `q : Q 10, Qy 11`;
`y : Qy 12, Y 13`; `b : B 14, {b,d} 15`.  Arcs (all one-way): `d : 0 → 1 → 2`, `p : 5 → 4`,
`c : 7 → 6 → 8 → 9`, `q : 11 → 10`, `y : 13 → 12`.
Run: `d` takes `A` (time 0, `h₀`); `p, c, q, y` continue round the pentagon — `c` steps onto `E`,
which has the arc into `A` (*preparation*, `link_prepared`); `d` releases `A` (time 5); `c` enters `A`
for the first time (6); `p` refuses `E`; `c` picks the untouched `B` (7); then nothing can move.
So a link `h₀ → B` arises from plain forward moves — no mirror, no replay. -/

/-- Owners. -/
def lkOwner : List (Fin 6) := [0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 5]

/-- Twin table. -/
def lkTwL : List (Fin 16) := [4, 8, 13, 15, 0, 6, 5, 10, 1, 14, 7, 12, 11, 2, 9, 3]

/-- Twin as a function. -/
def lkTw (s : Fin 16) : Fin 16 := lkTwL.getD s.val 0

/-- The instance. -/
abbrev lkI : Inst 6 16 where
  owner := fun s => lkOwner.getD s.val 0
  twin := fun s => some (lkTw s)
  edge := fun a b => (a, b) ∈
    ([(0, 1), (1, 2), (5, 4), (7, 6), (6, 8), (8, 9), (11, 10), (13, 12)] :
      List (Fin 16 × Fin 16))

/-- Start configuration. -/
def lkC₀ : Conf 6 16 := fun i => ([0, 5, 7, 11, 13, 15] : List (Fin 16)).getD i.val 0

/-- Reference moves. -/
def lkRef : ℕ → Fin 6 × Fin 16
  | 0 => (0, 1) | 1 => (1, 4) | 2 => (2, 6) | 3 => (3, 10) | 4 => (4, 12) | 5 => (0, 2)
  | 6 => (2, 8) | _ => (2, 9)

instance lkCanMove_dec (c : Conf 6 16) (i : Fin 6) (s : Fin 16) :
    Decidable (lkI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

lemma lk_localDet_iff (j : ℕ) : LocalDet lkI lkC₀ lkRef j ↔
    ∀ i s, lkI.CanMove (refConf lkC₀ lkRef j) i s → (i, s) ≠ lkRef j →
      ∃ j' < j + 1, refConf lkC₀ lkRef j' i = s ∧
        ∀ j'' < j, j' ≤ j'' → lkI.twin (lkRef j'').2 ≠ some s := by
  unfold LocalDet
  constructor
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩

instance lk_localDet_dec (j : ℕ) : Decidable (LocalDet lkI lkC₀ lkRef j) :=
  decidable_of_iff _ (lk_localDet_iff j).symm

theorem lk_legal : ∀ j < 8, lkI.CanMove (refConf lkC₀ lkRef j) (lkRef j).1 (lkRef j).2 := by
  decide

theorem lk_localDet : ∀ j < 8, LocalDet lkI lkC₀ lkRef j := by decide

/-- After the link pick-up nothing can move. -/
theorem lk_end : ∀ i s, ¬ lkI.CanMove (refConf lkC₀ lkRef 8) i s := by decide

theorem lk_symm : lkI.SymmTwin := by
  have key : ∀ a : Fin 16, lkTw (lkTw a) = a := by decide
  intro a b e
  have e' : lkTw a = b := Option.some.inj e
  show some (lkTw b) = some a
  rw [← e', key]

theorem lk_single : EarSingleLock lkI := by
  have key : ∀ s₁ s₂ : Fin 16, lkI.owner s₁ = lkI.owner s₂ →
      lkI.owner (lkTw s₁) = lkI.owner (lkTw s₂) → s₁ = s₂ := by decide
  intro s₁ s₂ t₁ t₂ h1 h2 h3 h4
  have e1 : lkTw s₁ = t₁ := Option.some.inj h1
  have e2 : lkTw s₂ = t₂ := Option.some.inj h2
  exact key s₁ s₂ h3 (by rw [e1, e2]; exact h4)

theorem lk_nofree : ∀ s, ¬ FreeSt lkI s := by
  have key : ∀ s : Fin 16, lkI.owner (lkTw s) ≠ lkI.owner s := by decide
  intro s hf
  exact key s (hf (lkTw s) rfl)

theorem lk_run : IsRun lkI (refConf lkC₀ lkRef) (fun t => some (lkRef t)) 8 := by
  intro t ht
  exact ⟨lk_legal t ht, rfl⟩

theorem lk_own : ∀ t, t ≤ 8 → ∀ j, lkI.owner (refConf lkC₀ lkRef t j) = j := by
  have key : ∀ t < 9, ∀ j, lkI.owner (refConf lkC₀ lkRef t j) = j := by decide
  exact fun t ht => key t (by omega)

theorem lk_inj : ∀ a b, a < b → b ≤ 8 → refConf lkC₀ lkRef a ≠ refConf lkC₀ lkRef b := by
  have key : ∀ b < 9, ∀ a < b, refConf lkC₀ lkRef a ≠ refConf lkC₀ lkRef b := by decide
  exact fun a b h1 h2 => key b (by omega) a h1

theorem lk_ret : RetProp lkI (refConf lkC₀ lkRef) (fun t => some (lkRef t)) 8 := by
  have key : ∀ b < 9, ∀ a < b, ∀ t₀ < b, a ≤ t₀ →
      refConf lkC₀ lkRef b (lkRef t₀).1 ≠ refConf lkC₀ lkRef a (lkRef t₀).1 := by decide
  intro z a b hb e t₀ h1 h2 s₀ ho
  have e1 : lkRef t₀ = (z, s₀) := Option.some.inj ho
  have := key b (by omega) a (by omega) t₀ h2 h1
  rw [e1] at this
  exact absurd e this

theorem lk_seq : ∀ t, t < 8 → SeqAt lkI (refConf lkC₀ lkRef) (fun t => some (lkRef t)) t :=
  fun t ht => seqAt_of_localDet (lk_localDet t ht)

/-- **A root link of forward moves** (`decide`).  The only untouched entry is the pick-up of `B` at
time `7`; it is a *link* (`untouched_cases`, second branch): the adjacency `A = relA 7` was first
entered at time `0` (`h₀`, by `d`), released by `d` at time `5` by a first-time forward move, and `c`
prepared at time `2`. -/
theorem lk_link :
    untouched lkI (refConf lkC₀ lkRef) (fun t => (lkRef t).1) 8 = {7} ∧
    relA lkI (refConf lkC₀ lkRef) (fun t => (lkRef t).1) 5 =
      relA lkI (refConf lkC₀ lkRef) (fun t => (lkRef t).1) 7 ∧
    entA lkI (refConf lkC₀ lkRef) (fun t => (lkRef t).1) 0 =
      relA lkI (refConf lkC₀ lkRef) (fun t => (lkRef t).1) 7 ∧
    (lkRef 5).1 = 0 ∧ (lkRef 2).1 = 2 ∧ (lkRef 7).1 = 2 := by
  have hu : ∀ u < 8, 1 ≤ u → ((∀ τ' < u, relA lkI (refConf lkC₀ lkRef) (fun t => (lkRef t).1) τ' ≠
      entA lkI (refConf lkC₀ lkRef) (fun t => (lkRef t).1) u) ↔ u = 7) := by
    unfold relA entA holeTg; decide
  refine ⟨?_, by unfold relA holeTg; decide, by unfold relA entA holeTg; decide,
    by decide, by decide, by decide⟩
  ext u
  constructor
  · intro hm
    obtain ⟨a1, a2, a3⟩ := mem_untouched hm
    simpa using (hu u a2 a1).1 a3
  · intro hm
    rw [Finset.mem_singleton] at hm
    subst hm
    exact mem_untouched_of (by omega) (by omega) ((hu 7 (by omega) (by omega)).2 rfl)

end ZeroPlayer
end MX
