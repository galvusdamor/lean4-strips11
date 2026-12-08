import StripsOneOne.MXUntouched

/-!
# Fresh-free windows; towards cheapest runs with intra-token choices (§47, UB round 12)

Round 12 of the upper-bound path.  The round started on UB-23's target (a constant bound `C` on the
holes a *fresh-free* window imports, to instantiate `zp_dist_of_fresh`).  HD closed that target in
`MXUntouched.lean` (`fresh_window_13`, `zp_dist_poly`: zero-player single-lock trajectories are
polynomial, `C = 13`, by confinement + hole conservation in `E1`; cross-checked: statement as
claimed, standard axioms).  The round was then redirected to **cheapest runs with intra-token
choices**.  This file contains the import anatomy of zero-player windows, the transfer of
`zp_dist_poly` to cheapest runs that are zero-player on the arcs they use, and the first exchange
lemmas for cheapest runs with choices.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms).
* *Imports and switches (zero-player).*  **`streak_switch`** (a router moving three times in a row
  makes its middle bounce a switch), **`imp_switch`** (every import of a window except the first is
  the pick-up of a switch), **`imp_card_le_switch`** (`|impMoves p q| ≤ #{b ∈ [p, q) : Sw b} + 1`).
* *Door anatomy.*  **`imp_door`** (an import that is not untouched re-takes a door: the last release
  `r` of its adjacency is before the window, by the far end, and the adjacency is neither released
  nor entered during `(r, τ)`); **`door_unready`** (while the door waits, the importer's state has
  no arc into it: interval form of `parked_unready` via `SeqAt` + return property).
* *Sub-instance transfer.*  `restrictI`, `usedArc`, `usedI`, `restrict_isRun`, `restrict_reach`,
  `usedI_isRun`; **`restrict_dist_poly`** (a run that is a zero-player trajectory of some
  sub-instance with fewer arcs is polynomial *in `I`*), **`shortest_poly_of_usedZP`** (a cheapest run
  that is zero-player on the arcs it uses has `≤ (m + 1)·impB k 13` moves).
* *Cheapest runs with choices.*  **`shortcut`** (if `u` leaves `σ`, returns and then moves `σ → s`,
  the hole `s` was blocked at some time of the loop — else moving to `s` at once is cheaper),
  **`no_postpone`** (a router never comes back to take a door that was open, parked towards it,
  when it left), **`fresh_postpone_virgin`** (a postponed fresh move enters a hole that was virgin
  when it was passed up: the cheapest-run form of `unready_of_fresh`).

**Paper (ro/sec47/paths.md, UB-24, UB-25).**  UB-24's re-streak is excluded by HD's hole
conservation (HD-22).  For cheapest runs, `SeqAt` fails in exactly three ways on the used-arc
instance: delayed doors (concurrency), abandoned options (choice; `no_postpone` forbids returning to
them while they stay open), and virgin races; the zero-player proof (first epoch, trio, `E1`) is
sequential, and its window bound does not survive concurrency, so the lift needs a multi-walker
version of confinement.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe HandleProbe FanIn Chain

variable {k m : ℕ}

section Streak

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Streak bounces are switches.**  If one router `c` moves at `b - 1`, `b` and `b + 1`, then
the bounce `b` is a switch: its pick-up does not re-enter the adjacency released at `b - 1` (that
would put `c` back on its time-`b - 1` state with no other router entering the twin in between,
against the return property). -/
theorem streak_switch (hS : EarSingleLock I) (hret : RetProp I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    {b : ℕ} (hb1 : 1 ≤ b) (hbL : b + 1 < L) (h1 : mv b = mv (b - 1)) (h2 : mv (b + 1) = mv b) :
    Sw I conf L mv b := by
  have hB : Bnc L mv (b - 1) := ⟨by omega, by rw [show b - 1 + 1 = b by omega]; exact h1⟩
  have hgap : gap (Bnc L mv) b = 1 := by
    have := gap_succ_of (bnc := Bnc L mv) hB
    rwa [show b - 1 + 1 = b by omega] at this
  refine ⟨⟨hbL, h2⟩, fun ⟨_, he⟩ => ?_⟩
  rw [hgap] at he
  unfold entA relA at he
  rw [h2, h1] at he
  have hh := Sym2.congr_right.1 he
  have hst := state_of_holeTg hS hown hnf (by omega) (by omega) hh
  obtain ⟨s₀, hs₀⟩ := hmv (b - 1) (by omega)
  obtain ⟨t, t1, t2, i, s, hos, hi, -⟩ :=
    hret (mv (b - 1)) (b - 1) (b + 1 + 1) (by omega) hst (b - 1) le_rfl (by omega) s₀ hs₀
  have hmt := mv_of_o hmv (by omega) hos
  apply hi
  rw [← hmt]
  rcases (show t = b - 1 ∨ t = b ∨ t = b + 1 by omega) with e | e | e
  · rw [e]
  · rw [e, h1]
  · rw [e, h2, h1]

/-- **Imports after the first are switch pick-ups.**  If `τ' < τ` are both import moves of the
window `[p, q)` of a zero-player run, then the bounce `τ - 1` whose pick-up is `τ` is a switch: its
previous bounce lies in `[τ' - 1, τ - 1)`, inside the window, and released an adjacency inside the
window, which the import `τ` does not enter. -/
theorem imp_switch (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {p q τ τ' : ℕ}
    (hqL : q ≤ L) (hτ : τ ∈ impMoves I conf mv p q) (hτ' : τ' ∈ impMoves I conf mv p q)
    (hlt : τ' < τ) : Sw I conf L mv (τ - 1) := by
  classical
  obtain ⟨hr, hno⟩ := Finset.mem_filter.1 hτ
  obtain ⟨hr', -⟩ := Finset.mem_filter.1 hτ'
  rw [Finset.mem_Ico] at hr hr'
  have hb := (imp_is_pickup hI h hret hseq hown mv hmv hqL hτ).2
  have hb' := (imp_is_pickup hI h hret hseq hown mv hmv hqL hτ').2
  refine ⟨hb, fun ⟨_, he⟩ => ?_⟩
  have hgle : gap (Bnc L mv) (τ - 1) ≤ τ - τ' := by
    by_contra hc
    exact gap_free (bnc := Bnc L mv) (t := τ - 1) (τ' - 1) (by omega) (by omega) hb'
  apply hno ⟨τ - 1 - gap (Bnc L mv) (τ - 1), by omega, by omega, ?_⟩
  rw [← he, show τ - 1 + 1 = τ by omega]

open Classical in
/-- **A window imports at most one hole more than it has switches.**  In a zero-player run every
import move of `[p, q)` except the first is the pick-up of a switch `b ∈ [p, q)` (`imp_switch`), so
`|impMoves p q| ≤ #{b ∈ [p, q) : Sw b} + 1`.  Bursts of switches (streaks, `streak_switch`) are
therefore the only way a window imports many old holes. -/
theorem imp_card_le_switch (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {p q : ℕ} (hqL : q ≤ L) :
    (impMoves I conf mv p q).card ≤ ((Finset.Ico p q).filter (Sw I conf L mv)).card + 1 := by
  classical
  set S := impMoves I conf mv p q with hSdef
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  have hτ₀ : S.min' hne ∈ S := S.min'_mem hne
  rw [← Finset.card_erase_add_one hτ₀]
  refine Nat.add_le_add_right (Finset.card_le_card_of_injOn (fun τ => τ - 1) ?_ ?_) 1
  · intro τ hτ
    have hτS := Finset.mem_of_mem_erase hτ
    have hlt : S.min' hne < τ :=
      lt_of_le_of_ne (S.min'_le τ hτS) (Ne.symm (Finset.ne_of_mem_erase hτ))
    have hm := (Finset.mem_filter.1 hτS).1
    rw [Finset.mem_Ico] at hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, imp_switch hI h hret hseq hown mv hmv hqL hτS hτ₀ hlt⟩
  · intro a ha b hb e
    have ha' := (Finset.mem_filter.1 (Finset.mem_of_mem_erase ha)).1
    have hb' := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hb)).1
    rw [Finset.mem_Ico] at ha' hb'
    simp only at e
    omega

end Streak

section Door

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
/-- **An import re-takes a door.**  Let `τ` be an import move of `[p, q)` whose adjacency
`A = entA τ` had been released at some earlier time.  Let `r` be the last such release.  Then
`r < p`, `A` is neither released nor entered during `(r, τ)`, and `r` is a move of the **far end**
(not of the importer): `A` has been a hole parked towards the importer since `r`. -/
theorem imp_door (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {p q τ : ℕ} (hqL : q ≤ L)
    (hτ : τ ∈ impMoves I conf mv p q)
    (hrel : ∃ r, r < τ ∧ relA I conf mv r = entA I conf mv τ) :
    ∃ r, r < p ∧ relA I conf mv r = entA I conf mv τ ∧ mv r ≠ mv τ ∧
      (∀ t, r < t → t < τ → relA I conf mv t ≠ entA I conf mv τ) ∧
      (∀ t, r < t → t < τ → entA I conf mv t ≠ entA I conf mv τ) := by
  obtain ⟨hr, hno⟩ := Finset.mem_filter.1 hτ
  rw [Finset.mem_Ico] at hr
  set R := (Finset.range τ).filter (fun r => relA I conf mv r = entA I conf mv τ) with hR
  have hRne : R.Nonempty := by
    obtain ⟨r, h1, h2⟩ := hrel
    exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩⟩
  set r := R.max' hRne with hrdef
  have hrR : r ∈ R := R.max'_mem hRne
  obtain ⟨hrτ, hrA⟩ := Finset.mem_filter.1 hrR
  rw [Finset.mem_range] at hrτ
  have hmax : ∀ t, r < t → t < τ → relA I conf mv t ≠ entA I conf mv τ := by
    intro t h1 h2 e
    have : t ∈ R := Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, e⟩
    have := R.le_max' t this
    omega
  have hrp : r < p := by
    by_contra hc
    exact hno ⟨r, by omega, hrτ, hrA⟩
  have hnoent : ∀ t, r < t → t < τ → entA I conf mv t ≠ entA I conf mv τ := by
    intro t h1 h2 e
    obtain ⟨t', a1, a2, a3⟩ := ent_twice hI hS h hown mv hmv hnf hinj h2 (by omega) e
    exact hmax t' (by omega) a2 (by rw [a3, e])
  refine ⟨r, hrp, hrA, fun e => ?_, hmax, hnoent⟩
  -- the importer `y` cannot be the last releaser (return property)
  set y := mv τ with hy
  have hA := hrA
  unfold relA entA at hA
  rw [e] at hA
  have hh := Sym2.congr_right.1 hA
  have hst := state_of_holeTg hS hown hnf (by omega) (by omega) hh
  obtain ⟨s₀, hs₀⟩ := hmv r (by omega)
  rw [e] at hs₀
  obtain ⟨t, t1, t2, i, s, hos, hi, htw⟩ :=
    hret y r (τ + 1) (by omega) hst.symm r le_rfl (by omega) s₀ hs₀
  have hmt := mv_of_o hmv (by omega) hos
  have htr : t ≠ r := fun e' => hi (by rw [← hmt, e', e])
  have htτ : t ≠ τ := fun e' => hi (by rw [← hmt, e'])
  apply hnoent t (by omega) (by omega)
  -- `i` enters `s`, the twin of `y`'s state: `entA t = s(i, y) = entA τ`
  have hcs : conf (t + 1) i = s := conf_succ_mover h (by omega) hos
  have hown_s : I.owner s = i := owner_mover h (by omega) hos
  have h1 : holeTg I (conf (t + 1)) i = y := by
    rw [holeTg_eq (by rw [hcs]; exact htw), hown r (by omega)]
  have h2 : holeTg I (conf r) y = i := by
    rw [holeTg_eq (hI _ _ htw), hown_s]
  unfold entA
  rw [hmt, h1, ← hh, h2, Sym2.eq_swap]

/-- **A parked door is unready all the time it waits** (no fixed release/entry interval form
needed).  Let `y` enter `s` at `τ` (adjacency `A = entA τ`), let `A` be released at `r < τ` by its
far end and neither released nor entered during `(r, τ)`.  Then at every `t ∈ (r, τ)` the state of
`y` has **no arc into `s`**: a ready door would be a legal forward move, hence taken
(`SeqAt` + return property). -/
theorem door_unready (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {r τ : ℕ} (hrτ : r < τ) (hτL : τ < L)
    (hrel : relA I conf mv r = entA I conf mv τ) (hfar : mv r ≠ mv τ)
    (hnoent : ∀ t, r < t → t < τ → entA I conf mv t ≠ entA I conf mv τ) :
    ∀ t, r < t → t < τ → ¬ I.edge (conf t (mv τ)) (conf (τ + 1) (mv τ)) := by
  intro t h1 h2 hed
  set y := mv τ with hy
  set s := conf (τ + 1) y with hs
  obtain ⟨s', hos'⟩ := hmv τ hτL
  have hss' : s' = s := (conf_succ_mover h hτL hos').symm
  rw [hss'] at hos'
  have hsy : I.owner s = y := owner_mover h hτL hos'
  obtain ⟨x, hx, hxne⟩ := not_freeSt (hnf (τ + 1) (by omega) y)
  rw [← hs] at hx hxne
  set w := I.owner x with hw
  have hent : entA I conf mv τ = s(y, w) := by
    unfold entA; rw [← hy, holeTg_eq hx]
  -- the far end `w` released `A` at `r`, from `x`
  have hwr : mv r = w := by
    have := hrel; rw [hent] at this; unfold relA at this
    exact (sym2_cross hfar this).2.symm
  have hxr : conf r w = x := by
    obtain ⟨u, hu, -⟩ := not_freeSt (hnf r (by omega) w)
    have hty : holeTg I (conf r) w = y := by
      have := hrel; rw [hent] at this; unfold relA at this
      rw [hwr] at this
      exact (sym2_cross (fun e => hxne (e.trans hsy.symm)) this).1
    rw [holeTg_eq hu] at hty
    exact hS _ _ _ _ hu (hI _ _ hx) (by rw [hown r (by omega)]) (by rw [hty, hsy])
  -- `w` is off `x` during `(r, τ]`
  have hwoff : ∀ t', r < t' → t' ≤ τ → conf t' w ≠ x := by
    have hr1 : conf (r + 1) w ≠ x := by
      intro e
      obtain ⟨s₁, hs₁⟩ := hmv r (by omega)
      rw [hwr] at hs₁
      have := conf_succ_mover h (by omega) hs₁
      apply hinj r (r + 1) (by omega) (by omega)
      have hst := h r (by omega)
      rw [hs₁] at hst
      rw [hst.2, ← this, e, ← hxr, Function.update_eq_self]
    intro t' a1 a2 e
    obtain ⟨t₁, b1, b2, b3⟩ := exists_entry h (a := r + 1) (b := t') (by omega) (by omega) hr1 e
    apply hnoent t₁ (by omega) (by omega)
    have hm := mv_of_o hmv (by omega) b3
    rw [hent]
    unfold entA
    rw [hm, holeTg_eq (by rw [conf_succ_mover h (by omega) b3]; exact hI _ _ hx), hsy,
      Sym2.eq_swap]
  -- the move into `s` is legal at `t`
  have hcan : I.CanMove (conf t) y s := by
    refine ⟨hed, hsy, fun j _ hj => ?_⟩
    rw [hx] at hj
    have hjx : conf t j = x := (Option.some.inj hj).symm
    have : j = w := by rw [← hown t (by omega) j, hjx]
    rw [this] at hjx
    exact hwoff t h1 (by omega) hjx
  have hne : o t ≠ some (y, s) := by
    intro e
    apply hnoent t h1 h2
    have hm := mv_of_o hmv (by omega) e
    rw [hent]
    unfold entA
    rw [hm, holeTg_eq (by rw [conf_succ_mover h (by omega) e]; exact hx)]
  obtain ⟨a, hat, ha, hback⟩ := hseq t (by omega) y s hcan hne
  obtain ⟨t'', c1, c2, i, s'', hos'', hi, htw⟩ :=
    hret y a (τ + 1) (by omega) (by rw [ha]) τ (by omega) (by omega) s hos'
  rw [ha] at htw
  rcases Nat.lt_or_ge t'' t with hlt | hge
  · exact hback t'' c1 hlt i s'' hos'' htw
  · have htτ : t'' ≠ τ := by
      intro e; rw [e, hos'] at hos''; exact hi (Prod.mk.inj (Option.some.inj hos'')).1.symm
    have hs''x : s'' = x := by
      have := hI _ _ htw; rw [hx] at this; exact (Option.some.inj this).symm
    apply hnoent t'' (by omega) (by omega)
    have hm := mv_of_o hmv (by omega) hos''
    have hiw : i = w := by rw [← owner_mover h (by omega) hos'', hs''x]
    rw [hent]
    unfold entA
    have hc'' : conf (t'' + 1) w = x := by
      rw [← hiw, conf_succ_mover h (by omega) hos'', hs''x]
    rw [hm, hiw, holeTg_eq (by rw [hc'']; exact hI _ _ hx), hsy, Sym2.eq_swap]

end Door

/-! ### Cheapest runs that are zero-player on the arcs they use

A cheapest run of `I` is also a run of every sub-instance `I'` (same owners and twins, fewer arcs)
that contains the arcs it uses, and reachability in `I'` implies reachability in `I`.  So whenever a
cheapest run is *zero-player in some sub-instance* — in particular in the instance `usedI` of the
arcs it uses: every option it leaves open at some time is never exercised later — HD's
`zp_dist_poly` bounds it. -/

section Restrict

/-- The sub-instance of `I` keeping only the arcs satisfying `E`. -/
def restrictI (I : Inst k m) (E : Fin m → Fin m → Prop) : Inst k m where
  owner := I.owner
  twin := I.twin
  edge := fun a b => I.edge a b ∧ E a b

/-- The arcs used by the moves of a run among its first `L` steps. -/
def usedArc (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (a b : Fin m) :
    Prop :=
  ∃ t, t < L ∧ ∃ i, o t = some (i, b) ∧ conf t i = a

/-- The instance of the arcs a run uses. -/
def usedI (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    Inst k m :=
  restrictI I (usedArc conf o L)

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma restrict_canMove {E : Fin m → Fin m → Prop} {c : Conf k m} {i : Fin k} {s : Fin m}
    (h : (restrictI I E).CanMove c i s) : I.CanMove c i s :=
  ⟨h.1.1, h.2.1, h.2.2⟩

lemma restrict_isRun {E : Fin m → Fin m → Prop} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun (restrictI I E) conf o L) :
    IsRun I conf o L := by
  intro t ht
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    exact ⟨restrict_canMove this.1, this.2⟩

lemma restrict_reach {E : Fin m → Fin m → Prop} {c c' : Conf k m} {N : ℕ}
    (h : Reach (restrictI I E) c c' N) : Reach I c c' N := by
  obtain ⟨conf, o, L, h1, h2, h3, h4⟩ := h
  exact ⟨conf, o, L, restrict_isRun h1, h2, h3, h4⟩

/-- A run of `I` is a run of the instance of its used arcs. -/
lemma usedI_isRun (h : IsRun I conf o L) : IsRun (usedI I conf o L) conf o L := by
  intro t ht
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    exact ⟨⟨⟨this.1.1, t, ht, i, hot, rfl⟩, this.1.2.1, this.1.2.2⟩, this.2⟩

/-- **Sub-instance transfer.**  If a run of `I` (single locks, symmetric twins, return property,
owners, no free states, every step a move) is a zero-player trajectory of some sub-instance
`restrictI I E`, then every configuration on it is reachable *in `I`* within `(m + 1)·impB k 13`
moves, and every cheapest run of `I` to it is that short. -/
theorem restrict_dist_poly (hI : I.SymmTwin) (hS : EarSingleLock I)
    {E : Fin m → Fin m → Prop} (h : IsRun (restrictI I E) conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt (restrictI I E) conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ (m + 1) * impB k 13 ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ (m + 1) * impB k 13 := by
  have hzp := Untouched.zp_dist_poly (I := restrictI I E) hI hS h hret hseq hown mv hmv hnf hj
  obtain ⟨N, hN, hr⟩ := hzp.1
  refine ⟨⟨N, hN, restrict_reach hr⟩, ?_⟩
  intro conf' o' L' hs h0 hL
  exact (hs.2 N (by rw [h0, hL]; exact restrict_reach hr)).trans hN

/-- **Cheapest runs without exercised spare options are polynomial.**  A cheapest run of `I`
(single locks, symmetric twins, owners, no free states, every step a move) that is zero-player in
the instance of the arcs it uses — every legal non-back move along a used arc at time `t` is the
move taken at `t` — has at most `(m + 1)·impB k 13` moves. -/
theorem shortest_poly_of_usedZP (hI : I.SymmTwin) (hS : EarSingleLock I)
    (hsh : IsShortest I conf o L) (hseq : ∀ t, t < L → SeqAt (usedI I conf o L) conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) :
    nMoves o L ≤ (m + 1) * impB k 13 :=
  (restrict_dist_poly hI hS (usedI_isRun hsh.1) hsh.retProp hseq hown mv hmv hnf
    (j := L) le_rfl).2 hsh rfl rfl

end Restrict

/-! ### A shortcut lemma for cheapest runs with choices

The cheapest-run counterpart of `unready_of_fresh`.  In a zero-player run a router that sits on `σ`
with an unblocked forward arc `σ → s` takes it at once.  In a cheapest run with intra-token choices
it may instead leave `σ`, return, and only then move to `s`; but then the hole `s` must have been
blocked at some time of the loop — otherwise moving to `s` at the start of the loop is cheaper. -/

section Shortcut

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

private lemma ite_no {c : Prop} [Decidable c] {α : Sort*} {x y : α} (h : ¬ c) :
    (if c then x else y) = y := by simp [h]

private lemma ite_yes {c : Prop} [Decidable c] {α : Sort*} {x y : α} (h : c) :
    (if c then x else y) = x := by simp [h]

open Classical in
/-- **Shortcut.**  In a cheapest run, let `u` leave its state `σ` at `τ`, be back on `σ` at `e > τ`
and move `σ → s` at `e`.  Then the twin of `s` is occupied (by its owner) at some time of `[τ, e]`.
Otherwise the run in which `u` moves `σ → s` already at `τ` and then idles until `e` is a valid run
between the same configurations with fewer moves. -/
theorem shortcut (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {u : Fin k} {τ e : ℕ}
    (hτe : τ < e) (heL : e < L) {a s : Fin m} (hoτ : o τ = some (u, a))
    (hσ : conf e u = conf τ u) (hoe : o e = some (u, s)) :
    ∃ t, τ ≤ t ∧ t ≤ e ∧ ∃ j, j ≠ u ∧ I.twin s = some (conf t j) := by
  by_contra hno
  push Not at hno
  have h := hsh.1
  set o' : ℕ → Option (Fin k × Fin m) := fun t =>
    if t = τ then some (u, s) else if τ < t ∧ t ≤ e ∧ ∃ x, o t = some (u, x) then none else o t
    with ho'
  set conf' : ℕ → Conf k m := fun t =>
    if τ < t ∧ t ≤ e then Function.update (conf t) u s else conf t with hc'
  have hstep : ∀ t, t < L → ∀ j x, o t = some (j, x) →
      I.CanMove (conf t) j x ∧ conf (t + 1) = Function.update (conf t) j x := by
    intro t ht j x hox
    have := h t ht
    rw [hox] at this
    exact this
  have hrun : IsRun I conf' o' L := by
    intro t ht
    rcases Nat.lt_trichotomy t τ with hlt | heq | hgt
    · have h1 : o' t = o t := by simp only [ho']; rw [ite_no (by omega), ite_no (by omega)]
      have h2 : conf' t = conf t := by simp only [hc']; rw [ite_no (by omega)]
      have h3 : conf' (t + 1) = conf (t + 1) := by simp only [hc']; rw [ite_no (by omega)]
      rw [h1, h2, h3]; exact h t ht
    · subst heq
      have h1 : o' t = some (u, s) := by simp [ho']
      have h2 : conf' t = conf t := by simp only [hc']; rw [ite_no (by omega)]
      have h3 : conf' (t + 1) = Function.update (conf (t + 1)) u s := by
        simp only [hc']; rw [ite_yes ⟨by omega, by omega⟩]
      rw [h1, h2, h3]
      obtain ⟨-, hc1⟩ := hstep t ht u a hoτ
      obtain ⟨hce, -⟩ := hstep e heL u s hoe
      refine ⟨⟨by rw [← hσ]; exact hce.1, hce.2.1, fun j hj => hno t le_rfl (by omega) j hj⟩, ?_⟩
      rw [hc1, Function.update_idem]
    · rcases Nat.lt_or_ge e t with hte | hte
      · have h1 : o' t = o t := by simp only [ho']; rw [ite_no (by omega), ite_no (by omega)]
        have h2 : conf' t = conf t := by simp only [hc']; rw [ite_no (by omega)]
        have h3 : conf' (t + 1) = conf (t + 1) := by simp only [hc']; rw [ite_no (by omega)]
        rw [h1, h2, h3]; exact h t ht
      · have h2 : conf' t = Function.update (conf t) u s := by
          simp only [hc']; rw [ite_yes ⟨hgt, hte⟩]
        cases hot : o t with
        | none =>
          have he' : t ≠ e := fun e' => by rw [e', hoe] at hot; exact absurd hot (by simp)
          have h1 : o' t = none := by
            simp only [ho']; rw [ite_no (by omega), ite_no (by simp [hot]), hot]
          have h3 : conf' (t + 1) = Function.update (conf (t + 1)) u s := by
            simp only [hc']; rw [ite_yes ⟨by omega, by omega⟩]
          have hh := h t ht
          rw [hot] at hh
          show (match o' t with
            | none => conf' (t + 1) = conf' t
            | some (i, s) => I.CanMove (conf' t) i s ∧ conf' (t + 1) = Function.update (conf' t) i s)
          rw [h1, h2, h3, hh]
        | some p =>
          obtain ⟨j, x⟩ := p
          obtain ⟨hcan, hc1⟩ := hstep t ht j x hot
          by_cases hju : j = u
          · subst hju
            have h1 : o' t = none := by
              simp only [ho']; rw [ite_no (by omega), ite_yes ⟨hgt, hte, x, hot⟩]
            show (match o' t with
              | none => conf' (t + 1) = conf' t
              | some (i, s) => I.CanMove (conf' t) i s ∧ conf' (t + 1) = Function.update (conf' t) i s)
            rw [h1, h2]
            rcases Nat.lt_or_ge t e with hte' | hte'
            · have h3 : conf' (t + 1) = Function.update (conf (t + 1)) j s := by
                simp only [hc']; rw [ite_yes ⟨by omega, by omega⟩]
              rw [h3, hc1, Function.update_idem]
            · have hte2 : t = e := by omega
              subst hte2
              have h3 : conf' (t + 1) = conf (t + 1) := by simp only [hc']; rw [ite_no (by omega)]
              rw [hot] at hoe
              have hxs : x = s := (Prod.mk.inj (Option.some.inj hoe)).2
              rw [h3, hc1, hxs]
          · have h1 : o' t = some (j, x) := by
              simp only [ho']
              rw [ite_no (by omega), ite_no (fun ⟨_, _, x', hx'⟩ => by
                rw [hot] at hx'; exact hju (Prod.mk.inj (Option.some.inj hx')).1), hot]
            have hte' : t < e := by
              rcases Nat.lt_or_ge t e with h' | h'
              · exact h'
              · exfalso
                have : t = e := by omega
                rw [this, hoe] at hot
                exact hju (Prod.mk.inj (Option.some.inj hot)).1.symm
            have h3 : conf' (t + 1) = Function.update (conf (t + 1)) u s := by
              simp only [hc']; rw [ite_yes ⟨by omega, by omega⟩]
            show (match o' t with
              | none => conf' (t + 1) = conf' t
              | some (i, s) => I.CanMove (conf' t) i s ∧ conf' (t + 1) = Function.update (conf' t) i s)
            rw [h1, h2, h3, hc1, Function.update_comm hju]
            refine ⟨⟨?_, hcan.2.1, fun j' hj' => ?_⟩, rfl⟩
            · rw [Function.update_of_ne hju]; exact hcan.1
            · by_cases hj'u : j' = u
              · subst hj'u
                rw [Function.update_self]
                intro htw
                have hsx : I.twin s = some x := hI _ _ htw
                have hcx : conf (t + 1) j = x := by rw [hc1, Function.update_self]
                exact hno (t + 1) (by omega) (by omega) j hju (by rw [hcx]; exact hsx)
              · rw [Function.update_of_ne hj'u]; exact hcan.2.2 j' hj'
  have h0 : conf' 0 = conf 0 := by simp only [hc']; rw [ite_no (by omega)]
  have hLc : conf' L = conf L := by simp only [hc']; rw [ite_no (by omega)]
  have hle := hsh.2 (nMoves o' L) ⟨conf', o', L, hrun, h0, hLc, rfl⟩
  have hlt : nMoves o' L < nMoves o L := by
    unfold nMoves
    apply Finset.card_lt_card
    refine ⟨fun t ht => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      refine ⟨ht.1, fun hn => ht.2 ?_⟩
      simp only [ho']
      by_cases h1 : t = τ
      · subst h1; rw [hoτ] at hn; exact absurd hn (by simp)
      · rw [ite_no h1]
        split_ifs
        · rfl
        · exact hn
    · have : e ∈ (Finset.range L).filter (fun t => o t ≠ none) := by
        simp [heL, hoe]
      have h' := hsub this
      simp only [Finset.mem_filter, Finset.mem_range] at h'
      apply h'.2
      simp only [ho']
      rw [ite_no (by omega), ite_yes ⟨hτe, le_rfl, s, hoe⟩]
  omega

/-- **No postponed doors.**  In a cheapest run let `u` leave `σ` at `τ` while the hole `s` next to it
is a *door* parked towards `u`: its far end `w = owner x` (`twin s = x`) sat on `x` at some
`a₀ ≤ τ`, nobody sits on `x` at `τ`, and nobody enters `s` during `[a₀, e)`.  Then `u` does not come
back to `σ` and move `σ → s` at `e`.  (By `shortcut` the door would have to be blocked meanwhile,
i.e. `w` would re-enter `x` although nobody entered `s` since `w` left it: `back_move_false`.)  So in
cheapest runs a router never *postpones* an open door it will take from the same state; only
holes that are still untouched by their far end can be lost to a race. -/
theorem no_postpone (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {u : Fin k} {τ e a₀ : ℕ}
    (hτe : τ < e) (heL : e < L) {a s x : Fin m} (hoτ : o τ = some (u, a))
    (hσ : conf e u = conf τ u) (hoe : o e = some (u, s)) (htw : I.twin s = some x)
    (ha₀ : a₀ ≤ τ) (hw : conf a₀ (I.owner x) = x)
    (hnos : ∀ t', a₀ ≤ t' → t' < e → ∀ j y, o t' = some (j, y) → y ≠ s)
    (hfree : ∀ j, conf τ j ≠ x) : False := by
  have h := hsh.1
  have hret := hsh.retProp
  obtain ⟨t, h1, h2, j, -, hj⟩ := shortcut hI hsh hτe heL hoτ hσ hoe
  have hjx : conf t j = x := by rw [htw] at hj; exact (Option.some.inj hj).symm
  obtain ⟨t₁, b1, b2, b3⟩ := exists_entry h h1 (by omega) (hfree j) hjx
  have hjw : j = I.owner x := (owner_mover h (by omega) b3).symm
  rw [hjw] at b3
  refine back_move_false h hret (by omega : a₀ ≤ t₁) (by omega) hw b3 ?_
  intro t' c1 c2 j' y hy hyt
  have hys : y = s := by
    have e1 := hI _ _ hyt
    have e2 := hI _ _ htw
    rw [e2] at e1
    exact (Option.some.inj e1).symm
  exact hnos t' c1 (by omega) j' y hy hys

/-- **Postponed fresh moves enter virgin holes** (cheapest-run form of `unready_of_fresh`).  In a
cheapest run let `u` move `σ → s` at `e` into a state it never held, and let `u` have left `σ`
earlier, at `τ`, while the hole was open (nobody on `x = twin s` at `τ`).  Then the far end
`owner x` never sat on `x` up to time `τ`: the adjacency was *virgin* when `u` passed it up.  (In
a zero-player run such a postponement is impossible altogether; with intra-token choices it costs
a virgin adjacency, of which there are at most `k²`.) -/
theorem fresh_postpone_virgin (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {u : Fin k}
    {τ e : ℕ} (hτe : τ < e) (heL : e < L) {a s x : Fin m} (hoτ : o τ = some (u, a))
    (hσ : conf e u = conf τ u) (hoe : o e = some (u, s)) (htw : I.twin s = some x)
    (hnew : ∀ t, t ≤ e → conf t u ≠ s) (hfree : ∀ j, conf τ j ≠ x) :
    ∀ a₀, a₀ ≤ τ → conf a₀ (I.owner x) ≠ x := by
  intro a₀ ha₀ hw
  refine no_postpone hI hsh hτe heL hoτ hσ hoe htw ha₀ hw ?_ hfree
  intro t' _ c2 j y hy hys
  have hju : j = u := by
    rw [← owner_mover hsh.1 (by omega) hy, hys, owner_mover hsh.1 heL hoe]
  rw [hju, hys] at hy
  exact hnew (t' + 1) (by omega) (conf_succ_mover hsh.1 (by omega) hy)

end Shortcut

end ZeroPlayer
end MX
