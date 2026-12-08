import StripsOneOne.MXSkipCharge
import StripsOneOne.MXRepeat

/-!
# Lap permutation, single-token rescheduling and branch holds (§47, UB round 17)

Round 17 of the upper-bound path.  Round 16 (`MXSkipCharge`) asked for a third exchange, beyond
window deletion and walk-equivalent swaps: permute two consecutive laps of a token `w` at a branch
state `P'` and re-time the rest, then delete the second eviction ("bite lemma").  This file proves
that the lap permutation is one instance of a general **single-token rescheduling** principle, gives
its exact legality condition, and proves the correct (local) form of the bite lemma together with the
hold pattern that blocks it.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms; any MX instance with
symmetric twins).
* *Rescheduling one token.*  `OtherMv`, `rsO`, `rsC`, `Resched` (new trajectory `g` of `w` on a
  window: agrees outside, constant across other tokens' moves, arcs at changes, and **exclusion**:
  no other token on `twin (g t)` at time `t`), **`resched_run`** (it is a run, all other moves at the
  same times), `wMv`, `chg`, **`resched_moves`** (`moves' + #w-moves(window) = moves + #changes`),
  `rsC_zero`, `rsC_end`, **`resched_ge`** (single-token optimality: in a cheapest run every token's
  segment is a cheapest time-dependent path in the arena of the others), **`resched_shortest`**
  (reschedulings without extra changes of a cheapest run are cheapest), **`resched_block`** (exact
  obstruction: a cheaper fitting trajectory is blocked by another token on the twin of its state).
* *Move counts along a window.*  `WMv`, `cnt`, `cnt_succ_of`, `cnt_succ_not`, `cnt_mono`,
  `cnt_ivt`, `cnt_slot`, `cnt_const`, `wPos` (state after the `i`-th move), `wPos_spec`, `wPos_arc`.
* *Lap swap.*  `rotIdx`, `rotG` (the closed walk of `w` on `[t₀, t₂]` rotated at `t₁`: the second
  lap first, then the first, on the same slots), `RotOK` (exclusion for it), `rot_arc_idx`,
  `rot_resched`, `rot_chg_sub`, **`lap_swap`** (if `RotOK`, the swapped run is a run with the same
  ends and the same number of moves, hence cheapest), `excl_stay`, `excl_entered`, **`rot_fail`**
  (exact failure: a token `j ≠ w` sits at `t` on the twin of `w`'s old state at a matching time `u`
  of the OTHER lap; if `w` had entered that state, `j` is elsewhere at `u` — it crosses the lap
  boundary).
* *Parking and holds.*  `parkG`, **`park_resched`** (park `w` on `x` over `(a, b]`), **`delay_cut`**
  (dual of `shortcut`: a token that leaves `x` and later moves into `s` with `x → s` an arc finds
  `twin x` occupied meanwhile), **`branch_hold`** (bite lemma, correct form: in a cheapest run every
  excursion `P → … → P` with ≥ 3 moves holds EVERY two-way neighbour `c` of `P`: `twin c` is occupied
  during it; otherwise the excursion collapses to `P → c → P`), **`free_branch`** (untwinned two-way
  neighbours of `P` forbid such excursions), **`eight_holds`** (hold pattern of a surviving
  figure-eight `P → a → P → b → P`: `twin b` occupied during the first lap, `twin a` re-occupied
  during the second, the centre's twin entered in each lap).

**Paper (ro/sec47/paths.md, UB-34, UB-35).**  Window deletion for one token, `shortcut`, the delayed
departure, the collapse and the lap swap are all reschedulings; each is blocked exactly by holds
(`resched_block`).  A surviving figure-eight gear is a two-sided squeeze: the upper token holds the
branches in anti-phase, the lower token pushes the centre once per lap; the confining moments are
fan-IN holds, which `coupling` does not restrict.  Gain 2 is relative to the upper token's laps and
equals the lower token's push rate, so no single-token exchange can refute it; the remaining
question is multi-token optimality of the push rate.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### Single-token rescheduling -/

section Resched

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Step `t` is a move of a token other than `w`. -/
def OtherMv (o : ℕ → Option (Fin k × Fin m)) (w : Fin k) (t : ℕ) : Prop :=
  ∃ j s, o t = some (j, s) ∧ j ≠ w

open Classical in
/-- The rescheduled steps: inside `[t₀, t₂)`, every step that is not a move of another token
becomes `w`'s move to `g (t + 1)` (or a stutter if `g` does not change); all other steps are kept. -/
noncomputable def rsO (o : ℕ → Option (Fin k × Fin m)) (w : Fin k) (t₀ t₂ : ℕ) (g : ℕ → Fin m) :
    ℕ → Option (Fin k × Fin m) := fun t =>
  if t₀ ≤ t ∧ t < t₂ ∧ ¬ OtherMv o w t then
    (if g (t + 1) = g t then none else some (w, g (t + 1)))
  else o t

/-- The rescheduled configurations: `w` is on `g t`, every other token as before. -/
def rsC (conf : ℕ → Conf k m) (w : Fin k) (g : ℕ → Fin m) : ℕ → Conf k m :=
  fun t => Function.update (conf t) w (g t)

/-- A rescheduling of `w` on the window `[t₀, t₂]`: `g` agrees with `w`'s old states outside the
window, is constant across moves of other tokens, changes along arcs of `w`, and satisfies
**exclusion**: no other token sits on the twin of `g t` at time `t`. -/
structure Resched (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (w : Fin k) (t₀ t₂ : ℕ) (g : ℕ → Fin m) : Prop where
  out : ∀ t, (t ≤ t₀ ∨ t₂ ≤ t) → g t = conf t w
  busy : ∀ t, t₀ ≤ t → t < t₂ → OtherMv o w t → g (t + 1) = g t
  arc : ∀ t, t₀ ≤ t → t < t₂ → g (t + 1) ≠ g t →
    I.edge (g t) (g (t + 1)) ∧ I.owner (g (t + 1)) = w
  free : ∀ t, t₀ < t → t ≤ t₂ → ∀ j, j ≠ w → I.twin (g t) ≠ some (conf t j)

lemma rsC_self (conf : ℕ → Conf k m) (w : Fin k) (g : ℕ → Fin m) (t : ℕ) :
    rsC conf w g t w = g t := by simp [rsC]

lemma rsC_other (conf : ℕ → Conf k m) {w j : Fin k} (g : ℕ → Fin m) (t : ℕ) (hj : j ≠ w) :
    rsC conf w g t j = conf t j := by simp [rsC, hj]

lemma rsC_eq {conf : ℕ → Conf k m} {w : Fin k} {g : ℕ → Fin m} {t : ℕ} (hg : g t = conf t w) :
    rsC conf w g t = conf t := by
  funext j
  by_cases hj : j = w
  · subst hj; simp [rsC, hg]
  · simp [rsC, hj]

/-- **Rescheduling gives a run.** -/
theorem resched_run (hI : I.SymmTwin) (h : IsRun I conf o L) {w : Fin k} {t₀ t₂ : ℕ}
    {g : ℕ → Fin m} (hr : Resched I conf o w t₀ t₂ g) :
    IsRun I (rsC conf w g) (rsO o w t₀ t₂ g) L := by
  classical
  intro t ht
  have hold := h t ht
  by_cases hwin : t₀ ≤ t ∧ t < t₂
  · by_cases hoth : OtherMv o w t
    · obtain ⟨j, s, hot, hjw⟩ := hoth
      have hO : rsO o w t₀ t₂ g t = some (j, s) := by
        simp only [rsO]
        have : ¬ (t₀ ≤ t ∧ t < t₂ ∧ ¬ OtherMv o w t) := fun hh => hh.2.2 ⟨j, s, hot, hjw⟩
        simp [this, hot]
      rw [hot] at hold
      obtain ⟨⟨he, hown, hfr⟩, hnext⟩ := hold
      have hg : g (t + 1) = g t := hr.busy t hwin.1 hwin.2 ⟨j, s, hot, hjw⟩
      rw [hO]
      refine ⟨⟨by rw [rsC_other _ _ _ hjw]; exact he, hown, ?_⟩, ?_⟩
      · intro i hij
        by_cases hiw : i = w
        · subst hiw
          rw [rsC_self]
          intro htw
          have h2 : I.twin (g (t + 1)) = some s := by rw [hg]; exact hI _ _ htw
          apply hr.free (t + 1) (by omega) (by omega) j hjw
          rw [h2, hnext, Function.update_self]
        · rw [rsC_other _ _ _ hiw]; exact hfr i hij
      · funext i
        by_cases hiw : i = w
        · subst hiw
          rw [rsC_self, Function.update_of_ne (Ne.symm hjw), rsC_self, hg]
        · rw [rsC_other _ _ _ hiw, hnext]
          by_cases hij : i = j
          · subst hij; simp
          · rw [Function.update_of_ne hij, Function.update_of_ne hij, rsC_other _ _ _ hiw]
    · -- a free slot: `w` follows `g`
      have hstay : ∀ i, i ≠ w → conf (t + 1) i = conf t i := by
        intro i hiw
        apply run_other h ht
        intro s hos
        exact hoth ⟨i, s, hos, hiw⟩
      have hnext : rsC conf w g (t + 1) = Function.update (rsC conf w g t) w (g (t + 1)) := by
        funext i
        by_cases hiw : i = w
        · subst hiw; simp [rsC]
        · simp [rsC, hiw, hstay i hiw]
      by_cases hgc : g (t + 1) = g t
      · have hO : rsO o w t₀ t₂ g t = none := by
          simp [rsO, hwin, hoth, hgc]
        rw [hO]
        show rsC conf w g (t + 1) = rsC conf w g t
        rw [hnext, hgc]
        funext i
        by_cases hiw : i = w
        · subst hiw; simp [rsC]
        · simp [hiw]
      · have hO : rsO o w t₀ t₂ g t = some (w, g (t + 1)) := by
          simp [rsO, hwin, hoth, hgc]
        rw [hO]
        obtain ⟨he, hown⟩ := hr.arc t hwin.1 hwin.2 hgc
        refine ⟨⟨by rw [rsC_self]; exact he, hown, ?_⟩, hnext⟩
        intro j hjw
        rw [rsC_other _ _ _ hjw, ← hstay j hjw]
        exact hr.free (t + 1) (by omega) (by omega) j hjw
  · have hO : rsO o w t₀ t₂ g t = o t := by
      have : ¬ (t₀ ≤ t ∧ t < t₂ ∧ ¬ OtherMv o w t) := fun hh => hwin ⟨hh.1, hh.2.1⟩
      simp only [rsO, this, ite_false]
    have h1 : rsC conf w g t = conf t := rsC_eq (hr.out t (by omega))
    have h2 : rsC conf w g (t + 1) = conf (t + 1) := rsC_eq (hr.out (t + 1) (by omega))
    rw [hO, h1, h2]
    exact hold

/-- The moves of `w` inside the window. -/
noncomputable def wMv (o : ℕ → Option (Fin k × Fin m)) (w : Fin k) (t₀ t₂ L : ℕ) : Finset ℕ :=
  open Classical in (Finset.range L).filter (fun t => t₀ ≤ t ∧ t < t₂ ∧ ∃ s, o t = some (w, s))

/-- The steps of the window at which the new trajectory changes. -/
noncomputable def chg (g : ℕ → Fin m) (t₀ t₂ L : ℕ) : Finset ℕ :=
  open Classical in (Finset.range L).filter (fun t => t₀ ≤ t ∧ t < t₂ ∧ g (t + 1) ≠ g t)

/-- **Cost of a rescheduling**: `moves' + #(old moves of w in the window) = moves + #(changes)`. -/
theorem resched_moves {w : Fin k} {t₀ t₂ : ℕ} {g : ℕ → Fin m}
    (hbusy : ∀ t, t₀ ≤ t → t < t₂ → OtherMv o w t → g (t + 1) = g t) :
    nMoves (rsO o w t₀ t₂ g) L + (wMv o w t₀ t₂ L).card = nMoves o L + (chg g t₀ t₂ L).card := by
  classical
  unfold nMoves wMv chg
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases hwin : t₀ ≤ t ∧ t < t₂
  · by_cases hoth : OtherMv o w t
    · obtain ⟨j, s, hot, hjw⟩ := hoth
      have hg := hbusy t hwin.1 hwin.2 ⟨j, s, hot, hjw⟩
      have hO : rsO o w t₀ t₂ g t = o t := by
        have : ¬ (t₀ ≤ t ∧ t < t₂ ∧ ¬ OtherMv o w t) := fun hh => hh.2.2 ⟨j, s, hot, hjw⟩
        simp only [rsO, this, ite_false]
      simp [hO, hg, hot, hjw]
    · have hO : rsO o w t₀ t₂ g t = if g (t + 1) = g t then none else some (w, g (t + 1)) := by
        simp [rsO, hwin, hoth]
      rw [hO]
      cases hot : o t with
      | none =>
        by_cases hgc : g (t + 1) = g t <;> simp [hgc, hwin]
      | some js =>
        obtain ⟨j, s⟩ := js
        have hjw : j = w := by
          by_contra hne; exact hoth ⟨j, s, hot, hne⟩
        subst hjw
        by_cases hgc : g (t + 1) = g t <;> simp [hgc, hwin]
  · have hO : rsO o w t₀ t₂ g t = o t := by
      have : ¬ (t₀ ≤ t ∧ t < t₂ ∧ ¬ OtherMv o w t) := fun hh => hwin ⟨hh.1, hh.2.1⟩
      simp only [rsO, this, ite_false]
    rw [hO]
    by_cases h3 : t₀ ≤ t
    · have h4 : ¬ t < t₂ := fun h4 => hwin ⟨h3, h4⟩
      simp [h3, h4]
    · simp [h3]

lemma rsC_zero {w : Fin k} {t₀ t₂ : ℕ} {g : ℕ → Fin m} (hr : Resched I conf o w t₀ t₂ g) :
    rsC conf w g 0 = conf 0 := rsC_eq (hr.out 0 (Or.inl (Nat.zero_le _)))

lemma rsC_end {w : Fin k} {t₀ t₂ : ℕ} {g : ℕ → Fin m} (hr : Resched I conf o w t₀ t₂ g)
    (ht₂ : t₂ ≤ L) : rsC conf w g L = conf L := rsC_eq (hr.out L (Or.inr ht₂))

/-- **Single-token optimality.**  In a cheapest run no rescheduling of one token (all other moves
fixed) uses fewer moves: every token's segment is a cheapest time-dependent path in the arena of
the others. -/
theorem resched_ge (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w : Fin k} {t₀ t₂ : ℕ}
    {g : ℕ → Fin m} (ht₂ : t₂ ≤ L) (hr : Resched I conf o w t₀ t₂ g) :
    (wMv o w t₀ t₂ L).card ≤ (chg g t₀ t₂ L).card := by
  have hrun := resched_run hI hsh.1 hr
  have := hsh.2 _ ⟨_, _, L, hrun, rsC_zero hr, rsC_end hr ht₂, rfl⟩
  have hm := resched_moves (L := L) hr.busy
  omega

/-- A rescheduling of a cheapest run that does not add changes is again cheapest (same ends). -/
theorem resched_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w : Fin k} {t₀ t₂ : ℕ}
    {g : ℕ → Fin m} (ht₂ : t₂ ≤ L) (hr : Resched I conf o w t₀ t₂ g)
    (hle : (chg g t₀ t₂ L).card ≤ (wMv o w t₀ t₂ L).card) :
    IsShortest I (rsC conf w g) (rsO o w t₀ t₂ g) L := by
  refine ⟨resched_run hI hsh.1 hr, fun N hN => ?_⟩
  rw [rsC_zero hr, rsC_end hr ht₂] at hN
  have := hsh.2 N hN
  have hm := resched_moves (L := L) hr.busy
  omega

/-- **Exact obstruction to single-token exchanges.**  In a cheapest run, every trajectory of `w` on
a window that fits the slots (agrees outside, still across other tokens' moves, arcs at changes)
and changes strictly less often than `w` moves there, is blocked by a hold: at some time `t` of the
window another token sits on the twin of the new state `g t`. -/
theorem resched_block (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w : Fin k} {t₀ t₂ : ℕ}
    {g : ℕ → Fin m} (ht₂ : t₂ ≤ L) (hout : ∀ t, (t ≤ t₀ ∨ t₂ ≤ t) → g t = conf t w)
    (hbusy : ∀ t, t₀ ≤ t → t < t₂ → OtherMv o w t → g (t + 1) = g t)
    (harc : ∀ t, t₀ ≤ t → t < t₂ → g (t + 1) ≠ g t →
      I.edge (g t) (g (t + 1)) ∧ I.owner (g (t + 1)) = w)
    (hlt : (chg g t₀ t₂ L).card < (wMv o w t₀ t₂ L).card) :
    ∃ t, t₀ < t ∧ t ≤ t₂ ∧ ∃ j, j ≠ w ∧ I.twin (g t) = some (conf t j) := by
  by_contra hno
  push Not at hno
  have := resched_ge hI hsh ht₂ ⟨hout, hbusy, harc, hno⟩
  omega

end Resched

/-! ### Counting the moves of one token along a window -/

section Count

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- `w` moves at step `t`. -/
def WMv (o : ℕ → Option (Fin k × Fin m)) (w : Fin k) (t : ℕ) : Prop := ∃ s, o t = some (w, s)

open Classical in
/-- The number of moves of `w` in `[t₀, t)`. -/
noncomputable def cnt (o : ℕ → Option (Fin k × Fin m)) (w : Fin k) (t₀ t : ℕ) : ℕ :=
  ((Finset.Ico t₀ t).filter (fun u => WMv o w u)).card

lemma cnt_self (o : ℕ → Option (Fin k × Fin m)) (w : Fin k) (t₀ : ℕ) : cnt o w t₀ t₀ = 0 := by
  simp [cnt]

lemma cnt_succ_of (w : Fin k) {t₀ t : ℕ} (ht : t₀ ≤ t) (hm : WMv o w t) :
    cnt o w t₀ (t + 1) = cnt o w t₀ t + 1 := by
  classical
  unfold cnt
  rw [Nat.Ico_succ_right_eq_insert_Ico ht, Finset.filter_insert]
  simp only [hm, ite_true]
  rw [Finset.card_insert_of_notMem]
  simp

lemma cnt_succ_not (w : Fin k) {t₀ t : ℕ} (ht : t₀ ≤ t) (hm : ¬ WMv o w t) :
    cnt o w t₀ (t + 1) = cnt o w t₀ t := by
  classical
  unfold cnt
  rw [Nat.Ico_succ_right_eq_insert_Ico ht, Finset.filter_insert]
  simp only [hm, ite_false]

lemma cnt_succ_le (w : Fin k) {t₀ t : ℕ} (ht : t₀ ≤ t) :
    cnt o w t₀ (t + 1) ≤ cnt o w t₀ t + 1 := by
  by_cases hm : WMv o w t
  · rw [cnt_succ_of w ht hm]
  · rw [cnt_succ_not w ht hm]; omega

lemma cnt_mono (w : Fin k) {t₀ a b : ℕ} (hab : a ≤ b) : cnt o w t₀ a ≤ cnt o w t₀ b := by
  classical
  unfold cnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl hab))

/-- Discrete intermediate values of the move count. -/
lemma cnt_ivt (w : Fin k) {t₀ a : ℕ} (ha : t₀ ≤ a) {i : ℕ} (hi : cnt o w t₀ a ≤ i) :
    ∀ b, a ≤ b → i ≤ cnt o w t₀ b → ∃ u, a ≤ u ∧ u ≤ b ∧ cnt o w t₀ u = i := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro h; exact ⟨a, le_rfl, le_rfl, le_antisymm hi h⟩
  | succ b hab ih =>
    intro h
    by_cases hb : i ≤ cnt o w t₀ b
    · obtain ⟨u, h1, h2, h3⟩ := ih hb
      exact ⟨u, h1, by omega, h3⟩
    · have := cnt_succ_le (o := o) w (le_trans ha hab)
      exact ⟨b + 1, by omega, le_rfl, by omega⟩

/-- Every count value below the final one is realised by a move. -/
lemma cnt_slot (w : Fin k) {t₀ : ℕ} {i : ℕ} :
    ∀ b, t₀ ≤ b → i < cnt o w t₀ b → ∃ u, t₀ ≤ u ∧ u < b ∧ cnt o w t₀ u = i ∧ WMv o w u := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => intro h; rw [cnt_self] at h; omega
  | succ b hb ih =>
    intro h
    by_cases hlt : i < cnt o w t₀ b
    · obtain ⟨u, h1, h2, h3, h4⟩ := ih hlt
      exact ⟨u, h1, by omega, h3, h4⟩
    · by_cases hm : WMv o w b
      · rw [cnt_succ_of w hb hm] at h
        exact ⟨b, hb, by omega, by omega, hm⟩
      · rw [cnt_succ_not w hb hm] at h; omega

/-- Between two times with the same count `w` does not move. -/
lemma cnt_const (h : IsRun I conf o L) (w : Fin k) {t₀ a b : ℕ} (ha : t₀ ≤ a) (hab : a ≤ b)
    (hbL : b ≤ L) (he : cnt o w t₀ a = cnt o w t₀ b) : conf b w = conf a w := by
  have key : ∀ t, a ≤ t → t ≤ b → conf t w = conf a w := by
    intro t hat
    induction t, hat using Nat.le_induction with
    | base => intro _; rfl
    | succ t hat ih =>
      intro htb
      have hm : ¬ WMv o w t := by
        intro hm
        have h1 := cnt_succ_of (o := o) w (le_trans ha hat) hm
        have h2 := cnt_mono (o := o) (t₀ := t₀) w hat
        have h3 := cnt_mono (o := o) (t₀ := t₀) w htb
        omega
      rw [← ih (by omega)]
      exact run_other h (by omega) (fun s hs => hm ⟨s, hs⟩)
  exact key b hab le_rfl

open Classical in
/-- The state of `w` after its `i`-th move of the window `[t₀, t₂]`. -/
noncomputable def wPos (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (w : Fin k)
    (t₀ t₂ i : ℕ) : Fin m :=
  if hx : ∃ u, t₀ ≤ u ∧ u ≤ t₂ ∧ cnt o w t₀ u = i then conf (Classical.choose hx) w else conf t₀ w

lemma wPos_spec (h : IsRun I conf o L) (w : Fin k) {t₀ t₂ t : ℕ} (h0 : t₀ ≤ t) (h2 : t ≤ t₂)
    (h2L : t₂ ≤ L) : wPos conf o w t₀ t₂ (cnt o w t₀ t) = conf t w := by
  have hx : ∃ u, t₀ ≤ u ∧ u ≤ t₂ ∧ cnt o w t₀ u = cnt o w t₀ t := ⟨t, h0, h2, rfl⟩
  unfold wPos
  simp only [hx, dite_true]
  obtain ⟨hu0, hu2, hue⟩ := Classical.choose_spec hx
  set u := Classical.choose hx
  rcases le_total u t with hut | htu
  · exact (cnt_const h w hu0 hut (by omega) hue).symm
  · exact cnt_const h w h0 htu (by omega) hue.symm

/-- Consecutive positions are joined by arcs of `w`. -/
lemma wPos_arc (h : IsRun I conf o L) (w : Fin k) {t₀ t₂ : ℕ} (h02 : t₀ ≤ t₂) (h2L : t₂ ≤ L)
    {i : ℕ} (hi : i < cnt o w t₀ t₂) :
    I.edge (wPos conf o w t₀ t₂ i) (wPos conf o w t₀ t₂ (i + 1)) ∧
      I.owner (wPos conf o w t₀ t₂ (i + 1)) = w := by
  obtain ⟨u, hu0, hu2, hui, s, hos⟩ := cnt_slot (o := o) w t₂ h02 hi
  have hstep := h u (by omega)
  rw [hos] at hstep
  obtain ⟨⟨he, hown, -⟩, hnext⟩ := hstep
  have hc1 : cnt o w t₀ (u + 1) = i + 1 := by rw [cnt_succ_of w hu0 ⟨s, hos⟩, hui]
  have hp1 := wPos_spec h w hu0 (by omega) h2L
  have hp2 := wPos_spec h w (by omega : t₀ ≤ u + 1) (by omega) h2L
  rw [hui] at hp1
  rw [hc1, hnext, Function.update_self] at hp2
  rw [hp1, hp2]
  exact ⟨he, hown⟩

end Count

/-! ### The lap swap: rotating a closed walk on its own slots -/

section Rotate

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Rotation of indices: with `n₁` moves in the first lap and `n` moves in both laps, the new
`i`-th position is the old position number `rotIdx n₁ n i` (first the second lap, then the first). -/
def rotIdx (n₁ n i : ℕ) : ℕ := if i < n - n₁ then i + n₁ else i - (n - n₁)

open Classical in
/-- The swapped trajectory of `w`: on the window `[t₀, t₂]`, after its `i`-th old slot `w` is on its
old state number `rotIdx n₁ n i`, where `n₁` = moves in `[t₀, t₁)`, `n` = moves in `[t₀, t₂)`. -/
noncomputable def rotG (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (w : Fin k)
    (t₀ t₁ t₂ : ℕ) : ℕ → Fin m := fun t =>
  if t₀ ≤ t ∧ t ≤ t₂ then
    wPos conf o w t₀ t₂ (rotIdx (cnt o w t₀ t₁) (cnt o w t₀ t₂) (cnt o w t₀ t))
  else conf t w

/-- **Legality of the lap swap** (exclusion for the swapped trajectory): no other token sits, at
any time of the window, on the twin of the state that `w` occupies in the swapped run. -/
def RotOK (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (w : Fin k)
    (t₀ t₁ t₂ : ℕ) : Prop :=
  ∀ t, t₀ < t → t ≤ t₂ → ∀ j, j ≠ w → I.twin (rotG conf o w t₀ t₁ t₂ t) ≠ some (conf t j)

lemma rotIdx_le {n₁ n i : ℕ} (h1 : n₁ ≤ n) (hi : i ≤ n) : rotIdx n₁ n i ≤ n := by
  unfold rotIdx; split_ifs <;> omega

/-- The swapped walk starts with the second lap ... -/
lemma rotIdx_B {n₁ n i : ℕ} (hi : i < n - n₁) : rotIdx n₁ n i = i + n₁ := by
  simp [rotIdx, hi]

/-- ... and ends with the first lap. -/
lemma rotIdx_A {n₁ n i : ℕ} (hi : n - n₁ ≤ i) : rotIdx n₁ n i = i - (n - n₁) := by
  have : ¬ i < n - n₁ := by omega
  simp [rotIdx, this]

/-- Positions of a closed double lap at the lap ends. -/
lemma wPos_ends (h : IsRun I conf o L) (w : Fin k) {t₀ t₁ t₂ : ℕ} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (h2L : t₂ ≤ L) (hc1 : conf t₁ w = conf t₀ w) (hc2 : conf t₂ w = conf t₀ w) :
    wPos conf o w t₀ t₂ 0 = conf t₀ w ∧ wPos conf o w t₀ t₂ (cnt o w t₀ t₁) = conf t₀ w ∧
      wPos conf o w t₀ t₂ (cnt o w t₀ t₂) = conf t₀ w := by
  refine ⟨?_, ?_, ?_⟩
  · have := wPos_spec h w (le_refl t₀) (le_trans h01 h12) h2L
    rwa [cnt_self] at this
  · rw [wPos_spec h w h01 h12 h2L, hc1]
  · rw [wPos_spec h w (le_trans h01 h12) le_rfl h2L, hc2]

/-- Arcs of the swapped walk. -/
lemma rot_arc_idx (h : IsRun I conf o L) (w : Fin k) {t₀ t₁ t₂ : ℕ} (h01 : t₀ ≤ t₁)
    (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L) (hc1 : conf t₁ w = conf t₀ w) (hc2 : conf t₂ w = conf t₀ w)
    {i : ℕ} (hi : i < cnt o w t₀ t₂) :
    I.edge (wPos conf o w t₀ t₂ (rotIdx (cnt o w t₀ t₁) (cnt o w t₀ t₂) i))
        (wPos conf o w t₀ t₂ (rotIdx (cnt o w t₀ t₁) (cnt o w t₀ t₂) (i + 1))) ∧
      I.owner (wPos conf o w t₀ t₂ (rotIdx (cnt o w t₀ t₁) (cnt o w t₀ t₂) (i + 1))) = w := by
  set n₁ := cnt o w t₀ t₁ with hn₁
  set n := cnt o w t₀ t₂ with hn
  have hle : n₁ ≤ n := cnt_mono w h12
  obtain ⟨hp0, -, hpn⟩ := wPos_ends (o := o) h w h01 h12 h2L hc1 hc2
  have h02 : t₀ ≤ t₂ := le_trans h01 h12
  by_cases hB : i + 1 < n - n₁
  · rw [rotIdx_B (by omega), rotIdx_B hB, show i + 1 + n₁ = i + n₁ + 1 by omega]
    exact wPos_arc h w h02 h2L (by omega)
  · by_cases hE : i + 1 = n - n₁
    · rw [rotIdx_B (by omega), rotIdx_A (by omega), show i + 1 - (n - n₁) = 0 by omega, hp0,
        ← hpn]
      have := wPos_arc (o := o) h w h02 h2L (i := i + n₁) (by omega)
      rwa [show i + n₁ + 1 = n by omega] at this
    · rw [rotIdx_A (by omega), rotIdx_A (by omega), show i + 1 - (n - n₁) = i - (n - n₁) + 1 by
        omega]
      exact wPos_arc h w h02 h2L (by omega)

/-- The swap is a rescheduling of `w` (given its legality condition `RotOK`). -/
theorem rot_resched (h : IsRun I conf o L) (w : Fin k) {t₀ t₁ t₂ : ℕ} (h01 : t₀ ≤ t₁)
    (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L) (hc1 : conf t₁ w = conf t₀ w) (hc2 : conf t₂ w = conf t₀ w)
    (hok : RotOK I conf o w t₀ t₁ t₂) : Resched I conf o w t₀ t₂ (rotG conf o w t₀ t₁ t₂) := by
  have hle : cnt o w t₀ t₁ ≤ cnt o w t₀ t₂ := cnt_mono w h12
  obtain ⟨hp0, hp1, hpn⟩ := wPos_ends (o := o) h w h01 h12 h2L hc1 hc2
  -- in-window values
  have hin : ∀ t, t₀ ≤ t → t ≤ t₂ → rotG conf o w t₀ t₁ t₂ t =
      wPos conf o w t₀ t₂ (rotIdx (cnt o w t₀ t₁) (cnt o w t₀ t₂) (cnt o w t₀ t)) := by
    intro t h1 h2; simp [rotG, h1, h2]
  refine ⟨?_, ?_, ?_, hok⟩
  · intro t ht
    by_cases hw : t₀ ≤ t ∧ t ≤ t₂
    · rw [hin t hw.1 hw.2]
      rcases ht with ht | ht
      · have : t = t₀ := by omega
        subst this
        rw [cnt_self]
        unfold rotIdx
        split_ifs
        · rw [zero_add, hp1]
        · rw [Nat.zero_sub, hp0]
      · have : t = t₂ := by omega
        subst this
        rw [rotIdx_A (by omega), show cnt o w t₀ t - (cnt o w t₀ t - cnt o w t₀ t₁) =
          cnt o w t₀ t₁ by omega, hp1, hc2]
    · simp [rotG, hw]
  · intro t h1 h2 hoth
    obtain ⟨j, s, hot, hjw⟩ := hoth
    have hm : ¬ WMv o w t := by
      rintro ⟨s', hs'⟩; rw [hot] at hs'; simp at hs'; exact hjw hs'.1
    rw [hin t h1 (by omega), hin (t + 1) (by omega) (by omega), cnt_succ_not w h1 hm]
  · intro t h1 h2 hne
    rw [hin t h1 (by omega), hin (t + 1) (by omega) (by omega)] at hne ⊢
    by_cases hm : WMv o w t
    · rw [cnt_succ_of w h1 hm]
      have hlt : cnt o w t₀ t < cnt o w t₀ t₂ := by
        have := cnt_succ_of (o := o) w h1 hm
        have := cnt_mono (o := o) (t₀ := t₀) w (show t + 1 ≤ t₂ by omega)
        omega
      exact rot_arc_idx h w h01 h12 h2L hc1 hc2 hlt
    · rw [cnt_succ_not w h1 hm] at hne; exact absurd rfl hne

/-- The swap changes `w`'s state only at its old slots. -/
lemma rot_chg_sub (w : Fin k) {t₀ t₁ t₂ : ℕ} :
    chg (rotG conf o w t₀ t₁ t₂) t₀ t₂ L ⊆ wMv o w t₀ t₂ L := by
  classical
  intro t ht
  simp only [chg, wMv, Finset.mem_filter] at ht ⊢
  obtain ⟨htL, h1, h2, hne⟩ := ht
  refine ⟨htL, h1, h2, ?_⟩
  by_contra hm
  apply hne
  have h1' : t₀ ≤ t + 1 ∧ t + 1 ≤ t₂ := ⟨by omega, by omega⟩
  have h2' : t₀ ≤ t ∧ t ≤ t₂ := ⟨h1, by omega⟩
  simp only [rotG, h1', h2', and_self, ite_true]
  rw [cnt_succ_not w h1 (fun ⟨s, hs⟩ => hm ⟨s, hs⟩)]

/-- **Lap swap.**  In a cheapest run let `w` be on the same state `P'` at `t₀ ≤ t₁ ≤ t₂`
(two consecutive laps `A = [t₀, t₁]`, `B = [t₁, t₂]`).  If the swapped trajectory (`B` first, then
`A`, on the same slots; all other moves unchanged) satisfies `RotOK`, it is a run with the same
ends and the same number of moves, hence again a cheapest run. -/
theorem lap_swap (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (w : Fin k) {t₀ t₁ t₂ : ℕ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L) (hc1 : conf t₁ w = conf t₀ w)
    (hc2 : conf t₂ w = conf t₀ w) (hok : RotOK I conf o w t₀ t₁ t₂) :
    IsShortest I (rsC conf w (rotG conf o w t₀ t₁ t₂)) (rsO o w t₀ t₂ (rotG conf o w t₀ t₁ t₂)) L ∧
      rsC conf w (rotG conf o w t₀ t₁ t₂) 0 = conf 0 ∧
      rsC conf w (rotG conf o w t₀ t₁ t₂) L = conf L ∧
      nMoves (rsO o w t₀ t₂ (rotG conf o w t₀ t₁ t₂)) L = nMoves o L := by
  have hr := rot_resched hsh.1 w h01 h12 h2L hc1 hc2 hok
  have hsub := Finset.card_le_card (rot_chg_sub (conf := conf) (o := o) (L := L) w (t₀ := t₀)
    (t₁ := t₁) (t₂ := t₂))
  have hs := resched_shortest hI hsh h2L hr hsub
  have hge := resched_ge hI hsh h2L hr
  have hm := resched_moves (L := L) hr.busy
  exact ⟨hs, rsC_zero hr, rsC_end hr h2L, by omega⟩

/-- Twin exclusion persists while `w` stays on `x`. -/
lemma excl_stay (hI : I.SymmTwin) (h : IsRun I conf o L) {w j : Fin k} (hjw : j ≠ w) {x : Fin m}
    {a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L) (hw : ∀ t, a ≤ t → t ≤ b → conf t w = x)
    (ha : I.twin x ≠ some (conf a j)) : I.twin x ≠ some (conf b j) := by
  induction b, hab using Nat.le_induction with
  | base => exact ha
  | succ b hab ih =>
    have ih' := ih (by omega) (fun t h1 h2 => hw t h1 (by omega))
    have hstep := h b (by omega)
    cases hob : o b with
    | none => rw [hob] at hstep; rw [hstep]; exact ih'
    | some is =>
      obtain ⟨i, s⟩ := is
      rw [hob] at hstep
      obtain ⟨⟨-, -, hfr⟩, hnext⟩ := hstep
      by_cases hij : j = i
      · subst hij
        rw [hnext, Function.update_self]
        intro htw
        exact hfr w (Ne.symm hjw) (by rw [hI _ _ htw, hw b hab (by omega)])
      · rw [hnext, Function.update_of_ne hij]; exact ih'

/-- After `w`'s first move in a window, nobody sits on the twin of `w`'s state. -/
lemma excl_entered (hI : I.SymmTwin) (h : IsRun I conf o L) {w j : Fin k} (hjw : j ≠ w)
    {t₀ u : ℕ} (h0u : t₀ ≤ u) (huL : u ≤ L) (hc : 0 < cnt o w t₀ u) :
    I.twin (conf u w) ≠ some (conf u j) := by
  obtain ⟨e, he0, heu, hei, s, hos⟩ := cnt_slot (o := o) w (i := cnt o w t₀ u - 1) u h0u (by omega)
  have hstep := h e (by omega)
  rw [hos] at hstep
  obtain ⟨⟨-, -, hfr⟩, hnext⟩ := hstep
  have hc1 : cnt o w t₀ (e + 1) = cnt o w t₀ u := by rw [cnt_succ_of w he0 ⟨s, hos⟩, hei]; omega
  have hconst : ∀ t, e + 1 ≤ t → t ≤ u → conf t w = s := by
    intro t h1 h2
    have := cnt_mono (o := o) (t₀ := t₀) w h1
    have := cnt_mono (o := o) (t₀ := t₀) w h2
    rw [cnt_const (t₀ := t₀) h w (by omega) h1 (by omega) (by omega), hnext, Function.update_self]
  rw [hconst u (by omega) le_rfl]
  refine excl_stay hI h hjw (by omega) huL hconst ?_
  rw [hnext, Function.update_of_ne hjw]
  exact hfr j hjw

/-- **Exact failure of the lap swap.**  If `RotOK` fails, some `j ≠ w` sits at a time `t` of the
window on the twin of `w`'s new state, which is `w`'s old state at a matching time `u` of the OTHER
lap (`u ∈ [t₁, t₂]` while the swapped run is in its first part, `u ∈ [t₀, t₁]` afterwards); if `w`
had entered that state in the window (`0 < cnt u`), `j` is elsewhere at `u`: it crosses the lap
boundary (a hold of the other branch).  Conversely any such `t, j` falsifies `RotOK`. -/
theorem rot_fail (hI : I.SymmTwin) (h : IsRun I conf o L) (w : Fin k) {t₀ t₁ t₂ : ℕ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L) (hno : ¬ RotOK I conf o w t₀ t₁ t₂) :
    ∃ t j u, t₀ < t ∧ t ≤ t₂ ∧ j ≠ w ∧ t₀ ≤ u ∧ u ≤ t₂ ∧
      cnt o w t₀ u = rotIdx (cnt o w t₀ t₁) (cnt o w t₀ t₂) (cnt o w t₀ t) ∧
      conf u w = rotG conf o w t₀ t₁ t₂ t ∧ I.twin (conf u w) = some (conf t j) ∧
      (cnt o w t₀ t < cnt o w t₀ t₂ - cnt o w t₀ t₁ → t₁ ≤ u) ∧
      (cnt o w t₀ t₂ - cnt o w t₀ t₁ ≤ cnt o w t₀ t → u ≤ t₁) ∧
      (0 < cnt o w t₀ u → conf u j ≠ conf t j) := by
  unfold RotOK at hno
  push Not at hno
  obtain ⟨t, h1, h2, j, hjw, htw⟩ := hno
  have hrot : rotG conf o w t₀ t₁ t₂ t =
      wPos conf o w t₀ t₂ (rotIdx (cnt o w t₀ t₁) (cnt o w t₀ t₂) (cnt o w t₀ t)) := by
    have : t₀ ≤ t ∧ t ≤ t₂ := ⟨by omega, h2⟩
    simp [rotG, this]
  set n₁ := cnt o w t₀ t₁ with hn₁
  set n := cnt o w t₀ t₂ with hn
  have hle : n₁ ≤ n := cnt_mono w h12
  have hct : cnt o w t₀ t ≤ n := cnt_mono w h2
  -- the matching old time
  obtain ⟨u, hu1, hu2, hu3, hside1, hside2⟩ : ∃ u, t₀ ≤ u ∧ u ≤ t₂ ∧
      cnt o w t₀ u = rotIdx n₁ n (cnt o w t₀ t) ∧ (cnt o w t₀ t < n - n₁ → t₁ ≤ u) ∧
      (n - n₁ ≤ cnt o w t₀ t → u ≤ t₁) := by
    by_cases hB : cnt o w t₀ t < n - n₁
    · rw [rotIdx_B hB]
      obtain ⟨u, ha, hb, hc⟩ := cnt_ivt (o := o) w h01 (i := cnt o w t₀ t + n₁) (by omega) t₂ h12
        (by omega)
      exact ⟨u, by omega, hb, hc, fun _ => ha, fun h' => absurd h' (by omega)⟩
    · rw [rotIdx_A (by omega)]
      obtain ⟨u, ha, hb, hc⟩ := cnt_ivt (o := o) w (le_refl t₀)
        (i := cnt o w t₀ t - (n - n₁)) (by rw [cnt_self]; omega) t₁ h01 (by omega)
      exact ⟨u, ha, by omega, hc, fun h' => absurd h' hB, fun _ => hb⟩
  have hpos : conf u w = rotG conf o w t₀ t₁ t₂ t := by
    rw [hrot, ← hu3, wPos_spec h w hu1 hu2 h2L]
  refine ⟨t, j, u, h1, h2, hjw, hu1, hu2, hu3, hpos, by rw [hpos]; exact htw, hside1, hside2, ?_⟩
  intro hc heq
  exact excl_entered hI h hjw hu1 (by omega) hc (by rw [heq, hpos]; exact htw)

end Rotate

/-! ### Parking one token on a state: delayed departures, collapses, branch holds -/

section Holds

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma excl_after_move (h : IsRun I conf o L) {w j : Fin k} (hjw : j ≠ w) {e : ℕ} (he : e < L)
    {s : Fin m} (hos : o e = some (w, s)) : I.twin s ≠ some (conf (e + 1) j) := by
  have hstep := h e he
  rw [hos] at hstep
  obtain ⟨⟨-, -, hfr⟩, hnext⟩ := hstep
  rw [hnext, Function.update_of_ne hjw]
  exact hfr j hjw

lemma conf_after_move (h : IsRun I conf o L) {w : Fin k} {e : ℕ} (he : e < L) {s : Fin m}
    (hos : o e = some (w, s)) : conf (e + 1) w = s := by
  have hstep := h e he
  rw [hos] at hstep
  rw [hstep.2, Function.update_self]

open Classical in
/-- `w` parked on `x` during `(a, b]`, unchanged elsewhere. -/
noncomputable def parkG (conf : ℕ → Conf k m) (w : Fin k) (a b : ℕ) (x : Fin m) : ℕ → Fin m :=
  fun t => if a < t ∧ t ≤ b then x else conf t w

lemma parkG_in {w : Fin k} {a b t : ℕ} {x : Fin m} (h1 : a < t) (h2 : t ≤ b) :
    parkG conf w a b x t = x := by simp [parkG, h1, h2]

lemma parkG_out {w : Fin k} {a b t : ℕ} {x : Fin m} (h : t ≤ a ∨ b < t) :
    parkG conf w a b x t = conf t w := by
  have : ¬ (a < t ∧ t ≤ b) := by omega
  simp [parkG, this]

/-- **Parking is a rescheduling.**  Let `w` move at `b`; park it on `x` during `(a, b]`.  This is
legal if `x` can be reached at `a` (`w` is on `x`, or moves at `a` along an arc into `x`), left at `b`
(towards `w`'s old state at `b + 1`, or that state is `x`), and nobody sits on `twin x` during
`(a, b]`.  The parked trajectory changes at most at `a` and `b`, and not at `a` if `w` is on `x`. -/
theorem park_resched (h : IsRun I conf o L) {w : Fin k} {a b : ℕ} (hab : a < b) (hbL : b < L)
    {x : Fin m}
    (hA : conf a w = x ∨ (I.edge (conf a w) x ∧ I.owner x = w ∧ WMv o w a))
    (hB : conf (b + 1) w = x ∨ (I.edge x (conf (b + 1) w) ∧ I.owner (conf (b + 1) w) = w))
    (hb : WMv o w b)
    (hfree : ∀ t, a < t → t ≤ b → ∀ j, j ≠ w → I.twin x ≠ some (conf t j)) :
    Resched I conf o w a (b + 1) (parkG conf w a b x) ∧
      (∀ t ∈ chg (parkG conf w a b x) a (b + 1) L, t = a ∨ t = b) ∧
      (conf a w = x → a ∉ chg (parkG conf w a b x) a (b + 1) L) := by
  classical
  have hbx : ¬ OtherMv o w b := by
    rintro ⟨j, s, hos, hjw⟩
    obtain ⟨s', hs'⟩ := hb
    rw [hos] at hs'; simp at hs'; exact hjw hs'.1
  have hstay : ∀ t, a < t → t < b → parkG conf w a b x (t + 1) = parkG conf w a b x t := by
    intro t h1 h2
    rw [parkG_in h1 (by omega), parkG_in (by omega) (by omega)]
  have hA' : conf a w = x → parkG conf w a b x (a + 1) = parkG conf w a b x a := by
    intro hx
    rw [parkG_in (by omega) (by omega), parkG_out (Or.inl le_rfl), hx]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    exact parkG_out (by omega)
  · intro t h1 h2 hoth
    rcases Nat.lt_or_ge a t with hat | hat
    · have htb : t ≠ b := by rintro rfl; exact hbx hoth
      exact hstay t hat (by omega)
    · have : t = a := by omega
      subst this
      rcases hA with hx | ⟨-, -, hm⟩
      · exact hA' hx
      · exfalso
        obtain ⟨j, s, hos, hjw⟩ := hoth
        obtain ⟨s', hs'⟩ := hm
        rw [hos] at hs'; simp at hs'; exact hjw hs'.1
  · intro t h1 h2 hne
    rcases Nat.lt_or_ge a t with hat | hat
    · by_cases htb : t = b
      · subst htb
        rw [parkG_in hat le_rfl, parkG_out (Or.inr (by omega))] at hne ⊢
        rcases hB with hx | hx
        · exact absurd hx hne
        · exact hx
      · exact absurd (hstay t hat (by omega)) hne
    · have hta : t = a := by omega
      rw [hta] at hne ⊢
      rcases hA with hx | ⟨he, hown, -⟩
      · exact absurd (hA' hx) hne
      · rw [parkG_in (t := a + 1) (by omega) (by omega), parkG_out (t := a) (Or.inl le_rfl)]
        exact ⟨he, hown⟩
  · intro t h1 h2 j hjw
    by_cases htb : t ≤ b
    · rw [parkG_in h1 htb]; exact hfree t h1 htb j hjw
    · have : t = b + 1 := by omega
      subst this
      rw [parkG_out (Or.inr (by omega))]
      obtain ⟨s, hos⟩ := hb
      rw [conf_after_move h hbL hos]
      exact excl_after_move h hjw hbL hos
  · intro t ht
    simp only [chg, Finset.mem_filter] at ht
    obtain ⟨-, h1, h2, hne⟩ := ht
    by_contra hc
    push Not at hc
    exact hne (hstay t (by omega) (by omega))
  · intro hx ht
    simp only [chg, Finset.mem_filter] at ht
    exact ht.2.2.2 (hA' hx)

lemma mem_wMv {w : Fin k} {t₀ t₂ t : ℕ} (htL : t < L) (h1 : t₀ ≤ t) (h2 : t < t₂)
    (hm : WMv o w t) : t ∈ wMv o w t₀ t₂ L := by
  classical
  simp only [wMv, Finset.mem_filter, Finset.mem_range]
  exact ⟨htL, h1, h2, hm⟩

/-- **Delayed departure** (dual of `shortcut`).  In a cheapest run let `w` leave `x` at `e₁` and,
later, move into `s` at `e₂`, where `x → s` is an arc.  Then some other token sits on `twin x` at
some time of `(e₁, e₂]` — otherwise `w` waits on `x` and moves `x → s` at `e₂`. -/
theorem delay_cut (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w : Fin k} {e₁ e₂ : ℕ}
    (h12 : e₁ < e₂) (he₂ : e₂ < L) {x y s : Fin m} (hx : conf e₁ w = x)
    (ho₁ : o e₁ = some (w, y)) (ho₂ : o e₂ = some (w, s)) (hxs : I.edge x s) :
    ∃ t, e₁ < t ∧ t ≤ e₂ ∧ ∃ j, j ≠ w ∧ I.twin x = some (conf t j) := by
  classical
  by_contra hno
  push Not at hno
  have hs : conf (e₂ + 1) w = s := conf_after_move hsh.1 he₂ ho₂
  have hown : I.owner s = w := owner_mover hsh.1 he₂ ho₂
  obtain ⟨hr, hch, hcha⟩ := park_resched hsh.1 h12 he₂ (Or.inl hx)
    (Or.inr ⟨by rw [hs]; exact hxs, by rw [hs]; exact hown⟩) ⟨s, ho₂⟩
    (fun t h1 h2 j hjw => hno t h1 h2 j hjw)
  have hge := resched_ge hI hsh (by omega) hr
  have hsub : chg (parkG conf w e₁ e₂ x) e₁ (e₂ + 1) L ⊆ {e₂} := by
    intro t ht
    rcases hch t ht with rfl | rfl
    · exact absurd ht (hcha hx)
    · simp
  have hsup : ({e₁, e₂} : Finset ℕ) ⊆ wMv o w e₁ (e₂ + 1) L := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_wMv (by omega) le_rfl (by omega) ⟨y, ho₁⟩
    · exact mem_wMv he₂ (by omega) (by omega) ⟨s, ho₂⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_card hsup
  rw [Finset.card_pair (by omega)] at h2
  simp at h1
  omega

/-- **Branch hold (the bite lemma, correct form).**  In a cheapest run let `w` leave `P` at `d`,
move once more strictly inside `(d, r)` and re-enter `P` at `r` (e.g. a double lap
`P → a → P → b → P`).  Then EVERY two-way neighbour `c` of `P` (arcs `P → c → P`) is held: some
other token sits on `twin c` at some time of `(d, r]`.  Otherwise `w` moves `P → c` at `d`, waits on
`c` and returns at `r`: two moves instead of at least three, all other moves unchanged (in
particular the pushes of the owner of `twin P` stay legal, `w` being off `P` throughout). -/
theorem branch_hold (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w : Fin k} {d r : ℕ}
    (hdr : d < r) (hrL : r < L) {P a c : Fin m} (hd : conf d w = P) (hod : o d = some (w, a))
    (hor : o r = some (w, P)) (hmid : ∃ t, d < t ∧ t < r ∧ WMv o w t)
    (hPc : I.edge P c) (hcP : I.edge c P) (hc : I.owner c = w) :
    ∃ t, d < t ∧ t ≤ r ∧ ∃ j, j ≠ w ∧ I.twin c = some (conf t j) := by
  classical
  by_contra hno
  push Not at hno
  have hP : conf (r + 1) w = P := conf_after_move hsh.1 hrL hor
  have hown : I.owner P = w := owner_mover hsh.1 hrL hor
  obtain ⟨hr, hch, -⟩ := park_resched hsh.1 hdr hrL (x := c)
    (Or.inr ⟨by rw [hd]; exact hPc, hc, ⟨a, hod⟩⟩)
    (Or.inr ⟨by rw [hP]; exact hcP, by rw [hP]; exact hown⟩) ⟨P, hor⟩
    (fun t h1 h2 j hjw => hno t h1 h2 j hjw)
  have hge := resched_ge hI hsh (by omega) hr
  have hsub : chg (parkG conf w d r c) d (r + 1) L ⊆ {d, r} := by
    intro t ht
    rcases hch t ht with rfl | rfl <;> simp
  obtain ⟨t, h1, h2, hm⟩ := hmid
  have hsup : ({d, t, r} : Finset ℕ) ⊆ wMv o w d (r + 1) L := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_wMv (by omega) le_rfl (by omega) ⟨a, hod⟩
    · exact mem_wMv (by omega) (by omega) (by omega) hm
    · exact mem_wMv hrL (by omega) (by omega) ⟨P, hor⟩
  have c1 := Finset.card_le_card hsub
  have c2 := Finset.card_le_card hsup
  rw [Finset.card_pair (by omega)] at c1
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)] at c2
  omega

/-- An untwinned two-way neighbour of `P` forbids every excursion from `P` with at least three
moves (in particular every double lap) in a cheapest run. -/
theorem free_branch (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w : Fin k} {d r : ℕ}
    (hdr : d < r) (hrL : r < L) {P a c : Fin m} (hd : conf d w = P) (hod : o d = some (w, a))
    (hor : o r = some (w, P)) (hPc : I.edge P c) (hcP : I.edge c P) (hc : I.owner c = w)
    (hnone : I.twin c = none) : ∀ t, d < t → t < r → ¬ WMv o w t := by
  intro t h1 h2 hm
  obtain ⟨t', -, -, j, -, htw⟩ :=
    branch_hold hI hsh hdr hrL hd hod hor ⟨t, h1, h2, hm⟩ hPc hcP hc
  rw [hnone] at htw
  simp at htw

/-- **Hold pattern of a surviving figure-eight.**  In a cheapest run let `w` make the double lap
`P → a → … → P → b → … → P`: depart to `a` at `d₁`, leave `a` at `e₁`, depart from `P` to `b` at `d₂`,
re-enter `P` at `r₂` (with an arc `a → P`).  Then
1. `twin b` is occupied during `[d₁, d₂]` (the second branch is held during the first lap),
2. `twin a` is occupied during `(e₁, r₂]` (the first branch is re-taken during the second lap),
3. the centre is pushed in each lap: another token enters `twin P` in `[d₁, d₂)` and in
   `[d₂, r₂]`. -/
theorem eight_holds (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w : Fin k}
    {d₁ e₁ d₂ r₂ : ℕ} (h1 : d₁ < e₁) (h2 : e₁ < d₂) (h3 : d₂ < r₂) (hrL : r₂ < L)
    {P a b y : Fin m} (hd₁ : conf d₁ w = P) (hod₁ : o d₁ = some (w, a)) (he₁ : conf e₁ w = a)
    (hoe₁ : o e₁ = some (w, y)) (hd₂ : conf d₂ w = P) (hod₂ : o d₂ = some (w, b))
    (hor : o r₂ = some (w, P)) (haP : I.edge a P) :
    (∃ t, d₁ ≤ t ∧ t ≤ d₂ ∧ ∃ j, j ≠ w ∧ I.twin b = some (conf t j)) ∧
    (∃ t, e₁ < t ∧ t ≤ r₂ ∧ ∃ j, j ≠ w ∧ I.twin a = some (conf t j)) ∧
    (∃ t, d₁ ≤ t ∧ t < d₂ ∧ ∃ i s, o t = some (i, s) ∧ i ≠ w ∧ I.twin s = some P) ∧
    (∃ t, d₂ ≤ t ∧ t ≤ r₂ ∧ ∃ i s, o t = some (i, s) ∧ i ≠ w ∧ I.twin s = some P) := by
  have hret := hsh.retProp
  refine ⟨shortcut hI hsh (by omega) (by omega) hod₁ (by rw [hd₂, hd₁]) hod₂,
    delay_cut hI hsh (by omega) hrL he₁ hoe₁ hor haP, ?_, ?_⟩
  · obtain ⟨t, ht1, ht2, i, s, hos, hi, htw⟩ :=
      hret w d₁ d₂ (by omega) (by rw [hd₂, hd₁]) d₁ le_rfl (by omega) a hod₁
    exact ⟨t, ht1, ht2, i, s, hos, hi, by rw [htw, hd₁]⟩
  · have hP : conf (r₂ + 1) w = P := conf_after_move hsh.1 hrL hor
    obtain ⟨t, ht1, ht2, i, s, hos, hi, htw⟩ :=
      hret w d₂ (r₂ + 1) (by omega) (by rw [hP, hd₂]) d₂ le_rfl (by omega) b hod₂
    exact ⟨t, ht1, by omega, i, s, hos, hi, by rw [htw, hd₂]⟩

end Holds

end ZeroPlayer
end MX
