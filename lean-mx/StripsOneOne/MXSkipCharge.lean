import StripsOneOne.MXOrbitWindow
import StripsOneOne.MXGain

/-!
# Canonical skips and the charge of re-made choices (§47, UB round 16)

Round 16 of the upper-bound path.  Round 15 (`MXOrbitWindow`) gave `snap_skip` (at every snapshot
every closed set with a lap contains a *skip*) and planned: (1) a canonical skip, (2) an injective
charge "charged lap ↦ skip", (3) a bound on skips per token, hoping for `R ≤ poly + #charged laps`.
This file makes (1) formal, makes the charge globally injective in time, and shows (formally) why the
planned inequality cannot come out of `remade_gain`: the charge walks back along a single lock.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms; any MX instance with
symmetric twins, cheapest runs).
* *Exact lock counting.*  `twin_count_ge`, **`lock_exact`**: if `u` sits on `a` at `T` and `q`, the
  owner of `twin a` enters it during `[T, q)` exactly as often as `u` enters `a`.
* *Canonical windows and skips.*  `LapOk`, **`lapT`** (earliest window `[T, q)` on the snapshot state
  with at most one entry: the last lap, or a lap-free window), `lapT_spec`, `lapT_le`,
  **`lapT_le_entry`** (a return puts the move inside the window), `Skip` (member has a lap, its
  partner's canonical window misses the twin), `skip_cards`, `orbLe_k` (every partner orbit has length
  `≤ k`), **`orbit_skip`**, **`first_skip`** (the canonical skip: the least orbit index whose member
  skips, all earlier members covered), **`skip_paid_before`** (the paying entry of the partner lies
  before the partner's window, which avoids the twin: a *partial lap*), **`noSkip_cover`**,
  **`snapshot_partial`** (every closed set with a lap contains a partial lap), `still_of_zero`,
  **`skip_of_still`** (a member whose partner has no lap skips: the snapshot condition binds only on
  closed sets of revisited states, e.g. partner cycles with laps everywhere).
* *The charge.*  `remade_owner`, `remade_det` (a re-made choice is determined by its second
  departure), **`charge_inj`** (the charge "re-made choice ↦ departure of the twin owner inside the
  loop" is injective over ALL tokens and states), **`charge_back`** (if the charged departure is itself
  a re-made choice, its own charge is the departure that STARTS the original re-made choice: charge
  chains run backwards through the alternating departure sequence of one lock, so `remade_gain` is
  self-referential and charged repeats bound only the number of maximal re-made runs per lock, not
  their length), **`repeat_skip`** (every repeat opens a canonical skip at `τ + 1`),
  **`charge_skip`** (classification: first departure / re-made, charged back / repeat with a
  canonical first skip on the far end's orbit).
* *Gears.*  **`pair_delete`**: a closed pair at a snapshot whose windows cover each other's twins does
  not move — gears whose laps are full cycles through the coupled states are never cheapest, at any
  phase; only partial (ping-pong / figure-eight) laps survive.

**Paper (ro/sec47/paths.md, UB-32, UB-33).**  The round-15 target `R ≤ poly + #charged laps` has a
gap (`charge_back`); the canonical skip map "charged lap ↦ (token, lap)" is not injective in general
(many fast laps nested in one slow last lap map to the same skip), and skips per token cannot be
bounded by lock counts (`lock_exact` makes every lap paid exactly once).  HD's "bite lemma" is a
statement about the phase of evictions, which windows (snapshot skips) cannot see: the figure-eight
gear meets every snapshot condition through partial laps or still partners.  What is needed is a
third kind of exchange beyond window deletion and swapping: lap permutation / rerouting at a branch.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### Exact lock counting -/

section Exact

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Lock alternation, lower bound.**  If `u` is on `a = conf q u` at `T` and at `q`, every entry of
`u` into `a` during `[T, q)` is preceded (after the previous one) by an entry of the partner into the
twin `x` of `a`: the partner enters `x` during `[T, q)` at least as often as `u` enters `a`. -/
lemma twin_count_ge (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {T q : ℕ} (hq : q ≤ L) {u : Fin k} {x : Fin m} (htw : I.twin (conf q u) = some x)
    (hT : conf T u = conf q u) :
    (winE o T q u (conf q u)).card ≤ (winE o T q (I.owner x) x).card := by
  classical
  set a := conf q u with ha
  set E := winE o T q u a with hE
  refine Gain.card_le_of_charge
    (P := fun e g => e ∈ E ∧ g < e ∧ ∀ e' ∈ E, e' < e → e' < g) ?_ ?_
  · intro e he
    have heE := he
    rw [hE, mem_winE] at he
    obtain ⟨hTe, heq, hoe⟩ := he
    -- the previous time `u` sat on `a`
    set P := E.filter (· < e) with hP
    have hprev : ∃ b, T ≤ b ∧ b ≤ e ∧ conf b u = a ∧ ∀ e' ∈ E, e' < e → e' < b := by
      rcases P.eq_empty_or_nonempty with hPe | hPn
      · refine ⟨T, le_rfl, hTe, hT, fun e' he' hlt => ?_⟩
        exfalso
        have : e' ∈ P := Finset.mem_filter.2 ⟨he', hlt⟩
        rw [hPe] at this
        exact absurd this (Finset.notMem_empty _)
      · set c := P.max' hPn
        have hcP : c ∈ P := P.max'_mem hPn
        have hc := Finset.mem_filter.1 hcP
        have hcE := mem_winE.1 (show c ∈ winE o T q u a from hc.1)
        refine ⟨c + 1, by omega, by omega, conf_succ_mover h (by omega) hcE.2.2,
          fun e' he' hlt => ?_⟩
        have : e' ≤ c := P.le_max' e' (Finset.mem_filter.2 ⟨he', hlt⟩)
        omega
    obtain ⟨b, hTb, hbe, hb, hlt⟩ := hprev
    have he1 : conf (e + 1) u = a := conf_succ_mover h (by omega) hoe
    obtain ⟨t, h1, h2, i, s, hos, hiu, hts⟩ :=
      hret u b (e + 1) (by omega) (by rw [he1, hb]) e hbe (by omega) a hoe
    rw [hb] at hts
    have hsx : s = x := by
      have := hI _ _ hts
      rw [htw] at this
      exact (Option.some.inj this).symm
    have hio : I.owner x = i := by rw [← hsx]; exact owner_mover h (by omega) hos
    have hte : t ≠ e := by
      intro hte; rw [hte, hoe] at hos
      exact hiu (Prod.mk.inj (Option.some.inj hos)).1.symm
    refine ⟨t, mem_winE.2 ⟨by omega, by omega, by rw [hio, ← hsx]; exact hos⟩, heE, by omega,
      fun e' he' hlt' => by have := hlt e' he' hlt'; omega⟩
  · rintro e₁ e₂ g ⟨he1, hg1, hh1⟩ ⟨he2, hg2, hh2⟩
    rcases Nat.lt_trichotomy e₁ e₂ with hlt | heq | hgt
    · have := hh2 e₁ he1 hlt; omega
    · exact heq
    · have := hh1 e₂ he2 hgt; omega

/-- **Exact lock counting.**  If `u` sits on `a = conf q u` at `T` and at `q`, its partner (the owner
of `x = twin a`, another token) enters `x` during `[T, q)` exactly as often as `u` enters `a`. -/
theorem lock_exact (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {T q : ℕ} (hq : q ≤ L) {u : Fin k} {x : Fin m} (htw : I.twin (conf q u) = some x)
    (hne : I.owner x ≠ u) (hT : conf T u = conf q u) :
    (winE o T q (I.owner x) x).card = (winE o T q u (conf q u)).card :=
  le_antisymm (twin_count_le hI h hret hq htw hne T) (twin_count_ge hI h hret hq htw hT)

end Exact

/-! ### Canonical last-lap windows and skips -/

section Canon

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- `[T, q)` is an admissible last-lap window of `u` at the snapshot `q`: it starts on the snapshot
state and contains at most one entry into it. -/
def LapOk (o : ℕ → Option (Fin k × Fin m)) (conf : ℕ → Conf k m) (q : ℕ) (u : Fin k) (T : ℕ) :
    Prop :=
  conf T u = conf q u ∧ (winE o T q u (conf q u)).card ≤ 1

lemma lapOk_self (q : ℕ) (u : Fin k) : LapOk o conf q u q := by
  classical
  refine ⟨rfl, ?_⟩
  have : winE o q q u (conf q u) = ∅ := by
    unfold winE; simp
  rw [this]; simp

open Classical in
/-- **The canonical last-lap window** of `u` at `q`: the earliest admissible start.  If `u` left its
snapshot state and came back, the window `[lapT q u, q)` is exactly its last lap (one entry); if not,
it contains no entry. -/
noncomputable def lapT (o : ℕ → Option (Fin k × Fin m)) (conf : ℕ → Conf k m) (q : ℕ)
    (u : Fin k) : ℕ :=
  Nat.find (⟨q, lapOk_self q u⟩ : ∃ T, LapOk o conf q u T)

lemma lapT_spec (q : ℕ) (u : Fin k) : LapOk o conf q u (lapT o conf q u) := by
  classical
  unfold lapT; exact Nat.find_spec _

lemma lapT_conf (q : ℕ) (u : Fin k) : conf (lapT o conf q u) u = conf q u :=
  (lapT_spec q u).1

lemma lapT_card (q : ℕ) (u : Fin k) : (winE o (lapT o conf q u) q u (conf q u)).card ≤ 1 :=
  (lapT_spec q u).2

lemma lapT_le_of {q : ℕ} {u : Fin k} {T : ℕ} (hT : LapOk o conf q u T) : lapT o conf q u ≤ T := by
  classical
  unfold lapT; exact Nat.find_min' _ hT

lemma lapT_le (q : ℕ) (u : Fin k) : lapT o conf q u ≤ q := lapT_le_of (lapOk_self q u)

/-- **A return opens the canonical window.**  If `u` enters `y` at `τ` and was on `y` at some earlier
time `t₀ ≤ τ`, the canonical window of `u` at `τ + 1` starts at or before `τ`: it contains the move. -/
lemma lapT_le_entry (h : IsRun I conf o L) {u : Fin k} {y : Fin m} {τ t₀ : ℕ} (hτ : τ < L)
    (ho : o τ = some (u, y)) (ht₀ : t₀ ≤ τ) (h0 : conf t₀ u = y) :
    lapT o conf (τ + 1) u ≤ τ := by
  classical
  have hy : conf (τ + 1) u = y := conf_succ_mover h hτ ho
  set S := (Finset.Icc t₀ τ).filter (fun t => conf t u = y) with hS
  have hne : S.Nonempty := ⟨t₀, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, ht₀⟩, h0⟩⟩
  set c := S.max' hne
  have hc := Finset.mem_filter.1 (S.max'_mem hne)
  have hcI := Finset.mem_Icc.1 hc.1
  have hok : LapOk o conf (τ + 1) u c := by
    refine ⟨by rw [hc.2, hy], ?_⟩
    rw [hy]
    have hsub : winE o c (τ + 1) u y ⊆ {τ} := by
      intro e he
      obtain ⟨h1, h2, h3⟩ := mem_winE.1 he
      rw [Finset.mem_singleton]
      by_contra hneq
      have he1 : conf (e + 1) u = y := conf_succ_mover h (by omega) h3
      have : e + 1 ≤ c := S.le_max' (e + 1)
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, he1⟩)
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  exact (lapT_le_of hok).trans hcI.2

/-- **A skip at the snapshot `q`.**  `u` has a lap in its canonical window, but its partner (the owner
of the twin `x` of `u`'s state, another token) does not enter `x` inside its own canonical window. -/
def Skip (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (q : ℕ)
    (u : Fin k) : Prop :=
  ∃ x, I.twin (conf q u) = some x ∧ I.owner x ≠ u ∧
    (winE o (lapT o conf q (I.owner x)) q (I.owner x) x).card <
      (winE o (lapT o conf q u) q u (conf q u)).card

/-- Shape of a skip: one entry on the member's side, none on the partner's. -/
lemma skip_cards {q : ℕ} {u : Fin k} (hs : Skip I conf o q u) :
    ∃ x, I.twin (conf q u) = some x ∧ I.owner x ≠ u ∧
      winE o (lapT o conf q (I.owner x)) q (I.owner x) x = ∅ ∧
      (winE o (lapT o conf q u) q u (conf q u)).card = 1 := by
  obtain ⟨x, hx, hne, hlt⟩ := hs
  have h1 := lapT_card (o := o) (conf := conf) q u
  exact ⟨x, hx, hne, Finset.card_eq_zero.1 (by omega), by omega⟩

/-- Every partner orbit has length at most `k` (pigeonhole). -/
lemma orbLe_k (c : Conf k m) (z : Fin k) : OrbLe I c z k := by
  set f := nextP I c
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (k + 1) => f^[i.val] z) (by simp)
  have key : ∀ a b : ℕ, a < b → b ≤ k → f^[a] z = f^[b] z → OrbLe I c z k := by
    intro a b hab hbk he
    refine ⟨k - b + a, by omega, ?_⟩
    have h1 : f^[k] z = f^[k - b] (f^[b] z) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [h1, ← he, ← Function.iterate_add_apply]
  have hav := a.isLt
  have hbv := b.isLt
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact key a b hlt (by omega) he
  · exact key b a hgt (by omega) he.symm

/-- **Orbit skip.**  In a cheapest run, if `w` moves inside its canonical window at the snapshot `q`,
some member of the partner orbit of `w` at `q` skips (`snap_skip` on the orbit, a closed set, with
the canonical windows). -/
theorem orbit_skip (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L)
    {w : Fin k} {t : ℕ} {s : Fin m} (h1 : lapT o conf q w ≤ t) (h2 : t < q)
    (ho : o t = some (w, s)) :
    ∃ i, i < k ∧ Skip I conf o q ((nextP I (conf q))^[i] w) := by
  classical
  have hr : OrbLe I (conf q) w k := orbLe_k _ _
  have hk : 0 < k := (Nat.zero_le _).trans_lt w.isLt
  obtain ⟨z, hz, x, hx, hne, -, hlt⟩ := snap_skip hI hsh hq (orbSet I (conf q) w k)
    (fun u => lapT o conf q u) (fun u _ => lapT_conf q u)
    (fun z hz x hx => orbSet_closed hI hr z hz x (hI _ _ hx))
    (Finset.mem_image.2 ⟨0, Finset.mem_range.2 hk, rfl⟩) h1 h2 ho
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨i, Finset.mem_range.1 hi, x, hx, hne, hlt⟩

/-- **The canonical skip.**  Under the hypotheses of `orbit_skip` there is a least orbit index `i < k`
whose member skips: the first member along the partner orbit of `w` whose partner skips its twin. -/
theorem first_skip (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L)
    {w : Fin k} {t : ℕ} {s : Fin m} (h1 : lapT o conf q w ≤ t) (h2 : t < q)
    (ho : o t = some (w, s)) :
    ∃ i, i < k ∧ Skip I conf o q ((nextP I (conf q))^[i] w) ∧
      ∀ j < i, ¬ Skip I conf o q ((nextP I (conf q))^[j] w) := by
  classical
  have hex : ∃ i, Skip I conf o q ((nextP I (conf q))^[i] w) := by
    obtain ⟨i, -, hi⟩ := orbit_skip hI hsh hq h1 h2 ho
    exact ⟨i, hi⟩
  obtain ⟨i, hik, hi⟩ := orbit_skip hI hsh hq h1 h2 ho
  refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hi) hik, Nat.find_spec hex,
    fun j hj => Nat.find_min hex hj⟩

/-- **A skip is paid before the partner's window.**  If `u` skips at `q`, its partner `v` entered the
twin `x` of `u`'s state during `u`'s last lap (return property), but before `v`'s own canonical
window starts, and `v` does not enter `x` inside that window: `v`'s last lap is *partial* — it avoids
a twin that `v` visited during its predecessor's last lap. -/
theorem skip_paid_before (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L)
    {u : Fin k} (hs : Skip I conf o q u) :
    ∃ x g, I.twin (conf q u) = some x ∧ I.owner x ≠ u ∧
      lapT o conf q u ≤ g ∧ g < lapT o conf q (I.owner x) ∧ o g = some (I.owner x, x) ∧
      winE o (lapT o conf q (I.owner x)) q (I.owner x) x = ∅ := by
  obtain ⟨x, hx, hne, hemp, hone⟩ := skip_cards hs
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by rw [hone]; exact Nat.one_pos)
  obtain ⟨he1, he2, he3⟩ := mem_winE.1 he
  obtain ⟨g, g1, g2, i, s, hos, hiu, hts⟩ :=
    hsh.retProp u (lapT o conf q u) q hq (lapT_conf q u).symm e he1 he2 _ he3
  rw [lapT_conf (o := o) (conf := conf) q u] at hts
  have hsx : s = x := by
    have := hI _ _ hts
    rw [hx] at this
    exact (Option.some.inj this).symm
  have hio : I.owner x = i := by rw [← hsx]; exact owner_mover hsh.1 (by omega) hos
  rw [← hio, hsx] at hos
  refine ⟨x, g, hx, hne, g1, ?_, hos, hemp⟩
  by_contra hge
  push Not at hge
  have : g ∈ winE o (lapT o conf q (I.owner x)) q (I.owner x) x := mem_winE.2 ⟨hge, g2, hos⟩
  rw [hemp] at this
  exact absurd this (Finset.notMem_empty _)

/-- **No skip means cover.**  If `u` does not skip at `q`, every entry of its partner into the twin
during `u`'s canonical window lies in the partner's canonical window. -/
theorem noSkip_cover (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {q : ℕ} (hq : q ≤ L) {u : Fin k} {x : Fin m} (hx : I.twin (conf q u) = some x)
    (hne : I.owner x ≠ u) (hns : ¬ Skip I conf o q u) :
    winE o (lapT o conf q u) q (I.owner x) x ⊆
      winE o (lapT o conf q (I.owner x)) q (I.owner x) x := by
  apply winE_sub
  have h1 := twin_count_le hI h hret hq hx hne (lapT o conf q u)
  have h2 : ¬ (winE o (lapT o conf q (I.owner x)) q (I.owner x) x).card <
      (winE o (lapT o conf q u) q u (conf q u)).card := fun hlt => hns ⟨x, hx, hne, hlt⟩
  omega

/-- **Every closed set with a lap contains a partial lap** (snapshot form of the lockstep, canonical
windows).  In a cheapest run, at every snapshot `q`, for every set `K` closed at `q` containing a token
that moves inside its canonical window, some `u ∈ K` skips: its partner `v ∈ K` entered `x = twin
(conf q u)` during `u`'s last lap, before its own last lap, which avoids `x`. -/
theorem snapshot_partial (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L)
    (K : Finset (Fin k)) (hcl : ∀ z ∈ K, ∀ x, I.twin (conf q z) = some x → I.owner x ∈ K)
    {w : Fin k} (hw : w ∈ K) {t : ℕ} {s : Fin m} (h1 : lapT o conf q w ≤ t) (h2 : t < q)
    (ho : o t = some (w, s)) :
    ∃ u ∈ K, Skip I conf o q u ∧ ∃ x g, I.twin (conf q u) = some x ∧ I.owner x ∈ K ∧
      lapT o conf q u ≤ g ∧ g < lapT o conf q (I.owner x) ∧ o g = some (I.owner x, x) ∧
      winE o (lapT o conf q (I.owner x)) q (I.owner x) x = ∅ := by
  obtain ⟨u, hu, x, hx, hne, -, hlt⟩ := snap_skip hI hsh hq K (fun u => lapT o conf q u)
    (fun u _ => lapT_conf q u) hcl hw h1 h2 ho
  have hs : Skip I conf o q u := ⟨x, hx, hne, hlt⟩
  obtain ⟨x', g, hx', -, g1, g2, g3, g4⟩ := skip_paid_before hI hsh hq hs
  rw [hx] at hx'
  obtain rfl := Option.some.inj hx'
  exact ⟨u, hu, hs, x, g, hx, hcl u hu x hx, g1, g2, g3, g4⟩


/-- A token without a lap in its canonical window does not move in it. -/
lemma still_of_zero (h : IsRun I conf o L) {q : ℕ} (hq : q ≤ L) {v : Fin k}
    (h0 : (winE o (lapT o conf q v) q v (conf q v)).card = 0) :
    ∀ t, lapT o conf q v ≤ t → t < q → ∀ s, o t ≠ some (v, s) := by
  intro t h1 h2 s hs
  have hemp := Finset.card_eq_zero.1 h0
  by_cases hsa : s = conf q v
  · have : t ∈ winE o (lapT o conf q v) q v (conf q v) := mem_winE.2 ⟨h1, h2, by rw [← hsa]; exact hs⟩
    rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
  · have e1 : conf (t + 1) v = s := conf_succ_mover h (by omega) hs
    obtain ⟨e, he1, he2, he3⟩ := exists_entry h (z := v) (x := conf q v)
      (show t + 1 ≤ q by omega) hq (by rw [e1]; exact hsa) rfl
    have : e ∈ winE o (lapT o conf q v) q v (conf q v) := mem_winE.2 ⟨by omega, he2, he3⟩
    rw [hemp] at this; exact absurd this (Finset.notMem_empty _)

/-- **Skips at still partners.**  If `u` has a lap in its canonical window and its partner has none
(e.g. it entered its current state for the first time), `u` skips.  So the snapshot condition is
automatically met on any orbit reaching a lap-free member; it binds only on closed sets all of whose
members sit on revisited states (in particular on partner CYCLES with laps everywhere). -/
theorem skip_of_still (h : IsRun I conf o L) {q : ℕ} (hq : q ≤ L) {u : Fin k} {x : Fin m}
    (hx : I.twin (conf q u) = some x) (hne : I.owner x ≠ u)
    (h1 : (winE o (lapT o conf q u) q u (conf q u)).card = 1)
    (h0 : (winE o (lapT o conf q (I.owner x)) q (I.owner x) (conf q (I.owner x))).card = 0) :
    Skip I conf o q u := by
  refine ⟨x, hx, hne, ?_⟩
  have hst := still_of_zero h hq h0
  have : winE o (lapT o conf q (I.owner x)) q (I.owner x) x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨g1, g2, g3⟩ := mem_winE.1 ht
    exact hst t g1 g2 x g3
  rw [this, h1]; simp

end Canon

/-! ### The charge of re-made choices, globally -/

section Charge

open Gain

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A token making a re-made choice at `p` owns `p` (it re-enters `p` inside the loop). -/
lemma remade_owner (h : IsRun I conf o L) {z : Fin k} {p : Fin m} {d' d : ℕ}
    (hR : Remade conf o z p d' d) (hdL : d ≤ L) : I.owner p = z := by
  obtain ⟨hdd, -, a, s, ⟨-, h2, h3⟩, ⟨h4, -, -⟩, -⟩ := hR
  have ha : conf (d' + 1) z = a := conf_succ_mover h (by omega) h2
  obtain ⟨r, -, hr2, hr3, -⟩ :=
    Gain.last_entry h (show d' + 1 ≤ d by omega) hdL (by rw [ha]; exact h3) h4
  exact owner_mover h (by omega) hr3

/-- A re-made choice is determined by the time of its second departure. -/
lemma remade_det {z₁ z₂ : Fin k} {p₁ p₂ : Fin m} {d₁' d₂' d : ℕ}
    (hR₁ : Remade conf o z₁ p₁ d₁' d) (hR₂ : Remade conf o z₂ p₂ d₂' d) :
    z₁ = z₂ ∧ p₁ = p₂ ∧ d₁' = d₂' := by
  obtain ⟨c1, hno₁, a₁, s₁, hD₁', ⟨e1, e2, -⟩, -⟩ := hR₁
  obtain ⟨c2, hno₂, a₂, s₂, hD₂', ⟨f1, f2, -⟩, -⟩ := hR₂
  rw [e2] at f2
  have hz : z₁ = z₂ := (Prod.mk.inj (Option.some.inj f2)).1
  subst hz
  have hp : p₁ = p₂ := by rw [← e1, f1]
  subst hp
  have h1 := dep_le_of_noDep hno₂ hD₁' c1
  have h2 := dep_le_of_noDep hno₁ hD₂' c2
  exact ⟨rfl, rfl, by omega⟩

/-- **The charge is injective in time, globally.**  If two re-made choices (any tokens, any states)
contain in their loops departures from the twins of their states at the same time `τ`, they are the
same re-made choice.  (The departing token and its state are read off `τ`; the twin determines the
state of the re-made choice, its owner the token; loops of one token at one state are disjoint.) -/
theorem charge_inj (hI : I.SymmTwin) (h : IsRun I conf o L) {z₁ z₂ : Fin k} {p₁ p₂ p₁' p₂' : Fin m}
    {d₁' d₁ d₂' d₂ τ : ℕ} {y₁ y₂ : Fin m} (hR₁ : Remade conf o z₁ p₁ d₁' d₁)
    (hR₂ : Remade conf o z₂ p₂ d₂' d₂) (hd₁ : d₁ ≤ L) (hd₂ : d₂ ≤ L)
    (ht₁ : I.twin p₁ = some p₁') (ht₂ : I.twin p₂ = some p₂')
    (hc₁ : d₁' ≤ τ ∧ τ < d₁) (hc₂ : d₂' ≤ τ ∧ τ < d₂)
    (hD₁ : Gain.Dep conf o (I.owner p₁') p₁' τ y₁) (hD₂ : Gain.Dep conf o (I.owner p₂') p₂' τ y₂) :
    z₁ = z₂ ∧ p₁ = p₂ ∧ d₁' = d₂' ∧ d₁ = d₂ := by
  obtain ⟨g1, g2, -⟩ := hD₁
  obtain ⟨g3, g4, -⟩ := hD₂
  rw [g2] at g4
  have hw : I.owner p₁' = I.owner p₂' := (Prod.mk.inj (Option.some.inj g4)).1
  have hp' : p₁' = p₂' := by rw [← g1, ← g3, hw]
  subst hp'
  have hp : p₁ = p₂ := by
    have e1 := hI _ _ ht₁
    have e2 := hI _ _ ht₂
    rw [e1] at e2
    exact Option.some.inj e2
  subst hp
  have hz : z₁ = z₂ := by rw [← remade_owner h hR₁ hd₁, remade_owner h hR₂ hd₂]
  subst hz
  have hd : d₁ = d₂ := by
    obtain ⟨-, hno₁, -, s₁, -, hS₁, -⟩ := hR₁
    obtain ⟨-, hno₂, -, s₂, -, hS₂, -⟩ := hR₂
    rcases Nat.lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · have := dep_le_of_noDep hno₂ hS₁ hlt; omega
    · exact heq
    · have := dep_le_of_noDep hno₁ hS₂ hgt; omega
  subst hd
  exact ⟨rfl, rfl, (remade_det hR₁ hR₂).2.2, rfl⟩

/-- **The charge walks back along the lock.**  Let `z` make a re-made choice at `p` (loop `[d', d)`)
charged to the departure `τ` of `w = owner p'` from `p' = twin p`.  If that departure is itself a
re-made choice of `w` (previous departure `τ'`), then `τ' < d' < τ` and the departure of `z` from `p`
charged by it is exactly `d'` — the departure that STARTS `z`'s re-made choice.  So charge chains run
backwards through the alternating departure sequence of a single lock and stop only at a first
departure or a repeat: `remade_gain` is self-referential, and charged repeats bound the number of
maximal re-made runs on a lock, not their length. -/
theorem charge_back (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k} {p p' : Fin m}
    {d' d τ τ' : ℕ} {y : Fin m} (hR : Remade conf o z p d' d) (hdL : d < L)
    (htw : I.twin p = some p') (hc : d' ≤ τ ∧ τ < d) (hD : Gain.Dep conf o (I.owner p') p' τ y)
    (hR' : Remade conf o (I.owner p') p' τ' τ) :
    τ' < d' ∧ d' < τ ∧ ∀ t, τ' ≤ t → t < τ → ∀ y', Gain.Dep conf o z p t y' → t = d' := by
  have h := hsh.1
  obtain ⟨p'', hp'', hne, τ₀, c1, c2, -, huniq⟩ := remade_charge hI hsh hR hdL
  rw [htw] at hp''
  obtain rfl := Option.some.inj hp''
  have hzp : I.owner p = z := remade_owner h hR hdL.le
  obtain ⟨hdd, -, a, s, hDa, -, -⟩ := hR
  -- `τ'` precedes the loop of `z`
  have hτ' : τ' < d' := by
    obtain ⟨hlt', -, b, c, hb, -, -⟩ := hR'
    by_contra hge
    push Not at hge
    have e1 := huniq τ' hge (by omega) b hb
    have e2 := huniq τ hc.1 hc.2 y hD
    omega
  have hdτ : d' < τ := by
    rcases Nat.lt_or_ge d' τ with hlt | hge
    · exact hlt
    · exfalso
      have heq : d' = τ := le_antisymm hc.1 hge
      have g1 := hDa.2.1
      have g2 := hD.2.1
      rw [heq, g2] at g1
      exact hne (Prod.mk.inj (Option.some.inj g1)).1
  refine ⟨hτ', hdτ, ?_⟩
  -- the charge of `w`'s re-made choice: unique departure of the owner of `twin p' = p`
  obtain ⟨q'', hq'', -, τ₁, -, -, -, huniq'⟩ := remade_charge hI hsh hR' (by omega)
  rw [hI _ _ htw] at hq''
  obtain rfl := Option.some.inj hq''
  rw [hzp] at huniq'
  intro t ht1 ht2 y' hdep
  rw [huniq' t ht1 ht2 y' hdep, huniq' d' (by omega) hdτ a hDa]

/-- **Every repeat opens a canonical skip.**  If `w` departs `p'` towards the same target `y` at
`τ' < τ` (a repeat), then at the snapshot `τ + 1` the move at `τ` lies in `w`'s canonical window, and
there is a canonical first skip along the partner orbit of `w`. -/
theorem repeat_skip (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w : Fin k} {p' : Fin m}
    {τ' τ : ℕ} (hrep : Repeat conf o w p' τ' τ) (hτL : τ < L) :
    lapT o conf (τ + 1) w ≤ τ ∧
      ∃ i, i < k ∧ Skip I conf o (τ + 1) ((nextP I (conf (τ + 1)))^[i] w) ∧
        ∀ j < i, ¬ Skip I conf o (τ + 1) ((nextP I (conf (τ + 1)))^[j] w) := by
  obtain ⟨hlt, -, a, ⟨-, h1, -⟩, ⟨-, h2, -⟩⟩ := hrep
  have ha : conf (τ' + 1) w = a := conf_succ_mover hsh.1 (by omega) h1
  have hT := lapT_le_entry hsh.1 hτL h2 (show τ' + 1 ≤ τ by omega) ha
  exact ⟨hT, first_skip hI hsh (by omega) hT (by omega) h2⟩

/-- **Classification of the charge, with skips.**  For every re-made choice of `z` at `p` (loop
`[d', d)`) in a cheapest run, `p` has a twin `p'` owned by `w ≠ z`, and the unique departure `τ` of `w`
from `p'` in the loop is (i) `w`'s first departure from `p'`, or (ii) a re-made choice of `w`, charged
back to `d'` (`charge_back`), or (iii) a repeat, and then the snapshot `τ + 1` carries a canonical
first skip on the partner orbit of `w`. -/
theorem charge_skip (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k} {p : Fin m}
    {d' d : ℕ} (hR : Remade conf o z p d' d) (hdL : d < L) :
    ∃ p', I.twin p = some p' ∧ I.owner p' ≠ z ∧
      ∃ τ, d' ≤ τ ∧ τ < d ∧ (∃ y, Gain.Dep conf o (I.owner p') p' τ y) ∧
        ((∀ t < τ, ∀ y, ¬ Gain.Dep conf o (I.owner p') p' t y) ∨
          (∃ τ' < d', Remade conf o (I.owner p') p' τ' τ ∧
            ∀ t, τ' ≤ t → t < τ → ∀ y', Gain.Dep conf o z p t y' → t = d') ∨
          (∃ τ' < d', Repeat conf o (I.owner p') p' τ' τ ∧
            ∃ i, i < k ∧ Skip I conf o (τ + 1) ((nextP I (conf (τ + 1)))^[i] (I.owner p')) ∧
              ∀ j < i, ¬ Skip I conf o (τ + 1) ((nextP I (conf (τ + 1)))^[j] (I.owner p')))) := by
  obtain ⟨p', hp', hw, τ, h1, h2, ⟨y, hy⟩, hcases⟩ := charge_cases hI hsh hR hdL
  refine ⟨p', hp', hw, τ, h1, h2, ⟨y, hy⟩, ?_⟩
  rcases hcases with hfirst | ⟨τ', hτ', hrm | hrp⟩
  · exact Or.inl hfirst
  · exact Or.inr (Or.inl ⟨τ', hτ', hrm, (charge_back hI hsh hR hdL hp' ⟨h1, h2⟩ hy hrm).2.2⟩)
  · exact Or.inr (Or.inr ⟨τ', hτ', hrp, (repeat_skip hI hsh hrp (by omega)).2⟩)

end Charge

/-! ### Closed pairs with full last laps -/

section Pair

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Closed pairs are deletable when their laps cover each other.**  At a snapshot `q` let `z` sit on
a state whose twin `x` is owned by `y`, and `y` on a state whose twin `x'` is owned by `z`.  Give both
windows `[T z, q)`, `[T y, q)` starting on their snapshot states.  If `y`'s window enters `x` at least
as often as `z`'s window enters `z`'s state, and symmetrically, neither token moves in its window.
In particular a "gear" whose last laps are full cycles through the coupled states (each passes the
twin of the other's anchor) cannot occur in a cheapest run at any phase: only *partial* laps survive
(`snapshot_partial`). -/
theorem pair_delete (hsh : IsShortest I conf o L) (hI : I.SymmTwin) {q : ℕ} (hq : q ≤ L)
    {z y : Fin k} {x x' : Fin m} (hx : I.twin (conf q z) = some x) (hy : I.owner x = y)
    (hx' : I.twin (conf q y) = some x') (hz : I.owner x' = z) (T : Fin k → ℕ)
    (hTz : conf (T z) z = conf q z) (hTy : conf (T y) y = conf q y)
    (hcz : (winE o (T z) q z (conf q z)).card ≤ (winE o (T y) q y x).card)
    (hcy : (winE o (T y) q y (conf q y)).card ≤ (winE o (T z) q z x').card) :
    (∀ t, T z ≤ t → t < q → ∀ s, o t ≠ some (z, s)) ∧
      (∀ t, T y ≤ t → t < q → ∀ s, o t ≠ some (y, s)) := by
  classical
  have hmem : ∀ u, u ∈ ({z, y} : Finset (Fin k)) ↔ u = z ∨ u = y := by
    intro u; simp
  have hdel := lap_count_delete hI hsh hq {z, y} T
    (fun u hu => by
      rcases (hmem u).1 hu with rfl | rfl
      · exact hTz
      · exact hTy)
    (fun u hu x₀ hx₀ => by
      rcases (hmem u).1 hu with rfl | rfl
      · rw [hx] at hx₀; obtain rfl := Option.some.inj hx₀; rw [hy]; exact (hmem _).2 (Or.inr rfl)
      · rw [hx'] at hx₀; obtain rfl := Option.some.inj hx₀; rw [hz]; exact (hmem _).2 (Or.inl rfl))
    (fun u hu x₀ hx₀ _ => by
      rcases (hmem u).1 hu with rfl | rfl
      · rw [hx] at hx₀; obtain rfl := Option.some.inj hx₀; rw [hy]; exact hcz
      · rw [hx'] at hx₀; obtain rfl := Option.some.inj hx₀; rw [hz]; exact hcy)
  exact ⟨hdel z ((hmem z).2 (Or.inl rfl)), hdel y ((hmem y).2 (Or.inr rfl))⟩

end Pair

end ZeroPlayer
end MX
