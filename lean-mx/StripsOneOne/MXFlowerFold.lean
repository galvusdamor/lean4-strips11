import StripsOneOne.MXPeriodic
import StripsOneOne.MXSep
import StripsOneOne.MXTop

/-!
# The alternating fold of a flower mutual top (HANDOFF.md §45 step 4, §46 (L2)+(L3))

We instantiate the periodic patterns of `MXPeriodic.lean` to the minimal core of §46.

**Setting** (`FlowerFold`).  Two flowers `X = tk false` and `Y = tk true` with hubs `x = hub false`
and `y = hub true`, and `twin x = some y`.  Every other token is a cycle token: its only arcs are
`s → nxt s` for a permutation `nxt` of the states.  The flowers are in successor form too.
* The `nxt`-cycle of `x` has length `len` and passes `x` once: `x → λ₁ → λ₂ → x`.
* `last` is the last state of `λ₁`, at distance `pos ≥ 1` from `x`; `λ₂` is nonempty.
* The arcs of the instance are the `nxt`-arcs, except that `last → nxt last` is replaced by
  `last → x` and `x → nxt last` (`edge_nxt`, `edge_last`, `edge_hub`, `edge_only`).

So `X`'s digraph is the flower with hub `x` and lobes `λ₁`, `λ₂`.  Twins are arbitrary otherwise
(symmetric, never inside one token); lobe states may be twinned to anything or untwinned.

**The fold** (`fold tw`).  Positions are `Pos m = Fin m ⊕ Bool`: `inl s` for every state (for a
hub, its first copy `x¹`) and `inr b` for the second copy `x²` of hub `b`.
* `nextP`: `x¹ → λ₁ → x² → λ₂ → x¹`; cycle tokens follow `nxt`.
* `lnext`: twin pairs are 2-cycles; the hub lock is the 4-cycle `x¹ → y^{σ1} → x² → y^{σ2} → x¹`
  with `σ = id` (`tw = false`) or `σ = swap` (`tw = true`).

**The marking at a cut** (`mark`).  Token places: the positions of the tokens (no hub copy is
marked).  Twin-pair lock places: a choice `lk` subject to the lock invariant and the next-entry
rule; `nextLk` is the canonical one (marked iff the lock is free and its next entry after `A` is
at the twin; if it is never entered again, by the order of the states).  Hub orbit: one token, on
the lock place of an arbitrary hub copy `h₀`.  `inv_mark`: this is a valid marking (`PMX.Inv`).

**The count vector** (`cnt`).  `cnt j` counts the moves on `[A, B)` that are transition `j` of the
fold.  Every move is exactly one transition (`exists_arc`, `arc_inj`), so `∑ cnt ≤ segMoves`.

**Results.**
* `fold_stateEq` (§46 (L2)).  Let both flowers be inside a lobe at `A`, on the same state at `A`
  and `B`, and let each start its two lobes equally often on `[A, B)`.  Then `cnt` satisfies
  condition (a) of `realizable` at the fold marking `M_A`, and `M_A + C·cnt` has configuration
  `conf B`.
* `flower_fold_shortcut` (§46 (L3)).  If moreover every transition occurs on `[A, B)` and `M_A` is
  live on the support of `cnt`, the run is not cheapest.  `flower_fold_shortcut_next`: the same
  with the canonical lock places `nextLk`.

**Proof idea.**
* Token places: flow conservation at each state (`nEnt_flow`).  A flower on the same state at `A`
  and `B` leaves each lobe state as often as it enters it, so along its fold cycle `#x² = #λ₁`
  and `#x¹ = #λ₂` (lobe starts, `cnt_copy`).  Balance makes all four counts equal.
* Twin locks: entries of a twin pair alternate in a cheapest run (`twin_between`), and each entry
  is preceded by an exit of the twin's owner, unless the lock token allows one entry
  (`twin_lock_le`, `exit_before_entry`).
* Hub orbit: hub stays of `X` and `Y` alternate (`nEnt_twin_le`) and both counts are even, so they
  are equal and `C·cnt` vanishes on the hub orbit (`cnt_hubs`).
* `pmx_round` gives `segMoves + |Pos m| ≤ ∑ cnt ≤ segMoves`, a contradiction.

**What remains open** is the liveness hypothesis at `A`.  By §46 (L1), liveness of the fold
marking depends only on the deviation vector `e = (e_X, e_Y)`, and with equal positions and
balanced counts `e(A) = e(B)`.  So the minimal core reduces to finding two such cuts whose common
deviation vector is live (the walk problem of §46).
-/

namespace MX

variable {k m : ℕ}

/-- A flower mutual top over cycle tokens, in successor form.  Flower `b` (`X` for `false`, `Y`
for `true`) has hub `hub b` on an `nxt`-cycle of length `len b` that passes the hub once; its
first lobe ends at `last b = nxt^[pos b] (hub b)`, its second lobe at the predecessor of the hub.
The arcs are the `nxt`-arcs, except `last b → hub b` and `hub b → nxt (last b)` instead of
`last b → nxt (last b)`; so every other token is a cycle token following `nxt`.  The hubs are
twinned to each other; the twin relation is symmetric and never inside one token. -/
structure FlowerFold (I : Inst k m) where
  /-- The two flowers: `tk false = X`, `tk true = Y`. -/
  tk : Bool → Fin k
  /-- Their hubs. -/
  hub : Bool → Fin m
  /-- The last state of the first lobe. -/
  last : Bool → Fin m
  /-- The successor permutation of the states. -/
  nxt : Equiv.Perm (Fin m)
  /-- The length of the hub's `nxt`-cycle. -/
  len : Bool → ℕ
  /-- The length of the first lobe. -/
  pos : Bool → ℕ
  tk_ne : tk false ≠ tk true
  own_hub : ∀ b, I.owner (hub b) = tk b
  own_nxt : ∀ s, I.owner (nxt s) = I.owner s
  per : ∀ b, nxt^[len b] (hub b) = hub b
  per_min : ∀ b j, 0 < j → j < len b → nxt^[j] (hub b) ≠ hub b
  last_eq : ∀ b, nxt^[pos b] (hub b) = last b
  pos_pos : ∀ b, 0 < pos b
  pos_lt : ∀ b, pos b + 1 < len b
  edge_nxt : ∀ s, (∀ b, s ≠ last b) → I.edge s (nxt s)
  edge_last : ∀ b, I.edge (last b) (hub b)
  edge_hub : ∀ b, I.edge (hub b) (nxt (last b))
  edge_only : ∀ s s', I.owner s' = I.owner s → I.edge s s' →
    ((∀ b, s ≠ last b) ∧ s' = nxt s) ∨ (∃ b, s = last b ∧ s' = hub b) ∨
      (∃ b, s = hub b ∧ s' = nxt (last b))
  twin_hub : I.twin (hub false) = some (hub true)
  symm : I.SymmTwin
  noself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s
  own_surj : ∀ z, ∃ s, I.owner s = z

/-- The twin partner of a state (itself if untwinned). -/
def Inst.lnS (I : Inst k m) (s : Fin m) : Fin m := (I.twin s).getD s

lemma Inst.lnS_of_twin {I : Inst k m} {s s' : Fin m} (h : I.twin s = some s') : I.lnS s = s' := by
  simp [Inst.lnS, h]

/-! ### Counting along a run -/

section Run

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma card_filter_Ico_succ (p : ℕ → Prop) [DecidablePred p] {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ico a (b + 1)).filter p).card =
      ((Finset.Ico a b).filter p).card + if p b then 1 else 0 := by
  rw [Nat.Ico_succ_right_eq_insert_Ico hab, Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

open Classical in
/-- The number of moves of `z` out of `s` at times in `[a, b)`. -/
noncomputable def nExit (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k)
    (s : Fin m) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun r => conf r z = s ∧ ∃ s', o r = some (z, s'))).card

/-- **Flow conservation**: entries plus presence at `A` equal exits plus presence at `B`. -/
lemma nEnt_flow (h : IsRun I conf o L) (z : Fin k) (s : Fin m) {A B : ℕ} (hAB : A ≤ B)
    (hBL : B ≤ L) :
    nEnt o z s A B + (if conf A z = s then 1 else 0) =
      nExit conf o z s A B + (if conf B z = s then 1 else 0) := by
  classical
  induction B, hAB using Nat.le_induction with
  | base => simp [nEnt, entSet, nExit]
  | succ B hAB ih =>
    have ih := ih (by omega)
    unfold nEnt entSet nExit at ih ⊢
    rw [card_filter_Ico_succ _ hAB, card_filter_Ico_succ _ hAB]
    have hs := h B (by omega)
    have step : (if o B = some (z, s) then 1 else 0) + (if conf B z = s then 1 else 0) =
        (if conf B z = s ∧ ∃ s', o B = some (z, s') then 1 else 0) +
          (if conf (B + 1) z = s then 1 else 0) := by
      cases hot : o B with
      | none =>
        rw [hot] at hs
        simp [hs]
      | some p =>
        obtain ⟨i, s''⟩ := p
        rw [hot] at hs
        by_cases hiz : i = z
        · subst hiz
          rw [hs.2, Function.update_self]
          by_cases h1 : s'' = s <;> by_cases h2 : conf B i = s <;> simp [h1, h2]
        · rw [hs.2, Function.update_of_ne (Ne.symm hiz)]
          have : ∀ s', ¬ (some (i, s'') = some (z, s')) := by
            intro s' he
            exact hiz (Prod.ext_iff.1 (Option.some_inj.1 he)).1
          by_cases h2 : conf B z = s <;> simp [h2, hiz]
    omega

/-- A token on `s` at time `a` and elsewhere at time `b` leaves `s` in between. -/
lemma exists_exit (h : IsRun I conf o L) {z : Fin k} {s : Fin m} {a b : ℕ} (hab : a ≤ b)
    (hbL : b ≤ L) (ha : conf a z = s) (hb : conf b z ≠ s) :
    ∃ r, a ≤ r ∧ r < b ∧ conf r z = s ∧ ∃ s', o r = some (z, s') := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd ha hb
  | succ b hab ih =>
    by_cases hc : conf b z = s
    · by_cases hm : ∃ s', o b = some (z, s')
      · exact ⟨b, hab, by omega, hc, hm⟩
      · push Not at hm
        rw [run_other h (by omega) hm] at hb
        exact absurd hc hb
    · obtain ⟨r, h1, h2, h3⟩ := ih (by omega) hc
      exact ⟨r, h1, by omega, h3⟩

lemma conf_entry (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {z : Fin k} {s : Fin m}
    (hot : o t = some (z, s)) : conf (t + 1) z = s := by
  have := h t ht
  rw [hot] at this
  rw [this.2, Function.update_self]

lemma conf_mutex (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {z z' : Fin k} {s s' : Fin m}
    (hot : o t = some (z', s')) (htw : I.twin s' = some s) (hzz : z ≠ z') : conf t z ≠ s := by
  have := h t ht
  rw [hot] at this
  intro hc
  exact this.1.2.2 z hzz (by rw [hc]; exact htw)

/-- If some element of `T` lies below every element of `S`, and between any two elements of `S`
lies an element of `T`, then `|S| ≤ |T|`. -/
lemma card_le_of_before (S T : Finset ℕ)
    (hbet : ∀ a ∈ S, ∀ a' ∈ S, a < a' → ∃ b ∈ T, a ≤ b ∧ b < a')
    (hfst : ∀ a ∈ S, ∃ b ∈ T, b < a) : S.card ≤ T.card := by
  rcases S.eq_empty_or_nonempty with hS | hne
  · simp [hS]
  obtain ⟨b₀, hb₀T, hb₀⟩ := hfst (S.min' hne) (S.min'_mem hne)
  have := card_le_of_between S (T.erase b₀) (fun a ha a' ha' hlt => by
    obtain ⟨b, hb, h1, h2⟩ := hbet a ha a' ha' hlt
    have : S.min' hne ≤ a := S.min'_le a ha
    exact ⟨b, Finset.mem_erase.2 ⟨by omega, hb⟩, h1, h2⟩)
  rw [Finset.card_erase_of_mem hb₀T] at this
  have := Finset.card_pos.2 ⟨b₀, hb₀T⟩
  omega

/-- **Twin locks alternate.**  In a cheapest run, with `s ~ s'` twins of `z ≠ z'`, the entries of
`z'` into `s'` on `[A, B)` are at most the exits of `z` from `s` plus `ε`, where `ε = 0` is allowed
if every such entry is preceded by an exit of `z` from `s` after `A`. -/
lemma twin_lock_le (hI : I.SymmTwin) (h : IsShortest I conf o L) {s s' : Fin m}
    (hss : I.twin s = some s') {z z' : Fin k} (hz : I.owner s = z) (hzz : z ≠ z') {A B : ℕ}
    (hBL : B ≤ L) (ε : ℕ)
    (hε : ε = 0 → ∀ a, A ≤ a → a < B → o a = some (z', s') →
      ∃ r, A ≤ r ∧ r < a ∧ conf r z = s ∧ ∃ s'', o r = some (z, s'')) :
    nEnt o z' s' A B ≤ ε + nExit conf o z s A B := by
  classical
  have hs's : I.twin s' = some s := hI _ _ hss
  have hbet : ∀ a ∈ entSet o z' s' A B, ∀ a' ∈ entSet o z' s' A B, a < a' →
      ∃ b ∈ (Finset.Ico A B).filter (fun r => conf r z = s ∧ ∃ s', o r = some (z, s')),
        a ≤ b ∧ b < a' := by
    intro a ha a' ha' hlt
    simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at ha ha'
    obtain ⟨t, h1, h2, hot⟩ := twin_between hI h hs's hz hzz hlt (by omega) ha.2 ha'.2
    have he := conf_entry h.1 (by omega) hot
    have hm := conf_mutex h.1 (by omega) ha'.2 hs's hzz
    obtain ⟨r, r1, r2, r3, r4⟩ := exists_exit h.1 (show t + 1 ≤ a' by omega) (by omega) he hm
    exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, r3, r4⟩, by omega,
      r2⟩
  unfold nEnt nExit
  by_cases hε0 : ε = 0
  · have := card_le_of_before _ _ hbet (fun a ha => by
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at ha
      obtain ⟨r, r1, r2, r3, r4⟩ := hε hε0 a ha.1.1 ha.1.2 ha.2
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r1, by omega⟩, r3, r4⟩, r2⟩)
    omega
  · have := card_le_of_between _ _ hbet
    omega

/-- **Exits before entries.**  Every entry of `z'` into `s'` after `A` is preceded by an exit of
`z` from `s` after `A`, if at `A` the lock is held (by either token) or every such entry is
preceded by an entry of `z` into `s` after `A`. -/
lemma exit_before_entry (hI : I.SymmTwin) (h : IsShortest I conf o L) {s s' : Fin m}
    (hss : I.twin s = some s') {z z' : Fin k} (hz : I.owner s = z) (hzz : z ≠ z') {A B : ℕ}
    (hBL : B ≤ L)
    (hcase : conf A z = s ∨ conf A z' = s' ∨ ∀ a, A ≤ a → a < B → o a = some (z', s') →
      ∃ t, A ≤ t ∧ t < a ∧ o t = some (z, s)) :
    ∀ a, A ≤ a → a < B → o a = some (z', s') →
      ∃ r, A ≤ r ∧ r < a ∧ conf r z = s ∧ ∃ s'', o r = some (z, s'') := by
  intro a hAa haB hoa
  have hs's : I.twin s' = some s := hI _ _ hss
  have hm := conf_mutex h.1 (by omega) hoa hs's hzz
  suffices H : ∃ t₀, A ≤ t₀ ∧ t₀ ≤ a ∧ conf t₀ z = s by
    obtain ⟨t₀, h1, h2, h3⟩ := H
    obtain ⟨r, r1, r2, r3⟩ := exists_exit h.1 h2 (by omega) h3 hm
    exact ⟨r, by omega, r2, r3⟩
  rcases hcase with h1 | h2 | h3
  · exact ⟨A, le_rfl, hAa, h1⟩
  · have hzR : conf (a + 1) z' = conf A z' := by rw [conf_entry h.1 (by omega) hoa, h2]
    obtain ⟨t, ht1, ht2, i, s₂, hot, htw⟩ :=
      return_lemma h (z := z') (T := A) (R := a + 1) (by omega) hzR hAa (by omega) hoa
    rw [h2] at htw
    have hs₂ : s₂ = s := by
      have := hI _ _ htw
      rw [hs's] at this
      exact (Option.some_inj.1 this).symm
    subst hs₂
    have hi : i = z := by
      have hmv := h.1 t (by omega)
      rw [hot] at hmv
      rw [← hmv.1.2.1, hz]
    subst hi
    have hta : t ≠ a := by
      intro he
      subst he
      rw [hoa] at hot
      exact hzz (Prod.ext_iff.1 (Option.some_inj.1 hot)).1.symm
    exact ⟨t + 1, by omega, by omega, conf_entry h.1 (by omega) hot⟩
  · obtain ⟨t, ht1, ht2, hot⟩ := h3 a hAa haB hoa
    exact ⟨t + 1, by omega, by omega, conf_entry h.1 (by omega) hot⟩

/-! ### The canonical lock choice: the next-entry rule -/

open Classical in
/-- The canonical lock places at time `A` (the *next-entry rule*): the lock place at `s` (whose
twin is `s' = lnS s`) is marked iff the lock is free at `A` and the next entry into the lock after
`A` is an entry into `s'`; if the lock is never entered after `A`, iff `s' < s`. -/
def nextLk (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L A : ℕ)
    (s : Fin m) : Prop :=
  conf A (I.owner s) ≠ s ∧ conf A (I.owner (I.lnS s)) ≠ I.lnS s ∧
    ((∃ t, A ≤ t ∧ t < L ∧ o t = some (I.owner (I.lnS s), I.lnS s) ∧
        ∀ t', A ≤ t' → t' < t → o t' ≠ some (I.owner s, s)) ∨
      ((∀ t, A ≤ t → t < L → o t ≠ some (I.owner s, s) ∧
        o t ≠ some (I.owner (I.lnS s), I.lnS s)) ∧ I.lnS s < s))

lemma nextLk_iff (hI : I.SymmTwin) {s s' : Fin m} (hss : I.twin s = some s')
    (hzz : I.owner s ≠ I.owner s') (A : ℕ) :
    nextLk I conf o L A s ↔
      conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ nextLk I conf o L A s' := by
  classical
  have h1 : I.lnS s = s' := Inst.lnS_of_twin hss
  have h2 : I.lnS s' = s := Inst.lnS_of_twin (hI _ _ hss)
  have hne : s ≠ s' := fun he => hzz (by rw [he])
  unfold nextLk
  rw [h1, h2]
  -- the two alternatives exclude each other and one of them holds
  set E := fun t => o t = some (I.owner s, s) with hE
  set E' := fun t => o t = some (I.owner s', s') with hE'
  have hEE : ∀ t, E t → E' t → False := by
    intro t he he'
    simp only [hE, hE'] at he he'
    rw [he] at he'
    exact hzz (Prod.ext_iff.1 (Option.some_inj.1 he')).1
  have key : ((∃ t, A ≤ t ∧ t < L ∧ E' t ∧ ∀ t', A ≤ t' → t' < t → ¬ E t') ∨
      ((∀ t, A ≤ t → t < L → ¬ E t ∧ ¬ E' t) ∧ s' < s)) ↔
      ¬ ((∃ t, A ≤ t ∧ t < L ∧ E t ∧ ∀ t', A ≤ t' → t' < t → ¬ E' t') ∨
        ((∀ t, A ≤ t → t < L → ¬ E' t ∧ ¬ E t) ∧ s < s')) := by
    constructor
    · rintro (⟨t₁, a1, a2, a3, a4⟩ | ⟨a1, a2⟩) (⟨t₂, b1, b2, b3, b4⟩ | ⟨b1, b2⟩)
      · rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
        · exact b4 t₁ a1 hlt a3
        · subst heq; exact hEE _ b3 a3
        · exact a4 t₂ b1 hgt b3
      · exact (b1 t₁ a1 a2).1 a3
      · exact (a1 t₂ b1 b2).1 b3
      · exact absurd (lt_trans a2 b2) (lt_irrefl _)
    · intro hn
      by_cases hnone : ∀ t, A ≤ t → t < L → ¬ E t ∧ ¬ E' t
      · right
        refine ⟨hnone, ?_⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd (Or.inr ⟨fun t h1 h2 => (hnone t h1 h2).symm, hlt⟩) hn
        · exact hgt
      · push Not at hnone
        have hex : ∃ t, A ≤ t ∧ t < L ∧ (E t ∨ E' t) := by
          obtain ⟨t, h1, h2, h3⟩ := hnone
          by_cases he : E t
          · exact ⟨t, h1, h2, Or.inl he⟩
          · exact ⟨t, h1, h2, Or.inr (h3 he)⟩
        obtain ⟨f1, f2, f3⟩ := Nat.find_spec hex
        have fmin : ∀ t, A ≤ t → t < Nat.find hex → ¬ E t ∧ ¬ E' t := by
          intro t h1 h2
          have := Nat.find_min hex h2
          push Not at this
          exact this h1 (by omega)
        rcases f3 with he | he'
        · exact absurd (Or.inl ⟨_, f1, f2, he, fun t h1 h2 => (fmin t h1 h2).2⟩) hn
        · exact Or.inl ⟨_, f1, f2, he', fun t h1 h2 => (fmin t h1 h2).1⟩
  simp only [hE, hE'] at key
  constructor
  · rintro ⟨a1, a2, a3⟩
    exact ⟨a1, a2, fun ⟨_, _, b3⟩ => key.1 a3 b3⟩
  · rintro ⟨a1, a2, a3⟩
    refine ⟨a1, a2, key.2 fun b => a3 ⟨a2, a1, b⟩⟩

lemma nextLk_next {s s' : Fin m} (hss : I.twin s = some s') {A B : ℕ} (hBL : B ≤ L)
    (hn : ¬ nextLk I conf o L A s) (h1 : conf A (I.owner s) ≠ s)
    (h2 : conf A (I.owner s') ≠ s') :
    ∀ a, A ≤ a → a < B → o a = some (I.owner s', s') →
      ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s) := by
  intro a ha1 ha2 hoa
  have hl : I.lnS s = s' := Inst.lnS_of_twin hss
  by_contra hcon
  push Not at hcon
  exact hn ⟨h1, by rw [hl]; exact h2, Or.inl ⟨a, ha1, by omega, by rw [hl]; exact hoa,
    fun t' h1 h2 => hcon t' h1 h2⟩⟩

end Run

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

/-! ### States and iterates -/

lemma tk_inj {b b' : Bool} (h : D.tk b = D.tk b') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd h D.tk_ne
  · exact absurd h.symm D.tk_ne
  · rfl

lemma own_iter (s : Fin m) (j : ℕ) : I.owner (D.nxt^[j] s) = I.owner s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', D.own_nxt, ih]

lemma own_last (b : Bool) : I.owner (D.last b) = D.tk b := by
  rw [← D.last_eq, own_iter, own_hub]

lemma hub_inj {b b' : Bool} (h : D.hub b = D.hub b') : b = b' :=
  D.tk_inj (by rw [← D.own_hub, h, D.own_hub])

lemma last_inj {b b' : Bool} (h : D.last b = D.last b') : b = b' :=
  D.tk_inj (by rw [← D.own_last, h, D.own_last])

lemma iter_inj (b : Bool) {i j : ℕ} (hi : i < D.len b) (hj : j < D.len b)
    (h : D.nxt^[i] (D.hub b) = D.nxt^[j] (D.hub b)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : D.nxt^[i] (D.nxt^[j - i] (D.hub b)) = D.nxt^[i] (D.hub b) := by
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, h]
    exact D.per_min b (j - i) (by omega) (by omega)
      ((Function.Injective.iterate D.nxt.injective i) this)
  · have : D.nxt^[j] (D.nxt^[i - j] (D.hub b)) = D.nxt^[j] (D.hub b) := by
      rw [← Function.iterate_add_apply, show j + (i - j) = i by omega, h]
    exact D.per_min b (i - j) (by omega) (by omega)
      ((Function.Injective.iterate D.nxt.injective j) this)

lemma hub_ne_last (b b' : Bool) : D.hub b ≠ D.last b' := by
  intro h
  have hb : b = b' := D.tk_inj (by rw [← D.own_hub, h, D.own_last])
  subst hb
  have := D.iter_inj b (i := 0) (j := D.pos b) (by have := D.pos_lt b; omega)
    (by have := D.pos_lt b; omega) (by rw [D.last_eq]; exact h)
  have := D.pos_pos b
  omega

lemma iter_ne_hub (b b' : Bool) {j : ℕ} (h0 : 0 < j) (hj : j < D.len b) :
    D.nxt^[j] (D.hub b) ≠ D.hub b' := by
  intro h
  have hb : b = b' := D.tk_inj (by rw [← D.own_hub b, ← D.own_hub b', ← h, own_iter])
  subst hb
  exact D.per_min b j h0 hj h

lemma iter_ne_last (b b' : Bool) {j : ℕ} (hj : j < D.len b) (hr : j ≠ D.pos b) :
    D.nxt^[j] (D.hub b) ≠ D.last b' := by
  intro h
  have hb : b = b' := D.tk_inj (by rw [← D.own_hub b, ← D.own_last b', ← h, own_iter])
  subst hb
  exact hr (D.iter_inj b hj (by have := D.pos_lt b; omega) (by rw [D.last_eq]; exact h))

lemma nxt_hub_ne_hub (b b' : Bool) : D.nxt (D.hub b) ≠ D.hub b' :=
  D.iter_ne_hub b b' (j := 1) (by omega) (by have := D.pos_lt b; omega)

lemma nxt_last_ne_hub (b b' : Bool) : D.nxt (D.last b) ≠ D.hub b' := by
  have := D.iter_ne_hub b b' (j := D.pos b + 1) (by omega) (D.pos_lt b)
  rwa [Function.iterate_succ_apply', D.last_eq] at this

lemma twin_hub' (b : Bool) : I.twin (D.hub b) = some (D.hub (!b)) := by
  cases b
  · exact D.twin_hub
  · exact D.symm _ _ D.twin_hub

lemma last_tf : D.last true ≠ D.last false := fun h => by cases D.last_inj h

lemma hub_tf : D.hub true ≠ D.hub false := fun h => by cases D.hub_inj h

/-! ### Positions -/

/-- Positions: `inl s` is the state `s` (for a hub, its first copy, before the first lobe);
`inr b` is the second copy of hub `b` (before the second lobe). -/
abbrev Pos (m : ℕ) := Fin m ⊕ Bool

/-- The state of a position. -/
def st : Pos m → Fin m := Sum.elim id D.hub

@[simp] lemma st_inl (s : Fin m) : D.st (.inl s) = s := rfl
@[simp] lemma st_inr (b : Bool) : D.st (.inr b) = D.hub b := rfl

/-- The alternating fold successor: `x¹ → λ₁ → x² → λ₂ → x¹`; cycle tokens follow `nxt`. -/
def nextF : Pos m → Pos m
  | .inl s => if s = D.last false then .inr false else if s = D.last true then .inr true
      else .inl (D.nxt s)
  | .inr b => .inl (D.nxt (D.last b))

lemma nextF_last (b : Bool) : D.nextF (.inl (D.last b)) = .inr b := by
  cases b
  · simp [nextF]
  · simp [nextF, D.last_tf]

lemma nextF_inl {s : Fin m} (hs : ∀ b, s ≠ D.last b) : D.nextF (.inl s) = .inl (D.nxt s) := by
  simp [nextF, hs false, hs true]

@[simp] lemma nextF_inr (b : Bool) : D.nextF (.inr b) = .inl (D.nxt (D.last b)) := rfl

lemma nextF_inj : Function.Injective D.nextF := by
  have key : ∀ s, (∃ b, s = D.last b) ∨ (∀ b, s ≠ D.last b) := by
    intro s
    by_cases h : ∃ b, s = D.last b
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  intro i j h
  rcases i with s | b <;> rcases j with s' | b'
  · rcases key s with ⟨b, rfl⟩ | hs <;> rcases key s' with ⟨b', rfl⟩ | hs'
    · rw [D.nextF_last, D.nextF_last] at h
      cases h; rfl
    · rw [D.nextF_last, D.nextF_inl hs'] at h; cases h
    · rw [D.nextF_inl hs, D.nextF_last] at h; cases h
    · rw [D.nextF_inl hs, D.nextF_inl hs'] at h
      rw [D.nxt.injective (Sum.inl.inj h)]
  · rw [nextF_inr] at h
    rcases key s with ⟨b, rfl⟩ | hs
    · rw [D.nextF_last] at h; cases h
    · rw [D.nextF_inl hs] at h
      exact absurd (D.nxt.injective (Sum.inl.inj h)) (hs b')
  · rw [nextF_inr] at h
    rcases key s' with ⟨b', rfl⟩ | hs'
    · rw [D.nextF_last] at h; cases h
    · rw [D.nextF_inl hs'] at h
      exact absurd (D.nxt.injective (Sum.inl.inj h)).symm (hs' b)
  · rw [nextF_inr, nextF_inr] at h
    rw [D.last_inj (D.nxt.injective (Sum.inl.inj h))]

/-- The fold successor as a permutation. -/
noncomputable def nextP : Equiv.Perm (Pos m) :=
  Equiv.ofBijective D.nextF (Finite.injective_iff_bijective.1 D.nextF_inj)

@[simp] lemma nextP_apply (i : Pos m) : D.nextP i = D.nextF i := rfl

lemma own_st_nextP (i : Pos m) : I.owner (D.st (D.nextP i)) = I.owner (D.st i) := by
  rcases i with s | b
  · by_cases hs : ∃ b, s = D.last b
    · obtain ⟨b, rfl⟩ := hs
      rw [nextP_apply, D.nextF_last, st_inr, st_inl, D.own_hub, D.own_last]
    · push Not at hs
      rw [nextP_apply, D.nextF_inl hs, st_inl, st_inl, D.own_nxt]
  · rw [nextP_apply, nextF_inr, st_inl, st_inr, D.own_nxt, D.own_last, D.own_hub]

lemma edge_st_nextP (i : Pos m) : I.edge (D.st i) (D.st (D.nextP i)) := by
  rcases i with s | b
  · by_cases hs : ∃ b, s = D.last b
    · obtain ⟨b, rfl⟩ := hs
      rw [nextP_apply, D.nextF_last]
      exact D.edge_last b
    · push Not at hs
      rw [nextP_apply, D.nextF_inl hs]
      exact D.edge_nxt s hs
  · exact D.edge_hub b

/-- Hub positions: the four hub copies. -/
def Hub (i : Pos m) : Prop := ∃ b, D.st i = D.hub b

lemma eq_inl_of_not_hub {i : Pos m} (h : ¬ D.Hub i) : i = .inl (D.st i) := by
  rcases i with s | b
  · rfl
  · exact absurd ⟨b, rfl⟩ h

lemma not_hub_inl {s : Fin m} : ¬ D.Hub (.inl s) ↔ ∀ b, s ≠ D.hub b := by
  simp [Hub]

/-- The hub copies: `cp b false = inl (hub b)` (first), `cp b true = inr b` (second). -/
def cp (b a : Bool) : Pos m := if a then .inr b else .inl (D.hub b)

@[simp] lemma st_cp (b a : Bool) : D.st (D.cp b a) = D.hub b := by
  cases a <;> rfl

lemma hub_cp (b a : Bool) : D.Hub (D.cp b a) := ⟨b, D.st_cp b a⟩

lemma cp_of_hub {i : Pos m} (h : D.Hub i) : ∃ b a, i = D.cp b a := by
  obtain ⟨b, hb⟩ := h
  rcases i with s | b'
  · exact ⟨b, false, by simp only [st_inl] at hb; simp [cp, hb]⟩
  · exact ⟨b', true, by simp [cp]⟩

lemma cp_inj {b a b' a' : Bool} (h : D.cp b a = D.cp b' a') : b = b' ∧ a = a' := by
  cases a <;> cases a' <;> simp only [cp, Bool.false_eq_true, ite_false, ite_true,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · exact ⟨D.hub_inj h, rfl⟩
  · exact ⟨h, rfl⟩


include D in
lemma lnS_lnS (s : Fin m) : I.lnS (I.lnS s) = s := by
  cases h : I.twin s with
  | none => simp [Inst.lnS, h]
  | some s' => rw [Inst.lnS_of_twin h, Inst.lnS_of_twin (D.symm _ _ h)]

lemma lnS_not_hub {s : Fin m} (hs : ∀ b, s ≠ D.hub b) (b : Bool) : I.lnS s ≠ D.hub b := by
  intro h
  cases ht : I.twin s with
  | none => simp [Inst.lnS, ht] at h; exact hs b h
  | some s' =>
    rw [Inst.lnS_of_twin ht] at h
    subst h
    have := D.symm _ _ ht
    rw [D.twin_hub'] at this
    exact hs (!b) (Option.some_inj.1 this).symm

/-- The lock successor: twin pairs are 2-cycles; the hub lock is the 4-cycle
`x¹ → y^{1+tw} → x² → y^{2-tw} → x¹` (`tw = false`: `σ = id`, `tw = true`: `σ = swap`). -/
def lnextF (tw : Bool) : Pos m → Pos m
  | .inl s => if s = D.hub false then D.cp true tw else if s = D.hub true then D.cp false (!tw)
      else .inl (I.lnS s)
  | .inr false => D.cp true (!tw)
  | .inr true => D.cp false tw

lemma lnextF_cp (tw b a : Bool) : D.lnextF tw (D.cp b a) = D.cp (!b) (a ^^ tw ^^ b) := by
  cases b <;> cases a <;> cases tw <;> simp [lnextF, cp, D.hub_tf]

lemma lnextF_inl {s : Fin m} (hs : ∀ b, s ≠ D.hub b) (tw : Bool) :
    D.lnextF tw (.inl s) = .inl (I.lnS s) := by
  simp [lnextF, hs false, hs true]

lemma lnextF_inj (tw : Bool) : Function.Injective (D.lnextF tw) := by
  intro i j h
  by_cases hi : D.Hub i <;> by_cases hj : D.Hub j
  · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hi
    obtain ⟨b', a', rfl⟩ := D.cp_of_hub hj
    rw [D.lnextF_cp, D.lnextF_cp] at h
    obtain ⟨h1, h2⟩ := D.cp_inj h
    cases b <;> cases b' <;> cases a <;> cases a' <;> cases tw <;> simp_all
  · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hi
    rw [D.eq_inl_of_not_hub hj] at h ⊢
    rw [D.lnextF_cp, D.lnextF_inl (D.not_hub_inl.1 (D.eq_inl_of_not_hub hj ▸ hj))] at h
    have := D.hub_cp (!b) (a ^^ tw ^^ b)
    rw [h] at this
    exact absurd this (D.not_hub_inl.2 (D.lnS_not_hub (D.not_hub_inl.1
      (D.eq_inl_of_not_hub hj ▸ hj))))
  · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hj
    rw [D.eq_inl_of_not_hub hi] at h ⊢
    rw [D.lnextF_cp, D.lnextF_inl (D.not_hub_inl.1 (D.eq_inl_of_not_hub hi ▸ hi))] at h
    have := D.hub_cp (!b) (a ^^ tw ^^ b)
    rw [← h] at this
    exact absurd this (D.not_hub_inl.2 (D.lnS_not_hub (D.not_hub_inl.1
      (D.eq_inl_of_not_hub hi ▸ hi))))
  · have hi' := D.not_hub_inl.1 (D.eq_inl_of_not_hub hi ▸ hi)
    have hj' := D.not_hub_inl.1 (D.eq_inl_of_not_hub hj ▸ hj)
    rw [D.eq_inl_of_not_hub hi, D.eq_inl_of_not_hub hj] at h ⊢
    rw [D.lnextF_inl hi', D.lnextF_inl hj'] at h
    have := congrArg I.lnS (Sum.inl.inj h)
    rw [D.lnS_lnS, D.lnS_lnS] at this
    rw [this]

/-- The lock successor as a permutation. -/
noncomputable def lnext (tw : Bool) : Equiv.Perm (Pos m) :=
  Equiv.ofBijective (D.lnextF tw) (Finite.injective_iff_bijective.1 (D.lnextF_inj tw))

@[simp] lemma lnext_apply (tw : Bool) (i : Pos m) : D.lnext tw i = D.lnextF tw i := rfl

lemma sameCycle_cp (tw b a : Bool) : (D.lnext tw).SameCycle (D.cp false false) (D.cp b a) := by
  have h1 : (D.lnext tw).SameCycle (D.cp false false) (D.cp true tw) := by
    have := (Equiv.Perm.sameCycle_apply_right (f := D.lnext tw)).2
      (Equiv.Perm.SameCycle.refl (D.lnext tw) (D.cp false false))
    simpa [D.lnextF_cp] using this
  have h2 : (D.lnext tw).SameCycle (D.cp false false) (D.cp false true) := by
    have := (Equiv.Perm.sameCycle_apply_right (f := D.lnext tw)).2 h1
    simpa [D.lnextF_cp] using this
  have h3 : (D.lnext tw).SameCycle (D.cp false false) (D.cp true (!tw)) := by
    have := (Equiv.Perm.sameCycle_apply_right (f := D.lnext tw)).2 h2
    simpa [D.lnextF_cp] using this
  cases b <;> cases a
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact h2
  · cases tw
    · exact h1
    · exact h3
  · cases tw
    · exact h3
    · exact h1

lemma not_hub_of_twin {s s' : Fin m} (hs : ∀ b, s ≠ D.hub b) (h : I.twin s = some s') :
    ∀ b, s' ≠ D.hub b := by
  have := D.lnS_not_hub hs; rwa [Inst.lnS_of_twin h] at this

lemma exists_inl_of_not_hub {i : Pos m} (h : ¬ D.Hub i) : ∃ s, i = .inl s ∧ ∀ b, s ≠ D.hub b :=
  ⟨D.st i, D.eq_inl_of_not_hub h, D.not_hub_inl.1 (D.eq_inl_of_not_hub h ▸ h)⟩

/-! ### The alternating fold as a periodic pattern -/

/-- **The alternating fold** of the flower mutual top, with hub-lock twist `tw`. -/
noncomputable def fold (tw : Bool) : PMX I (Pos m) where
  tok i := I.owner (D.st i)
  st := D.st
  owner_st _ := rfl
  nextP := D.nextP
  tok_nextP := D.own_st_nextP
  edge_nextP := D.edge_st_nextP
  lnext := D.lnext tw
  twin_lnext := by
    intro i j h
    by_cases hi : D.Hub i
    · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hi
      rw [lnext_apply, D.lnextF_cp, D.st_cp, D.st_cp, D.twin_hub']
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hi
      rw [lnext_apply, D.lnextF_inl hs, st_inl, st_inl]
      rw [st_inl] at h
      rw [h, Inst.lnS_of_twin h]
  lnext_fix := by
    intro i h
    by_cases hi : D.Hub i
    · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hi
      exact absurd (by rw [D.st_cp, D.twin_hub']; rfl) (h (.inl (D.hub (!b))))
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hi
      rw [lnext_apply, D.lnextF_inl hs]
      cases ht : I.twin s with
      | none => simp [Inst.lnS, ht]
      | some s' => exact absurd ht (h (.inl s'))
  twin_symm _ _ h := D.symm _ _ h
  lock_orbit := by
    intro i j h
    by_cases hi : D.Hub i
    · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hi
      rw [D.st_cp, D.twin_hub'] at h
      obtain ⟨b', a', rfl⟩ := D.cp_of_hub ⟨!b, (Option.some_inj.1 h).symm⟩
      exact (D.sameCycle_cp tw b a).symm.trans (D.sameCycle_cp tw b' a')
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hi
      rw [st_inl] at h
      have hj : ¬ D.Hub j := by
        rintro ⟨b, hb⟩
        exact D.not_hub_of_twin hs h b hb
      obtain ⟨s', rfl, -⟩ := D.exists_inl_of_not_hub hj
      rw [st_inl] at h
      have := (Equiv.Perm.sameCycle_apply_right (f := D.lnext tw)).2
        (Equiv.Perm.SameCycle.refl (D.lnext tw) (.inl s))
      rwa [lnext_apply, D.lnextF_inl hs, Inst.lnS_of_twin h] at this
  base _ := D.hub false
  base_free z hz := by
    obtain ⟨s, hs⟩ := D.own_surj z
    exact absurd hs (hz (.inl s))

@[simp] lemma fold_tok (tw : Bool) (i : Pos m) : (D.fold tw).tok i = I.owner (D.st i) := rfl
@[simp] lemma fold_st (tw : Bool) : (D.fold tw).st = D.st := rfl
@[simp] lemma fold_nextP (tw : Bool) : (D.fold tw).nextP = D.nextP := rfl
@[simp] lemma fold_lnext (tw : Bool) : (D.fold tw).lnext = D.lnext tw := rfl

lemma locked_hub (tw : Bool) {i : Pos m} (hi : D.Hub i) : (D.fold tw).Locked i := by
  obtain ⟨b, a, rfl⟩ := D.cp_of_hub hi
  exact ⟨.inl (D.hub (!b)), by simp [D.twin_hub']⟩

lemma hub_lnext_iff (tw : Bool) (i : Pos m) : D.Hub (D.lnext tw i) ↔ D.Hub i := by
  by_cases hi : D.Hub i
  · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hi
    rw [lnext_apply, D.lnextF_cp]
    exact ⟨fun _ => D.hub_cp b a, fun _ => D.hub_cp _ _⟩
  · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hi
    rw [lnext_apply, D.lnextF_inl hs]
    exact ⟨fun h => absurd h (D.not_hub_inl.2 (D.lnS_not_hub hs)), fun h => absurd h hi⟩

lemma sameCycle_hub {tw : Bool} {i j : Pos m} (h : (D.lnext tw).SameCycle i j) :
    D.Hub j ↔ D.Hub i := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, D.hub_lnext_iff, ih]

lemma sameCycle_nonhub {tw : Bool} {s : Fin m} (hs : ∀ b, s ≠ D.hub b) {j : Pos m}
    (h : (D.lnext tw).SameCycle (.inl s) j) : j = .inl s ∨ j = .inl (I.lnS s) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with h | h <;> rw [h, lnext_apply]
    · rw [D.lnextF_inl hs]; exact Or.inr rfl
    · rw [D.lnextF_inl (D.lnS_not_hub hs), D.lnS_lnS]; exact Or.inl rfl

open Classical in
lemma lcls_hub (tw : Bool) {j : Pos m} (hj : D.Hub j) :
    (D.fold tw).lcls j = Finset.univ.filter D.Hub := by
  ext i
  rw [PMX.mem_lcls, Finset.mem_filter]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨Finset.mem_univ _, (D.sameCycle_hub h).2 hj⟩
  · rintro ⟨-, hi⟩
    refine ⟨?_, D.locked_hub tw hi⟩
    obtain ⟨b, a, rfl⟩ := D.cp_of_hub hj
    obtain ⟨b', a', rfl⟩ := D.cp_of_hub hi
    exact (D.sameCycle_cp tw b a).symm.trans (D.sameCycle_cp tw b' a')

lemma lcls_nonhub (tw : Bool) {s s' : Fin m} (hs : ∀ b, s ≠ D.hub b) (h : I.twin s = some s') :
    (D.fold tw).lcls (.inl s) = {.inl s, .inl s'} := by
  ext i
  rw [PMX.mem_lcls, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, -⟩
    rcases D.sameCycle_nonhub hs hc with h' | h'
    · exact Or.inl h'
    · rw [Inst.lnS_of_twin h] at h'; exact Or.inr h'
  · rintro (rfl | rfl)
    · exact ⟨Equiv.Perm.SameCycle.refl _ _, ⟨.inl s', h⟩⟩
    · refine ⟨?_, ⟨.inl s, D.symm _ _ h⟩⟩
      have := (Equiv.Perm.sameCycle_apply_right (f := D.lnext tw)).2
        (Equiv.Perm.SameCycle.refl (D.lnext tw) (.inl s))
      rwa [lnext_apply, D.lnextF_inl hs, Inst.lnS_of_twin h] at this

/-! ### The fold marking of a configuration -/

open Classical in
/-- The fold marking of a configuration `c` in which `X`, `Y` are inside lobes.  Token places:
the positions of the tokens (no hub copy is marked).  Lock places of twin pairs: given by `lk`
(`lk s`: the lock of `s` is free and may next be entered at the twin of `s`).  Hub orbit: one
token, on the lock place of the hub copy `h₀`. -/
noncomputable def mark (tw : Bool) (c : Conf k m) (lk : Fin m → Prop) (h₀ : Pos m) :
    (D.fold tw).Pl → ℕ
  | .inl i => if ¬ D.Hub i ∧ c (I.owner (D.st i)) = D.st i then 1 else 0
  | .inr i => if D.Hub i.1 then (if i.1 = h₀ then 1 else 0) else (if lk (D.st i.1) then 1 else 0)

/-- **The fold marking is a valid marking** (`PMX.Inv`). -/
theorem inv_mark (tw : Bool) (c : Conf k m) (lk : Fin m → Prop) {h₀ : Pos m} (hh₀ : D.Hub h₀)
    (hown : ∀ z, I.owner (c z) = z) (hval : ∀ z z', z ≠ z' → I.twin (c z) ≠ some (c z'))
    (hhub : ∀ b, c (D.tk b) ≠ D.hub b)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ c (I.owner s) ≠ s ∧ c (I.owner s') ≠ s' ∧ ¬ lk s')) :
    (D.fold tw).Inv (D.mark tw c lk h₀) := by
  classical
  have hcz : ∀ z b, c z ≠ D.hub b := by
    intro z b h
    have : z = D.tk b := by rw [← hown z, h, D.own_hub]
    subst this
    exact hhub b h
  refine ⟨fun z _ => ?_, fun j hj => ?_⟩
  · rw [Finset.sum_eq_single_of_mem (.inl (c z)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hown z⟩)]
    · simp [mark, Hub, hown, hcz]
    · intro i hi hne
      have hi' : I.owner (D.st i) = z := (Finset.mem_filter.1 hi).2
      simp only [mark, hi', ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro hh he
      exact hne (by rw [D.eq_inl_of_not_hub hh, ← he])
  · by_cases hjh : D.Hub j
    · rw [D.lcls_hub tw hjh]
      have : ∀ i ∈ Finset.univ.filter D.Hub, D.mark tw c lk h₀ (.inl i) +
          (D.fold tw).lockM (D.mark tw c lk h₀) i = if i = h₀ then 1 else 0 := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [PMX.lockM_of _ (D.locked_hub tw hi.2)]
        simp [mark, hi.2]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [hh₀]
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hjh
      obtain ⟨j', hj'⟩ := hj
      set s' := D.st j' with hs'
      simp only [fold_st, st_inl] at hj'
      have hs2 := D.not_hub_of_twin hs hj'
      have hne : s ≠ s' := by
        intro he
        exact D.noself _ _ hj' (by rw [he])
      rw [D.lcls_nonhub tw hs hj', Finset.sum_pair (by simpa using hne),
        PMX.lockM_of _ ⟨.inl s', hj'⟩, PMX.lockM_of _ ⟨.inl s, D.symm _ _ hj'⟩]
      have e1 := hlk s s' hs hj'
      have e2 := hlk s' s hs2 (D.symm _ _ hj')
      have hv : ¬ (c (I.owner s) = s ∧ c (I.owner s') = s') := by
        rintro ⟨h1, h2⟩
        have hzz : I.owner s ≠ I.owner s' := fun he => D.noself _ _ hj' he.symm
        exact hval _ _ hzz (by rw [h1, h2]; exact hj')
      simp only [mark, D.not_hub_inl.2 hs, D.not_hub_inl.2 hs2, not_false_eq_true, true_and,
        st_inl]
      by_cases h1 : c (I.owner s) = s <;> by_cases h2 : c (I.owner s') = s' <;>
        by_cases l1 : lk s <;> by_cases l2 : lk s' <;> simp_all

/-- The configuration of a marking whose token places mark the positions of `c`. -/
lemma cfg_eq_of {tw : Bool} {M : (D.fold tw).Pl → ℕ} {c : Conf k m}
    (h1 : ∀ i, 1 ≤ M (.inl i) → D.st i = c (I.owner (D.st i)))
    (h2 : ∀ z, ∃ i, I.owner (D.st i) = z ∧ 1 ≤ M (.inl i)) : (D.fold tw).cfg M = c := by
  funext z
  unfold PMX.cfg
  split_ifs with h
  · obtain ⟨h3, h4⟩ := h.choose_spec
    have := h1 _ h4
    simp only [fold_tok] at h3
    simp only [fold_st]
    rw [this]
    exact congrArg c h3
  · exact absurd (h2 z) h

/-! ### The count vector of a stretch -/

/-- The count vector of the stretch `[A, B)`: `cnt j` is the number of moves that are
transition `j` of the fold, i.e. moves of `tok j` into `st j` from the state of the previous
position. -/
noncomputable def cnt (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (A B : ℕ)
    (j : Pos m) : ℕ :=
  ((Finset.Ico A B).filter (fun r => o r = some (I.owner (D.st j), D.st j) ∧
    conf r (I.owner (D.st j)) = D.st (D.nextP.symm j))).card

/-- An arc of the pattern determines its position. -/
lemma arc_inj {i i' : Pos m} (h1 : D.st i = D.st i')
    (h2 : D.st (D.nextP i) = D.st (D.nextP i')) : i = i' := by
  have key : ∀ b, D.st (D.nextP (.inl (D.hub b))) = D.nxt (D.hub b) := by
    intro b
    rw [nextP_apply, D.nextF_inl (fun b' => D.hub_ne_last b b'), st_inl]
  rcases i with s | b <;> rcases i' with s' | b'
  · rw [show s = s' from h1]
  · simp only [st_inl, st_inr] at h1
    subst h1
    rw [key, nextP_apply, nextF_inr, st_inl] at h2
    exact absurd (D.nxt.injective h2) (D.hub_ne_last b' b')
  · simp only [st_inl, st_inr] at h1
    subst h1
    rw [key, nextP_apply, nextF_inr, st_inl] at h2
    exact absurd (D.nxt.injective h2).symm (D.hub_ne_last b b)
  · simp only [st_inr] at h1
    rw [D.hub_inj h1]

/-- Every arc of a token is an arc of the pattern. -/
lemma exists_arc {s s' : Fin m} (ho : I.owner s' = I.owner s) (he : I.edge s s') :
    ∃ i, D.st i = s ∧ D.st (D.nextP i) = s' := by
  rcases D.edge_only s s' ho he with ⟨hs, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
  · exact ⟨.inl s, rfl, by rw [nextP_apply, D.nextF_inl hs]; rfl⟩
  · exact ⟨.inl (D.last b), rfl, by rw [nextP_apply, D.nextF_last]; rfl⟩
  · exact ⟨.inr b, rfl, rfl⟩

lemma eq_inl_of_st {j : Pos m} {s : Fin m} (hs : ∀ b, s ≠ D.hub b) (h : D.st j = s) :
    j = .inl s := by
  rcases j with s' | b
  · rw [show s' = s from h]
  · exact absurd h.symm (hs b)

lemma eq_of_st_hub {j : Pos m} {b : Bool} (h : D.st j = D.hub b) :
    j = .inl (D.hub b) ∨ j = .inr b := by
  rcases j with s | b'
  · exact Or.inl (by rw [show s = D.hub b from h])
  · exact Or.inr (by rw [D.hub_inj h])

section Count

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Every move of a run is a transition of the pattern. -/
lemma move_pos (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {r : ℕ}
    (hr : r < L) {z : Fin k} {s : Fin m} (hot : o r = some (z, s)) :
    ∃ i, D.st i = conf r z ∧ D.st (D.nextP i) = s := by
  have hm := h r hr
  rw [hot] at hm
  exact D.exists_arc (by rw [hm.1.2.1, hown r hr.le z]) hm.1.1

/-- At a non-hub state, the transition counts all entries. -/
lemma cnt_inl (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A B : ℕ}
    (hBL : B ≤ L) {s : Fin m} (hs : ∀ b, s ≠ D.hub b) :
    D.cnt conf o A B (.inl s) = nEnt o (I.owner s) s A B := by
  unfold cnt nEnt entSet
  congr 1
  apply Finset.filter_congr
  intro r hr
  rw [Finset.mem_Ico] at hr
  simp only [st_inl]
  refine ⟨And.left, fun hot => ⟨hot, ?_⟩⟩
  obtain ⟨i, h1, h2⟩ := D.move_pos h hown (by omega) hot
  have : D.nextP.symm (.inl s) = i := by
    rw [← D.eq_inl_of_st hs h2, Equiv.symm_apply_apply]
  rw [this, h1]

/-- Leaving a non-hub state is the next transition. -/
lemma cnt_next (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A B : ℕ}
    (hBL : B ≤ L) {s : Fin m} (hs : ∀ b, s ≠ D.hub b) :
    D.cnt conf o A B (D.nextP (.inl s)) = nExit conf o (I.owner s) s A B := by
  classical
  unfold cnt nExit
  congr 1
  apply Finset.filter_congr
  intro r hr
  rw [Finset.mem_Ico] at hr
  rw [Equiv.symm_apply_apply, st_inl, D.own_st_nextP, st_inl]
  constructor
  · rintro ⟨hot, hc⟩
    exact ⟨hc, _, hot⟩
  · rintro ⟨hc, s'', hot⟩
    obtain ⟨i, h1, h2⟩ := D.move_pos h hown (by omega) hot
    have : i = .inl s := D.eq_inl_of_st hs (h1.trans hc)
    subst this
    exact ⟨by rw [h2]; exact hot, hc⟩

/-- Entries into a hub split over its two copies. -/
lemma nEnt_hub (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A B : ℕ}
    (hBL : B ≤ L) (b : Bool) :
    nEnt o (D.tk b) (D.hub b) A B =
      D.cnt conf o A B (.inl (D.hub b)) + D.cnt conf o A B (.inr b) := by
  classical
  unfold nEnt entSet cnt
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    apply Finset.filter_congr
    intro r hr
    rw [Finset.mem_Ico] at hr
    simp only [st_inl, st_inr, D.own_hub]
    constructor
    · intro hot
      obtain ⟨i, h1, h2⟩ := D.move_pos h hown (by omega) hot
      rcases D.eq_of_st_hub h2 with h3 | h3
      · exact Or.inl ⟨hot, by rw [← h3, Equiv.symm_apply_apply, h1]⟩
      · exact Or.inr ⟨hot, by rw [← h3, Equiv.symm_apply_apply, h1]⟩
    · rintro (⟨hot, -⟩ | ⟨hot, -⟩) <;> exact hot
  · rw [Finset.disjoint_filter]
    rintro r - ⟨-, h1⟩ ⟨-, h2⟩
    simp only [st_inl, st_inr, D.own_hub] at h1 h2
    have := D.arc_inj (h1.symm.trans h2) (by simp only [Equiv.apply_symm_apply, st_inl, st_inr])
    have := congrArg D.nextP this
    simp only [Equiv.apply_symm_apply] at this
    cases this

/-- Distinct transitions count distinct moves. -/
lemma sum_cnt_le (A B : ℕ) : ∑ j, D.cnt conf o A B j ≤ segMoves o A B := by
  classical
  unfold cnt segMoves
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hr ⊢
    obtain ⟨j, hr1, hot, -⟩ := hr
    exact ⟨hr1, by rw [hot]; simp⟩
  · intro j _ j' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    rintro r - ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [h1] at h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some_inj.1 h3)
    rw [e1] at h2
    apply hne
    have := D.arc_inj (h2.symm.trans h4) (by simp only [Equiv.apply_symm_apply]; exact e2)
    simpa using congrArg D.nextP this

/-- A non-hub position of a token on the same state at `A` and `B` is entered as often as it is
left. -/
lemma cnt_balanced (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {A B : ℕ} (hAB : A ≤ B) (hBL : B ≤ L) {s : Fin m} (hs : ∀ b, s ≠ D.hub b)
    (hsame : conf A (I.owner s) = conf B (I.owner s)) :
    D.cnt conf o A B (D.nextP (.inl s)) = D.cnt conf o A B (.inl s) := by
  have := nEnt_flow h (I.owner s) s hAB hBL
  rw [hsame] at this
  rw [D.cnt_inl h hown hBL hs, D.cnt_next h hown hBL hs]
  omega

end Count

/-! ### The fold cycle of a flower -/

lemma nextP_iter_hub (b : Bool) {j : ℕ} (hj : j ≤ D.pos b) :
    D.nextP^[j] (.inl (D.hub b)) = .inl (D.nxt^[j] (D.hub b)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), nextP_apply,
      D.nextF_inl (fun b' => D.iter_ne_last b b' (by have := D.pos_lt b; omega) (by omega)),
      Function.iterate_succ_apply']

lemma nextP_iter_mid (b : Bool) : D.nextP^[D.pos b + 1] (.inl (D.hub b)) = .inr b := by
  rw [Function.iterate_succ_apply', D.nextP_iter_hub b le_rfl, D.last_eq, nextP_apply,
    D.nextF_last]

lemma nextP_iter_snd (b : Bool) {j : ℕ} (h1 : 1 ≤ j) (hj : D.pos b + j ≤ D.len b) :
    D.nextP^[j] (.inr b) = .inl (D.nxt^[D.pos b + j] (D.hub b)) := by
  induction j, h1 using Nat.le_induction with
  | base =>
    rw [Function.iterate_one, nextP_apply, nextF_inr, Function.iterate_succ_apply', D.last_eq]
  | succ j h1 ih =>
    rw [Function.iterate_succ_apply', ih (by omega), nextP_apply,
      D.nextF_inl (fun b' => D.iter_ne_last b b' (by omega) (by omega)),
      show D.pos b + (j + 1) = D.pos b + j + 1 by omega, Function.iterate_succ_apply']

lemma chain (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) (h : ∀ j, a ≤ j → j < b → f (j + 1) = f j) :
    f b = f a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih => rw [h b hab (by omega), ih (fun j h1 h2 => h j h1 (by omega))]

section Count

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Lobe flow.**  If a flower is on the same state at `A` and `B`, each hub copy is entered
as often as the lobe before it is started: `#x² = #λ₁` and `#x¹ = #λ₂`. -/
lemma cnt_copy (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {A B : ℕ} (hAB : A ≤ B) (hBL : B ≤ L) (b : Bool)
    (hsame : conf A (D.tk b) = conf B (D.tk b)) :
    D.cnt conf o A B (.inr b) = D.cnt conf o A B (.inl (D.nxt (D.hub b))) ∧
    D.cnt conf o A B (.inl (D.hub b)) = D.cnt conf o A B (.inl (D.nxt (D.last b))) := by
  have hbal : ∀ j, 0 < j → j < D.len b →
      D.cnt conf o A B (D.nextP (.inl (D.nxt^[j] (D.hub b)))) =
        D.cnt conf o A B (.inl (D.nxt^[j] (D.hub b))) := by
    intro j h0 hj
    apply D.cnt_balanced h hown hAB hBL (fun b' => D.iter_ne_hub b b' h0 hj)
    rw [D.own_iter, D.own_hub]
    exact hsame
  have hp := D.pos_pos b
  have hl := D.pos_lt b
  constructor
  · have := chain (fun j => D.cnt conf o A B (D.nextP^[j] (.inl (D.hub b)))) (a := 1)
      (b := D.pos b + 1) (by omega) (fun j h1 h2 => by
        rw [Function.iterate_succ_apply', D.nextP_iter_hub b (by omega)]
        exact hbal j (by omega) (by omega))
    rwa [D.nextP_iter_mid, Function.iterate_one, nextP_apply,
      D.nextF_inl (fun b' => D.hub_ne_last b b')] at this
  · have := chain (fun j => D.cnt conf o A B (D.nextP^[j] (.inr b))) (a := 1)
      (b := D.len b - D.pos b) (by omega) (fun j h1 h2 => by
        rw [Function.iterate_succ_apply', D.nextP_iter_snd b h1 (by omega)]
        exact hbal _ (by omega) (by omega))
    rwa [D.nextP_iter_snd b (by omega) (by omega),
      show D.pos b + (D.len b - D.pos b) = D.len b by omega, D.per, Function.iterate_one,
      nextP_apply, nextF_inr] at this

/-- **Hub balance.**  With equal positions at `A` and `B` and balanced lobe counts, all hub copies
and all lobe heads of both flowers are entered equally often (hub stays of `X` and `Y`
alternate, and each flower's hub stays are even in number). -/
lemma cnt_hubs (h : IsShortest I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {A B : ℕ} (hAB : A ≤ B) (hBL : B ≤ L) (hsame : ∀ b, conf A (D.tk b) = conf B (D.tk b))
    (hbal : ∀ b, nEnt o (D.tk b) (D.nxt (D.hub b)) A B = nEnt o (D.tk b) (D.nxt (D.last b)) A B) :
    ∃ c, ∀ b, D.cnt conf o A B (.inl (D.hub b)) = c ∧ D.cnt conf o A B (.inr b) = c ∧
      D.cnt conf o A B (.inl (D.nxt (D.hub b))) = c ∧
      D.cnt conf o A B (.inl (D.nxt (D.last b))) = c := by
  have hb2 : ∀ b, D.cnt conf o A B (.inl (D.hub b)) = D.cnt conf o A B (.inl (D.nxt (D.hub b))) ∧
      D.cnt conf o A B (.inr b) = D.cnt conf o A B (.inl (D.nxt (D.hub b))) ∧
      D.cnt conf o A B (.inl (D.nxt (D.last b))) = D.cnt conf o A B (.inl (D.nxt (D.hub b))) ∧
      nEnt o (D.tk b) (D.hub b) A B = 2 * D.cnt conf o A B (.inl (D.nxt (D.hub b))) := by
    intro b
    obtain ⟨c1, c2⟩ := D.cnt_copy h.1 hown hAB hBL b (hsame b)
    have e := hbal b
    have e1 := D.cnt_inl h.1 hown (A := A) hBL (D.nxt_hub_ne_hub b)
    rw [D.own_nxt, D.own_hub] at e1
    have e3 := D.cnt_inl h.1 hown (A := A) hBL (D.nxt_last_ne_hub b)
    rw [D.own_nxt, D.own_last] at e3
    have e2 := D.nEnt_hub h.1 hown (A := A) hBL b
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hle1 := nEnt_twin_le D.symm h D.twin_hub (D.own_hub true) D.tk_ne.symm A B hBL
  have hle2 := nEnt_twin_le D.symm h (D.symm _ _ D.twin_hub) (D.own_hub false) D.tk_ne A B hBL
  obtain ⟨a1, a2, a3, a4⟩ := hb2 false
  obtain ⟨b1, b2, b3, b4⟩ := hb2 true
  refine ⟨D.cnt conf o A B (.inl (D.nxt (D.hub false))), fun b => ?_⟩
  cases b <;> refine ⟨by omega, by omega, by omega, by omega⟩

end Count

/-! ### The state equation and the shortcut -/

lemma nextP_cp (b a : Bool) :
    D.nextP (D.cp b a) = .inl (D.nxt (if a then D.last b else D.hub b)) := by
  cases a
  · simp only [cp, Bool.false_eq_true, ite_false, nextP_apply]
    exact D.nextF_inl (fun b' => D.hub_ne_last b b')
  · rfl

lemma not_hub_conf {c : Conf k m} (hown : ∀ z, I.owner (c z) = z)
    (hhub : ∀ b, c (D.tk b) ≠ D.hub b) (z : Fin k) (b : Bool) : c z ≠ D.hub b := by
  intro h
  have : z = D.tk b := by rw [← hown z, h, D.own_hub]
  subst this
  exact hhub b h

lemma cfg_mark (tw : Bool) {c : Conf k m} (lk : Fin m → Prop) (h₀ : Pos m)
    (hown : ∀ z, I.owner (c z) = z) (hhub : ∀ b, c (D.tk b) ≠ D.hub b) :
    (D.fold tw).cfg (D.mark tw c lk h₀) = c := by
  classical
  apply D.cfg_eq_of
  · intro i hi
    simp only [mark] at hi
    split_ifs at hi with h1
    · exact h1.2.symm
    · omega
  · intro z
    refine ⟨.inl (c z), hown z, ?_⟩
    simp [mark, Hub, hown, D.not_hub_conf hown hhub]

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The state equation of the fold** (HANDOFF §46 (L2)).  Let both flowers be inside a lobe at
`A`, on the same state at `A` and `B`, with balanced lobe counts on `[A, B)`.  Then the count
vector `cnt` of `[A, B)` satisfies condition (a) of `realizable` at the fold marking of `A`, and
the marking `M_A + C·cnt` is the fold marking of `B` on token places, so its configuration is
`conf B`. -/
theorem fold_stateEq (tw : Bool) (h : IsShortest I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {A B : ℕ} (hAB : A ≤ B) (hBL : B ≤ L)
    (hsame : ∀ b, conf A (D.tk b) = conf B (D.tk b))
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b)
    (hbal : ∀ b, nEnt o (D.tk b) (D.nxt (D.hub b)) A B = nEnt o (D.tk b) (D.nxt (D.last b)) A B)
    (lk : Fin m → Prop)
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < B → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    (h₀ : Pos m) :
    (∀ p, D.cnt conf o A B ((D.fold tw).net.outT p) ≤
      D.mark tw (conf A) lk h₀ p + D.cnt conf o A B ((D.fold tw).net.inT p)) ∧
    (D.fold tw).cfg (fun p => D.mark tw (conf A) lk h₀ p +
      D.cnt conf o A B ((D.fold tw).net.inT p) - D.cnt conf o A B ((D.fold tw).net.outT p)) =
      conf B := by
  classical
  obtain ⟨c, hc⟩ := D.cnt_hubs h hown hAB hBL hsame hbal
  have hlobeB : ∀ b, conf B (D.tk b) ≠ D.hub b := fun b => by rw [← hsame]; exact hlobe b
  -- token places: flow conservation, and lobe flow at the hub copies
  have htok : ∀ i, D.mark tw (conf A) lk h₀ (.inl i) + D.cnt conf o A B i =
      D.cnt conf o A B (D.nextP i) +
        (if ¬ D.Hub i ∧ conf B (I.owner (D.st i)) = D.st i then 1 else 0) := by
    intro i
    by_cases hi : D.Hub i
    · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hi
      obtain ⟨c1, c2, c3, c4⟩ := hc b
      have e1 : D.mark tw (conf A) lk h₀ (.inl (D.cp b a)) = 0 := by simp [mark, D.hub_cp b a]
      rw [e1, D.nextP_cp]
      simp only [D.hub_cp b a, not_true_eq_false, false_and, ite_false, add_zero, zero_add]
      cases a
      · simp only [cp, Bool.false_eq_true, ite_false]; rw [c1, c3]
      · simp only [cp, ite_true]; rw [c2, c4]
    · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hi
      have := nEnt_flow h.1 (I.owner s) s hAB hBL
      rw [← D.cnt_inl h.1 hown hBL hs, ← D.cnt_next h.1 hown hBL hs] at this
      have e1 : D.mark tw (conf A) lk h₀ (.inl (.inl s)) =
          if conf A (I.owner s) = s then 1 else 0 := by
        simp [mark, hi]
      rw [e1]
      simp only [hi, not_false_eq_true, true_and, st_inl]
      omega
  refine ⟨fun p => ?_, ?_⟩
  · rcases p with i | ⟨i, hi⟩
    · show D.cnt conf o A B (D.nextP i) ≤ D.mark tw (conf A) lk h₀ (.inl i) + D.cnt conf o A B i
      have := htok i
      omega
    · show D.cnt conf o A B (D.lnext tw i) ≤
        D.mark tw (conf A) lk h₀ (.inr ⟨i, hi⟩) + D.cnt conf o A B (D.nextP i)
      by_cases hh : D.Hub i
      · obtain ⟨b, a, rfl⟩ := D.cp_of_hub hh
        rw [lnext_apply, D.lnextF_cp, D.nextP_cp]
        have hl : D.cnt conf o A B (D.cp (!b) (a ^^ tw ^^ b)) = c := by
          obtain ⟨c1, c2, -, -⟩ := hc (!b)
          cases (a ^^ tw ^^ b) <;> simpa [cp]
        have hn : D.cnt conf o A B (.inl (D.nxt (if a then D.last b else D.hub b))) = c := by
          obtain ⟨-, -, c3, c4⟩ := hc b
          cases a <;> simpa
        omega
      · obtain ⟨s, rfl, hs⟩ := D.exists_inl_of_not_hub hh
        obtain ⟨s', hj'⟩ : ∃ s', I.twin s = some s' := by
          obtain ⟨j', hj'⟩ := hi
          exact ⟨_, hj'⟩
        have hzz : I.owner s ≠ I.owner s' := fun he => D.noself _ _ hj' he.symm
        have e1 : D.mark tw (conf A) lk h₀ (.inr ⟨.inl s, hi⟩) = if lk s then 1 else 0 := by
          by_cases hl : lk s <;> simp [mark, hh, hl]
        rw [e1, lnext_apply, D.lnextF_inl hs, Inst.lnS_of_twin hj',
          D.cnt_inl h.1 hown hBL (D.not_hub_of_twin hs hj'), D.cnt_next h.1 hown hBL hs]
        apply twin_lock_le D.symm h hj' rfl hzz hBL
        intro hε
        have hlk0 : ¬ lk s := by
          intro hl; simp [hl] at hε
        apply exit_before_entry D.symm h hj' rfl hzz hBL
        by_cases h1 : conf A (I.owner s) = s
        · exact Or.inl h1
        · by_cases h2 : conf A (I.owner s') = s'
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hnext s s' hs hj' hlk0 h1 h2))
  · apply D.cfg_eq_of
    · intro i hi
      have := htok i
      show D.st i = conf B (I.owner (D.st i))
      change 1 ≤ D.mark tw (conf A) lk h₀ (.inl i) + D.cnt conf o A B i -
        D.cnt conf o A B (D.nextP i) at hi
      split_ifs at this with h1
      · exact h1.2.symm
      · omega
    · intro z
      refine ⟨.inl (conf B z), hown B hBL z, ?_⟩
      have := htok (.inl (conf B z))
      change 1 ≤ D.mark tw (conf A) lk h₀ (.inl (.inl (conf B z))) +
        D.cnt conf o A B (.inl (conf B z)) - D.cnt conf o A B (D.nextP (.inl (conf B z)))
      have hnh : ¬ D.Hub (.inl (conf B z)) :=
        D.not_hub_inl.2 (D.not_hub_conf (hown B hBL) hlobeB z)
      simp only [hnh, not_false_eq_true, st_inl, hown B hBL z, and_self, ite_true] at this
      omega

/-- **Fold shortcut** (HANDOFF §46 (L2)+(L3)).  In a cheapest run, let `A ≤ B` be cuts such that
(1) both flowers are inside a lobe and on the same state at `A` and `B`, (2) each flower starts
its two lobes equally often on `[A, B)`, (3) every transition of the fold occurs on `[A, B)`, and
(4) the fold marking at `A` is live on the support of the count vector.  Then `False`.

The fold marking at `A` is `mark tw (conf A) lk h₀`: the hub-orbit token sits on the lock place of
the hub copy `h₀` (any choice), and the twin-pair lock places are given by `lk`, subject to the
invariant `hlk` and the next-entry rule `hnext`: if the lock of `s` is free at `A` and its lock
place at `s` is empty, every entry into the twin `s'` on `[A, B)` is preceded by an entry into `s`
(`nextLk` is a canonical choice). -/
theorem flower_fold_shortcut (tw : Bool) (h : IsShortest I conf o L)
    (h0 : ∀ z, I.owner (conf 0 z) = z) {A B : ℕ} (hAB : A ≤ B) (hBL : B ≤ L)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (hsame : ∀ b, conf A (D.tk b) = conf B (D.tk b))
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b)
    (hbal : ∀ b, nEnt o (D.tk b) (D.nxt (D.hub b)) A B = nEnt o (D.tk b) (D.nxt (D.last b)) A B)
    (lk : Fin m → Prop)
    (hlk : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' →
      (lk s ↔ conf A (I.owner s) ≠ s ∧ conf A (I.owner s') ≠ s' ∧ ¬ lk s'))
    (hnext : ∀ s s', (∀ b, s ≠ D.hub b) → I.twin s = some s' → ¬ lk s →
      conf A (I.owner s) ≠ s → conf A (I.owner s') ≠ s' →
      ∀ a, A ≤ a → a < B → o a = some (I.owner s', s') →
        ∃ t, A ≤ t ∧ t < a ∧ o t = some (I.owner s, s))
    {h₀ : Pos m} (hh₀ : D.Hub h₀)
    (hent : ∀ j, 1 ≤ D.cnt conf o A B j)
    (hlive : ∀ (n : ℕ) (c : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit c →
      (∀ i, 1 ≤ D.cnt conf o A B ((D.fold tw).net.outT (c i))) →
      1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) lk h₀) c) : False := by
  classical
  have hown := owner_conf h.1 h0
  have hinv := D.inv_mark tw (conf A) lk hh₀ (hown A (by omega)) hvalA hlobe hlk
  have hcfgA := D.cfg_mark tw lk h₀ (hown A (by omega)) hlobe
  obtain ⟨ha, hcfgB⟩ := D.fold_stateEq tw h hown hAB hBL hsame hlobe hbal lk hnext h₀
  have := PMX.pmx_round h hAB hBL hinv hcfgA (D.cnt conf o A B) ha hlive
    (M₁ := fun p => D.mark tw (conf A) lk h₀ p + D.cnt conf o A B ((D.fold tw).net.inT p) -
      D.cnt conf o A B ((D.fold tw).net.outT p))
    (fun p => by have := ha p; omega) hcfgB hent
  have := D.sum_cnt_le (conf := conf) (o := o) A B
  have : 0 < Fintype.card (Pos m) := Fintype.card_pos_iff.2 ⟨.inr false⟩
  omega

/-- **Fold shortcut, canonical lock places.**  `flower_fold_shortcut` with the next-entry rule
`nextLk` for the twin-pair lock places at `A`. -/
theorem flower_fold_shortcut_next (tw : Bool) (h : IsShortest I conf o L)
    (h0 : ∀ z, I.owner (conf 0 z) = z) {A B : ℕ} (hAB : A ≤ B) (hBL : B ≤ L)
    (hvalA : ∀ z z', z ≠ z' → I.twin (conf A z) ≠ some (conf A z'))
    (hsame : ∀ b, conf A (D.tk b) = conf B (D.tk b))
    (hlobe : ∀ b, conf A (D.tk b) ≠ D.hub b)
    (hbal : ∀ b, nEnt o (D.tk b) (D.nxt (D.hub b)) A B = nEnt o (D.tk b) (D.nxt (D.last b)) A B)
    {h₀ : Pos m} (hh₀ : D.Hub h₀)
    (hent : ∀ j, 1 ≤ D.cnt conf o A B j)
    (hlive : ∀ (n : ℕ) (c : Fin (n + 1) → (D.fold tw).Pl), (D.fold tw).net.IsCircuit c →
      (∀ i, 1 ≤ D.cnt conf o A B ((D.fold tw).net.outT (c i))) →
      1 ≤ MarkedGraph.Net.tok (D.mark tw (conf A) (nextLk I conf o L A) h₀) c) : False :=
  D.flower_fold_shortcut tw h h0 hAB hBL hvalA hsame hlobe hbal _
    (fun _ _ _ hss => nextLk_iff D.symm hss (fun he => D.noself _ _ hss he.symm) A)
    (fun _ _ _ hss hn h1 h2 => nextLk_next hss hBL hn h1 h2) hh₀ hent hlive

end FlowerFold

end MX
