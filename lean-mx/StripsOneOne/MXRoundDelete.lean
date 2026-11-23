import StripsOneOne.MXChoice

/-!
# Round deletion (HANDOFF.md §47)

A general shortcut for cheapest MX runs.  Fix a time `t₁` and a number `r ≥ 1` of rounds.  Every
token `z` is *parked* on its time-`t₁` state `p_z` from `t₁` until a time `R z` at which it is back
on `p_z`; all its moves in `[t₁, R z)` are deleted (`blocked_of_shortest`).  The deletion is valid
if two things hold.
* **Stay**: once `z` has re-entered `p_z` `r` times after `t₁`, it stays on `p_z` until `R z`.
* **Cover**: every state that `z` enters after `R z` was entered at least `r` times in
  `[t₁, R z)`.

Then no remaining move can be blocked: a move of `i` into the twin `s` of a parked state `p_z`
after `R i` is `i`'s `(r + 1)`-th entry into `s` after `t₁`, so by twin alternation (`nEnt_twin_le`)
`z` has re-entered `p_z` at least `r` times before it, hence sits on `p_z` (stay), and the move was
not allowed in the real run.  So a cheapest run admits no such windows (`round_delete`).

With `r = 1` and first returns this is the anchor lemma (`anchor_vis`).  With `r` equal to the
number of rounds between two cuts at which two-lobe flowers have the same positions and balanced
lobe counts, cover holds for the flowers without any liveness condition; this closes the two-lobe
minimal core (`MXFlowerCore.lean`).

Also here:
* `nEnt_succ`, `nEnt_mono`: counting helpers;
* **`cyc_cover`**: a cycle token on `p` at time `a` enters every other state of its cycle at least
  as often as it re-enters `p` (cover for cycle tokens);
* **`exists_rth_entry`**: the time right after the `r`-th entry into a state (the window end for
  cycle tokens; stay holds by minimality);
* **`round_delete_set`**: the same for a parked set `K` that contains the owners of the twins of its
  parked states, with a round count `r z` per token; cover is needed only for those twins.
-/

namespace MX

variable {k m : ℕ}

/-! ### Counting helpers -/

/-- Entries on `[a, t + 1)` are those on `[a, t)` plus the step at `t`. -/
lemma nEnt_succ (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (s : Fin m) {a t : ℕ} (hat : a ≤ t) :
    nEnt o z s a (t + 1) = nEnt o z s a t + if o t = some (z, s) then 1 else 0 := by
  classical
  unfold nEnt entSet
  rw [Nat.Ico_succ_right_eq_insert_Ico hat, Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- Entries are monotone in the right end of the window. -/
lemma nEnt_mono (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (s : Fin m) {a b c : ℕ}
    (hbc : b ≤ c) : nEnt o z s a b ≤ nEnt o z s a c := by
  classical
  unfold nEnt entSet
  apply Finset.card_le_card
  intro t
  simp only [Finset.mem_filter, Finset.mem_Ico]
  rintro ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨h1, by omega⟩, h3⟩

/-- Entries on an empty or reversed window vanish. -/
lemma nEnt_le_self (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (s : Fin m) {a b : ℕ}
    (hba : b ≤ a) : nEnt o z s a b = 0 := by
  classical
  unfold nEnt entSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  rw [Finset.mem_Ico] at ht
  omega

/-- Moves are monotone in the length of the prefix. -/
lemma nMoves_mono (o : ℕ → Option (Fin k × Fin m)) {a b : ℕ} (hab : a ≤ b) :
    nMoves o a ≤ nMoves o b := by
  classical
  unfold nMoves
  apply Finset.card_le_card
  intro t
  simp only [Finset.mem_filter, Finset.mem_range]
  rintro ⟨h1, h2⟩
  exact ⟨by omega, h2⟩

/-! ### Round deletion -/

/-- **Round deletion.**  In a cheapest run, let every token `z` be parked on its time-`t₁` state
from `t₁` to `R z ≤ L`, where it is back on that state.  Suppose
* (stay) after `r` re-entries of its time-`t₁` state, `z` stays there until `R z`, and
* (cover) every state that `z` enters at or after `R z` was entered at least `r` times in
  `[t₁, R z)`.

Then no move lies inside a window. -/
theorem round_delete {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {t₁ r : ℕ} (R : Fin k → ℕ)
    (hR : ∀ z, R z ≤ L ∧ conf (R z) z = conf t₁ z)
    (hstay : ∀ z t, t₁ ≤ t → t < R z → r ≤ nEnt o z (conf t₁ z) t₁ t → conf t z = conf t₁ z)
    (hcov : ∀ z s t, R z ≤ t → t < L → o t = some (z, s) → r ≤ nEnt o z s t₁ (R z))
    {t₀ : ℕ} {i₀ : Fin k} {s₀ : Fin m} (ht₀ : t₁ ≤ t₀) (ht₀R : t₀ < R i₀)
    (hot₀ : o t₀ = some (i₀, s₀)) : False := by
  classical
  obtain ⟨t, htL, i, s, hot, hnd, z, -, hzi, h1, h2, htw⟩ :=
    blocked_of_shortest h Finset.univ (fun _ => t₁) R (fun z _ => hR z)
      (lt_of_lt_of_le ht₀R (hR i₀).1) hot₀ ⟨Finset.mem_univ _, ht₀, ht₀R⟩
  have hRi : R i ≤ t := by
    by_contra hc
    exact hnd ⟨Finset.mem_univ _, h1, by omega⟩
  have hc := hcov i s t hRi htL hot
  -- `i` enters `s` at least `r + 1` times on `[t₁, t + 1)`
  have e1 : nEnt o i s t₁ (t + 1) = nEnt o i s t₁ t + 1 := by
    rw [nEnt_succ o i s h1]; simp [hot]
  have e2 := nEnt_mono o i s (a := t₁) hRi
  -- so `z` re-entered its parked state at least `r` times before `t`
  have tw := nEnt_twin_le hI h htw (hown t₁ z) hzi t₁ (t + 1) htL
  have e3 : nEnt o z (conf t₁ z) t₁ (t + 1) = nEnt o z (conf t₁ z) t₁ t := by
    have hno : ¬ o t = some (z, conf t₁ z) := fun e => by
      rw [hot] at e
      exact hzi (Prod.ext_iff.1 (Option.some_inj.1 e)).1.symm
    rw [nEnt_succ o z _ h1]; simp [hno]
  have hst := hstay z t h1 h2 (by omega)
  -- the real move at `t` entered the twin of an occupied state
  have hmv := h.1 t htL
  rw [hot] at hmv
  exact hmv.1.2.2 z hzi (by rw [hst]; exact htw)

/-- **Round deletion on a twin-closed set, with per-token round counts.**  Park the tokens of `K`
from `t₁` to `R z`.  Suppose
* (stay) after `r z` re-entries of its time-`t₁` state, `z ∈ K` stays there until `R z`, and
* (cover) the twin `s'` of each parked state `conf t₁ z` is owned in `K`, and its owner enters `s'`
  at least `r z` times in `[t₁, R (owner s'))`.

Then no move of a token of `K` lies inside its window.  Only the twins of parked states matter, so
`K` can be a single cycle of the map `z ↦ owner (twin (conf t₁ z))`; every choice token on it then
needs cover for one state only. -/
theorem round_delete_set {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {t₁ : ℕ} (K : Finset (Fin k)) (r R : Fin k → ℕ)
    (hR : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf t₁ z)
    (hstay : ∀ z ∈ K, ∀ t, t₁ ≤ t → t < R z → r z ≤ nEnt o z (conf t₁ z) t₁ t →
      conf t z = conf t₁ z)
    (hcov : ∀ z ∈ K, ∀ s', I.twin (conf t₁ z) = some s' →
      I.owner s' ∈ K ∧ r z ≤ nEnt o (I.owner s') s' t₁ (R (I.owner s')))
    {t₀ : ℕ} {i₀ : Fin k} {s₀ : Fin m} (hi₀ : i₀ ∈ K) (ht₀ : t₁ ≤ t₀) (ht₀R : t₀ < R i₀)
    (hot₀ : o t₀ = some (i₀, s₀)) : False := by
  classical
  obtain ⟨t, htL, i, s, hot, hnd, z, hzK, hzi, h1, h2, htw⟩ :=
    blocked_of_shortest h K (fun _ => t₁) R hR
      (lt_of_lt_of_le ht₀R (hR i₀ hi₀).1) hot₀ ⟨hi₀, ht₀, ht₀R⟩
  have hmv := h.1 t htL
  rw [hot] at hmv
  have hois : I.owner s = i := hmv.1.2.1
  obtain ⟨hiK, hc⟩ := hcov z hzK s (hI _ _ htw)
  rw [hois] at hiK hc
  have hRi : R i ≤ t := by
    by_contra hc'
    exact hnd ⟨hiK, h1, by omega⟩
  have e1 : nEnt o i s t₁ (t + 1) = nEnt o i s t₁ t + 1 := by
    rw [nEnt_succ o i s h1]; simp [hot]
  have e2 := nEnt_mono o i s (a := t₁) hRi
  have tw := nEnt_twin_le hI h htw (hown t₁ z) hzi t₁ (t + 1) htL
  have e3 : nEnt o z (conf t₁ z) t₁ (t + 1) = nEnt o z (conf t₁ z) t₁ t := by
    have hno : ¬ o t = some (z, conf t₁ z) := fun e => by
      rw [hot] at e
      exact hzi (Prod.ext_iff.1 (Option.some_inj.1 e)).1.symm
    rw [nEnt_succ o z _ h1]; simp [hno]
  have hst := hstay z hzK t h1 h2 (by omega)
  exact hmv.1.2.2 z hzi (by rw [hst]; exact htw)

/-- **`round_delete_set` with conditional cover.**  The cover inequality for the twin `s'` of a
parked state is only needed if its owner enters `s'` at some time at or after its own window end
(otherwise it can never block).  Useful when the owner keeps to a set of live states.  Cover is
also needed only for twins owned by another token: a token never blocks itself
(`blocked_of_shortest` reports only blocked moves of tokens other than the parked one). -/
theorem round_delete_set' {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {t₁ : ℕ} (K : Finset (Fin k)) (r R : Fin k → ℕ)
    (hR : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf t₁ z)
    (hstay : ∀ z ∈ K, ∀ t, t₁ ≤ t → t < R z → r z ≤ nEnt o z (conf t₁ z) t₁ t →
      conf t z = conf t₁ z)
    (hcov : ∀ z ∈ K, ∀ s', I.twin (conf t₁ z) = some s' → I.owner s' ≠ z →
      I.owner s' ∈ K ∧ ((∃ t, R (I.owner s') ≤ t ∧ t < L ∧ o t = some (I.owner s', s')) →
        r z ≤ nEnt o (I.owner s') s' t₁ (R (I.owner s'))))
    {t₀ : ℕ} {i₀ : Fin k} {s₀ : Fin m} (hi₀ : i₀ ∈ K) (ht₀ : t₁ ≤ t₀) (ht₀R : t₀ < R i₀)
    (hot₀ : o t₀ = some (i₀, s₀)) : False := by
  classical
  obtain ⟨t, htL, i, s, hot, hnd, z, hzK, hzi, h1, h2, htw⟩ :=
    blocked_of_shortest h K (fun _ => t₁) R hR
      (lt_of_lt_of_le ht₀R (hR i₀ hi₀).1) hot₀ ⟨hi₀, ht₀, ht₀R⟩
  have hmv := h.1 t htL
  rw [hot] at hmv
  have hois : I.owner s = i := hmv.1.2.1
  obtain ⟨hiK, hc⟩ := hcov z hzK s (hI _ _ htw) (by rw [hois]; exact Ne.symm hzi)
  rw [hois] at hiK hc
  have hRi : R i ≤ t := by
    by_contra hc'
    exact hnd ⟨hiK, h1, by omega⟩
  have hc := hc ⟨t, hRi, htL, hot⟩
  have e1 : nEnt o i s t₁ (t + 1) = nEnt o i s t₁ t + 1 := by
    rw [nEnt_succ o i s h1]; simp [hot]
  have e2 := nEnt_mono o i s (a := t₁) hRi
  have tw := nEnt_twin_le hI h htw (hown t₁ z) hzi t₁ (t + 1) htL
  have e3 : nEnt o z (conf t₁ z) t₁ (t + 1) = nEnt o z (conf t₁ z) t₁ t := by
    have hno : ¬ o t = some (z, conf t₁ z) := fun e => by
      rw [hot] at e
      exact hzi (Prod.ext_iff.1 (Option.some_inj.1 e)).1.symm
    rw [nEnt_succ o z _ h1]; simp [hno]
  have hst := hstay z hzK t h1 h2 (by omega)
  exact hmv.1.2.2 z hzi (by rw [hst]; exact htw)

/-! ### Cover for cycle tokens -/

/-- **Cover for cycle tokens.**  A cycle token that sits on `conf a z` at time `a` enters every other
state of its cycle at least as often as it re-enters `conf a z`, on every window `[a, b)`. -/
theorem cyc_cover {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {z : Fin k}
    {nxt : Fin m → Fin m} (hz : I.CycleTok z nxt) {s : Fin m} (hs : I.owner s = z) :
    ∀ n a b, b ≤ L → s ≠ conf a z → n ≤ nEnt o z (conf a z) a b → n ≤ nEnt o z s a b := by
  classical
  intro n
  induction n with
  | zero => intro _ _ _ _ _; omega
  | succ n ih =>
    intro a b hb hne hn
    set p := conf a z with hp
    have hex : ∃ e, a ≤ e ∧ e < b ∧ o e = some (z, p) := by
      by_contra hno
      push Not at hno
      have : nEnt o z p a b = 0 := by
        unfold nEnt entSet
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht
        rw [Finset.mem_Ico] at ht
        exact hno t ht.1 ht.2
      omega
    -- the first re-entry
    let P := fun e => a ≤ e ∧ e < b ∧ o e = some (z, p)
    have hPe : ∃ e, P e := hex
    set e := Nat.find hPe with he
    obtain ⟨hae, heb, hoe⟩ := Nat.find_spec hPe
    have hmin : ∀ e', e' < e → ¬ P e' := fun e' h' => Nat.find_min hPe h'
    -- an entry into `s` before it
    obtain ⟨t, ht1, ht2, hot⟩ := cycle_from h hz.1 (fun t => hown t z) hne
      (hz.2 s p hs (hown a z) hne) hae (by omega) hp.symm hoe
    -- the entries into `p` on `[a, e + 1)` are just `e`
    have hpa : nEnt o z p a e = 0 := by
      unfold nEnt entSet
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t' ht'
      rw [Finset.mem_Ico] at ht'
      exact fun ho => hmin t' ht'.2 ⟨ht'.1, by omega, ho⟩
    have hp1 : nEnt o z p a (e + 1) = 1 := by
      rw [nEnt_succ o z p hae, hpa]; simp [hoe]
    have hsplit := nEnt_split o z p (a := a) (b := e + 1) (c := b) (by omega) (by omega)
    have hce : conf (e + 1) z = p := by
      have := h e (by omega); rw [hoe] at this; rw [this.2, Function.update_self]
    have hih := ih (e + 1) b hb (by rw [hce]; exact hne) (by rw [hce]; omega)
    have hs1 : 1 ≤ nEnt o z s a (e + 1) := by
      have : t ∈ entSet o z s a (e + 1) := by
        simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨ht1, by omega⟩, hot⟩
      exact Finset.card_pos.2 ⟨t, this⟩
    have hsplit' := nEnt_split o z s (a := a) (b := e + 1) (c := b) (by omega) (by omega)
    omega

/-- **Cover for cycle tokens on live states.**  A token that follows `nxt`, stays inside a set
`St` of live states on which every state lies on every return to every other, and sits on
`conf a z` at time `a`, enters every other live state at least as often as it re-enters
`conf a z`. -/
theorem cyc_cover_st {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {z : Fin k}
    {nxt : Fin m → Fin m} (hf : I.Follows z nxt) {St : Set (Fin m)}
    (hcy : ∀ s ∈ St, ∀ s' ∈ St, s ≠ s' → OnEveryReturn nxt s' s) (hSt : ∀ t, conf t z ∈ St)
    {s : Fin m} (hs : s ∈ St) :
    ∀ n a b, b ≤ L → s ≠ conf a z → n ≤ nEnt o z (conf a z) a b → n ≤ nEnt o z s a b := by
  classical
  intro n
  induction n with
  | zero => intro _ _ _ _ _; omega
  | succ n ih =>
    intro a b hb hne hn
    set p := conf a z with hp
    have hex : ∃ e, a ≤ e ∧ e < b ∧ o e = some (z, p) := by
      by_contra hno
      push Not at hno
      have : nEnt o z p a b = 0 := by
        unfold nEnt entSet
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht
        rw [Finset.mem_Ico] at ht
        exact hno t ht.1 ht.2
      omega
    let P := fun e => a ≤ e ∧ e < b ∧ o e = some (z, p)
    have hPe : ∃ e, P e := hex
    set e := Nat.find hPe with he
    obtain ⟨hae, heb, hoe⟩ := Nat.find_spec hPe
    have hmin : ∀ e', e' < e → ¬ P e' := fun e' h' => Nat.find_min hPe h'
    obtain ⟨t, ht1, ht2, hot⟩ := cycle_from h hf (fun t => hown t z) hne
      (hcy s hs p (hSt a) hne) hae (by omega) hp.symm hoe
    have hpa : nEnt o z p a e = 0 := by
      unfold nEnt entSet
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t' ht'
      rw [Finset.mem_Ico] at ht'
      exact fun ho => hmin t' ht'.2 ⟨ht'.1, by omega, ho⟩
    have hp1 : nEnt o z p a (e + 1) = 1 := by
      rw [nEnt_succ o z p hae, hpa]; simp [hoe]
    have hsplit := nEnt_split o z p (a := a) (b := e + 1) (c := b) (by omega) (by omega)
    have hce : conf (e + 1) z = p := by
      have := h e (by omega); rw [hoe] at this; rw [this.2, Function.update_self]
    have hih := ih (e + 1) b hb (by rw [hce]; exact hne) (by rw [hce]; omega)
    have hs1 : 1 ≤ nEnt o z s a (e + 1) := by
      have : t ∈ entSet o z s a (e + 1) := by
        simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨ht1, by omega⟩, hot⟩
      exact Finset.card_pos.2 ⟨t, this⟩
    have hsplit' := nEnt_split o z s (a := a) (b := e + 1) (c := b) (by omega) (by omega)
    omega

/-! ### The `r`-th entry -/

/-- **The time right after the `r`-th entry.**  If `z` enters `p` at least `r ≥ 1` times on
`[a, L')`, there is a least `R ≤ L'` with `r` entries on `[a, R)`; `z` sits on `p` at `R`. -/
lemma exists_rth_entry {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {z : Fin k} {p : Fin m} {a r L' : ℕ} (hr : 1 ≤ r)
    (hL' : L' ≤ L) (hn : r ≤ nEnt o z p a L') :
    ∃ R, a < R ∧ R ≤ L' ∧ r ≤ nEnt o z p a R ∧ conf R z = p ∧
      ∀ t, t < R → nEnt o z p a t < r := by
  classical
  have hP : ∃ R, r ≤ nEnt o z p a R := ⟨L', hn⟩
  set R := Nat.find hP with hRdef
  have hRspec : r ≤ nEnt o z p a R := Nat.find_spec hP
  have hRmin : ∀ t, t < R → nEnt o z p a t < r := fun t ht => by
    have := Nat.find_min hP ht; omega
  have hRL : R ≤ L' := Nat.find_min' hP hn
  have haR : a < R := by
    by_contra hc
    have := nEnt_le_self o z p (a := a) (b := R) (by omega)
    omega
  have hstep := nEnt_succ o z p (a := a) (t := R - 1) (by omega)
  rw [show R - 1 + 1 = R by omega] at hstep
  have hlt := hRmin (R - 1) (by omega)
  have hoR : o (R - 1) = some (z, p) := by
    by_contra hc
    simp only [hc, ite_false, add_zero] at hstep
    omega
  refine ⟨R, haR, hRL, hRspec, ?_, hRmin⟩
  have := h (R - 1) (by omega)
  rw [hoR] at this
  rw [show R = R - 1 + 1 by omega, this.2, Function.update_self]

end MX
