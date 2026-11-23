import StripsOneOne.MXCycle

/-!
# Count dominance along places in MX runs (HANDOFF.md §46, walls lemma (W1))

In the marked-graph picture of MX a *place* sits between two *events*.  An event is "token `z`
enters state `s`" (`Ev.ent z s`) or "token `z` leaves state `s`" (`Ev.dep z s`).  Entries are
counted by `nEnt`, departures by `nDep`.  There are two kinds of place.

* The **token place** `(z, s)` runs from "`z` enters `s`" to "`z` leaves `s`".  It is marked at
  time `A` iff `conf A z = s` (`tokMark`).
* The **lock place** of twins `s ~ s'` with owners `z ≠ z'` runs from "`z` leaves `s`" to "`z'`
  enters `s'`".  It is marked at `A` iff it is `z'`'s turn (`lockMark`).  It is unmarked iff the
  lock is held (`LockHeld`): `z` sits on `s` at `A`, or `z'` sat on `s'` at some time `e ≤ A` and
  `z` has not entered `s` since.  So with no entries before `A`, the turn comes from the
  configuration at time `0`.

Each place satisfies its marked-graph inequality in real runs:
* `dep_le_ent` (token place, any run): `nDep z s ≤ nEnt z s + [z on s at A]`.
* `ent_le_dep_lock` (lock place, cheapest runs): `nEnt z' s' ≤ nDep z s + [z'’s turn at A]`.
  The proof uses strict alternation (`twin_between`, `return_lemma`) and validity: `z'` cannot
  enter `s'` while `z` sits on `s`.
* `ent_le_dep_of_pred`: if every arc of `z` into `s₂` starts in `s`, then entering `s₂` means
  leaving `s`.  With `dep_le_ent_of_follows` this gives `ent_succ_eq_dep`.  Cycle tokens on a
  cycle satisfy the hypothesis (`pred_of_cycleTok`).
* `card_le_of_between_first`: the unmarked case of these counts.

**Dominance along paths** (`path_dom`).  A path of places (`PlacePath`) is built from these
three steps.  It is indexed by its number of marked places at `A`.  Along it, the last output event
occurs in `[A, t)` at most as often as the first input event, plus the number of marked places.
This is the MX form of `count_dominance` (MarkedGraphRealize.lean).  It holds in real runs, which
are not marked-graph runs.

**Walls** (`walls`, `walls_moves`).  Let `X` be at time `A` on a segment `w 0, …, w d` of its
digraph that it can only follow forwards to `u = w d`.  Let there be a token-free path from "`X`
leaves `v`" to "`X` enters `u`", with `v` off the segment before `u`.  Then `X` never enters `u`
after `A`, and it makes fewer than `d` moves.  This is (W1): a token-free single-fold circuit of
the alternating flower fold is never entered in a long run, so `e_X` stays strictly inside its
single-fold walls.
-/

namespace MX

/-- An event: token `z` enters state `s` (`ent`), or leaves it (`dep`). -/
inductive Ev (k m : ℕ) : Type
  | ent (z : Fin k) (s : Fin m)
  | dep (z : Fin k) (s : Fin m)

variable {k m : ℕ}

/-! ### Counting tools -/

/-- If between any two elements of `A` there is an element of `B`, and before every element of
`A` there is one, then `|A| ≤ |B|`. -/
theorem card_le_of_between_first (A B : Finset ℕ)
    (hbtw : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∃ b ∈ B, a ≤ b ∧ b < a')
    (hfirst : ∀ a ∈ A, ∃ b ∈ B, b < a) : A.card ≤ B.card := by
  classical
  have h := card_le_of_between (insert 0 (A.image (· + 1))) (B.image (· + 1)) (by
    intro x hx x' hx' hxx
    rw [Finset.mem_insert, Finset.mem_image] at hx hx'
    rcases hx' with rfl | ⟨a', ha', rfl⟩
    · omega
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · obtain ⟨b, hb, hba⟩ := hfirst a' ha'
      exact ⟨b + 1, Finset.mem_image_of_mem _ hb, by omega, by omega⟩
    · obtain ⟨b, hb, h1, h2⟩ := hbtw a ha a' ha' (by omega)
      exact ⟨b + 1, Finset.mem_image_of_mem _ hb, by omega, by omega⟩)
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (add_left_injective 1),
    Finset.card_image_of_injective _ (add_left_injective 1)] at h
  omega

/-- A property that holds at `a` and fails at `b ≥ a` changes at some step in `[a, b)`. -/
lemma exists_change {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ r, a ≤ r ∧ r < b ∧ P r ∧ ¬ P (r + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd ha hb
  | succ b hab ih =>
    by_cases hPb : P b
    · exact ⟨b, hab, by omega, hPb, hb⟩
    · obtain ⟨r, h1, h2, h3, h4⟩ := ih hPb
      exact ⟨r, h1, by omega, h3, h4⟩

/-! ### Departures -/

open Classical in
/-- The times in `[a, b)` at which `z` leaves `s`: it moves and sits on `s` just before. -/
noncomputable def depSet (o : ℕ → Option (Fin k × Fin m)) (conf : ℕ → Conf k m) (z : Fin k)
    (s : Fin m) (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter (fun r => ∃ s₂, o r = some (z, s₂) ∧ conf r z = s)

/-- The number of departures of `z` from `s` at times in `[a, b)`. -/
noncomputable def nDep (o : ℕ → Option (Fin k × Fin m)) (conf : ℕ → Conf k m) (z : Fin k)
    (s : Fin m) (a b : ℕ) : ℕ :=
  (depSet o conf z s a b).card

section Run

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A token whose state changes at step `r` moves at step `r`. -/
lemma move_of_change (h : IsRun I conf o L) {r : ℕ} (hr : r < L) {z : Fin k}
    (hne : conf (r + 1) z ≠ conf r z) : ∃ s₂, o r = some (z, s₂) ∧ conf (r + 1) z = s₂ := by
  by_contra hno
  apply hne
  apply run_other h hr
  intro s₂ hs₂
  apply hno ⟨s₂, hs₂, ?_⟩
  have := h r hr
  rw [hs₂] at this
  rw [this.2, Function.update_self]

/-- A token that is off `s` at `a` and on `s` at `b` enters `s` in `[a, b)`. -/
lemma exists_ent (h : IsRun I conf o L) {z : Fin k} {s : Fin m} {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ L) (ha : conf a z ≠ s) (hbs : conf b z = s) :
    ∃ r, a ≤ r ∧ r < b ∧ o r = some (z, s) := by
  obtain ⟨r, h1, h2, h3, h4⟩ :=
    exists_change (P := fun τ => conf τ z ≠ s) hab ha (by simpa using hbs)
  have h3' : conf r z ≠ s := h3
  have h4' : conf (r + 1) z = s := by simpa using h4
  obtain ⟨s₂, hot, hc⟩ := move_of_change h (r := r) (by omega) (by rw [h4']; exact fun e => h3' e.symm)
  exact ⟨r, h1, h2, by rw [hot, hc.symm.trans h4']⟩

/-- A token that is on `s` at `a` and off `s` at `b` leaves `s` in `[a, b)`. -/
lemma exists_dep (h : IsRun I conf o L) {z : Fin k} {s : Fin m} {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ L) (ha : conf a z = s) (hbs : conf b z ≠ s) :
    ∃ r, a ≤ r ∧ r < b ∧ ∃ s₂, o r = some (z, s₂) ∧ conf r z = s := by
  obtain ⟨r, h1, h2, h3, h4⟩ := exists_change (P := fun τ => conf τ z = s) hab ha hbs
  have h3' : conf r z = s := h3
  have h4' : conf (r + 1) z ≠ s := h4
  obtain ⟨s₂, hot, _⟩ := move_of_change h (r := r) (by omega) (by rw [h3']; exact h4')
  exact ⟨r, h1, h2, s₂, hot, h3'⟩

lemma mem_entSet {z : Fin k} {s : Fin m} {a b r : ℕ} (h1 : a ≤ r) (h2 : r < b)
    (hot : o r = some (z, s)) : r ∈ entSet o z s a b := by
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨h1, h2⟩, hot⟩

lemma mem_depSet {z : Fin k} {s : Fin m} {a b r : ℕ} (h1 : a ≤ r) (h2 : r < b)
    (hd : ∃ s₂, o r = some (z, s₂) ∧ conf r z = s) : r ∈ depSet o conf z s a b := by
  simp only [depSet, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨h1, h2⟩, hd⟩

end Run

/-! ### Markings at time `A` -/

open Classical in
/-- The marking of the token place `(z, s)` at time `A`: `1` iff `z` sits on `s`. -/
noncomputable def tokMark (conf : ℕ → Conf k m) (z : Fin k) (s : Fin m) (A : ℕ) : ℕ :=
  if conf A z = s then 1 else 0

/-- The lock between `z` on `s` and `z'` on `s'` is *held* at time `A`, i.e. it is not `z'`'s
turn: `z` sits on `s`, or `z'` sat on `s'` at some time `e ≤ A` and `z` has not entered `s` since.
-/
def LockHeld (o : ℕ → Option (Fin k × Fin m)) (conf : ℕ → Conf k m) (z : Fin k) (s : Fin m)
    (z' : Fin k) (s' : Fin m) (A : ℕ) : Prop :=
  conf A z = s ∨ ∃ e ≤ A, conf e z' = s' ∧ ∀ r, e ≤ r → r < A → o r ≠ some (z, s)

open Classical in
/-- The marking of the lock place from "`z` leaves `s`" to "`z'` enters `s'`" at time `A`: `1` iff
it is `z'`'s turn.  Then neither token sits on its state, and every visit of `z'` to `s'` up to `A`
was followed by an entry of `z` into `s` (the last entry into `{s, s'}` before `A`, if any, was by
`z` into `s`). -/
noncomputable def lockMark (o : ℕ → Option (Fin k × Fin m)) (conf : ℕ → Conf k m) (z : Fin k)
    (s : Fin m) (z' : Fin k) (s' : Fin m) (A : ℕ) : ℕ :=
  if LockHeld o conf z s z' s' A then 0 else 1

lemma tokMark_eq_zero {conf : ℕ → Conf k m} {z : Fin k} {s : Fin m} {A : ℕ}
    (hA : conf A z ≠ s) : tokMark conf z s A = 0 := by
  unfold tokMark; simp [hA]

lemma lockMark_eq_zero {o : ℕ → Option (Fin k × Fin m)} {conf : ℕ → Conf k m} {z z' : Fin k}
    {s s' : Fin m} {A : ℕ} (hA : LockHeld o conf z s z' s' A) :
    lockMark o conf z s z' s' A = 0 := by
  unfold lockMark; simp [hA]

/-! ### The three place inequalities -/

section Places

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Token place.**  In every run, `z` leaves `s` at most as often as it enters `s`, plus one if
it sits on `s` at time `A`. -/
theorem dep_le_ent (h : IsRun I conf o L) (z : Fin k) (s : Fin m) (A : ℕ) {t : ℕ} (ht : t ≤ L) :
    nDep o conf z s A t ≤ nEnt o z s A t + tokMark conf z s A := by
  have hbtw : ∀ a ∈ depSet o conf z s A t, ∀ a' ∈ depSet o conf z s A t, a < a' →
      ∃ b ∈ entSet o z s A t, a ≤ b ∧ b < a' := by
    intro r₁ hr₁ r₂ hr₂ hlt
    simp only [depSet, Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
    obtain ⟨⟨ha₁, hb₁⟩, s₂, hot₁, hc₁⟩ := hr₁
    obtain ⟨⟨ha₂, hb₂⟩, s₃, hot₂, hc₂⟩ := hr₂
    have hmv := h r₁ (by omega)
    rw [hot₁] at hmv
    have hc₁' : conf (r₁ + 1) z = s₂ := by rw [hmv.2, Function.update_self]
    by_cases hs : s₂ = s
    · rw [hs] at hot₁
      exact ⟨r₁, mem_entSet ha₁ hb₁ hot₁, le_rfl, hlt⟩
    · obtain ⟨r, h1, h2, hot⟩ := exists_ent h (a := r₁ + 1) (b := r₂) (by omega) (by omega)
        (by rw [hc₁']; exact hs) hc₂
      exact ⟨r, mem_entSet (by omega) (by omega) hot, by omega, h2⟩
  unfold nDep tokMark
  split_ifs with hA
  · exact card_le_of_between _ _ hbtw
  · have := card_le_of_between_first _ _ hbtw (by
      intro r hr
      simp only [depSet, Finset.mem_filter, Finset.mem_Ico] at hr
      obtain ⟨⟨ha, hb⟩, _, _, hc⟩ := hr
      obtain ⟨r', h1, h2, hot⟩ := exists_ent h (a := A) (b := r) ha (by omega) hA hc
      exact ⟨r', mem_entSet h1 (by omega) hot, h2⟩)
    unfold nEnt; omega

/-- **Lock place.**  In a cheapest run, let `z ≠ z'` own the twins `s` and `s'`.  Then `z'`
enters `s'` at most as often as `z` leaves `s`, plus one if it is `z'`'s turn at time `A`. -/
theorem ent_le_dep_lock (hI : I.SymmTwin) (h : IsShortest I conf o L) {s s' : Fin m}
    (hss : I.twin s' = some s) {z z' : Fin k} (hz : I.owner s = z) (hzz : z ≠ z') (A : ℕ)
    {t : ℕ} (ht : t ≤ L) :
    nEnt o z' s' A t ≤ nDep o conf z s A t + lockMark o conf z s z' s' A := by
  -- `z'` cannot enter `s'` while `z` sits on `s`
  have hfree : ∀ r < L, o r = some (z', s') → conf r z ≠ s := by
    intro r hr hot hc
    have hmv := h.1 r hr
    rw [hot] at hmv
    exact hmv.1.2.2 z hzz (by rw [hc]; exact hss)
  -- after an entry of `z` into `s`, `z` leaves `s` before the next entry of `z'` into `s'`
  have hleave : ∀ τ r, τ < r → r < L → o τ = some (z, s) → o r = some (z', s') →
      ∃ r', τ < r' ∧ r' < r ∧ ∃ s₂, o r' = some (z, s₂) ∧ conf r' z = s := by
    intro τ r hτr hr hτ hot
    have hmv := h.1 τ (by omega)
    rw [hτ] at hmv
    have hc : conf (τ + 1) z = s := by rw [hmv.2, Function.update_self]
    obtain ⟨r', h1, h2, hd⟩ :=
      exists_dep h.1 (a := τ + 1) (b := r) (by omega) (by omega) hc (hfree r hr hot)
    exact ⟨r', by omega, h2, hd⟩
  have hbtw : ∀ a ∈ entSet o z' s' A t, ∀ a' ∈ entSet o z' s' A t, a < a' →
      ∃ b ∈ depSet o conf z s A t, a ≤ b ∧ b < a' := by
    intro r₁ hr₁ r₂ hr₂ hlt
    simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
    obtain ⟨τ, h1, h2, hτ⟩ := twin_between hI h hss hz hzz hlt (by omega) hr₁.2 hr₂.2
    obtain ⟨r', h3, h4, hd⟩ := hleave τ r₂ h2 (by omega) hτ hr₂.2
    exact ⟨r', mem_depSet (by omega) (by omega) hd, by omega, h4⟩
  unfold nEnt lockMark
  split_ifs with hheld
  · have := card_le_of_between_first _ _ hbtw (by
      intro r hr
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hr
      obtain ⟨⟨ha, hb⟩, hot⟩ := hr
      rcases hheld with hA | ⟨e, he, hce, hno⟩
      · obtain ⟨r', h1, h2, hd⟩ :=
          exists_dep h.1 (a := A) (b := r) ha (by omega) hA (hfree r (by omega) hot)
        exact ⟨r', mem_depSet h1 (by omega) hd, h2⟩
      · have hmv := h.1 r (by omega)
        rw [hot] at hmv
        have hc : conf (r + 1) z' = s' := by rw [hmv.2, Function.update_self]
        obtain ⟨τ, h1, h2, i, s₂, hτ, htw⟩ := return_lemma h (z := z') (T := e) (R := r + 1)
          (by omega) (by rw [hc, hce]) (t₀ := r) (by omega) (by omega) hot
        rw [hce] at htw
        have hs₂ : s₂ = s := by
          have := hI _ _ htw; rw [hss] at this; exact (Option.some_inj.1 this).symm
        rw [hs₂] at hτ
        have hmvτ := h.1 τ (by omega)
        rw [hτ] at hmvτ
        have hi : i = z := by rw [← hmvτ.1.2.1, hz]
        rw [hi] at hτ
        have hτr : τ ≠ r := by
          rintro rfl; rw [hot] at hτ; exact hzz (Prod.ext_iff.1 (Option.some_inj.1 hτ)).1.symm
        have hAτ : A ≤ τ := by
          by_contra hlt; exact hno τ h1 (by omega) hτ
        obtain ⟨r', h3, h4, hd⟩ := hleave τ r (by omega) (by omega) hτ hot
        exact ⟨r', mem_depSet (by omega) (by omega) hd, h4⟩)
    unfold nDep; omega
  · exact card_le_of_between _ _ hbtw

/-- **Joining events.**  If every arc of `z` into `s₂` starts in `s`, then every entry of `z` into
`s₂` is a departure of `z` from `s`. -/
theorem ent_le_dep_of_pred (h : IsRun I conf o L) (h0 : ∀ j, I.owner (conf 0 j) = j) {z : Fin k}
    {s s₂ : Fin m} (hpred : ∀ s₀, I.owner s₀ = z → I.edge s₀ s₂ → s₀ = s) (A : ℕ) {t : ℕ}
    (ht : t ≤ L) : nEnt o z s₂ A t ≤ nDep o conf z s A t := by
  unfold nEnt nDep
  apply Finset.card_le_card
  intro r hr
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hr
  refine mem_depSet hr.1.1 hr.1.2 ⟨s₂, hr.2, ?_⟩
  have hmv := h r (by omega)
  rw [hr.2] at hmv
  exact hpred _ (owner_conf h h0 r (by omega) z) hmv.1.1

/-- If `z` follows `f`, every departure of `z` from `s` is an entry into `f s`. -/
theorem dep_le_ent_of_follows (h : IsRun I conf o L) (h0 : ∀ j, I.owner (conf 0 j) = j)
    {z : Fin k} {f : Fin m → Fin m} (hf : I.Follows z f) (s : Fin m) (A : ℕ) {t : ℕ}
    (ht : t ≤ L) : nDep o conf z s A t ≤ nEnt o z (f s) A t := by
  unfold nEnt nDep
  apply Finset.card_le_card
  intro r hr
  simp only [depSet, Finset.mem_filter, Finset.mem_Ico] at hr
  obtain ⟨hr1, s₂, hot, hc⟩ := hr
  refine mem_entSet hr1.1 hr1.2 ?_
  have hmv := h r (by omega)
  rw [hot] at hmv
  have hs₂ := hf _ _ (owner_conf h h0 r (by omega) z) hmv.1.1
  rw [hot, hs₂, hc]

/-- **Successor step.**  If `z` follows `f` and `s` is the only state of `z` with an arc into
`f s`, then entering `f s` and leaving `s` are the same event. -/
theorem ent_succ_eq_dep (h : IsRun I conf o L) (h0 : ∀ j, I.owner (conf 0 j) = j) {z : Fin k}
    {f : Fin m → Fin m} (hf : I.Follows z f) {s : Fin m}
    (hpred : ∀ s₀, I.owner s₀ = z → I.edge s₀ (f s) → s₀ = s) (A : ℕ) {t : ℕ} (ht : t ≤ L) :
    nEnt o z (f s) A t = nDep o conf z s A t :=
  le_antisymm (ent_le_dep_of_pred h h0 hpred A ht) (dep_le_ent_of_follows h h0 hf s A ht)

end Places

/-- A cycle token on a cycle through `s` enters `nxt s` only from `s`. -/
theorem pred_of_cycleTok {I : Inst k m} {z : Fin k} {nxt : Fin m → Fin m}
    (hc : I.CycleTok z nxt) {s : Fin m} (hs : I.owner s = z) {j : ℕ} (hj : 0 < j)
    (hper : nxt^[j] s = s) : ∀ s₀, I.owner s₀ = z → I.edge s₀ (nxt s) → s₀ = s := by
  intro s₀ hs₀ he
  have h1 : nxt s = nxt s₀ := hc.1 s₀ (nxt s) hs₀ he
  by_contra hne
  obtain ⟨i, _, hij, hi⟩ := hc.2 s₀ s hs₀ hs hne j hj hper
  apply hne
  have h2 : nxt^[i + 1] s = nxt s := by
    rw [Function.iterate_succ_apply', hi, ← h1]
  calc s₀ = nxt^[i] s := hi.symm
    _ = nxt^[i] (nxt^[j] s) := by rw [hper]
    _ = nxt^[j - 1] (nxt^[i + 1] s) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show j - 1 + (i + 1) = i + j by omega]
    _ = nxt^[j - 1] (nxt^[1] s) := by rw [h2]; rfl
    _ = s := by rw [← Function.iterate_add_apply, show j - 1 + 1 = j by omega, hper]

/-! ### Dominance along paths of places -/

/-- The number of occurrences of an event at times in `[a, b)`. -/
noncomputable def Ev.cnt (o : ℕ → Option (Fin k × Fin m)) (conf : ℕ → Conf k m) :
    Ev k m → ℕ → ℕ → ℕ
  | .ent z s, a, b => nEnt o z s a b
  | .dep z s, a, b => nDep o conf z s a b

/-- `PlacePath I conf o A e₀ e n`: a path of places from the input event `e₀` of its first place
to the output event `e` of its last place, with `n` places marked at time `A`.  It grows by
* a token place `(z, s)` after "`z` enters `s`" (`tok`);
* a lock place from "`z` leaves `s`" to "`z'` enters `s'`", for twins `s ~ s'` owned by `z ≠ z'`
  (`lock`);
* a join of "`z` leaves `s`" with "`z` enters `s₂`", when every arc of `z` into `s₂` starts in `s`
  (`succ`; no place, no token). -/
inductive PlacePath (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (A : ℕ) (e₀ : Ev k m) : Ev k m → ℕ → Prop
  | nil : PlacePath I conf o A e₀ e₀ 0
  | tok {z : Fin k} {s : Fin m} {n : ℕ} : PlacePath I conf o A e₀ (.ent z s) n →
      PlacePath I conf o A e₀ (.dep z s) (n + tokMark conf z s A)
  | lock {z z' : Fin k} {s s' : Fin m} {n : ℕ} : I.twin s' = some s → I.owner s = z → z ≠ z' →
      PlacePath I conf o A e₀ (.dep z s) n →
      PlacePath I conf o A e₀ (.ent z' s') (n + lockMark o conf z s z' s' A)
  | succ {z : Fin k} {s s₂ : Fin m} {n : ℕ} : (∀ s₀, I.owner s₀ = z → I.edge s₀ s₂ → s₀ = s) →
      PlacePath I conf o A e₀ (.dep z s) n → PlacePath I conf o A e₀ (.ent z s₂) n

section PathDom

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} {A : ℕ}

/-- Paths of places concatenate; their marked places add up. -/
theorem PlacePath.trans {e₀ e₁ e₂ : Ev k m} {n n' : ℕ} (h₁ : PlacePath I conf o A e₀ e₁ n)
    (h₂ : PlacePath I conf o A e₁ e₂ n') : PlacePath I conf o A e₀ e₂ (n + n') := by
  induction h₂ with
  | nil => simpa using h₁
  | tok _ ih => rw [← add_assoc]; exact .tok ih
  | lock hss hz hzz _ ih => rw [← add_assoc]; exact .lock hss hz hzz ih
  | succ hpred _ ih => exact .succ hpred ih

/-- **Count dominance along paths of places** (the MX form of `count_dominance`).  In a cheapest
run, along a path of places with `n` places marked at time `A`, the last output event occurs in
`[A, t)` at most `n` times more often than the first input event. -/
theorem path_dom (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (h0 : ∀ j, I.owner (conf 0 j) = j) {e₀ e : Ev k m} {n : ℕ}
    (hP : PlacePath I conf o A e₀ e n) {t : ℕ} (ht : t ≤ L) :
    e.cnt o conf A t ≤ e₀.cnt o conf A t + n := by
  induction hP with
  | nil => omega
  | @tok z s n _ ih =>
    have := dep_le_ent h.1 z s A ht
    simp only [Ev.cnt] at ih ⊢
    omega
  | lock hss hz hzz _ ih =>
    have := ent_le_dep_lock hI h hss hz hzz A ht
    simp only [Ev.cnt] at ih ⊢
    omega
  | succ hpred _ ih =>
    have := ent_le_dep_of_pred h.1 h0 hpred A ht
    simp only [Ev.cnt] at ih ⊢
    omega

/-- **Token-free paths.**  Along a path of places with no marked place at time `A`, the last
output event occurs in `[A, t)` at most as often as the first input event. -/
theorem path_dom_zero (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (h0 : ∀ j, I.owner (conf 0 j) = j) {e₀ e : Ev k m} (hP : PlacePath I conf o A e₀ e 0)
    {t : ℕ} (ht : t ≤ L) : e.cnt o conf A t ≤ e₀.cnt o conf A t := by
  simpa using path_dom hI h h0 hP ht

end PathDom

/-! ### Walls -/

section Walls

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Walls (W1).**  In a cheapest run, let `X` be on `w 0` at time `A`, on a segment
`w 0, …, w d` (`d > 0`) of its digraph: the only arc of `X` out of `w i` goes to `w (i + 1)`, for
`i < d`.  Let `v` be off the segment before `u = w d`, and let a token-free path of places lead
from "`X` leaves `v`" to "`X` enters `u`".  Then `X` never enters `u` after `A`. -/
theorem walls (hI : I.SymmTwin) (h : IsShortest I conf o L) (h0 : ∀ j, I.owner (conf 0 j) = j)
    {A : ℕ} {X : Fin k} {d : ℕ} (hd : 0 < d) (w : ℕ → Fin m) (hw0 : conf A X = w 0)
    (hseg : ∀ i < d, ∀ s₂, I.owner s₂ = X → I.edge (w i) s₂ → s₂ = w (i + 1))
    {v : Fin m} (hv : ∀ i < d, w i ≠ v) (hP : PlacePath I conf o A (.dep X v) (.ent X (w d)) 0) :
    nEnt o X (w d) A L = 0 := by
  classical
  by_contra hne
  have hex : ∃ r, A ≤ r ∧ r < L ∧ o r = some (X, w d) := by
    unfold nEnt at hne
    obtain ⟨r, hr⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hr
    exact ⟨r, hr.1.1, hr.1.2, hr.2⟩
  obtain ⟨hAr, hrL, hor⟩ := Nat.find_spec hex
  -- before its first entry into `u`, `X` stays on the segment before `u`
  have hinv : ∀ τ, A ≤ τ → τ ≤ Nat.find hex → ∃ i < d, conf τ X = w i := by
    intro τ hAτ hτr
    induction τ, hAτ using Nat.le_induction with
    | base => exact ⟨0, hd, hw0⟩
    | succ τ hAτ ih =>
      obtain ⟨i, hi, hc⟩ := ih (by omega)
      by_cases hmove : ∃ s₂, o τ = some (X, s₂)
      · obtain ⟨s₂, hot⟩ := hmove
        have hmv := h.1 τ (by omega)
        rw [hot] at hmv
        have hs₂ : s₂ = w (i + 1) := hseg i hi s₂ hmv.1.2.1 (by rw [← hc]; exact hmv.1.1)
        have hc' : conf (τ + 1) X = w (i + 1) := by rw [hmv.2, Function.update_self, hs₂]
        refine ⟨i + 1, ?_, hc'⟩
        by_contra hge
        have hid : i + 1 = d := by omega
        exact Nat.find_min hex (show τ < Nat.find hex by omega)
          ⟨hAτ, by omega, by rw [hot, hs₂, hid]⟩
      · push Not at hmove
        exact ⟨i, hi, by rw [run_other h.1 (by omega) hmove, hc]⟩
  -- dominance: the first entry into `u` needs an earlier departure from `v`
  have hdom := path_dom_zero hI h h0 hP (t := Nat.find hex + 1) (by omega)
  simp only [Ev.cnt] at hdom
  have hpos : 0 < nEnt o X (w d) A (Nat.find hex + 1) := by
    unfold nEnt
    exact Finset.card_pos.2 ⟨_, mem_entSet hAr (by omega) hor⟩
  have hdpos : 0 < nDep o conf X v A (Nat.find hex + 1) := by omega
  unfold nDep at hdpos
  obtain ⟨r', hr'⟩ := Finset.card_pos.1 hdpos
  simp only [depSet, Finset.mem_filter, Finset.mem_Ico] at hr'
  obtain ⟨⟨h1, h2⟩, _, _, hc⟩ := hr'
  obtain ⟨i, hi, hci⟩ := hinv r' h1 (by omega)
  exact hv i hi (hci.symm.trans hc)

/-- **Walls, moves.**  Under the hypotheses of `walls`, `X` makes fewer than `d` moves after `A`:
it is stuck before `u` for good. -/
theorem walls_moves (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (h0 : ∀ j, I.owner (conf 0 j) = j) {A : ℕ} {X : Fin k} {d : ℕ} (hd : 0 < d) (w : ℕ → Fin m)
    (hw0 : conf A X = w 0)
    (hseg : ∀ i < d, ∀ s₂, I.owner s₂ = X → I.edge (w i) s₂ → s₂ = w (i + 1))
    {v : Fin m} (hv : ∀ i < d, w i ≠ v) (hP : PlacePath I conf o A (.dep X v) (.ent X (w d)) 0) :
    zMoves o X A L < d := by
  have hno := walls hI h h0 hd w hw0 hseg hv hP
  have hnoent : ∀ τ, A ≤ τ → τ < L → o τ ≠ some (X, w d) := by
    intro τ h1 h2 hot
    have : 0 < nEnt o X (w d) A L := by
      unfold nEnt; exact Finset.card_pos.2 ⟨τ, mem_entSet h1 h2 hot⟩
    omega
  by_cases hAL : A ≤ L
  · have hinv : ∀ τ, A ≤ τ → τ ≤ L →
        zMoves o X A τ < d ∧ conf τ X = w (zMoves o X A τ) := by
      intro τ hAτ hτL
      induction τ, hAτ using Nat.le_induction with
      | base =>
        have : zMoves o X A A = 0 := by simp [zMoves]
        rw [this]; exact ⟨hd, hw0⟩
      | succ τ hAτ ih =>
        obtain ⟨hlt, hc⟩ := ih (by omega)
        rw [zMoves_succ o X hAτ]
        by_cases hmove : ∃ s₂, o τ = some (X, s₂)
        · rw [ite_eq_left_iff.2 (fun hn => absurd hmove hn)]
          obtain ⟨s₂, hot⟩ := hmove
          have hmv := h.1 τ (by omega)
          rw [hot] at hmv
          have hs₂ : s₂ = w (zMoves o X A τ + 1) :=
            hseg _ hlt s₂ hmv.1.2.1 (by rw [← hc]; exact hmv.1.1)
          refine ⟨?_, by rw [hmv.2, Function.update_self, hs₂]⟩
          by_contra hge
          have hid : zMoves o X A τ + 1 = d := by omega
          exact hnoent τ hAτ (by omega) (by rw [hot, hs₂, hid])
        · rw [ite_eq_right_iff.2 (fun hm => absurd hm hmove), add_zero]
          push Not at hmove
          exact ⟨hlt, by rw [run_other h.1 (by omega) hmove, hc]⟩
    exact (hinv L hAL le_rfl).1
  · have : zMoves o X A L = 0 := by
      unfold zMoves
      rw [Finset.Ico_eq_empty (by omega)]
      rfl
    omega

end Walls

end MX
