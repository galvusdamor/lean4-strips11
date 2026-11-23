import StripsOneOne.MXTrace

/-!
# The separating-arc lemma (HANDOFF.md §35)

Let `S` be a set of tokens that touches the rest only through one token `X` (`X ∉ S`): every twin
of a state owned by `S` is owned by `S` or by `X`.  Suppose `X` enters a state `h` at step `a₁`,
coming from a state `g` whose twin is not owned by `S`, while the twin of `h` (if any) is owned by
`S`.  If `X` enters `h` again at a later step `r`, the run is not cheapest
(`sep_shortcut`, `sep_no_return`).

Proof: delete `X`'s moves in the steps `a₁ + 1, …, r` (X waits on `h`), and move the
`S`-moves of those steps in front of step `a₁`.  `S` never needs `X` to be anywhere, it only needs
`X` off twins of `S`-states, and `X` sitting on `g` blocks nothing in `S`.  The other tokens never
see `S` and only meet `X` on `h`, whose twin belongs to `S`.  The new run is the concatenation of
* the prefix up to `a₁`,
* the `S`-moves of the interval (`fstep`),
* `X`'s move `g → h`,
* the moves of the remaining tokens in the interval,
* the suffix after `r`.

This is the key step of the block reduction (MX polynomial iff 2-connected MX polynomial).
-/

namespace MX

variable {k m : ℕ}

/-! ### Concatenation, prefixes and suffixes -/

lemma reach_trans {I : Inst k m} {c₀ c₁ c₂ : Conf k m} {N₁ N₂ : ℕ}
    (h₁ : Reach I c₀ c₁ N₁) (h₂ : Reach I c₁ c₂ N₂) : Reach I c₀ c₂ (N₁ + N₂) := by
  obtain ⟨cf₁, o₁, L₁, hr₁, h01, hL1, hN1⟩ := h₁
  obtain ⟨cf₂, o₂, L₂, hr₂, h02, hL2, hN2⟩ := h₂
  refine ⟨_, _, L₁ + L₂, isRun_glue hr₁ hr₂ (by rw [hL1, h02]), ?_, ?_, ?_⟩
  · simp only [Nat.zero_le, ite_true]; exact h01
  · by_cases h0 : L₂ = 0
    · subst h0
      simp only [Nat.add_zero, le_refl, ite_true]
      rw [hL1, ← hL2, h02]
    · simp only [show ¬ L₁ + L₂ ≤ L₁ by omega, ite_false, Nat.add_sub_cancel_left]
      exact hL2
  · rw [nMoves_glue, hN1, hN2]

lemma reach_prefix {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {a : ℕ} (ha : a ≤ L) :
    Reach I (conf 0) (conf a) (nMoves o a) :=
  ⟨conf, o, a, fun t ht => h t (by omega), rfl, rfl, rfl⟩

lemma reach_suffix {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {a : ℕ} (ha : a ≤ L) :
    Reach I (conf a) (conf L) (nMoves (fun t => o (a + t)) (L - a)) := by
  refine ⟨fun t => conf (a + t), fun t => o (a + t), L - a, ?_, by simp, ?_, rfl⟩
  · intro t ht
    have := h (a + t) (by omega)
    dsimp only
    rw [show a + (t + 1) = a + t + 1 by omega]
    exact this
  · simp only; rw [Nat.add_sub_cancel' ha]

open Classical in
lemma nMoves_split (o : ℕ → Option (Fin k × Fin m)) (a b : ℕ) :
    nMoves o (a + b) = nMoves o a + nMoves (fun t => o (a + t)) b := by
  rw [nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum, Finset.sum_range_add]

/-- Tokens own the states they sit on. -/
lemma owner_conf {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (h0 : ∀ j, I.owner (conf 0 j) = j) :
    ∀ t ≤ L, ∀ j, I.owner (conf t j) = j := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht j
    have hs := h t (by omega)
    cases hot : o t with
    | none => rw [hot] at hs; rw [hs]; exact ih (by omega) j
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hs
      rw [hs.2]
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]; exact hs.1.2.1
      · rw [Function.update_of_ne hji]; exact ih (by omega) j

/-! ### Restricting a stretch of a run to some tokens -/

section Filter

variable (P : Finset (Fin k)) (conf : ℕ → Conf k m) (base : Conf k m) (a : ℕ)

/-- Tokens in `P` follow the run from step `a` on; the others stay at `base`. -/
def fconf (t : ℕ) : Conf k m := fun j => if j ∈ P then conf (a + t) j else base j

/-- Only the moves of tokens in `P` are kept. -/
def fstep (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) : Option (Fin k × Fin m) :=
  match o (a + t) with
  | none => none
  | some (i, s) => if i ∈ P then some (i, s) else none

end Filter

/-- The restricted stretch is a run, provided no kept move enters a twin of a `base` state of a
token outside `P`. -/
lemma filter_run {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (P : Finset (Fin k)) (base : Conf k m) {a n : ℕ} (han : a + n ≤ L)
    (hfree : ∀ t < n, ∀ i s, o (a + t) = some (i, s) → i ∈ P →
      ∀ j, j ∉ P → j ≠ i → I.twin s ≠ some (base j)) :
    IsRun I (fconf P conf base a) (fstep P a o) n := by
  intro t ht
  have hs := h (a + t) (by omega)
  have e1 : a + (t + 1) = a + t + 1 := by omega
  unfold fstep
  cases hot : o (a + t) with
  | none =>
    rw [hot] at hs
    simp only
    funext j; unfold fconf; rw [e1, hs]
  | some st =>
    obtain ⟨i, s⟩ := st
    rw [hot] at hs
    simp only
    by_cases hiP : i ∈ P
    · rw [ite_eq_left_iff.2 (fun hn => absurd hiP hn)]
      simp only
      refine ⟨⟨?_, hs.1.2.1, ?_⟩, ?_⟩
      · unfold fconf; rw [ite_eq_left_iff.2 (fun hn => absurd hiP hn)]; exact hs.1.1
      · intro j hji
        unfold fconf
        by_cases hjP : j ∈ P
        · rw [ite_eq_left_iff.2 (fun hn => absurd hjP hn)]; exact hs.1.2.2 j hji
        · rw [ite_eq_right_iff.2 (fun hc => absurd hc hjP)]
          exact hfree t ht i s hot hiP j hjP hji
      · funext j
        unfold fconf
        rw [e1, hs.2]
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, ite_eq_left_iff.2 (fun hn => absurd hiP hn),
            Function.update_self]
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc hiP)]
      simp only
      funext j
      unfold fconf
      by_cases hjP : j ∈ P
      · have hji : j ≠ i := fun e => hiP (e ▸ hjP)
        rw [ite_eq_left_iff.2 (fun hn => absurd hjP hn), ite_eq_left_iff.2 (fun hn => absurd hjP hn),
          e1, hs.2, Function.update_of_ne hji]
      · rw [ite_eq_right_iff.2 (fun hc => absurd hc hjP), ite_eq_right_iff.2 (fun hc => absurd hc hjP)]

open Classical in
/-- The moves of a stretch split among a partition of the tokens into `S`, `{X}` and the rest. -/
lemma nMoves_partition (o : ℕ → Option (Fin k × Fin m)) (S : Finset (Fin k)) (X : Fin k)
    (hX : X ∉ S) (a n : ℕ) :
    nMoves (fun t => o (a + t)) n =
      nMoves (fstep S a o) n + nMoves (fstep {X} a o) n +
        nMoves (fstep ((Finset.univ \ S).erase X) a o) n := by
  rw [nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold fstep
  cases o (a + t) with
  | none => simp
  | some st =>
    obtain ⟨i, s⟩ := st
    simp only
    by_cases hiS : i ∈ S
    · have hiX : i ≠ X := fun e => hX (e ▸ hiS)
      simp [hiS, hiX]
    · by_cases hiX : i = X
      · subst hiX; simp [hiS]
      · simp [hiS, hiX]

open Classical in
lemma nMoves_fstep_pos (o : ℕ → Option (Fin k × Fin m)) (P : Finset (Fin k)) {a n t : ℕ}
    (ht : t < n) {i : Fin k} {s : Fin m} (hot : o (a + t) = some (i, s)) (hi : i ∈ P) :
    0 < nMoves (fstep P a o) n := by
  unfold nMoves
  apply Finset.card_pos.2
  refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, ?_⟩⟩
  unfold fstep; rw [hot]; simp [hi]

/-! ### The shortcut -/

/-- **Separating-arc shortcut.**  `S` touches the other tokens only through `X ∉ S`.  `X` enters
`h` at step `a₁` from a state whose twin is not owned by `S`; the twin of `h` is owned by `S`; and
`X` enters `h` again at step `r`.  Then there is a cheaper run between the same configurations. -/
theorem sep_shortcut {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (S : Finset (Fin k)) (X : Fin k) (hX : X ∉ S)
    (hS : ∀ s s', I.twin s = some s' → I.owner s ∈ S → I.owner s' ∈ S ∨ I.owner s' = X)
    {a₁ r : ℕ} (har : a₁ < r) (hrL : r < L) {hs : Fin m}
    (ha₁ : o a₁ = some (X, hs)) (hr : o r = some (X, hs))
    (hg : ∀ s', I.twin (conf a₁ X) = some s' → I.owner s' ∉ S)
    (hh : ∀ s', I.twin hs = some s' → I.owner s' ∈ S) :
    ∃ N, Reach I (conf 0) (conf L) N ∧ N < nMoves o L := by
  classical
  have howt := owner_conf h hown
  set n := r - a₁ with hn
  set R : Finset (Fin k) := (Finset.univ \ S).erase X with hR
  have memR : ∀ j, j ∈ R ↔ j ∉ S ∧ j ≠ X := by
    intro j; simp [hR, and_comm]
  -- the two moves of `X`
  have hsa := h a₁ (by omega); rw [ha₁] at hsa
  have hsr := h r hrL; rw [hr] at hsr
  -- tokens other than `X` do not move at steps `a₁` and `r`
  have stay_a : ∀ j, j ≠ X → conf (a₁ + 1) j = conf a₁ j := by
    intro j hj; rw [hsa.2, Function.update_of_ne hj]
  have stay_r : ∀ j, j ≠ X → conf (r + 1) j = conf r j := by
    intro j hj; rw [hsr.2, Function.update_of_ne hj]
  have hXr : conf (r + 1) X = hs := by rw [hsr.2, Function.update_self]
  -- piece B: the `S`-moves of the interval, everybody else at `conf a₁`
  have hB := filter_run h S (conf a₁) (a := a₁ + 1) (n := n) (by omega) (by
    intro t ht i s hot hiS j hjS hji htw
    have hst := h (a₁ + 1 + t) (by omega); rw [hot] at hst
    have hos : I.owner s = i := hst.1.2.1
    have hoj : I.owner (conf a₁ j) = j := howt a₁ (by omega) j
    rcases hS s _ htw (hos ▸ hiS) with h1 | h1
    · exact hjS (hoj ▸ h1)
    · rw [hoj] at h1; subst h1
      exact hg s (hsym _ _ htw) (hos ▸ hiS))
  set cB : Conf k m := fconf S conf (conf a₁) (a₁ + 1) n with hcB
  have hB0 : fconf S conf (conf a₁) (a₁ + 1) 0 = conf a₁ := by
    funext j; unfold fconf
    by_cases hjS : j ∈ S
    · rw [ite_eq_left_iff.2 (fun hn => absurd hjS hn), Nat.add_zero,
        stay_a j (fun e => hX (e ▸ hjS))]
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc hjS)]
  have hcBS : ∀ j ∈ S, cB j = conf (r + 1) j := by
    intro j hj; rw [hcB]; unfold fconf
    rw [ite_eq_left_iff.2 (fun hn => absurd hj hn), show a₁ + 1 + n = r + 1 by omega]
  have hcBn : ∀ j, j ∉ S → cB j = conf a₁ j := by
    intro j hj; rw [hcB]; unfold fconf; rw [ite_eq_right_iff.2 (fun hc => absurd hc hj)]
  have reachB : Reach I (conf a₁) cB (nMoves (fstep S (a₁ + 1) o) n) :=
    ⟨_, _, n, hB, hB0, rfl, rfl⟩
  -- piece C: `X` moves to `h`
  set cC : Conf k m := Function.update cB X hs with hcC
  have reachC : Reach I cB cC 1 := by
    refine ⟨fun t => if t = 0 then cB else cC, fun t => if t = 0 then some (X, hs) else none,
      1, ?_, by simp, by simp, ?_⟩
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [ite_true, show (0 + 1 = 0) = False by simp, ite_false]
      refine ⟨⟨?_, hsa.1.2.1, ?_⟩, rfl⟩
      · rw [hcBn X hX]; exact hsa.1.1
      · intro j hjX htw
        by_cases hjS : j ∈ S
        · rw [hcBS j hjS, stay_r j hjX] at htw
          exact hsr.1.2.2 j hjX htw
        · rw [hcBn j hjS] at htw
          have := hh _ htw
          rw [howt a₁ (by omega) j] at this
          exact hjS this
    · unfold nMoves; rw [show Finset.range 1 = {0} by rfl, Finset.filter_singleton]; simp
  -- piece D: the moves of the remaining tokens in the interval, `S` done, `X` on `h`
  have hD := filter_run h R cC (a := a₁ + 1) (n := n) (by omega) (by
    intro t ht i s hot hiR j hjR hji htw
    have hst := h (a₁ + 1 + t) (by omega); rw [hot] at hst
    have hos : I.owner s = i := hst.1.2.1
    rw [memR] at hiR hjR
    by_cases hjX : j = X
    · subst hjX
      rw [hcC, Function.update_self] at htw
      have := hh s (hsym _ _ htw)
      exact hiR.1 (hos ▸ this)
    · have hjS : j ∈ S := by
        by_contra hjS; exact hjR ⟨hjS, hjX⟩
      rw [hcC, Function.update_of_ne hjX, hcBS j hjS] at htw
      have hoj : I.owner (conf (r + 1) j) = j := howt (r + 1) (by omega) j
      rcases hS _ s (hsym _ _ htw) (by rw [hoj]; exact hjS) with h1 | h1
      · exact hiR.1 (hos ▸ h1)
      · exact hiR.2 (hos ▸ h1))
  have hD0 : fconf R conf cC (a₁ + 1) 0 = cC := by
    funext j; unfold fconf
    by_cases hjR : j ∈ R
    · rw [ite_eq_left_iff.2 (fun hn => absurd hjR hn), Nat.add_zero]
      have hj := (memR j).1 hjR
      rw [stay_a j hj.2, hcC, Function.update_of_ne hj.2, hcBn j hj.1]
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc hjR)]
  have hDn : fconf R conf cC (a₁ + 1) n = conf (r + 1) := by
    funext j; unfold fconf
    by_cases hjR : j ∈ R
    · rw [ite_eq_left_iff.2 (fun hn => absurd hjR hn), show a₁ + 1 + n = r + 1 by omega]
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc hjR)]
      by_cases hjX : j = X
      · subst hjX; rw [hcC, Function.update_self, hXr]
      · have hjS : j ∈ S := by
          by_contra hjS; exact hjR ((memR j).2 ⟨hjS, hjX⟩)
        rw [hcC, Function.update_of_ne hjX, hcBS j hjS]
  have reachD : Reach I cC (conf (r + 1)) (nMoves (fstep R (a₁ + 1) o) n) :=
    ⟨_, _, n, hD, hD0, hDn, rfl⟩
  -- assemble
  have reachA := reach_prefix h (a := a₁) (by omega)
  have reachE := reach_suffix h (a := r + 1) (by omega)
  have hall := reach_trans (reach_trans (reach_trans (reach_trans reachA reachB) reachC) reachD)
    reachE
  refine ⟨_, hall, ?_⟩
  -- counting
  have hone : nMoves (fun t => o (a₁ + t)) 1 = 1 := by
    unfold nMoves; rw [show Finset.range 1 = {0} by rfl, Finset.filter_singleton]; simp [ha₁]
  have c1 : nMoves o L = nMoves o a₁ + nMoves (fun t => o (a₁ + t)) (L - a₁) := by
    have := nMoves_split o a₁ (L - a₁); rwa [show a₁ + (L - a₁) = L by omega] at this
  have c2 : nMoves (fun t => o (a₁ + t)) (L - a₁) =
      1 + nMoves (fun t => o (a₁ + 1 + t)) (L - a₁ - 1) := by
    have := nMoves_split (fun t => o (a₁ + t)) 1 (L - a₁ - 1)
    simp only [show 1 + (L - a₁ - 1) = L - a₁ by omega, hone, ← Nat.add_assoc] at this
    exact this
  have e : ∀ t, a₁ + 1 + (n + t) = r + 1 + t := fun t => by omega
  have c3 : nMoves (fun t => o (a₁ + 1 + t)) (L - a₁ - 1) =
      nMoves (fun t => o (a₁ + 1 + t)) n + nMoves (fun t => o (r + 1 + t)) (L - (r + 1)) := by
    have := nMoves_split (fun t => o (a₁ + 1 + t)) n (L - (r + 1))
    rw [show n + (L - (r + 1)) = L - a₁ - 1 by omega] at this
    simp only [e] at this
    exact this
  have hpart := nMoves_partition o S X hX (a₁ + 1) n
  rw [← hR] at hpart
  have hXpos : 0 < nMoves (fstep {X} (a₁ + 1) o) n :=
    nMoves_fstep_pos o {X} (t := r - (a₁ + 1)) (by omega)
      (by rw [show a₁ + 1 + (r - (a₁ + 1)) = r by omega]; exact hr) (Finset.mem_singleton_self X)
  omega

/-- **Separating-arc lemma.**  In a cheapest run, after `X` enters `h` by a separating arc it never
enters `h` again. -/
theorem sep_no_return {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (S : Finset (Fin k)) (X : Fin k) (hX : X ∉ S)
    (hS : ∀ s s', I.twin s = some s' → I.owner s ∈ S → I.owner s' ∈ S ∨ I.owner s' = X)
    {a₁ r : ℕ} (har : a₁ < r) (hrL : r < L) {hs : Fin m}
    (ha₁ : o a₁ = some (X, hs))
    (hg : ∀ s', I.twin (conf a₁ X) = some s' → I.owner s' ∉ S)
    (hh : ∀ s', I.twin hs = some s' → I.owner s' ∈ S) :
    o r ≠ some (X, hs) := by
  intro hr
  obtain ⟨N, hN, hlt⟩ := sep_shortcut h.1 hown hsym S X hX hS har hrL ha₁ hr hg hh
  have := h.2 N hN
  omega

end MX

namespace MX

variable {k m : ℕ}

/-- **Two-block shortcut** (generalised separating-arc lemma, HANDOFF §35).  `X` enters `hs` at
step `a₁` and again at step `r`.  Split the other tokens into `S` and the rest.  Run the `S`-moves
of the steps `a₁ + 1, …, r` first (everybody else frozen at time `a₁`, `X` still on its old state),
then `X`'s move into `hs`, then the remaining moves of those steps (`S` frozen at time `r + 1`, `X`
on `hs`).  This is a cheaper run as soon as
* (C1) no `S`-move of the interval enters the twin of the time-`a₁` state of a token outside `S`;
* (C2) no other move of the interval enters the twin of the time-`(r+1)` state of an `S`-token, or
  the twin of `hs`. -/
theorem two_block_shortcut {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (S : Finset (Fin k)) (X : Fin k) (hX : X ∉ S)
    {a₁ r : ℕ} (har : a₁ < r) (hrL : r < L) {hs : Fin m}
    (ha₁ : o a₁ = some (X, hs)) (hr : o r = some (X, hs))
    (hC1 : ∀ t, a₁ < t → t ≤ r → ∀ i s, o t = some (i, s) → i ∈ S →
      ∀ j, j ∉ S → j ≠ i → I.twin s ≠ some (conf a₁ j))
    (hC2 : ∀ t, a₁ < t → t ≤ r → ∀ i s, o t = some (i, s) → i ∉ S → i ≠ X →
      (∀ j ∈ S, I.twin s ≠ some (conf (r + 1) j)) ∧ I.twin s ≠ some hs) :
    ∃ N, Reach I (conf 0) (conf L) N ∧ N < nMoves o L := by
  classical
  set n := r - a₁ with hn
  set R : Finset (Fin k) := (Finset.univ \ S).erase X with hR
  have memR : ∀ j, j ∈ R ↔ j ∉ S ∧ j ≠ X := by
    intro j; simp [hR, and_comm]
  have hsa := h a₁ (by omega); rw [ha₁] at hsa
  have hsr := h r hrL; rw [hr] at hsr
  have stay_a : ∀ j, j ≠ X → conf (a₁ + 1) j = conf a₁ j := by
    intro j hj; rw [hsa.2, Function.update_of_ne hj]
  have stay_r : ∀ j, j ≠ X → conf (r + 1) j = conf r j := by
    intro j hj; rw [hsr.2, Function.update_of_ne hj]
  have hXr : conf (r + 1) X = hs := by rw [hsr.2, Function.update_self]
  have hB := filter_run h S (conf a₁) (a := a₁ + 1) (n := n) (by omega) (by
    intro t ht i s hot hiS j hjS hji
    exact hC1 (a₁ + 1 + t) (by omega) (by omega) i s hot hiS j hjS hji)
  set cB : Conf k m := fconf S conf (conf a₁) (a₁ + 1) n with hcB
  have hB0 : fconf S conf (conf a₁) (a₁ + 1) 0 = conf a₁ := by
    funext j; unfold fconf
    by_cases hjS : j ∈ S
    · rw [ite_eq_left_iff.2 (fun hn => absurd hjS hn), Nat.add_zero,
        stay_a j (fun e => hX (e ▸ hjS))]
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc hjS)]
  have hcBS : ∀ j ∈ S, cB j = conf (r + 1) j := by
    intro j hj; rw [hcB]; unfold fconf
    rw [ite_eq_left_iff.2 (fun hn => absurd hj hn), show a₁ + 1 + n = r + 1 by omega]
  have hcBn : ∀ j, j ∉ S → cB j = conf a₁ j := by
    intro j hj; rw [hcB]; unfold fconf; rw [ite_eq_right_iff.2 (fun hc => absurd hc hj)]
  have reachB : Reach I (conf a₁) cB (nMoves (fstep S (a₁ + 1) o) n) :=
    ⟨_, _, n, hB, hB0, rfl, rfl⟩
  set cC : Conf k m := Function.update cB X hs with hcC
  have reachC : Reach I cB cC 1 := by
    refine ⟨fun t => if t = 0 then cB else cC, fun t => if t = 0 then some (X, hs) else none,
      1, ?_, by simp, by simp, ?_⟩
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [ite_true, show (0 + 1 = 0) = False by simp, ite_false]
      refine ⟨⟨?_, hsa.1.2.1, ?_⟩, rfl⟩
      · rw [hcBn X hX]; exact hsa.1.1
      · intro j hjX htw
        by_cases hjS : j ∈ S
        · rw [hcBS j hjS, stay_r j hjX] at htw
          exact hsr.1.2.2 j hjX htw
        · rw [hcBn j hjS] at htw
          exact hsa.1.2.2 j hjX htw
    · unfold nMoves; rw [show Finset.range 1 = {0} by rfl, Finset.filter_singleton]; simp
  have hD := filter_run h R cC (a := a₁ + 1) (n := n) (by omega) (by
    intro t ht i s hot hiR j hjR hji htw
    rw [memR] at hiR hjR
    have hc := hC2 (a₁ + 1 + t) (by omega) (by omega) i s hot hiR.1 hiR.2
    by_cases hjX : j = X
    · subst hjX
      rw [hcC, Function.update_self] at htw
      exact hc.2 htw
    · have hjS : j ∈ S := by
        by_contra hjS; exact hjR ⟨hjS, hjX⟩
      rw [hcC, Function.update_of_ne hjX, hcBS j hjS] at htw
      exact hc.1 j hjS htw)
  have hD0 : fconf R conf cC (a₁ + 1) 0 = cC := by
    funext j; unfold fconf
    by_cases hjR : j ∈ R
    · rw [ite_eq_left_iff.2 (fun hn => absurd hjR hn), Nat.add_zero]
      have hj := (memR j).1 hjR
      rw [stay_a j hj.2, hcC, Function.update_of_ne hj.2, hcBn j hj.1]
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc hjR)]
  have hDn : fconf R conf cC (a₁ + 1) n = conf (r + 1) := by
    funext j; unfold fconf
    by_cases hjR : j ∈ R
    · rw [ite_eq_left_iff.2 (fun hn => absurd hjR hn), show a₁ + 1 + n = r + 1 by omega]
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc hjR)]
      by_cases hjX : j = X
      · subst hjX; rw [hcC, Function.update_self, hXr]
      · have hjS : j ∈ S := by
          by_contra hjS; exact hjR ((memR j).2 ⟨hjS, hjX⟩)
        rw [hcC, Function.update_of_ne hjX, hcBS j hjS]
  have reachD : Reach I cC (conf (r + 1)) (nMoves (fstep R (a₁ + 1) o) n) :=
    ⟨_, _, n, hD, hD0, hDn, rfl⟩
  have reachA := reach_prefix h (a := a₁) (by omega)
  have reachE := reach_suffix h (a := r + 1) (by omega)
  have hall := reach_trans (reach_trans (reach_trans (reach_trans reachA reachB) reachC) reachD)
    reachE
  refine ⟨_, hall, ?_⟩
  have hone : nMoves (fun t => o (a₁ + t)) 1 = 1 := by
    unfold nMoves; rw [show Finset.range 1 = {0} by rfl, Finset.filter_singleton]; simp [ha₁]
  have c1 : nMoves o L = nMoves o a₁ + nMoves (fun t => o (a₁ + t)) (L - a₁) := by
    have := nMoves_split o a₁ (L - a₁); rwa [show a₁ + (L - a₁) = L by omega] at this
  have c2 : nMoves (fun t => o (a₁ + t)) (L - a₁) =
      1 + nMoves (fun t => o (a₁ + 1 + t)) (L - a₁ - 1) := by
    have := nMoves_split (fun t => o (a₁ + t)) 1 (L - a₁ - 1)
    simp only [show 1 + (L - a₁ - 1) = L - a₁ by omega, hone, ← Nat.add_assoc] at this
    exact this
  have e : ∀ t, a₁ + 1 + (n + t) = r + 1 + t := fun t => by omega
  have c3 : nMoves (fun t => o (a₁ + 1 + t)) (L - a₁ - 1) =
      nMoves (fun t => o (a₁ + 1 + t)) n + nMoves (fun t => o (r + 1 + t)) (L - (r + 1)) := by
    have := nMoves_split (fun t => o (a₁ + 1 + t)) n (L - (r + 1))
    rw [show n + (L - (r + 1)) = L - a₁ - 1 by omega] at this
    simp only [e] at this
    exact this
  have hpart := nMoves_partition o S X hX (a₁ + 1) n
  rw [← hR] at hpart
  have hXpos : 0 < nMoves (fstep {X} (a₁ + 1) o) n :=
    nMoves_fstep_pos o {X} (t := r - (a₁ + 1)) (by omega)
      (by rw [show a₁ + 1 + (r - (a₁ + 1)) = r by omega]; exact hr) (Finset.mem_singleton_self X)
  omega

/-- In a cheapest run every two-block split of every lap is blocked. -/
theorem two_block_blocked {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) (S : Finset (Fin k)) (X : Fin k) (hX : X ∉ S)
    {a₁ r : ℕ} (har : a₁ < r) (hrL : r < L) {hs : Fin m}
    (ha₁ : o a₁ = some (X, hs)) (hr : o r = some (X, hs))
    (hC1 : ∀ t, a₁ < t → t ≤ r → ∀ i s, o t = some (i, s) → i ∈ S →
      ∀ j, j ∉ S → j ≠ i → I.twin s ≠ some (conf a₁ j))
    (hC2 : ∀ t, a₁ < t → t ≤ r → ∀ i s, o t = some (i, s) → i ∉ S → i ≠ X →
      (∀ j ∈ S, I.twin s ≠ some (conf (r + 1) j)) ∧ I.twin s ≠ some hs) : False := by
  obtain ⟨N, hN, hlt⟩ := two_block_shortcut h.1 S X hX har hrL ha₁ hr hC1 hC2
  have := h.2 N hN
  omega

end MX
