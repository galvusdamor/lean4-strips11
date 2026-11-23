import StripsOneOne.Pieces
import Mathlib.Tactic.Ring

/-!
# Theorem K

`exitAt ss k l` is the effect of the last move out of `l` before time `k`.  A step is an *event*
if it is a split, the first move out of its precondition, or a *literal-level choice change* (a
move out of `l` to another literal than the previous move out of `l`).  Between events every
literal keeps its exit, so `piece_bound` applies:

    ss.length ≤ (#events + 1) * (Q n + 1),   Q n = n·2n + (n·2n + 1)·(2n)².
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- The exit of `l` before time `k`: the effect of the last move out of `l` among the first `k`
steps. -/
def exitAt (ss : List (Step n)) : ℕ → Lit n → Option (Lit n)
  | 0, _ => none
  | k + 1, l =>
    match ss[k]? with
    | some st => if st.split = false ∧ st.act.pre = l then some st.act.eff else exitAt ss k l
    | none => exitAt ss k l

lemma exitAt_succ {ss : List (Step n)} {k : ℕ} (hk : k < ss.length) (l : Lit n) :
    exitAt ss (k + 1) l =
      if ss[k].split = false ∧ ss[k].act.pre = l then some ss[k].act.eff else exitAt ss k l := by
  simp only [exitAt, getElem?_some hk]

/-- Exits come from actions of the run. -/
lemma exitAt_act {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (hrun : TGRun T P ss Q) :
    ∀ k, k ≤ ss.length → ∀ l m, exitAt ss k l = some m → (⟨l, m⟩ : Act n) ∈ T.acts := by
  intro k
  induction k with
  | zero => intro _ l m h; simp [exitAt] at h
  | succ k ih =>
    intro hk l m h
    rw [exitAt_succ (by omega)] at h
    split_ifs at h with hc
    · cases h
      have := (valid_conf hrun k (by omega)).1
      rw [← hc.2]; exact this
    · exact ih (by omega) l m h

open Classical in
/-- A step is an event: a split, a first move out of its precondition, or a choice change. -/
def IsEvent (ss : List (Step n)) (k : ℕ) : Prop :=
  ∃ hk : k < ss.length, ss[k].split = true ∨ exitAt ss k ss[k].act.pre ≠ some ss[k].act.eff

open Classical in
/-- The number of events. -/
noncomputable def numEvents (ss : List (Step n)) : ℕ :=
  ((Finset.range ss.length).filter (IsEvent ss)).card

/-- Step `k` is a literal-level choice change (as a `Bool`). -/
def isChange (ss : List (Step n)) (k : ℕ) : Bool :=
  if hk : k < ss.length then
    ss[k].split == false &&
      (match exitAt ss k ss[k].act.pre with
        | some e => e != ss[k].act.eff
        | none => false)
  else false

lemma isChange_iff {ss : List (Step n)} {k : ℕ} : isChange ss k = true ↔
    ∃ hk : k < ss.length, ss[k].split = false ∧ ∃ e, exitAt ss k ss[k].act.pre = some e ∧
      e ≠ ss[k].act.eff := by
  unfold isChange
  by_cases hk : k < ss.length
  · simp only [hk, dite_true, Bool.and_eq_true, beq_iff_eq, exists_true_left]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      cases he : exitAt ss k ss[k].act.pre with
      | none => rw [he] at h2; simp at h2
      | some e => rw [he] at h2; exact ⟨e, rfl, by simpa using h2⟩
    · rintro ⟨h1, e, he, hne⟩
      exact ⟨h1, by rw [he]; simpa using hne⟩
  · simp [hk]

/-- The number of literal-level choice changes. -/
def choiceChanges (ss : List (Step n)) : ℕ :=
  ((Finset.range ss.length).filter (fun k => isChange ss k = true)).card

/-- `choiceChanges` vanishes if every move keeps the previous exit of its precondition. -/
lemma choiceChanges_eq_zero_of {ss : List (Step n)}
    (h : ∀ k (hk : k < ss.length), ss[k].split = false → ∀ e,
      exitAt ss k ss[k].act.pre = some e → e = ss[k].act.eff) : choiceChanges ss = 0 := by
  unfold choiceChanges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hc
  obtain ⟨hk, hs, e, he, hne⟩ := isChange_iff.1 hc
  exact hne (h k hk hs e he)

/-- The bound for one piece. -/
def Q (n : ℕ) : ℕ := n * (2 * n) + (n * (2 * n) + 1) * ((2 * n) * (2 * n))

/-- Between events the exit function is constant. -/
lemma exitAt_const {ss : List (Step n)} {a b : ℕ} (hb : b ≤ ss.length)
    (hno : ∀ k, a ≤ k → k < b → ¬ IsEvent ss k) :
    ∀ k, a ≤ k → k ≤ b → ∀ l, exitAt ss k l = exitAt ss a l := by
  intro k hk1 hk2
  induction k, hk1 using Nat.le_induction with
  | base => intro l; rfl
  | succ k hk ih =>
    intro l
    have hkL : k < ss.length := by omega
    rw [exitAt_succ hkL]
    split_ifs with hc
    · have hne := hno k hk (by omega)
      simp only [IsEvent, not_exists, not_or, not_not] at hne
      obtain ⟨_, he⟩ := hne hkL
      rw [← ih (by omega) l, ← hc.2, he]
    · exact ih (by omega) l

/-- **Theorem K** (formal version, without self-flips): a shortest solution has length at most
`(#events + 1) * (Q n + 1)`. -/
theorem theoremK_events {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) :
    ss.length ≤ (numEvents ss + 1) * (Q n + 1) := by
  classical
  have hrun := h.1.2
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  -- events in a suffix
  let ev : ℕ → ℕ := fun a => ((Finset.Ico a ss.length).filter (IsEvent ss)).card
  have key : ∀ d a, ss.length - a = d → a ≤ ss.length → ss.length - a ≤ (ev a + 1) * (Q n + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro a hd ha
    -- the piece starting at `a`
    have hpiece : ∀ b, a ≤ b → b ≤ ss.length → (∀ k, a ≤ k → k < b → ¬ IsEvent ss k) →
        b - a ≤ Q n := by
      intro b hab hb hno
      have hF := exitAt_const hb hno
      have hflipF : ∀ l m, exitAt ss a l = some m → l.var ≠ m.var :=
        fun l m hm => hflip _ (exitAt_act hrun a ha l m hm)
      refine (piece_bound h hflipF (n * (2 * n)) a b hab hb ?_ ?_).trans le_rfl
      · intro k hk h1 h2
        have hne := hno k h1 h2
        simp only [IsEvent, not_exists, not_or, not_not] at hne
        obtain ⟨hs, he⟩ := hne hk
        refine ⟨by simpa using hs, ?_⟩
        rw [← hF k h1 (by omega)]; exact he
      · calc ∑ x ∈ conf P₀ ss a, tailPot (exitAt ss a) x
            ≤ ∑ _x ∈ conf P₀ ss a, 2 * n := Finset.sum_le_sum (fun x _ => tailPot_le _ x)
          _ = (conf P₀ ss a).card * (2 * n) := by simp
          _ ≤ n * (2 * n) := Nat.mul_le_mul_right _ (card_le_of_consistent (hcons a ha))
    by_cases hex : ∃ e, a ≤ e ∧ e < ss.length ∧ IsEvent ss e
    · set e := Nat.find hex
      obtain ⟨hae, heL, hev⟩ := Nat.find_spec hex
      have hp := hpiece e hae (by omega) (fun k h1 h2 hk => Nat.find_min hex h2 ⟨h1, by omega, hk⟩)
      have hrest := ih (ss.length - (e + 1)) (by omega) (e + 1) rfl (by omega)
      have hev' : ev a = ev (e + 1) + 1 := by
        have hsplit : Finset.Ico a ss.length = Finset.Ico a (e + 1) ∪ Finset.Ico (e + 1) ss.length := by
          rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
        have hfirst : (Finset.Ico a (e + 1)).filter (IsEvent ss) = {e} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            by_contra hke
            exact Nat.find_min hex (show k < e by omega) ⟨h1, by omega, h3⟩
          · rintro rfl; exact ⟨⟨hae, by omega⟩, hev⟩
        simp only [ev, hsplit, Finset.filter_union]
        rw [Finset.card_union_of_disjoint, hfirst, Finset.card_singleton, Nat.add_comm]
        exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
      rw [hev']
      have : ss.length - a = (e - a) + 1 + (ss.length - (e + 1)) := by omega
      rw [this]
      calc (e - a) + 1 + (ss.length - (e + 1))
          ≤ Q n + 1 + (ev (e + 1) + 1) * (Q n + 1) := by omega
        _ = (ev (e + 1) + 1 + 1) * (Q n + 1) := by ring
    · have hp := hpiece ss.length ha le_rfl (fun k h1 h2 hk => hex ⟨k, h1, h2, hk⟩)
      calc ss.length - a ≤ Q n := hp
        _ ≤ (ev a + 1) * (Q n + 1) := by nlinarith
  have := key ss.length 0 (by simp) (by omega)
  simp only [Nat.sub_zero] at this
  have hev0 : ev 0 = numEvents ss := by
    simp only [ev, numEvents, Finset.range_eq_Ico]
  rw [hev0] at this
  exact this

/-! ### Counting events -/

/-- Once a literal has been left, it keeps an exit. -/
lemma exitAt_isSome_mono {ss : List (Step n)} {l : Lit n} {k : ℕ} (hk : (exitAt ss k l).isSome) :
    ∀ k', k ≤ k' → (exitAt ss k' l).isSome := by
  intro k' hk'
  induction k', hk' using Nat.le_induction with
  | base => exact hk
  | succ k' _ ih =>
    unfold exitAt
    split
    · split_ifs <;> simp_all
    · exact ih

/-- The number of tokens grows by one at each split and is unchanged by moves. -/
lemma card_conf {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (hrun : TGRun T P ss Q) :
    ∀ k ≤ ss.length, (conf P ss k).card =
      P.card + ((Finset.range k).filter (fun j => ∃ hj : j < ss.length, ss[j].split = true)).card := by
  classical
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkL : k < ss.length := by omega
    have hval := (valid_conf hrun k hkL).2
    have hc := ih (by omega)
    rw [conf_succ P ss k hkL, Step.next, Finset.card_insert_of_notMem (Step.eff_notMem_base hval),
      Finset.range_add_one, Finset.filter_insert]
    by_cases hs : ss[k].split = true
    · have hb : ss[k].base (conf P ss k) = conf P ss k := by simp [Step.base, hs]
      rw [hb, if_pos ⟨hkL, hs⟩, Finset.card_insert_of_notMem (by simp)]
      omega
    · have hb : ss[k].base (conf P ss k) = (conf P ss k).erase ss[k].act.pre := by
        simp [Step.base, hs]
      have hpos := Finset.card_pos.2 ⟨_, hval.1⟩
      rw [hb, Finset.card_erase_of_mem hval.1, if_neg (by rintro ⟨_, h⟩; exact hs h)]
      omega

/-- **Event count**: at most `n` splits, at most `2n` first departures, plus the choice changes. -/
theorem numEvents_le {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss) :
    numEvents ss ≤ n + 2 * n + choiceChanges ss := by
  classical
  have hrun := h.1.2
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  set R := Finset.range ss.length
  let Sp := R.filter (fun j => ∃ hj : j < ss.length, ss[j].split = true)
  let Fd := R.filter (fun j => ∃ hj : j < ss.length, ss[j].split = false ∧ exitAt ss j ss[j].act.pre = none)
  let Ch := R.filter (fun k => isChange ss k = true)
  have hsub : R.filter (IsEvent ss) ⊆ Sp ∪ Fd ∪ Ch := by
    intro k hk
    simp only [Finset.mem_filter, IsEvent] at hk
    obtain ⟨hkR, hkL, hev⟩ := hk
    simp only [Finset.mem_union, Finset.mem_filter, Sp, Fd, Ch]
    by_cases hs : ss[k].split = true
    · exact Or.inl (Or.inl ⟨hkR, hkL, hs⟩)
    · have hs' : ss[k].split = false := by simpa using hs
      have hne : exitAt ss k ss[k].act.pre ≠ some ss[k].act.eff := hev.resolve_left hs
      cases hx : exitAt ss k ss[k].act.pre with
      | none => exact Or.inl (Or.inr ⟨hkR, hkL, hs', hx⟩)
      | some e =>
        exact Or.inr ⟨hkR, isChange_iff.2 ⟨hkL, hs', e, hx, fun he => hne (by rw [hx, he])⟩⟩
  have hSp : Sp.card ≤ n := by
    have h1 := card_conf hrun ss.length le_rfl
    have h2 := card_le_of_consistent (hcons ss.length le_rfl)
    change ((Finset.range ss.length).filter _).card ≤ n
    omega
  have hFd : Fd.card ≤ 2 * n := by
    by_cases hFne : Fd.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hFne
      have hj₀L : j₀ < ss.length := by
        simp only [Fd, Finset.mem_filter] at hj₀; exact hj₀.2.1
      let l₀ : Lit n := ss[j₀].act.pre
      have : Fd.card ≤ (Finset.univ : Finset (Lit n)).card := by
        apply Finset.card_le_card_of_injOn (fun j => if hj : j < ss.length then ss[j].act.pre else l₀)
        · intro _ _; exact Finset.mem_univ _
        · intro j hj j' hj' heq
          simp only [Finset.coe_filter, Fd, Set.mem_setOf_eq] at hj hj'
          obtain ⟨_, hjL, hjs, hje⟩ := hj
          obtain ⟨_, hjL', hjs', hje'⟩ := hj'
          simp only [hjL, hjL', dite_true] at heq
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have h1 : (exitAt ss (j + 1) ss[j].act.pre).isSome := by
              rw [exitAt_succ hjL]; simp [hjs]
            have := exitAt_isSome_mono h1 j' (by omega)
            rw [heq, hje'] at this; simp at this
          · have h1 : (exitAt ss (j' + 1) ss[j'].act.pre).isSome := by
              rw [exitAt_succ hjL']; simp [hjs']
            have := exitAt_isSome_mono h1 j (by omega)
            rw [← heq, hje] at this; simp at this
      simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using this
    · rw [Finset.not_nonempty_iff_eq_empty.1 hFne]; simp
  have hCh : Ch.card = choiceChanges ss := rfl
  calc numEvents ss ≤ (Sp ∪ Fd ∪ Ch).card := Finset.card_le_card hsub
    _ ≤ Sp.card + Fd.card + Ch.card := by
        refine (Finset.card_union_le _ _).trans ?_
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ n + 2 * n + choiceChanges ss := by omega

/-- **Theorem K** (formal, without self-flips).  A shortest STRIPS-1-1 token-game solution has
length at most `(3n + C + 1) · (Q n + 1)`, where `C` is the number of literal-level choice
changes and `Q n = O(n⁴)`. -/
theorem theoremK {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    (hflip : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) :
    ss.length ≤ (3 * n + choiceChanges ss + 1) * (Q n + 1) := by
  have h1 := theoremK_events h hflip
  have h2 := numEvents_le h
  calc ss.length ≤ (numEvents ss + 1) * (Q n + 1) := h1
    _ ≤ (3 * n + choiceChanges ss + 1) * (Q n + 1) := Nat.mul_le_mul_right _ (by omega)

end STRIPS.OneOne
