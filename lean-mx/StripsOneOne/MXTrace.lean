import StripsOneOne.MXWindow
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Re-linearising MX runs: cuts (HANDOFF.md §33)

Two moves `t < t'` of a run *depend* (`Dep`) if they belong to the same token, if the later one
enters the twin of the state the earlier one leaves, or if the earlier one enters the twin of the
state the later one enters.  A set `S` of times is a *downset* if it contains the dependency
predecessors of its elements.  The configuration *after `S`* (`posAfter`) puts every token on the
target of its last move in `S`.

**Cut lemma** (`run_between`): for downsets `B ⊆ C` there is a run with stutters from the
configuration after `B` to the configuration after `C` whose moves are those of `C \ B`.  Gluing
such runs re-linearises a run through any chain of cuts; with `closed_no_repeat` this forbids a
closed configuration at two nested cuts (`closed_no_repeat_cut`).
-/

namespace MX

variable {k m : ℕ}

section Trace

variable (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))

/-- Dependency between the moves at times `t < t'`. -/
def Dep (t t' : ℕ) : Prop :=
  t < t' ∧ ∃ i s i' s', o t = some (i, s) ∧ o t' = some (i', s') ∧
    (i = i' ∨ I.twin s' = some (conf t i) ∨ I.twin s = some s')

/-- `S` contains the dependency predecessors of its elements. -/
def Down (S : Finset ℕ) : Prop := ∀ t' ∈ S, ∀ t, Dep I conf o t t' → t ∈ S

open Classical in
/-- The moves of `z` in `S`. -/
noncomputable def movesIn (S : Finset ℕ) (z : Fin k) : Finset ℕ :=
  S.filter (fun t => ∃ s, o t = some (z, s))

open Classical in
/-- The configuration after the moves in `S`. -/
noncomputable def posAfter (S : Finset ℕ) : Conf k m := fun z =>
  if h : (movesIn o S z).Nonempty then conf ((movesIn o S z).max' h + 1) z else conf 0 z

end Trace

/-- A token keeps its state while it does not move. -/
lemma conf_const {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {z : Fin k} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (hno : ∀ t, a ≤ t → t < b → ∀ s, o t ≠ some (z, s)) : conf b z = conf a z := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [run_other h (by omega) (fun s => hno b hab (by omega) s)]
    exact ih (by omega) (fun t h1 h2 s => hno t h1 (by omega) s)

/-- If `S` contains exactly the moves of `z` before `t`, then after `S` the token `z` is where it
is at time `t`. -/
lemma posAfter_eq {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {S : Finset ℕ} {z : Fin k} {t : ℕ} (htL : t ≤ L)
    (hlt : ∀ u ∈ movesIn o S z, u < t) (hall : ∀ u < t, ∀ s, o u = some (z, s) → u ∈ S) :
    posAfter conf o S z = conf t z := by
  classical
  unfold posAfter
  split_ifs with hne
  · set r := (movesIn o S z).max' hne
    have hr : r < t := hlt r ((movesIn o S z).max'_mem hne)
    symm
    apply conf_const h (by omega) htL
    intro u hu1 hu2 s hu
    have huS : u ∈ movesIn o S z := by
      simp only [movesIn, Finset.mem_filter]; exact ⟨hall u hu2 s hu, s, hu⟩
    have := (movesIn o S z).le_max' u huS
    omega
  · symm
    apply conf_const h (by omega) htL
    intro u _ hu2 s hu
    exact hne ⟨u, by simp only [movesIn, Finset.mem_filter]; exact ⟨hall u hu2 s hu, s, hu⟩⟩

/-- Adding a non-move does not change the configuration after a set. -/
lemma posAfter_insert_none {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {S : Finset ℕ}
    {t : ℕ} (hot : o t = none) : posAfter conf o (insert t S) = posAfter conf o S := by
  classical
  have : ∀ z, movesIn o (insert t S) z = movesIn o S z := by
    intro z; unfold movesIn
    rw [Finset.filter_insert, ite_eq_right_iff.2 (fun h => absurd h (by rw [hot]; simp))]
  funext z; unfold posAfter; simp only [this]

/-- **Core step of the cut lemma.**  If `S` is a downset, `t ∉ S` a move all of whose dependency
predecessors lie in `S`, then the move is allowed after `S` and leads to the configuration after
`insert t S`. -/
theorem posAfter_step {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) {S : Finset ℕ}
    (hSL : ∀ u ∈ S, u < L) (hdown : Down I conf o S) {t : ℕ} (ht : t < L) (htS : t ∉ S)
    (hpred : ∀ u, Dep I conf o u t → u ∈ S) {i : Fin k} {s : Fin m} (hot : o t = some (i, s)) :
    I.CanMove (posAfter conf o S) i s ∧
      posAfter conf o (insert t S) = Function.update (posAfter conf o S) i s := by
  classical
  have hmv := h t ht
  rw [hot] at hmv
  -- the moves of `i` in `S` are exactly those before `t`
  have hi_lt : ∀ u ∈ movesIn o S i, u < t := by
    intro u hu
    simp only [movesIn, Finset.mem_filter] at hu
    obtain ⟨huS, s', hu'⟩ := hu
    rcases lt_trichotomy u t with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd huS htS
    · exact absurd (hdown u huS t ⟨h1, i, s, i, s', hot, hu', Or.inl rfl⟩) htS
  have hi_all : ∀ u < t, ∀ s', o u = some (i, s') → u ∈ S :=
    fun u hu s' hu' => hpred u ⟨hu, i, s', i, s, hu', hot, Or.inl rfl⟩
  have hposi : posAfter conf o S i = conf t i := posAfter_eq h ht.le hi_lt hi_all
  refine ⟨⟨by rw [hposi]; exact hmv.1.1, hmv.1.2.1, ?_⟩, ?_⟩
  · intro j hji htw
    -- where is `j` after `S`?
    by_cases hlate : ∃ u ∈ movesIn o S j, t < u
    · -- `j` has a move in `S` after `t`: it sits on the target of its last one
      have hne : (movesIn o S j).Nonempty := by obtain ⟨u, hu, _⟩ := hlate; exact ⟨u, hu⟩
      obtain ⟨r, hrdef⟩ : ∃ r, (movesIn o S j).max' hne = r := ⟨_, rfl⟩
      have hrS := (movesIn o S j).max'_mem hne
      rw [hrdef] at hrS
      have hrt : t < r := by
        obtain ⟨u, hu, htu⟩ := hlate
        exact lt_of_lt_of_le htu (hrdef ▸ (movesIn o S j).le_max' u hu)
      simp only [movesIn, Finset.mem_filter] at hrS
      obtain ⟨hrS', s', hr'⟩ := hrS
      have hrL : r < L := hSL r hrS'
      have hpos : posAfter conf o S j = s' := by
        unfold posAfter; rw [dite_eq_left_of_eq_true (eq_true hne), hrdef]
        have := h r hrL; rw [hr'] at this; rw [this.2, Function.update_self]
      rw [hpos] at htw
      exact htS (hdown r hrS' t ⟨hrt, i, s, j, s', hot, hr', Or.inr (Or.inr htw)⟩)
    · push Not at hlate
      have hj_lt : ∀ u ∈ movesIn o S j, u < t := by
        intro u hu
        rcases lt_or_ge u t with h1 | h1
        · exact h1
        · rcases eq_or_lt_of_le h1 with h2 | h2
          · subst h2
            simp only [movesIn, Finset.mem_filter] at hu
            obtain ⟨_, s', hu'⟩ := hu
            rw [hot] at hu'
            exact absurd (Prod.ext_iff.1 (Option.some_inj.1 hu')).1 (Ne.symm hji)
          · exact absurd (hlate u hu) (by omega)
      by_cases hall : ∀ u < t, ∀ s', o u = some (j, s') → u ∈ S
      · rw [posAfter_eq h ht.le hj_lt hall] at htw
        exact hmv.1.2.2 j hji htw
      · -- the first move of `j` outside `S` comes before `t`
        push Not at hall
        have hex : ∃ u, u < t ∧ ∃ s', o u = some (j, s') ∧ u ∉ S := by
          obtain ⟨u, hu, s', hu', huS⟩ := hall; exact ⟨u, hu, s', hu', huS⟩
        set u := Nat.find hex
        obtain ⟨hut, s', hu', huS⟩ := Nat.find_spec hex
        have hmin : ∀ v < u, ∀ s'', o v = some (j, s'') → v ∈ S := by
          intro v hv s'' hv'
          by_contra hvS
          exact Nat.find_min hex hv ⟨by omega, s'', hv', hvS⟩
        have hj_lt' : ∀ v ∈ movesIn o S j, v < u := by
          intro v hv
          simp only [movesIn, Finset.mem_filter] at hv
          obtain ⟨hvS, s'', hv'⟩ := hv
          rcases lt_trichotomy v u with h1 | h1 | h1
          · exact h1
          · rw [h1] at hvS; exact absurd hvS huS
          · exact absurd (hdown v hvS u ⟨h1, j, s', j, s'', hu', hv', Or.inl rfl⟩) huS
        rw [posAfter_eq h (by omega) hj_lt' hmin] at htw
        exact huS (hpred u ⟨hut, j, s', i, s, hu', hot, Or.inr (Or.inl htw)⟩)
  · funext z
    by_cases hzi : z = i
    · subst hzi
      rw [Function.update_self]
      have hne : (movesIn o (insert t S) z).Nonempty :=
        ⟨t, by simp [movesIn, hot]⟩
      have hmax : (movesIn o (insert t S) z).max' hne = t := by
        apply le_antisymm
        · apply Finset.max'_le
          intro u hu
          simp only [movesIn, Finset.mem_filter, Finset.mem_insert] at hu
          obtain ⟨hu1, s', hu'⟩ := hu
          rcases hu1 with rfl | hu1
          · exact le_rfl
          · exact (hi_lt u (by simp only [movesIn, Finset.mem_filter]; exact ⟨hu1, s', hu'⟩)).le
        · exact (movesIn o (insert t S) z).le_max' t
            (by simp [movesIn, hot])
      unfold posAfter
      rw [dite_eq_left_of_eq_true (eq_true hne), hmax, hmv.2, Function.update_self]
    · rw [Function.update_of_ne hzi]
      have : movesIn o (insert t S) z = movesIn o S z := by
        unfold movesIn
        have hn : ¬ ∃ s', o t = some (z, s') := by
          rintro ⟨s', hs'⟩; rw [hot] at hs'
          exact hzi (Prod.ext_iff.1 (Option.some_inj.1 hs')).1.symm
        rw [Finset.filter_insert, ite_eq_right_iff.2 (fun h => absurd h hn)]
      unfold posAfter; simp only [this]

/-- **Cut lemma.**  For downsets `B ⊆ C` of times before `L`, the moves of `C \ B`, in their
original order, form a run with stutters from the configuration after `B` to the one after `C`. -/
theorem run_between {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {B C : Finset ℕ} (hBC : B ⊆ C) (hCL : ∀ u ∈ C, u < L)
    (hB : Down I conf o B) (hC : Down I conf o C) :
    ∃ conf' o', IsRun I conf' o' L ∧ conf' 0 = posAfter conf o B ∧
      conf' L = posAfter conf o C ∧
      (∀ t, o' t = if t ∈ C ∧ t ∉ B then o t else none) := by
  classical
  set S : ℕ → Finset ℕ := fun t => B ∪ C.filter (· < t) with hSdef
  have hS0 : S 0 = B := by ext u; simp [S]
  have hSL : S L = C := by
    ext u; simp only [hSdef, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hu | ⟨hu, _⟩); exact hBC hu; exact hu
    · intro hu; exact Or.inr ⟨hu, hCL u hu⟩
  have hSdown : ∀ t, Down I conf o (S t) := by
    intro t t' ht' u hdep
    simp only [hSdef, Finset.mem_union, Finset.mem_filter] at ht' ⊢
    rcases ht' with ht' | ⟨ht', hlt⟩
    · exact Or.inl (hB t' ht' u hdep)
    · exact Or.inr ⟨hC t' ht' u hdep, lt_trans hdep.1 hlt⟩
  have hSlt : ∀ t, ∀ u ∈ S t, u < L := by
    intro t u hu
    simp only [hSdef, Finset.mem_union, Finset.mem_filter] at hu
    rcases hu with hu | ⟨hu, _⟩
    · exact hCL u (hBC hu)
    · exact hCL u hu
  have hSsucc : ∀ t, S (t + 1) = if t ∈ C then insert t (S t) else S t := by
    intro t
    ext u
    simp only [hSdef, Finset.mem_union, Finset.mem_filter]
    split_ifs with htC
    · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (hu | ⟨hu, hlt⟩)
        · exact Or.inr (Or.inl hu)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
          · exact Or.inr (Or.inr ⟨hu, hlt⟩)
          · exact Or.inl rfl
      · rintro (rfl | hu | ⟨hu, hlt⟩)
        · exact Or.inr ⟨htC, Nat.lt_succ_self _⟩
        · exact Or.inl hu
        · exact Or.inr ⟨hu, by omega⟩
    · simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (hu | ⟨hu, hlt⟩)
        · exact Or.inl hu
        · refine Or.inr ⟨hu, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
          · exact hlt
          · exact absurd hu htC
      · rintro (hu | ⟨hu, hlt⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨hu, by omega⟩
  refine ⟨fun t => posAfter conf o (S t), fun t => if t ∈ C ∧ t ∉ B then o t else none,
    ?_, by simp only [hS0], by simp only [hSL], fun t => rfl⟩
  intro t ht
  by_cases hc : t ∈ C ∧ t ∉ B
  · simp only [hc, not_false_eq_true, and_self, ite_true]
    have hsucc : S (t + 1) = insert t (S t) := by rw [hSsucc t, ite_eq_left_iff.2 (fun hn => absurd hc.1 hn)]
    have htS : t ∉ S t := by
      simp only [hSdef, Finset.mem_union, Finset.mem_filter, not_or, not_and, not_lt]
      exact ⟨hc.2, fun _ => le_rfl⟩
    cases hot : o t with
    | none => rw [hsucc, posAfter_insert_none hot]
    | some st =>
      obtain ⟨i, s⟩ := st
      have hpred : ∀ u, Dep I conf o u t → u ∈ S t := by
        intro u hdep
        simp only [hSdef, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hC t hc.1 u hdep, hdep.1⟩
      obtain ⟨hcan, hnext⟩ := posAfter_step h (hSlt t) (hSdown t) ht htS hpred hot
      rw [hsucc]
      exact ⟨hcan, hnext⟩
  · simp only [hc, ite_false]
    have : S (t + 1) = S t := by
      rw [hSsucc t]
      split_ifs with htC
      · have htB : t ∈ B := by by_contra hn; exact hc ⟨htC, hn⟩
        exact Finset.insert_eq_of_mem (Finset.mem_union_left _ htB)
      · rfl
    simp only [this]

/-- Gluing two runs. -/
lemma isRun_glue {I : Inst k m} {c₁ c₂ : ℕ → Conf k m} {o₁ o₂ : ℕ → Option (Fin k × Fin m)}
    {L₁ L₂ : ℕ} (h₁ : IsRun I c₁ o₁ L₁) (h₂ : IsRun I c₂ o₂ L₂) (hj : c₁ L₁ = c₂ 0) :
    IsRun I (fun t => if t ≤ L₁ then c₁ t else c₂ (t - L₁))
      (fun t => if t < L₁ then o₁ t else o₂ (t - L₁)) (L₁ + L₂) := by
  intro t ht
  by_cases htL : t < L₁
  · have := h₁ t htL
    simp only [htL, ite_true, show t ≤ L₁ by omega]
    by_cases ht1 : t + 1 ≤ L₁
    · simp only [ht1, ite_true]; exact this
    · have : t + 1 = L₁ := by omega
      simp only [ht1, ite_false]
      rw [show t + 1 - L₁ = 0 by omega, ← hj, ← this]
      exact h₁ t htL
  · have := h₂ (t - L₁) (by omega)
    simp only [htL, ite_false, show ¬ t + 1 ≤ L₁ by omega, show t + 1 - L₁ = t - L₁ + 1 by omega]
    by_cases ht1 : t ≤ L₁
    · have htL' : t = L₁ := by omega
      simp only [ht1, ite_true]
      rw [htL', Nat.sub_self] at this ⊢
      rw [hj]; exact this
    · simp only [ht1, ite_false]; exact this

open Classical in
lemma nMoves_eq_sum (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    nMoves o L = ∑ t ∈ Finset.range L, if o t ≠ none then 1 else 0 := by
  unfold nMoves; rw [Finset.card_filter]

lemma nMoves_glue (o₁ o₂ : ℕ → Option (Fin k × Fin m)) (L₁ L₂ : ℕ) :
    nMoves (fun t => if t < L₁ then o₁ t else o₂ (t - L₁)) (L₁ + L₂) =
      nMoves o₁ L₁ + nMoves o₂ L₂ := by
  classical
  rw [nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro t ht; rw [Finset.mem_range] at ht; simp [ht]
  · apply Finset.sum_congr rfl; intro t _; simp [show ¬ (L₁ + t < L₁) by omega]

lemma posAfter_empty (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) :
    posAfter conf o ∅ = conf 0 := by
  classical
  funext z; unfold posAfter
  rw [dite_eq_right_iff.2 (fun hne => absurd hne (by simp [movesIn]))]

/-- **Closed configurations do not repeat at nested cuts.**  In a cheapest run, let `A₁ ⊆ A₂` be
downsets of times before `L`, let a set `K` of tokens be at the same states after `A₁` and after
`A₂`, closed (the twins of these states are owned in `K`), with a move of a `K` token in
`A₂ \ A₁`.  This is impossible: re-linearise the run as `A₁`, then `A₂ \ A₁`, then the rest, and
apply `closed_no_repeat`. -/
theorem closed_no_repeat_cut {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {A₁ A₂ : Finset ℕ}
    (h12 : A₁ ⊆ A₂) (hA₂ : ∀ u ∈ A₂, u < L) (hd₁ : Down I conf o A₁) (hd₂ : Down I conf o A₂)
    (K : Finset (Fin k)) (hsame : ∀ z ∈ K, posAfter conf o A₂ z = posAfter conf o A₁ z)
    (hclosed : ∀ z ∈ K, ∀ s, I.twin s = some (posAfter conf o A₁ z) → I.owner s ∈ K)
    {t₀ : ℕ} (ht₀ : t₀ ∈ A₂) (ht₀' : t₀ ∉ A₁) {i₀ : Fin k} {s₀ : Fin m}
    (hot₀ : o t₀ = some (i₀, s₀)) (hi₀ : i₀ ∈ K) : False := by
  classical
  set R := Finset.range L
  have hR : ∀ u ∈ R, u < L := fun u hu => Finset.mem_range.1 hu
  have hRd : Down I conf o R := fun t' ht' u hdep =>
    Finset.mem_range.2 (lt_trans hdep.1 (Finset.mem_range.1 ht'))
  have hd₀ : Down I conf o ∅ := fun t' ht' => absurd ht' (Finset.notMem_empty _)
  obtain ⟨c₁, o₁, r₁, s₁, e₁, ho₁⟩ := run_between h.1 (Finset.empty_subset A₁)
    (fun u hu => hA₂ u (h12 hu)) hd₀ hd₁
  obtain ⟨c₂, o₂, r₂, s₂, e₂, ho₂⟩ := run_between h.1 h12 hA₂ hd₁ hd₂
  obtain ⟨c₃, o₃, r₃, s₃, e₃, ho₃⟩ := run_between h.1 (fun u hu => Finset.mem_range.2 (hA₂ u hu))
    hR hd₂ hRd
  have r₁₂ := isRun_glue r₁ r₂ (by rw [e₁, s₂])
  have hA₂e : L = 0 → A₂ = ∅ := by
    intro hL; ext u; simp only [Finset.notMem_empty, iff_false]; intro hu; have := hA₂ u hu; omega
  have r₁₂₃ := isRun_glue r₁₂ r₃ (by
    by_cases hL : L = 0
    · have h2 := hA₂e hL
      have h1 : A₁ = ∅ := Finset.subset_empty.1 (h2 ▸ h12)
      subst hL
      simp only [le_refl, ite_true]
      rw [s₃, h2, ← h1, ← e₁]
    · simp only [show ¬ L + L ≤ L by omega, ite_false, show L + L - L = L by omega]
      rw [e₂, s₃])
  set C' := fun t => if t ≤ L + L then (fun t => if t ≤ L then c₁ t else c₂ (t - L)) t
    else c₃ (t - (L + L)) with hC'
  set O' := fun t => if t < L + L then (fun t => if t < L then o₁ t else o₂ (t - L)) t
    else o₃ (t - (L + L)) with hO'
  -- the moves are the same: each move lies in exactly one phase
  have hcount : nMoves O' (L + L + L) = nMoves o L := by
    rw [nMoves_glue, nMoves_glue, nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [ho₁, ho₂, ho₃]
    have htL : t < L := Finset.mem_range.1 ht
    by_cases h1 : t ∈ A₁
    · simp [h1, h12 h1]
    · by_cases h2 : t ∈ A₂
      · simp [h1, h2]
      · simp [h1, h2, htL]
  have hC0 : C' 0 = conf 0 := by
    simp only [hC', Nat.zero_le, ite_true]; rw [s₁, posAfter_empty]
  have hCL : C' (L + L + L) = conf L := by
    simp only [hC']
    by_cases hL : L = 0
    · subst hL; simp only [le_refl, ite_true]; rw [s₁, posAfter_empty]
    · simp only [show ¬ L + L + L ≤ L + L by omega, ite_false, show L + L + L - (L + L) = L by omega]
      rw [e₃]; funext z
      exact posAfter_eq h.1 le_rfl (fun u hu => by
        simp only [movesIn, Finset.mem_filter] at hu; exact hR u hu.1)
        (fun u hu s _ => Finset.mem_range.2 hu)
  have hshort : IsShortest I C' O' (L + L + L) := by
    refine ⟨r₁₂₃, fun N hN => ?_⟩
    rw [hC0, hCL] at hN
    rw [hcount]; exact h.2 N hN
  have hC₁ : C' L = posAfter conf o A₁ := by
    simp only [hC', show L ≤ L + L by omega, le_refl, ite_true]; exact e₁
  have hC₂ : C' (L + L) = posAfter conf o A₂ := by
    by_cases hL : L = 0
    · have h2 := hA₂e hL
      have h1 : A₁ = ∅ := Finset.subset_empty.1 (h2 ▸ h12)
      subst hL
      simp only [hC', le_refl, ite_true]
      rw [e₁, h1, h2]
    · simp only [hC', le_refl, ite_true, show ¬ L + L ≤ L by omega, ite_false,
        show L + L - L = L by omega]
      exact e₂
  have hO₀ : O' (L + t₀) = some (i₀, s₀) := by
    have := hA₂ t₀ ht₀
    simp only [hO', show L + t₀ < L + L by omega, ite_true, show ¬ L + t₀ < L by omega,
      ite_false, show L + t₀ - L = t₀ by omega]
    rw [ho₂, ite_eq_left_iff.2 (fun hn => absurd ⟨ht₀, ht₀'⟩ hn)]; exact hot₀
  exact closed_no_repeat hshort K (T₀ := L) (T₁ := L + L) (by omega)
    (fun z hz => by rw [hC₁, hC₂]; exact hsame z hz)
    (fun z hz s hs => hclosed z hz s (by rw [← hC₁]; exact hs))
    (t₀ := L + t₀) (by omega) (by have := hA₂ t₀ ht₀; omega) hO₀ hi₀

end MX
