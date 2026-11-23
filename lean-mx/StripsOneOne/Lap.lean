import StripsOneOne.Star

/-!
# LapStar: every repeated departure is paid by a novelty event (HANDOFF.md §29)

*LapStar* (`LapStar`): let `a < g` be consecutive departures of the same token from the same
literal `x` (moves, same token name, no departure of that token from `x` in between).  Then a novelty
event (first departure or split) lies in the causal past of `g` but below no event on `x`'s variable
before `a`.  This strengthens the Return lemma ("someone crosses `x` in between") to "something new
happens".  Its weaker form for pasts of `a` (instead of the events before `a`) is false.

Each novelty event pays for at most two departures of one token from one literal.  First departures
and splits are novelty events themselves.  So LapStar bounds the **length** of a shortest solution
directly, by `(1 + 2·2n·(2n + 1))` times the number of novelty events (`length_le_of_lapStar`).
That is polynomial without Theorem K, and LapStar for some shortest solution of each self-flip-free
task gives polynomial plans (`plan_bound_of_lapStar`).
-/

namespace STRIPS.OneOne

variable {n : ℕ} {r : Bool}

/-- **Conjecture LapStar.** -/
def LapStar (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ a g (ha : a < ss.length) (hg : g < ss.length), a < g →
    ss[a].split = false → ss[g].split = false → ss[a].act.pre = ss[g].act.pre →
    tokAt r P₀ ss a ss[a].act.pre = tokAt r P₀ ss g ss[g].act.pre →
    (∀ j (hj : j < ss.length), a < j → j < g → ss[j].split = false →
      ss[j].act.pre = ss[g].act.pre → tokAt r P₀ ss j ss[j].act.pre ≠ tokAt r P₀ ss g ss[g].act.pre) →
    ∃ f, IsNov r P₀ ss f ∧ CLe ss f g ∧
      ∀ j (hj : j < ss.length), j < a → ss[j].Touches ss[a].act.pre.var → ¬ CLe ss f j

/-- **LapStar bounds the length of a shortest solution.** -/
theorem length_le_of_lapStar {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (hl : LapStar r P₀ ss) :
    ss.length ≤ (1 + 2 * (2 * n * (2 * n + 1))) * ((2 * n + 1) * (2 * n) + n) := by
  classical
  set N := novSet r P₀ ss with hN
  have hNc := card_nov_le (r := r) h
  -- the non-novel steps
  set B := (Finset.range ss.length).filter (fun g => ¬ IsNov r P₀ ss g) with hB
  have hsplit : ss.length = N.card + B.card := by
    rw [hN, novSet, hB, Finset.card_filter_add_card_filter_not, Finset.card_range]
  -- the previous departure of the same token from the same literal
  let Pv : ℕ → ℕ → Prop := fun g j => j < g ∧ ∃ (hj : j < ss.length) (hg : g < ss.length),
    ss[j].split = false ∧ ss[j].act.pre = ss[g].act.pre ∧
      tokAt r P₀ ss j ss[j].act.pre = tokAt r P₀ ss g ss[g].act.pre
  let pv : ℕ → ℕ := fun g => Nat.findGreatest (Pv g) g
  -- a non-novel step is a move with a previous departure of its token from its precondition
  have hprev : ∀ g ∈ B, ∃ hg : g < ss.length, ss[g].split = false ∧ ∃ j, Pv g j := by
    intro g hg
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hg
    obtain ⟨hgL, hnov⟩ := hg
    refine ⟨hgL, ?_, ?_⟩
    · by_contra hs
      simp only [Bool.not_eq_false] at hs
      exact hnov (Or.inr ⟨hgL, hs⟩)
    · by_contra hno
      push Not at hno
      apply hnov
      refine Or.inl ⟨hgL, ?_, fun j hj hjg hjs hpre heq => ?_⟩
      · by_contra hs
        simp only [Bool.not_eq_false] at hs
        exact hnov (Or.inr ⟨hgL, hs⟩)
      · exact hno j ⟨hjg, hj, hgL, hjs, hpre, heq⟩
  have hw : ∀ g ∈ B, ∃ f, IsNov r P₀ ss f ∧ CLe ss f g ∧
      ∀ j (hj : j < ss.length), j < pv g →
        (∃ hg : g < ss.length, ss[j].Touches ss[g].act.pre.var) → ¬ CLe ss f j := by
    intro g hg
    obtain ⟨hgL, hgs, j, hj⟩ := hprev g hg
    have hspec : Pv g (pv g) := Nat.findGreatest_spec (P := Pv g) (m := j) (n := g)
      (by have := hj.1; omega) hj
    obtain ⟨hlt, hpL, hgL', hps, hppre, hptok⟩ := hspec
    have hcons : ∀ j' (hj' : j' < ss.length), pv g < j' → j' < g → ss[j'].split = false →
        ss[j'].act.pre = ss[g].act.pre →
        tokAt r P₀ ss j' ss[j'].act.pre ≠ tokAt r P₀ ss g ss[g].act.pre := by
      intro j' hj' h1 h2 hs hpre htok
      have := Nat.le_findGreatest (P := Pv g) (show j' ≤ g by omega) ⟨h2, hj', hgL, hs, hpre, htok⟩
      exact absurd h1 (not_lt.2 this)
    obtain ⟨f, hf, h1, h2⟩ := hl (pv g) g hpL hgL hlt hps hgs hppre hptok hcons
    exact ⟨f, hf, h1, fun j hj hjk ⟨_, ht⟩ => h2 j hj hjk (by rw [hppre]; exact ht)⟩
  choose! w hw using hw
  -- key: (literal, token name, witness); fibres have at most two elements
  have hBc : B.card ≤ 2 * (2 * n * (2 * n + 1) * N.card) := by
    by_cases hne : B.Nonempty
    · obtain ⟨g₀, hg₀⟩ := hne
      obtain ⟨hg₀L, -⟩ := hprev g₀ hg₀
      let F : ℕ → Lit n × Option (Tok n) × ℕ := fun g =>
        if hg : g < ss.length then (ss[g].act.pre, tokAt r P₀ ss g ss[g].act.pre, w g)
        else (ss[g₀].act.pre, none, 0)
      have hFk : ∀ g (hg : g < ss.length),
          F g = (ss[g].act.pre, tokAt r P₀ ss g ss[g].act.pre, w g) := fun g hg => dite_eq_left hg
      have himg : B.image F ⊆ (Finset.univ : Finset (Lit n)) ×ˢ (tokRange P₀ ss ×ˢ N) := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hgL, -⟩ := hprev g hg
        obtain ⟨hnov, -, -⟩ := hw g hg
        rw [hFk g hgL]
        simp only [Finset.mem_product, Finset.mem_univ, true_and, hN, novSet, Finset.mem_filter,
          Finset.mem_range]
        refine ⟨tokAt_mem P₀ ss g _, ?_, hnov⟩
        rcases hnov with ⟨hf, -⟩ | ⟨hf, -⟩ <;> exact hf
      have key : ∀ a c, a ∈ B → c ∈ B → (∃ b ∈ B, a < b ∧ b < c ∧ F b = F c) → F a = F c →
          a < c → False := by
        intro a c haB hcB ⟨b, hbB, hab, hbc, hFb⟩ hFa hac
        obtain ⟨haL, -⟩ := hprev a haB
        obtain ⟨hbL, hbs, -⟩ := hprev b hbB
        obtain ⟨hcL, -⟩ := hprev c hcB
        rw [hFk a haL, hFk c hcL] at hFa
        rw [hFk b hbL, hFk c hcL] at hFb
        have hPb : Pv c b := ⟨hbc, hbL, hcL, hbs, congrArg Prod.fst hFb, congrArg (fun x => x.2.1) hFb⟩
        have hle : b ≤ pv c := Nat.le_findGreatest (by omega) hPb
        obtain ⟨-, hwa, -⟩ := hw a haB
        obtain ⟨-, -, hwc⟩ := hw c hcB
        have hpa : ss[a].act.pre = ss[c].act.pre := congrArg Prod.fst hFa
        have hwac : w a = w c := congrArg (fun x => x.2.2) hFa
        exact hwc a haL (by omega) ⟨hcL, Or.inl (by rw [hpa])⟩ (hwac ▸ hwa)
      have hfib : ∀ x ∈ B.image F, (B.filter (fun g => F g = x)).card ≤ 2 := by
        intro x _
        by_contra hgt
        push Not at hgt
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hgt
        obtain ⟨haB, hFa⟩ := Finset.mem_filter.1 ha
        obtain ⟨hbB, hFb⟩ := Finset.mem_filter.1 hb
        obtain ⟨hcB, hFc⟩ := Finset.mem_filter.1 hc
        have ord : ∀ p q s, p ∈ B → q ∈ B → s ∈ B → F p = x → F q = x → F s = x →
            p < q → q < s → False := fun p q s hp hq hs hFp hFq hFs hpq hqs =>
          key p s hp hs ⟨q, hq, hpq, hqs, hFq.trans hFs.symm⟩ (hFp.trans hFs.symm) (by omega)
        rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hbc with h2 | h2 <;>
          rcases Nat.lt_or_gt_of_ne hac with h3 | h3
        all_goals first
          | exact ord a b c haB hbB hcB hFa hFb hFc h1 h2
          | exact ord c b a hcB hbB haB hFc hFb hFa h2 h1
          | exact ord b a c hbB haB hcB hFb hFa hFc h1 h3
          | exact ord b c a hbB hcB haB hFb hFc hFa h2 h3
          | exact ord a c b haB hcB hbB hFa hFc hFb h3 h2
          | exact ord c a b hcB haB hbB hFc hFa hFb h3 h1
      have h1 := Finset.card_le_mul_card_image B 2 hfib
      have h2 := Finset.card_le_card himg
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool] at h2
      have h3 := card_tokRange_le h
      calc B.card ≤ 2 * (B.image F).card := h1
        _ ≤ 2 * (n * 2 * ((tokRange P₀ ss).card * N.card)) := Nat.mul_le_mul_left _ h2
        _ ≤ 2 * (2 * n * (2 * n + 1) * N.card) := by
            apply Nat.mul_le_mul_left
            rw [Nat.mul_comm n 2, ← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  rw [hsplit]
  calc N.card + B.card ≤ N.card + 2 * (2 * n * (2 * n + 1) * N.card) := by omega
    _ = (1 + 2 * (2 * n * (2 * n + 1))) * N.card := by ring
    _ ≤ (1 + 2 * (2 * n * (2 * n + 1))) * ((2 * n + 1) * (2 * n) + n) :=
        Nat.mul_le_mul_left _ hNc

/-- **STRIPS-1-1 ∈ NP follows from LapStar** for some shortest solution of each solvable
self-flip-free task: every solvable task has a plan of polynomial length. -/
theorem plan_bound_of_lapStar
    (hS : ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
      ∃ P₀ ss, IsShortest T P₀ ss ∧ LapStar r P₀ ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (1 + 2 * (2 * (3 * n) * (2 * (3 * n) + 1))) * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨P₀, ss, h, hl⟩ := hS _ _ π₁ T.sf_noflip h₁
  have hL := length_le_of_lapStar h hl
  obtain ⟨π', hπ', hlen'⟩ := (plan_of_tgSolution h.1).of_sf
  refine ⟨π', hπ', ?_⟩
  simp only [List.length_map] at hlen'
  exact hlen'.trans hL

/-- **Lemma U** (unpaid departures are final): if the token departing `x` at step `a` departs `x`
again later, then a novelty event lies in the causal past of `a` but below no earlier event on
`x`'s variable.  **Lemma U is false** (HANDOFF §29): after an unpaid departure the token can return
and depart again when its walk back contains first departures.  It is kept because it implies
LapStar (`lapStar_of_unpaidFinal`), which survives. -/
def UnpaidFinal (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ a g (ha : a < ss.length) (hg : g < ss.length), a < g →
    ss[a].split = false → ss[g].split = false → ss[a].act.pre = ss[g].act.pre →
    tokAt r P₀ ss a ss[a].act.pre = tokAt r P₀ ss g ss[g].act.pre →
    ∃ f, IsNov r P₀ ss f ∧ CLe ss f a ∧
      ∀ j (hj : j < ss.length), j < a → ss[j].Touches ss[a].act.pre.var → ¬ CLe ss f j

/-- Lemma U implies LapStar. -/
theorem lapStar_of_unpaidFinal {P₀ : Finset (Lit n)} {ss : List (Step n)} (hU : UnpaidFinal r P₀ ss) :
    LapStar r P₀ ss := by
  intro a g ha hg hag hsa hsg hpre htok _
  obtain ⟨f, hf, h1, h2⟩ := hU a g ha hg hag hsa hsg hpre htok
  exact ⟨f, hf, h1.trans (Relation.ReflTransGen.single ⟨hag, ha, hg, Or.inl (by rw [hpre])⟩), h2⟩

/-- **STRIPS-1-1 ∈ NP follows from Lemma U** for some shortest solution of each solvable
self-flip-free task. -/
theorem plan_bound_of_unpaidFinal
    (hS : ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
      ∃ P₀ ss, IsShortest T P₀ ss ∧ UnpaidFinal r P₀ ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (1 + 2 * (2 * (3 * n) * (2 * (3 * n) + 1))) * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n) :=
  plan_bound_of_lapStar (r := r) (fun m T π hnf hπ => by
    obtain ⟨P₀, ss, h, hU⟩ := hS m T π hnf hπ
    exact ⟨P₀, ss, h, lapStar_of_unpaidFinal hU⟩) hπ

end STRIPS.OneOne
