import StripsOneOne.TGFreeze
import Mathlib.Tactic.Linarith

/-!
# Dominating sets of literals (PLAN.md WP2 at literal level)

The token-game analogue of `MXDomSet.lean`.  Not every strongly connected component of the literal
graph has a single literal on all its cycles; a *dominating set* `D` of `l` (`DomLitSet`) is a set of
literals such that a rank increases along every arc of `l`'s component avoiding `D`.

* **`name_enters_domset`**: between two entries of one token name into `l ∉ D`, the name enters `D`.
* **`litEnt_le_domset`**: in a shortest solution `V(l) ≤ ∑_{d ∈ D} V(d) + 2n + 1`.
* **`litEnt_domset_step`**: with the convoy lemma, `V(x) ≤ ∑_{d ∈ D(¬x)} V(d) + 2n + 2`, the
  *literal top relation* `x ↦ D(¬x)`.
* **`litEnt_le_pow`**: if a rank decreases along the top relation outside `Top` (whose literals are
  entered `≤ N` times) and dominating sets have `≤ Δ` literals, every literal is entered at most
  `(N + 2n + 2)·(Δ + 1)^(r x)` times.  Every task has such data (`D(l)` = all literals of `l`'s
  component is always dominating), so `CountBound` reduces in Lean to the counts of the SCCs of the
  literal top relation plus path sums, for **every** STRIPS-1-1 task.
* **`TopBound c`**, `countBound_of_topBound`, **`smallSolutions_of_topBound`**: the open statement in
  this form (some shortest solution of every self-flip-free task has polynomially bounded path sums
  over the SCC counts of its literal top relation) gives polynomial plans for all tasks.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- `D` dominates `l`: along every arc inside `l`'s strongly connected component that avoids `D`,
the rank `ρ` increases. -/
def DomLitSet (T : Task n) (l : Lit n) (D : Finset (Lit n)) (ρ : Lit n → ℕ) : Prop :=
  ∀ p e, T.Arc p e → T.Reach l p → T.Reach e l → p ∉ D → e ∉ D → ρ p < ρ e

/-- **Between two entries of one name into `l ∉ D`, the name enters the dominating set `D`.** -/
theorem name_enters_domset {T : Task n} {P₀ Q : Finset (Lit n)} {ss : List (Step n)}
    (hrun : TGRun T P₀ ss Q) {l : Lit n} {D : Finset (Lit n)} (hld : l ∉ D) {ρ : Lit n → ℕ}
    (hdom : DomLitSet T l D ρ)
    {τ : Tok n} {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (ht₂ : t₂ < ss.length)
    (_e₁ : (ss[t₁]'(by omega)).act.eff = l) (n₁ : tokAt true P₀ ss (t₁ + 1) l = some τ)
    (e₂ : ss[t₂].act.eff = l) (n₂ : tokAt true P₀ ss (t₂ + 1) l = some τ) :
    ∃ t, t₁ < t ∧ t < t₂ ∧ ∃ ht : t < ss.length, ∃ d ∈ D, ss[t].act.eff = d ∧
      tokAt true P₀ ss (t + 1) d = some τ := by
  classical
  by_contra hno
  push Not at hno
  have alive := tokAt_alive_between n₁ n₂ (by omega)
  set p : ℕ → Lit n := fun t => tokPos P₀ ss τ l t with hp
  have hpos : ∀ t, t₁ + 1 ≤ t → t ≤ t₂ + 1 → tokAt true P₀ ss t (p t) = some τ :=
    fun t h1 h2 => tokPos_spec (alive t h1 h2)
  have hp1 : p (t₁ + 1) = l := tokPos_eq n₁
  have hp2 : p (t₂ + 1) = l := tokPos_eq n₂
  -- each step keeps the name or moves it along an action
  have hwalk : ∀ t, t₁ + 1 ≤ t → t ≤ t₂ →
      (T.Arc (p t) (p (t + 1)) ∧ ∃ ht : t < ss.length, p (t + 1) = ss[t].act.eff) ∨
      p (t + 1) = p t := by
    intro t h1 h2
    have htL : t < ss.length := by omega
    rcases tokPos_walk (l₀ := l) htL (alive t h1 (by omega)) (alive (t + 1) (by omega) (by omega)) with
      ⟨_, hpre, heff⟩ | ⟨hst, _⟩
    · left
      exact ⟨⟨ss[t].act, (valid_conf hrun t htL).1, hpre, heff⟩, htL, heff.symm⟩
    · right; exact hst
  -- positions are reachable from `l`
  have hreach : ∀ t, t₁ + 1 ≤ t → t ≤ t₂ + 1 → T.Reach l (p t) := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => intro _; rw [hp1]; exact Relation.ReflTransGen.refl
    | succ t h1 ih =>
      intro h2
      rcases hwalk t h1 (by omega) with ⟨harc, _⟩ | hst
      · exact Relation.ReflTransGen.tail (ih (by omega)) harc
      · rw [hst]; exact ih (by omega)
  -- positions reach `l`
  have hback : ∀ u, u ≤ t₂ - t₁ → T.Reach (p (t₂ + 1 - u)) l := by
    intro u
    induction u with
    | zero => intro _; rw [Nat.sub_zero, hp2]; exact Relation.ReflTransGen.refl
    | succ u ih =>
      intro hu
      have ht : t₂ + 1 - (u + 1) + 1 = t₂ + 1 - u := by omega
      rcases hwalk (t₂ + 1 - (u + 1)) (by omega) (by omega) with ⟨harc, _⟩ | hst
      · rw [ht] at harc; exact Relation.ReflTransGen.head harc (ih (by omega))
      · rw [ht] at hst; rw [← hst]; exact ih (by omega)
  have hback' : ∀ t, t₁ + 1 ≤ t → t ≤ t₂ + 1 → T.Reach (p t) l := by
    intro t h1 h2
    have := hback (t₂ + 1 - t) (by omega)
    rwa [show t₂ + 1 - (t₂ + 1 - t) = t by omega] at this
  -- the name avoids `d`, and its rank does not decrease
  have hmono : ∀ t, t₁ + 1 ≤ t → t ≤ t₂ → p t ∉ D ∧ ρ l ≤ ρ (p t) := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => intro _; rw [hp1]; exact ⟨hld, le_rfl⟩
    | succ t h1 ih =>
      intro h2
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rcases hwalk t h1 (by omega) with ⟨harc, htL, heff⟩ | hst
      · have hne : p (t + 1) ∉ D := by
          intro he
          exact hno t (by omega) (by omega) htL _ he heff.symm (hpos _ (by omega) (by omega))
        exact ⟨hne, le_trans ih2 (le_of_lt (hdom _ _ harc (hreach t (by omega) (by omega))
          (hback' (t + 1) (by omega) (by omega)) ih1 hne))⟩
      · rw [hst]; exact ⟨ih1, ih2⟩
  -- the entry at `t₂` is a move of the name
  have hmove : T.Arc (p t₂) (p (t₂ + 1)) := by
    rcases tokAt_succ_cases ht₂ n₂ with ⟨-, -, a3⟩ | ⟨-, -, b3⟩ | ⟨c1, -, -, -, -⟩ | ⟨d1, -, -, -⟩
    · exfalso; have := tokAt_inr_lt P₀ ss (t₁ + 1) l _ (a3 ▸ n₁); omega
    · have hpre : p t₂ = ss[t₂].act.pre := tokPos_eq b3
      rw [hpre, hp2, ← e₂]
      exact ⟨ss[t₂].act, (valid_conf hrun t₂ ht₂).1, rfl, rfl⟩
    · exact absurd e₂.symm c1
    · exact absurd e₂.symm d1
  obtain ⟨hn1, hn2⟩ := hmono t₂ (by omega) le_rfl
  have := hdom _ _ hmove (hreach t₂ (by omega) (by omega)) (by rw [hp2]; exact Relation.ReflTransGen.refl)
    hn1 (by rw [hp2]; exact hld)
  rw [hp2] at this
  omega


/-- **Dominating sets bound literal counts.** -/
theorem litEnt_le_domset {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {l : Lit n} {D : Finset (Lit n)} (hld : l ∉ D) {ρ : Lit n → ℕ}
    (hdom : DomLitSet T l D ρ) : litEnt ss l ≤ ∑ d ∈ D, litEnt ss d + (2 * n + 1) := by
  classical
  have hrun := h.1.2
  rw [← card_entIdx]
  simp only [← card_entIdx]
  set R := tokRange P₀ ss with hRdef
  -- entries of a name into `D`
  set ND : Option (Tok n) → Finset ℕ := fun τ => D.biUnion (fun d => nameEnt P₀ ss τ d) with hND
  have hcover : entIdx ss l ⊆ R.biUnion (fun τ => nameEnt P₀ ss τ l) := by
    intro t ht
    exact Finset.mem_biUnion.2 ⟨_, tokAt_mem P₀ ss (t + 1) l, Finset.mem_filter.2 ⟨ht, rfl⟩⟩
  have hper : ∀ τ ∈ R, (nameEnt P₀ ss τ l).card ≤ (ND τ).card + 1 := by
    intro τ _
    cases τ with
    | none =>
      have : nameEnt P₀ ss none l = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
        obtain ⟨htL, he⟩ := mem_entIdx.1 ht1
        refine tokAt_ne_none hrun (t + 1) (by omega) l ?_ ht2
        rw [conf_succ P₀ ss t htL, Step.next, he]
        exact Finset.mem_insert_self _ _
      simp [this]
    | some τ' =>
      apply MX.card_le_of_between
      intro t₁ h1 t₂ h2 h12
      obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
      obtain ⟨h2a, h2b⟩ := Finset.mem_filter.1 h2
      obtain ⟨ht₁, e₁⟩ := mem_entIdx.1 h1a
      obtain ⟨ht₂, e₂⟩ := mem_entIdx.1 h2a
      obtain ⟨t, a, b, ht, d, hd, he, hn⟩ := name_enters_domset hrun hld hdom h12 ht₂ e₁ h1b e₂ h2b
      exact ⟨t, Finset.mem_biUnion.2 ⟨d, hd, Finset.mem_filter.2 ⟨mem_entIdx.2 ⟨ht, he⟩, hn⟩⟩,
        by omega, b⟩
  -- the name-entries into `D` are disjoint across names and cover at most the entries into `D`
  have hdisj : (R.biUnion ND).card = ∑ τ ∈ R, (ND τ).card := by
    apply Finset.card_biUnion
    intro τ _ τ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨d', _, hd'⟩ := Finset.mem_biUnion.1 ht'
    have e1 := mem_entIdx.1 (Finset.mem_filter.1 hd).1
    have e2 := mem_entIdx.1 (Finset.mem_filter.1 hd').1
    obtain ⟨_, e1⟩ := e1
    obtain ⟨_, e2⟩ := e2
    have hdd : d = d' := e1.symm.trans e2
    subst hdd
    exact hne ((Finset.mem_filter.1 hd).2.symm.trans (Finset.mem_filter.1 hd').2)
  have hsub : (R.biUnion ND).card ≤ ∑ d ∈ D, (entIdx ss d).card := by
    refine le_trans (Finset.card_le_card (t := D.biUnion (fun d => entIdx ss d)) ?_)
      Finset.card_biUnion_le
    intro t ht
    obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨d, hd, ht⟩ := Finset.mem_biUnion.1 ht
    exact Finset.mem_biUnion.2 ⟨d, hd, (Finset.mem_filter.1 ht).1⟩
  have hR : R.card ≤ 2 * n + 1 := card_tokRange_le h
  calc (entIdx ss l).card ≤ (R.biUnion (fun τ => nameEnt P₀ ss τ l)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ τ ∈ R, (nameEnt P₀ ss τ l).card := Finset.card_biUnion_le
    _ ≤ ∑ τ ∈ R, ((ND τ).card + 1) := Finset.sum_le_sum hper
    _ = ∑ τ ∈ R, (ND τ).card + R.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ d ∈ D, (entIdx ss d).card + (2 * n + 1) := by omega

/-- **The literal top relation.**  If `D` dominates `¬x` (or contains it), then
`V(x) ≤ ∑_{d ∈ D} V(d) + 2n + 2`. -/
theorem litEnt_domset_step {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {x : Lit n} {D : Finset (Lit n)} {ρ : Lit n → ℕ}
    (hdom : x.neg ∈ D ∨ DomLitSet T x.neg D ρ) :
    litEnt ss x ≤ ∑ d ∈ D, litEnt ss d + (2 * n + 2) := by
  classical
  have h1 := litEnt_le_neg h x
  by_cases hm : x.neg ∈ D
  · have := Finset.single_le_sum (f := fun d => litEnt ss d) (fun _ _ => Nat.zero_le _) hm
    omega
  · have := litEnt_le_domset h hm (hdom.resolve_left hm)
    omega

/-- **Literal counts are path sums of the top relation.** -/
theorem litEnt_le_pow {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (D : Lit n → Finset (Lit n)) (ρ : Lit n → Lit n → ℕ)
    (hdom : ∀ x, x.neg ∈ D x ∨ DomLitSet T x.neg (D x) (ρ x)) (Δ : ℕ) (hΔ : ∀ x, (D x).card ≤ Δ)
    (Top : Finset (Lit n)) (N : ℕ) (hTop : ∀ x ∈ Top, litEnt ss x ≤ N) (r : Lit n → ℕ)
    (hr : ∀ x ∉ Top, ∀ d ∈ D x, r d < r x) :
    ∀ x, litEnt ss x ≤ (N + 2 * n + 2) * (Δ + 1) ^ (r x) := by
  intro x
  induction hx : r x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
  have hq : 1 ≤ (Δ + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  by_cases hT : x ∈ Top
  · have := hTop x hT
    calc litEnt ss x ≤ (N + 2 * n + 2) * 1 := by omega
      _ ≤ (N + 2 * n + 2) * (Δ + 1) ^ k := Nat.mul_le_mul_left _ hq
  · have hs := litEnt_domset_step h (hdom x)
    by_cases hk : k = 0
    · -- rank zero: the dominating set is empty
      have hD : D x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd; have := hr x hT d hd; omega
      rw [hD, Finset.sum_empty] at hs
      subst hk
      simp only [pow_zero, mul_one]
      omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hterm : ∀ d ∈ D x, litEnt ss d ≤ (N + 2 * n + 2) * (Δ + 1) ^ k' := by
        intro d hd
        have hlt := hr x hT d hd
        have := ih (r d) (by omega) d rfl
        exact le_trans this (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      have hsum : ∑ d ∈ D x, litEnt ss d ≤ Δ * ((N + 2 * n + 2) * (Δ + 1) ^ k') :=
        le_trans (Finset.sum_le_sum hterm) (by
          rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hΔ x))
      have hq' : 1 ≤ (Δ + 1) ^ k' := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]
      nlinarith

/-- **The open statement in top-relation form.**  Every solvable self-flip-free task has a shortest
solution with dominating sets `D`, a top set `Top` entered at most `N` times, and a rank `r`
decreasing along the literal top relation outside `Top`, such that the path sums
`(N + 2m + 2)·(Δ + 1)^(r x)` are bounded by `(m + 2)^c`. -/
def TopBound (c : ℕ) : Prop :=
  ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
    ∃ P₀ ss, IsShortest T P₀ ss ∧ ∃ (D : Lit m → Finset (Lit m)) (ρ : Lit m → Lit m → ℕ) (Δ : ℕ)
      (Top : Finset (Lit m)) (N : ℕ) (r : Lit m → ℕ),
      (∀ x, x.neg ∈ D x ∨ DomLitSet T x.neg (D x) (ρ x)) ∧ (∀ x, (D x).card ≤ Δ) ∧
      (∀ x ∈ Top, litEnt ss x ≤ N) ∧ (∀ x ∉ Top, ∀ d ∈ D x, r d < r x) ∧
      ∀ x, (N + 2 * m + 2) * (Δ + 1) ^ (r x) ≤ (m + 2) ^ c

theorem countBound_of_topBound {c : ℕ} (hc : TopBound c) : CountBound (fun m => (m + 2) ^ c) := by
  intro m T π hf hπ
  obtain ⟨P₀, ss, h, D, ρ, Δ, Top, N, r, hdom, hΔ, hTop, hr, hpoly⟩ := hc m T π hf hπ
  exact ⟨P₀, ss, h, fun x => le_trans (litEnt_le_pow h D ρ hdom Δ hΔ Top N hTop r hr x) (hpoly x)⟩

/-- **Final assembly**: the top-relation form of the open statement gives polynomial plans for all
STRIPS-1-1 tasks. -/
theorem smallSolutions_of_topBound {c : ℕ} (hc : TopBound c) : SmallSolutions :=
  smallSolutions_of_countBound c (countBound_of_topBound hc)

end STRIPS.OneOne
