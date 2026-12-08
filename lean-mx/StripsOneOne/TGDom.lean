import StripsOneOne.TGCount
import StripsOneOne.TokTrack

/-!
# Dominating literals in the token game (PLAN.md WP5b)

The token-game analogue of `MXDom.lean`.  A literal `d` *dominates* `l` (`DomLit`) if a rank
increases along every arc of `l`'s strongly connected component of the literal graph that avoids
`d`; then every closed walk through `l` passes `d`.

* `tokAt_ne_none`: every occupied literal carries a token name (refreshing convention).
* **`name_enters_dom`**: between two entries of the same token name into `l`, that name enters `d`.
  The name's positions form a walk in the literal graph (`tokPos_walk`) that stays in `l`'s
  component, and its rank cannot return to `ρ l` without passing `d`.
* **`litEnt_le_dom`**: summing over the at most `2n + 1` names (`card_tokRange_le`), in a shortest
  solution `l` is entered at most `2n + 1` times more than `d`.
* With the convoy lemma (`litEnt_le_neg`): `d` is entered at most `2n + 2` times more than a
  literal dominating `¬d` (`litEnt_dom_step`): the *literal top map* `d ↦ dom(¬d)`, along which
  counts grow by at most `2n + 2` per step, exactly as in `MX.nEnt_dom_step`.
* **`plan_bound_acyclic_top`**: if the literal top map is acyclic (a rank decreases along it), every
  solvable task has a plan of length `≤ 2n·(2n + 2)·R`; shared tracks and self-flips allowed.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- Reachability in the literal graph. -/
def Task.Reach (T : Task n) : Lit n → Lit n → Prop := Relation.ReflTransGen T.Arc

/-- `d` dominates `l`: along every arc inside `l`'s strongly connected component that avoids `d`,
the rank `ρ` increases. -/
def DomLit (T : Task n) (l d : Lit n) (ρ : Lit n → ℕ) : Prop :=
  ∀ p e, T.Arc p e → T.Reach l p → T.Reach e l → p ≠ d → e ≠ d → ρ p < ρ e

/-- Every occupied literal carries a name. -/
lemma tokAt_ne_none {T : Task n} {P₀ Q : Finset (Lit n)} {ss : List (Step n)} {r : Bool}
    (hrun : TGRun T P₀ ss Q) :
    ∀ k, k ≤ ss.length → ∀ l ∈ conf P₀ ss k, tokAt r P₀ ss k l ≠ none := by
  intro k
  induction k with
  | zero => intro _ l hl; simp only [conf_zero] at hl; simp [tokAt, hl]
  | succ k ih =>
    intro hk l hl
    have hkL : k < ss.length := by omega
    have hv := (valid_conf hrun k hkL).2
    rw [conf_succ P₀ ss k hkL, Step.next] at hl
    simp only [tokAt, hkL, dite_true]
    by_cases e : l = ss[k].act.eff
    · rw [if_pos e]
      cases hs : ss[k].split
      · simp only [Bool.false_eq_true, ite_false]; exact ih (by omega) _ hv.1
      · simp
    · rw [if_neg e]
      have hlb : l ∈ ss[k].base (conf P₀ ss k) := by
        rcases Finset.mem_insert.1 hl with h | h
        · exact absurd h e
        · exact h
      have hlc : l ∈ conf P₀ ss k := ss[k].base_subset _ hlb
      split_ifs with m c
      · exfalso
        rw [Step.base_of_move _ m.1, m.2] at hlb
        exact (Finset.notMem_erase _ _) hlb
      · simp
      · exact ih (by omega) l hlc

/-- The steps entering `l` whose entering token is named `τ`. -/
noncomputable def nameEnt (P₀ : Finset (Lit n)) (ss : List (Step n)) (τ : Option (Tok n))
    (l : Lit n) : Finset ℕ :=
  open Classical in
  (entIdx ss l).filter (fun t => tokAt true P₀ ss (t + 1) l = τ)

/-- **Between two entries of one name into `l`, the name enters a dominating literal `d`.** -/
theorem name_enters_dom {T : Task n} {P₀ Q : Finset (Lit n)} {ss : List (Step n)}
    (hrun : TGRun T P₀ ss Q) {l d : Lit n} (hld : l ≠ d) {ρ : Lit n → ℕ} (hdom : DomLit T l d ρ)
    {τ : Tok n} {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (ht₂ : t₂ < ss.length)
    (_e₁ : (ss[t₁]'(by omega)).act.eff = l) (n₁ : tokAt true P₀ ss (t₁ + 1) l = some τ)
    (e₂ : ss[t₂].act.eff = l) (n₂ : tokAt true P₀ ss (t₂ + 1) l = some τ) :
    ∃ t, t₁ < t ∧ t < t₂ ∧ ∃ ht : t < ss.length, ss[t].act.eff = d ∧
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
  have hmono : ∀ t, t₁ + 1 ≤ t → t ≤ t₂ → p t ≠ d ∧ ρ l ≤ ρ (p t) := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => intro _; rw [hp1]; exact ⟨hld, le_rfl⟩
    | succ t h1 ih =>
      intro h2
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rcases hwalk t h1 (by omega) with ⟨harc, htL, heff⟩ | hst
      · have hne : p (t + 1) ≠ d := by
          intro he
          exact hno t (by omega) (by omega) htL (by rw [← heff, he]) (by rw [← he]; exact hpos _ (by omega) (by omega))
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

lemma mem_entIdx {ss : List (Step n)} {l : Lit n} {t : ℕ} :
    t ∈ entIdx ss l ↔ ∃ ht : t < ss.length, ss[t].act.eff = l := by
  classical
  simp only [entIdx, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨ht, h⟩; exact ⟨ht, ht, h⟩

/-- **Dominating literals bound literal counts.**  In a shortest solution, if `d` dominates `l`, then
`l` is entered at most `2n + 1` times more than `d`. -/
theorem litEnt_le_dom {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {l d : Lit n} (hld : l ≠ d) {ρ : Lit n → ℕ}
    (hdom : DomLit T l d ρ) : litEnt ss l ≤ litEnt ss d + (2 * n + 1) := by
  classical
  have hrun := h.1.2
  rw [← card_entIdx, ← card_entIdx]
  set R := tokRange P₀ ss with hRdef
  have hcover : entIdx ss l ⊆ R.biUnion (fun τ => nameEnt P₀ ss τ l) := by
    intro t ht
    exact Finset.mem_biUnion.2 ⟨_, tokAt_mem P₀ ss (t + 1) l, Finset.mem_filter.2 ⟨ht, rfl⟩⟩
  have hper : ∀ τ ∈ R, (nameEnt P₀ ss τ l).card ≤ (nameEnt P₀ ss τ d).card + 1 := by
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
      obtain ⟨t, a, b, ht, he, hn⟩ := name_enters_dom hrun hld hdom h12 ht₂ e₁ h1b e₂ h2b
      exact ⟨t, Finset.mem_filter.2 ⟨mem_entIdx.2 ⟨ht, he⟩, hn⟩, by omega, b⟩
  have hdisj : (R.biUnion (fun τ => nameEnt P₀ ss τ d)).card =
      ∑ τ ∈ R, (nameEnt P₀ ss τ d).card := by
    apply Finset.card_biUnion
    intro τ _ τ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    exact hne ((Finset.mem_filter.1 ht).2.symm.trans (Finset.mem_filter.1 ht').2)
  have hsub : R.biUnion (fun τ => nameEnt P₀ ss τ d) ⊆ entIdx ss d := by
    intro t ht
    obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.1 ht
    exact (Finset.mem_filter.1 ht).1
  have hR : R.card ≤ 2 * n + 1 := card_tokRange_le h
  calc (entIdx ss l).card ≤ (R.biUnion (fun τ => nameEnt P₀ ss τ l)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ τ ∈ R, (nameEnt P₀ ss τ l).card := Finset.card_biUnion_le
    _ ≤ ∑ τ ∈ R, ((nameEnt P₀ ss τ d).card + 1) := Finset.sum_le_sum hper
    _ = ∑ τ ∈ R, (nameEnt P₀ ss τ d).card + R.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ (entIdx ss d).card + (2 * n + 1) := by
        have := Finset.card_le_card hsub
        omega

/-- **The literal top map.**  If `d'` dominates `¬d` (or equals it), `d` is entered at most
`2n + 2` times more than `d'`. -/
theorem litEnt_dom_step {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {d d' : Lit n} {ρ : Lit n → ℕ}
    (hdom : d' = d.neg ∨ DomLit T d.neg d' ρ) : litEnt ss d ≤ litEnt ss d' + (2 * n + 2) := by
  have h1 := litEnt_le_neg h d
  rcases hdom with he | hdom
  · rw [he]; omega
  · by_cases hne : d.neg = d'
    · rw [← hne]; omega
    · have := litEnt_le_dom h hne hdom
      omega

/-- **Literal counts are controlled by the top.**  Give every literal `l` a dominating literal
`dom l` (or `l` itself).  Suppose a rank decreases along the literal top map `d ↦ dom (¬d)` outside
a set `Top` of literals entered at most `N` times.  Then every literal is entered at most
`N + (2n + 2)·r d` times, and a shortest solution has at most `2n·(N + (2n + 2)·R)` steps. -/
theorem litEnt_le_top {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (dom : Lit n → Lit n) (ρ : Lit n → Lit n → ℕ)
    (hdom : ∀ l, dom l = l ∨ DomLit T l (dom l) (ρ l)) (Top : Finset (Lit n)) (N : ℕ)
    (hTop : ∀ d ∈ Top, litEnt ss d ≤ N) (r : Lit n → ℕ)
    (hr : ∀ d ∉ Top, r (dom d.neg) < r d) :
    ∀ d, litEnt ss d ≤ N + (2 * n + 2) * r d := by
  intro d
  induction hd : r d using Nat.strong_induction_on generalizing d with
  | _ k ih =>
  by_cases hT : d ∈ Top
  · have := hTop d hT; nlinarith
  · have hstep := litEnt_dom_step h (d := d) (d' := dom d.neg) (ρ := ρ d.neg)
      ((hdom d.neg).imp id id)
    have hlt := hr d hT
    have := ih (r (dom d.neg)) (by omega) (dom d.neg) rfl
    have hmono : (2 * n + 2) * r (dom d.neg) + (2 * n + 2) ≤ (2 * n + 2) * k := by
      rw [← hd]
      calc (2 * n + 2) * r (dom d.neg) + (2 * n + 2) = (2 * n + 2) * (r (dom d.neg) + 1) := by ring
        _ ≤ (2 * n + 2) * r d := Nat.mul_le_mul_left _ hlt
    omega

/-- The length bound of `litEnt_le_top`. -/
theorem length_le_top {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) (dom : Lit n → Lit n) (ρ : Lit n → Lit n → ℕ)
    (hdom : ∀ l, dom l = l ∨ DomLit T l (dom l) (ρ l)) (Top : Finset (Lit n)) (N : ℕ)
    (hTop : ∀ d ∈ Top, litEnt ss d ≤ N) (r : Lit n → ℕ)
    (hr : ∀ d ∉ Top, r (dom d.neg) < r d) (R : ℕ) (hR : ∀ d, r d ≤ R) :
    ss.length ≤ 2 * n * (N + (2 * n + 2) * R) := by
  apply length_le_of_litEnt
  intro l
  have := litEnt_le_top h dom ρ hdom Top N hTop r hr l
  have := Nat.mul_le_mul_left (2 * n + 2) (hR l)
  omega

/-- **Acyclic literal top map ⇒ short plans.**  If every literal `d` has a dominating literal
`dom d` (or `dom d = d`) such that a rank strictly decreases along `d ↦ dom (¬d)`, every solvable
task has a plan of length at most `2n·(2n + 2)·R`, where `R` bounds the rank.  Shared tracks and
self-flips are allowed. -/
theorem plan_bound_acyclic_top {T : Task n} (dom : Lit n → Lit n) (ρ : Lit n → Lit n → ℕ)
    (hdom : ∀ l, dom l = l ∨ DomLit T l (dom l) (ρ l)) (r : Lit n → ℕ)
    (hr : ∀ d, r (dom d.neg) < r d) (R : ℕ) (hR : ∀ d, r d ≤ R) {π : List (Act n)}
    (hπ : T.IsPlan π) : ∃ π', T.IsPlan π' ∧ π'.length ≤ 2 * n * ((2 * n + 2) * R) := by
  obtain ⟨P₀, ss, h⟩ := exists_shortest hπ
  refine ⟨_, plan_of_tgSolution h.1, ?_⟩
  simp only [List.length_map]
  have := length_le_top h dom ρ hdom ∅ 0 (by simp) r (fun d _ => hr d) R hR
  simpa using this

end STRIPS.OneOne
