import StripsOneOne.Clone
import StripsOneOne.Reorder

/-!
# The Delay corollary in the causal setting (HANDOFF.md §28a)

A shortest TG solution is *Φ-minimal* if no shortest solution (from any start) has smaller
token-time `phi`.  The Delay corollary says: in a Φ-minimal shortest solution there are no steps
`k₁ < k₂` such that `k₁` moves the token on `p` to `b`, `k₂` needs `p`, and the steps strictly
between them that lie in the causal past of `k₂` are moves avoiding the variable of `b`
(`delay_causal`).

Proof: re-interleave with `run_partition_past`, which never increases `phi` here because the
steps moved forward are moves (`phi_partition_le`).  Then classify the last event on the variable
of `p` before `k₁` (`last_var_event`), and apply `delay_arrival`, `delay_split` or
`delay_initial`.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-! ### Token-time via split counts -/

/-- The number of splits in a list of steps. -/
def nsplits (l : List (Step n)) : ℕ := l.countP (fun st => st.split = true)

lemma Step.card_next {st : Step n} {P : Finset (Lit n)} (h : st.Valid P) :
    (st.next P).card = P.card + if st.split then 1 else 0 := by
  rw [Step.next, Finset.card_insert_of_notMem (Step.eff_notMem_base h)]
  unfold Step.base
  split
  · simp_all
  · rename_i hs
    simp only [Bool.not_eq_true] at hs
    rw [Finset.card_erase_of_mem h.1]
    have := Finset.card_pos.2 ⟨_, h.1⟩
    simp; omega

lemma card_conf_nsplits {T : Task n} :
    ∀ {P Q : Finset (Lit n)} {ss : List (Step n)}, TGRun T P ss Q →
      ∀ k ≤ ss.length, (conf P ss k).card = P.card + nsplits (ss.take k)
  | _, _, _, .nil P, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    simp [nsplits]
  | _, _, _, @TGRun.cons _ _ st P rest Q _ hval hrest, k, hk => by
    cases k with
    | zero => simp [nsplits]
    | succ k =>
      simp only [conf, List.take_succ_cons, nsplits, List.countP_cons]
      rw [card_conf_nsplits hrest k (by simpa using hk), Step.card_next hval]
      unfold nsplits
      split <;> simp_all; omega

lemma phi_eq {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (h : TGRun T P ss Q) :
    phi P ss = ∑ k ∈ Finset.range ss.length, (P.card + nsplits (ss.take k)) := by
  unfold phi
  exact Finset.sum_congr rfl (fun k hk => card_conf_nsplits h k (Finset.mem_range.1 hk).le)

/-- Moving a step behind some moves never brings splits forward. -/
lemma nsplits_take_move_behind {x : Step n} :
    ∀ {M U : List (Step n)}, (∀ y ∈ M, y.split = false) →
      ∀ k, nsplits ((M ++ x :: U).take k) ≤ nsplits ((x :: (M ++ U)).take k)
  | [], U, _, k => le_refl _
  | y :: M, U, hM, k => by
    have hy : y.split = false := hM y (by simp)
    have ih := nsplits_take_move_behind (x := x) (M := M) (U := U) (fun z hz => hM z (by simp [hz]))
    cases k with
    | zero => simp
    | succ k =>
      have h1 : nsplits ((y :: M ++ x :: U).take (k + 1)) = nsplits ((M ++ x :: U).take k) := by
        simp [nsplits, hy]
      rw [h1]
      refine (ih k).trans ?_
      -- removing the move y from behind x does not add splits to a prefix
      cases k with
      | zero => simp [nsplits]
      | succ k =>
        simp only [List.cons_append, List.take_succ_cons, nsplits, List.countP_cons, hy]
        simp

/-- **Stable partition with tagged moves**: no prefix gains splits. -/
lemma nsplits_take_partition :
    ∀ {M : List (Step n × Bool)}, (∀ x ∈ M, x.2 = true → x.1.split = false) →
      ∀ k, nsplits (((M.filter (·.2)).map Prod.fst ++ (M.filter (fun x => !x.2)).map Prod.fst).take k)
        ≤ nsplits ((M.map Prod.fst).take k)
  | [], _, k => le_refl _
  | x :: M, hM, k => by
    have ih := nsplits_take_partition (M := M) (fun y hy => hM y (by simp [hy]))
    cases hx : x.2 with
    | true =>
      have hxs : x.1.split = false := hM x (by simp) hx
      simp only [List.filter_cons, hx, ite_true, List.map_cons, Bool.not_true, Bool.false_eq_true,
        ite_false, List.cons_append]
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.take_succ_cons, nsplits, List.countP_cons, hxs]
        simpa [nsplits] using ih k
    | false =>
      simp only [List.filter_cons, hx, Bool.false_eq_true, ite_false, List.map_cons, Bool.not_false,
        ite_true]
      have hmoves : ∀ y ∈ (M.filter (·.2)).map Prod.fst, y.split = false := by
        intro y hy
        simp only [List.mem_map, List.mem_filter] at hy
        obtain ⟨z, ⟨hz, hzt⟩, rfl⟩ := hy
        exact hM z (by simp [hz]) hzt
      refine (nsplits_take_move_behind hmoves k).trans ?_
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.take_succ_cons, nsplits, List.countP_cons]
        have := ih k
        simp only [nsplits] at this
        omega

lemma nsplits_take_append_le {A B C B' : List (Step n)} (hlen : B'.length = B.length)
    (hB : ∀ k, nsplits (B'.take k) ≤ nsplits (B.take k)) :
    ∀ k, nsplits ((A ++ B' ++ C).take k) ≤ nsplits ((A ++ B ++ C).take k) := by
  intro k
  simp only [List.take_append, nsplits, List.countP_append, List.length_append, hlen]
  have := hB (k - A.length)
  have h2 := hB B.length
  simp only [nsplits] at this h2
  rw [List.take_of_length_le (le_of_eq hlen), List.take_of_length_le le_rfl] at h2
  omega

/-! ### The last event on a variable -/

/-- A step that avoids the variable of `l` does not create `l`. -/
lemma Step.mem_of_mem_next_avoids {st : Step n} {P : Finset (Lit n)} {l : Lit n}
    (hv : st.Avoids l.var) (hl : l ∈ st.next P) : l ∈ P := by
  rcases Finset.mem_insert.1 hl with h | h
  · exact absurd (h ▸ rfl) hv.2
  · exact st.base_subset P h

/-- If `p` holds a token at time `k`, then either nothing touched `p`'s variable before and `p` is
initial, or the last event on that variable before `k` brought a token onto `p` or was a split
from `p`. -/
lemma last_var_event {T : Task n} {P₀ Q : Finset (Lit n)} {ss : List (Step n)}
    (hrun : TGRun T P₀ ss Q) (hcons : Consistent P₀) {p : Lit n} :
    ∀ k (hk : k ≤ ss.length), p ∈ conf P₀ ss k →
      ((∀ j (hj : j < ss.length), j < k → ss[j].Avoids p.var) ∧ p ∈ P₀) ∨
      ∃ e, ∃ he : e < k, (∀ j (hj : j < ss.length), e < j → j < k → ss[j].Avoids p.var) ∧
        ((ss[e]'(by omega)).act.eff = p ∨
          ((ss[e]'(by omega)).split = true ∧ (ss[e]'(by omega)).act.pre = p)) := by
  intro k hk hp
  induction k with
  | zero => left; exact ⟨fun j _ hj => absurd hj (Nat.not_lt_zero _), by simpa using hp⟩
  | succ k ih =>
    rw [conf_succ P₀ ss k (by omega)] at hp
    by_cases hav : ss[k].Avoids p.var
    · rcases ih (by omega) (Step.mem_of_mem_next_avoids hav hp) with ⟨hg, hp0⟩ | ⟨e, he, hg, hc⟩
      · left
        refine ⟨fun j hj hjk => ?_, hp0⟩
        rcases Nat.lt_or_ge j k with h' | h'
        · exact hg j hj h'
        · obtain rfl : j = k := by omega
          exact hav
      · right
        refine ⟨e, by omega, fun j hj h1 h2 => ?_, hc⟩
        rcases Nat.lt_or_ge j k with h' | h'
        · exact hg j hj h1 h'
        · obtain rfl : j = k := by omega
          exact hav
    · right
      refine ⟨k, by omega, fun j hj h1 h2 => absurd h2 (by omega), ?_⟩
      by_cases heff : ss[k].act.eff = p
      · exact Or.inl heff
      · right
        have hval := (valid_conf hrun k (by omega)).2
        have hcc := consistent_conf hrun hcons k (by omega)
        have hpb : p ∈ ss[k].base (conf P₀ ss k) := by
          rcases Finset.mem_insert.1 hp with h' | h'
          · exact absurd h'.symm heff
          · exact h'
        have hpC := ss[k].base_subset _ hpb
        -- the step touches var p, but not through its effect
        have heffv : ss[k].act.eff.var ≠ p.var := fun h' => hval.2 p hpb h'.symm
        have hprev : ss[k].act.pre.var = p.var := by
          by_contra h'
          exact hav ⟨h', heffv⟩
        have hpre : ss[k].act.pre = p := hcc _ hval.1 _ hpC hprev
        refine ⟨?_, hpre⟩
        by_contra hs
        simp only [Bool.not_eq_true] at hs
        rw [Step.base_of_move _ hs, hpre] at hpb
        exact (Finset.notMem_erase p _) hpb

/-! ### The corollary -/

/-- A shortest solution whose token-time is minimal among all shortest solutions. -/
def PhiMin (T : Task n) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  IsShortest T P₀ ss ∧ ∀ P' ss', IsShortest T P' ss' → phi P₀ ss ≤ phi P' ss'

lemma pastBlock_length (ss : List (Step n)) (k₁ k₂ : ℕ) (hk₂ : k₂ < ss.length) :
    (pastBlock ss k₁ k₂ hk₂).length = k₂ - k₁ := by
  simp [pastBlock]

open Classical in
lemma pastBlock_getElem (ss : List (Step n)) (k₁ k₂ : ℕ) (hk₂ : k₂ < ss.length) (i : ℕ)
    (hi : i < (pastBlock ss k₁ k₂ hk₂).length) :
    (pastBlock ss k₁ k₂ hk₂)[i] =
      (ss[k₁ + 1 + i]'(by rw [pastBlock_length] at hi; omega),
        decide (CLe ss (k₁ + 1 + i) k₂)) := by
  simp [pastBlock]

lemma length_filter_add_not {α : Type*} (f : α → Bool) :
    ∀ l : List α, (l.filter f).length + (l.filter (fun x => !f x)).length = l.length
  | [] => rfl
  | x :: l => by
    have := length_filter_add_not f l
    cases h : f x <;> simp [h] <;> omega

lemma getElem_congr_list {α : Type*} {l l' : List α} (h : l = l') {i : ℕ} (hi : i < l.length) :
    l[i] = l'[i]'(h ▸ hi) := by subst h; rfl

lemma getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j) (hi : i < l.length) :
    l[i] = l[j]'(h ▸ hi) := by subst h; rfl

/-- **Delay corollary (causal form).**  In a Φ-minimal shortest solution, let `k₁` move the token
on `p` to `b`, let `k₂ > k₁` be a move that needs `p`, and let every step strictly between them
that lies in the causal past of `k₂` be a move that avoids the variable of `b`.  This is
impossible. -/
theorem delay_causal {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : PhiMin T P₀ ss) {k₁ k₂ : ℕ} (hk : k₁ < k₂) (hk₂ : k₂ < ss.length)
    {p b : Lit n} (hpb : p.var ≠ b.var)
    (hk₁ : (ss[k₁]'(by omega)).split = false ∧ (ss[k₁]'(by omega)).act.pre = p ∧
      (ss[k₁]'(by omega)).act.eff = b)
    (hk₂s : ss[k₂].split = false) (hk₂p : ss[k₂].act.pre = p)
    (hΔ : ∀ j (hj : j < ss.length), k₁ < j → j < k₂ → CLe ss j k₂ →
      ss[j].split = false ∧ ss[j].Avoids b.var) : False := by
  classical
  have hsh := h.1
  have hrun := hsh.1.2
  set M := pastBlock ss k₁ k₂ hk₂ with hM
  have hMlen : M.length = k₂ - k₁ := pastBlock_length ss k₁ k₂ hk₂
  -- the elements of the block
  have hMel : ∀ i (hi : i < M.length), M[i] =
      (ss[k₁ + 1 + i]'(by omega), decide (CLe ss (k₁ + 1 + i) k₂)) := fun i hi =>
    pastBlock_getElem ss k₁ k₂ hk₂ i hi
  have hMne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : M.getLast hMne = (ss[k₂], true) := by
    rw [List.getLast_eq_getElem, hMel]
    have hidx : k₁ + 1 + (M.length - 1) = k₂ := by omega
    simp only [Prod.mk.injEq, decide_eq_true_eq]
    exact ⟨getElem_congr_idx ss hidx _, hidx ▸ Relation.ReflTransGen.refl⟩
  set M0 := M.dropLast with hM0
  have hMsplit : M = M0 ++ [(ss[k₂], true)] := by
    rw [hM0, ← hlast]; exact (List.dropLast_append_getLast hMne).symm
  set Tg0 := (M0.filter (·.2)).map Prod.fst with hTg0
  set Ug := (M.filter (fun x => !x.2)).map Prod.fst with hUg
  have hTg : (M.filter (·.2)).map Prod.fst = Tg0 ++ [ss[k₂]] := by
    conv_lhs => rw [hMsplit]
    simp [List.filter_append, hTg0]
  -- the elements of Tg0 are steps of Δ strictly between k₁ and k₂
  have hTg0mem : ∀ y ∈ Tg0, ∃ j, ∃ hj : j < ss.length, k₁ < j ∧ j < k₂ ∧ CLe ss j k₂ ∧ y = ss[j] := by
    intro y hy
    simp only [hTg0, List.mem_map, List.mem_filter] at hy
    obtain ⟨x, ⟨hx, hxt⟩, rfl⟩ := hy
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.1 hx
    have hi' : i < M.length - 1 := by simpa [hM0] using hi
    have e1 : x = M[i]'(by omega) := by rw [← hxi]; simp [hM0]
    rw [e1, hMel i (by omega)] at hxt ⊢
    simp only [decide_eq_true_eq] at hxt
    exact ⟨k₁ + 1 + i, by omega, by omega, by omega, hxt, rfl⟩
  -- the re-interleaved run
  set A := ss.take (k₁ + 1) with hA
  set C := ss.drop (k₂ + 1) with hC
  set ss' := A ++ ((Tg0 ++ [ss[k₂]]) ++ Ug) ++ C with hss'
  have hrun' : TGRun T P₀ ss' T.goal := by
    have := run_partition_past hrun hk hk₂
    rw [← hM, hTg] at this
    exact this
  have hAlen : A.length = k₁ + 1 := by simp [hA]; omega
  have hClen : C.length = ss.length - (k₂ + 1) := by simp [hC]
  have hTU : Tg0.length + 1 + Ug.length = k₂ - k₁ := by
    have := length_filter_add_not (fun x : Step n × Bool => x.2) M
    have h2 := congrArg List.length hTg
    simp only [List.length_map, List.length_append, List.length_singleton] at h2
    simp only [hUg, List.length_map]
    omega
  have hlen : ss'.length = ss.length := by
    simp only [hss', List.length_append, List.length_singleton, hAlen, hClen]; omega
  have hsh' : IsShortest T P₀ ss' :=
    ⟨⟨hsh.1.1, hrun'⟩, fun P' s' hs' => by rw [hlen]; exact hsh.2 P' s' hs'⟩
  -- token-time does not grow
  have hphi : phi P₀ ss' ≤ phi P₀ ss := by
    rw [phi_eq hrun', phi_eq hrun, hlen]
    apply Finset.sum_le_sum
    intro k _
    have hdecomp : ss = A ++ M.map Prod.fst ++ C := by
      rw [hM, pastBlock_map_fst ss hk hk₂, hA, hC]
      have e1 : (ss.drop (k₁ + 1)).drop (k₂ - k₁) = ss.drop (k₂ + 1) := by
        rw [List.drop_drop]; congr 1; omega
      rw [List.append_assoc, ← e1, List.take_append_drop, List.take_append_drop]
    have hpart := nsplits_take_partition (M := M) (by
      intro x hx hxt
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [hMel i hi] at hxt ⊢
      simp only [decide_eq_true_eq] at hxt
      rcases Nat.lt_or_ge (k₁ + 1 + i) k₂ with h1 | h1
      · exact (hΔ _ (by omega) (by omega) h1 hxt).1
      · have hidx : k₁ + 1 + i = k₂ := by omega
        rw [getElem_congr_idx ss hidx]; exact hk₂s)
    rw [hTg] at hpart
    have hl : ((Tg0 ++ [ss[k₂]]) ++ Ug).length = (M.map Prod.fst).length := by
      simp only [List.length_append, List.length_singleton, List.length_map]; omega
    have := nsplits_take_append_le (A := A) (C := C) hl hpart k
    rw [← hdecomp] at this
    have h3 : nsplits (ss'.take k) ≤ nsplits (ss.take k) := by rw [hss']; exact this
    omega
  -- positions in the new run
  set k₂' := k₁ + 1 + Tg0.length with hk₂'
  have hk₂'L : k₂' < ss'.length := by rw [hlen]; omega
  have hpre : ∀ j (hj : j < ss'.length), j ≤ k₁ → ss'[j] = ss[j]'(by omega) := by
    intro j hj hjk
    have e : ss' = A ++ (((Tg0 ++ [ss[k₂]]) ++ Ug) ++ C) := by simp [hss', List.append_assoc]
    rw [getElem_congr_list e hj, List.getElem_append_left (by omega)]
    simp [hA]
  have hmid : ∀ i (hi : i < Tg0.length) (hj : k₁ + 1 + i < ss'.length),
      ss'[k₁ + 1 + i] = Tg0[i] := by
    intro i hi hj
    have e : ss' = (A ++ Tg0) ++ (ss[k₂] :: (Ug ++ C)) := by simp [hss', List.append_assoc]
    rw [getElem_congr_list e hj, List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
    exact getElem_congr_idx Tg0 (by omega) _
  have hk2pos : ss'[k₂'] = ss[k₂] := by
    have e : ss' = (A ++ Tg0) ++ (ss[k₂] :: (Ug ++ C)) := by simp [hss', List.append_assoc]
    rw [getElem_congr_list e hk₂'L, List.getElem_append_right (by simp; omega)]
    have h0 : k₂' - (A ++ Tg0).length = 0 := by simp [hAlen]; omega
    rw [getElem_congr_idx _ h0]
    rfl
  -- hypotheses of the delay lemmas in the new run
  have hk₁' : (ss'[k₁]'(by omega)).split = false ∧ (ss'[k₁]'(by omega)).act.pre = p ∧
      (ss'[k₁]'(by omega)).act.eff = b := by
    rw [hpre k₁ (by omega) le_rfl]; exact hk₁
  have hbetween : ∀ j (hj : j < ss'.length), k₁ < j → j < k₂' →
      ss'[j].split = false ∧ ss'[j].Avoids b.var := by
    intro j hj h1 h2
    have hj' : j = k₁ + 1 + (j - k₁ - 1) := by omega
    rw [getElem_congr_idx ss' hj', hmid (j - k₁ - 1) (by omega)]
    obtain ⟨j0, hj0, h3, h4, h5, he⟩ := hTg0mem _ (List.getElem_mem _)
    rw [he]; exact hΔ j0 hj0 h3 h4 h5
  have hstay' : ∀ j (hj : j < ss'.length), k₁ < j → j < k₂' → ss'[j].Avoids b.var :=
    fun j hj h1 h2 => (hbetween j hj h1 h2).2
  have hmoves' : ∀ j (hj : j < ss'.length), k₁ < j → j < k₂' → ss'[j].split = false :=
    fun j hj h1 h2 => (hbetween j hj h1 h2).1
  have hk₂p' : ss'[k₂'].act.pre = p := by rw [hk2pos]; exact hk₂p
  -- the token on p at k₁: where did it come from?
  have hpC : p ∈ conf P₀ ss k₁ := hk₁.2.1 ▸ (valid_conf hrun k₁ (by omega)).2.1
  have hcons := consistent_of_subset_lits hsh.1.1
  -- a strictly better shortest solution contradicts Φ-minimality
  have hbetter : ∀ P' ss'', IsTGSolution T P' ss'' → ss''.length = ss'.length →
      phi P' ss'' < phi P₀ ss' → False := by
    intro P' ss'' hsol hl hlt
    have hs'' : IsShortest T P' ss'' :=
      ⟨hsol, fun P'' s'' hs'' => by rw [hl, hlen]; exact hsh.2 P'' s'' hs''⟩
    have := h.2 P' ss'' hs''
    omega
  rcases last_var_event hrun hcons k₁ (by omega) hpC with ⟨hg, hp0⟩ | ⟨e, he, hg, hc⟩
  · -- the token was initial
    have hgap' : ∀ j (hj : j < ss'.length), j < k₁ → ss'[j].Avoids p.var := by
      intro j hj hjk; rw [hpre j hj hjk.le]; exact hg j (by omega) hjk
    obtain ⟨ss'', hsol'', hl'', hlt''⟩ := delay_initial ⟨hsh.1.1, hrun'⟩ (by omega : k₁ < k₂')
      hk₂'L hpb hp0 hgap' hk₁' hstay' hmoves' hk₂p'
    exact hbetter _ _ hsol'' hl'' hlt''
  · have hgap' : ∀ j (hj : j < ss'.length), e < j → j < k₁ → ss'[j].Avoids p.var := by
      intro j hj h1 h2; rw [hpre j hj h2.le]; exact hg j (by omega) h1 h2
    have hee : ss'[e]'(by omega) = ss[e]'(by omega) := hpre e (by omega) (by omega)
    rcases hc with heff | hsplit
    · -- the token arrived on p: the run is not shortest
      exact delay_arrival hsh' he (by omega : k₁ < k₂') hk₂'L hpb (by rw [hee]; exact heff)
        hgap' hk₁' hstay' hk₂p'
    · -- the token is the staying copy of a split from p: smaller token-time
      obtain ⟨ss'', hsol'', hl'', hlt''⟩ := delay_split ⟨hsh.1.1, hrun'⟩ he
        (by omega : k₁ < k₂') hk₂'L hpb (by rw [hee]; exact hsplit) hgap' hk₁' hstay' hmoves' hk₂p'
      exact hbetter _ _ hsol'' hl'' (lt_of_lt_of_le hlt'' le_rfl)

end STRIPS.OneOne
