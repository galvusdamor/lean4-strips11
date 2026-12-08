import StripsOneOne.Tokens

/-!
# The Delay lemma (HANDOFF.md §28a)

Take a TG run with steps `e < k₁ < k₂`.  Step `k₁` moves a token `X` from `p` to `b`, step `k₂`
needs a token on `p`, nothing between `e` and `k₁` touches the variable of `p`, and nothing between
`k₁` and `k₂` touches the variable of `b` (`X` stays on `b`).  Then using the action of `k₁` as a
split just before `k₂` does the same job.

* `delay_arrival`: if step `e` puts `X` on `p`, the run is not shortest.  After the delay the
  token on `p` between `e` and `k₁` is useless, and the run can be shortened by one.  The proof
  goes through *relaxed* configuration sequences, in which tokens may vanish (`exec_of_rseq`):
  they still give plans, and a plan gives a TG solution that is not longer (Theorem A).
* `delay_split`: if step `e` is a split from `p`, the delayed run has the same length and strictly
  smaller token-time `phi` (the sum of the configuration sizes), provided the steps between `k₁`
  and `k₂` are moves.  `delay_initial`: the same when the token on `p` is initial and nothing
  touched `p`'s variable before; the new run starts without it.

In HANDOFF §28a these hypotheses are obtained from a novelty-free window of causal-past Sep⁺ by
postponing the events between `k₁` and `k₂` outside the causal past of `k₂`.  That
re-interleaving is not formalised here: the lemmas are stated for the re-interleaved run.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- The step touches neither the precondition variable nor the effect variable `v`. -/
def Step.Avoids (st : Step n) (v : Fin n) : Prop := st.act.pre.var ≠ v ∧ st.act.eff.var ≠ v

/-- The token-time of a run: the sum of the sizes of its configurations before each step. -/
def phi (P : Finset (Lit n)) (ss : List (Step n)) : ℕ :=
  ∑ t ∈ Finset.range ss.length, (conf P ss t).card

lemma Task.Exec.append {T : Task n} {s s' s'' : State n} {π₁ π₂ : List (Act n)}
    (h₁ : T.Exec s π₁ s') (h₂ : T.Exec s' π₂ s'') : T.Exec s (π₁ ++ π₂) s'' := by
  induction h₁ with
  | nil s => simpa using h₂
  | cons ha hp _ ih => exact .cons ha hp (ih h₂)

/-! ### Relaxed configuration sequences -/

/-- A relaxed transition: tokens vanish (`none`), or a valid step is taken and then tokens may
vanish. -/
def RStep (T : Task n) (C C' : Finset (Lit n)) : Option (Step n) → Prop
  | none => C' ⊆ C
  | some st => st.act ∈ T.acts ∧ st.Valid C ∧ C' ⊆ st.next C

/-- The actions of the steps taken in the first `L` transitions. -/
def rplan (o : ℕ → Option (Step n)) (L : ℕ) : List (Act n) :=
  (List.range L).filterMap (fun t => (o t).map Step.act)

lemma rplan_succ (o : ℕ → Option (Step n)) (L : ℕ) :
    rplan o (L + 1) = rplan o L ++ ((o L).map Step.act).toList := by
  unfold rplan
  rw [List.range_succ, List.filterMap_append]
  congr 1

open Classical in
lemma rplan_length (o : ℕ → Option (Step n)) :
    ∀ L, (rplan o L).length + ((Finset.range L).filter (fun t => o t = none)).card = L
  | 0 => by simp [rplan]
  | L + 1 => by
    have ih := rplan_length o L
    rw [rplan_succ, List.length_append, Finset.range_add_one, Finset.filter_insert]
    cases h : o L with
    | none =>
      rw [ite_eq_left rfl, Finset.card_insert_of_notMem (by simp)]
      simp only [Option.map_none, Option.toList_none, List.length_nil]
      omega
    | some st =>
      rw [ite_eq_right (by simp)]
      simp only [Option.map_some, Option.toList_some, List.length_singleton]
      omega

/-- A relaxed sequence gives an executable action sequence; the final tokens hold at the end. -/
theorem exec_of_rseq {T : Task n} {C : ℕ → Finset (Lit n)} {o : ℕ → Option (Step n)} :
    ∀ L, (∀ t < L, RStep T (C t) (C (t + 1)) (o t)) → ∀ s : State n, ↑(C 0) ⊆ lits s →
      ∃ s', T.Exec s (rplan o L) s' ∧ ↑(C L) ⊆ lits s'
  | 0, _, s, hs => ⟨s, by simpa [rplan] using Task.Exec.nil s, hs⟩
  | L + 1, h, s, hs => by
    obtain ⟨s', hex, hL⟩ := exec_of_rseq L (fun t ht => h t (by omega)) s hs
    have hstep := h L (by omega)
    rw [rplan_succ]
    cases ho : o L with
    | none =>
      rw [ho] at hstep
      refine ⟨s', by simpa using hex, fun l hl => hL (hstep hl)⟩
    | some st =>
      rw [ho] at hstep
      obtain ⟨hact, hval, hsub⟩ := hstep
      have hpre : st.act.pre.Holds s' := hL hval.1
      refine ⟨st.act.apply s', ?_, ?_⟩
      · simpa using hex.append (.cons hact hpre (.nil _))
      · intro l hl
        have hl' := hsub hl
        simp only [Step.next, Finset.mem_insert] at hl'
        rcases hl' with rfl | hl'
        · exact Act.eff_holds_apply _ _
        · have hne : l.var ≠ st.act.eff.var := hval.2 l hl'
          exact (Act.holds_apply_of_var_ne hne).2 (hL (st.base_subset _ hl'))

/-! ### Exact sequences given by a step function -/

/-- Steps given as a function, each valid and leading to the next configuration, form a run whose
configurations are the given ones. -/
theorem run_of_fun {T : Task n} :
    ∀ (L : ℕ) (D : ℕ → Finset (Lit n)) (f : ℕ → Step n),
      (∀ t < L, (f t).act ∈ T.acts ∧ (f t).Valid (D t) ∧ (f t).next (D t) = D (t + 1)) →
      TGRun T (D 0) ((List.range L).map f) (D L) ∧
        ∀ t ≤ L, conf (D 0) ((List.range L).map f) t = D t
  | 0, D, f, _ => ⟨by simpa using TGRun.nil (T := T) (D 0), fun t ht => by
      obtain rfl : t = 0 := by omega
      simp⟩
  | L + 1, D, f, h => by
    obtain ⟨hrun, hconf⟩ := run_of_fun L (fun t => D (t + 1)) (fun t => f (t + 1))
      (fun t ht => h (t + 1) (by omega))
    have h0 := h 0 (by omega)
    have hlist : (List.range (L + 1)).map f = f 0 :: (List.range L).map (fun t => f (t + 1)) := by
      rw [List.range_succ_eq_map]; simp [Function.comp_def]
    rw [hlist]
    refine ⟨.cons h0.1 h0.2.1 (by rw [h0.2.2]; exact hrun), fun t ht => ?_⟩
    cases t with
    | zero => simp
    | succ t =>
      simp only [conf]
      rw [h0.2.2]
      exact hconf t (by omega)

/-! ### Single-step facts -/

lemma Step.mem_base_of_ne (st : Step n) {P : Finset (Lit n)} {z : Lit n} (hz : z ≠ st.act.pre)
    (h : z ∈ P) : z ∈ st.base P := by
  unfold Step.base; split
  · exact h
  · exact Finset.mem_erase.2 ⟨hz, h⟩

lemma Step.base_of_split (st : Step n) (h : st.split = true) (P : Finset (Lit n)) :
    st.base P = P := by simp [Step.base, h]

lemma Step.base_of_move (st : Step n) (h : st.split = false) (P : Finset (Lit n)) :
    st.base P = P.erase st.act.pre := by simp [Step.base, h]

/-- A step that avoids the variable of `b` keeps `b` and keeps the rest off `b`'s variable. -/
lemma Step.stay (st : Step n) {P : Finset (Lit n)} {b : Lit n} (hv : st.Avoids b.var)
    (hb : b ∈ P ∧ Free (P.erase b) b.var) : b ∈ st.next P ∧ Free ((st.next P).erase b) b.var := by
  have hbpre : b ≠ st.act.pre := fun h => hv.1 (h ▸ rfl)
  refine ⟨Finset.mem_insert_of_mem (st.mem_base_of_ne hbpre hb.1), fun l hl => ?_⟩
  obtain ⟨hlb, hl⟩ := Finset.mem_erase.1 hl
  rcases Finset.mem_insert.1 hl with rfl | hl
  · exact hv.2
  · exact hb.2 l (Finset.mem_erase.2 ⟨hlb, st.base_subset P hl⟩)

lemma Step.card_next_move_le (st : Step n) {P : Finset (Lit n)} (hs : st.split = false)
    (hp : st.act.pre ∈ P) : (st.next P).card ≤ P.card := by
  unfold Step.next Step.base
  rw [ite_eq_right (by simp [hs])]
  calc (insert st.act.eff (P.erase st.act.pre)).card ≤ (P.erase st.act.pre).card + 1 :=
        Finset.card_insert_le _ _
    _ = P.card := by rw [Finset.card_erase_of_mem hp]; have := Finset.card_pos.2 ⟨_, hp⟩; omega

/-! ### The common setting -/

section Setting

variable {T : Task n} {P₀ Q : Finset (Lit n)} {ss : List (Step n)} {k₁ k₂ : ℕ} {p b : Lit n}

/-- From `k₁ + 1` to `k₂`, the token `X` sits on `b` and is alone on its variable. -/
lemma stay_conf (hrun : TGRun T P₀ ss Q) (hk : k₁ < k₂) (hk₂ : k₂ < ss.length)
    (hk₁ : ss[k₁].split = false ∧ ss[k₁].act.pre = p ∧ ss[k₁].act.eff = b)
    (hstay : ∀ j (hj : j < ss.length), k₁ < j → j < k₂ → ss[j].Avoids b.var) :
    ∀ t, k₁ < t → t ≤ k₂ → b ∈ conf P₀ ss t ∧ Free ((conf P₀ ss t).erase b) b.var := by
  intro t ht1 ht2
  induction t with
  | zero => omega
  | succ t ih =>
    rw [conf_succ P₀ ss t (by omega)]
    by_cases htk : t = k₁
    · subst htk
      have hval := (valid_conf hrun t (by omega)).2
      have hb : ss[t].act.eff = b := hk₁.2.2
      refine ⟨by simp [Step.next, hb], fun l hl => ?_⟩
      obtain ⟨hlb, hl⟩ := Finset.mem_erase.1 hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact absurd hb hlb
      · rw [← hb]; exact hval.2 l hl
    · exact ss[t].stay (hstay t (by omega) (by omega) (by omega)) (ih (by omega) (by omega))

/-- `p` is alone on its variable among the tokens that stay at a move out of `p`. -/
lemma erase_k₁ (hrun : TGRun T P₀ ss Q) (hk₁L : k₁ < ss.length)
    (hk₁ : ss[k₁].split = false ∧ ss[k₁].act.pre = p ∧ ss[k₁].act.eff = b) :
    (conf P₀ ss (k₁ + 1)).erase b = (conf P₀ ss k₁).erase p := by
  have hval := (valid_conf hrun k₁ hk₁L).2
  rw [conf_succ P₀ ss k₁ hk₁L]
  have hbase : ss[k₁].base (conf P₀ ss k₁) = (conf P₀ ss k₁).erase p := by
    simp [Step.base, hk₁.1, hk₁.2.1]
  rw [Step.next, hbase, hk₁.2.2, Finset.erase_insert]
  intro hm
  have := hval.2 b (by rw [hbase]; exact hm)
  exact this (by rw [hk₁.2.2])

end Setting

/-! ### Part 1: if `X` has just arrived on `p`, the run is not shortest -/

/-- **Delay lemma, arrival case.**  In a shortest TG solution, let step `e` put a token on `p`,
let nothing touch the variable of `p` strictly between `e` and `k₁`, let step `k₁` move the token
from `p` to `b`, let nothing touch the variable of `b` strictly between `k₁` and `k₂`, and let step
`k₂` need `p`.  This is impossible. -/
theorem delay_arrival {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {e k₁ k₂ : ℕ} (he : e < k₁) (hk : k₁ < k₂) (hk₂ : k₂ < ss.length)
    {p b : Lit n} (hpb : p.var ≠ b.var)
    (heff : (ss[e]'(by omega)).act.eff = p)
    (hgap : ∀ j (hj : j < ss.length), e < j → j < k₁ → ss[j].Avoids p.var)
    (hk₁ : (ss[k₁]'(by omega)).split = false ∧ (ss[k₁]'(by omega)).act.pre = p ∧
      (ss[k₁]'(by omega)).act.eff = b)
    (hstay : ∀ j (hj : j < ss.length), k₁ < j → j < k₂ → ss[j].Avoids b.var)
    (hk₂p : ss[k₂].act.pre = p) : False := by
  classical
  have hrun := h.1.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  have hpb' : p ≠ b := fun h' => hpb (h' ▸ rfl)
  have hstayC := stay_conf hrun hk hk₂ hk₁ hstay
  -- the relaxed sequence, of length L + 1
  let g : ℕ → Step n := fun t => if ht : t < L then ss[t] else ss[k₁]'(by omega)
  have hg : ∀ t (ht : t < L), g t = ss[t] := fun t ht => dite_eq_left ht
  let D : ℕ → Finset (Lit n) := fun t =>
    if t ≤ e then C t else if t ≤ k₁ then (C t).erase p else if t ≤ k₂ then (C t).erase b
    else C (t - 1)
  let o : ℕ → Option (Step n) := fun t =>
    if t = e ∨ t = k₁ then none else if t < k₂ then some (g t)
    else if t = k₂ then some ⟨(ss[k₁]'(by omega)).act, true⟩ else some (g (t - 1))
  have hseq : ∀ t < L + 1, RStep T (D t) (D (t + 1)) (o t) := by
    intro t ht
    rcases Nat.lt_or_ge t e with hte | hte
    · -- before e: the original steps
      have hD : D t = C t := ite_eq_left (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_left (by omega)
      have ho : o t = some ss[t] := by
        simp only [o]; rw [ite_eq_right (by omega), ite_eq_left (by omega), hg t (by omega)]
      rw [hD, hD', ho, hsucc t (by omega)]
      exact ⟨(hval t (by omega)).1, (hval t (by omega)).2, le_refl _⟩
    rcases Nat.eq_or_lt_of_le hte with hte' | hte
    · obtain rfl : t = e := hte'.symm
      -- step e vanishes, and with it the token on p
      have hD : D t = C t := ite_eq_left le_rfl
      have hD' : D (t + 1) = (C (t + 1)).erase p := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have ho : o t = none := ite_eq_left (Or.inl rfl)
      rw [hD, hD', ho, hsucc t (by omega)]
      simp only [RStep]
      rw [Step.next, heff]
      exact (Finset.erase_insert_subset _ _).trans (Step.base_subset _ _)
    rcases Nat.lt_or_ge t k₁ with htk | htk
    · -- between e and k₁: the steps avoid p's variable
      have hD : D t = (C t).erase p := by simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (t + 1) = (C (t + 1)).erase p := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have ho : o t = some ss[t] := by
        simp only [o]; rw [ite_eq_right (by omega), ite_eq_left (by omega), hg t (by omega)]
      have hav := hgap t (by omega) hte htk
      rw [hD, hD', ho, hsucc t (by omega)]
      refine ⟨(hval t (by omega)).1, Step.valid_erase (hval t (by omega)).2
        (fun h' => hav.1 (h' ▸ rfl)), ?_⟩
      rw [Step.next_erase _ _ (fun h' => hav.2 (h' ▸ rfl))]
    rcases Nat.eq_or_lt_of_le htk with htk' | htk
    · obtain rfl : t = k₁ := htk'.symm
      -- step k₁ vanishes: X disappears from p and does not reach b
      have hD : D t = (C t).erase p := by simp only [D]; rw [ite_eq_right (by omega), ite_eq_left le_rfl]
      have hD' : D (t + 1) = (C (t + 1)).erase b := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have ho : o t = none := ite_eq_left (Or.inr rfl)
      rw [hD, hD', ho, erase_k₁ hrun (by omega) hk₁]
      simp only [RStep]
      exact le_refl _
    rcases Nat.lt_or_ge t k₂ with htk₂ | htk₂
    · -- between k₁ and k₂: the steps avoid b's variable
      have hD : D t = (C t).erase b := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (t + 1) = (C (t + 1)).erase b := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have ho : o t = some ss[t] := by
        simp only [o]; rw [ite_eq_right (by omega), ite_eq_left htk₂, hg t (by omega)]
      have hav := hstay t (by omega) htk htk₂
      rw [hD, hD', ho, hsucc t (by omega)]
      refine ⟨(hval t (by omega)).1, Step.valid_erase (hval t (by omega)).2
        (fun h' => hav.1 (h' ▸ rfl)), ?_⟩
      rw [Step.next_erase _ _ (fun h' => hav.2 (h' ▸ rfl))]
    rcases Nat.eq_or_lt_of_le htk₂ with htk₂' | htk₂
    · obtain rfl : t = k₂ := htk₂'.symm
      -- the delayed action, as a split from p, puts X back on b
      have hD : D t = (C t).erase b := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left le_rfl]
      have hD' : D (t + 1) = C t := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      have ho : o t = some ⟨(ss[k₁]'(by omega)).act, true⟩ := by
        simp only [o]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial]
      obtain ⟨hbC, hfree⟩ := hstayC t htk le_rfl
      have hpC : p ∈ C t := hk₂p ▸ (hval t (by omega)).2.1
      rw [hD, hD', ho]
      refine ⟨(hval k₁ (by omega)).1, ⟨?_, ?_⟩, ?_⟩
      · rw [hk₁.2.1]; exact Finset.mem_erase.2 ⟨hpb', hpC⟩
      · rw [Step.base_of_split _ rfl, hk₁.2.2]; exact hfree
      · show C t ⊆ Step.next _ _
        rw [Step.next, Step.base_of_split _ rfl, hk₁.2.2, Finset.insert_erase hbC]
    · -- after k₂: the original steps, shifted by one
      have hD : D t = C (t - 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hD' : D (t + 1) = C (t - 1 + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
      have ho : o t = some ss[t - 1] := by
        simp only [o]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          hg (t - 1) (by omega)]
      rw [hD, hD', ho, hsucc (t - 1) (by omega)]
      exact ⟨(hval (t - 1) (by omega)).1, (hval (t - 1) (by omega)).2, le_refl _⟩
  -- the relaxed sequence gives a plan with L - 1 actions
  have hD0 : D 0 = P₀ := by simp only [D]; rw [ite_eq_left (Nat.zero_le _)]; simp [C]
  have hDL : D (L + 1) = T.goal := by
    simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa [C] using conf_length hrun
  obtain ⟨s', hex, hgoal⟩ := exec_of_rseq (L + 1) hseq T.init (by rw [hD0]; exact h.1.1)
  have hplan : T.IsPlan (rplan o (L + 1)) := ⟨s', hex, fun l hl => hgoal (by rw [hDL]; exact hl)⟩
  have hlen : (rplan o (L + 1)).length + 2 ≤ L + 1 := by
    have h1 := rplan_length o (L + 1)
    have h2 : ({e, k₁} : Finset ℕ) ⊆ (Finset.range (L + 1)).filter (fun t => o t = none) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simp only [o]; rw [ite_eq_left (by omega)]
    have h3 := Finset.card_le_card h2
    rw [Finset.card_pair (by omega)] at h3
    omega
  obtain ⟨P₁, ss₁, hsol₁, hlen₁⟩ := tgSolution_of_plan hplan
  have := h.2 P₁ ss₁ hsol₁
  omega

/-! ### Part 2: if `X` is the staying copy of a split from `p`, the delay lowers the token-time -/

/-- **Delay lemma, split case.**  In a TG solution, let step `e` be a split from `p`, let nothing
touch the variable of `p` strictly between `e` and `k₁`, let step `k₁` move the token from `p` to
`b`, let the steps strictly between `k₁` and `k₂` be moves that avoid the variable of `b`, and let
step `k₂` need `p`.  Turning step `e` into a move and using the action of `k₁` as a split just
before `k₂` gives a TG solution of the same length with smaller token-time. -/
theorem delay_split {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (hsol : IsTGSolution T P₀ ss) {e k₁ k₂ : ℕ} (he : e < k₁) (hk : k₁ < k₂)
    (hk₂ : k₂ < ss.length) {p b : Lit n} (hpb : p.var ≠ b.var)
    (hsplit : (ss[e]'(by omega)).split = true ∧ (ss[e]'(by omega)).act.pre = p)
    (hgap : ∀ j (hj : j < ss.length), e < j → j < k₁ → ss[j].Avoids p.var)
    (hk₁ : (ss[k₁]'(by omega)).split = false ∧ (ss[k₁]'(by omega)).act.pre = p ∧
      (ss[k₁]'(by omega)).act.eff = b)
    (hstay : ∀ j (hj : j < ss.length), k₁ < j → j < k₂ → ss[j].Avoids b.var)
    (hmoves : ∀ j (hj : j < ss.length), k₁ < j → j < k₂ → ss[j].split = false)
    (hk₂p : ss[k₂].act.pre = p) :
    ∃ ss', IsTGSolution T P₀ ss' ∧ ss'.length = ss.length ∧ phi P₀ ss' < phi P₀ ss := by
  classical
  have hrun := hsol.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  have hpb' : p ≠ b := fun h' => hpb (h' ▸ rfl)
  have hstayC := stay_conf hrun hk hk₂ hk₁ hstay
  have hk1eq := erase_k₁ hrun (by omega) hk₁
  let g : ℕ → Step n := fun t => if ht : t < L then ss[t] else ss[k₁]'(by omega)
  have hg : ∀ t (ht : t < L), g t = ss[t] := fun t ht => dite_eq_left ht
  let D : ℕ → Finset (Lit n) := fun t =>
    if t ≤ e then C t else if t ≤ k₁ then (C t).erase p else if t < k₂ then (C (t + 1)).erase b
    else C t
  let f : ℕ → Step n := fun t =>
    if t = e then ⟨(ss[e]'(by omega)).act, false⟩ else if t < k₁ then g t
    else if t + 1 < k₂ then g (t + 1) else if t + 1 = k₂ then ⟨(ss[k₁]'(by omega)).act, true⟩
    else g t
  -- in the middle, D is the original configuration one step ahead, without b
  have hDmid : ∀ t, k₁ ≤ t → t < k₂ → D t = (C (t + 1)).erase b := by
    intro t h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · simp only [D]; rw [ite_eq_right (by omega), ite_eq_left le_rfl, hk1eq]
    · simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  have hstep : ∀ t < L, (f t).act ∈ T.acts ∧ (f t).Valid (D t) ∧ (f t).next (D t) = D (t + 1) := by
    intro t ht
    rcases Nat.lt_or_ge t e with hte | hte
    · have hD : D t = C t := ite_eq_left (by omega)
      have hD' : D (t + 1) = C (t + 1) := ite_eq_left (by omega)
      have hf : f t = ss[t] := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_left (by omega), hg t ht]
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, (hval t ht).2, rfl⟩
    rcases Nat.eq_or_lt_of_le hte with hte' | hte
    · obtain rfl : t = e := hte'.symm
      -- the split at e becomes a move
      have hD : D t = C t := ite_eq_left le_rfl
      have hD' : D (t + 1) = (C (t + 1)).erase p := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hf : f t = ⟨ss[t].act, false⟩ := ite_eq_left rfl
      obtain ⟨hact, hpre, hfree⟩ := (hval t ht)
      have hbase : ss[t].base (C t) = C t := by simp [Step.base, hsplit.1]
      rw [hbase] at hfree
      have hpC : p ∈ C t := hsplit.2 ▸ hpre
      have hne : ss[t].act.eff ≠ p := fun h' => hfree p hpC (by rw [h'])
      rw [hD, hD', hf, hsucc t ht]
      refine ⟨hact, ⟨hpre, ?_⟩, ?_⟩
      · rw [Step.base_of_move _ rfl]; exact Step.free_erase hfree _
      · rw [Step.next, Step.base_of_move _ rfl, Step.next, Step.base_of_split _ hsplit.1]
        show insert _ ((C t).erase ss[t].act.pre) = _
        rw [hsplit.2, Finset.erase_insert_of_ne hne]
    rcases Nat.lt_or_ge t k₁ with htk | htk
    · have hD : D t = (C t).erase p := by simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hD' : D (t + 1) = (C (t + 1)).erase p := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hf : f t = ss[t] := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_left htk, hg t ht]
      have hav := hgap t ht hte htk
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, Step.valid_erase (hval t ht).2 (fun h' => hav.1 (h' ▸ rfl)),
        Step.next_erase _ _ (fun h' => hav.2 (h' ▸ rfl))⟩
    rcases Nat.lt_or_ge (t + 1) k₂ with htk₂ | htk₂
    · -- the steps between k₁ and k₂, one slot earlier
      have hD := hDmid t htk (by omega)
      have hD' := hDmid (t + 1) (by omega) htk₂
      have hf : f t = ss[t + 1] := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left htk₂, hg (t + 1) (by omega)]
      have hav := hstay (t + 1) (by omega) (by omega) htk₂
      rw [hD, hD', hf, hsucc (t + 1) (by omega)]
      exact ⟨(hval (t + 1) (by omega)).1,
        Step.valid_erase (hval (t + 1) (by omega)).2 (fun h' => hav.1 (h' ▸ rfl)),
        Step.next_erase _ _ (fun h' => hav.2 (h' ▸ rfl))⟩
    rcases Nat.eq_or_lt_of_le htk₂ with htk₂ | htk₂
    · -- the delayed split from p onto b, just before k₂
      have hD : D t = (C k₂).erase b := by rw [hDmid t htk (by omega), htk₂]
      have hD' : D (t + 1) = C k₂ := by
        rw [htk₂]; simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hf : f t = ⟨(ss[k₁]'(by omega)).act, true⟩ := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left htk₂.symm]
      obtain ⟨hbC, hfree⟩ := hstayC k₂ hk le_rfl
      have hpC : p ∈ C k₂ := hk₂p ▸ (hval k₂ hk₂).2.1
      rw [hD, hD', hf]
      refine ⟨(hval k₁ (by omega)).1, ⟨?_, ?_⟩, ?_⟩
      · rw [hk₁.2.1]; exact Finset.mem_erase.2 ⟨hpb', hpC⟩
      · rw [Step.base_of_split _ rfl, hk₁.2.2]; exact hfree
      · rw [Step.next, Step.base_of_split _ rfl, hk₁.2.2, Finset.insert_erase hbC]
    · -- after k₂: the original steps
      have hD : D t = C t := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hD' : D (t + 1) = C (t + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hf : f t = ss[t] := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), hg t ht]
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, (hval t ht).2, rfl⟩
  obtain ⟨hrun', hconf'⟩ := run_of_fun L D f hstep
  have hD0 : D 0 = P₀ := by simp only [D]; rw [ite_eq_left (Nat.zero_le _)]; simp [C]
  have hDL : D L = T.goal := by
    simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa [C] using conf_length hrun
  rw [hD0, hDL] at hrun'
  rw [hD0] at hconf'
  refine ⟨(List.range L).map f, ⟨hsol.1, hrun'⟩, by simp, ?_⟩
  -- token-time: never larger, and smaller just after e
  unfold phi
  rw [List.length_map, List.length_range]
  apply Finset.sum_lt_sum
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [hconf' t ht.le]
    show (D t).card ≤ (C t).card
    simp only [D]
    split_ifs with h1 h2 h3
    · exact le_refl _
    · exact Finset.card_erase_le
    · -- between k₁ and k₂: one step later, but the step is a move, and b is gone
      have hmv := hmoves t (by omega) (by omega) h3
      have hpre := (hval t (by omega)).2.1
      calc ((C (t + 1)).erase b).card ≤ (C (t + 1)).card := Finset.card_erase_le
        _ ≤ (C t).card := by rw [hsucc t (by omega)]; exact ss[t].card_next_move_le hmv hpre
    · exact le_refl _
  · refine ⟨e + 1, Finset.mem_range.2 (by omega), ?_⟩
    rw [hconf' (e + 1) (by omega)]
    show (D (e + 1)).card < (C (e + 1)).card
    have hD' : D (e + 1) = (C (e + 1)).erase p := by
      simp only [D]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hD']
    apply Finset.card_erase_lt_of_mem
    rw [hsucc e (by omega)]
    have hpC : p ∈ C e := hsplit.2 ▸ (hval e (by omega)).2.1
    simp [Step.next, Step.base, hsplit.1, hpC]

/-- **Delay lemma, initial case.**  As `delay_split`, but the token on `p` is initial and nothing
touches the variable of `p` before `k₁`.  Then the run can start without that token. -/
theorem delay_initial {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (hsol : IsTGSolution T P₀ ss) {k₁ k₂ : ℕ} (hk : k₁ < k₂)
    (hk₂ : k₂ < ss.length) {p b : Lit n} (hpb : p.var ≠ b.var) (hp₀ : p ∈ P₀)
    (hgap : ∀ j (hj : j < ss.length), j < k₁ → ss[j].Avoids p.var)
    (hk₁ : (ss[k₁]'(by omega)).split = false ∧ (ss[k₁]'(by omega)).act.pre = p ∧
      (ss[k₁]'(by omega)).act.eff = b)
    (hstay : ∀ j (hj : j < ss.length), k₁ < j → j < k₂ → ss[j].Avoids b.var)
    (hmoves : ∀ j (hj : j < ss.length), k₁ < j → j < k₂ → ss[j].split = false)
    (hk₂p : ss[k₂].act.pre = p) :
    ∃ ss', IsTGSolution T (P₀.erase p) ss' ∧ ss'.length = ss.length ∧
      phi (P₀.erase p) ss' < phi P₀ ss := by
  classical
  have hrun := hsol.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  have hpb' : p ≠ b := fun h' => hpb (h' ▸ rfl)
  have hstayC := stay_conf hrun hk hk₂ hk₁ hstay
  have hk1eq := erase_k₁ hrun (by omega) hk₁
  let g : ℕ → Step n := fun t => if ht : t < L then ss[t] else ss[k₁]'(by omega)
  have hg : ∀ t (ht : t < L), g t = ss[t] := fun t ht => dite_eq_left ht
  let D : ℕ → Finset (Lit n) := fun t =>
    if t ≤ k₁ then (C t).erase p else if t < k₂ then (C (t + 1)).erase b else C t
  let f : ℕ → Step n := fun t =>
    if t < k₁ then g t
    else if t + 1 < k₂ then g (t + 1) else if t + 1 = k₂ then ⟨(ss[k₁]'(by omega)).act, true⟩
    else g t
  have hDmid : ∀ t, k₁ ≤ t → t < k₂ → D t = (C (t + 1)).erase b := by
    intro t h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · simp only [D]; rw [ite_eq_left le_rfl, hk1eq]
    · simp only [D]; rw [ite_eq_right (by omega), ite_eq_left h2]
  have hstep : ∀ t < L, (f t).act ∈ T.acts ∧ (f t).Valid (D t) ∧ (f t).next (D t) = D (t + 1) := by
    intro t ht
    rcases Nat.lt_or_ge t k₁ with htk | htk
    · have hD : D t = (C t).erase p := by simp only [D]; rw [ite_eq_left (by omega)]
      have hD' : D (t + 1) = (C (t + 1)).erase p := by simp only [D]; rw [ite_eq_left (by omega)]
      have hf : f t = ss[t] := by simp only [f]; rw [ite_eq_left htk, hg t ht]
      have hav := hgap t ht htk
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, Step.valid_erase (hval t ht).2 (fun h' => hav.1 (h' ▸ rfl)),
        Step.next_erase _ _ (fun h' => hav.2 (h' ▸ rfl))⟩
    rcases Nat.lt_or_ge (t + 1) k₂ with htk₂ | htk₂
    · have hD := hDmid t htk (by omega)
      have hD' := hDmid (t + 1) (by omega) htk₂
      have hf : f t = ss[t + 1] := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_left htk₂, hg (t + 1) (by omega)]
      have hav := hstay (t + 1) (by omega) (by omega) htk₂
      rw [hD, hD', hf, hsucc (t + 1) (by omega)]
      exact ⟨(hval (t + 1) (by omega)).1,
        Step.valid_erase (hval (t + 1) (by omega)).2 (fun h' => hav.1 (h' ▸ rfl)),
        Step.next_erase _ _ (fun h' => hav.2 (h' ▸ rfl))⟩
    rcases Nat.eq_or_lt_of_le htk₂ with htk₂ | htk₂
    · have hD : D t = (C k₂).erase b := by rw [hDmid t htk (by omega), htk₂]
      have hD' : D (t + 1) = C k₂ := by
        rw [htk₂]; simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hf : f t = ⟨(ss[k₁]'(by omega)).act, true⟩ := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left htk₂.symm]
      obtain ⟨hbC, hfree⟩ := hstayC k₂ hk le_rfl
      have hpC : p ∈ C k₂ := hk₂p ▸ (hval k₂ hk₂).2.1
      rw [hD, hD', hf]
      refine ⟨(hval k₁ (by omega)).1, ⟨?_, ?_⟩, ?_⟩
      · rw [hk₁.2.1]; exact Finset.mem_erase.2 ⟨hpb', hpC⟩
      · rw [Step.base_of_split _ rfl, hk₁.2.2]; exact hfree
      · rw [Step.next, Step.base_of_split _ rfl, hk₁.2.2, Finset.insert_erase hbC]
    · have hD : D t = C t := by simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hD' : D (t + 1) = C (t + 1) := by
        simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hf : f t = ss[t] := by
        simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          hg t ht]
      rw [hD, hD', hf, hsucc t ht]
      exact ⟨(hval t ht).1, (hval t ht).2, rfl⟩
  obtain ⟨hrun', hconf'⟩ := run_of_fun L D f hstep
  have hD0 : D 0 = P₀.erase p := by simp only [D]; rw [ite_eq_left (Nat.zero_le _)]; simp [C]
  have hDL : D L = T.goal := by
    simp only [D]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa [C] using conf_length hrun
  rw [hD0, hDL] at hrun'
  rw [hD0] at hconf'
  refine ⟨(List.range L).map f, ⟨fun l hl => hsol.1 (Finset.mem_of_mem_erase hl), hrun'⟩,
    by simp, ?_⟩
  unfold phi
  rw [List.length_map, List.length_range]
  apply Finset.sum_lt_sum
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [hconf' t ht.le]
    show (D t).card ≤ (C t).card
    simp only [D]
    split_ifs with h1 h2
    · exact Finset.card_erase_le
    · have hmv := hmoves t (by omega) (by omega) h2
      have hpre := (hval t (by omega)).2.1
      calc ((C (t + 1)).erase b).card ≤ (C (t + 1)).card := Finset.card_erase_le
        _ ≤ (C t).card := by rw [hsucc t (by omega)]; exact ss[t].card_next_move_le hmv hpre
    · exact le_refl _
  · refine ⟨0, Finset.mem_range.2 (by omega), ?_⟩
    rw [hconf' 0 (by omega)]
    show (D 0).card < (C 0).card
    have hC0 : C 0 = P₀ := by simp [C]
    rw [hD0, hC0]
    exact Finset.card_erase_lt_of_mem hp₀

end STRIPS.OneOne
