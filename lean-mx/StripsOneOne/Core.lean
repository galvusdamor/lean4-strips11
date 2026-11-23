import StripsOneOne.LapLast

/-!
# The core of LapStar (HANDOFF.md §30, core reduction ★★)

A LapStar window `(a, g)` reduces to a *core* window: `g` is the last step of a Φ-minimal
solution, every step from `a` to `g` lies in the causal past of `g`, and none of these steps is a
novelty event.  The witness then has to lie before `a`.

Proof: cut after `g` (`lapStar_of_last`).  If a step between `a` and `g` in the past of `g` is
novel, it is a witness.  Otherwise re-interleave the steps `a, …, g` so that those in the past of
`g` come first (`run_partition_past` at `a - 1`) and cut after them.  The moved-forward steps are
moves, so token-time does not grow and the result is again Φ-minimal (`phiMin_prefix`).  Token
names, novelty and the causal order of the kept steps survive (`tokAt_core`, the invariant for
literals whose variable no dropped step touches).
-/

namespace STRIPS.OneOne

variable {n : ℕ} {r : Bool}

/-! ### Generic transfer lemmas -/

lemma tokAt_succ_of_avoid {P₀ : Finset (Lit n)} {ss : List (Step n)} {k : ℕ} (hk : k < ss.length)
    {l : Lit n} (h : ¬ ss[k].Touches l.var) : tokAt r P₀ ss (k + 1) l = tokAt r P₀ ss k l := by
  have h1 : l ≠ ss[k].act.eff := fun e => h (Or.inr (by rw [e]))
  have h2 : l ≠ ss[k].act.pre := fun e => h (Or.inl (by rw [e]))
  simp [tokAt, hk, h1, h2]

lemma tokAt_skip {P₀ : Finset (Lit n)} {ss : List (Step n)} {u v : ℕ} (huv : u ≤ v)
    (hv : v ≤ ss.length) {l : Lit n}
    (h : ∀ j (hj : j < ss.length), u ≤ j → j < v → ¬ ss[j].Touches l.var) :
    tokAt r P₀ ss v l = tokAt r P₀ ss u l := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v hv' ih =>
    rw [tokAt_succ_of_avoid (by omega) (h v (by omega) hv' (by omega))]
    exact ih (by omega) (fun j hj h1 h2 => h j hj h1 (by omega))

lemma tokAt_eq_of_take_eq {P₀ : Finset (Lit n)} {l₁ l₂ : List (Step n)} {k : ℕ}
    (h : l₁.take k = l₂.take k) (l : Lit n) : tokAt r P₀ l₁ k l = tokAt r P₀ l₂ k l := by
  rw [← tokAt_take (m := k) P₀ l₁ k le_rfl, h, tokAt_take (m := k) P₀ l₂ k le_rfl]

/-- An order-preserving embedding of the steps of `ss'` into those of `ss`. -/
structure Embeds (ss' ss : List (Step n)) (φ : ℕ → ℕ) : Prop where
  lt : ∀ i, i < ss'.length → φ i < ss.length
  get : ∀ i (hi : i < ss'.length), ss'[i] = ss[φ i]'(lt i hi)
  mono : ∀ i j, i < j → j < ss'.length → φ i < φ j

lemma Embeds.dep {ss' ss : List (Step n)} {φ : ℕ → ℕ} (e : Embeds ss' ss φ) {i j : ℕ}
    (h : Dep ss' i j) : Dep ss (φ i) (φ j) := by
  obtain ⟨hij, hi, hj, hd⟩ := h
  refine ⟨e.mono i j hij hj, e.lt i hi, e.lt j hj, ?_⟩
  rw [e.get i hi, e.get j hj] at hd
  exact hd

lemma Embeds.cLe {ss' ss : List (Step n)} {φ : ℕ → ℕ} (e : Embeds ss' ss φ) {i j : ℕ}
    (h : CLe ss' i j) : CLe ss (φ i) (φ j) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hd ih => exact ih.tail (e.dep hd)

/-! ### The core run -/

open Classical in
/-- The offsets (after `k₁`) of the steps `k₁ + 1, …, g` that lie in the causal past of `g`. -/
noncomputable def coreJ (ss : List (Step n)) (k₁ g : ℕ) : List (Fin (g - k₁)) :=
  (List.finRange (g - k₁)).filter (fun i => decide (CLe ss (k₁ + 1 + i) g))

/-- The steps of the causal past of `g` after `k₁`, in order. -/
noncomputable def coreB (ss : List (Step n)) (k₁ g : ℕ) (hg : g < ss.length) : List (Step n) :=
  (coreJ ss k₁ g).map (fun (i : Fin (g - k₁)) => ss[k₁ + 1 + (i : ℕ)]'(by have := i.isLt; omega))

/-- The run cut down to the steps up to `k₁` and the causal past of `g` after `k₁`. -/
noncomputable def coreRun (ss : List (Step n)) (k₁ g : ℕ) (hg : g < ss.length) : List (Step n) :=
  ss.take (k₁ + 1) ++ coreB ss k₁ g hg

open Classical in
lemma pastBlock_filter (ss : List (Step n)) (k₁ g : ℕ) (hg : g < ss.length) :
    ((pastBlock ss k₁ g hg).filter (·.2)).map Prod.fst = coreB ss k₁ g hg := by
  unfold pastBlock coreB coreJ
  rw [List.ofFn_eq_map, List.filter_map, List.map_map]
  rfl

section CoreRun

variable {ss : List (Step n)} {k₁ g : ℕ} (hg : g < ss.length)

lemma mem_coreJ {i : Fin (g - k₁)} : i ∈ coreJ ss k₁ g ↔ CLe ss (k₁ + 1 + i) g := by
  simp [coreJ]

lemma coreJ_lt {p q : ℕ} (hpq : p < q) (hq : q < (coreJ ss k₁ g).length) :
    ((coreJ ss k₁ g)[p] : ℕ) < (coreJ ss k₁ g)[q] := by
  have hpw : (coreJ ss k₁ g).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  exact List.pairwise_iff_getElem.1 hpw p q (by omega) hq hpq

lemma coreJ_surj {x : ℕ} (h1 : k₁ < x) (h2 : x ≤ g) (hx : CLe ss x g) :
    ∃ p, ∃ hp : p < (coreJ ss k₁ g).length, k₁ + 1 + ((coreJ ss k₁ g)[p] : ℕ) = x := by
  have hmem : (⟨x - (k₁ + 1), by omega⟩ : Fin (g - k₁)) ∈ coreJ ss k₁ g := by
    rw [mem_coreJ]
    have e : k₁ + 1 + (x - (k₁ + 1)) = x := by omega
    simpa [e] using hx
  obtain ⟨p, hp, he⟩ := List.mem_iff_getElem.1 hmem
  exact ⟨p, hp, by rw [he]; simp; omega⟩

lemma coreJ_mem_past {p : ℕ} (hp : p < (coreJ ss k₁ g).length) :
    CLe ss (k₁ + 1 + (coreJ ss k₁ g)[p]) g :=
  mem_coreJ.1 (List.getElem_mem hp)

lemma coreJ_bound {p : ℕ} (hp : p < (coreJ ss k₁ g).length) :
    k₁ + 1 + ((coreJ ss k₁ g)[p] : ℕ) ≤ g := by
  have := ((coreJ ss k₁ g)[p]).isLt; omega

lemma coreRun_length (hk : k₁ < g) :
    (coreRun ss k₁ g hg).length = k₁ + 1 + (coreJ ss k₁ g).length := by
  simp [coreRun, coreB]; omega

lemma coreRun_get_lt (hk : k₁ < g) {i : ℕ} (hi : i < (coreRun ss k₁ g hg).length) (hik : i ≤ k₁) :
    (coreRun ss k₁ g hg)[i] = ss[i]'(by omega) := by
  simp only [coreRun]
  rw [List.getElem_append_left (by simp; omega)]
  simp

lemma coreRun_get_ge (hk : k₁ < g) {p : ℕ} (hp : p < (coreJ ss k₁ g).length)
    (hi : k₁ + 1 + p < (coreRun ss k₁ g hg).length) :
    (coreRun ss k₁ g hg)[k₁ + 1 + p] =
      ss[k₁ + 1 + ((coreJ ss k₁ g)[p] : ℕ)]'(by have := coreJ_bound hp; omega) := by
  simp only [coreRun]
  rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
  simp only [coreB, List.getElem_map]
  have e : k₁ + 1 + p - (ss.take (k₁ + 1)).length = p := by simp; omega
  simp only [e]

/-- Position (in the original run) of the `p`-th kept step after `k₁`. -/
noncomputable def coreσ (ss : List (Step n)) (k₁ g p : ℕ) : ℕ :=
  k₁ + 1 + ((coreJ ss k₁ g).map Fin.val).getD p 0

/-- Original time corresponding to time `k₁ + 1 + p` of the core run. -/
noncomputable def coreτ (ss : List (Step n)) (k₁ g : ℕ) : ℕ → ℕ
  | 0 => k₁ + 1
  | p + 1 => coreσ ss k₁ g p + 1

lemma coreσ_eq {p : ℕ} (hp : p < (coreJ ss k₁ g).length) :
    coreσ ss k₁ g p = k₁ + 1 + ((coreJ ss k₁ g)[p] : ℕ) := by
  unfold coreσ
  rw [List.getD_eq_getElem?_getD]
  simp [hp]

include hg in
lemma coreσ_lt_length {p : ℕ} (hp : p < (coreJ ss k₁ g).length) : coreσ ss k₁ g p < ss.length := by
  rw [coreσ_eq hp]; have := coreJ_bound hp; omega

lemma coreσ_mono {p q : ℕ} (hpq : p < q) (hq : q < (coreJ ss k₁ g).length) :
    coreσ ss k₁ g p < coreσ ss k₁ g q := by
  rw [coreσ_eq (by omega), coreσ_eq hq]; have := coreJ_lt hpq hq; omega

lemma coreτ_le {p : ℕ} (hp : p < (coreJ ss k₁ g).length) : coreτ ss k₁ g p ≤ coreσ ss k₁ g p := by
  cases p with
  | zero => simp [coreτ, coreσ_eq hp]
  | succ q =>
    simp only [coreτ]
    have := coreσ_mono (ss := ss) (k₁ := k₁) (g := g) (by omega : q < q + 1) hp
    omega

/-- Between consecutive kept steps there is no step of the past of `g`. -/
lemma coreJ_gap {p c : ℕ} (hp : p < (coreJ ss k₁ g).length) (hc1 : coreτ ss k₁ g p ≤ c)
    (hc2 : c < coreσ ss k₁ g p) : ¬ CLe ss c g := by
  intro hcg
  have hk1 : k₁ < c := by
    cases p with
    | zero => simp [coreτ] at hc1; omega
    | succ q => simp only [coreτ] at hc1; rw [coreσ_eq (by omega)] at hc1; omega
  have hcg' : c ≤ g := by have := coreJ_bound hp; rw [coreσ_eq hp] at hc2; omega
  obtain ⟨q, hq, hqc⟩ := coreJ_surj hk1 hcg' hcg
  rw [← coreσ_eq hq] at hqc
  rcases Nat.lt_trichotomy q p with h | rfl | h
  · cases p with
    | zero => omega
    | succ p' =>
      simp only [coreτ] at hc1
      rcases Nat.lt_or_ge q p' with h' | h'
      · have := coreσ_mono (ss := ss) (k₁ := k₁) (g := g) h' (by omega : p' < (coreJ ss k₁ g).length)
        omega
      · obtain rfl : q = p' := by omega
        omega
  · omega
  · have := coreσ_mono (ss := ss) (k₁ := k₁) (g := g) h hq; omega

/-- A step before a step of the past of `g` that touches one of its variables is in the past
of `g`. -/
lemma cLe_of_touch {c b : ℕ} (hcb : c < b) (hc : c < ss.length) (hb : b < ss.length)
    (hbg : CLe ss b g) {v : Fin n} (hv : ss[c].Touches v)
    (hv' : v = ss[b].act.pre.var ∨ v = ss[b].act.eff.var) : CLe ss c g := by
  refine Relation.ReflTransGen.head ⟨hcb, hc, hb, ?_⟩ hbg
  rcases hv with h | h <;> rcases hv' with h' | h' <;> rw [h'] at h <;> simp [h]

variable {r : Bool} {P₀ : Finset (Lit n)}

/-- **The token-name invariant of the core run**: on literals whose variable no dropped step has
touched, the core run and the original run carry the same token names. -/
lemma tokAt_core (hk : k₁ < g)
    (hB : ∀ q (hq : q < (coreJ ss k₁ g).length),
      (ss[coreσ ss k₁ g q]'(coreσ_lt_length hg hq)).split = false) :
    ∀ p ≤ (coreJ ss k₁ g).length, ∀ l : Lit n,
      (∀ c (hc : c < ss.length), k₁ < c → c < coreτ ss k₁ g p → ¬ CLe ss c g →
        ¬ ss[c].Touches l.var) →
      tokAt r P₀ (coreRun ss k₁ g hg) (k₁ + 1 + p) l = tokAt r P₀ ss (coreτ ss k₁ g p) l := by
  intro p
  induction p with
  | zero =>
    intro _ l _
    simp only [Nat.add_zero, coreτ]
    apply tokAt_eq_of_take_eq
    rw [coreRun, List.take_left' (by simp; omega)]
  | succ p ih =>
    intro hp l hl
    have hpJ : p < (coreJ ss k₁ g).length := by omega
    set b := coreσ ss k₁ g p with hbdef
    have hbL : b < ss.length := coreσ_lt_length hg hpJ
    have hbg : CLe ss b g := by rw [hbdef, coreσ_eq hpJ]; exact coreJ_mem_past hpJ
    have hτb := coreτ_le (ss := ss) (k₁ := k₁) (g := g) hpJ
    have hk1τ : k₁ < coreτ ss k₁ g p := by
      cases p with
      | zero => simp [coreτ]
      | succ q => simp only [coreτ]; rw [coreσ_eq (by omega)]; omega
    -- the token names before the kept step `b`
    have key : ∀ l' : Lit n, (∀ c (hc : c < ss.length), k₁ < c → c < b + 1 → ¬ CLe ss c g →
        ¬ ss[c].Touches l'.var) →
        tokAt r P₀ (coreRun ss k₁ g hg) (k₁ + 1 + p) l' = tokAt r P₀ ss b l' := by
      intro l' hl'
      rw [ih (by omega) l' (fun c hc h1 h2 h3 => hl' c hc h1 (by omega) h3)]
      symm
      exact tokAt_skip hτb hbL.le (fun j hj h1 h2 =>
        hl' j hj (by omega) (by omega) (coreJ_gap hpJ h1 h2))
    have hpre : tokAt r P₀ (coreRun ss k₁ g hg) (k₁ + 1 + p) ss[b].act.pre =
        tokAt r P₀ ss b ss[b].act.pre := by
      refine key _ (fun c hc h1 h2 h3 ht => h3 ?_)
      rcases Nat.lt_or_ge c b with h | h
      · exact cLe_of_touch h hc hbL hbg ht (Or.inl rfl)
      · obtain rfl : c = b := by omega
        exact hbg
    have hl' := key l (fun c hc h1 h2 h3 => hl c hc h1 (by simpa [coreτ] using h2) h3)
    have hlen := coreRun_length hg hk
    have hi : k₁ + 1 + p < (coreRun ss k₁ g hg).length := by omega
    have he : (coreRun ss k₁ g hg)[k₁ + 1 + p] = ss[b] := by
      rw [coreRun_get_ge hg hk hpJ hi]; congr 1; rw [hbdef, coreσ_eq hpJ]
    rw [show k₁ + 1 + (p + 1) = (k₁ + 1 + p) + 1 by omega]
    simp only [coreτ]
    rw [← hbdef]
    have hbs : ss[b].split = false := hB p hpJ
    simp only [tokAt, hi, hbL, dite_true, he, hbs, hpre, hl']
    simp

/-- **The core run is Φ-minimal** for its end configuration, if the kept steps after `k₁` are
moves and `g` is the last step. -/
lemma phiMin_coreRun {T : Task n} {P₀ : Finset (Lit n)} (h : PhiMin T P₀ ss) (hk : k₁ < g)
    (hlast : g + 1 = ss.length)
    (hB : ∀ i (hi : k₁ + 1 + i < ss.length), i < g - k₁ → CLe ss (k₁ + 1 + i) g →
      ss[k₁ + 1 + i].split = false) :
    ∃ Q hQ, PhiMin (T.withGoal Q hQ) P₀ (coreRun ss k₁ g hg) := by
  classical
  have hrun := h.1.1.2
  set M := pastBlock ss k₁ g hg with hM
  have hMlen : M.length = g - k₁ := pastBlock_length ss k₁ g hg
  have hMel : ∀ i (hi : i < M.length), M[i] =
      (ss[k₁ + 1 + i]'(by omega), decide (CLe ss (k₁ + 1 + i) g)) := fun i hi =>
    pastBlock_getElem ss k₁ g hg i hi
  set A := ss.take (k₁ + 1) with hA
  set Bs := coreB ss k₁ g hg with hBs
  set Cs := (M.filter (fun x => !x.2)).map Prod.fst with hCs
  have hC0 : ss.drop (g + 1) = [] := List.drop_eq_nil_of_le (by omega)
  set full := A ++ (Bs ++ Cs) with hfull
  have hrun' : TGRun T P₀ full T.goal := by
    have := run_partition_past hrun hk hg
    rw [← hM, pastBlock_filter, hC0, List.append_nil] at this
    exact this
  have hAlen : A.length = k₁ + 1 := by simp [hA]; omega
  have hBC : Bs.length + Cs.length = g - k₁ := by
    have := length_filter_add_not (fun x : Step n × Bool => x.2) M
    have h2 := congrArg List.length (pastBlock_filter ss k₁ g hg)
    rw [← hM] at h2
    simp only [List.length_map] at h2
    simp only [hCs, List.length_map, hBs]
    omega
  have hlen : full.length = ss.length := by
    simp only [hfull, List.length_append, hAlen]; omega
  have hphi : phi P₀ full ≤ phi P₀ ss := by
    rw [phi_eq hrun', phi_eq hrun, hlen]
    apply Finset.sum_le_sum
    intro k _
    have hdecomp : ss = A ++ M.map Prod.fst ++ [] := by
      rw [hM, pastBlock_map_fst ss hk hg, hA, List.append_nil]
      have e1 : (ss.drop (k₁ + 1)).drop (g - k₁) = [] := by
        rw [List.drop_drop]; exact List.drop_eq_nil_of_le (by omega)
      conv_lhs => rw [← List.take_append_drop (k₁ + 1) ss,
        ← List.take_append_drop (g - k₁) (ss.drop (k₁ + 1)), e1, List.append_nil]
    have hpart := nsplits_take_partition (M := M) (by
      intro x hx hxt
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [hMel i hi] at hxt ⊢
      simp only [decide_eq_true_eq] at hxt
      exact hB i (by omega) (by omega) hxt)
    rw [pastBlock_filter] at hpart
    have hl : (Bs ++ Cs).length = (M.map Prod.fst).length := by
      simp only [List.length_append, List.length_map]; omega
    have := nsplits_take_append_le (A := A) (C := []) hl hpart k
    rw [← hdecomp, List.append_nil] at this
    have h3 : nsplits (full.take k) ≤ nsplits (ss.take k) := by rw [hfull]; exact this
    omega
  have hΦfull : PhiMin T P₀ full :=
    ⟨⟨⟨h.1.1.1, hrun'⟩, fun P' s' hs' => by rw [hlen]; exact h.1.2 P' s' hs'⟩,
      fun P' s' hs' => hphi.trans (h.2 P' s' hs')⟩
  have he : full = coreRun ss k₁ g hg ++ Cs := by
    simp [hfull, coreRun, hA, hBs, List.append_assoc]
  rw [he] at hΦfull hrun'
  obtain ⟨R, hR, -⟩ := tgRun_append.1 hrun'
  have hcR : Consistent R := by
    have := consistent_conf hR (consistent_of_subset_lits h.1.1.1) _ le_rfl
    rwa [conf_length hR] at this
  have hQ : ∀ l ∈ R, l.neg ∉ R := fun l hl hn => Lit.neg_ne l (hcR _ hn _ hl rfl)
  exact ⟨R, hQ, phiMin_prefix hΦfull hR hQ⟩

/-- Index map from the core run to the original run. -/
noncomputable def coreφ (ss : List (Step n)) (k₁ g i : ℕ) : ℕ :=
  if i ≤ k₁ then i else coreσ ss k₁ g (i - (k₁ + 1))

lemma coreσ_of_mem (_hk : k₁ < g) {x : ℕ} (h1 : k₁ < x) (h2 : x ≤ g) (hx : CLe ss x g) :
    ∃ p, p < (coreJ ss k₁ g).length ∧ coreσ ss k₁ g p = x := by
  obtain ⟨p, hp, he⟩ := coreJ_surj h1 h2 hx
  exact ⟨p, hp, by rw [coreσ_eq hp, he]⟩

lemma coreσ_inj {p q : ℕ} (hp : p < (coreJ ss k₁ g).length) (hq : q < (coreJ ss k₁ g).length)
    (h : coreσ ss k₁ g p = coreσ ss k₁ g q) : p = q := by
  rcases Nat.lt_trichotomy p q with h' | h' | h'
  · have := coreσ_mono h' hq; omega
  · exact h'
  · have := coreσ_mono h' hp; omega

lemma coreσ_le_g {p : ℕ} (hp : p < (coreJ ss k₁ g).length) : coreσ ss k₁ g p ≤ g := by
  rw [coreσ_eq hp]; exact coreJ_bound hp

lemma coreJ_pos (hk : k₁ < g) : 0 < (coreJ ss k₁ g).length := by
  obtain ⟨p, hp, -⟩ := coreσ_of_mem (ss := ss) hk hk le_rfl Relation.ReflTransGen.refl
  omega

lemma coreσ_last (hk : k₁ < g) :
    coreσ ss k₁ g ((coreJ ss k₁ g).length - 1) = g := by
  obtain ⟨p, hp, he⟩ := coreσ_of_mem (ss := ss) hk hk le_rfl Relation.ReflTransGen.refl
  rcases Nat.lt_or_ge p ((coreJ ss k₁ g).length - 1) with h | h
  · have := coreσ_mono (ss := ss) (k₁ := k₁) (g := g) h (by omega)
    have := coreσ_le_g (ss := ss) (k₁ := k₁) (g := g) (p := (coreJ ss k₁ g).length - 1) (by omega)
    omega
  · obtain rfl : p = (coreJ ss k₁ g).length - 1 := by omega
    exact he

lemma coreσ_zero (hk : k₁ < g) (ha : CLe ss (k₁ + 1) g) : coreσ ss k₁ g 0 = k₁ + 1 := by
  obtain ⟨p, hp, he⟩ := coreσ_of_mem (ss := ss) hk (by omega) (by omega) ha
  rcases Nat.eq_zero_or_pos p with rfl | h
  · exact he
  · have := coreσ_mono h hp
    have : k₁ + 1 ≤ coreσ ss k₁ g 0 := by rw [coreσ_eq (by omega)]; omega
    omega

lemma coreRun_take (hk : k₁ < g) {i : ℕ} (hi : i ≤ k₁ + 1) :
    (coreRun ss k₁ g hg).take i = ss.take i := by
  rw [coreRun, List.take_append_of_le_length (by simp; omega), List.take_take]
  congr 1; omega

lemma coreEmbeds (hk : k₁ < g) : Embeds (coreRun ss k₁ g hg) ss (coreφ ss k₁ g) := by
  have hlen := coreRun_length hg hk
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
  · unfold coreφ; split
    · omega
    · exact coreσ_lt_length hg (by omega)
  · unfold coreφ
    by_cases h : i ≤ k₁
    · simp only [h, ite_true]; exact coreRun_get_lt hg hk hi h
    · simp only [h, ite_false]
      have e : i = k₁ + 1 + (i - (k₁ + 1)) := by omega
      have hp : i - (k₁ + 1) < (coreJ ss k₁ g).length := by omega
      rw [getElem_congr_idx _ e, coreRun_get_ge hg hk hp (by omega)]
      exact getElem_congr_idx _ (coreσ_eq hp).symm _
  · unfold coreφ
    by_cases hi : i ≤ k₁ <;> by_cases hj' : j ≤ k₁
    · simp only [hi, hj', ite_true]; exact hij
    · simp only [hi, hj', ite_true, ite_false]
      have hp : j - (k₁ + 1) < (coreJ ss k₁ g).length := by omega
      rw [coreσ_eq hp]; omega
    · omega
    · simp only [hi, hj', ite_false]
      exact coreσ_mono (by omega) (by omega)

variable {r : Bool} {P₀ : Finset (Lit n)}

lemma tokAt_core_pre (hk : k₁ < g)
    (hB : ∀ q (hq : q < (coreJ ss k₁ g).length),
      (ss[coreσ ss k₁ g q]'(coreσ_lt_length hg hq)).split = false)
    {p : ℕ} (hp : p < (coreJ ss k₁ g).length) :
    tokAt r P₀ (coreRun ss k₁ g hg) (k₁ + 1 + p) (ss[coreσ ss k₁ g p]'(coreσ_lt_length hg hp)).act.pre =
      tokAt r P₀ ss (coreσ ss k₁ g p) (ss[coreσ ss k₁ g p]'(coreσ_lt_length hg hp)).act.pre := by
  have hbL := coreσ_lt_length hg hp
  have hbg : CLe ss (coreσ ss k₁ g p) g := by rw [coreσ_eq hp]; exact coreJ_mem_past hp
  have hno : ∀ c (hc : c < ss.length), c < coreσ ss k₁ g p → ¬ CLe ss c g →
      ¬ ss[c].Touches (ss[coreσ ss k₁ g p]'hbL).act.pre.var :=
    fun c hc h1 h2 ht => h2 (cLe_of_touch h1 hc hbL hbg ht (Or.inl rfl))
  have hτ := coreτ_le (ss := ss) (k₁ := k₁) (g := g) hp
  rw [tokAt_core hg hk hB p hp.le _ (fun c hc _ h2 h3 => hno c hc (by omega) h3)]
  symm
  exact tokAt_skip hτ hbL.le (fun j hj h1 h2 => hno j hj h2 (coreJ_gap hp h1 h2))

lemma core_get (hk : k₁ < g) {i : ℕ} (hi : i < (coreRun ss k₁ g hg).length) {j : ℕ}
    (hj : j < ss.length) (hji : j = coreφ ss k₁ g i) : (coreRun ss k₁ g hg)[i] = ss[j] :=
  ((coreEmbeds hg hk).get i hi).trans (getElem_congr_idx ss hji.symm _)

lemma core_tok (hk : k₁ < g)
    (hB : ∀ q (hq : q < (coreJ ss k₁ g).length),
      (ss[coreσ ss k₁ g q]'(coreσ_lt_length hg hq)).split = false)
    {i : ℕ} (hi : i < (coreRun ss k₁ g hg).length) {j : ℕ} (hj : j < ss.length)
    (hji : j = coreφ ss k₁ g i) :
    tokAt r P₀ (coreRun ss k₁ g hg) i (coreRun ss k₁ g hg)[i].act.pre =
      tokAt r P₀ ss j ss[j].act.pre := by
  rw [core_get hg hk hi hj hji]
  have hlen := coreRun_length hg hk
  by_cases h : i ≤ k₁
  · have : j = i := by rw [hji, coreφ, ite_eq_left h]
    subst this
    exact tokAt_eq_of_take_eq (coreRun_take hg hk (by omega)) _
  · obtain ⟨p, rfl⟩ : ∃ p, i = k₁ + 1 + p := ⟨i - (k₁ + 1), by omega⟩
    have hp : p < (coreJ ss k₁ g).length := by omega
    have : j = coreσ ss k₁ g p := by rw [hji, coreφ, ite_eq_right h]; congr 1; omega
    subst this
    exact tokAt_core_pre hg hk hB hp

lemma isNov_core (hk : k₁ < g)
    (hB : ∀ q (hq : q < (coreJ ss k₁ g).length),
      (ss[coreσ ss k₁ g q]'(coreσ_lt_length hg hq)).split = false)
    {i : ℕ} (hi : i < (coreRun ss k₁ g hg).length) (hN : IsNov r P₀ (coreRun ss k₁ g hg) i) :
    IsNov r P₀ ss (coreφ ss k₁ g i) := by
  have e := coreEmbeds hg hk
  have hlen := coreRun_length hg hk
  have hφL := e.lt i hi
  have hel := core_get hg hk hi hφL rfl
  rcases hN with ⟨_, hs, hfd⟩ | ⟨_, hs⟩
  · refine Or.inl ⟨hφL, by rw [← hel]; exact hs, fun j hj hji hjs hpre => ?_⟩
    -- the earlier departure `j` is the image of an earlier step `j''` of the core run
    obtain ⟨j'', hj''i, hφj⟩ : ∃ j'', j'' < i ∧ j = coreφ ss k₁ g j'' := by
      by_cases hjk : j ≤ k₁
      · refine ⟨j, ?_, by rw [coreφ, ite_eq_left hjk]⟩
        by_cases hik : i ≤ k₁
        · rw [coreφ, ite_eq_left hik] at hji; exact hji
        · omega
      · have hik : ¬ i ≤ k₁ := by
          intro hik; rw [coreφ, ite_eq_left hik] at hji; omega
        have hp : i - (k₁ + 1) < (coreJ ss k₁ g).length := by omega
        have hφi : coreφ ss k₁ g i = coreσ ss k₁ g (i - (k₁ + 1)) := ite_eq_right hik
        have hig : CLe ss (coreφ ss k₁ g i) g := by
          rw [hφi, coreσ_eq hp]; exact coreJ_mem_past hp
        have hjg : CLe ss j g := cLe_of_touch hji hj hφL hig (Or.inl rfl) (Or.inl (by rw [hpre]))
        have hjle : j ≤ g := by have := coreσ_le_g (ss := ss) (k₁ := k₁) (g := g) hp; omega
        obtain ⟨q, hq, hqj⟩ := coreσ_of_mem hk (by omega) hjle hjg
        have hqp : q < i - (k₁ + 1) := by
          by_contra hc
          rcases Nat.eq_or_lt_of_le (not_lt.1 hc) with h' | h'
          · rw [← h', ← hφi] at hqj; omega
          · have := coreσ_mono h' hq; omega
        refine ⟨k₁ + 1 + q, by omega, ?_⟩
        rw [coreφ, ite_eq_right (by omega)]
        rw [show k₁ + 1 + q - (k₁ + 1) = q by omega, hqj]
    have hj''L : j'' < (coreRun ss k₁ g hg).length := by omega
    have hel'' := core_get hg hk hj''L hj hφj
    have := hfd j'' hj''L hj''i (by rw [hel'']; exact hjs) (by rw [hel'', hel]; exact hpre)
    rwa [core_tok hg hk hB hj''L hj hφj, core_tok hg hk hB hi hφL rfl] at this
  · exact Or.inr ⟨hφL, by rw [← hel]; exact hs⟩

/-- Causal chains to `g` inside the kept steps lift to the core run. -/
lemma cLe_core_lift (hk : k₁ < g) {x : ℕ} (hx : CLe ss x g) :
    k₁ < x → ∀ p, p < (coreJ ss k₁ g).length → coreσ ss k₁ g p = x →
      CLe (coreRun ss k₁ g hg) (k₁ + 1 + p) (k₁ + (coreJ ss k₁ g).length) := by
  have hlen := coreRun_length hg hk
  have hpos := coreJ_pos (ss := ss) hk
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ p hp hpx
    have := coreσ_inj hp (by omega) (hpx.trans (coreσ_last hk).symm)
    rw [this, show k₁ + 1 + ((coreJ ss k₁ g).length - 1) = k₁ + (coreJ ss k₁ g).length by omega]
    exact Relation.ReflTransGen.refl
  | head hxy hyg ih =>
    rename_i x y
    intro hkx p hp hpx
    obtain ⟨hxy', hxL, hyL, hd⟩ := hxy
    obtain ⟨q, hq, hqy⟩ := coreσ_of_mem hk (by omega) (CLe.le hyg) hyg
    have hpq : p < q := by
      by_contra hc
      rcases Nat.eq_or_lt_of_le (not_lt.1 hc) with h' | h'
      · subst h'; omega
      · have := coreσ_mono h' hp; omega
    refine Relation.ReflTransGen.head ⟨by omega, by omega, by omega, ?_⟩ (ih (by omega) q hq hqy)
    have h1 := core_get hg hk (i := k₁ + 1 + p) (by omega) hxL
      (by rw [coreφ, ite_eq_right (by omega), show k₁ + 1 + p - (k₁ + 1) = p by omega, hpx])
    have h2 := core_get hg hk (i := k₁ + 1 + q) (by omega) hyL
      (by rw [coreφ, ite_eq_right (by omega), show k₁ + 1 + q - (k₁ + 1) = q by omega, hqy])
    rw [h1, h2]; exact hd

end CoreRun

/-! ### The core statement and the reduction -/

/-- **The core of LapStar** (HANDOFF §30, ★★): LapStar for windows `(a, g)` where `g` is the last
step and every step from `a` on lies in the causal past of `g` and is not novel.  The witness must
then come before `a`. -/
def LapCore (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ a g (ha : a < ss.length) (hg : g < ss.length), g + 1 = ss.length → a < g →
    ss[a].split = false → ss[g].split = false → ss[a].act.pre = ss[g].act.pre →
    tokAt r P₀ ss a ss[a].act.pre = tokAt r P₀ ss g ss[g].act.pre →
    (∀ j (hj : j < ss.length), a < j → j < g → ss[j].split = false →
      ss[j].act.pre = ss[g].act.pre → tokAt r P₀ ss j ss[j].act.pre ≠ tokAt r P₀ ss g ss[g].act.pre) →
    (∀ j (hj : j < ss.length), a ≤ j → CLe ss j g ∧ ¬ IsNov r P₀ ss j) →
    ∃ f, f < a ∧ IsNov r P₀ ss f ∧ CLe ss f g ∧
      ∀ j (hj : j < ss.length), j < a → ss[j].Touches ss[a].act.pre.var → ¬ CLe ss f j

variable {r : Bool}

/-- **LapStar reduces to its core.** -/
theorem lapStarLast_of_core
    (hC : ∀ (T' : Task n) P ss', (∀ a ∈ T'.acts, a.pre.var ≠ a.eff.var) → PhiMin T' P ss' →
      LapCore r P ss')
    {T : Task n} (hnf : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) {P₀ : Finset (Lit n)}
    {ss : List (Step n)} (h : PhiMin T P₀ ss) : LapStarLast r P₀ ss := by
  classical
  intro a g ha hg hlast hag hsa hsg hpre htok hcons
  have hag' : CLe ss a g := CLe_of_pre_var hag.le ha hg (by rw [hpre])
  -- a novel step from `a` on in the past of `g` is a witness
  by_cases hnov : ∃ j, ∃ hj : j < ss.length, a ≤ j ∧ CLe ss j g ∧ IsNov r P₀ ss j
  · obtain ⟨j, hj, haj, hjg, hjn⟩ := hnov
    exact ⟨j, hjn, hjg, fun j' _ hj'a _ hc => by have := CLe.le hc; omega⟩
  push Not at hnov
  obtain ⟨k₁, rfl⟩ : ∃ k, a = k + 1 := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · exfalso
      subst h0
      exact hnov 0 ha le_rfl hag' (Or.inl ⟨ha, hsa, fun j _ hj => absurd hj (by omega)⟩)
    · exact ⟨a - 1, by omega⟩
  have hk : k₁ < g := by omega
  have hmove : ∀ x (hx : x < ss.length), k₁ < x → CLe ss x g → ss[x].split = false := by
    intro x hx h1 h2
    by_contra hs
    simp only [Bool.not_eq_false] at hs
    exact hnov x hx (by omega) h2 (Or.inr ⟨hx, hs⟩)
  have hB : ∀ q (hq : q < (coreJ ss k₁ g).length),
      (ss[coreσ ss k₁ g q]'(coreσ_lt_length hg hq)).split = false := fun q hq =>
    hmove _ _ (by rw [coreσ_eq hq]; omega) (by rw [coreσ_eq hq]; exact coreJ_mem_past hq)
  obtain ⟨Q, hQ, hΦ⟩ := phiMin_coreRun hg h hk hlast (fun i hi _ hc => hmove _ hi (by omega) hc)
  have e := coreEmbeds hg hk
  have hlen := coreRun_length hg hk
  have hpos := coreJ_pos (ss := ss) hk
  have hσ0 := coreσ_zero hk hag'
  have hσl := coreσ_last (ss := ss) hk
  set L := (coreJ ss k₁ g).length with hL
  have hL2 : 2 ≤ L := by
    by_contra hc
    have : L - 1 = 0 := by omega
    rw [this, hσ0] at hσl; omega
  have hφa : k₁ + 1 = coreφ ss k₁ g (k₁ + 1) := by
    rw [coreφ, ite_eq_right (by omega), Nat.sub_self, hσ0]
  have hφg : g = coreφ ss k₁ g (k₁ + L) := by
    rw [coreφ, ite_eq_right (by omega), show k₁ + L - (k₁ + 1) = L - 1 by omega, hσl]
  have haL : k₁ + 1 < (coreRun ss k₁ g hg).length := by omega
  have hgL : k₁ + L < (coreRun ss k₁ g hg).length := by omega
  have hela := core_get hg hk haL ha hφa
  have helg := core_get hg hk hgL hg hφg
  have hφpre : ∀ j, j ≤ k₁ → coreφ ss k₁ g j = j := fun j hj => by rw [coreφ, ite_eq_left hj]
  obtain ⟨f, hfa, hfN, hfg, hfj⟩ := hC (T.withGoal Q hQ) _ _ (fun x hx => hnf x hx) hΦ (k₁ + 1) (k₁ + L) haL hgL
    (by omega) (by omega)
    (by rw [hela]; exact hsa) (by rw [helg]; exact hsg) (by rw [hela, helg]; exact hpre)
    (by rw [core_tok hg hk hB haL ha hφa, core_tok hg hk hB hgL hg hφg]; exact htok)
    (fun j hj h1 h2 hs hp => by
      have hφj := e.lt j hj
      rw [core_tok hg hk hB hj hφj rfl, core_tok hg hk hB hgL hg hφg]
      rw [core_get hg hk hj hφj rfl] at hs
      rw [core_get hg hk hj hφj rfl, helg] at hp
      have m1 := e.mono (k₁ + 1) j h1 hj
      have m2 := e.mono j (k₁ + L) h2 hgL
      rw [← hφa] at m1
      rw [← hφg] at m2
      exact hcons _ hφj m1 m2 hs hp)
    (fun j hj hj1 => by
      obtain ⟨p, rfl⟩ : ∃ p, j = k₁ + 1 + p := ⟨j - (k₁ + 1), by omega⟩
      have hp : p < L := by omega
      have hφj : coreφ ss k₁ g (k₁ + 1 + p) = coreσ ss k₁ g p := by
        rw [coreφ, ite_eq_right (by omega), show k₁ + 1 + p - (k₁ + 1) = p by omega]
      refine ⟨cLe_core_lift hg hk (by rw [coreσ_eq hp]; exact coreJ_mem_past hp)
        (by rw [coreσ_eq hp]; omega) p hp rfl, fun hN => ?_⟩
      have := isNov_core hg hk hB hj hN
      rw [hφj] at this
      exact hnov _ (coreσ_lt_length hg hp) (by rw [coreσ_eq hp]; omega)
        (by rw [coreσ_eq hp]; exact coreJ_mem_past hp) this)
  have hfL : f < (coreRun ss k₁ g hg).length := by omega
  have hφf := hφpre f (by omega)
  refine ⟨f, ?_, ?_, fun j hj hja ht hc => ?_⟩
  · have := isNov_core hg hk hB hfL hfN; rwa [hφf] at this
  · have := e.cLe hfg; rwa [hφf, ← hφg] at this
  · have hjL : j < (coreRun ss k₁ g hg).length := by omega
    have hcr : CLe (coreRun ss k₁ g hg) f j := by
      rw [← cLe_take (m := k₁ + 1) (by omega), coreRun_take hg hk le_rfl, cLe_take (by omega)]
      exact hc
    refine hfj j hjL hja ?_ hcr
    rw [core_get hg hk hjL hj (hφpre j (by omega)).symm, hela]
    exact ht

/-- **The core of LapStar for every Φ-minimal solution gives polynomial plans.** -/
theorem plan_bound_of_lapCore
    (hC : ∀ m (T : Task m) P ss, (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → PhiMin T P ss →
      LapCore r P ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (1 + 2 * (2 * (3 * n) * (2 * (3 * n) + 1))) * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n) :=
  plan_bound_of_lapStarLast (r := r)
    (fun m _ _ _ hnf h => lapStarLast_of_core (hC m) hnf h) hπ

end STRIPS.OneOne
