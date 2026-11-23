/-
PAIR ALTERNATION BOUND  ==>  PolyPlans.

Tokens are the last-reader chains of `TokWalk` (a token is named by its head).  For a token `h` and
a variable `v` the *visits* are the chain steps writing `v`; a *gap* is a pair of consecutive visits.

* `PairAlt.f1_val_ne`   -- (F1) a gap with no foreign write of `v` has two different literals.
* `PairAlt.f2_false`    -- (F2) two consecutive CLEAN gaps contradict shortness: deleting the chain
  steps of the window keeps a solving plan.  A gap is clean if it has no foreign write of `v`, no
  split of the token, and no chain step that is the final write of its variable (the last clause is
  needed so that the goal is untouched; it costs at most `n` gaps per variable).
* `PairAlt.card_visits_le` -- (F3) counting `visits ≤ 2 (1 + splits + finals + Σ_{h'} pairAlt)`.
* `PairAlt.polyPlans_of_pairAlt` -- (F4) a pair alternation bound `C` on SOME shortest plan of every
  solvable `NoSelf` task gives `PolyPlans`.
-/
import Strips11.TokWalk
import Strips11.DetEffect

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Justify
open Strips11.TokWalk

namespace PairAlt

variable {n : ℕ}

/-! ### Chains -/

/-- `j` lies on the last-reader chain that starts at `h`. -/
def InTok (π : List (Action (Fin n))) (h j : Fin π.length) : Prop := ∃ k, tIter π k h = some j

theorem inTok_self (π : List (Action (Fin n))) (h : Fin π.length) : InTok π h h := ⟨0, rfl⟩

theorem inTok_justL {π : List (Action (Fin n))} {h c d : Fin π.length} (hc : InTok π h c)
    (hd : justL π c = some d) : InTok π h d := by
  obtain ⟨k, hk⟩ := hc
  exact ⟨k + 1, by rw [tIter_succ, hk]; exact hd⟩

/-- Chain elements are consecutive: nothing of the chain lies strictly between `c` and `justL c`. -/
theorem chain_succ_le {π : List (Action (Fin n))} {h c d e : Fin π.length} (hc : InTok π h c)
    (hd : justL π c = some d) (he : InTok π h e) (hce : c.1 < e.1) : d.1 ≤ e.1 := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨s, hs⟩ := he
  by_cases hst : s ≤ t
  · have h1 := tIter_add π s (t - s) h
    rw [Nat.add_sub_cancel' hst, hs, ht] at h1
    have := tIter_le π (t - s) (i := e) (j := c) (by simpa using h1.symm)
    omega
  · have hs' : t + 1 ≤ s := by omega
    have h1 := tIter_add π (t + 1) (s - (t + 1)) h
    rw [Nat.add_sub_cancel' hs', hs, tIter_succ, ht] at h1
    have h2 : ((some c).bind (justL π)) = some d := hd
    rw [h2] at h1
    have := tIter_le π (s - (t + 1)) (i := d) (j := e) (by simpa using h1.symm)
    omega

/-- Every step lies on the chain of some head. -/
theorem exists_head_inTok (π : List (Action (Fin n))) :
    ∀ x : Fin π.length, ∃ h, isHead π h ∧ InTok π h x := by
  intro x
  induction' hx : x.1 using Nat.strong_induction_on with m ih generalizing x
  by_cases hhd : isHead π x
  · exact ⟨x, hhd, inTok_self π x⟩
  · unfold isHead at hhd
    push Not at hhd
    obtain ⟨i, hi⟩ := hhd
    have hlt : i.1 < x.1 := (justL_spec hi).1
    obtain ⟨h, hh, hih⟩ := ih i.1 (by omega) i rfl
    exact ⟨h, hh, inTok_justL hih hi⟩

/-- The chain of `h` has `tlev π h` elements: it is the image of `range (tlev π h)`. -/
theorem card_inTok_eq_tlev (π : List (Action (Fin n))) (h : Fin π.length) :
    (Finset.univ.filter (fun j => InTok π h j)).card = tlev π h := by
  have hf : ∀ k ∈ Finset.range (tlev π h), tIter π k h ≠ none := fun k hk =>
    tlev_min π h (Finset.mem_range.mp hk)
  rw [← Finset.card_range (tlev π h)]
  symm
  refine Finset.card_bij (fun k hk => ((tIter π k h).getD h)) ?_ ?_ ?_
  · intro k hk
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hf k hk)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, Option.getD_some]
    exact ⟨k, hx⟩
  · intro k hk k' hk' heq
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hf k hk)
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp (hf k' hk')
    simp only [hx, hx', Option.getD_some] at heq
    subst heq
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · have h1 := tIter_le π (k' - k) (i := x) (j := x) (by
        have := tIter_add π k (k' - k) h
        rw [Nat.add_sub_cancel' hlt.le, hx, hx'] at this
        simpa using this.symm)
      omega
    · exact heq
    · have h1 := tIter_le π (k - k') (i := x) (j := x) (by
        have := tIter_add π k' (k - k') h
        rw [Nat.add_sub_cancel' hgt.le, hx, hx'] at this
        simpa using this.symm)
      omega
  · intro j hj
    obtain ⟨k, hk⟩ : InTok π h j := by simpa using hj
    refine ⟨k, ?_, ?_⟩
    · exact Finset.mem_range.mpr (lt_tlev_of_tIter hk)
    · simp [hk]

/-! ### Deleting steps under a simulation invariant -/

/-- Delete from `L` (whose first step has absolute index `k`) the steps whose index satisfies `del`. -/
noncomputable def delIdx (del : ℕ → Prop) : ℕ → List (Action (Fin n)) → List (Action (Fin n))
  | _, [] => []
  | k, a :: t => if del k then delIdx del (k + 1) t else a :: delIdx del (k + 1) t

theorem delIdx_length_lt (del : ℕ → Prop) :
    ∀ (L : List (Action (Fin n))) (k : ℕ), (∃ m, m < L.length ∧ del (k + m)) →
      (delIdx del k L).length < L.length := by
  intro L
  induction L with
  | nil => intro k ⟨m, hm, _⟩; simp at hm
  | cons a t ih =>
      intro k ⟨m, hm, hdm⟩
      have hle : ∀ (L' : List (Action (Fin n))) (k' : ℕ),
          (delIdx del k' L').length ≤ L'.length := by
        intro L'
        induction L' with
        | nil => intro k'; simp [delIdx]
        | cons b u ih' =>
            intro k'
            unfold delIdx
            split_ifs
            · have := ih' (k' + 1); simp; omega
            · have := ih' (k' + 1); simp; omega
      unfold delIdx
      by_cases hd : del k
      · rw [if_pos hd]; have := hle t (k + 1); simp; omega
      · rw [if_neg hd]
        have hm0 : m ≠ 0 := by
          rintro rfl; exact hd hdm
        have := ih (k + 1) ⟨m - 1, by simp at hm; omega, by
          have : k + 1 + (m - 1) = k + m := by omega
          rw [this]; exact hdm⟩
        simp; omega

/-- **Deletion under a simulation invariant `P`.**  If kept steps preserve `P` (and `X`-applicability
implies `Y`-applicability) and deleted steps only advance the `X` side, then the plan with the
deleted steps removed stays valid and `P` holds at the end. -/
theorem valid_delIdx {T : Task (Fin n)} (π : List (Action (Fin n))) (del : ℕ → Prop)
    (P : ℕ → State (Fin n) → State (Fin n) → Prop)
    (H1 : ∀ k a, π[k]? = some a → ¬ del k → a ∈ T.acts → ∀ X Y, P k X Y → X.Sat a.pre →
        Y.Sat a.pre ∧ P (k + 1) (step X a) (step Y a))
    (H2 : ∀ k a, π[k]? = some a → del k → ∀ X Y, P k X Y → P (k + 1) (step X a) Y) :
    ∀ (L : List (Action (Fin n))) (k : ℕ) (X Y : State (Fin n)), L = π.drop k → P k X Y →
      T.Valid X L →
      T.Valid Y (delIdx del k L) ∧ P (k + L.length) (run X L) (run Y (delIdx del k L)) := by
  intro L
  induction L with
  | nil => intro k X Y _ hP _; simpa [delIdx, run] using ⟨trivial, hP⟩
  | cons a t ih =>
      intro k X Y hL hP hv
      obtain ⟨ha, hsat, hrest⟩ := hv
      have hk : π[k]? = some a := by
        have := congrArg (fun l => l[0]?) hL
        simpa [List.getElem?_drop] using this.symm
      have ht : t = π.drop (k + 1) := by
        have := congrArg List.tail hL
        simpa [List.tail_drop] using this
      have hlen : k + (a :: t).length = k + 1 + t.length := by simp; omega
      by_cases hd : del k
      · have hP' := H2 k a hk hd X Y hP
        obtain ⟨h1, h2⟩ := ih (k + 1) (step X a) Y ht hP' hrest
        have e : delIdx del k (a :: t) = delIdx del (k + 1) t := by simp [delIdx, hd]
        rw [e, hlen]
        exact ⟨h1, h2⟩
      · obtain ⟨hsatY, hP'⟩ := H1 k a hk hd ha X Y hP hsat
        obtain ⟨h1, h2⟩ := ih (k + 1) (step X a) (step Y a) ht hP' hrest
        have e : delIdx del k (a :: t) = a :: delIdx del (k + 1) t := by simp [delIdx, hd]
        rw [e, hlen]
        exact ⟨⟨ha, hsatY, h1⟩, h2⟩

/-! ### Gaps, splits, clean gaps -/

/-- `(i, j)` is a **gap** of the token `h` at `v`: consecutive visits of `h` to `v`. -/
def Gap (π : List (Action (Fin n))) (h : Fin π.length) (v : Fin n) (i j : Fin π.length) : Prop :=
  InTok π h i ∧ InTok π h j ∧ wvar π i = v ∧ wvar π j = v ∧ i.1 < j.1 ∧
    ∀ c : Fin π.length, InTok π h c → wvar π c = v → ¬ (i.1 < c.1 ∧ c.1 < j.1)

/-- A **split** of `h`: a step off the chain of `h` that reads an occurrence written on the chain. -/
def Split (π : List (Action (Fin n))) (h s : Fin π.length) : Prop :=
  ¬ InTok π h s ∧ ∃ w, InTok π h w ∧ IsReader π w s.1

/-- A **clean gap**: no foreign write of `v`, no split, and no chain step that is the final write
of its variable, strictly inside. -/
def CleanGap (π : List (Action (Fin n))) (h : Fin π.length) (v : Fin n) (i j : Fin π.length) :
    Prop :=
  Gap π h v i j ∧
  (∀ s : Fin π.length, ¬ InTok π h s → wvar π s = v → ¬ (i.1 < s.1 ∧ s.1 < j.1)) ∧
  (∀ s : Fin π.length, i.1 < s.1 → s.1 < j.1 → ¬ Split π h s) ∧
  (∀ c : Fin π.length, InTok π h c → i.1 < c.1 → c.1 < j.1 → nxt π c < π.length)

theorem nxt_eq_of_gap {π : List (Action (Fin n))} {h : Fin π.length} {v : Fin n}
    {i j : Fin π.length} (hg : Gap π h v i j)
    (hC1 : ∀ s : Fin π.length, ¬ InTok π h s → wvar π s = v → ¬ (i.1 < s.1 ∧ s.1 < j.1)) :
    nxt π i = j.1 := by
  obtain ⟨hi, hj, hvi, hvj, hij, hbtw⟩ := hg
  have hle : nxt π i ≤ j.1 := by
    apply nxt_le_of π i hij
    rw [effAt_getElem j.2]
    show some (wvar π j) = some (wvar π i)
    rw [hvi, hvj]
  by_contra hne
  have hlt : nxt π i < j.1 := lt_of_le_of_ne hle hne
  have hlen : nxt π i < π.length := lt_of_lt_of_le hlt (Nat.le_of_lt j.2)
  have hsp := nxt_spec π i hlen
  rw [effAt_getElem hlen] at hsp
  have hw : wvar π ⟨nxt π i, hlen⟩ = v := by
    show (π[nxt π i]).eff.var = v
    rw [← hvi]; exact Option.some.inj hsp
  by_cases hc : InTok π h ⟨nxt π i, hlen⟩
  · exact hbtw _ hc hw ⟨nxt_gt π i, hlt⟩
  · exact hC1 _ hc hw ⟨nxt_gt π i, hlt⟩

/-- **(F1)**  A gap without a foreign write of `v` has two different literals: otherwise the second
write is idle. -/
theorem f1_val_ne {T : Task (Fin n)} {π : List (Action (Fin n))} (hsol : T.Solves π)
    (hlen : π.length = minLen T) {h : Fin π.length} {v : Fin n} {i j : Fin π.length}
    (hg : Gap π h v i j)
    (hC1 : ∀ s : Fin π.length, ¬ InTok π h s → wvar π s = v → ¬ (i.1 < s.1 ∧ s.1 < j.1)) :
    (π[i.1]'i.2).eff.val ≠ (π[j.1]'j.2).eff.val := by
  have hnx := nxt_eq_of_gap hg hC1
  obtain ⟨hi, hj, hvi, hvj, hij, hbtw⟩ := hg
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hsol hlen
  have hdec := eq_take_getElem_take_getElem_drop (π := π) i.2 j.2 hij
  refine DetEffect.val_ne_of_block hnoop hdec (by
    show (π[i.1]).eff.var = (π[j.1]).eff.var
    exact hvi.trans hvj.symm) ?_
  intro c hc hcv
  obtain ⟨k, h1, h2, h3⟩ := exists_index_of_mem_take_drop (j := j.1) hc
  have hmin := nxt_min π i h1 (by rw [hnx]; exact h2)
  apply hmin
  show Option.map (fun a => a.eff.var) (π[k]?) = some (wvar π i)
  rw [h3]
  simp only [Option.map_some]
  rw [hvi]
  have : (π[j.1]'j.2).eff.var = v := hvj
  rw [← this]; exact congrArg some hcv

/-! ### (F2): two clean gaps in a row are deletable -/

/-- The steps deleted in the window `(i, j2]`: the chain steps of `h` there. -/
def Dl (π : List (Action (Fin n))) (h i j2 c : Fin π.length) : Prop :=
  InTok π h c ∧ i.1 < c.1 ∧ c.1 ≤ j2.1

/-- `u` is *dirty* at time `k`: its latest write before `k` is a deleted one (for `v` only up to the
window end, where the deleted write restores the original value). -/
def Dirty (π : List (Action (Fin n))) (h : Fin π.length) (v : Fin n) (i j2 : Fin π.length)
    (k : ℕ) (u : Fin n) : Prop :=
  ∃ c : Fin π.length, Dl π h i j2 c ∧ c.1 < k ∧ wvar π c = u ∧
    (∀ m, c.1 < m → m < k → effAt π m ≠ some u) ∧ (u = v → k ≤ j2.1)

/-- A kept step never reads a dirty variable (this is where "no split" is used). -/
theorem not_dirty_read {π : List (Action (Fin n))} {h : Fin π.length} {v : Fin n}
    {i j2 : Fin π.length} (hj2 : InTok π h j2) (hv2 : wvar π j2 = v)
    (hC2 : ∀ s : Fin π.length, i.1 < s.1 → s.1 < j2.1 → ¬ Split π h s)
    (k : Fin π.length) (hk : ¬ Dl π h i j2 k) (hself : rvar π k ≠ wvar π k) :
    ¬ Dirty π h v i j2 k.1 (rvar π k) := by
  rintro ⟨c, ⟨hcT, hic, hcj⟩, hck, hcw, hnow, himp⟩
  have hread : IsReader π c k.1 := by
    refine ⟨hck, ?_, ?_⟩
    · by_contra hge
      have hle : nxt π c ≤ k.1 := not_lt.mp hge
      have hlen : nxt π c < π.length := lt_of_le_of_lt hle k.2
      have hsp := nxt_spec π c hlen
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hnow _ (nxt_gt π c) hlt (by rw [hsp, hcw])
      · apply hself
        rw [effAt_getElem hlen, hcw] at hsp
        have e := Option.some.inj hsp
        have e2 : (π[nxt π c]'hlen).eff.var = wvar π k := by
          simp only [heq]; rfl
        rw [e] at e2
        exact e2
    · rw [preAt_getElem k.2, hcw]; rfl
  have hne : justL π c ≠ none := fun hn =>
    (justL_eq_none_iff π c).mp hn ⟨k.1, hread⟩
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hcl, hlnx, hlpre, hlast⟩ := justL_spec hℓ
  have hkl : k.1 ≤ ℓ.1 := by
    by_contra hgt
    exact hlast k.1 (not_le.mp hgt) hread.2.1 hread.2.2
  rcases lt_or_eq_of_le hkl with hlt | heq
  · -- `k` is a non-last reader: a split
    have hnT : ¬ InTok π h k := fun hkT => by
      have := chain_succ_le hcT hℓ hkT hck
      omega
    have hcne : c.1 ≠ j2.1 := by
      intro hceq
      have : c = j2 := Fin.ext hceq
      have := himp (by rw [← hcw, this, hv2])
      omega
    have hclt : c.1 < j2.1 := lt_of_le_of_ne hcj hcne
    have hlj : ℓ.1 ≤ j2.1 := chain_succ_le hcT hℓ hj2 hclt
    exact hC2 k (by omega) (by omega) ⟨hnT, c, hcT, hread⟩
  · have hkℓ : k = ℓ := Fin.ext heq
    have hkT : InTok π h k := by rw [hkℓ]; exact inTok_justL hcT hℓ
    have hgt : j2.1 < k.1 := by
      by_contra hle
      exact hk ⟨hkT, by omega, not_lt.mp hle⟩
    have hcj2 : c.1 = j2.1 := by
      by_contra hcne
      have hclt : c.1 < j2.1 := lt_of_le_of_ne hcj hcne
      have := chain_succ_le hcT hℓ hj2 hclt
      omega
    have : c = j2 := Fin.ext hcj2
    have := himp (by rw [← hcw, this, hv2])
    omega

/-- **(F2)**  In a shortest plan of a `NoSelf` task, two consecutive clean gaps of a token at a
variable cannot occur: deleting the chain steps of the window `(i, j2]` keeps a solving plan. -/
theorem f2_false {T : Task (Fin n)} (hNS : M2Delta.NoSelf T) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) {h : Fin π.length} {v : Fin n}
    {i j1 j2 : Fin π.length} (g1 : CleanGap π h v i j1) (g2 : CleanGap π h v j1 j2) : False := by
  obtain ⟨⟨hiT, hj1T, hvi, hvj1, hij1, hb1⟩, hC11, hC21, hC31⟩ := g1
  obtain ⟨⟨_, hj2T, _, hv2, hj12, hb2⟩, hC12, hC22, hC32⟩ := g2
  have hij2 : i.1 < j2.1 := by omega
  -- the literals at `i` and `j2` agree
  have hval : (π[i.1]'i.2).eff.val = (π[j2.1]'j2.2).eff.val := by
    have a1 := f1_val_ne hsol hlen ⟨hiT, hj1T, hvi, hvj1, hij1, hb1⟩ hC11
    have a2 := f1_val_ne hsol hlen ⟨hj1T, hj2T, hvj1, hv2, hj12, hb2⟩ hC12
    revert a1 a2
    generalize (π[i.1]'i.2).eff.val = x
    generalize (π[j1.1]'j1.2).eff.val = y
    generalize (π[j2.1]'j2.2).eff.val = z
    revert x y z; decide
  have hC1 : ∀ s : Fin π.length, ¬ InTok π h s → wvar π s = v → ¬ (i.1 < s.1 ∧ s.1 < j2.1) := by
    intro s hs hsv ⟨h1, h2⟩
    have hne : s.1 ≠ j1.1 := fun e => hs (by rw [Fin.ext e]; exact hj1T)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hC11 s hs hsv ⟨h1, hlt⟩
    · exact hC12 s hs hsv ⟨hgt, h2⟩
  have hC2 : ∀ s : Fin π.length, i.1 < s.1 → s.1 < j2.1 → ¬ Split π h s := by
    intro s h1 h2
    by_cases hlt : s.1 < j1.1
    · exact hC21 s h1 hlt
    · by_cases heq : s.1 = j1.1
      · intro hsp; exact hsp.1 (by rw [Fin.ext heq]; exact hj1T)
      · exact hC22 s (by omega) h2
  have hC3 : ∀ c : Fin π.length, InTok π h c → i.1 < c.1 → c.1 < j2.1 → nxt π c < π.length := by
    intro c hc h1 h2
    by_cases hlt : c.1 < j1.1
    · exact hC31 c hc h1 hlt
    · by_cases heq : c.1 = j1.1
      · have : c = j1 := Fin.ext heq
        subst this
        have := nxt_le_of π c hj12 (by
          rw [effAt_getElem j2.2]
          show some (wvar π j2) = some (wvar π c)
          rw [hv2, hvj1])
        exact lt_of_le_of_lt this j2.2
      · exact hC32 c hc (by omega) h2
  -- the deletion
  obtain ⟨hvalid, hgoal⟩ := hsol
  let del : ℕ → Prop := fun k => ∃ hk : k < π.length, Dl π h i j2 ⟨k, hk⟩
  let P : ℕ → State (Fin n) → State (Fin n) → Prop := fun k X Y =>
    (∀ u, X u = Y u ∨ Dirty π h v i j2 k u) ∧
      (i.1 < k → k ≤ j2.1 → Y v = (π[i.1]'i.2).eff.val)
  have hj2dl : Dl π h i j2 j2 := ⟨hj2T, hij2, le_rfl⟩
  have H2 : ∀ k a, π[k]? = some a → del k → ∀ X Y, P k X Y → P (k + 1) (step X a) Y := by
    intro k a hka hd X Y hP
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hka
    obtain ⟨hk', hdl⟩ := hd
    obtain ⟨hdT, hdi, hdj⟩ := hdl
    have hdi' : i.1 < k := hdi
    have hdj' : k ≤ j2.1 := hdj
    have hwk : wvar π ⟨k, hk⟩ = (π[k]'hk).eff.var := rfl
    refine ⟨fun u => ?_, fun _ _ => hP.2 (by omega) (by omega)⟩
    by_cases hu : u = (π[k]'hk).eff.var
    · subst hu
      have hset : step X (π[k]'hk) (π[k]'hk).eff.var = (π[k]'hk).eff.val :=
        State.set_same X (π[k]'hk).eff
      by_cases himp : ((π[k]'hk).eff.var = v → k + 1 ≤ j2.1)
      · exact Or.inr ⟨⟨k, hk⟩, ⟨hdT, hdi, hdj⟩, by simp, hwk, fun m h1 h2 => by have h1' : k < m := h1; omega, himp⟩
      · left
        have hv : (π[k]'hk).eff.var = v := by
          by_contra hne; exact himp (fun e => absurd e hne)
        have hkj : k = j2.1 := by
          by_contra hne; exact himp (fun _ => by omega)
        have hYv := hP.2 (by omega) (by omega)
        subst hkj
        rw [hset, hv, hYv, hval]
    · have hset : step X (π[k]'hk) u = X u := State.set_other X (π[k]'hk).eff hu
      rw [hset]
      rcases hP.1 u with he | hdirty
      · exact Or.inl he
      · right
        obtain ⟨c, hc, hck, hcw, hnow, himp⟩ := hdirty
        refine ⟨c, hc, by omega, hcw, ?_, ?_⟩
        · intro m h1 h2
          by_cases hmk : m = k
          · subst hmk
            rw [effAt_getElem hk]
            intro e; exact hu (Option.some.inj e).symm
          · exact hnow m h1 (by omega)
        · intro huv
          have := himp huv
          by_contra hcon
          have hkj : k = j2.1 := by omega
          apply hu
          have : (π[k]'hk).eff.var = wvar π j2 := by
            have e : (⟨k, hk⟩ : Fin π.length) = j2 := Fin.ext hkj
            rw [← e]; rfl
          rw [this, hv2, huv]
  have H1 : ∀ k a, π[k]? = some a → ¬ del k → a ∈ T.acts → ∀ X Y, P k X Y → X.Sat a.pre →
      Y.Sat a.pre ∧ P (k + 1) (step X a) (step Y a) := by
    intro k a hka hnd hacts X Y hP hsat
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hka
    have hndl : ¬ Dl π h i j2 ⟨k, hk⟩ := fun hd => hnd ⟨hk, hd⟩
    have hself : rvar π ⟨k, hk⟩ ≠ wvar π ⟨k, hk⟩ := hNS _ hacts
    have hnd' := not_dirty_read hj2T hv2 hC2 ⟨k, hk⟩ hndl hself
    have hXY : X (π[k]'hk).pre.var = Y (π[k]'hk).pre.var := by
      rcases hP.1 (π[k]'hk).pre.var with he | hd
      · exact he
      · exact absurd hd hnd'
    refine ⟨?_, fun u => ?_, ?_⟩
    · show Y (π[k]'hk).pre.var = (π[k]'hk).pre.val
      rw [← hXY]; exact hsat
    · by_cases hu : u = (π[k]'hk).eff.var
      · subst hu
        left
        have h1 : step X (π[k]'hk) (π[k]'hk).eff.var = (π[k]'hk).eff.val :=
          State.set_same X (π[k]'hk).eff
        have h2 : step Y (π[k]'hk) (π[k]'hk).eff.var = (π[k]'hk).eff.val :=
          State.set_same Y (π[k]'hk).eff
        rw [h1, h2]
      · have h1 : step X (π[k]'hk) u = X u := State.set_other X (π[k]'hk).eff hu
        have h2 : step Y (π[k]'hk) u = Y u := State.set_other Y (π[k]'hk).eff hu
        rw [h1, h2]
        rcases hP.1 u with he | hdirty
        · exact Or.inl he
        · right
          obtain ⟨c, hc, hck, hcw, hnow, himp⟩ := hdirty
          refine ⟨c, hc, by omega, hcw, ?_, ?_⟩
          · intro m h1 h2
            by_cases hmk : m = k
            · subst hmk
              rw [effAt_getElem hk]
              intro e; exact hu (Option.some.inj e).symm
            · exact hnow m h1 (by omega)
          · intro huv
            have := himp huv
            have hkj : k ≠ j2.1 := fun e => hndl (by
              have : (⟨k, hk⟩ : Fin π.length) = j2 := Fin.ext e
              rw [this]; exact hj2dl)
            omega
    · intro h1 h2
      by_cases hki : k = i.1
      · subst hki
        have : step Y (π[i.1]'hk) v = (π[i.1]'hk).eff.val := by
          have hv : (π[i.1]'hk).eff.var = v := hvi
          rw [← hv]
          exact State.set_same Y (π[i.1]'hk).eff
        exact this
      · have hik : i.1 < k := by omega
        have hYv := hP.2 hik (by omega)
        have hvne : (π[k]'hk).eff.var ≠ v := by
          intro hv
          have hnT : ¬ InTok π h ⟨k, hk⟩ := fun hT => hndl ⟨hT, hik, by show k ≤ j2.1; omega⟩
          exact hC1 ⟨k, hk⟩ hnT hv ⟨hik, by show k < j2.1; omega⟩
        have hst : step Y (π[k]'hk) v = Y v := State.set_other Y (π[k]'hk).eff (fun e => hvne e.symm)
        rw [hst]
        exact hYv
  obtain ⟨hvalid', hP⟩ := valid_delIdx π del P H1 H2 π 0 T.init T.init (by simp)
    ⟨fun u => Or.inl rfl, fun h0 => absurd h0 (by omega)⟩ hvalid
  have hsol' : T.Solves (delIdx del 0 π) := by
    refine ⟨hvalid', fun l hl => ?_⟩
    have hX := hgoal l hl
    rcases hP.1 l.var with he | ⟨c, ⟨hcT, hic, hcj⟩, hck, hcw, hnow, himp⟩
    · show run T.init (delIdx del 0 π) l.var = l.val
      rw [← he]; exact hX
    · exfalso
      have hnx : ¬ nxt π c < π.length := by
        intro hlt
        have hsp := nxt_spec π c hlt
        exact hnow _ (nxt_gt π c) (by omega) (by rw [hsp, hcw])
      have hlv : l.var ≠ v := fun e => by have := himp e; omega
      have hcne : c.1 ≠ j2.1 := fun e => hlv (by
        have : c = j2 := Fin.ext e
        rw [← hcw, this, hv2])
      exact hnx (hC3 c hcT hic (lt_of_le_of_ne hcj hcne))
  have hlt : (delIdx del 0 π).length < π.length :=
    delIdx_length_lt del π 0 ⟨j2.1, j2.2, by simp only [Nat.zero_add]; exact ⟨j2.2, hj2dl⟩⟩
  have := minLen_le hsol'
  omega

/-! ### (F3): counting visits -/

/-- The visits of the token `h` to `v`. -/
noncomputable def Vis (π : List (Action (Fin n))) (h : Fin π.length) (v : Fin n) :
    Finset (Fin π.length) :=
  Finset.univ.filter (fun j => InTok π h j ∧ wvar π j = v)

theorem mem_Vis {π : List (Action (Fin n))} {h : Fin π.length} {v : Fin n} {j : Fin π.length} :
    j ∈ Vis π h v ↔ InTok π h j ∧ wvar π j = v := by simp [Vis]

theorem gap_left_unique {π : List (Action (Fin n))} {h : Fin π.length} {v : Fin n}
    {i i' j : Fin π.length} (hg : Gap π h v i j) (hg' : Gap π h v i' j) : i = i' := by
  obtain ⟨hiT, hjT, hvi, hvj, hij, hb⟩ := hg
  obtain ⟨hiT', _, hvi', _, hij', hb'⟩ := hg'
  by_contra hne
  have hne' : i.1 ≠ i'.1 := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hb i' hiT' hvi' ⟨hlt, hij'⟩
  · exact hb' i hiT hvi ⟨hgt, hij⟩

theorem gap_right_unique {π : List (Action (Fin n))} {h : Fin π.length} {v : Fin n}
    {i j j' : Fin π.length} (hg : Gap π h v i j) (hg' : Gap π h v i j') : j = j' := by
  obtain ⟨hiT, hjT, hvi, hvj, hij, hb⟩ := hg
  obtain ⟨_, hjT', _, hvj', hij', hb'⟩ := hg'
  by_contra hne
  have hne' : j.1 ≠ j'.1 := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hb' j hjT hvj ⟨hij, hlt⟩
  · exact hb j' hjT' hvj' ⟨hij', hgt⟩

theorem gap_disjoint {π : List (Action (Fin n))} {h : Fin π.length} {v : Fin n}
    {i j i' j' s : Fin π.length} (hg : Gap π h v i j) (hg' : Gap π h v i' j') (hne : i ≠ i')
    (h1 : i.1 < s.1 ∧ s.1 < j.1) (h2 : i'.1 < s.1 ∧ s.1 < j'.1) : False := by
  obtain ⟨hiT, hjT, hvi, hvj, hij, hb⟩ := hg
  obtain ⟨hiT', _, hvi', _, hij', hb'⟩ := hg'
  have hne' : i.1 ≠ i'.1 := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hb i' hiT' hvi' ⟨hlt, by omega⟩
  · exact hb' i hiT hvi ⟨hgt, by omega⟩

theorem exists_gap_of_lt {π : List (Action (Fin n))} {h : Fin π.length} {v : Fin n}
    {i k : Fin π.length} (hi : i ∈ Vis π h v) (hk : k ∈ Vis π h v) (hlt : i.1 < k.1) :
    ∃ j, Gap π h v i j := by
  let S := (Vis π h v).filter (fun x => i.1 < x.1)
  have hne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hlt⟩⟩
  obtain ⟨j, hjS, hmin⟩ := Finset.exists_min_image S (fun x => x.1) hne
  have hjS' := Finset.mem_filter.mp hjS
  obtain ⟨hjT, hvj⟩ := mem_Vis.mp hjS'.1
  obtain ⟨hiT, hvi⟩ := mem_Vis.mp hi
  refine ⟨j, hiT, hjT, hvi, hvj, hjS'.2, fun c hcT hcv ⟨h1, h2⟩ => ?_⟩
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨mem_Vis.mpr ⟨hcT, hcv⟩, h1⟩
  have := hmin c hcS
  omega

/-- Gap starts that contain a step satisfying `Q` strictly inside inject into the `Q`-steps. -/
theorem card_gapStarts_le {π : List (Action (Fin n))} (h : Fin π.length) (v : Fin n)
    (Q : Fin π.length → Prop) :
    ((Vis π h v).filter
      (fun i => ∃ j, Gap π h v i j ∧ ∃ s : Fin π.length, i.1 < s.1 ∧ s.1 < j.1 ∧ Q s)).card ≤
      (Finset.univ.filter Q).card := by
  let f : Fin π.length → Fin π.length := fun i =>
    if hc : ∃ s : Fin π.length, (∃ j, Gap π h v i j ∧ i.1 < s.1 ∧ s.1 < j.1) ∧ Q s then
      hc.choose else i
  have hf : ∀ i, (∃ j, Gap π h v i j ∧ ∃ s : Fin π.length, i.1 < s.1 ∧ s.1 < j.1 ∧ Q s) →
      ∃ j, Gap π h v i j ∧ i.1 < (f i).1 ∧ (f i).1 < j.1 ∧ Q (f i) := by
    intro i ⟨j, hg, s, h1, h2, hQ⟩
    have hc : ∃ s : Fin π.length, (∃ j, Gap π h v i j ∧ i.1 < s.1 ∧ s.1 < j.1) ∧ Q s :=
      ⟨s, ⟨j, hg, h1, h2⟩, hQ⟩
    have hfi : f i = hc.choose := dif_pos hc
    obtain ⟨⟨j', hg', h1', h2'⟩, hQ'⟩ := hc.choose_spec
    exact ⟨j', hg', by rw [hfi]; exact h1', by rw [hfi]; exact h2', by rw [hfi]; exact hQ'⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    obtain ⟨j, _, _, _, hQ⟩ := hf i hi'
    simpa using hQ
  · intro i hi i' hi' hfeq
    have hi1 := (Finset.mem_filter.mp hi).2
    have hi2 := (Finset.mem_filter.mp hi').2
    obtain ⟨j, hg, h1, h2, _⟩ := hf i hi1
    obtain ⟨j', hg', h1', h2', _⟩ := hf i' hi2
    by_contra hne
    rw [hfeq] at h1 h2
    exact gap_disjoint hg hg' hne ⟨h1, h2⟩ ⟨h1', h2'⟩

/-- Gap starts of `h` at `v` such that a step of `h'` writes `v` strictly inside the gap. -/
noncomputable def altStarts (π : List (Action (Fin n))) (h h' : Fin π.length) (v : Fin n) :
    Finset (Fin π.length) :=
  (Vis π h v).filter (fun i => ∃ j, Gap π h v i j ∧
    ∃ s : Fin π.length, InTok π h' s ∧ wvar π s = v ∧ i.1 < s.1 ∧ s.1 < j.1)

/-- **Pair alternation**: the number of gaps of the token `h` at `v` in which the token `h'`
writes `v`. -/
noncomputable def pairAlt (π : List (Action (Fin n))) (h h' : Fin π.length) (v : Fin n) : ℕ :=
  (altStarts π h h' v).card

/-- The splits of `h`. -/
noncomputable def splitSet (π : List (Action (Fin n))) (h : Fin π.length) : Finset (Fin π.length) :=
  Finset.univ.filter (Split π h)

/-- The chain steps of `h` that are the final write of their variable. -/
noncomputable def finalSet (π : List (Action (Fin n))) (h : Fin π.length) :
    Finset (Fin π.length) :=
  Finset.univ.filter (fun c => InTok π h c ∧ ¬ nxt π c < π.length)

/-- **(F3)**  `visits(h, v) ≤ 2 (1 + #splits + #finals + Σ_{h' ≠ h} pairAlt h h' v)`. -/
theorem card_vis_le {T : Task (Fin n)} (hNS : M2Delta.NoSelf T) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) (h : Fin π.length) (v : Fin n) :
    (Vis π h v).card ≤ 2 * (1 + (splitSet π h).card + (finalSet π h).card +
      ∑ h' ∈ (heads π).erase h, pairAlt π h h' v) := by
  set V := Vis π h v with hV
  set N := V.filter (fun i => ¬ ∃ j, Gap π h v i j) with hNdef
  set C := V.filter (fun i => ∃ j, CleanGap π h v i j) with hCdef
  set B := V.filter (fun i => ∃ j, Gap π h v i j ∧ ¬ CleanGap π h v i j) with hBdef
  have hVsub : V ⊆ (N ∪ C) ∪ B := by
    intro i hi
    by_cases hex : ∃ j, Gap π h v i j
    · obtain ⟨j, hg⟩ := hex
      by_cases hc : CleanGap π h v i j
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hi, j, hc⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, j, hg, hc⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hex⟩))
  have hN : N.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ha'.2 (exists_gap_of_lt ha'.1 hb'.1 hlt)
    · exact hb'.2 (exists_gap_of_lt hb'.1 ha'.1 hgt)
  have hC : C.card ≤ B.card + 1 := by
    let sc : Fin π.length → Fin π.length := fun i =>
      if hc : ∃ j, Gap π h v i j then hc.choose else i
    have hsc : ∀ i, (∃ j, Gap π h v i j) → Gap π h v i (sc i) := by
      intro i hi
      have : sc i = hi.choose := dif_pos hi
      rw [this]; exact hi.choose_spec
    have hmap : ∀ i ∈ C, sc i ∈ B ∪ N := by
      intro i hi
      obtain ⟨hiV, j, hcl⟩ := Finset.mem_filter.mp hi
      have hg := hsc i ⟨j, hcl.1⟩
      have hjeq : sc i = j := gap_right_unique hg hcl.1
      have hclean : CleanGap π h v i (sc i) := by rw [hjeq]; exact hcl
      have hjV : sc i ∈ V := mem_Vis.mpr ⟨hg.2.1, hg.2.2.2.1⟩
      by_cases hex : ∃ j', Gap π h v (sc i) j'
      · obtain ⟨j', hg'⟩ := hex
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjV, j', hg', fun hc2 => ?_⟩)
        exact f2_false hNS hsol hlen hclean hc2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjV, hex⟩)
    have hinj : Set.InjOn sc (C : Set (Fin π.length)) := by
      intro i hi i' hi' heq
      obtain ⟨_, j, hcl⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      obtain ⟨_, j', hcl'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi')
      have h1 := hsc i ⟨j, hcl.1⟩
      have h2 := hsc i' ⟨j', hcl'.1⟩
      rw [← heq] at h2
      exact gap_left_unique h1 h2
    have := Finset.card_le_card_of_injOn sc (fun i hi => Finset.mem_coe.mpr (hmap i hi)) hinj
    have h2 := Finset.card_union_le B N
    omega
  have hBS : (V.filter (fun i => ∃ j, Gap π h v i j ∧
        ∃ s : Fin π.length, i.1 < s.1 ∧ s.1 < j.1 ∧ Split π h s)).card ≤
      (Finset.univ.filter (Split π h)).card := card_gapStarts_le (π := π) h v (Split π h)
  have hBF : (V.filter (fun i => ∃ j, Gap π h v i j ∧
        ∃ s : Fin π.length, i.1 < s.1 ∧ s.1 < j.1 ∧
          (InTok π h s ∧ ¬ nxt π s < π.length))).card ≤
      (Finset.univ.filter (fun c => InTok π h c ∧ ¬ nxt π c < π.length)).card :=
    by convert card_gapStarts_le (π := π) h v (fun c => InTok π h c ∧ ¬ nxt π c < π.length)
  have hBW : (((heads π).erase h).biUnion (fun h' => altStarts π h h' v)).card ≤
      ∑ h' ∈ (heads π).erase h, pairAlt π h h' v := Finset.card_biUnion_le
  have hBsub : B ⊆ (((V.filter (fun i => ∃ j, Gap π h v i j ∧
        ∃ s : Fin π.length, i.1 < s.1 ∧ s.1 < j.1 ∧ Split π h s)) ∪
      (V.filter (fun i => ∃ j, Gap π h v i j ∧
        ∃ s : Fin π.length, i.1 < s.1 ∧ s.1 < j.1 ∧
          (InTok π h s ∧ ¬ nxt π s < π.length)))) ∪
      ((heads π).erase h).biUnion (fun h' => altStarts π h h' v)) := by
    intro i hi
    obtain ⟨hiV, j, hg, hnc⟩ := Finset.mem_filter.mp hi
    by_cases hA : ∀ s : Fin π.length, ¬ InTok π h s → wvar π s = v → ¬ (i.1 < s.1 ∧ s.1 < j.1)
    · by_cases hB' : ∀ s : Fin π.length, i.1 < s.1 → s.1 < j.1 → ¬ Split π h s
      · by_cases hD : ∀ c : Fin π.length, InTok π h c → i.1 < c.1 → c.1 < j.1 →
            nxt π c < π.length
        · exact absurd ⟨hg, hA, hB', hD⟩ hnc
        · push Not at hD
          obtain ⟨c, hcT, h1, h2, hc3⟩ := hD
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hiV, j, hg, c, h1, h2, hcT, not_lt.mpr hc3⟩))
      · push Not at hB'
        obtain ⟨s, h1, h2, hs⟩ := hB'
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hiV, j, hg, s, h1, h2, hs⟩))
    · push Not at hA
      obtain ⟨s, hsT, hsv, h1, h2⟩ := hA
      obtain ⟨h', hh', hsT'⟩ := exists_head_inTok π s
      have hne : h' ≠ h := fun e => hsT (by rw [← e]; exact hsT')
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h',
        Finset.mem_erase.mpr ⟨hne, mem_heads.mpr hh'⟩,
        Finset.mem_filter.mpr ⟨hiV, j, hg, s, hsT', hsv, h1, h2⟩⟩)
  have hBcard : B.card ≤ (splitSet π h).card + (finalSet π h).card +
      ∑ h' ∈ (heads π).erase h, pairAlt π h h' v := by
    refine le_trans (Finset.card_le_card hBsub) ?_
    refine le_trans (Finset.card_union_le _ _) ?_
    have h3 := Finset.card_union_le
      (V.filter (fun i => ∃ j, Gap π h v i j ∧
        ∃ s : Fin π.length, i.1 < s.1 ∧ s.1 < j.1 ∧ Split π h s))
      (V.filter (fun i => ∃ j, Gap π h v i j ∧
        ∃ s : Fin π.length, i.1 < s.1 ∧ s.1 < j.1 ∧
          (InTok π h s ∧ ¬ nxt π s < π.length)))
    have e1 : splitSet π h = Finset.univ.filter (Split π h) := rfl
    have e2 : finalSet π h = Finset.univ.filter
        (fun c => InTok π h c ∧ ¬ nxt π c < π.length) := rfl
    rw [e1, e2]
    omega
  have h4 := Finset.card_le_card hVsub
  have h5 := Finset.card_union_le (N ∪ C) B
  have h6 := Finset.card_union_le N C
  omega

/-! ### Splits and finals are few -/

/-- A step reads the occurrence of at most one write. -/
theorem reader_unique {π : List (Action (Fin n))} {w w' : Fin π.length} {k : ℕ}
    (h1 : IsReader π w k) (h2 : IsReader π w' k) : w = w' := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  have hv : wvar π w' = wvar π w := by
    rw [a3] at b3; exact (Option.some.inj b3).symm
  by_contra hne
  have hne' : w.1 ≠ w'.1 := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have := nxt_le_of π w hlt (by rw [effAt_getElem w'.2]; exact congrArg some hv)
    omega
  · have := nxt_le_of π w' hgt (by rw [effAt_getElem w.2]; exact congrArg some hv.symm)
    omega

theorem split_isHead {π : List (Action (Fin n))} {h s : Fin π.length} (hs : Split π h s) :
    isHead π s := by
  intro i hi
  obtain ⟨hnT, w, hwT, hw⟩ := hs
  obtain ⟨h1, h2, h3, _⟩ := justL_spec hi
  have : i = w := reader_unique ⟨h1, h2, h3⟩ hw
  subst this
  exact hnT (inTok_justL hwT hi)

theorem splitSet_subset_heads (π : List (Action (Fin n))) (h : Fin π.length) :
    splitSet π h ⊆ heads π := by
  intro s hs
  exact mem_heads.mpr (split_isHead (by simpa [splitSet] using hs))

theorem card_splitSet_le (π : List (Action (Fin n))) (hπ : NoDeadWrite π) (h : Fin π.length) :
    (splitSet π h).card ≤ n :=
  le_trans (Finset.card_le_card (splitSet_subset_heads π h)) (heads_card_le π hπ)

/-- The split sets of distinct heads are disjoint, so all splits together are at most `n`. -/
theorem sum_card_splitSet_le (π : List (Action (Fin n))) (hπ : NoDeadWrite π) :
    ∑ h ∈ heads π, (splitSet π h).card ≤ n := by
  rw [← Finset.card_biUnion]
  · exact le_trans (Finset.card_le_card (Finset.biUnion_subset.mpr
      (fun h _ => splitSet_subset_heads π h))) (heads_card_le π hπ)
  · intro h hh h' hh' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨_, w, hwT, hw⟩ := (by simpa [splitSet] using hs : Split π h s)
    obtain ⟨_, w', hwT', hw'⟩ := (by simpa [splitSet] using hs' : Split π h' s)
    have hww : w = w' := reader_unique hw hw'
    subst hww
    obtain ⟨k, hk⟩ := hwT
    obtain ⟨k', hk'⟩ := hwT'
    apply hne
    have hhd := mem_heads.mp hh
    have hhd' := mem_heads.mp hh'
    rcases le_total k k' with hle | hle
    · exact (tIter_head_unique hhd hk hk' hle).2
    · exact ((tIter_head_unique hhd' hk' hk hle).2).symm

theorem card_finalSet_le (π : List (Action (Fin n))) (h : Fin π.length) :
    (finalSet π h).card ≤ n := by
  have : (finalSet π h).card ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn (fun c => wvar π c) (fun _ _ => Finset.mem_coe.mpr
      (Finset.mem_univ _)) ?_
    intro c hc c' hc' heq
    have hc1 := (by simpa [finalSet] using Finset.mem_coe.mp hc : InTok π h c ∧ ¬ nxt π c < π.length)
    have hc2 := (by simpa [finalSet] using Finset.mem_coe.mp hc' :
      InTok π h c' ∧ ¬ nxt π c' < π.length)
    by_contra hne
    have hne' : c.1 ≠ c'.1 := fun e => hne (Fin.ext e)
    simp only at heq
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := nxt_le_of π c hlt (by rw [effAt_getElem c'.2]; exact congrArg some heq.symm)
      exact hc1.2 (lt_of_le_of_lt this c'.2)
    · have := nxt_le_of π c' hgt (by rw [effAt_getElem c.2]; exact congrArg some heq)
      exact hc2.2 (lt_of_le_of_lt this c.2)
  simpa using this

/-! ### (F3) assembled -/

theorem tlev_eq_sum_vis (π : List (Action (Fin n))) (h : Fin π.length) :
    tlev π h = ∑ v : Fin n, (Vis π h v).card := by
  rw [← card_inTok_eq_tlev]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => wvar π j) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  congr 1
  ext j
  simp [Vis, and_comm]

/-- **(F3)**  A token walk is at most `n · 2 (1 + 2n + n C)` long if all pair alternations are at most
`C` (and the plan has no dead write). -/
theorem tlev_le_of_pairAlt {T : Task (Fin n)} (hNS : M2Delta.NoSelf T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = minLen T) (C : ℕ)
    (hC : ∀ a b : Fin π.length, a ≠ b → ∀ v, pairAlt π a b v ≤ C) (h : Fin π.length) :
    tlev π h ≤ n * (2 * (1 + n + n + n * C)) := by
  have hND := noDeadWrite_of_shortest hNS hsol hlen
  rw [tlev_eq_sum_vis]
  have hper : ∀ v : Fin n, (Vis π h v).card ≤ 2 * (1 + n + n + n * C) := by
    intro v
    have h1 := card_vis_le hNS hsol hlen h v
    have h2 := card_splitSet_le π hND h
    have h3 := card_finalSet_le π h
    have h4 : ∑ h' ∈ (heads π).erase h, pairAlt π h h' v ≤ n * C := by
      calc ∑ h' ∈ (heads π).erase h, pairAlt π h h' v
          ≤ ∑ _h' ∈ (heads π).erase h, C :=
            Finset.sum_le_sum (fun h' hh' => hC h h' (Finset.mem_erase.mp hh').1.symm v)
        _ = ((heads π).erase h).card * C := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ n * C := Nat.mul_le_mul_right _
            (le_trans (Finset.card_erase_le) (heads_card_le π hND))
    omega
  calc ∑ v : Fin n, (Vis π h v).card ≤ ∑ _v : Fin n, 2 * (1 + n + n + n * C) :=
        Finset.sum_le_sum (fun v _ => hper v)
    _ = n * (2 * (1 + n + n + n * C)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### (F4) the bridge -/

/-- **PAIR ALTERNATION BOUND IMPLIES `PolyPlans`.**  If every solvable `NoSelf` task on `n ≥ 2`
variables has SOME shortest plan in which any two distinct tokens (chain heads `a ≠ b`) alternate at
most `C` times on any variable, then `minLen ≤ n · n · 2 (1 + 2n + nC)`, and `PolyPlans` holds. -/
theorem polyPlans_of_pairAlt (C : ℕ)
    (hyp : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
        ∀ a b : Fin π.length, a ≠ b → ∀ v, pairAlt π a b v ≤ C) :
    PolyPlans := by
  refine ⟨fun n => n * (n * (2 * (1 + n + n + n * C))) + 2, ⟨8 + 2 * C, 3, fun m => ?_⟩,
    fun n T hT => ?_⟩
  · show m * (m * (2 * (1 + m + m + m * C))) + 2 ≤ (8 + 2 * C) * (m + 1) ^ 3
    have e : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by ring
    have h1 : m * m ≤ (m + 1) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (m * m * m)]
    have h2 : m * m * m ≤ (m + 1) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (m * m)]
    have h3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h4 : C * (m * m * m) ≤ C * (m + 1) ^ 3 := Nat.mul_le_mul_left C h2
    calc m * (m * (2 * (1 + m + m + m * C))) + 2
        = 2 * (m * m) + 4 * (m * m * m) + 2 * (C * (m * m * m)) + 2 := by ring
      _ ≤ 2 * (m + 1) ^ 3 + 4 * (m + 1) ^ 3 + 2 * (C * (m + 1) ^ 3) + 2 * (m + 1) ^ 3 := by
          omega
      _ = (8 + 2 * C) * (m + 1) ^ 3 := by ring
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    by_cases hn : 2 ≤ n
    · have key : ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
          minLen T ≤ n * (n * (2 * (1 + n + n + n * C))) := by
        intro T' hNS hT'
        obtain ⟨π', hπ', hlen', hpa⟩ := hyp n hn T' hNS hT'
        rw [← hlen']
        exact length_le_n_mul_of_tlev π' (noDeadWrite_of_shortest hNS hπ' hlen')
          (n * (2 * (1 + n + n + n * C)))
          (tlev_le_of_pairAlt hNS hπ' hlen' C hpa)
      have hmin : minLen T ≤ n * (n * (2 * (1 + n + n + n * C))) :=
        (M6SelfFree.classMax_selfFree hn _).mpr key T hT
      show π.length ≤ n * (n * (2 * (1 + n + n + n * C))) + 2
      omega
    · have hb := ClassMax.minLen_le_two_pow_sub_one T hT
      have hn1 : n ≤ 1 := by omega
      have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
      show π.length ≤ n * (n * (2 * (1 + n + n + n * C))) + 2
      omega

/-- **Polynomial version.**  A pair alternation bound that grows polynomially in `n` (instead of a
constant) on some shortest plan of every solvable `NoSelf` task still gives `PolyPlans`. -/
theorem polyPlans_of_pairAlt_poly (C : ℕ → ℕ) (hC : IsPoly C)
    (hyp : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
        ∀ a b : Fin π.length, a ≠ b → ∀ v, pairAlt π a b v ≤ C n) :
    PolyPlans := by
  obtain ⟨A, k, hA⟩ := hC
  refine ⟨fun n => n * (n * (2 * (1 + n + n + n * C n))) + 2, ⟨8 + 2 * A, k + 3, fun m => ?_⟩,
    fun n T hT => ?_⟩
  · show m * (m * (2 * (1 + m + m + m * C m))) + 2 ≤ (8 + 2 * A) * (m + 1) ^ (k + 3)
    have hm : C m ≤ A * (m + 1) ^ k := hA m
    have e : (m + 1) ^ (k + 3) = (m + 1) ^ k * (m + 1) ^ 3 := by ring
    have e3 : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by ring
    have hk : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have h1 : m * m ≤ (m + 1) ^ 3 := by rw [e3]; nlinarith [Nat.zero_le (m * m * m)]
    have h2 : m * m * m ≤ (m + 1) ^ 3 := by rw [e3]; nlinarith [Nat.zero_le (m * m)]
    have h3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hP : (m + 1) ^ 3 ≤ (m + 1) ^ (k + 3) := by rw [e]; nlinarith
    have hCm : m * m * m * C m ≤ A * (m + 1) ^ (k + 3) := by
      calc m * m * m * C m ≤ (m + 1) ^ 3 * (A * (m + 1) ^ k) := Nat.mul_le_mul h2 hm
        _ = A * (m + 1) ^ (k + 3) := by rw [e]; ring
    calc m * (m * (2 * (1 + m + m + m * C m))) + 2
        = 2 * (m * m) + 4 * (m * m * m) + 2 * (m * m * m * C m) + 2 := by ring
      _ ≤ 2 * (m + 1) ^ (k + 3) + 4 * (m + 1) ^ (k + 3) + 2 * (A * (m + 1) ^ (k + 3))
            + 2 * (m + 1) ^ (k + 3) := by omega
      _ = (8 + 2 * A) * (m + 1) ^ (k + 3) := by ring
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    by_cases hn : 2 ≤ n
    · have key : ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
          minLen T ≤ n * (n * (2 * (1 + n + n + n * C n))) := by
        intro T' hNS hT'
        obtain ⟨π', hπ', hlen', hpa⟩ := hyp n hn T' hNS hT'
        rw [← hlen']
        exact length_le_n_mul_of_tlev π' (noDeadWrite_of_shortest hNS hπ' hlen')
          (n * (2 * (1 + n + n + n * C n)))
          (tlev_le_of_pairAlt hNS hπ' hlen' (C n) hpa)
      have hmin : minLen T ≤ n * (n * (2 * (1 + n + n + n * C n))) :=
        (M6SelfFree.classMax_selfFree hn _).mpr key T hT
      show π.length ≤ n * (n * (2 * (1 + n + n + n * C n))) + 2
      omega
    · have hb := ClassMax.minLen_le_two_pow_sub_one T hT
      have hn1 : n ≤ 1 := by omega
      have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
      show π.length ≤ n * (n * (2 * (1 + n + n + n * C n))) + 2
      omega

end PairAlt

end Strips11
