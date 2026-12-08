import StripsOneOne.Delay

/-!
# The window-deletion lemma for the token game (HANDOFF.md §20, §32)

The TG version of `MX.window_delete` (`MXWindow.lean`).  Tokens `j : ι` are followed by position
functions `pos j` on windows `[a j, b j]`, with the walk property of the Bypass lemma: every step
inside the window is a move of the token (from `pos j t` to `pos j (t + 1)`) or a step that does not
start from its literal (and the token stays).  Each token returns to its starting literal
`h j = pos j (a j)` at the end of its window.

Delete the moves of every token inside its window; the token *waits* on `h j`.  This is a valid
relaxed sequence with the same end points if

* no remaining step inside `j`'s window enters the variable of `h j` (`hfree`),
* no remaining move inside `j`'s window leaves `h j` (`hdep`; such a move would make the waiting
  token vanish),
* distinct indices sit on distinct literals while both are tracked (`hdisj`).

So a shortest solution admits no such choice of windows with a deleted move
(`window_delete_tg`).  Splits from a tracked token's literal are excluded by the walk property,
which matches the refreshing convention of `TokTrack.lean` (a split renames its parent).
-/

namespace STRIPS.OneOne

variable {n : ℕ}

open Classical in
/-- **Window-deletion lemma (TG).**  See the module docstring. -/
theorem window_delete_tg {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℕ) (pos : ι → ℕ → Lit n)
    (hab : ∀ j, a j ≤ b j) (hbL : ∀ j, b j ≤ ss.length)
    (hret : ∀ j, pos j (b j) = pos j (a j))
    (hmem : ∀ j, pos j (a j) ∈ conf P₀ ss (a j))
    (hwalk : ∀ j t (ht : t < ss.length), a j ≤ t → t < b j →
      (ss[t].split = false ∧ ss[t].act.pre = pos j t ∧ ss[t].act.eff = pos j (t + 1)) ∨
      (pos j (t + 1) = pos j t ∧ ss[t].act.pre ≠ pos j t))
    (hdisj : ∀ j j' t, j ≠ j' → a j ≤ t → t ≤ b j → a j' ≤ t → t ≤ b j' → pos j t ≠ pos j' t)
    (hfree : ∀ t (ht : t < ss.length),
      (∀ j, a j ≤ t → t < b j → ¬ (ss[t].split = false ∧ ss[t].act.pre = pos j t)) →
      ∀ j, a j ≤ t → t < b j → ss[t].act.eff.var ≠ (pos j (a j)).var)
    (hdep : ∀ t (ht : t < ss.length),
      (∀ j, a j ≤ t → t < b j → ¬ (ss[t].split = false ∧ ss[t].act.pre = pos j t)) →
      ∀ j, a j ≤ t → t < b j → ss[t].split = false → ss[t].act.pre ≠ pos j (a j))
    {t₀ : ℕ} (ht₀ : t₀ < ss.length) {j₀ : ι} (h₀ : a j₀ ≤ t₀ ∧ t₀ < b j₀)
    (hmv₀ : ss[t₀].split = false ∧ ss[t₀].act.pre = pos j₀ t₀) : False := by
  have hrun := h.1.2
  set L := ss.length with hL
  set C := conf P₀ ss with hC
  have hval : ∀ t (ht : t < L), ss[t].act ∈ T.acts ∧ ss[t].Valid (C t) := valid_conf hrun
  have hsucc : ∀ t (ht : t < L), C (t + 1) = ss[t].next (C t) := conf_succ P₀ ss
  -- deleted steps
  let Del : ℕ → Prop := fun t => ∃ j, a j ≤ t ∧ t < b j ∧ ∃ ht : t < L,
    ss[t].split = false ∧ ss[t].act.pre = pos j t
  have hDel : ∀ t (ht : t < L), (∀ j, a j ≤ t → t < b j →
      ¬ (ss[t].split = false ∧ ss[t].act.pre = pos j t)) ↔ ¬ Del t := by
    intro t ht
    constructor
    · rintro hn ⟨j, h1, h2, _, h3⟩; exact hn j h1 h2 h3
    · intro hn j h1 h2 h3; exact hn ⟨j, h1, h2, ht, h3⟩
  -- a move inside a window follows the walk
  have hmove_eff : ∀ j t (ht : t < L), a j ≤ t → t < b j → ss[t].split = false →
      ss[t].act.pre = pos j t → ss[t].act.eff = pos j (t + 1) := by
    intro j t ht h1 h2 hs hp
    rcases hwalk j t ht h1 h2 with hx | hx
    · exact hx.2.2
    · exact absurd hp hx.2
  -- tracked tokens are on their literals
  have hpos_mem : ∀ j t, a j ≤ t → t ≤ b j → pos j t ∈ C t := by
    intro j t h1 h2
    induction t, h1 using Nat.le_induction with
    | base => exact hmem j
    | succ t h1 ih =>
      have htL : t < L := by have := hbL j; omega
      rw [hsucc t htL]
      rcases hwalk j t htL h1 (by omega) with hx | hx
      · rw [← hx.2.2]; exact Finset.mem_insert_self _ _
      · rw [hx.1]
        exact Finset.mem_insert_of_mem (Step.mem_base_of_ne _ (Ne.symm hx.2) (ih (by omega)))
  -- the modified configurations
  let W : ι → ℕ → Prop := fun j t => a j ≤ t ∧ t ≤ b j
  let S : ℕ → Finset (Lit n) := fun t => (Finset.univ.filter (fun j => W j t)).image (fun j => pos j t)
  let H : ℕ → Finset (Lit n) := fun t =>
    (Finset.univ.filter (fun j => W j t)).image (fun j => pos j (a j))
  let D : ℕ → Finset (Lit n) := fun t => (C t \ S t) ∪ H t
  have hmemS : ∀ l t, l ∈ S t ↔ ∃ j, W j t ∧ pos j t = l := by
    intro l t; simp [S]
  have hmemH : ∀ l t, l ∈ H t ↔ ∃ j, W j t ∧ pos j (a j) = l := by
    intro l t; simp [H]
  have hmemD : ∀ l t, l ∈ D t ↔ (l ∈ C t ∧ l ∉ S t) ∨ l ∈ H t := by
    intro l t; simp [D]
  -- a literal of `C t` that is not the precondition of a remaining step and survives to `t + 1`
  -- unmoved lies in `D t`
  have hkeep : ∀ t (ht : t < L) l, l ∈ C t → l ≠ ss[t].act.pre ∨ ss[t].split = true →
      (∀ j, a j ≤ t → t < b j → pos j (t + 1) ≠ l) → l ∈ D t := by
    intro t ht l hl hne hnS
    rw [hmemD]
    by_cases hlS : l ∈ S t
    · obtain ⟨j, ⟨h1, h2⟩, hj⟩ := (hmemS l t).1 hlS
      rcases Nat.lt_or_ge t (b j) with htb | htb
      · rcases hwalk j t ht h1 htb with hx | hx
        · rcases hne with hne | hne
          · exact absurd (by rw [hx.2.1, hj]) hne
          · rw [hx.1] at hne; exact absurd hne (by simp)
        · exact absurd (by rw [hx.1, hj]) (hnS j h1 htb)
      · have : t = b j := by omega
        right; rw [hmemH]; refine ⟨j, ⟨h1, h2⟩, ?_⟩; rw [← hret, ← this, hj]
    · exact Or.inl ⟨hl, hlS⟩
  -- a newly parked literal lies in `D t` unless it is the effect of step `t`
  have hnew : ∀ t (ht : t < L) j, a j = t + 1 → pos j (t + 1) ≠ ss[t].act.eff →
      pos j (t + 1) ∈ C t ∧ (pos j (t + 1) ≠ ss[t].act.pre ∨ ss[t].split = true) ∧
        pos j (t + 1) ∈ D t := by
    intro t ht j haj hne
    have hin : pos j (t + 1) ∈ C (t + 1) := by rw [← haj]; exact hmem j
    rw [hsucc t ht] at hin
    simp only [Step.next, Finset.mem_insert] at hin
    rcases hin with he | hb
    · exact absurd he hne
    · have hinC := Step.base_subset _ _ hb
      have hpre : pos j (t + 1) ≠ ss[t].act.pre ∨ ss[t].split = true := by
        by_cases hs : ss[t].split = true
        · exact Or.inr hs
        · left; intro hp
          rw [Step.base_of_move _ (by simpa using hs)] at hb
          exact (Finset.mem_erase.1 hb).1 hp
      refine ⟨hinC, hpre, hkeep t ht _ hinC hpre ?_⟩
      intro j' h1 h2 hj'
      have hjj : j ≠ j' := by rintro rfl; omega
      exact hdisj j j' (t + 1) hjj (by omega) (by have := hab j; omega) (by omega) (by omega) hj'.symm
  -- the relaxed sequence
  let o : ℕ → Option (Step n) := fun t => if ht : t < L then (if Del t then none else some ss[t])
    else none
  have hseq : ∀ t < L, RStep T (D t) (D (t + 1)) (o t) := by
    intro t ht
    by_cases hd : Del t
    · -- a deleted move: nothing new appears
      have ho : o t = none := by simp only [o, dite_eq_left_of_eq_true (eq_true ht), hd, ite_true]
      rw [ho]
      obtain ⟨j₁, a1, a2, _, a3, a4⟩ := hd
      have heff := hmove_eff j₁ t ht a1 a2 a3 a4
      intro l hl
      rcases (hmemD l (t + 1)).1 hl with ⟨hlC, hlS⟩ | hlH
      · rw [hsucc t ht] at hlC
        simp only [Step.next, Finset.mem_insert] at hlC
        rcases hlC with he | hb
        · exact absurd ((hmemS l (t + 1)).2 ⟨j₁, ⟨by omega, by omega⟩, by rw [← heff, he]⟩) hlS
        · rw [Step.base_of_move _ a3] at hb
          obtain ⟨hne, hlC'⟩ := Finset.mem_erase.1 hb
          exact hkeep t ht l hlC' (Or.inl hne) (fun j h1 h2 hj =>
            hlS ((hmemS l (t + 1)).2 ⟨j, ⟨by omega, by omega⟩, hj⟩))
      · obtain ⟨j, ⟨h1, h2⟩, hj⟩ := (hmemH l (t + 1)).1 hlH
        rcases Nat.lt_or_ge t (a j) with hlt | hge
        · have haj : a j = t + 1 := by omega
          have hne : pos j (t + 1) ≠ ss[t].act.eff := by
            rw [heff]
            have hjj : j ≠ j₁ := by rintro rfl; omega
            exact hdisj j j₁ (t + 1) hjj (by omega) (by omega) (by omega) (by omega)
          rw [← hj, haj]; exact (hnew t ht j haj hne).2.2
        · exact (hmemD l t).2 (Or.inr ((hmemH l t).2 ⟨j, ⟨hge, by omega⟩, hj⟩))
    · -- a remaining step
      have ho : o t = some ss[t] := by simp only [o, dite_eq_left_of_eq_true (eq_true ht), hd, ite_false]
      rw [ho]
      have hnd := (hDel t ht).2 hd
      obtain ⟨hact, hpre, hfr⟩ := hval t ht
      -- literals of `D t` other than the precondition are in the base of `C t` or parked
      have hbaseD : ∀ l, l ∈ D t → (l ≠ ss[t].act.pre ∨ ss[t].split = true) →
          l ∈ ss[t].base (D t) := by
        intro l hl hne
        rcases hne with hne | hs
        · exact Step.mem_base_of_ne _ hne hl
        · rw [Step.base_of_split _ hs]; exact hl
      refine ⟨hact, ⟨?_, ?_⟩, ?_⟩
      · -- the precondition is available
        rw [hmemD]
        by_cases hS : ss[t].act.pre ∈ S t
        · obtain ⟨j, ⟨h1, h2⟩, hj⟩ := (hmemS _ t).1 hS
          rcases Nat.lt_or_ge t (b j) with htb | htb
          · rcases hwalk j t ht h1 htb with hx | hx
            · exact absurd ⟨hx.1, hx.2.1⟩ (hnd j h1 htb)
            · exact absurd hj.symm hx.2
          · right; rw [hmemH]; refine ⟨j, ⟨h1, h2⟩, ?_⟩
            rw [← hret, show b j = t by omega, hj]
        · exact Or.inl ⟨hpre, hS⟩
      · -- the effect variable is free
        intro l hl
        have hlD : l ∈ D t := Step.base_subset _ _ hl
        have hne : l ≠ ss[t].act.pre ∨ ss[t].split = true := by
          by_cases hs : ss[t].split = true
          · exact Or.inr hs
          · left; intro hp
            rw [Step.base_of_move _ (by simpa using hs)] at hl
            exact (Finset.mem_erase.1 hl).1 hp
        rcases (hmemD l t).1 hlD with ⟨hlC, _⟩ | hlH
        · apply hfr l
          rcases hne with hne | hs
          · exact Step.mem_base_of_ne _ hne hlC
          · rw [Step.base_of_split _ hs]; exact hlC
        · obtain ⟨j, ⟨h1, h2⟩, hj⟩ := (hmemH l t).1 hlH
          rcases Nat.lt_or_ge t (b j) with htb | htb
          · rw [← hj]; exact fun he => hfree t ht hnd j h1 htb he.symm
          · have hlC : l ∈ C t := by
              rw [← hj, ← hret, show b j = t by omega]; exact hpos_mem j t h1 h2
            apply hfr l
            rcases hne with hne | hs
            · exact Step.mem_base_of_ne _ hne hlC
            · rw [Step.base_of_split _ hs]; exact hlC
      · -- nothing appears except the effect
        intro l hl
        simp only [Step.next, Finset.mem_insert]
        rcases (hmemD l (t + 1)).1 hl with ⟨hlC, hlS⟩ | hlH
        · rw [hsucc t ht] at hlC
          simp only [Step.next, Finset.mem_insert] at hlC
          rcases hlC with he | hb
          · exact Or.inl he
          · right
            have hlC' := Step.base_subset _ _ hb
            have hne : l ≠ ss[t].act.pre ∨ ss[t].split = true := by
              by_cases hs : ss[t].split = true
              · exact Or.inr hs
              · left; intro hp
                rw [Step.base_of_move _ (by simpa using hs)] at hb
                exact (Finset.mem_erase.1 hb).1 hp
            exact hbaseD l (hkeep t ht l hlC' hne (fun j h1 h2 hj =>
              hlS ((hmemS l (t + 1)).2 ⟨j, ⟨by omega, by omega⟩, hj⟩))) hne
        · obtain ⟨j, ⟨h1, h2⟩, hj⟩ := (hmemH l (t + 1)).1 hlH
          rcases Nat.lt_or_ge t (a j) with hlt | hge
          · have haj : a j = t + 1 := by omega
            by_cases he : pos j (t + 1) = ss[t].act.eff
            · left; rw [← hj, haj, he]
            · right
              obtain ⟨_, hpre', hD'⟩ := hnew t ht j haj he
              rw [← hj, haj]; exact hbaseD _ hD' hpre'
          · right
            have hlD : l ∈ D t := (hmemD l t).2 (Or.inr ((hmemH l t).2 ⟨j, ⟨hge, by omega⟩, hj⟩))
            apply hbaseD l hlD
            by_cases hs : ss[t].split = true
            · exact Or.inr hs
            · left; intro hp
              exact hdep t ht hnd j hge (by omega) (by simpa using hs) (by rw [hj, hp])
  -- the relaxed sequence gives a shorter plan
  have hD0 : ↑(D 0) ⊆ lits T.init := by
    intro l hl
    apply h.1.1
    rcases (hmemD l 0).1 hl with ⟨hlC, _⟩ | hlH
    · simpa [hC] using hlC
    · obtain ⟨j, ⟨h1, _⟩, hj⟩ := (hmemH l 0).1 hlH
      have := hmem j
      rw [show a j = 0 by omega] at this hj
      rw [← hj]; simpa [hC] using this
  have hDL : T.goal ⊆ D L := by
    intro l hl
    rw [← conf_length hrun] at hl
    rw [hmemD]
    by_cases hS : l ∈ S L
    · obtain ⟨j, ⟨h1, h2⟩, hj⟩ := (hmemS l L).1 hS
      right; rw [hmemH]; refine ⟨j, ⟨h1, h2⟩, ?_⟩
      rw [← hret, show b j = L by have := hbL j; omega, hj]
    · exact Or.inl ⟨hl, hS⟩
  obtain ⟨s', hex, hgoal⟩ := exec_of_rseq L hseq T.init hD0
  have hplan : T.IsPlan (rplan o L) := ⟨s', hex, fun l hl => hgoal (hDL hl)⟩
  have hlen : (rplan o L).length + 1 ≤ L := by
    have h1 := rplan_length o L
    have h2 : 1 ≤ ((Finset.range L).filter (fun t => o t = none)).card := by
      apply Finset.card_pos.2
      refine ⟨t₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht₀, ?_⟩⟩
      simp only [o, dite_eq_left_of_eq_true (eq_true ht₀)]
      rw [ite_eq_left_iff.2 (fun hn => absurd ⟨j₀, h₀.1, h₀.2, ht₀, hmv₀⟩ hn)]
    omega
  obtain ⟨P₁, ss₁, hsol₁, hlen₁⟩ := tgSolution_of_plan hplan
  have := h.2 P₁ ss₁ hsol₁
  omega

end STRIPS.OneOne
