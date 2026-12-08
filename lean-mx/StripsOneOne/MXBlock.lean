import StripsOneOne.MXSep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Block reduction for MX (HANDOFF.md §35)

The locks (twin pairs) are labelled by regions `reg : Fin m → Fin q` (twins have the same label;
think: the block of the token graph that contains the lock).  A move `g → h` is a *crossing* if `g`
or `h` is untwinned or their regions differ.  The separation hypothesis `hsep` says that every
token `X` is a cut vertex between its regions: for each region `r` there is a set `S` of tokens,
`X ∉ S`, that meets the other tokens only through `X`, contains the owners of the twins of `X`'s
`r`-states and none of the owners of the twins of `X`'s other states.  (For the block-cut tree of
the token graph this holds with `S` = the component of `Γ − X` through the block `r`.)

* `cross_once`: in a cheapest run every state is entered by a crossing at most once
  (separating-arc lemma `sep_no_return`, and the Return lemma for untwinned targets).  Hence there
  are at most `m` crossings (`card_cross_le`).
* `seg_bound`: between crossings the regions evolve independently, and each region's moves form a
  cheapest region run.  So if every region-`r` reachability question has an answer with at most
  `B r` moves, a crossing-free stretch has at most `∑ r, B r` moves.
* **`block_bound`**: a cheapest run has at most `m + (m + 1) · ∑ r, B r` moves.

So MX has polynomial shortest runs as soon as its blocks (2-connected components) do.
-/

namespace MX

variable {k m q : ℕ}

/-- A crossing move `g → h`. -/
def IsCross (I : Inst k m) (reg : Fin m → Fin q) (g h : Fin m) : Prop :=
  I.twin g = none ∨ I.twin h = none ∨ reg g ≠ reg h

/-- A move inside region `r`. -/
def RegMove (I : Inst k m) (reg : Fin m → Fin q) (r : Fin q) (g h : Fin m) : Prop :=
  I.twin g ≠ none ∧ I.twin h ≠ none ∧ reg g = r ∧ reg h = r

/-- Reachability by moves inside region `r`. -/
def RegReach (I : Inst k m) (reg : Fin m → Fin q) (r : Fin q) (c c' : Conf k m) (N : ℕ) :
    Prop :=
  ∃ conf o L, IsRun I conf o L ∧ conf 0 = c ∧ conf L = c' ∧ nMoves o L = N ∧
    ∀ t < L, ∀ i s, o t = some (i, s) → RegMove I reg r (conf t i) s

/-- The separation hypothesis (every token is a cut vertex between its regions). -/
def Separated (I : Inst k m) (reg : Fin m → Fin q) : Prop :=
  ∀ X r, ∃ S : Finset (Fin k), X ∉ S ∧
    (∀ s s', I.twin s = some s' → I.owner s ∈ S → I.owner s' ∈ S ∨ I.owner s' = X) ∧
    (∀ s s', I.owner s = X → I.twin s = some s' → (I.owner s' ∈ S ↔ reg s = r))

/-- **Each state is entered by a crossing at most once** in a cheapest run. -/
theorem cross_once {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hsep : Separated I reg) {X : Fin k} {hs : Fin m} {t t' : ℕ} (htt : t < t') (ht' : t' < L)
    (hot : o t = some (X, hs)) (hot' : o t' = some (X, hs)) (hc : IsCross I reg (conf t X) hs) :
    False := by
  by_cases hh : I.twin hs = none
  · -- untwinned target: Return lemma
    have hst := h.1 t (by omega); rw [hot] at hst
    have hst' := h.1 t' ht'; rw [hot'] at hst'
    have e1 : conf (t + 1) X = hs := by rw [hst.2, Function.update_self]
    have e2 : conf (t' + 1) X = hs := by rw [hst'.2, Function.update_self]
    obtain ⟨u, _, _, i, s, _, htw⟩ := return_lemma h (z := X) (T := t + 1) (R := t' + 1)
      (by omega) (by rw [e1, e2]) (t₀ := t') (by omega) (by omega) hot'
    rw [e1] at htw
    rw [hsym _ _ htw] at hh; exact absurd hh (by simp)
  · obtain ⟨S, hXS, hS, hSX⟩ := hsep X (reg hs)
    have hst := h.1 t (by omega); rw [hot] at hst
    have hownh : I.owner hs = X := hst.1.2.1
    have hownt := owner_conf h.1 hown t (by omega) X
    refine sep_no_return h hown hsym S X hXS hS htt ht' hot ?_ ?_ hot'
    · intro s' htw hs'S
      rcases hc with hc | hc | hc
      · rw [hc] at htw; exact absurd htw (by simp)
      · exact hh hc
      · exact hc ((hSX _ _ hownt htw).1 hs'S)
    · intro s' htw
      exact (hSX _ _ hownh htw).2 rfl

open Classical in
/-- The crossing steps of a run. -/
noncomputable def crossSteps (I : Inst k m) (reg : Fin m → Fin q) (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter fun t => ∃ i s, o t = some (i, s) ∧ IsCross I reg (conf t i) s

/-- **At most `m` crossings.** -/
theorem card_cross_le {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hsep : Separated I reg) : (crossSteps I reg conf o L).card ≤ m := by
  classical
  -- the target state of a move
  let tgt : ℕ → Option (Fin m) := fun t => (o t).map Prod.snd
  have hinj : Set.InjOn tgt (crossSteps I reg conf o L : Set ℕ) := by
    intro t ht t' ht' he
    simp only [crossSteps, Finset.coe_filter, Finset.mem_range] at ht ht'
    obtain ⟨htL, i, s, hot, hc⟩ := ht
    obtain ⟨htL', i', s', hot', hc'⟩ := ht'
    have hs : s = s' := by
      simp only [tgt, hot, hot', Option.map_some] at he; exact Option.some.inj he
    subst hs
    have hst := h.1 t htL; rw [hot] at hst
    have hst' := h.1 t' htL'; rw [hot'] at hst'
    have hii : i = i' := hst.1.2.1.symm.trans hst'.1.2.1
    subst hii
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact cross_once h hown hsym hsep hlt htL' hot hot' hc
    · exact cross_once h hown hsym hsep hlt htL hot' hot hc'
  have hsub : (crossSteps I reg conf o L).image tgt ⊆ (Finset.univ : Finset (Fin m)).image some := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    simp only [crossSteps, Finset.mem_filter] at ht
    obtain ⟨_, i, s, hot, _⟩ := ht
    simp [tgt, hot]
  calc (crossSteps I reg conf o L).card
      = ((crossSteps I reg conf o L).image tgt).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin m)).image some).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp

/-! ### A crossing-free stretch -/

/-- In a stretch without crossings, untwinned tokens stay put and twinned tokens keep their
region. -/
lemma region_persist {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) {a b : ℕ} (hb : b ≤ L)
    (hfree : ∀ t, a ≤ t → t < b → ∀ i s, o t = some (i, s) → ¬ IsCross I reg (conf t i) s)
    (j : Fin k) : ∀ t, a ≤ t → t ≤ b →
      (I.twin (conf a j) = none → conf t j = conf a j) ∧
      (I.twin (conf a j) ≠ none → I.twin (conf t j) ≠ none ∧ reg (conf t j) = reg (conf a j)) := by
  intro t hat htb
  induction t, hat using Nat.le_induction with
  | base => exact ⟨fun _ => rfl, fun h0 => ⟨h0, rfl⟩⟩
  | succ t hat ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hs := h t (by omega)
    cases hot : o t with
    | none =>
      rw [hot] at hs; rw [hs]; exact ⟨ih1, ih2⟩
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hs
      by_cases hji : j = i
      · subst hji
        have hnc := hfree t hat (by omega) j s hot
        simp only [IsCross, not_or] at hnc
        obtain ⟨hn1, hn2, hn3⟩ := hnc
        rw [hs.2, Function.update_self]
        refine ⟨fun h0 => absurd (ih1 h0 ▸ hn1) (by rw [h0]; simp), fun h0 => ⟨hn2, ?_⟩⟩
        rw [← (ih2 h0).2]; exact (not_not.1 hn3).symm
      · rw [hs.2, Function.update_of_ne hji]; exact ⟨ih1, ih2⟩

open Classical in
lemma nMoves_split_compl (o : ℕ → Option (Fin k × Fin m)) (T : Finset (Fin k)) (a n : ℕ) :
    nMoves (fun t => o (a + t)) n = nMoves (fstep T a o) n + nMoves (fstep (Finset.univ \ T) a o) n := by
  rw [nMoves_eq_sum, nMoves_eq_sum, nMoves_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold fstep
  cases o (a + t) with
  | none => simp
  | some st =>
    obtain ⟨i, s⟩ := st
    by_cases hi : i ∈ T <;> simp [hi]

/-- **Replacement.**  In a cheapest run, in a crossing-free stretch `[a, b)` the moves of the tokens
of region `r` (twinned at time `a`, region `r`) number at most `B r`, provided region-`r`
reachability questions have answers with at most `B r` moves. -/
theorem region_moves_le {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hreg : ∀ s s', I.twin s = some s' → reg s = reg s')
    (B : Fin q → ℕ)
    (hB : ∀ r a, a ≤ L → ∀ c' N, RegReach I reg r (conf a) c' N →
      ∃ N', N' ≤ B r ∧ Reach I (conf a) c' N')
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (hfree : ∀ t, a ≤ t → t < b → ∀ i s, o t = some (i, s) → ¬ IsCross I reg (conf t i) s)
    (r : Fin q) :
    nMoves (fstep ((Finset.univ : Finset (Fin k)).filter
      (fun j => I.twin (conf a j) ≠ none ∧ reg (conf a j) = r)) a o) (b - a) ≤ B r := by
  classical
  set T : Finset (Fin k) := Finset.univ.filter
    (fun j => I.twin (conf a j) ≠ none ∧ reg (conf a j) = r) with hT
  set n := b - a with hn
  have pers := region_persist h.1 hb hfree
  -- a move in the stretch is a region move of its token's region
  have mv : ∀ t, a ≤ t → t < b → ∀ i s, o t = some (i, s) →
      I.twin (conf a i) ≠ none ∧ I.twin s ≠ none ∧ reg s = reg (conf a i) ∧
        I.twin (conf t i) ≠ none ∧ reg (conf t i) = reg (conf a i) := by
    intro t h1 h2 i s hot
    have hnc := hfree t h1 h2 i s hot
    simp only [IsCross, not_or] at hnc
    obtain ⟨hn1, hn2, hn3⟩ := hnc
    have hta : I.twin (conf a i) ≠ none := by
      intro h0; exact hn1 (by rw [(pers i t h1 (by omega)).1 h0]; exact h0)
    have p2 := (pers i t h1 (by omega)).2 hta
    exact ⟨hta, hn2, by rw [← p2.2]; exact (not_not.1 hn3).symm, p2.1, p2.2⟩
  have hBrun := filter_run h.1 T (conf a) (a := a) (n := n) (by omega) (by
    intro t ht i s hot hiT j hjT hji htw
    have hm := mv (a + t) (by omega) (by omega) i s hot
    have hiT' := (Finset.mem_filter.1 hiT).2
    apply hjT
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hsym _ _ htw]; simp
    · rw [← hreg _ _ htw, hm.2.2.1, hiT'.2])
  set cT : Conf k m := fconf T conf (conf a) a n with hcT
  have hT0 : fconf T conf (conf a) a 0 = conf a := by
    funext j; unfold fconf; split_ifs <;> simp
  have hreach : RegReach I reg r (conf a) cT (nMoves (fstep T a o) n) := by
    refine ⟨_, _, n, hBrun, hT0, rfl, rfl, ?_⟩
    intro t ht i s hot
    unfold fstep at hot
    cases hot' : o (a + t) with
    | none => rw [hot'] at hot; exact absurd hot (by simp)
    | some st =>
      obtain ⟨i', s'⟩ := st
      rw [hot'] at hot; simp only at hot
      by_cases hiT : i' ∈ T
      · rw [ite_eq_left_iff.2 (fun hn => absurd hiT hn)] at hot
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hot)
        have hm := mv (a + t) (by omega) (by omega) i' s' hot'
        have hiT' := (Finset.mem_filter.1 hiT).2
        unfold fconf; rw [ite_eq_left_iff.2 (fun hn => absurd hiT hn)]
        exact ⟨hm.2.2.2.1, hm.2.1, by rw [hm.2.2.2.2, hiT'.2], by rw [hm.2.2.1, hiT'.2]⟩
      · rw [ite_eq_right_iff.2 (fun hc => absurd hc hiT)] at hot; exact absurd hot (by simp)
  by_contra hlt
  push Not at hlt
  obtain ⟨N', hN', hR'⟩ := hB r a (by omega) _ _ hreach
  -- the other tokens, run after the replacement
  set Tc : Finset (Fin k) := Finset.univ \ T with hTc
  have hOrun := filter_run h.1 Tc cT (a := a) (n := n) (by omega) (by
    intro t ht i s hot hiT j hjT hji htw
    have hjT' : j ∈ T := by simpa [hTc] using hjT
    have hiT' : i ∉ T := by simpa [hTc] using hiT
    have hm := mv (a + t) (by omega) (by omega) i s hot
    have hjr := (Finset.mem_filter.1 hjT').2
    have hcj : cT j = conf b j := by
      rw [hcT]; unfold fconf; rw [ite_eq_left_iff.2 (fun hn => absurd hjT' hn), show a + n = b by omega]
    rw [hcj] at htw
    have pj := (pers j b (by omega) le_rfl).2 hjr.1
    apply hiT'
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hm.1, ?_⟩
    rw [← hm.2.2.1, hreg _ _ htw, pj.2, hjr.2])
  have hO0 : fconf Tc conf cT a 0 = cT := by
    funext j; unfold fconf
    by_cases hj : j ∈ Tc
    · rw [ite_eq_left_iff.2 (fun hn => absurd hj hn), Nat.add_zero, hcT]; unfold fconf
      rw [ite_eq_right_iff.2 (fun hc => absurd hc (by simpa [hTc] using hj))]
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc hj)]
  have hOn : fconf Tc conf cT a n = conf b := by
    funext j; unfold fconf
    by_cases hj : j ∈ Tc
    · rw [ite_eq_left_iff.2 (fun hn => absurd hj hn), show a + n = b by omega]
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc hj), hcT]; unfold fconf
      rw [ite_eq_left_iff.2 (fun hn => absurd (by simpa [hTc] using hj) hn), show a + n = b by omega]
  have reachO : Reach I cT (conf b) (nMoves (fstep Tc a o) n) := ⟨_, _, n, hOrun, hO0, hOn, rfl⟩
  have reachA := reach_prefix h.1 (a := a) (by omega)
  have reachE := reach_suffix h.1 (a := b) hb
  have hall := reach_trans (reach_trans (reach_trans reachA hR') reachO) reachE
  have hmin := h.2 _ hall
  have c1 : nMoves o L = nMoves o a + nMoves (fun t => o (a + t)) (L - a) := by
    have := nMoves_split o a (L - a); rwa [show a + (L - a) = L by omega] at this
  have c2 : nMoves (fun t => o (a + t)) (L - a) =
      nMoves (fun t => o (a + t)) n + nMoves (fun t => o (b + t)) (L - b) := by
    have := nMoves_split (fun t => o (a + t)) n (L - b)
    rw [show n + (L - b) = L - a by omega] at this
    simp only [show ∀ t, a + (n + t) = b + t from fun t => by omega] at this
    exact this
  have hsp := nMoves_split_compl o T a n
  rw [← hTc] at hsp
  omega

open Classical in
/-- **Crossing-free stretches are short.** -/
theorem seg_bound {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hreg : ∀ s s', I.twin s = some s' → reg s = reg s')
    (B : Fin q → ℕ)
    (hB : ∀ r a, a ≤ L → ∀ c' N, RegReach I reg r (conf a) c' N →
      ∃ N', N' ≤ B r ∧ Reach I (conf a) c' N')
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (hfree : ∀ t, a ≤ t → t < b → ∀ i s, o t = some (i, s) → ¬ IsCross I reg (conf t i) s) :
    nMoves (fun t => o (a + t)) (b - a) ≤ ∑ r, B r := by
  set n := b - a with hn
  have pers := region_persist h.1 hb hfree
  let T : Fin q → Finset (Fin k) := fun r => Finset.univ.filter
    (fun j => I.twin (conf a j) ≠ none ∧ reg (conf a j) = r)
  have hsum : nMoves (fun t => o (a + t)) n = ∑ r, nMoves (fstep (T r) a o) n := by
    rw [nMoves_eq_sum]
    simp only [nMoves_eq_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    unfold fstep
    cases hot : o (a + t) with
    | none => simp
    | some st =>
      obtain ⟨i, s⟩ := st
      have hnc := hfree (a + t) (by omega) (by omega) i s hot
      simp only [IsCross, not_or] at hnc
      have hta : I.twin (conf a i) ≠ none := by
        intro h0; exact hnc.1 (by rw [(pers i (a + t) (by omega) (by omega)).1 h0]; exact h0)
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
      rw [Finset.sum_eq_single (reg (conf a i))]
      · simp [T, hta]
      · intro r _ hr; simp [T, Ne.symm hr]
      · simp
  rw [hsum]
  apply Finset.sum_le_sum
  intro r _
  exact region_moves_le h hsym hreg B hB hab hb hfree r

open Classical in
/-- Counting with cut points: if every stretch free of `P`-steps has at most `Q` moves, the run has at
most `p + (p + 1) Q` moves, `p` the number of `P`-steps. -/
lemma count_by_cuts (o : ℕ → Option (Fin k × Fin m)) (P : ℕ → Prop) (Q : ℕ) :
    ∀ L, (∀ a b, a ≤ b → b ≤ L → (∀ t, a ≤ t → t < b → ¬ P t) →
      nMoves (fun t => o (a + t)) (b - a) ≤ Q) →
    nMoves o L ≤ ((Finset.range L).filter P).card +
      (((Finset.range L).filter P).card + 1) * Q := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro hQ
    by_cases hP : ∃ c, c < L ∧ P c
    · -- the last cut point
      set C := (Finset.range L).filter P with hC
      have hne : C.Nonempty := by
        obtain ⟨c, hc, hpc⟩ := hP; exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 hc, hpc⟩⟩
      set c := C.max' hne with hcdef
      have hcC : c ∈ C := Finset.max'_mem C hne
      have hcL : c < L := Finset.mem_range.1 (Finset.mem_filter.1 hcC).1
      have hafter : ∀ t, c + 1 ≤ t → t < L → ¬ P t := by
        intro t h1 h2 hpt
        have : t ∈ C := Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, hpt⟩
        have := Finset.le_max' C t this; omega
      have ih' := ih c hcL (fun a b hab hb hfr => hQ a b hab (by omega) hfr)
      have hsplit := nMoves_split o c (L - c)
      rw [show c + (L - c) = L by omega] at hsplit
      have hsplit2 := nMoves_split (fun t => o (c + t)) 1 (L - c - 1)
      rw [show 1 + (L - c - 1) = L - c by omega] at hsplit2
      simp only [← Nat.add_assoc] at hsplit2
      have hone : nMoves (fun t => o (c + t)) 1 ≤ 1 := by
        unfold nMoves
        calc _ ≤ (Finset.range 1).card := Finset.card_filter_le _ _
          _ = 1 := by simp
      have hlast := hQ (c + 1) L (by omega) le_rfl hafter
      rw [show L - (c + 1) = L - c - 1 by omega] at hlast
      have hcard : C.card = ((Finset.range c).filter P).card + 1 := by
        have : C = insert c ((Finset.range c).filter P) := by
          ext t
          simp only [hC, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨htL, hpt⟩
            by_cases htc : t = c
            · exact Or.inl htc
            · right
              refine ⟨?_, hpt⟩
              have := Finset.le_max' C t (Finset.mem_filter.2 ⟨Finset.mem_range.2 htL, hpt⟩)
              omega
          · rintro (rfl | ⟨htc, hpt⟩)
            · exact ⟨hcL, (Finset.mem_filter.1 hcC).2⟩
            · exact ⟨by omega, hpt⟩
        rw [this, Finset.card_insert_of_notMem (by simp)]
      rw [hcard, Nat.succ_mul ((Finset.filter P (Finset.range c)).card + 1) Q]
      omega
    · push Not at hP
      have hall := hQ 0 L (by omega) le_rfl (fun t _ h2 => hP t h2)
      simp only [Nat.zero_add, Nat.sub_zero] at hall
      have : ((Finset.range L).filter P).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht; exact hP t (Finset.mem_range.1 ht)
      rw [this]; simpa using hall

/-- **Block reduction**, run-relative form: the region-`r` reachability questions only have to be
answered from configurations that occur in the run. -/
theorem block_bound_run {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hreg : ∀ s s', I.twin s = some s' → reg s = reg s')
    (hsep : Separated I reg) (B : Fin q → ℕ)
    (hB : ∀ r a, a ≤ L → ∀ c' N, RegReach I reg r (conf a) c' N →
      ∃ N', N' ≤ B r ∧ Reach I (conf a) c' N') :
    nMoves o L ≤ m + (m + 1) * ∑ r, B r := by
  classical
  have hcount := count_by_cuts o (fun t => ∃ i s, o t = some (i, s) ∧ IsCross I reg (conf t i) s)
    (∑ r, B r) L (by
      intro a b hab hb hfr
      exact seg_bound h hsym hreg B hB hab hb (fun t h1 h2 i s hot hc => hfr t h1 h2 ⟨i, s, hot, hc⟩))
  have hc := card_cross_le h hown hsym hsep (reg := reg)
  unfold crossSteps at hc
  set p := ((Finset.range L).filter
    (fun t => ∃ i s, o t = some (i, s) ∧ IsCross I reg (conf t i) s)).card with hp
  have hpm : p ≤ m := by convert hc using 2
  have hmul : (p + 1) * ∑ r, B r ≤ (m + 1) * ∑ r, B r := Nat.mul_le_mul_right _ (by omega)
  have hcount' : nMoves o L ≤ p + (p + 1) * ∑ r, B r := by
    have hfe : ((Finset.range L).filter
        (fun t => ∃ i s, o t = some (i, s) ∧ IsCross I reg (conf t i) s)) =
        @Finset.filter ℕ (fun t => ∃ i s, o t = some (i, s) ∧ IsCross I reg (conf t i) s)
          (fun _ => Classical.propDecidable _) (Finset.range L) := by
      ext t; simp only [Finset.mem_filter]
    rw [hp, hfe]; exact hcount
  omega

/-- **Block reduction.**  If every token is a cut vertex between its regions (`hsep`) and every
region-`r` reachability question has an answer with at most `B r` moves, every cheapest run has at
most `m + (m + 1) · ∑ r, B r` moves. -/
theorem block_bound {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hreg : ∀ s s', I.twin s = some s' → reg s = reg s')
    (hsep : Separated I reg) (B : Fin q → ℕ)
    (hB : ∀ r c c' N, RegReach I reg r c c' N → ∃ N', N' ≤ B r ∧ Reach I c c' N') :
    nMoves o L ≤ m + (m + 1) * ∑ r, B r :=
  block_bound_run h hown hsym hreg hsep B (fun r _ _ c' N hR => hB r _ c' N hR)

end MX
