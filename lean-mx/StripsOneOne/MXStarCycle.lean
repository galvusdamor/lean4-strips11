import StripsOneOne.MXSharedGear
import StripsOneOne.MXBridgeTop

/-!
# Mutual stars over cycle-token components are polynomial (HANDOFF.md §43–§45)

Let `X`, `Y` be a star top (`StarTop`: stars with twinned hubs, components labelled by `cmp`, leaves
attached to any number of components), let every other token be a cycle token, and let every
component be connected within distance `δ`.  Then a cheapest run has polynomially many moves
(`starCycle_bound`).  This removes the one-leaf-per-component condition of `bridgeStar_shortest`.

* Outside shared gears the core makes at most 8 moves between equal core positions
  (`StarTop.core_moves_le`, the hybrid principle).
* In a shared gear interval with component `d`, the tokens `S = {X, Y} ∪ D_d` do not interact with
  the rest.  A cheapest run of `I.only S` (only `S` has arcs) between the interval's `S`-ends is
  bounded by `sharedGear_bound`, and splicing it in front of the replayed other components
  (`qMoves_le_of_splice`) shows that the interval's `S`-moves are at most that bound
  (`sharedGear_interval`).
* Loop erasure over core positions (`loop_erase_count`) bounds the core moves by `m²·(P + 9)`.
* Between core moves the components form a cycle-token system, so Theorem E bounds every segment
  (`segMoves_le_of_core`).
-/

namespace MX

variable {k m : ℕ}

/-! ### Instances in which only some tokens move -/

/-- Only tokens satisfying `S` keep their arcs. -/
def Inst.only (I : Inst k m) (S : Fin k → Prop) : Inst k m :=
  { owner := I.owner, twin := I.twin, edge := fun s s' => I.edge s s' ∧ S (I.owner s) }

lemma isRun_of_only {I : Inst k m} {S : Fin k → Prop} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun (I.only S) conf o L) : IsRun I conf o L := by
  intro t ht
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    obtain ⟨⟨he, ho, hb⟩, hn⟩ := this
    exact ⟨⟨he.1, ho, hb⟩, hn⟩

lemma isRun_only {I : Inst k m} {S : Fin k → Prop} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    (hS : ∀ t < L, ∀ i s, o t = some (i, s) → S i) : IsRun (I.only S) conf o L := by
  intro t ht
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; exact this
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at this
    obtain ⟨⟨he, ho, hb⟩, hn⟩ := this
    refine ⟨⟨⟨he, ?_⟩, ho, hb⟩, hn⟩
    show S (I.owner (conf t i))
    rw [hown t (by omega) i]; exact hS t ht i s hot

lemma within_only {I : Inst k m} {S : Fin k → Prop} {St : Fin k → Set (Fin m)} {B : Finset (Fin k)}
    {a z : Fin k} {d : ℕ} (hw : Within I St B a z d) : Within (I.only S) St B a z d := by
  induction hw with
  | base => exact Within.base
  | step _ hz hadj ih => exact Within.step ih hz hadj

/-! ### Moves of a set of tokens -/

/-- Moves of tokens satisfying `Q` at times in `[a, b)`. -/
noncomputable def qMoves (o : ℕ → Option (Fin k × Fin m)) (Q : Fin k → Prop) [DecidablePred Q]
    (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun r => ∃ i s, o r = some (i, s) ∧ Q i)).card

lemma segMoves_eq_qMoves (o : ℕ → Option (Fin k × Fin m)) (Q : Fin k → Prop) [DecidablePred Q]
    (a b : ℕ) : segMoves o a b = qMoves o Q a b + qMoves o (fun z => ¬ Q z) a b := by
  unfold segMoves qMoves
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨i, s⟩, hp⟩ := Option.ne_none_iff_exists'.1 h2
      by_cases hQ : Q i
      · exact Or.inl ⟨h1, i, s, hp, hQ⟩
      · exact Or.inr ⟨h1, i, s, hp, hQ⟩
    · rintro (⟨h1, i, s, hp, _⟩ | ⟨h1, i, s, hp, _⟩) <;> exact ⟨h1, by rw [hp]; simp⟩
  · rw [Finset.disjoint_filter]
    rintro r _ ⟨i, s, h1, h2⟩ ⟨i', s', h1', h2'⟩
    rw [h1] at h1'
    cases (Prod.mk.inj (Option.some_inj.1 h1')).1
    exact h2' h2

lemma nMoves_projStep (o : ℕ → Option (Fin k × Fin m)) (Q : Fin k → Prop) [DecidablePred Q]
    (τ n : ℕ) : nMoves (projStep Q o τ) n = qMoves o Q τ (τ + n) := by
  unfold nMoves qMoves
  apply Finset.card_bij (fun t _ => τ + t)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    obtain ⟨_, hne⟩ := ht
    unfold projStep at hne
    cases hot : o (τ + t) with
    | none => rw [hot] at hne; exact absurd rfl hne
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hne
      by_cases hQ : Q i
      · exact ⟨i, s, rfl, hQ⟩
      · simp only [hQ, ite_false] at hne; exact absurd rfl hne
  · intro t₁ _ t₂ _ e; omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    obtain ⟨⟨h1, h2⟩, i, s, hot, hQ⟩ := hr
    refine ⟨r - τ, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    unfold projStep
    rw [show τ + (r - τ) = r by omega, hot]
    simp [hQ]

/-- **Splicing.**  In a cheapest run, let the moves of the other tokens on `[t, t′)` never enter the
twin of an `S`-token's time-`t′` state.  Then the `S`-moves on `[t, t′)` are at most the length of
any run from `conf t` to the configuration with `S` at its time-`t′` states and the rest at its
time-`t` states. -/
theorem qMoves_le_of_splice {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) (S : Fin k → Prop) [DecidablePred S] {t t' : ℕ}
    (htt : t ≤ t') (ht' : t' ≤ L)
    (hnb : ∀ r, t ≤ r → r < t' → ∀ i s, o r = some (i, s) → ¬ S i → ∀ w, S w →
      I.twin s ≠ some (conf t' w))
    {N : ℕ} (hR : Reach I (conf t) (fun z => if S z then conf t' z else conf t z) N) :
    qMoves o S t t' ≤ N := by
  classical
  set c : Conf k m := fun z => if S z then conf t' z else conf t z with hc
  have hrun := proj_isRun h.1 (fun z => ¬ S z) c (τ := t) (n := t' - t) (by omega)
    (fun r h1 h2 i s hot hQ w hw => by
      have := hnb r h1 (by omega) i s hot hQ w (not_not.1 hw)
      simp only [hc, not_not.1 hw, ite_true]; exact this)
  have h0 : projConf (fun z => ¬ S z) conf c t 0 = c := by
    funext z; simp only [projConf, Nat.add_zero, hc]; split_ifs <;> simp_all
  have h1 : projConf (fun z => ¬ S z) conf c t (t' - t) = conf t' := by
    funext z; simp only [projConf, hc, show t + (t' - t) = t' by omega]; split_ifs <;> simp_all
  have hreach : Reach I c (conf t') (qMoves o (fun z => ¬ S z) t t') := by
    refine ⟨_, _, t' - t, hrun, h0, h1, ?_⟩
    rw [nMoves_projStep, show t + (t' - t) = t' by omega]
  have := segMoves_le_of_reach h htt ht' (reach_trans hR hreach)
  have := segMoves_eq_qMoves o S t t'
  omega

/-! ### Shared gear intervals -/

/-- The tokens of component `d` (other than the core). -/
def Dset (X Y : Fin k) (cmp : Fin k → ℕ) (d : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun z => z ≠ X ∧ z ≠ Y ∧ cmp z = d)

lemma mem_Dset {X Y z : Fin k} {cmp : Fin k → ℕ} {d : ℕ} :
    z ∈ Dset X Y cmp d ↔ z ≠ X ∧ z ≠ Y ∧ cmp z = d := by simp [Dset]

section Gear

variable {I : Inst k m} {X Y : Fin k} {hx hy : Fin m} {cmp : Fin k → ℕ}
  {nxt : Fin k → Fin m → Fin m} (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
  (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z)) {δ : ℕ}
  (hconn : ∀ d, ∀ a ∈ Dset X Y cmp d, ∀ z ∈ Dset X Y cmp d,
    ∃ e ≤ δ, Within I (ownStates I) (Dset X Y cmp d) a z e)
include hB hI hcyc hconn

/-- **A shared gear interval costs at most the shared-gear bound.** -/
theorem sharedGear_interval {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsShortest I conf o L) (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L) {d : ℕ}
    (hg : ∀ r, t ≤ r → r ≤ t' → (conf r X = hx ∨ attached I cmp (conf r X) d) ∧
      (conf r Y = hy ∨ attached I cmp (conf r Y) d)) :
    coreMoves o X Y t t' ≤ 2 * (m * (m * (2 * δ + 2) + 1)) + 2 := by
  classical
  have hM := hB.mutualStars
  have hXY := hB.ne
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  set S : Fin k → Prop := fun z => z = X ∨ z = Y ∨ cmp z = d with hSdef
  set D := Dset X Y cmp d with hDdef
  have hnS : ∀ z, ¬ S z → z ≠ X ∧ z ≠ Y ∧ cmp z ≠ d := fun z hz => by
    simp only [hSdef, not_or] at hz; exact hz
  have hos : ∀ r, r < L → ∀ i s, o r = some (i, s) → I.owner s = i := fun r hr i s hot => by
    have := h.1 r hr; rw [hot] at this; exact this.1.2.1
  have hcX : ∀ r, r < L → ∀ s, o r = some (X, s) → conf (r + 1) X = s := fun r hr s hot => by
    have := h.1 r hr; rw [hot] at this; rw [this.2, Function.update_self]
  have hcY : ∀ r, r < L → ∀ s, o r = some (Y, s) → conf (r + 1) Y = s := fun r hr s hot => by
    have := h.1 r hr; rw [hot] at this; rw [this.2, Function.update_self]
  -- the other tokens never touch the `S`-states, and conversely
  have hnb : ∀ r, t ≤ r → r < t' → ∀ i s, o r = some (i, s) → ¬ S i → ∀ w, S w →
      I.twin s ≠ some (conf t' w) := by
    intro r h1 h2 i s hot hSi w hSw htw
    obtain ⟨hiX, hiY, hid⟩ := hnS i hSi
    have hsi := hos r (by omega) i s hot
    have htw' : I.twin (conf t' w) = some s := hI _ _ htw
    by_cases hwX : w = X
    · rw [hwX] at htw'
      rcases (hg t' htt le_rfl).1 with e | ⟨s'', e1, e2⟩
      · rw [e, hM.htw] at htw'
        cases Option.some_inj.1 htw'
        rw [hM.hyo] at hsi; exact hiY hsi.symm
      · rw [htw'] at e1; cases Option.some_inj.1 e1; rw [hsi] at e2; exact hid e2
    by_cases hwY : w = Y
    · rw [hwY] at htw'
      rcases (hg t' htt le_rfl).2 with e | ⟨s'', e1, e2⟩
      · rw [e, hM.twin_hy hI] at htw'
        cases Option.some_inj.1 htw'
        rw [hM.hxo] at hsi; exact hiX hsi.symm
      · rw [htw'] at e1; cases Option.some_inj.1 e1; rw [hsi] at e2; exact hid e2
    have hwd : cmp w = d := by
      rcases hSw with e | e | e
      · exact absurd e hwX
      · exact absurd e hwY
      · exact e
    have := hB.comp s (conf t' w) htw (by rw [hsi]; exact hiX) (by rw [hsi]; exact hiY)
      (by rw [hownt t' ht' w]; exact hwX) (by rw [hownt t' ht' w]; exact hwY)
    rw [hsi, hownt t' ht' w, hwd] at this; exact hid this
  have hnbS : ∀ r, t ≤ r → r < t' → ∀ i s, o r = some (i, s) → S i → ∀ w, ¬ S w →
      I.twin s ≠ some (conf t w) := by
    intro r h1 h2 i s hot hSi w hSw htw
    obtain ⟨hwX, hwY, hwd⟩ := hnS w hSw
    have hsi := hos r (by omega) i s hot
    have how := hownt t (by omega) w
    by_cases hiX : i = X
    · rw [hiX] at hot hsi
      by_cases hsx : s = hx
      · rw [hsx, hM.htw] at htw
        cases Option.some_inj.1 htw
        rw [hM.hyo] at how; exact hwY how.symm
      · rcases (hg (r + 1) (by omega) (by omega)).1 with e | ⟨s'', e1, e2⟩
        · rw [hcX r (by omega) s hot] at e; exact hsx e
        · rw [hcX r (by omega) s hot, htw] at e1
          cases Option.some_inj.1 e1; rw [how] at e2; exact hwd e2
    by_cases hiY : i = Y
    · rw [hiY] at hot hsi
      by_cases hsy : s = hy
      · rw [hsy, hM.twin_hy hI] at htw
        cases Option.some_inj.1 htw
        rw [hM.hxo] at how; exact hwX how.symm
      · rcases (hg (r + 1) (by omega) (by omega)).2 with e | ⟨s'', e1, e2⟩
        · rw [hcY r (by omega) s hot] at e; exact hsy e
        · rw [hcY r (by omega) s hot, htw] at e1
          cases Option.some_inj.1 e1; rw [how] at e2; exact hwd e2
    have hid : cmp i = d := by
      rcases hSi with e | e | e
      · exact absurd e hiX
      · exact absurd e hiY
      · exact e
    have := hB.comp s (conf t w) htw (by rw [hsi]; exact hiX) (by rw [hsi]; exact hiY)
      (by rw [how]; exact hwX) (by rw [how]; exact hwY)
    rw [hsi, how, hid] at this; exact hwd this.symm
  -- the `S`-moves alone form a run of `I.only S`
  set c' : Conf k m := fun z => if S z then conf t' z else conf t z with hc'
  have hprun := proj_isRun h.1 S (conf t) (τ := t) (n := t' - t) (by omega)
    (fun r h1 h2 i s hot hQ w hw => hnbS r h1 (by omega) i s hot hQ w hw)
  have hprun' : IsRun (I.only S) (projConf S conf (conf t) t) (projStep S o t) (t' - t) := by
    refine isRun_only hprun (fun r hr z => ?_) (fun r _ i s hot => ?_)
    · simp only [projConf]; split_ifs
      · exact hownt _ (by omega) z
      · exact hownt _ (by omega) z
    · unfold projStep at hot
      cases hor : o (t + r) with
      | none => rw [hor] at hot; exact absurd hot (by simp)
      | some p =>
        obtain ⟨i', s'⟩ := p
        simp only [hor] at hot
        by_cases hQ : S i'
        · simp only [hQ, ite_true, Option.some.injEq, Prod.mk.injEq] at hot
          rw [← hot.1]; exact hQ
        · simp [hQ] at hot
  have hex : ∃ N, Reach (I.only S) (conf t) c' N := by
    refine ⟨_, _, _, t' - t, hprun', ?_, ?_, rfl⟩
    · funext z; simp only [projConf, Nat.add_zero]; split_ifs <;> rfl
    · funext z; simp only [projConf, hc', show t + (t' - t) = t' by omega]
  -- a cheapest run of `I.only S` and the shared-gear bound
  obtain ⟨cf, of, Lf, hrf, h0f, hLf, hNf⟩ := Nat.find_spec hex
  have hshort : IsShortest (I.only S) cf of Lf := by
    refine ⟨hrf, fun N hN => ?_⟩
    rw [h0f, hLf] at hN
    rw [hNf]; exact Nat.find_min' hex hN
  have hownf := owner_conf hrf (I := I.only S) (by rw [h0f]; exact hownt t (by omega))
  have hMS : MutualStars (I.only S) X Y hx hy := by
    refine ⟨hXY, hB.hxo, hB.hyo, hB.htw, fun s s' hs => ?_, fun s s' hs => ?_⟩
    · show I.edge s s' ∧ S (I.owner s) ↔ _
      rw [show I.owner s = X from hs]
      exact ⟨fun he => (hB.starX s s' hs).1 he.1, fun he => ⟨(hB.starX s s' hs).2 he, Or.inl rfl⟩⟩
    · show I.edge s s' ∧ S (I.owner s) ↔ _
      rw [show I.owner s = Y from hs]
      exact ⟨fun he => (hB.starY s s' hs).1 he.1,
        fun he => ⟨(hB.starY s s' hs).2 he, Or.inr (Or.inl rfl)⟩⟩
  have hDne : D.Nonempty := by
    by_cases hXh : conf t X = hx
    · have hYh : conf t Y ≠ hy := fun e =>
        hvalt t (by omega) X Y hXY (by rw [hXh, e]; exact hM.htw)
      rcases (hg t le_rfl htt).2 with e | ⟨s'', e1, e2⟩
      · exact absurd e hYh
      · obtain ⟨n1, n2⟩ := hB.leafY _ s'' (hownt t (by omega) Y) hYh e1
        exact ⟨I.owner s'', mem_Dset.2 ⟨n1, n2, e2⟩⟩
    · rcases (hg t le_rfl htt).1 with e | ⟨s'', e1, e2⟩
      · exact absurd e hXh
      · obtain ⟨n1, n2⟩ := hB.leafX _ s'' (hownt t (by omega) X) hXh e1
        exact ⟨I.owner s'', mem_Dset.2 ⟨n1, n2, e2⟩⟩
  have hP := sharedGear_bound (I := I.only S) (D := D) hMS hI
    (fun e => (mem_Dset.1 e).1 rfl) (fun e => (mem_Dset.1 e).2.1 rfl) hDne
    (nxt := nxt)
    (fun z hz => by
      obtain ⟨n1, n2, _⟩ := mem_Dset.1 hz
      exact ⟨fun s s' hs he => (hcyc z n1 n2).1 s s' hs he.1, (hcyc z n1 n2).2⟩)
    (fun a ha z hz => by
      obtain ⟨e, he, hw⟩ := hconn d a ha z hz
      exact ⟨e, he, within_only hw⟩)
    hshort (by rw [h0f]; exact hownt t (by omega)) (by rw [h0f]; exact hvalt t (by omega))
    (fun r hr i s hot => by
      have hst := hrf r hr
      rw [hot] at hst
      have hSi : S (I.owner (cf r i)) := hst.1.1.2
      have hoi : I.owner (cf r i) = i := hownf r (by omega) i
      rw [hoi] at hSi
      rcases hSi with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · by_cases hiX : i = X
        · exact Or.inl hiX
        by_cases hiY : i = Y
        · exact Or.inr (Or.inl hiY)
        exact Or.inr (Or.inr (mem_Dset.2 ⟨hiX, hiY, e⟩)))
  have hreach : Reach I (conf t) c' (Nat.find hex) := by
    refine ⟨cf, of, Lf, isRun_of_only hrf, h0f, hLf, hNf⟩
  have hq := qMoves_le_of_splice h S htt ht' hnb hreach
  have hcore : coreMoves o X Y t t' ≤ qMoves o S t t' := by
    unfold coreMoves qMoves
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter] at hr ⊢
    obtain ⟨h1, s, hs | hs⟩ := hr
    · exact ⟨h1, X, s, hs, Or.inl rfl⟩
    · exact ⟨h1, Y, s, hs, Or.inr (Or.inl rfl)⟩
  rw [hNf] at hP
  omega

/-- **Between equal core positions the core makes at most `8 + P` moves.** -/
theorem core_loop_le {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsShortest I conf o L) (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L) (hX' : conf t' X = conf t X)
    (hY' : conf t' Y = conf t Y) :
    coreMoves o X Y t t' ≤ 8 + (2 * (m * (m * (2 * δ + 2) + 1)) + 2) := by
  by_cases hsg : SharedGear I cmp conf X Y hx hy t t'
  · obtain ⟨d, hd⟩ := hsg
    have := sharedGear_interval hB hI hcyc hconn h hown hval htt ht' hd
    omega
  · have := hB.core_moves_le hI h hown hval htt ht' hX' hY' hsg
    omega

end Gear

/-! ### Loop erasure and segments -/

/-- **Loop erasure for an additive cost.**  If the cost of every step is at most `1` and the cost
between two times with the same value of `u` is at most `B`, the total cost is at most
`(number of values) · (B + 1)`. -/
theorem loop_erase_count {α : Type*} [DecidableEq α] (u : ℕ → α) (c : ℕ → ℕ → ℕ) (L B : ℕ)
    (hadd : ∀ a b d, a ≤ b → b ≤ d → c a d = c a b + c b d)
    (hone : ∀ a, c a (a + 1) ≤ 1)
    (hloop : ∀ a b, a ≤ b → b ≤ L → u a = u b → c a b ≤ B) :
    ∀ n a, a ≤ L → ((Finset.Icc a L).image u).card ≤ n → c a L ≤ n * (B + 1) := by
  intro n
  induction n with
  | zero =>
    intro a ha hcard
    exfalso
    have hmem : u a ∈ (Finset.Icc a L).image u :=
      Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨le_rfl, ha⟩, rfl⟩
    have := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  | succ n ih =>
    intro a ha hcard
    set b := Nat.findGreatest (fun t => u t = u a) L with hbdef
    have hb : u b = u a := Nat.findGreatest_spec (P := fun t => u t = u a) ha rfl
    have hbL : b ≤ L := Nat.findGreatest_le L
    have hab : a ≤ b := Nat.le_findGreatest ha rfl
    have hgt : ∀ t, b < t → t ≤ L → u t ≠ u a := fun t h1 h2 =>
      Nat.findGreatest_is_greatest (P := fun t => u t = u a) h1 h2
    have e1 := hloop a b hab hbL hb.symm
    have e3 := hadd a b L hab hbL
    rcases Nat.lt_or_ge b L with hlt | hge
    · have hmem : u a ∈ (Finset.Icc a L).image u :=
        Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨le_rfl, ha⟩, rfl⟩
      have hsub : (Finset.Icc (b + 1) L).image u ⊆ ((Finset.Icc a L).image u).erase (u a) := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_Icc] at ht
        exact Finset.mem_erase.2 ⟨hgt t (by omega) ht.2,
          Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨by omega, ht.2⟩, rfl⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at hc
      have e2 := ih (b + 1) (by omega) (by omega)
      have e4 := hadd b (b + 1) L (by omega) (by omega)
      have e5 := hone b
      nlinarith
    · have hbe : b = L := le_antisymm hbL hge
      have e0 : c L L = 0 := by have := hadd L L L le_rfl le_rfl; omega
      rw [hbe, e0] at e3
      rw [hbe] at e1
      nlinarith

section Seg

variable {o : ℕ → Option (Fin k × Fin m)} {X Y : Fin k}

lemma coreMoves_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    coreMoves o X Y a b + coreMoves o X Y b c = coreMoves o X Y a c := by
  unfold coreMoves
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
    (Finset.Ico_disjoint_Ico_consecutive a b c)), ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

lemma coreMoves_one (a : ℕ) : coreMoves o X Y a (a + 1) ≤ 1 := by
  unfold coreMoves
  calc _ ≤ (Finset.Ico a (a + 1)).card := Finset.card_filter_le _ _
    _ = 1 := by simp

lemma segMoves_one (a : ℕ) : segMoves o a (a + 1) ≤ 1 := by
  unfold segMoves
  calc _ ≤ (Finset.Ico a (a + 1)).card := Finset.card_filter_le _ _
    _ = 1 := by simp

/-- **Segments between core moves.**  If every core-free segment costs at most `E`, the moves on
`[a, L)` are at most `(coreMoves + 1)·(E + 1)`. -/
theorem segMoves_le_of_core {L E : ℕ}
    (hseg : ∀ a b, a ≤ b → b ≤ L → coreMoves o X Y a b = 0 → segMoves o a b ≤ E) :
    ∀ n a, a ≤ L → coreMoves o X Y a L ≤ n → segMoves o a L ≤ (n + 1) * (E + 1) := by
  classical
  intro n
  induction n with
  | zero =>
    intro a ha hc
    have := hseg a L ha le_rfl (by omega)
    nlinarith
  | succ n ih =>
    intro a ha hc
    by_cases h0 : coreMoves o X Y a L = 0
    · have := hseg a L ha le_rfl h0; nlinarith
    · set F := (Finset.Ico a L).filter (fun r => ∃ s, o r = some (X, s) ∨ o r = some (Y, s))
      have hne : F.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro e; apply h0; show F.card = 0; rw [e]; rfl
      obtain ⟨r, hrF, hrmin⟩ : ∃ r ∈ F, ∀ u ∈ F, r ≤ u :=
        ⟨F.min' hne, F.min'_mem hne, fun u hu => F.min'_le u hu⟩
      obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hrF
      rw [Finset.mem_Ico] at hr1
      have hbefore : coreMoves o X Y a r = 0 := by
        unfold coreMoves
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu hP
        rw [Finset.mem_Ico] at hu
        have := hrmin u (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hu.1, by omega⟩, hP⟩)
        omega
      have hat : coreMoves o X Y r (r + 1) = 1 := by
        have := coreMoves_one (o := o) (X := X) (Y := Y) r
        have hpos : 0 < coreMoves o X Y r (r + 1) := by
          unfold coreMoves
          exact Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, hr2⟩⟩
        omega
      have s1 := coreMoves_split (o := o) (X := X) (Y := Y) hr1.1 (show r ≤ r + 1 by omega)
      have s2 := coreMoves_split (o := o) (X := X) (Y := Y) (show a ≤ r + 1 by omega)
        (show r + 1 ≤ L by omega)
      have e1 := hseg a r hr1.1 (by omega) hbefore
      have e2 := segMoves_one (o := o) r
      have e3 := ih (r + 1) (by omega) (by omega)
      have g1 := segMoves_split (o := o) hr1.1 (show r ≤ r + 1 by omega)
      have g2 := segMoves_split (o := o) (show a ≤ r + 1 by omega) (show r + 1 ≤ L by omega)
      nlinarith

end Seg

/-! ### The theorem -/

section Main

variable {I : Inst k m} {X Y : Fin k} {hx hy : Fin m} {cmp : Fin k → ℕ}
  {nxt : Fin k → Fin m → Fin m}

/-- A core-free segment of a cheapest run over cycle tokens costs at most `m(2k − 1)` moves
(Theorem E on live states). -/
theorem seg_le_of_core_free (hI : I.SymmTwin) (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z))
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsShortest I conf o L) (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    {a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L) (h0 : coreMoves o X Y a b = 0) :
    segMoves o a b ≤ m * (2 * k - 1) := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  have hnone : ∀ r, a ≤ r → r < b → ∀ s, o r ≠ some (X, s) ∧ o r ≠ some (Y, s) := by
    intro r h1 h2 s
    unfold coreMoves at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have := h0 (Finset.mem_Ico.2 ⟨h1, h2⟩)
    push Not at this
    exact this s
  have hstay : ∀ r, a ≤ r → r ≤ b → conf r X = conf a X ∧ conf r Y = conf a Y := by
    intro r h1 h2
    induction r with
    | zero => have : a = 0 := by omega
              subst this; exact ⟨rfl, rfl⟩
    | succ r ih =>
      rcases Nat.eq_or_lt_of_le h1 with e | hlt
      · rw [← e]; exact ⟨rfl, rfl⟩
      obtain ⟨i1, i2⟩ := ih (by omega) (by omega)
      have hst := h.1 r (by omega)
      cases hot : o r with
      | none => rw [hot] at hst; rw [hst]; exact ⟨i1, i2⟩
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot] at hst
        have hiX : i ≠ X := fun e => (hnone r (by omega) (by omega) s).1 (by rw [hot, e])
        have hiY : i ≠ Y := fun e => (hnone r (by omega) (by omega) s).2 (by rw [hot, e])
        rw [hst.2, Function.update_of_ne (Ne.symm hiX), Function.update_of_ne (Ne.symm hiY)]
        exact ⟨i1, i2⟩
  let St : Fin k → Set (Fin m) := fun z =>
    if z = X then {conf a X} else if z = Y then {conf a Y} else ownStates I z
  let nx : Fin k → Fin m → Fin m := fun z =>
    if z = X then (fun _ => conf a X) else if z = Y then (fun _ => conf a Y) else nxt z
  obtain ⟨N, hN, hr⟩ := segment_bound hI h.1 hownt hvalt St nx
    (fun z s hs => by
      simp only [St] at hs
      split_ifs at hs with e1 e2
      · rw [hs, e1]; exact hownt a (by omega) X
      · rw [hs, e2]; exact hownt a (by omega) Y
      · exact hs)
    (fun z s s' hs hs' he hos => by
      simp only [St] at hs hs'
      simp only [nx]
      split_ifs at hs hs' ⊢ with e1 e2
      · exact hs'
      · exact hs'
      · exact (hcyc z e1 e2).1 s s' hos he)
    (fun z s hs s' hs' hne => by
      simp only [St] at hs hs'
      simp only [nx]
      split_ifs at hs hs' ⊢ with e1 e2
      · exact absurd (hs.trans hs'.symm) hne
      · exact absurd (hs.trans hs'.symm) hne
      · exact (hcyc z e1 e2).2 s s' hs hs' hne)
    hab hbL
    (fun r h1 h2 z => by
      simp only [St]
      split_ifs with e1 e2
      · rw [e1]; exact (hstay r h1 h2).1
      · rw [e2]; exact (hstay r h1 h2).2
      · exact hownt r (by omega) z)
  exact le_trans (segMoves_le_of_reach h hab hbL hr) hN

/-- **Mutual stars over cycle-token components are polynomial.**  For a star top whose other tokens
are cycle tokens and whose components are connected within distance `δ`, a cheapest run has at most
`(m²·(P + 9) + 1)·(m(2k − 1) + 1)` moves, where `P = 2·m(m(2δ + 2) + 1) + 2`. -/
theorem starCycle_bound (hB : StarTop I X Y hx hy cmp) (hI : I.SymmTwin)
    (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z)) {δ : ℕ}
    (hconn : ∀ d, ∀ a ∈ Dset X Y cmp d, ∀ z ∈ Dset X Y cmp d,
      ∃ e ≤ δ, Within I (ownStates I) (Dset X Y cmp d) a z e)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) :
    nMoves o L ≤ (m * m * ((8 + (2 * (m * (m * (2 * δ + 2) + 1)) + 2)) + 1) + 1) *
      (m * (2 * k - 1) + 1) := by
  classical
  set B := 8 + (2 * (m * (m * (2 * δ + 2) + 1)) + 2)
  have hcore := loop_erase_count (fun t => (conf t X, conf t Y)) (coreMoves o X Y) L B
    (fun a b d hab hbd => (coreMoves_split hab hbd).symm) coreMoves_one
    (fun a b hab hbL he => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      exact core_loop_le hB hI hcyc hconn h hown hval hab hbL e1.symm e2.symm)
    (m * m) 0 (Nat.zero_le L) (by
      calc _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_le_univ _
        _ = m * m := by simp)
  have hseg := segMoves_le_of_core (o := o) (X := X) (Y := Y) (L := L) (E := m * (2 * k - 1))
    (fun a b hab hbL h0 => seg_le_of_core_free hI hcyc h hown hval hab hbL h0)
    (m * m * (B + 1)) 0 (Nat.zero_le L) hcore
  have e : nMoves o L = segMoves o 0 L := by
    unfold nMoves segMoves; rw [Finset.range_eq_Ico]
  rw [e]
  exact hseg

end Main

end MX
