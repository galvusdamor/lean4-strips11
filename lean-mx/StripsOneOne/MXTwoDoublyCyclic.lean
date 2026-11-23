import StripsOneOne.MXTwoChoiceLive
import StripsOneOne.MXTwoNonCycle

/-!
# Two doubly-cyclic tokens among almost-cyclic tokens (HANDOFF.md §47)

`doublyCyclic_bound` (`MXLive.lean`) exempts one arbitrary token `X` from being almost cyclic.  Here
two tokens `X ≠ Y` are exempt: every other token has a live cycle `St z` followed along `nxt z`
(`OnEveryReturn` on it), a set `Bd z` of states entered at most `B` times, and a rank `ρ z` that is
constant on `St z` and strictly increases along the other arcs outside `Bd z`.  Then a cheapest run
has at most `tdcP m k B` moves (**`twoDoublyCyclic_bound`**).  So two doubly-cyclic tokens in one
live system are harmless, and exponential behaviour of MX needs at least three of them.

* **Windows with a frozen token on live states** (`live_window`): if every token other than `W`
  either moves only along `nxt z` inside its live set `St z` (with `OnEveryReturn` on it) or does
  not move in `[a, b)`, the window has at most `dcB k m` moves (`doublyCyclic_bound` on the shifted
  window, the frozen tokens given no live states and all states bounded by `0` entries).
* **Live classes** (`liveCls`): connected components of the graph `liveGraph` on states whose
  edges are the twin pairs of different owners and pairs of live states of one token other than
  `X`, `Y`.  Along an edge, entry counts change by at most one (`nEnt_twin_le` for twin edges,
  `nEnt_cycle_le` with the live `OnEveryReturn` for live edges), so `κ = m` (`liveCls_rig`).  Twin
  pairs inside one token need no edge (`two_choice_live` treats them as sinks), so no
  `owner (twin s) ≠ owner s` is assumed.
* **`twoLive_bound`**: if every token other than `X ≠ Y` moves only along `nxt z` inside its live
  set, a cheapest run has at most `tncP m k` moves: `two_choice_live` with the live classes,
  `hone` from `live_window` (`W = X`, `Y` frozen) and `hpre` from `nMoves_le_of_seg` at the moves
  of `X` and `live_window` (`W = Y`, `X` frozen) on each segment.
* **`twoDoublyCyclic_bound`**: segment the run at the special moves of the tokens other than `X`,
  `Y` (few, by `zSp_le` and `nEnt_le_bd`); each segment, shifted and restricted to the live sets
  (`Inst.restrict`), is a cheapest run to which `twoLive_bound` applies.
-/

namespace MX

variable {k m : ℕ}

/-! ### Windows with a frozen token on live states -/

/-- **Windows with frozen tokens on live states.**  If every token other than `W` either moves only
along `nxt z` inside `St z`, with `OnEveryReturn` on `St z`, or does not move in `[a, b)`, the
window has at most `dcB k m` moves. -/
theorem live_window {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) {W : Fin k}
    {St : Fin k → Set (Fin m)} {nxt : Fin k → Fin m → Fin m} {a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L)
    (hfr : ∀ z, z ≠ W →
      ((∀ s s', I.owner s = z → I.edge s s' → s ∈ St z ∧ s' ∈ St z ∧ s' = nxt z s) ∧
        ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s) ∨
      ∀ t, a ≤ t → t < b → ∀ s, o t ≠ some (z, s)) :
    segMoves o a b ≤ dcB k m := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  have hsh := isShortest_shift h hab hbL
  let Cy : Fin k → Prop := fun z =>
    (∀ s s', I.owner s = z → I.edge s s' → s ∈ St z ∧ s' ∈ St z ∧ s' = nxt z s) ∧
      ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s
  let St' : Fin k → Set (Fin m) := fun z => if Cy z then St z else ∅
  let Bd : Fin k → Finset (Fin m) := fun z => if Cy z then ∅ else Finset.univ
  have hSt'y : ∀ z, Cy z → St' z = St z := fun z hz => ite_eq_left hz
  have hSt'n : ∀ z, ¬ Cy z → St' z = ∅ := fun z hz => ite_eq_right hz
  have hBdy : ∀ z, Cy z → Bd z = ∅ := fun z hz => ite_eq_left hz
  have hBdn : ∀ z, ¬ Cy z → Bd z = Finset.univ := fun z hz => ite_eq_right hz
  have hb := doublyCyclic_bound hI hsh (fun z => hownt a (by omega) z) (hvalt a (by omega)) W St'
    nxt
    (fun z _ s s' hs _ he ho => by
      by_cases hz : Cy z
      · exact (hz.1 s s' ho he).2.2
      · rw [hSt'n z hz] at hs; exact absurd hs (Set.notMem_empty s))
    (fun z _ s hs s' hs' hne => by
      by_cases hz : Cy z
      · rw [hSt'y z hz] at hs hs'
        exact hz.2 s hs s' hs' hne
      · rw [hSt'n z hz] at hs; exact absurd hs (Set.notMem_empty s))
    Bd (fun _ _ => 0) (fun _ _ _ _ _ _ => rfl)
    (fun z _ s s' ho he hs _ hn => by
      by_cases hz : Cy z
      · obtain ⟨h1, h2, -⟩ := hz.1 s s' ho he
        rw [hSt'y z hz] at hn
        exact absurd ⟨h1, h2⟩ hn
      · rw [hBdn z hz] at hs; exact absurd (Finset.mem_univ s) hs)
    (B := 0) (fun z hzW d hd => by
      by_cases hz : Cy z
      · rw [hBdy z hz] at hd; exact absurd hd (Finset.notMem_empty d)
      · rcases hfr z hzW with hc | hfz
        · exact absurd hc hz
        · rw [nEnt_frozen hfz d])
  rw [nMoves_shift o a b hab] at hb
  simp only [mul_zero, zero_add, mul_one] at hb
  exact hb

/-! ### Live classes -/

/-- The live class graph on states: the twin pairs of different owners, and pairs of live states
of one token other than `X`, `Y`. -/
def liveGraph (I : Inst k m) (X Y : Fin k) (St : Fin k → Set (Fin m)) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun s s' =>
    (I.twin s = some s' ∧ I.owner s' ≠ I.owner s) ∨ (I.owner s = I.owner s' ∧ I.owner s ≠ X ∧
      I.owner s ≠ Y ∧ s ∈ St (I.owner s) ∧ s' ∈ St (I.owner s))

/-- The live class of a state: its connected component in `liveGraph`. -/
def liveCls (I : Inst k m) (X Y : Fin k) (St : Fin k → Set (Fin m)) (s : Fin m) :
    (liveGraph I X Y St).ConnectedComponent :=
  (liveGraph I X Y St).connectedComponentMk s

lemma liveCls_twin {I : Inst k m} {X Y : Fin k} {St : Fin k → Set (Fin m)} {s s' : Fin m}
    (htw : I.twin s = some s') (hne : I.owner s' ≠ I.owner s) :
    liveCls I X Y St s = liveCls I X Y St s' := by
  by_cases he : s = s'
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl (Or.inl ⟨htw, hne⟩)⟩))

lemma liveCls_live {I : Inst k m} {X Y z : Fin k} {St : Fin k → Set (Fin m)} (hX : z ≠ X)
    (hY : z ≠ Y) {s s' : Fin m} (hs : s ∈ St z) (hs' : s' ∈ St z) (ho : I.owner s = z)
    (ho' : I.owner s' = z) : liveCls I X Y St s = liveCls I X Y St s' := by
  by_cases he : s = s'
  · rw [he]
  · subst ho
    exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl (Or.inr ⟨ho'.symm, hX, hY, hs, hs'⟩)⟩))

section LiveRigidity

variable {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    {X Y : Fin k} {St : Fin k → Set (Fin m)} {nxt : Fin k → Fin m → Fin m}
    (hfol : ∀ z, z ≠ X → z ≠ Y → I.Follows z (nxt z))
    (hcyc : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
include hI h hown hfol hcyc

/-- **One edge of the live class graph** changes entry counts on a window by at most one. -/
lemma nEnt_adjL {s u : Fin m} (hadj : (liveGraph I X Y St).Adj s u) (a b : ℕ) (hb : b ≤ L) :
    nEnt o (I.owner s) s a b ≤ nEnt o (I.owner u) u a b + 1 := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 hadj with
    ⟨hne, (⟨htw, hno⟩ | ⟨he, hX, hY, hs, hu⟩) | (⟨htw, hno⟩ | ⟨he, hX, hY, hu, hs⟩)⟩
  · exact nEnt_twin_le hI h htw rfl hno a b hb
  · rw [← he]
    exact nEnt_cycle_le h.1 (hfol _ hX hY) (hown · _) (Ne.symm hne)
      (hcyc _ hX hY u hu s hs (Ne.symm hne)) a b hb
  · exact nEnt_twin_le hI h (hI _ _ htw) rfl (Ne.symm hno) a b hb
  · rw [he]
    rw [he] at hX hY hu hs
    exact nEnt_cycle_le h.1 (hfol _ hX hY) (hown · _) (Ne.symm hne)
      (hcyc _ hX hY u hu s hs (Ne.symm hne)) a b hb

/-- Along a walk of the live class graph, entry counts change by at most the length. -/
lemma nEnt_walkL (a b : ℕ) (hb : b ≤ L) {s u : Fin m} (p : (liveGraph I X Y St).Walk s u) :
    nEnt o (I.owner s) s a b ≤ nEnt o (I.owner u) u a b + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := nEnt_adjL hI h hown hfol hcyc hadj a b hb
    omega

/-- **Rigidity inside a live class** with `κ = m`. -/
theorem liveCls_rig : ∀ s s', liveCls I X Y St s = liveCls I X Y St s' → ∀ a b, b ≤ L →
    nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + m := by
  intro s s' hc a b hb
  have hr : (liveGraph I X Y St).Reachable s s' := SimpleGraph.ConnectedComponent.exact hc
  refine hr.elim_path (fun q => ?_)
  have h1 := nEnt_walkL hI h hown hfol hcyc a b hb q.1
  have h2 := q.2.length_lt
  simp only [Fintype.card_fin] at h2
  omega

end LiveRigidity

/-! ### Two choice tokens over live cycles -/

/-- **Two choice tokens over live cycles.**  If every token other than `X ≠ Y` moves only along
`nxt z` inside its live set `St z`, with `OnEveryReturn` on `St z`, and stays in `St z`, a cheapest
run has at most `tncP m k` moves. -/
theorem twoLive_bound {I : Inst k m} (hI : I.SymmTwin)
    {X Y : Fin k} (hXY : X ≠ Y) {St : Fin k → Set (Fin m)} {nxt : Fin k → Fin m → Fin m}
    (hed : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.edge s s' →
      s ∈ St z ∧ s' ∈ St z ∧ s' = nxt z s)
    (hcyc : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    (hSt : ∀ t ≤ L, ∀ z, z ≠ X → z ≠ Y → conf t z ∈ St z) :
    nMoves o L ≤ tncP m k := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  have h' := isShortest_trunc h
  have hown' : ∀ t z, I.owner (conf (min t L) z) = z := fun t z => hownt _ (min_le_right _ _) z
  have hval' : ∀ t z z', z ≠ z' → I.twin (conf (min t L) z) ≠ some (conf (min t L) z') :=
    fun t z z' hzz => hvalt _ (min_le_right _ _) z z' hzz
  have hval0 : Valid I (conf (min 0 L)) := fun z z' hzz => hval' 0 z z' hzz
  have hfol : ∀ z, z ≠ X → z ≠ Y → I.Follows z (nxt z) :=
    fun z hX hY s s' ho he => (hed z hX hY s s' ho he).2.2
  refine two_choice_live hI h' hown' hval' hXY (nxt := nxt)
    (fun z => {s | s ∈ St z ∧ I.owner s = z}) hfol
    (fun z hX hY s hs s' hs' hne => hcyc z hX hY s hs.1 s' hs'.1 hne)
    (fun t z hX hY => ⟨hSt _ (min_le_right _ _) z hX hY, hown' t z⟩)
    (liveCls I X Y St) (κ := m)
    (liveCls_rig hI h' hown' hfol hcyc) (fun s s' htw hne => liveCls_twin htw hne)
    (fun z hX hY s hs s' hs' => liveCls_live hX hY hs.1 hs'.1 hs.2 hs'.2)
    (fun n => (n + 1) * (dcB k m + 1)) (dcB k m) ?_ ?_
  · -- `hpre`: segment at the moves of `X`
    intro n hn
    let S : Fin k → Set (Fin m) := fun z => if z = X then ∅ else Set.univ
    have hSX : S X = ∅ := ite_eq_left rfl
    have hSn : ∀ z, z ≠ X → S z = Set.univ := fun z hz => ite_eq_right hz
    have hseg : ∀ a b, a ≤ b → b ≤ L → spMoves S (fun t => conf (min t L)) o a b = 0 →
        segMoves o a b ≤ dcB k m := by
      intro a b hab hbL h0
      refine live_window hI h' (hown' 0) hval0 (W := Y) (St := St) (nxt := nxt) hab hbL
        (fun z hzY => ?_)
      by_cases hzX : z = X
      · subst hzX
        refine Or.inr (fun t h1 h2 s hot => ?_)
        unfold spMoves at h0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        exact h0 (Finset.mem_Ico.2 ⟨h1, h2⟩) ⟨z, s, hot, Or.inr (by rw [hSX]; exact id)⟩
      · exact Or.inl ⟨hed z hzX hzY, hcyc z hzX hzY⟩
    have hsp : spMoves S (fun t => conf (min t L)) o 0 L ≤ n := by
      refine le_trans (Finset.card_le_card ?_) hn
      intro t ht
      simp only [Special, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢
      obtain ⟨⟨_, htL⟩, i, s, hot, hns⟩ := ht
      by_cases hi : i = X
      · subst hi; exact ⟨htL, s, hot⟩
      · rw [hSn i hi] at hns
        exact absurd hns (by simp)
    calc nMoves o L ≤ (spMoves S (fun t => conf (min t L)) o 0 L + 1) * (dcB k m + 1) :=
          nMoves_le_of_seg hseg
      _ ≤ (n + 1) * (dcB k m + 1) := Nat.mul_le_mul_right _ (by omega)
  · -- `hone`: a window without moves of `Y`
    intro A B hAB hBL hY
    have hw := live_window hI h' (hown' 0) hval0 (W := X) (St := St) (nxt := nxt) hAB hBL
      (fun z hzX => by
        by_cases hzY : z = Y
        · subst hzY; exact Or.inr hY
        · exact Or.inl ⟨hed z hzX hzY, hcyc z hzX hzY⟩)
    refine le_trans (Finset.card_le_card ?_) hw
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    obtain ⟨ht1, s, hs⟩ := ht
    exact ⟨ht1, by rw [hs]; simp⟩

/-! ### Two doubly-cyclic tokens -/

/-- The polynomial bound for two doubly-cyclic tokens. -/
def tdcP (m k B : ℕ) : ℕ :=
  (k * (2 * (m * (m * B + 1)) + 1) + 1) * (tncP m k + 1)

/-- **Two doubly-cyclic tokens among almost-cyclic tokens.**  Every token `z ≠ X, Y` has a live
cycle `St z` (no chords), a set `Bd z` of states entered at most `B` times, and a rank as in
`almostCyclic_bound`.  `X ≠ Y` are arbitrary.  Then a cheapest run has at most `tdcP m k B`
moves. -/
theorem twoDoublyCyclic_bound {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) {X Y : Fin k} (hXY : X ≠ Y)
    (St : Fin k → Set (Fin m)) (nxt : Fin k → Fin m → Fin m)
    (hfol : ∀ z, z ≠ X → z ≠ Y → ∀ s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z →
      s' = nxt z s)
    (hcyc : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (Bd : Fin k → Finset (Fin m)) (ρ : Fin k → Fin m → ℕ)
    (hρc : ∀ z, z ≠ X → z ≠ Y → ∀ s s', s ∈ St z → s' ∈ St z → ρ z s = ρ z s')
    (hρ : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.edge s s' → s ∉ Bd z → s' ∉ Bd z →
      ¬ (s ∈ St z ∧ s' ∈ St z) → ρ z s < ρ z s')
    {B : ℕ} (hB : ∀ z, z ≠ X → z ≠ Y → ∀ d ∈ Bd z, nEnt o z d 0 L ≤ B) :
    nMoves o L ≤ tdcP m k B := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  let S2 : Fin k → Set (Fin m) := fun z => if z = X ∨ z = Y then Set.univ else St z
  have hS2XY : ∀ z, (z = X ∨ z = Y) → S2 z = Set.univ := fun z hz => ite_eq_left hz
  have hS2 : ∀ z, z ≠ X → z ≠ Y → S2 z = St z := fun z hX hY => ite_eq_right (by tauto)
  -- the special moves are few
  have hz : ∀ z, zSp S2 conf o z 0 L ≤ 2 * (m * (m * B + 1)) + 1 := by
    intro z
    have e1 := zSp_le h.1 S2 z
    by_cases hzXY : z = X ∨ z = Y
    · have : (Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ S2 z)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro s _ hs; rw [hS2XY z hzXY] at hs
        exact hs.2 trivial
      rw [this, Finset.sum_empty] at e1
      omega
    push Not at hzXY
    obtain ⟨hzX, hzY⟩ := hzXY
    have e2 : (Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ S2 z)).sum
        (fun s => nEnt o z s 0 L) ≤ m * (m * B + 1) := by
      calc _ ≤ ∑ _s ∈ Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ S2 z), (m * B + 1) := by
            apply Finset.sum_le_sum
            intro s hs
            obtain ⟨_, hsS⟩ := (Finset.mem_filter.1 hs).2
            rw [hS2 z hzX hzY] at hsS
            by_cases hsB : s ∈ Bd z
            · have := hB z hzX hzY s hsB
              have : B ≤ m * B := Nat.le_mul_of_pos_left B (Fin.pos s)
              omega
            · have e := nEnt_le_bd h.1 hown (hρc z hzX hzY) (hρ z hzX hzY) hsS hsB (a := 0)
                (b := L) le_rfl
              have e' : ∑ d ∈ Bd z, nEnt o z d 0 L ≤ ∑ _d ∈ Bd z, B :=
                Finset.sum_le_sum (hB z hzX hzY)
              rw [Finset.sum_const, smul_eq_mul] at e'
              have hc : (Bd z).card ≤ m := by
                calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
                  _ = m := by simp
              have : (Bd z).card * B ≤ m * B := Nat.mul_le_mul_right B hc
              omega
        _ ≤ m * (m * B + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
            apply Nat.mul_le_mul_right
            calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
              _ = m := by simp
    omega
  have hS : spMoves S2 conf o 0 L ≤ k * (2 * (m * (m * B + 1)) + 1) := by
    calc _ ≤ ∑ z, zSp S2 conf o z 0 L := spMoves_le_sum S2
      _ ≤ ∑ _z : Fin k, (2 * (m * (m * B + 1)) + 1) := Finset.sum_le_sum (fun z _ => hz z)
      _ = k * (2 * (m * (m * B + 1)) + 1) := by simp
  -- each segment is two choice tokens over live cycles
  have hseg : ∀ a b, a ≤ b → b ≤ L → spMoves S2 conf o a b = 0 → segMoves o a b ≤ tncP m k := by
    intro a b hab hbL h0
    have hns : ∀ r, a ≤ r → r < b → ¬ Special S2 conf o r := by
      intro r h1 h2 hsp
      unfold spMoves at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_Ico.2 ⟨h1, h2⟩) hsp
    have hinv : ∀ r, a ≤ r → r ≤ b → ∀ z,
        (conf a z ∈ S2 z → conf r z ∈ S2 z) ∧ (conf a z ∉ S2 z → conf r z = conf a z) := by
      intro r h1 h2
      induction r with
      | zero =>
        intro z
        have : a = 0 := by omega
        subst this
        exact ⟨id, fun _ => rfl⟩
      | succ r ih =>
        intro z
        rcases Nat.eq_or_lt_of_le h1 with e | hlt
        · rw [← e]; exact ⟨id, fun _ => rfl⟩
        obtain ⟨i1, i2⟩ := ih (by omega) (by omega) z
        have hst := h.1 r (by omega)
        cases hot : o r with
        | none => rw [hot] at hst; rw [hst]; exact ⟨i1, i2⟩
        | some p =>
          obtain ⟨i, s⟩ := p
          rw [hot] at hst
          have hnot := hns r (by omega) (by omega)
          by_cases hiz : i = z
          · subst hiz
            have hlive : conf r i ∈ S2 i ∧ s ∈ S2 i := by
              by_contra hc
              apply hnot
              refine ⟨i, s, hot, ?_⟩
              by_cases h1 : conf r i ∈ S2 i
              · exact Or.inr (fun h2 => hc ⟨h1, h2⟩)
              · exact Or.inl h1
            have hc1 : conf (r + 1) i = s := by rw [hst.2, Function.update_self]
            refine ⟨fun _ => hc1 ▸ hlive.2, fun hna => ?_⟩
            exact absurd (i2 hna ▸ hlive.1) hna
          · rw [hst.2, Function.update_of_ne (Ne.symm hiz)]; exact ⟨i1, i2⟩
    let St₁ : Fin k → Set (Fin m) := fun z => if conf a z ∈ S2 z then S2 z else {conf a z}
    let nxt₁ : Fin k → Fin m → Fin m :=
      fun z => if conf a z ∈ S2 z then nxt z else fun _ => conf a z
    have hSt₁y : ∀ z, conf a z ∈ S2 z → St₁ z = S2 z := fun z hz => ite_eq_left hz
    have hSt₁n : ∀ z, conf a z ∉ S2 z → St₁ z = {conf a z} := fun z hz => ite_eq_right hz
    have hnxt₁y : ∀ z, conf a z ∈ S2 z → nxt₁ z = nxt z := fun z hz => ite_eq_left hz
    have hnxt₁n : ∀ z, conf a z ∉ S2 z → nxt₁ z = fun _ => conf a z := fun z hz => ite_eq_right hz
    let I₁ := I.restrict St₁
    have hI₁ : I₁.SymmTwin := hI
    have hin : ∀ r ≤ b - a, ∀ z, conf (a + r) z ∈ St₁ z := by
      intro r hr z
      by_cases e : conf a z ∈ S2 z
      · rw [hSt₁y z e]; exact (hinv (a + r) (by omega) (by omega) z).1 e
      · rw [hSt₁n z e]; exact (hinv (a + r) (by omega) (by omega) z).2 e
    have hsh := isShortest_shift h hab hbL
    have hrun₁ : IsRun I₁ (fun r => conf (a + r)) (fun r => o (a + r)) (b - a) :=
      isRun_restrict hsh.1 (fun r hr z => hownt (a + r) (by omega) z) hin
    have hsh₁ : IsShortest I₁ (fun r => conf (a + r)) (fun r => o (a + r)) (b - a) := by
      refine ⟨hrun₁, fun N hN => ?_⟩
      obtain ⟨cf, of, Lf, hrf, h0f, hLf, hNf⟩ := hN
      exact hsh.2 N ⟨cf, of, Lf, isRun_of_restrict hrf, h0f, hLf, hNf⟩
    have hbound := twoLive_bound (I := I₁) hI₁ hXY (St := St₁) (nxt := nxt₁)
      (fun z hzX hzY s s' hs he => by
        obtain ⟨he', hsSt, hs'St⟩ := he
        have hos : I.owner s = z := hs
        rw [hos] at hsSt hs'St
        refine ⟨hsSt, hs'St, ?_⟩
        by_cases e : conf a z ∈ S2 z
        · rw [hSt₁y z e, hS2 z hzX hzY] at hsSt hs'St
          rw [hnxt₁y z e]
          exact hfol z hzX hzY s s' hsSt hs'St he' hos
        · rw [hSt₁n z e] at hs'St
          rw [hnxt₁n z e]
          exact hs'St)
      (fun z hzX hzY s hs s' hs' hne => by
        by_cases e : conf a z ∈ S2 z
        · rw [hSt₁y z e, hS2 z hzX hzY] at hs hs'
          rw [hnxt₁y z e]
          exact hcyc z hzX hzY s hs s' hs' hne
        · rw [hSt₁n z e] at hs hs'
          exact absurd (hs.trans hs'.symm) hne)
      hsh₁ (fun z => hownt a (by omega) z) (hvalt a (by omega)) (fun t ht z _ _ => hin t ht z)
    rw [← nMoves_shift o a b hab]
    exact hbound
  calc nMoves o L ≤ (spMoves S2 conf o 0 L + 1) * (tncP m k + 1) := nMoves_le_of_seg hseg
    _ ≤ tdcP m k B := Nat.mul_le_mul_right _ (by omega)

end MX
