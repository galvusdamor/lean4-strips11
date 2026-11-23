import StripsOneOne.MXTwoChoiceClasses
import StripsOneOne.MXLive

/-!
# Two non-cycle tokens (HANDOFF.md §47)

Let `X ≠ Y` be arbitrary tokens and every other token a cycle token (`CycleTok`), in any number of
components.  Then a cheapest run has polynomially many moves (`twoNonCycle_bound`, bound
`tncP m k`).  This generalises `oneChoice_bound` from one to two non-cycle tokens, and reduces
exponential behaviour of MX to instances with three or more tokens that are not cycle tokens
(non-cycle or doubly-cyclic).

We instantiate `two_choice_classes`:
* **Classes** (`clsOf`): connected components of the graph `clsGraph` on states whose edges are
  twin pairs and pairs of states of one cycle token.  Twins share a class (`clsOf_twin`), and so do
  all states of a cycle token (`clsOf_cyc`).
* **Rigidity** (`clsOf_rig`, `κ = m`): along an edge, entry counts on a window change by at most
  one (`nEnt_adj`: `nEnt_twin_le` for twin edges, owners differ by `hnoself`; `nEnt_unif` for
  edges of a cycle token); two states of one class are joined by a path with fewer than `m` edges.
* **Windows with a frozen token** (`cyc_window`): if every token other than `W` is a cycle token
  or does not move in a window `[a, b)`, the shifted window is a cheapest run
  (`isShortest_shift`) and `doublyCyclic_bound` applies with `W` arbitrary and the frozen tokens
  given no live states and all states bounded by `0` entries; so the window has at most
  `dcB k m` moves.
* **`hone`**: a window without moves of `Y` has at most `dcB k m` moves of `X` (`cyc_window`,
  `W = X`).
* **`hpre`**: segment the run at the moves of `X` (`nMoves_le_of_seg`); each segment is a window
  without moves of `X` (`cyc_window`, `W = Y`).  So `n` moves of `X` give at most
  `(n + 1)(dcB k m + 1)` moves.

`twoNonCycle_bound'` drops `X ≠ Y` (at most one non-cycle token: `cyc_window` on the whole run).
-/

namespace MX

variable {k m : ℕ}

/-! ### Shifted windows -/

/-- A window of a cheapest run, shifted to start at `0`, is a cheapest run. -/
lemma isShortest_shift {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) {a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L) :
    IsShortest I (fun t => conf (a + t)) (fun t => o (a + t)) (b - a) := by
  refine ⟨fun r hr => ?_, fun N hN => ?_⟩
  · have := h.1 (a + r) (by omega)
    simp only [show a + (r + 1) = a + r + 1 by omega]
    exact this
  · obtain ⟨cf, of, Lf, hrf, h0f, hLf, hNf⟩ := hN
    have hR : Reach I (conf a) (conf b) N := by
      refine ⟨cf, of, Lf, hrf, ?_, ?_, hNf⟩
      · exact h0f
      · rw [hLf]; simp only [show a + (b - a) = b by omega]
    rw [nMoves_shift o a b hab]
    exact segMoves_le_of_reach h hab hbL hR

/-- A token never enters a state it does not own. -/
lemma nEnt_foreign {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {z : Fin k} {d : Fin m} (hd : I.owner d ≠ z) {a b : ℕ} (hb : b ≤ L) :
    nEnt o z d a b = 0 := by
  unfold nEnt entSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hot
  rw [Finset.mem_Ico] at ht
  have hmv := h t (by omega)
  rw [hot] at hmv
  exact hd hmv.1.2.1

/-- A token that does not move in `[a, b)` enters nothing in the shifted window. -/
lemma nEnt_frozen {o : ℕ → Option (Fin k × Fin m)} {z : Fin k} {a b : ℕ}
    (hz : ∀ t, a ≤ t → t < b → ∀ s, o t ≠ some (z, s)) (d : Fin m) :
    nEnt (fun t => o (a + t)) z d 0 (b - a) = 0 := by
  unfold nEnt entSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hot
  rw [Finset.mem_Ico] at ht
  exact hz (a + t) (by omega) (by omega) d hot

/-- The bound of `doublyCyclic_bound` with no entries into bounded states. -/
def dcB (k m : ℕ) : ℕ :=
  (k * (2 * m + 1) + 1) * (m * ((m + 1) * (m * (2 * (k - 1) + 3) + 1)) + 1)

/-- **Windows with frozen tokens.**  If every token other than `W` is a cycle token or does not
move in `[a, b)`, the window has at most `dcB k m` moves: the shifted window is a cheapest run,
and `doublyCyclic_bound` applies with `W` arbitrary, cycle tokens live on their own states, and
frozen tokens without live states and all states bounded by `0` entries. -/
theorem cyc_window {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) {W : Fin k}
    {nxt : Fin k → Fin m → Fin m} {a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L)
    (hfr : ∀ z, z ≠ W → I.CycleTok z (nxt z) ∨ ∀ t, a ≤ t → t < b → ∀ s, o t ≠ some (z, s)) :
    segMoves o a b ≤ dcB k m := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  have hsh := isShortest_shift h hab hbL
  set St : Fin k → Set (Fin m) := fun z =>
    if I.CycleTok z (nxt z) then {s | I.owner s = z} else ∅ with hStdef
  set Bd : Fin k → Finset (Fin m) := fun z =>
    if I.CycleTok z (nxt z) then Finset.univ.filter (fun s => I.owner s ≠ z) else Finset.univ
    with hBddef
  have hb := doublyCyclic_bound hI hsh (fun z => hownt a (by omega) z) (hvalt a (by omega)) W St
    nxt
    (fun z _ s s' hs _ he ho => by
      by_cases hz : I.CycleTok z (nxt z)
      · exact hz.1 s s' ho he
      · simp [hStdef, hz] at hs)
    (fun z _ s hs s' hs' hne => by
      by_cases hz : I.CycleTok z (nxt z)
      · simp only [hStdef, hz, ↓reduceIte] at hs hs'
        exact hz.2 s s' hs hs' hne
      · simp [hStdef, hz] at hs)
    Bd (fun _ _ => 0) (fun _ _ _ _ _ _ => rfl)
    (fun z _ s s' ho _ hs hs' hn => by
      by_cases hz : I.CycleTok z (nxt z)
      · simp only [hBddef, hz, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          not_not] at hs'
        exact absurd ⟨by simp [hStdef, hz, ho], by simp [hStdef, hz, hs']⟩ hn
      · simp [hBddef, hz] at hs)
    (B := 0) (fun z hzW d hd => by
      by_cases hz : I.CycleTok z (nxt z)
      · simp only [hBddef, hz, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        rw [nEnt_foreign hsh.1 hd le_rfl]
      · rcases hfr z hzW with hc | hfz
        · exact absurd hc hz
        · rw [nEnt_frozen hfz d])
  rw [nMoves_shift o a b hab] at hb
  simp only [mul_zero, zero_add, mul_one] at hb
  exact hb

/-! ### Classes -/

/-- The class graph on states: twin pairs, and pairs of states of one cycle token (a token other
than `X`, `Y`). -/
def clsGraph (I : Inst k m) (X Y : Fin k) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun s s' =>
    I.twin s = some s' ∨ (I.owner s = I.owner s' ∧ I.owner s ≠ X ∧ I.owner s ≠ Y)

/-- The class of a state: its connected component in `clsGraph`. -/
def clsOf (I : Inst k m) (X Y : Fin k) (s : Fin m) : (clsGraph I X Y).ConnectedComponent :=
  (clsGraph I X Y).connectedComponentMk s

lemma clsOf_twin {I : Inst k m} {X Y : Fin k} {s s' : Fin m} (htw : I.twin s = some s') :
    clsOf I X Y s = clsOf I X Y s' := by
  by_cases he : s = s'
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl (Or.inl htw)⟩))

lemma clsOf_cyc {I : Inst k m} {X Y z : Fin k} (hX : z ≠ X) (hY : z ≠ Y) {s s' : Fin m}
    (hs : I.owner s = z) (hs' : I.owner s' = z) : clsOf I X Y s = clsOf I X Y s' := by
  by_cases he : s = s'
  · rw [he]
  · refine SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl (Or.inr ⟨hs.trans hs'.symm, ?_, ?_⟩)⟩))
    · rw [hs]; exact hX
    · rw [hs]; exact hY

section Rigidity

variable {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    {X Y : Fin k} {nxt : Fin k → Fin m → Fin m}
    (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z))
include hI hnoself h hown hcyc

/-- **One edge of the class graph** changes entry counts on a window by at most one. -/
lemma nEnt_adj {s u : Fin m} (hadj : (clsGraph I X Y).Adj s u) (a b : ℕ) (hb : b ≤ L) :
    nEnt o (I.owner s) s a b ≤ nEnt o (I.owner u) u a b + 1 := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 hadj with
    ⟨-, (htw | ⟨he, hX, hY⟩) | (htw | ⟨he, hX, hY⟩)⟩
  · exact nEnt_twin_le hI h htw rfl (hnoself s u htw) a b hb
  · rw [← he]
    exact nEnt_unif h.1 hown (hcyc _ hX hY) rfl he.symm a b hb
  · have htw' := hI _ _ htw
    exact nEnt_twin_le hI h htw' rfl (hnoself s u htw') a b hb
  · rw [he]
    rw [he] at hX hY
    exact nEnt_unif h.1 hown (hcyc _ hX hY) rfl he a b hb

/-- Along a walk of the class graph, entry counts change by at most the length. -/
lemma nEnt_walk (a b : ℕ) (hb : b ≤ L) {s u : Fin m} (p : (clsGraph I X Y).Walk s u) :
    nEnt o (I.owner s) s a b ≤ nEnt o (I.owner u) u a b + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := nEnt_adj hI hnoself h hown hcyc hadj a b hb
    omega

/-- **Rigidity inside a class** with `κ = m`: two states of one class are joined by a path with
fewer than `m` edges. -/
theorem clsOf_rig : ∀ s s', clsOf I X Y s = clsOf I X Y s' → ∀ a b, b ≤ L →
    nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + m := by
  intro s s' hc a b hb
  have hr : (clsGraph I X Y).Reachable s s' := SimpleGraph.ConnectedComponent.exact hc
  refine hr.elim_path (fun q => ?_)
  have h1 := nEnt_walk hI hnoself h hown hcyc a b hb q.1
  have h2 := q.2.length_lt
  simp only [Fintype.card_fin] at h2
  omega

end Rigidity

/-! ### Two non-cycle tokens -/

/-- The polynomial bound for two non-cycle tokens. -/
def tncP (m k : ℕ) : ℕ :=
  ((9 * m ^ 4 * (2 * m + 1) ^ 2 * (2 * m + 2) ^ 2 + 1) * (dcB k m + 1) + 1) * (dcB k m + 1)

/-- **Two non-cycle tokens.**  If every token other than `X ≠ Y` is a cycle token, a cheapest run
has at most `tncP m k` moves (`two_choice_classes` with the classes `clsOf`, `κ = m`, and
`cyc_window` for `hone` and `hpre`). -/
theorem twoNonCycle_bound {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
    {X Y : Fin k} (hXY : X ≠ Y) {nxt : Fin k → Fin m → Fin m}
    (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z))
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) :
    nMoves o L ≤ tncP m k := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  have h' := isShortest_trunc h
  set conf' : ℕ → Conf k m := fun t => conf (min t L) with hconf'
  have hown' : ∀ t z, I.owner (conf' t z) = z := fun t z => hownt _ (min_le_right _ _) z
  have hval' : ∀ t z z', z ≠ z' → I.twin (conf' t z) ≠ some (conf' t z') :=
    fun t z z' hzz => hvalt _ (min_le_right _ _) z z' hzz
  have hval0 : Valid I (conf' 0) := fun z z' hzz => hval' 0 z z' hzz
  refine two_choice_classes hI hnoself h' hown' hval' hXY hcyc (clsOf I X Y) (κ := m)
    (clsOf_rig hI hnoself h' hown' hcyc) (fun s s' htw => clsOf_twin htw)
    (fun z hX hY s s' hs hs' => clsOf_cyc hX hY hs hs')
    (fun n => (n + 1) * (dcB k m + 1)) (dcB k m) ?_ ?_
  · -- `hpre`: segment at the moves of `X`
    intro n hn
    set S : Fin k → Set (Fin m) := fun z => if z = X then ∅ else Set.univ with hSdef
    have hseg : ∀ a b, a ≤ b → b ≤ L → spMoves S conf' o a b = 0 → segMoves o a b ≤ dcB k m := by
      intro a b hab hbL h0
      refine cyc_window hI h' (hown' 0) hval0 (W := Y) (nxt := nxt) hab hbL (fun z hzY => ?_)
      by_cases hzX : z = X
      · subst hzX
        refine Or.inr (fun t h1 h2 s hot => ?_)
        unfold spMoves at h0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        exact h0 (Finset.mem_Ico.2 ⟨h1, h2⟩) ⟨z, s, hot, Or.inr (by simp [hSdef])⟩
      · exact Or.inl (hcyc z hzX hzY)
    have hsp : spMoves S conf' o 0 L ≤ n := by
      refine le_trans (Finset.card_le_card ?_) hn
      intro t ht
      simp only [Special, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢
      obtain ⟨⟨_, htL⟩, i, s, hot, hns⟩ := ht
      by_cases hi : i = X
      · subst hi; exact ⟨htL, s, hot⟩
      · simp [hSdef, hi] at hns
    calc nMoves o L ≤ (spMoves S conf' o 0 L + 1) * (dcB k m + 1) := nMoves_le_of_seg hseg
      _ ≤ (n + 1) * (dcB k m + 1) := Nat.mul_le_mul_right _ (by omega)
  · -- `hone`: a window without moves of `Y`
    intro A B hAB hBL hY
    have hw := cyc_window hI h' (hown' 0) hval0 (W := X) (nxt := nxt) hAB hBL (fun z hzX => by
      by_cases hzY : z = Y
      · subst hzY; exact Or.inr hY
      · exact Or.inl (hcyc z hzX hzY))
    refine le_trans (Finset.card_le_card ?_) hw
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    obtain ⟨ht1, s, hs⟩ := ht
    exact ⟨ht1, by rw [hs]; simp⟩

/-- `dcB k m ≤ tncP m k`. -/
lemma dcB_le_tncP : dcB k m ≤ tncP m k := by
  unfold tncP
  set q := 9 * m ^ 4 * (2 * m + 1) ^ 2 * (2 * m + 2) ^ 2
  set d := dcB k m
  have h1 : d + 1 ≤ (q + 1) * (d + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
  have h2 : (q + 1) * (d + 1) + 1 ≤ ((q + 1) * (d + 1) + 1) * (d + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
  omega

/-- **At most two non-cycle tokens.**  `twoNonCycle_bound` without `X ≠ Y`: if `X = Y`, every
token other than `X` is a cycle token, and `cyc_window` bounds the whole run. -/
theorem twoNonCycle_bound' {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
    {X Y : Fin k} {nxt : Fin k → Fin m → Fin m}
    (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z))
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) :
    nMoves o L ≤ tncP m k := by
  by_cases hXY : X = Y
  · subst hXY
    have hw := cyc_window hI h hown hval (W := X) (nxt := nxt) (Nat.zero_le L) le_rfl
      (fun z hz => Or.inl (hcyc z hz hz))
    have e : nMoves o L = segMoves o 0 L := by
      unfold nMoves segMoves; rw [Finset.range_eq_Ico]
    rw [e]
    exact le_trans hw dcB_le_tncP
  · exact twoNonCycle_bound hI hnoself hXY hcyc h hown hval

end MX
