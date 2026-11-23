import StripsOneOne.MXRelayProbe

/-!
# Unused locks and the bowtie reduction (HANDOFF.md §47, R2)

**Dropping locks a run never uses** (the unvisited-state version of `WDelFree.inert'`).
* `dropInst I D`: the instance with the twin pairs `(s, s')` satisfying `D s s'` removed.
  **`WDelFree.drop`**: if for every removed pair `(s, s')` (with `I.twin s = some s'`) the state `s`
  is never entered or the state `s'` is never occupied during the run, the run stays
  walk-deletion-free in `dropInst I D`.  Both conditions are walk invariants (entered states are
  walk entries; occupied states are start states or walk entries, `conf_visited`), so in every
  walk-equivalent run the removed pairs neither block a move (it is a run of `I`) nor cover a
  window (deletion-freeness in `I` transfers).  No symmetry or ownership hypothesis is needed.
* `avoidInst I U`: every twin pair touching a state of `U` removed.  **`WDelFree.avoid`**: if no
  token sits on a state of `U` at any time `t ≤ L`, the run is walk-deletion-free in
  `avoidInst I U`.
* `WDelFree.inert_of_drop` (with `inertInst_eq_drop`): `WDelFree.inert'` for runs is a special
  case of `WDelFree.drop`.

**Splitting at the entries of one token into a set of its states.**
* **`stay_split`**: let `S` be states of `X` and cut the run at the steps where `X` enters or
  leaves `S`.  In each piece either `X` stays outside `S` (drop the locks touching `S`) or inside
  `S` (drop the locks touching the other states of `X`, `restStates`), and the piece is a
  walk-deletion-free run of the smaller instance (`WDelFree.window`, `WDelFree.avoid`).  If `P`
  bounds such runs, the run has at most `(2 N + 1) (P + 1) + P` moves, `N` the number of entries
  of `X` into `S` from outside (`crossIn`; exits are at most `N + 1`).
* **`cv_cross_reduce`**: the case `S = cvStates I A X`, `N = |cvCross I conf o A X L|`.  No
  hypothesis on the token graph.  (The paper's bound "crossings into the other side `≤` crossings
  into `A` `+ m + 2`" is not needed: inside an `A`-stay all other locks of `X` are dropped.)

**The bowtie** (`IsBowtie I X A B n₁ n₂ pos₁ pos₂`: `insert X B` is a ring once the locks of `A`
are removed, `insert X A` is a ring once the locks of `B` are removed, `A`, `B`, `{X}` pairwise
disjoint, `CvCut I A X`; `IsBowtie.cutB`, `IsBowtie.symm`).
* `ringPath_bound`: a ring plus a detached path (injective levels) has walk-deletion-free runs of
  at most `cactusBound k m` moves (`cactus_bound` with the labelling `ringCmp`; path locks are lock
  bridges, `bridge_of_lev`).  `bowtie_side`: dropping (at least) the locks between `X` and `A`
  leaves the ring `insert X B` plus the path `A` (levels `rgLev` along the ring `insert X A` cut
  open at `X`).
* **`bowtie_bound`**: a walk-deletion-free run on a bowtie has at most
  `(2 N + 1) (P + 1) + P` moves, `N = |cvCross I conf o A X L|`, `P = cactusBound k m =
  k (k² (2m² + 4m + 2) (ringBound k m + 1) + ringBound k m) = O(k⁷ m⁶)`.
  **`bowtie_cross_bound`**: if `N' ≥ N`, at most `2 (P + 1) (N' + 1)` moves.  `bowtie_shortest`:
  the same for cheapest runs.
* **`bowtie_unpressed`**: if at a single time no `A`-token points at `X`, the run has at most
  `(4m + 3) (P + 1) + P = O(k⁷ m⁷)` moves (`cv_unpressed_cross`).  **`bowtie_pressed`**: so in a
  longer run `X` is pressed from *both* sides at *every* time (`IsBowtie.symm`).

The bowtie is thereby reduced to bounding the crossings of `X` into one side in the doubly
pressed regime.
-/

namespace MX

variable {k m : ℕ}

/-! ### Dropping locks that a run never uses -/

open Classical in
/-- The instance with the twin pairs `(s, s')` satisfying `D s s'` removed. -/
noncomputable def dropInst (I : Inst k m) (D : Fin m → Fin m → Prop) : Inst k m where
  owner := I.owner
  edge := I.edge
  twin := fun s => (I.twin s).bind (fun s' => if D s s' then none else some s')

lemma dropInst_twin {I : Inst k m} {D : Fin m → Fin m → Prop} {s s' : Fin m} :
    (dropInst I D).twin s = some s' ↔ I.twin s = some s' ∧ ¬ D s s' := by
  show (I.twin s).bind _ = _ ↔ _
  cases h : I.twin s with
  | none => simp
  | some x =>
    simp only [Option.bind_some]
    split_ifs with hx
    · simp only [false_iff, not_and, Option.some.injEq]
      rintro rfl; exact fun h => h hx
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hx⟩
      · rintro ⟨rfl, -⟩; rfl

lemma isRun_drop {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (D : Fin m → Fin m → Prop) : IsRun (dropInst I D) conf o L := by
  intro t ht
  have hs := h t ht
  cases hot : o t with
  | none => rw [hot] at hs; exact hs
  | some st =>
    obtain ⟨i, s⟩ := st
    rw [hot] at hs
    exact ⟨⟨hs.1.1, hs.1.2.1, fun j hj htw => hs.1.2.2 j hj (dropInst_twin.1 htw).1⟩, hs.2⟩

/-- Every state a token occupies in a run is its start state or the target of one of its moves. -/
lemma conf_visited {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) :
    ∀ t, t ≤ L → ∀ j, conf t j = conf 0 j ∨ conf t j ∈ walkOf o L j := by
  intro t
  induction t with
  | zero => intro _ j; left; rfl
  | succ t ih =>
    intro ht j
    have hs := h t (by omega)
    cases hot : o t with
    | none => rw [hot] at hs; rw [hs]; exact ih (by omega) j
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hs
      by_cases hji : j = i
      · subst hji
        right
        rw [hs.2, Function.update_self]
        exact mem_walkOf.2 ⟨t, by omega, hot⟩
      · rw [hs.2, Function.update_of_ne hji]; exact ih (by omega) j

/-- **Dropping unused locks.**  Remove a set `D` of twin pairs such that for each removed pair
`(s, s')` either `s` is never entered or `s'` is never occupied during the run.  Then the run stays
walk-deletion-free in the smaller instance.  Both conditions only depend on the walks (the entered
states are the walk entries, the occupied states the start states and the walk entries), so in a
walk-equivalent run the removed pairs never block a move (the run is a run of `I`) and never cover a
window (deletion-freeness in `I` transfers). -/
theorem WDelFree.drop {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hw : WDelFree I conf o L) (D : Fin m → Fin m → Prop)
    (hD : ∀ s s', I.twin s = some s' → D s s' →
      (∀ t < L, ∀ i, o t ≠ some (i, s)) ∨ (∀ t, t ≤ L → ∀ j, conf t j ≠ s')) :
    WDelFree (dropInst I D) conf o L := by
  intro c o' n h' hweq
  have key : ∀ t, t < n → ∀ i s, o' t = some (i, s) → ∀ x, x ≤ n → ∀ j,
      I.twin s = some (c x j) → (dropInst I D).twin s = some (c x j) := by
    intro t ht i s hot x hx j htw
    refine dropInst_twin.2 ⟨htw, fun hd => ?_⟩
    rcases hD s (c x j) htw hd with hne | hno
    · obtain ⟨t', ht', hot'⟩ :=
        mem_walkOf.1 (by rw [← hweq.2 i]; exact mem_walkOf.2 ⟨t, ht, hot⟩)
      exact hne t' ht' i hot'
    · rcases conf_visited h' x hx j with e | e
      · exact hno 0 (Nat.zero_le _) j (by rw [e, hweq.1])
      · rw [hweq.2 j] at e
        obtain ⟨t', ht', hot'⟩ := mem_walkOf.1 e
        exact hno (t' + 1) ht' j (conf_succ_mover h ht' hot')
  have hrunI : IsRun I c o' n := by
    intro t ht
    have hs := h' t ht
    cases hot : o' t with
    | none => rw [hot] at hs; exact hs
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hs
      exact ⟨⟨hs.1.1, hs.1.2.1, fun j hji htw =>
        hs.1.2.2 j hji (key t ht i s hot t (by omega) j htw)⟩, hs.2⟩
  have hdf := hw c o' n hrunI hweq
  rw [delFree_iff h']
  intro K T₀ R hwin hcov
  apply (delFree_iff hrunI).1 hdf K T₀ R hwin
  intro t ht i s hot hnd z hz hzi h1 h2 htw
  exact hcov t ht i s hot hnd z hz hzi h1 h2 (key t ht i s hot (T₀ z) (by omega) z htw)

/-- The instance with every twin pair that touches a state of `U` removed. -/
noncomputable def avoidInst (I : Inst k m) (U : Finset (Fin m)) : Inst k m :=
  dropInst I (fun s s' => s ∈ U ∨ s' ∈ U)

lemma avoidInst_twin {I : Inst k m} {U : Finset (Fin m)} {s s' : Fin m} :
    (avoidInst I U).twin s = some s' ↔ I.twin s = some s' ∧ s ∉ U ∧ s' ∉ U := by
  unfold avoidInst
  rw [dropInst_twin, not_or]

lemma avoidInst_symm {I : Inst k m} (hI : I.SymmTwin) (U : Finset (Fin m)) :
    (avoidInst I U).SymmTwin := by
  intro a b h
  obtain ⟨h1, h2, h3⟩ := avoidInst_twin.1 h
  exact avoidInst_twin.2 ⟨hI _ _ h1, h3, h2⟩

lemma isRun_avoid {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (U : Finset (Fin m)) : IsRun (avoidInst I U) conf o L :=
  isRun_drop h _

/-- **Unvisited states.**  If no token ever sits on a state of `U` during the run, the run stays
walk-deletion-free when every twin pair touching `U` is removed (`WDelFree.drop`: a state that is
never occupied is never entered). -/
theorem WDelFree.avoid {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hw : WDelFree I conf o L) (U : Finset (Fin m))
    (hU : ∀ t, t ≤ L → ∀ j, conf t j ∉ U) : WDelFree (avoidInst I U) conf o L := by
  refine WDelFree.drop h hw _ (fun s s' _ hd => ?_)
  rcases hd with hs | hs'
  · left
    intro t ht i hot
    exact hU (t + 1) ht i (by rw [conf_succ_mover h ht hot]; exact hs)
  · right
    intro t ht j e
    exact hU t ht j (e ▸ hs')

/-- `inertInst` is a `dropInst`. -/
lemma inertInst_eq_drop (I : Inst k m) (Z : Finset (Fin k)) :
    inertInst I Z = dropInst I (fun s s' => I.owner s ∈ Z ∨ I.owner s' ∈ Z) := by
  have e : ∀ s, (inertInst I Z).twin s =
      (dropInst I (fun s s' => I.owner s ∈ Z ∨ I.owner s' ∈ Z)).twin s := by
    intro s
    apply Option.ext
    intro s'
    show _ = some s' ↔ _ = some s'
    rw [inertInst_twin, dropInst_twin, not_or]
  show Inst.mk _ _ _ = Inst.mk _ _ _
  congr 1
  funext s
  exact e s

/-- `WDelFree.inert'` (for runs) is an instance of `WDelFree.drop`: a twin pair touching an idle
token `z ∈ Z` either has its `z`-end off `z`'s state (never occupied), or its `z`-end is `z`'s
state and the other end is never entered. -/
theorem WDelFree.inert_of_drop {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown0 : ∀ j, I.owner (conf 0 j) = j) (Z : Finset (Fin k)) (hZ : ∀ z ∈ Z, Idle o z L)
    (hZt : ∀ z ∈ Z, ∀ s', I.twin (conf 0 z) = some s' → ∀ t < L, o t ≠ some (I.owner s', s')) :
    WDelFree (inertInst I Z) conf o L := by
  rw [inertInst_eq_drop]
  refine WDelFree.drop h hw _ (fun s s' htw hd => ?_)
  rcases hd with hs | hs'
  · left
    intro t ht i hot
    rw [← owner_mover h ht hot] at hot
    exact hZ _ hs t ht s hot
  · by_cases e : s' = conf 0 (I.owner s')
    · left
      intro t ht i hot
      have hi := owner_mover h ht hot
      subst hi
      exact hZt _ hs' s (by rw [← e]; exact hI _ _ htw) t ht hot
    · right
      intro t ht j hj
      have hjo := run_owner h hown0 t ht j
      rw [hj] at hjo
      subst hjo
      exact e (hj.symm.trans (conf_idle h (hZ _ hs') t ht))

/-! ### Splitting a run at the entries of one token into a set of its states -/

/-- The states of `X` outside `S`. -/
def restStates (I : Inst k m) (X : Fin k) (S : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun s => I.owner s = X ∧ s ∉ S)

lemma mem_restStates {I : Inst k m} {X : Fin k} {S : Finset (Fin m)} {s : Fin m} :
    s ∈ restStates I X S ↔ I.owner s = X ∧ s ∉ S := by
  simp [restStates]

open Classical in
/-- The entries of `X` into `S` from outside `S`. -/
noncomputable def crossIn (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (X : Fin k)
    (S : Finset (Fin m)) (L : ℕ) : Finset ℕ :=
  (entIn o X S 0 L).filter (fun t => conf t X ∉ S)

section Split

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Splitting at the entries into a set of states.**  Let `S` be states of `X`.  Between two
consecutive steps at which `X` enters or leaves `S`, either `X` stays in `S` (so the states of `X`
outside `S` are never occupied) or `X` stays outside `S` (so the states of `S` are never occupied);
by `WDelFree.window` and `WDelFree.avoid` the window is a walk-deletion-free run of the instance
with the corresponding locks removed.  If `P` bounds such runs, the whole run has at most
`(2 N + 1) (P + 1) + P` moves, `N` the number of entries of `X` into `S` from outside (exits are at
most `N + 1`, `rg_fall_card`). -/
theorem stay_split (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (X : Fin k) (S : Finset (Fin m))
    (hS : ∀ s ∈ S, I.owner s = X) (P : ℕ)
    (hout : ∀ (c' : ℕ → Conf k m) (o' : ℕ → Option (Fin k × Fin m)) (L' : ℕ),
      IsRun (avoidInst I S) c' o' L' → WDelFree (avoidInst I S) c' o' L' →
      (∀ t, t ≤ L' → ∀ j, I.owner (c' t j) = j) → (∀ t, t ≤ L' → c' t X ∉ S) →
      nMoves o' L' ≤ P)
    (hin : ∀ (c' : ℕ → Conf k m) (o' : ℕ → Option (Fin k × Fin m)) (L' : ℕ),
      IsRun (avoidInst I (restStates I X S)) c' o' L' →
      WDelFree (avoidInst I (restStates I X S)) c' o' L' →
      (∀ t, t ≤ L' → ∀ j, I.owner (c' t j) = j) → (∀ t, t ≤ L' → c' t X ∈ S) →
      nMoves o' L' ≤ P) :
    nMoves o L ≤ (2 * (crossIn conf o X S L).card + 1) * (P + 1) + P := by
  classical
  have hq : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t < q → ¬ ¬ (conf t X ∈ S ↔ conf (t + 1) X ∈ S)) →
      ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ P := by
    intro p q hpq hqL hne
    have hconst : ∀ i, p + i ≤ q → (conf (p + i) X ∈ S ↔ conf p X ∈ S) := by
      intro i
      induction i with
      | zero => intro _; exact Iff.rfl
      | succ i ih =>
        intro hi
        have e := Classical.not_not.1 (hne (p + i) (by omega) (by omega))
        rw [← Nat.add_assoc]
        exact e.symm.trans (ih (by omega))
    have hW := WDelFree.window h hw hpq hqL
    have hWr := isRun_window h (show p + (q - p) ≤ L by omega)
    have hWown : ∀ t, t ≤ q - p → ∀ j, I.owner (conf (p + t) j) = j :=
      fun t ht j => hown _ (by omega) j
    by_cases hp : conf p X ∈ S
    · have hU : ∀ t, t ≤ q - p → ∀ j, conf (p + t) j ∉ restStates I X S := by
        intro t ht j hj
        obtain ⟨ho, hn⟩ := mem_restStates.1 hj
        have e : j = X := by rw [← hWown t ht j]; exact ho
        subst e
        exact hn ((hconst t (by omega)).2 hp)
      have hb := hin _ _ _ (isRun_avoid hWr _) (WDelFree.avoid hWr hW _ hU) hWown
        (fun t ht => (hconst t (by omega)).2 hp)
      rw [nMoves_window, show p + (q - p) = q by omega] at hb
      exact hb
    · have hU : ∀ t, t ≤ q - p → ∀ j, conf (p + t) j ∉ S := by
        intro t ht j hj
        have e : j = X := by rw [← hWown t ht j]; exact hS _ hj
        subst e
        exact hp ((hconst t (by omega)).1 hj)
      have hb := hout _ _ _ (isRun_avoid hWr _) (WDelFree.avoid hWr hW _ hU) hWown
        (fun t ht => hU t ht X)
      rw [nMoves_window, show p + (q - p) = q by omega] at hb
      exact hb
  have hsplit := rg_count_split (fun t => o t ≠ none)
    (fun t => ¬ (conf t X ∈ S ↔ conf (t + 1) X ∈ S)) P L hq (L - 0) 0 rfl (Nat.zero_le _)
  have hrise : (Finset.range L).filter (fun t => ¬ conf t X ∈ S ∧ conf (t + 1) X ∈ S) ⊆
      crossIn conf o X S L := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htL, h1, h2⟩ := ht
    obtain ⟨s, hot⟩ := rg_moved_of_ne h htL (fun e => h1 (e ▸ h2))
    have hs : conf (t + 1) X = s := conf_succ_mover h htL hot
    unfold crossIn
    rw [Finset.mem_filter, mem_entIn]
    exact ⟨⟨⟨Nat.zero_le _, htL⟩, s, hs ▸ h2, hot⟩, h1⟩
  have hfall := rg_fall_card (fun t => conf t X ∈ S) L
  have hsubE : (Finset.Ico 0 L).filter (fun t => ¬ (conf t X ∈ S ↔ conf (t + 1) X ∈ S)) ⊆
      (Finset.range L).filter (fun t => ¬ conf t X ∈ S ∧ conf (t + 1) X ∈ S) ∪
      (Finset.range L).filter (fun t => conf t X ∈ S ∧ ¬ conf (t + 1) X ∈ S) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Ico] at ht
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    by_cases h1 : conf t X ∈ S
    · right; exact ⟨ht.1.2, h1, fun h2 => ht.2 ⟨fun _ => h2, fun _ => h1⟩⟩
    · left
      refine ⟨ht.1.2, h1, ?_⟩
      by_contra h2
      exact ht.2 ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hev := (Finset.card_le_card hsubE).trans (Finset.card_union_le _ _)
  have hr := Finset.card_le_card hrise
  have hev' : ((Finset.Ico 0 L).filter
      (fun t => ¬ (conf t X ∈ S ↔ conf (t + 1) X ∈ S))).card ≤
      2 * (crossIn conf o X S L).card + 1 := by
    omega
  unfold nMoves
  rw [Finset.range_eq_Ico]
  exact hsplit.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hev') _)

/-- **Splitting at the crossings of a cut vertex.**  The special case `S = cvStates I A X` of
`stay_split`: `N` is the number of crossings `cvCross` of `X` into `A`.  Outside the `S`-stays the
locks between `X` and `A` are removed; inside them all other locks of `X`. -/
theorem cv_cross_reduce (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (A : Finset (Fin k)) (X : Fin k) (P : ℕ)
    (hout : ∀ (c' : ℕ → Conf k m) (o' : ℕ → Option (Fin k × Fin m)) (L' : ℕ),
      IsRun (avoidInst I (cvStates I A X)) c' o' L' →
      WDelFree (avoidInst I (cvStates I A X)) c' o' L' →
      (∀ t, t ≤ L' → ∀ j, I.owner (c' t j) = j) → (∀ t, t ≤ L' → c' t X ∉ cvStates I A X) →
      nMoves o' L' ≤ P)
    (hin : ∀ (c' : ℕ → Conf k m) (o' : ℕ → Option (Fin k × Fin m)) (L' : ℕ),
      IsRun (avoidInst I (restStates I X (cvStates I A X))) c' o' L' →
      WDelFree (avoidInst I (restStates I X (cvStates I A X))) c' o' L' →
      (∀ t, t ≤ L' → ∀ j, I.owner (c' t j) = j) → (∀ t, t ≤ L' → c' t X ∈ cvStates I A X) →
      nMoves o' L' ≤ P) :
    nMoves o L ≤ (2 * (cvCross I conf o A X L).card + 1) * (P + 1) + P := by
  classical
  have hb := stay_split h hw hown X (cvStates I A X) (fun s hs => (mem_cvStates.1 hs).1) P hout hin
  have hsub : crossIn conf o X (cvStates I A X) L ⊆ cvCross I conf o A X L := by
    intro t ht
    unfold crossIn at ht
    unfold cvCross
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, fun ⟨s', htw, hs'⟩ => ht.2 (mem_cvStates.2 ⟨?_, s', htw, hs'⟩)⟩
    exact hown t (by have := (mem_entIn.1 ht.1).1.2; omega) X
  have hc := Finset.card_le_card hsub
  refine hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)
  omega

end Split

/-! ### A ring plus a detached path -/

/-- `IsTokRing` only depends on the twin pairs of different owners; removing pairs keeps it. -/
lemma IsTokRing.mono {I I' : Inst k m} {R : Finset (Fin k)} {n : ℕ} {pos : Fin k → ℕ}
    (hR : IsTokRing I R n pos) (hown : ∀ s, I'.owner s = I.owner s)
    (htw : ∀ s s', I'.twin s = some s' → I.owner s ≠ I.owner s' → I.twin s = some s') :
    IsTokRing I' R n pos := by
  refine ⟨hR.three, hR.lt, hR.inj, hR.surj, fun s s' h hne => ?_⟩
  rw [hown, hown] at hne ⊢
  exact hR.adj s s' (htw s s' h hne) hne

/-- The bound of `cactus_bound`: `k (k² (2m² + 4m + 2) (ringBound k m + 1) + ringBound k m)`. -/
def cactusBound (k m : ℕ) : ℕ :=
  k * (k * k * (2 * (m * m) + 4 * m + 2) * (ringBound k m + 1) + ringBound k m)

/-- A path given by injective levels: every lock of a `Q`-token goes to a `Q`-token one level up
or down.  Then every lock between two `Q`-tokens is a lock bridge (cut at a level). -/
lemma bridge_of_lev {I : Inst k m} {R Q : Finset (Fin k)} (hRQ : Disjoint R Q)
    (lev : Fin k → ℕ) (hlev : ∀ a ∈ Q, ∀ b ∈ Q, lev a = lev b → a = b)
    (hlocks : ∀ s s', I.twin s = some s' → I.owner s ≠ I.owner s' →
      (I.owner s ∈ R ∧ I.owner s' ∈ R) ∨ (I.owner s ∈ Q ∧ I.owner s' ∈ Q ∧
        (lev (I.owner s') = lev (I.owner s) + 1 ∨ lev (I.owner s) = lev (I.owner s') + 1)))
    {a b : Fin k} (ha : a ∈ Q) (hb : b ∈ Q) (hab : lev b = lev a + 1 ∨ lev a = lev b + 1) :
    ∃ A, IsLockBridge I A a b := by
  classical
  have hQ : ∀ s s', I.twin s = some s' → I.owner s ∈ Q → I.owner s ≠ I.owner s' →
      I.owner s' ∈ Q ∧ (lev (I.owner s') = lev (I.owner s) + 1 ∨
        lev (I.owner s) = lev (I.owner s') + 1) := by
    intro s s' htw hs hne
    rcases hlocks s s' htw hne with ⟨h1, -⟩ | ⟨-, h2, h3⟩
    · exact absurd hs (Finset.disjoint_left.1 hRQ h1)
    · exact ⟨h2, h3⟩
  rcases hab with hab | hab
  · refine ⟨Q.filter (fun w => lev w ≤ lev a), Finset.mem_filter.2 ⟨ha, le_rfl⟩,
      fun hc => by have := (Finset.mem_filter.1 hc).2; omega, ?_⟩
    intro s s' htw hs hs'
    rw [Finset.mem_filter] at hs hs'
    have hne : I.owner s ≠ I.owner s' := fun e => hs' (e ▸ hs)
    obtain ⟨h2, h3⟩ := hQ s s' htw hs.1 hne
    have hlt : lev a < lev (I.owner s') := by
      by_contra hc; exact hs' ⟨h2, by omega⟩
    have hs2 := hs.2
    exact ⟨hlev _ hs.1 a ha (by omega), hlev _ h2 b hb (by omega)⟩
  · refine ⟨Q.filter (fun w => lev a ≤ lev w), Finset.mem_filter.2 ⟨ha, le_rfl⟩,
      fun hc => by have := (Finset.mem_filter.1 hc).2; omega, ?_⟩
    intro s s' htw hs hs'
    rw [Finset.mem_filter] at hs hs'
    have hne : I.owner s ≠ I.owner s' := fun e => hs' (e ▸ hs)
    obtain ⟨h2, h3⟩ := hQ s s' htw hs.1 hne
    have hlt : lev (I.owner s') < lev a := by
      by_contra hc; exact hs' ⟨h2, by omega⟩
    have hs2 := hs.2
    exact ⟨hlev _ hs.1 a ha (by omega), hlev _ h2 b hb (by omega)⟩

/-- The component labelling of a ring `R` with all other tokens as singletons. -/
def ringCmp (R : Finset (Fin k)) (z : Fin k) : ℕ := if z ∈ R then 0 else z.val + 1

lemma ringCmp_ring {R : Finset (Fin k)} {w z : Fin k} (hz : z ∈ R) :
    ringCmp R w = ringCmp R z ↔ w ∈ R := by
  unfold ringCmp
  by_cases hw : w ∈ R <;> simp [hw, hz]

lemma ringCmp_single {R : Finset (Fin k)} {w z : Fin k} (hz : z ∉ R)
    (e : ringCmp R w = ringCmp R z) : w = z := by
  unfold ringCmp at e
  by_cases hw : w ∈ R
  · simp [hw, hz] at e
  · simp only [hw, hz, ite_false] at e
    exact Fin.ext (by omega)

section RingPath

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **A ring plus a detached path.**  Let the token twin graph consist of a ring `R` (`IsTokRing`
once the locks outside `R` are removed) and a path `Q` disjoint from it (injective levels changing
by `1` along each lock), with no locks between them.  Then walk-deletion-free runs have at most
`cactusBound k m` moves (`cactus_bound`, with `R` one component and every other token a
component of its own; the path locks are lock bridges by `bridge_of_lev`). -/
theorem ringPath_bound (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {R Q : Finset (Fin k)} {n : ℕ}
    {pos : Fin k → ℕ} (hR : IsTokRing (inertInst I Rᶜ) R n pos) (hRQ : Disjoint R Q)
    (lev : Fin k → ℕ) (hlev : ∀ a ∈ Q, ∀ b ∈ Q, lev a = lev b → a = b)
    (hlocks : ∀ s s', I.twin s = some s' → I.owner s ≠ I.owner s' →
      (I.owner s ∈ R ∧ I.owner s' ∈ R) ∨ (I.owner s ∈ Q ∧ I.owner s' ∈ Q ∧
        (lev (I.owner s') = lev (I.owner s) + 1 ∨ lev (I.owner s) = lev (I.owner s') + 1))) :
    nMoves o L ≤ cactusBound k m := by
  refine cactus_bound hI h hw hown (ringCmp R) ?_ ?_
  · intro s s' htw hne
    have hne' : I.owner s ≠ I.owner s' := fun e => hne (by rw [e])
    rcases hlocks s s' htw hne' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact absurd ((ringCmp_ring h2).2 h1) hne
    · exact bridge_of_lev hRQ lev hlev hlocks h1 h2 h3
  · intro z
    by_cases hz : z ∈ R
    · right
      have e : compOf (ringCmp R) z = R := by
        ext w
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ringCmp_ring hz
      rw [e]
      exact ⟨n, pos, hR⟩
    · left
      intro s s' _ hs hs'
      simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
      rw [ringCmp_single hz hs, ringCmp_single hz hs']

end RingPath

/-! ### The bowtie -/

/-- **A bowtie**: two rings sharing the token `X`.  `insert X B` is a ring once the locks of `A` are
removed, `insert X A` is a ring once the locks of `B` are removed, `A` and `B` are disjoint and do
not contain `X`, and `A` meets the rest only at `X` (`CvCut`; so there are no locks between `A` and
`B`).  Tokens outside `A ∪ B ∪ {X}` have no locks with other tokens. -/
structure IsBowtie (I : Inst k m) (X : Fin k) (A B : Finset (Fin k)) (n₁ n₂ : ℕ)
    (pos₁ pos₂ : Fin k → ℕ) : Prop where
  cut : CvCut I A X
  xB : X ∉ B
  disj : Disjoint A B
  ring₁ : IsTokRing (inertInst I A) (insert X B) n₁ pos₁
  ring₂ : IsTokRing (inertInst I B) (insert X A) n₂ pos₂

section Bowtie

variable {I : Inst k m} {X : Fin k} {A B : Finset (Fin k)} {n₁ n₂ : ℕ} {pos₁ pos₂ : Fin k → ℕ}

/-- `B` meets the rest of a bowtie only at `X` as well. -/
lemma IsBowtie.cutB (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) : CvCut I B X := by
  refine ⟨hB.xB, fun s s' htw hs hs' => ?_⟩
  have hsA : I.owner s ∉ A := Finset.disjoint_right.1 hB.disj hs
  have hs'A : I.owner s' ∉ A := by
    intro h'
    have e := hB.cut.2 s' s (hI _ _ htw) h' hsA
    rw [e] at hs
    exact hB.xB hs
  have hne : I.owner s ≠ I.owner s' := fun e => hs' (e ▸ hs)
  obtain ⟨-, h2, -⟩ := hB.ring₁.adj s s' (inertInst_twin.2 ⟨htw, hsA, hs'A⟩) hne
  rcases Finset.mem_insert.1 h2 with e | e
  · exact e
  · exact absurd e hs'

/-- The bowtie is symmetric in its two sides. -/
lemma IsBowtie.symm (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) :
    IsBowtie I X B A n₂ n₁ pos₂ pos₁ :=
  ⟨hB.cutB hI, hB.cut.1, hB.disj.symm, hB.ring₂, hB.ring₁⟩

/-- **One side of the bowtie cut off.**  If (at least) the locks between `X` and `A` are removed,
the token graph is the ring `insert X B` plus the detached path `A`, so walk-deletion-free runs
have at most `cactusBound k m` moves (`ringPath_bound`, levels along the ring `insert X A` cut open
at `X`). -/
theorem bowtie_side (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂)
    (U : Finset (Fin m)) (hUA : cvStates I A X ⊆ U) {c : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun (avoidInst I U) c o L)
    (hw : WDelFree (avoidInst I U) c o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (c t j) = j) :
    nMoves o L ≤ cactusBound k m := by
  have hXA : X ∈ insert X A := Finset.mem_insert_self X A
  have hAA : ∀ s s', (avoidInst I U).twin s = some s' → I.owner s ∈ A → I.owner s' ∈ A := by
    intro s s' htw hs
    by_contra hs'
    obtain ⟨htw', -, hs'U⟩ := avoidInst_twin.1 htw
    exact hs'U (hUA (mem_cvStates.2 ⟨hB.cut.2 s s' htw' hs hs', s, hI _ _ htw', hs⟩))
  have hnA : ∀ z, z ∈ insert X B → z ∉ A := by
    intro z hz hzA
    rcases Finset.mem_insert.1 hz with e | e
    · subst e; exact hB.cut.1 hzA
    · exact Finset.disjoint_left.1 hB.disj hzA e
  refine ringPath_bound (avoidInst_symm hI U) h hw hown (R := insert X B) (Q := A)
    (hB.ring₁.mono (fun _ => rfl) (fun s s' htw _ => ?_))
    (Finset.disjoint_insert_left.2 ⟨hB.cut.1, hB.disj.symm⟩)
    (fun a => rgLev n₂ (pos₂ X) (pos₂ a)) ?_ ?_
  · obtain ⟨htw', h1, h2⟩ := inertInst_twin.1 htw
    rw [Finset.mem_compl, not_not] at h1 h2
    exact inertInst_twin.2 ⟨(avoidInst_twin.1 htw').1, hnA _ h1, hnA _ h2⟩
  · intro a ha b hb e
    have ha' : a ∈ insert X A := Finset.mem_insert.2 (Or.inr ha)
    have hb' : b ∈ insert X A := Finset.mem_insert.2 (Or.inr hb)
    exact hB.ring₂.inj a ha' b hb' (rgLev_inj (hB.ring₂.lt a ha') (hB.ring₂.lt b hb')
      (hB.ring₂.lt X hXA) e)
  · intro s s' htw hne
    have htw' := (avoidInst_twin.1 htw).1
    by_cases hs : I.owner s ∈ A
    · have hs' := hAA s s' htw hs
      right
      refine ⟨hs, hs', ?_⟩
      obtain ⟨h1, h2, h3⟩ := hB.ring₂.adj s s' (inertInst_twin.2 ⟨htw',
        Finset.disjoint_left.1 hB.disj hs, Finset.disjoint_left.1 hB.disj hs'⟩) hne
      refine rgLev_step (hB.ring₂.lt _ h1) (hB.ring₂.lt _ h2) (hB.ring₂.lt X hXA) ?_ ?_ h3
      · intro e
        exact hB.cut.1 (by rw [← hB.ring₂.inj _ h1 X hXA e]; exact hs)
      · intro e
        exact hB.cut.1 (by rw [← hB.ring₂.inj _ h2 X hXA e]; exact hs')
    · have hs' : I.owner s' ∉ A := fun h' => hs (hAA s' s (avoidInst_symm hI U _ _ htw) h')
      left
      obtain ⟨h1, h2, -⟩ := hB.ring₁.adj s s' (inertInst_twin.2 ⟨htw', hs, hs'⟩) hne
      exact ⟨h1, h2⟩

/-- The states of `X` twinned into `B` are not twinned into `A`. -/
lemma IsBowtie.cvStates_sub (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) :
    cvStates I B X ⊆ restStates I X (cvStates I A X) := by
  intro s hs
  obtain ⟨ho, s', htw, hs'B⟩ := mem_cvStates.1 hs
  refine mem_restStates.2 ⟨ho, fun hA => ?_⟩
  obtain ⟨-, s'', htw', hs''A⟩ := mem_cvStates.1 hA
  rw [htw, Option.some_inj] at htw'
  subst htw'
  exact Finset.disjoint_left.1 hB.disj hs''A hs'B

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Bowtie reduction (HANDOFF R2).**  On a bowtie, a walk-deletion-free run has at most
`(2 N + 1) (P + 1) + P` moves, `N` the number of crossings of `X` into `A` and
`P = cactusBound k m`.  While `X` stays outside its `A`-twinned states the window is a run on the
ring `insert X B` plus the path `A`; while it stays inside, on the ring `insert X A` plus the path
`B` (`cv_cross_reduce`, `bowtie_side`). -/
theorem bowtie_bound (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) :
    nMoves o L ≤ (2 * (cvCross I conf o A X L).card + 1) * (cactusBound k m + 1) +
      cactusBound k m :=
  cv_cross_reduce h hw hown A X (cactusBound k m)
    (fun _ _ _ h' hw' hown' _ => bowtie_side hI hB _ subset_rfl h' hw' hown')
    (fun _ _ _ h' hw' hown' _ => bowtie_side hI (hB.symm hI) _ hB.cvStates_sub h' hw' hown')

/-- **Bowtie reduction, linear form.**  If `X` crosses into `A` at most `N` times, a
walk-deletion-free run on a bowtie has at most `2 (cactusBound k m + 1) (N + 1)` moves
(`cactusBound k m = O(k⁷ m⁶)`). -/
theorem bowtie_cross_bound (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂)
    {N : ℕ} (hN : (cvCross I conf o A X L).card ≤ N) :
    nMoves o L ≤ 2 * (cactusBound k m + 1) * (N + 1) := by
  have hb := bowtie_bound hI h hw hown hB
  have h1 : (2 * (cvCross I conf o A X L).card + 1) * (cactusBound k m + 1) ≤
      (2 * N + 1) * (cactusBound k m + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : ∀ a b : ℕ, (2 * a + 1) * (b + 1) + b + 1 = 2 * (b + 1) * (a + 1) := by
    intro a b
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
      Nat.mul_comm b a]
    omega
  have := h2 N (cactusBound k m)
  omega

/-- **Unpressed bowties are polynomial.**  If at some time `t₀` no `A`-token points at `X`, then `X`
crosses into `A` at most `2 m + 1` times (`cv_unpressed_cross`), so the run has at most
`(4 m + 3) (cactusBound k m + 1) + cactusBound k m` moves. -/
theorem bowtie_unpressed (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂)
    {t₀ : ℕ} (ht₀ : t₀ ≤ L)
    (hfree : ∀ j ∈ A, ∀ y, I.twin (conf t₀ j) = some y → I.owner y ≠ X) :
    nMoves o L ≤ (4 * m + 3) * (cactusBound k m + 1) + cactusBound k m := by
  have hc := cv_unpressed_cross hI h hw hown hB.cut ht₀ (cv_inClosed hB.cut (hown t₀ ht₀) hfree)
  have hS : (cvStates I A X).card ≤ m := by
    have := Finset.card_le_univ (cvStates I A X)
    rwa [Fintype.card_fin] at this
  have hb := bowtie_bound hI h hw hown hB
  have : 2 * (cvCross I conf o A X L).card + 1 ≤ 4 * m + 3 := by omega
  exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _)

/-- **Long bowtie runs are doubly pressed throughout.**  If a walk-deletion-free run on a bowtie
has more than `(4 m + 3) (cactusBound k m + 1) + cactusBound k m` moves, then at every time some
`A`-token and some `B`-token point at `X` (`bowtie_unpressed` for both sides, `IsBowtie.symm`). -/
theorem bowtie_pressed (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂)
    (hlong : (4 * m + 3) * (cactusBound k m + 1) + cactusBound k m < nMoves o L) :
    ∀ t, t ≤ L → (∃ j ∈ A, ∃ y, I.twin (conf t j) = some y ∧ I.owner y = X) ∧
      (∃ j ∈ B, ∃ y, I.twin (conf t j) = some y ∧ I.owner y = X) := by
  intro t ht
  constructor
  · by_contra hno
    push Not at hno
    have := bowtie_unpressed hI h hw hown hB ht hno
    omega
  · by_contra hno
    push Not at hno
    have := bowtie_unpressed hI h hw hown (hB.symm hI) ht hno
    omega

/-- Cheapest runs on a bowtie obey the bound of `bowtie_bound`. -/
theorem bowtie_shortest (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) :
    nMoves o L ≤ (2 * (cvCross I conf o A X L).card + 1) * (cactusBound k m + 1) +
      cactusBound k m :=
  bowtie_bound hI h.1 h.wDelFree hown hB

end Bowtie

end MX
