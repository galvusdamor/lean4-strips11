import StripsOneOne.MXAdditiveProbe

/-!
# Slide probe: holes as channel messages, persistence, and the determinism engine (§47, HD)

Hardness side of the §47 research round.  In the quiet regime every twin pair is a *position*
shared by two tokens; a move of `z` enters a free position (the *hole*) and frees the position
it held.  Under the return property (`RetProp`, which cheapest runs have) a position vacated by
one owner is next entered by the *other* owner: every hole carries a heading, and a move is
"receive on the channel you enter, send on the channel you held".

**Formal results.**
* `nMoves_succ`, `nMoves_mono`, `exists_nMoves_eq`: bookkeeping for move counts.
* `back_move_false` (**hole heading**): in a `RetProp` run a token never re-enters a state `s`
  it occupied at time `a` unless some move in between entered the twin of `s`.  So the hole
  left by `z` is consumed by the other owner, from that owner's *current* state.
* `canMove_persist`, **`ret_persist`** (**cross-token persistence**): a legal move of `i` into
  `s` stays legal across a move of another token, unless that move enters the twin of `s`; under
  `RetProp` this cannot happen when the position of `s` was last vacated by the twin's owner.
  Hence in cheapest runs moves of different tokens never disable each other: the only conflicts
  are *intra-token* choices (several holes heading one token).
* **`enable_new`** (**handoff locality**): after a move of `j`, a newly legal move is a move of
  `j` or a move into the twin of the state `j` left.  The control of a sequential hole system
  continues with the moved hole or is handed to a hole heading the token that just moved; other
  tokens' states can stop the control but never redirect it.
* `occ_le_succ`, `occ_succ_le` (**weight one**): the number of tokens on any set of states
  changes by at most one per step.  A region gains or loses at most one hole per move, so an
  NCL blue edge (weight 2) needs two strands that must flip coherently, i.e. fan-out.
* The **determinism engine.**  A reference move sequence `ref` from `c₀` with configurations
  `refConf c₀ ref j`.  `LocalDet I c₀ ref j`: every legal move at `refConf j` other than `ref j`
  is a *back-move* (the mover sat on the target at some step `j' ≤ j` and no reference move in
  `[j', j)` entered a twin of the target).
  * **`det_prefix`**: every `RetProp` run from `c₀` follows the reference: while it has made
    `n ≤ T` moves, its configuration is `refConf n` and its moves are `ref 0, …, ref (n-1)`.
  * **`det_lower`**: a cheapest run from `c₀` to `refConf T` (first occurrence) has `≥ T` moves.
  * **`det_exact`**: if moreover the reference moves are legal, it has exactly `T` moves.
  So an exponential lower bound for MX is the same as a *zero-player deterministic* hole system
  with an exponentially long transient: no counting argument is needed, only the local
  check `LocalDet` along the trajectory.

**Paper analysis (see `ro/sec47/paths.md`, HD entries).**  Router picture: a token `u` with
current state (pointer) `g` processes a hole heading it on position `f` only along an arc
`g → f` of `D_u`; the hole leaves on `g` and `u` now points at `f` ("exit = previous entry").
* *Strands*: the static transversal-matroid obstruction to AND disappears if the blue edge is
  two weight-one strands (`{b₁,b₂}` vs `{r₁,r₂}` equicardinal); the gadget is then two OR
  vertices and is an AND exactly when the strands flip coherently — fan-out of one signal, which
  `occ_le_succ` forbids statically and `coupling` (MXHardnessProbe) forbids by holding.
* *Retracing*: a single hole follows the pointers and reverses them; a region visited by the
  control without an internal handoff is restored except for the flipped functional-graph
  cycle.  A handoff can only enable a hole heading the router that just moved (`ret_persist`:
  nothing else changes enabledness), which is why toggle-with-carry bit gadgets built from
  2-cycles fail on the carry visit (the callee's return retraces the call path).
* *Gear / Fibonacci chains*: exact alternation accounting (`back_move_false`) shows that the
  flower's `+1` (start in a lobe) costs the lossless transfer on that lobe;
  `f_{i+1} ≥ f_i + f_{i-1} − 1` keeps the fixed point `f ≡ 1`.  Counting never forces a seed,
  so a lower bound must come from ordering, i.e. from `LocalDet`.
* *Reading bits*: by `enable_new` a remote router's state can only *stop* the control (filter
  blocks it), never redirect it; a bit must be read through the pointer of the router being
  passed (routing), and changed either by an excursion around a functional-graph cycle (cycle
  routers cannot side-branch) or by a handoff (push) at that router.
* *Double call (Hanoi step)*: on the first return from a callee, a handoff at the turnaround
  router sends the new control back into the callee — a second call — at the price of a
  *residue* (the old control parked on the caller-side wire).  With one router per level the
  levels form a path with parallel locks, which `forest_bound` / `lockBridge_bound`
  (MXInterleaveProbe) make polynomial; the residue must be routed through cycles (ladders or
  higher cyclomatic number; UB-2 kills `β = 2`).  This is the open design problem; a solution
  would be certified by `det_exact`.

No exponential family is known; nothing here contradicts the polynomial conjecture.
-/

namespace MX
namespace SlideProbe

variable {k m : ℕ}

/-! ### Move counts -/

lemma nMoves_succ (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) :
    nMoves o (t + 1) = nMoves o t + (if o t = none then 0 else 1) := by
  classical
  unfold nMoves
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : o t = none
  · simp [h]
  · have hn : t ∉ (Finset.range t).filter (fun t => o t ≠ none) := by simp
    simp only [h, ne_eq, not_false_eq_true, ite_true, ite_false]
    rw [Finset.card_insert_of_notMem hn]

lemma nMoves_mono (o : ℕ → Option (Fin k × Fin m)) {a b : ℕ} (hab : a ≤ b) :
    nMoves o a ≤ nMoves o b := by
  classical
  unfold nMoves
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
  exact ⟨by omega, ht.2⟩

lemma nMoves_lt_of_move (o : ℕ → Option (Fin k × Fin m)) {t t' : ℕ} (htt : t' < t)
    (hmv : o t' ≠ none) : nMoves o t' < nMoves o t := by
  have h1 := nMoves_succ o t'
  simp only [hmv, ite_false] at h1
  have h2 := nMoves_mono o (show t' + 1 ≤ t by omega)
  omega

/-- Every count up to `nMoves o t` is attained at some earlier time. -/
lemma exists_nMoves_eq (o : ℕ → Option (Fin k × Fin m)) :
    ∀ t j, j ≤ nMoves o t → ∃ τ ≤ t, nMoves o τ = j := by
  intro t
  induction t with
  | zero =>
    intro j hj
    refine ⟨0, le_rfl, ?_⟩
    have : nMoves o 0 = 0 := by simp [nMoves]
    omega
  | succ t ih =>
    intro j hj
    by_cases hjt : j ≤ nMoves o t
    · obtain ⟨τ, hτ, e⟩ := ih j hjt
      exact ⟨τ, by omega, e⟩
    · have h1 := nMoves_succ o t
      split_ifs at h1 <;> refine ⟨t + 1, le_rfl, by omega⟩

/-! ### Hole heading and persistence -/

section Heading

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Hole heading.**  In a `RetProp` run, a token that sat on `s` at time `a` does not enter `s`
at a time `t ≥ a` unless some move in `[a, t)` entered a state whose twin is `s` (necessarily a
move of the other owner).  The hole a token leaves behind is consumed by the other owner. -/
theorem back_move_false (h : IsRun I conf o L) (hret : RetProp I conf o L) {i : Fin k}
    {s : Fin m} {a t : ℕ} (hat : a ≤ t) (htL : t < L) (ha : conf a i = s)
    (hmv : o t = some (i, s))
    (hno : ∀ t', a ≤ t' → t' < t → ∀ j x, o t' = some (j, x) → I.twin x ≠ some s) : False := by
  have hstep := h t htL
  rw [hmv] at hstep
  have hb : conf (t + 1) i = conf a i := by rw [hstep.2, Function.update_self, ha]
  obtain ⟨t', h1, h2, j, x, hot, hji, htw⟩ :=
    hret i a (t + 1) (by omega) hb t hat (by omega) s hmv
  rcases Nat.lt_or_ge t' t with hlt | hge
  · exact hno t' h1 hlt j x hot (by rw [htw, ha])
  · have : t' = t := by omega
    subst this
    rw [hmv] at hot
    exact hji (Prod.mk.inj (Option.some.inj hot)).1.symm

/-- A legal move of `i` stays legal across a move of another token that does not enter the
twin of its target. -/
theorem canMove_persist (h : IsRun I conf o L) {t : ℕ} (htL : t < L) {i j : Fin k} {s x : Fin m}
    (hcan : I.CanMove (conf t) i s) (hot : o t = some (j, x)) (hji : j ≠ i)
    (hx : I.twin s ≠ some x) : I.CanMove (conf (t + 1)) i s := by
  have hstep := h t htL
  rw [hot] at hstep
  obtain ⟨-, hc⟩ := hstep
  refine ⟨?_, hcan.2.1, ?_⟩
  · rw [hc, Function.update_of_ne (Ne.symm hji)]; exact hcan.1
  · intro j' hj'
    rw [hc]
    by_cases hjj : j' = j
    · subst hjj; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne hjj]; exact hcan.2.2 j' hj'

/-- **Cross-token persistence under `RetProp`.**  Let `i` be able to move into `s` at time `t`,
where the twin `x` of `s` was last left by its owner `u` (it sat on `x` at time `a ≤ t` and no
move in `[a, t)` entered `s` or `x`).  Then whatever another token does at time `t`, `i` can
still move into `s` at time `t + 1`. -/
theorem ret_persist (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {t a : ℕ} (hat : a ≤ t) (htL : t < L) {i j : Fin k} {s x : Fin m}
    (hcan : I.CanMove (conf t) i s) (htw : I.twin s = some x) (ha : conf a (I.owner x) = x)
    (hno : ∀ t', a ≤ t' → t' < t → ∀ j' y, o t' = some (j', y) → y ≠ s ∧ y ≠ x)
    (hji : j ≠ i) (y : Fin m) (hot : o t = some (j, y)) : I.CanMove (conf (t + 1)) i s := by
  refine canMove_persist h htL hcan hot hji ?_
  intro hy
  rw [htw] at hy
  have hyx : y = x := (Option.some.inj hy).symm
  subst hyx
  have hstep := h t htL
  rw [hot] at hstep
  have hju : j = I.owner y := hstep.1.2.1.symm
  subst hju
  refine back_move_false h hret hat htL ha hot ?_
  intro t' h1 h2 j' z hz hzt
  -- `I.twin z = some y` forces `z = s`
  have hzs : z = s := by
    have e1 := hI _ _ hzt
    have e2 := hI _ _ htw
    rw [e2] at e1
    exact (Option.some.inj e1).symm
  exact (hno t' h1 h2 j' z hz).1 hzs

/-- **Handoff locality.**  After a move of `j` at time `t`, a move that becomes legal is either a
move of `j` itself (a *handoff* at the router that just moved) or a move into the twin of the
state `j` just left (the hole travels on).  So the control of a sequential hole system can only
continue with the moved hole or switch to a hole heading the token that just moved; the state of
any other token can only *stop* the control, never redirect it. -/
theorem enable_new (h : IsRun I conf o L) {t : ℕ} (htL : t < L) {j i : Fin k} {x s : Fin m}
    (hot : o t = some (j, x)) (hnew : I.CanMove (conf (t + 1)) i s)
    (hold : ¬ I.CanMove (conf t) i s) : i = j ∨ I.twin s = some (conf t j) := by
  have hstep := h t htL
  rw [hot] at hstep
  obtain ⟨-, hc⟩ := hstep
  by_cases hij : i = j
  · exact Or.inl hij
  right
  by_contra hne
  apply hold
  refine ⟨?_, hnew.2.1, ?_⟩
  · have := hnew.1
    rwa [hc, Function.update_of_ne hij] at this
  · intro j' hj'
    by_cases hjj : j' = j
    · subst hjj; exact hne
    · have := hnew.2.2 j' hj'
      rwa [hc, Function.update_of_ne hjj] at this

/-- **Weight one** (upper half): one step adds at most one token to any set of states. -/
theorem occ_le_succ (h : IsRun I conf o L) {t : ℕ} (htL : t < L) (P : Finset (Fin m)) :
    (Finset.univ.filter (fun z => conf (t + 1) z ∈ P)).card ≤
      (Finset.univ.filter (fun z => conf t z ∈ P)).card + 1 := by
  classical
  have hstep := h t htL
  cases hot : o t with
  | none =>
    rw [hot] at hstep
    rw [hstep]; omega
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at hstep
    obtain ⟨-, hc⟩ := hstep
    calc (Finset.univ.filter (fun z => conf (t + 1) z ∈ P)).card
        ≤ (insert i (Finset.univ.filter (fun z => conf t z ∈ P))).card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Finset.mem_insert, Finset.mem_filter]
          by_cases hzi : z = i
          · exact Or.inl hzi
          · rw [hc, Function.update_of_ne hzi] at hz; exact Or.inr ⟨Finset.mem_univ _, hz.2⟩
      _ ≤ _ := Finset.card_insert_le _ _

/-- **Weight one** (lower half): one step removes at most one token from any set of states. -/
theorem occ_succ_le (h : IsRun I conf o L) {t : ℕ} (htL : t < L) (P : Finset (Fin m)) :
    (Finset.univ.filter (fun z => conf t z ∈ P)).card ≤
      (Finset.univ.filter (fun z => conf (t + 1) z ∈ P)).card + 1 := by
  classical
  have hstep := h t htL
  cases hot : o t with
  | none =>
    rw [hot] at hstep
    rw [hstep]; omega
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at hstep
    obtain ⟨-, hc⟩ := hstep
    calc (Finset.univ.filter (fun z => conf t z ∈ P)).card
        ≤ (insert i (Finset.univ.filter (fun z => conf (t + 1) z ∈ P))).card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Finset.mem_insert, Finset.mem_filter]
          by_cases hzi : z = i
          · exact Or.inl hzi
          · refine Or.inr ⟨Finset.mem_univ _, ?_⟩
            rw [hc, Function.update_of_ne hzi]; exact hz.2
      _ ≤ _ := Finset.card_insert_le _ _

end Heading

/-! ### The determinism engine -/

/-- The configurations of a reference move sequence. -/
def refConf (c₀ : Conf k m) (ref : ℕ → Fin k × Fin m) : ℕ → Conf k m
  | 0 => c₀
  | j + 1 => Function.update (refConf c₀ ref j) (ref j).1 (ref j).2

/-- **Local determinism at step `j`**: every legal move at `refConf j` other than `ref j` is a
back-move — the mover sat on the target at some step `j' ≤ j`, and no reference move in
`[j', j)` entered a state whose twin is the target. -/
def LocalDet (I : Inst k m) (c₀ : Conf k m) (ref : ℕ → Fin k × Fin m) (j : ℕ) : Prop :=
  ∀ i s, I.CanMove (refConf c₀ ref j) i s → (i, s) ≠ ref j →
    ∃ j' ≤ j, refConf c₀ ref j' i = s ∧
      ∀ j'', j' ≤ j'' → j'' < j → I.twin (ref j'').2 ≠ some s

section Engine

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {c₀ : Conf k m} {ref : ℕ → Fin k × Fin m} {T : ℕ}

/-- **Determinism engine.**  Under local determinism up to step `T`, every `RetProp` run from
`c₀` follows the reference: whenever it has made `n ≤ T` moves, its configuration is
`refConf n`, and each of its moves so far is the reference move of its index. -/
theorem det_prefix (h : IsRun I conf o L) (hret : RetProp I conf o L) (h0 : conf 0 = c₀)
    (hdet : ∀ j < T, LocalDet I c₀ ref j) :
    ∀ t, t ≤ L → nMoves o t ≤ T →
      conf t = refConf c₀ ref (nMoves o t) ∧
        ∀ t' < t, ∀ mv, o t' = some mv → mv = ref (nMoves o t') := by
  -- strengthen to all earlier times
  suffices H : ∀ t, ∀ τ ≤ t, τ ≤ L → nMoves o τ ≤ T →
      conf τ = refConf c₀ ref (nMoves o τ) ∧
        ∀ t' < τ, ∀ mv, o t' = some mv → mv = ref (nMoves o t') from
    fun t htL hT => H t t le_rfl htL hT
  intro t
  induction t with
  | zero =>
    intro τ hτ _ _
    have : τ = 0 := by omega
    subst this
    refine ⟨?_, fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩
    have : nMoves o 0 = 0 := by simp [nMoves]
    rw [this, h0]; rfl
  | succ t ih =>
    intro τ hτ hτL hτT
    rcases Nat.lt_or_ge τ (t + 1) with hlt | hge
    · exact ih τ (by omega) hτL hτT
    have hτe : τ = t + 1 := by omega
    subst hτe
    have hmono := nMoves_mono o (show t ≤ t + 1 by omega)
    obtain ⟨ihc, ihm⟩ := ih t le_rfl (by omega) (by omega)
    have hsucc := nMoves_succ o t
    have hstep := h t (by omega)
    cases hot : o t with
    | none =>
      rw [hot] at hstep
      simp only [hot, ite_true, add_zero] at hsucc
      refine ⟨by rw [hstep, hsucc, ihc], ?_⟩
      intro t' ht' mv hmv
      rcases Nat.lt_or_ge t' t with h1 | h1
      · exact ihm t' h1 mv hmv
      · have : t' = t := by omega
        subst this; rw [hot] at hmv; exact absurd hmv (by simp)
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hstep
      have hne : o t ≠ none := by rw [hot]; simp
      simp only [hne, ite_false] at hsucc
      set n := nMoves o t with hn
      have hnT : n < T := by omega
      -- the move at `t` is the reference move
      have href : (i, s) = ref n := by
        by_contra hneq
        have hcan : I.CanMove (refConf c₀ ref n) i s := by rw [← ihc]; exact hstep.1
        obtain ⟨j', hj'n, hj'i, hj'no⟩ := hdet n hnT i s hcan hneq
        obtain ⟨τ, hτt, hτn⟩ := exists_nMoves_eq o t j' (by omega)
        obtain ⟨hcτ, -⟩ := ih τ (by omega) (by omega) (by rw [hτn]; omega)
        have ha : conf τ i = s := by rw [hcτ, hτn, hj'i]
        refine back_move_false h hret hτt (by omega) ha hot ?_
        intro t' h1 h2 j x hx htw
        have hmv := ihm t' h2 (j, x) hx
        have hlt : nMoves o t' < n := nMoves_lt_of_move o h2 (by rw [hx]; simp)
        have hge : j' ≤ nMoves o t' := by rw [← hτn]; exact nMoves_mono o h1
        have := hj'no (nMoves o t') hge hlt
        rw [← hmv] at this
        exact this htw
      refine ⟨?_, ?_⟩
      · rw [hstep.2, hsucc, ihc]
        show _ = Function.update (refConf c₀ ref n) (ref n).1 (ref n).2
        rw [← href]
      · intro t' ht' mv hmv
        rcases Nat.lt_or_ge t' t with h1 | h1
        · exact ihm t' h1 mv hmv
        · have : t' = t := by omega
          subst this
          rw [hot] at hmv
          rw [← Option.some.inj hmv]; exact href

/-- **Lower bound from local determinism.**  A cheapest run from `c₀` to the reference
configuration `refConf T`, which does not occur earlier on the reference, has at least `T`
moves. -/
theorem det_lower (hs : IsShortest I conf o L) (h0 : conf 0 = c₀)
    (hdet : ∀ j < T, LocalDet I c₀ ref j) (hend : conf L = refConf c₀ ref T)
    (hfirst : ∀ j < T, refConf c₀ ref j ≠ refConf c₀ ref T) : T ≤ nMoves o L := by
  by_contra hlt
  push Not at hlt
  have := (det_prefix hs.1 hs.retProp h0 hdet L le_rfl hlt.le).1
  exact hfirst _ hlt (by rw [← this, hend])

/-- The reference itself is a run when its moves are legal. -/
theorem ref_reach (hleg : ∀ j < T, I.CanMove (refConf c₀ ref j) (ref j).1 (ref j).2) :
    Reach I c₀ (refConf c₀ ref T) T := by
  classical
  refine ⟨refConf c₀ ref, fun t => some (ref t), T, ?_, rfl, rfl, ?_⟩
  · intro t ht
    exact ⟨hleg t ht, rfl⟩
  · unfold nMoves
    simp

/-- **Exact distance.**  With legal reference moves, local determinism up to `T`, and `refConf T`
occurring first at step `T`, every cheapest run from `c₀` to `refConf T` has exactly `T`
moves. -/
theorem det_exact (hs : IsShortest I conf o L) (h0 : conf 0 = c₀)
    (hdet : ∀ j < T, LocalDet I c₀ ref j)
    (hleg : ∀ j < T, I.CanMove (refConf c₀ ref j) (ref j).1 (ref j).2)
    (hend : conf L = refConf c₀ ref T)
    (hfirst : ∀ j < T, refConf c₀ ref j ≠ refConf c₀ ref T) : nMoves o L = T := by
  have hge := det_lower hs h0 hdet hend hfirst
  have hle := hs.2 T (by rw [h0, hend]; exact ref_reach hleg)
  omega

end Engine

end SlideProbe
end MX
