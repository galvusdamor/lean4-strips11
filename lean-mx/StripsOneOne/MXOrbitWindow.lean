import StripsOneOne.MXLapDelete

/-!
# Nested windows, lock counting and snapshot skips (§47, UB round 15)

Round 15 of the upper-bound path.  Round 14 (`MXLapDelete`) bounded cheapest runs whose partner
orbits are short (`orbit_shortest`, `≤ k·m^r`) and asked for (1) nested instead of synchronised
windows along orbit tails, (2) deletion of skip-free cycle stretches at snapshots, (3) a bound on
skips.  This file gives the general nested / counting window criteria, the lock-alternation count
that turns them into lap counts, the snapshot skip theorem (the formal form of (2): at a snapshot
already ONE skip-free last lap per member of a closed set is deletable), and the exact form of (1)
that window families deliver.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms; any MX instance with
symmetric twins — any concurrency, locks, free states, re-made choices).
* *Nested windows.*  **`cover_delete`** (general criterion: windows `[T z, R z)` with equal end
  states; every entry of the partner into the twin of a parked state during the window lies in the
  partner's own window ⇒ nothing in the windows moves), **`nest_delete`** (the nested special case:
  each window lies inside the window of its partner).
* *Lock counting.*  `winE` (entries of `w` into `x` during `[a, b)`), `winE_sub` (windows ending
  together are nested: the one with fewer entries is contained in the other), **`twin_count_le`**
  (lock alternation: if `u` sits on `a` at `q`, its partner enters the twin of `a` during `[T, q)` at
  most as often as `u` enters `a` there), **`lock_interlace`** (an entry into `p` after the far end sat
  on `twin p` lies after the far end's departure: HD-28's charged repeat laps interlace with the
  re-made-choice loop they pay for).
* *Counting windows at snapshots.*  **`count_delete`** (windows `[T z, q)` on a closed set: if the
  partner enters the twin inside its own window at least as often as inside mine, nothing moves),
  **`lap_count_delete`** (same with my *lap count*: if the partner's window contains at least as many
  entries into my twin as my window contains entries into my anchor, nothing moves).
* *Snapshot skips (target (2)).*  **`snap_skip`**: in a cheapest run, at every snapshot `q`, for every
  closed set `K` and every anchored window family in which something moves, some member `z` has a
  partner `w ∈ K` whose own window contains *fewer* entries into `twin (conf q z)` than `z`'s window
  contains entries into `conf q z` — a skip.  `snap_skip_univ` (`K` = all tokens, always closed),
  **`lastLap_skip`**: if every member's window is exactly its last lap (one anchor entry), some
  member's partner does not enter the relevant twin at all during its own last lap.  So the
  lockstep "skip-free stretches of `≥ c + 2` laps are deletable" holds at snapshots with `1` lap.
* *Frozen roots.*  **`closed_const`** (a closed set on the same states at `p ≤ q` is constant on
  `[p, q]`), **`frozen_tail`** (inside such an interval a token whose state is partnered into the
  frozen set never returns to that state: nested tail windows collapse onto synchronised ones).
* *Orbit split (target (1) in the form windows give).*  `restG` (graph of the configuration on the
  orbit members `a ≤ i < r`), `rest_eq`, **`orbit_split_moves`**: a token whose partner orbit has
  length `≤ r` at its move times makes at most `m ^ a · G` moves, `G` = number of distinct
  configurations of the orbit beyond its first `a` members at those times (with `a` = tail length:
  distinct partner-CYCLE configurations); **`orbit_split_shortest`** (sum over tokens).

**Paper (ro/sec47/paths.md, UB-30, UB-31).**  The `m ^ a` tail factor cannot be removed by window
families: inside a frozen-root block nested windows collapse (`frozen_tail`), and the "ping-pong
odometer" (each tail level re-opened by its parent visiting the twin) satisfies every window
constraint with `m ^ a` tail moves per cycle configuration; what bounds it, if anything, is the
parent's lock traffic (`twin_count_le`), i.e. lap counts — which is why (2) is stated through lap
counts.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### Nested windows -/

section Nest

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The covering criterion.**  In a cheapest run let every `z ∈ K` be on the same state at both
ends of its window `[T z, R z]`.  If every entry of the partner (owner of the twin of the parked
state) into that twin during `z`'s window lies inside the partner's own window, no token of `K`
moves inside its window. -/
theorem cover_delete (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (K : Finset (Fin k))
    (T R : Fin k → ℕ) (hw : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T z) z)
    (hcov : ∀ z ∈ K, ∀ x, I.twin (conf (T z) z) = some x → I.owner x ≠ z →
      ∀ t, T z ≤ t → t < R z → o t = some (I.owner x, x) →
        I.owner x ∈ K ∧ T (I.owner x) ≤ t ∧ t < R (I.owner x)) :
    ∀ z ∈ K, ∀ t, T z ≤ t → t < R z → ∀ s, o t ≠ some (z, s) := by
  intro z₀ hz₀ t₀ h1 h2 s₀ ho₀
  obtain ⟨t, htL, i, s, hos, hrem, z, hzK, hzi, hTz, htR, htw⟩ :=
    hsh.delFree.2 K T R hw t₀ (lt_of_lt_of_le h2 (hw z₀ hz₀).1) z₀ s₀ ho₀ ⟨hz₀, h1, h2⟩
  have hown : I.owner s = i := owner_mover hsh.1 htL hos
  have hx : I.twin (conf (T z) z) = some s := hI _ _ htw
  have := hcov z hzK s hx (by rw [hown]; exact Ne.symm hzi) t hTz htR (by rw [hown]; exact hos)
  rw [hown] at this
  exact hrem this

/-- **Nested windows.**  If every window of `K` lies inside the window of its partner (the owner of
the twin of its parked state), nothing in the windows moves. -/
theorem nest_delete (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (K : Finset (Fin k))
    (T R : Fin k → ℕ) (hw : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T z) z)
    (hnest : ∀ z ∈ K, ∀ x, I.twin (conf (T z) z) = some x → I.owner x ≠ z →
      I.owner x ∈ K ∧ T (I.owner x) ≤ T z ∧ R z ≤ R (I.owner x)) :
    ∀ z ∈ K, ∀ t, T z ≤ t → t < R z → ∀ s, o t ≠ some (z, s) := by
  refine cover_delete hI hsh K T R hw ?_
  intro z hz x hx hne t h1 h2 _
  obtain ⟨hK, hT, hR⟩ := hnest z hz x hx hne
  exact ⟨hK, by omega, by omega⟩

end Nest

/-! ### Lock counting -/

section Count

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Entries of `w` into `x` during `[a, b)`. -/
noncomputable def winE (o : ℕ → Option (Fin k × Fin m)) (a b : ℕ) (w : Fin k) (x : Fin m) :
    Finset ℕ :=
  open Classical in (Finset.Ico a b).filter (fun t => o t = some (w, x))

lemma mem_winE {a b t : ℕ} {w : Fin k} {x : Fin m} :
    t ∈ winE o a b w x ↔ a ≤ t ∧ t < b ∧ o t = some (w, x) := by
  classical
  unfold winE; simp [and_assoc]

/-- Windows ending at the same time are nested: the one with fewer entries is contained in the
other. -/
lemma winE_sub {a a' b : ℕ} {w : Fin k} {x : Fin m}
    (h : (winE o a b w x).card ≤ (winE o a' b w x).card) : winE o a b w x ⊆ winE o a' b w x := by
  rcases le_total a' a with h' | h'
  · intro t ht
    rw [mem_winE] at ht ⊢
    exact ⟨by omega, ht.2.1, ht.2.2⟩
  · have hs : winE o a' b w x ⊆ winE o a b w x := by
      intro t ht
      rw [mem_winE] at ht ⊢
      exact ⟨by omega, ht.2.1, ht.2.2⟩
    rw [Finset.eq_of_subset_of_card_le hs h]

/-- **Lock alternation, counted.**  If `u` sits on `a = conf q u` at `q` and `x` is the twin of `a`
(owned by another token `w`), then during any `[T, q)` the partner `w` enters `x` at most as often as
`u` enters `a`: after each entry of `w` into `x`, `u` (blocked off `a` at that moment) enters `a`
before `q`, and between two entries of `w` into `x` the return property puts an entry of `u` into
`a`. -/
lemma twin_count_le (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {q : ℕ} (hq : q ≤ L) {u : Fin k} {x : Fin m} (htw : I.twin (conf q u) = some x)
    (hne : I.owner x ≠ u) (T : ℕ) :
    (winE o T q (I.owner x) x).card ≤ (winE o T q u (conf q u)).card := by
  classical
  have hxa : I.twin x = some (conf q u) := hI _ _ htw
  -- after an entry of the partner into `x`, `u` enters its anchor
  have hnext : ∀ y ∈ winE o T q (I.owner x) x, ∃ e ∈ winE o T q u (conf q u), y < e := by
    intro y hy
    rw [mem_winE] at hy
    obtain ⟨hTy, hyq, hoy⟩ := hy
    have hcan := h y (by omega)
    rw [hoy] at hcan
    have hoff : conf y u ≠ conf q u := by
      intro e
      exact hcan.1.2.2 u (Ne.symm hne) (by rw [hxa, e])
    have hstay : conf (y + 1) u = conf y u := by
      refine run_other h (by omega) (fun s hs => ?_)
      rw [hoy] at hs
      exact hne (Prod.mk.inj (Option.some.inj hs)).1
    obtain ⟨e, he1, he2, he3⟩ :=
      exists_entry h (z := u) (x := conf q u) (show y + 1 ≤ q by omega) hq
        (by rw [hstay]; exact hoff) rfl
    exact ⟨e, mem_winE.2 ⟨by omega, he2, he3⟩, by omega⟩
  -- between two entries of the partner into `x`, `u` enters its anchor
  have hbtw : ∀ y ∈ winE o T q (I.owner x) x, ∀ y' ∈ winE o T q (I.owner x) x, y < y' →
      ∃ e ∈ winE o T q u (conf q u), y < e ∧ e ≤ y' := by
    intro y hy y' hy' hyy
    obtain ⟨e₀, he₀, -⟩ := hnext y hy
    have hownu : I.owner (conf q u) = u := owner_mover h (by
      have := (mem_winE.1 he₀).2.1; omega) (mem_winE.1 he₀).2.2
    rw [mem_winE] at hy hy'
    have e1 := conf_succ_mover h (show y < L by omega) hy.2.2
    have e2 := conf_succ_mover h (show y' < L by omega) hy'.2.2
    obtain ⟨t, c1, c2, i, s, hos, -, hts⟩ :=
      hret (I.owner x) (y + 1) (y' + 1) (by omega) (by rw [e1, e2]) y' (by omega) (by omega) _
        hy'.2.2
    rw [e1] at hts
    have hs : s = conf q u := by
      have := hI _ _ hts
      rw [hxa] at this
      exact (Option.some.inj this).symm
    have hi : i = u := by rw [← owner_mover h (by omega) hos, hs, hownu]
    rw [hi, hs] at hos
    exact ⟨t, mem_winE.2 ⟨by omega, by omega, hos⟩, by omega, by omega⟩
  -- count through the gaps, with `q` as a sentinel
  have hqn : q ∉ winE o T q (I.owner x) x := fun hm => by
    have := (mem_winE.1 hm).2.1; omega
  have hcb := card_between (insert q (winE o T q (I.owner x) x)) (winE o T q u (conf q u)) (by
    intro y hy y' hy' hyy
    rw [Finset.mem_insert] at hy hy'
    rcases hy' with rfl | hy'
    · rcases hy with rfl | hy
      · omega
      · obtain ⟨e, he, hye⟩ := hnext y hy
        exact ⟨e, he, hye, (mem_winE.1 he).2.1.le⟩
    · rcases hy with rfl | hy
      · have := (mem_winE.1 hy').2.1; omega
      · exact hbtw y hy y' hy' hyy)
  rw [Finset.card_insert_of_notMem hqn] at hcb
  omega

/-- **Lock interlacing** (HD-28's charged laps).  If `w` entered `p' = twin p` at `f` and sits on
`p'` through `t₁`, then a token `z ≠ w` that is on `p` at a later time `t₂` entered `p` strictly
inside `(t₁, t₂)`.  For a repeat of `w` at `p'` charged by `remade_charge` (`τ' < d' ≤ τ < d`) this
puts `z`'s entry into `p` inside `w`'s lap `(τ', d')` and `z`'s re-entry inside `(τ, d)`: the loops
interlace, so lock-level windows on `{p, p'}` alone are never deletable (κ-winding of a 2-cycle);
they must be extended along the partner orbit at a snapshot, i.e. `snap_skip`. -/
lemma lock_interlace (hI : I.SymmTwin) (h : IsRun I conf o L) {z w : Fin k} {p p' : Fin m}
    (htw : I.twin p = some p') (hwz : w ≠ z) {f t₁ t₂ : ℕ} (hf : o f = some (w, p'))
    (hft : f < t₁) (hon : ∀ t, f < t → t ≤ t₁ → conf t w = p') (ht₂ : t₂ ≤ L) (h12 : t₁ < t₂)
    (hz : conf t₂ z = p) : ∃ e, t₁ < e ∧ e < t₂ ∧ o e = some (z, p) := by
  have hcan := h f (by omega)
  rw [hf] at hcan
  have hoff : conf f z ≠ p := by
    intro e
    exact hcan.1.2.2 z (Ne.symm hwz) (by rw [hI _ _ htw, e])
  have hstay : conf (f + 1) z = conf f z := by
    refine run_other h (by omega) (fun s hs => ?_)
    rw [hf] at hs
    exact hwz (Prod.mk.inj (Option.some.inj hs)).1
  obtain ⟨e, he1, he2, he3⟩ :=
    exists_entry h (z := z) (x := p) (show f + 1 ≤ t₂ by omega) ht₂ (by rw [hstay]; exact hoff) hz
  refine ⟨e, ?_, he2, he3⟩
  by_contra hle
  push Not at hle
  have hce := h e (by omega)
  rw [he3] at hce
  exact hce.1.2.2 w hwz (by rw [htw, hon e (by omega) hle])

end Count

/-! ### Counting windows at snapshots -/

section Snap

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Counting windows.**  In a cheapest run let `K` be closed at the snapshot `q` (the partner of a
member is a member) and give every member a window `[T z, q)` starting on its state at `q`.  If for
every member the partner enters the relevant twin inside its own window at least as often as inside
the member's window, then no member moves inside its window.  (Windows ending together are nested,
so the count comparison is a containment: `winE_sub`.) -/
theorem count_delete (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L)
    (K : Finset (Fin k)) (T : Fin k → ℕ) (hT : ∀ z ∈ K, conf (T z) z = conf q z)
    (hcl : ∀ z ∈ K, ∀ x, I.twin (conf q z) = some x → I.owner x ∈ K)
    (hcnt : ∀ z ∈ K, ∀ x, I.twin (conf q z) = some x → I.owner x ≠ z →
      (winE o (T z) q (I.owner x) x).card ≤ (winE o (T (I.owner x)) q (I.owner x) x).card) :
    ∀ z ∈ K, ∀ t, T z ≤ t → t < q → ∀ s, o t ≠ some (z, s) := by
  refine snap_delete hsh hq K T hT ?_
  intro z hz t h1 h2 i s hos hiz htw
  have hown : I.owner s = i := owner_mover hsh.1 (by omega) hos
  have hx : I.twin (conf q z) = some s := hI _ _ htw
  have hsub := winE_sub (hcnt z hz s hx (by rw [hown]; exact hiz))
  have hmem : t ∈ winE o (T z) q (I.owner s) s := mem_winE.2 ⟨h1, h2, by rw [hown]; exact hos⟩
  have := mem_winE.1 (hsub hmem)
  rw [← hown]
  exact ⟨hcl z hz s hx, this.1⟩

/-- **Lap-count windows.**  As `count_delete`, with the member's side measured by its own laps: if
every partner's window contains at least as many entries into the member's twin as the member's
window contains entries into its anchor, no member moves inside its window. -/
theorem lap_count_delete (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L)
    (K : Finset (Fin k)) (T : Fin k → ℕ) (hT : ∀ z ∈ K, conf (T z) z = conf q z)
    (hcl : ∀ z ∈ K, ∀ x, I.twin (conf q z) = some x → I.owner x ∈ K)
    (hcnt : ∀ z ∈ K, ∀ x, I.twin (conf q z) = some x → I.owner x ≠ z →
      (winE o (T z) q z (conf q z)).card ≤ (winE o (T (I.owner x)) q (I.owner x) x).card) :
    ∀ z ∈ K, ∀ t, T z ≤ t → t < q → ∀ s, o t ≠ some (z, s) :=
  count_delete hI hsh hq K T hT hcl (fun z hz x hx hne =>
    (twin_count_le hI hsh.1 hsh.retProp hq hx hne (T z)).trans (hcnt z hz x hx hne))

/-- **Snapshot skips.**  In a cheapest run, at every snapshot `q`, for every set `K` closed at `q`
and every family of windows `[T z, q)` starting on the snapshot states in which some member moves,
some member `z` has a partner `w ∈ K` (owner of `x = twin (conf q z)`, `w ≠ z`) whose own window
contains *fewer* entries into `x` than `z`'s window contains entries into `conf q z`: the partner
skips. -/
theorem snap_skip (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L)
    (K : Finset (Fin k)) (T : Fin k → ℕ) (hT : ∀ z ∈ K, conf (T z) z = conf q z)
    (hcl : ∀ z ∈ K, ∀ x, I.twin (conf q z) = some x → I.owner x ∈ K)
    {z₀ : Fin k} {t₀ : ℕ} {s₀ : Fin m} (hz₀ : z₀ ∈ K) (h1 : T z₀ ≤ t₀) (h2 : t₀ < q)
    (ho : o t₀ = some (z₀, s₀)) :
    ∃ z ∈ K, ∃ x, I.twin (conf q z) = some x ∧ I.owner x ≠ z ∧ I.owner x ∈ K ∧
      (winE o (T (I.owner x)) q (I.owner x) x).card < (winE o (T z) q z (conf q z)).card := by
  by_contra hc
  push Not at hc
  exact lap_count_delete hI hsh hq K T hT hcl
    (fun z hz x hx hne => hc z hz x hx hne (hcl z hz x hx)) z₀ hz₀ t₀ h1 h2 s₀ ho

/-- `snap_skip` for the set of all tokens (always closed). -/
theorem snap_skip_univ (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L)
    (T : Fin k → ℕ) (hT : ∀ z, conf (T z) z = conf q z)
    {z₀ : Fin k} {t₀ : ℕ} {s₀ : Fin m} (h1 : T z₀ ≤ t₀) (h2 : t₀ < q)
    (ho : o t₀ = some (z₀, s₀)) :
    ∃ z x, I.twin (conf q z) = some x ∧ I.owner x ≠ z ∧
      (winE o (T (I.owner x)) q (I.owner x) x).card < (winE o (T z) q z (conf q z)).card := by
  obtain ⟨z, -, x, h1, h2, -, h3⟩ := snap_skip hI hsh hq Finset.univ T (fun z _ => hT z)
    (fun _ _ _ _ => Finset.mem_univ _) (Finset.mem_univ z₀) h1 h2 ho
  exact ⟨z, x, h1, h2, h3⟩

/-- **The last lap skips** (snapshot form of the lockstep).  In a cheapest run let `K` be closed at
the snapshot `q` and let every member's window `[T z, q)` be exactly its last lap: it starts on the
snapshot state and contains exactly one entry into it.  Then some member's partner `w ∈ K` does not
enter the twin of that member's snapshot state at all during its own last lap.  (Equivalently: a
closed set in which every member's last lap contains an entry into its predecessor's twin is
deletable — one skip-free lap suffices at a snapshot.) -/
theorem lastLap_skip (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L)
    (K : Finset (Fin k)) (hK : K.Nonempty) (T : Fin k → ℕ)
    (hT : ∀ z ∈ K, conf (T z) z = conf q z)
    (hcl : ∀ z ∈ K, ∀ x, I.twin (conf q z) = some x → I.owner x ∈ K)
    (hlap : ∀ z ∈ K, (winE o (T z) q z (conf q z)).card = 1) :
    ∃ z ∈ K, ∃ x, I.twin (conf q z) = some x ∧ I.owner x ≠ z ∧ I.owner x ∈ K ∧
      winE o (T (I.owner x)) q (I.owner x) x = ∅ := by
  obtain ⟨z₀, hz₀⟩ := hK
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by rw [hlap z₀ hz₀]; exact Nat.one_pos)
  obtain ⟨h1, h2, h3⟩ := mem_winE.1 he
  obtain ⟨z, hz, x, hx, hne, hw, hlt⟩ := snap_skip hI hsh hq K T hT hcl hz₀ h1 h2 h3
  rw [hlap z hz] at hlt
  exact ⟨z, hz, x, hx, hne, hw, Finset.card_eq_zero.1 (by omega)⟩

end Snap

/-! ### Frozen roots -/

section Frozen

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Closed configurations live on intervals.**  In a cheapest run, a set `K` closed at `p` whose
members are on the same states at `p ≤ q` is constant on `[p, q]`. -/
theorem closed_const (hsh : IsShortest I conf o L) (K : Finset (Fin k)) {p q : ℕ} (hq : q ≤ L)
    (hsame : ∀ z ∈ K, conf q z = conf p z)
    (hcl : ∀ z ∈ K, ∀ s, I.twin s = some (conf p z) → I.owner s ∈ K) :
    ∀ t, p ≤ t → t ≤ q → ∀ z ∈ K, conf t z = conf p z := by
  intro t hpt htq
  induction t, hpt using Nat.le_induction with
  | base => intro _ _; rfl
  | succ t hpt ih =>
    intro z hz
    rw [← ih (by omega) z hz]
    refine run_other hsh.1 (by omega) (fun s hs => ?_)
    exact closed_no_repeat hsh K hq hsame hcl hpt (by omega) hs hz

/-- **Frozen-root tails do not return.**  In a cheapest run let `C` be closed at `p` and on the same
states at `p ≤ q` (hence frozen on `[p, q]`).  A token `y` whose state `s` at `t₁ ∈ [p, q]` is
partnered into `C` (the twin of `s`, if any, is owned by a member of `C`) does not come back to `s`
by a time `t₂ ≤ q` after moving: `C ∪ {y}` would be a closed set repeating its configuration.  So
nested windows of tail tokens inside a frozen root collapse onto synchronised ones. -/
theorem frozen_tail (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (C : Finset (Fin k))
    {p q : ℕ} (hq : q ≤ L) (hsame : ∀ z ∈ C, conf q z = conf p z)
    (hcl : ∀ z ∈ C, ∀ s, I.twin s = some (conf p z) → I.owner s ∈ C)
    {y : Fin k} {t₁ t₂ t₀ : ℕ} {s₀ : Fin m} (hp1 : p ≤ t₁) (h12 : t₁ ≤ t₀) (h02 : t₀ < t₂)
    (h2q : t₂ ≤ q) (hret : conf t₂ y = conf t₁ y)
    (hpart : ∀ x, I.twin (conf t₁ y) = some x → I.owner x ∈ C)
    (ho : o t₀ = some (y, s₀)) : False := by
  classical
  have hc := closed_const hsh C hq hsame hcl
  refine closed_no_repeat hsh (insert y C) (T₀ := t₁) (T₁ := t₂) (by omega) ?_ ?_ h12 h02 ho
    (Finset.mem_insert_self y C)
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hret
    · rw [hc t₂ (by omega) h2q z hz, hc t₁ hp1 (by omega) z hz]
  · intro z hz s hs
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_insert_of_mem (hpart s (hI _ _ hs))
    · rw [hc t₁ hp1 (by omega) z hz] at hs
      exact Finset.mem_insert_of_mem (hcl z hz s hs)

end Frozen

/-! ### Orbit split: tail times rest -/

section Split

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The configuration on the partner-orbit members `a ≤ i < r`, as a graph. -/
noncomputable def restG (I : Inst k m) (c : Conf k m) (z : Fin k) (a r : ℕ) :
    Finset (Fin k × Fin m) :=
  open Classical in
  (Finset.Ico a r).image (fun i => ((nextP I c)^[i] z, c ((nextP I c)^[i] z)))

/-- The states of the first `a` orbit members and the configuration on the members `a ≤ i < r`
determine the states of the first `r` orbit members. -/
lemma rest_eq {c c' : Conf k m} {z : Fin k} {a r : ℕ}
    (hh : orbSeq I c z a = orbSeq I c' z a) (hg : restG I c z a r = restG I c' z a r) :
    orbSeq I c z r = orbSeq I c' z r := by
  classical
  -- states agree wherever the orbit members agree
  have hst : ∀ i, i < r → (nextP I c)^[i] z = (nextP I c')^[i] z →
      c ((nextP I c)^[i] z) = c' ((nextP I c')^[i] z) := by
    intro i hir he
    by_cases hia : i < a
    · exact congrFun hh ⟨i, hia⟩
    · have hm : ((nextP I c)^[i] z, c ((nextP I c)^[i] z)) ∈ restG I c z a r :=
        Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨by omega, hir⟩, rfl⟩
      rw [hg] at hm
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hm
      rw [Prod.mk.injEq] at hj
      rw [← hj.2, hj.1, he]
  have hit : ∀ i, i ≤ r → (nextP I c)^[i] z = (nextP I c')^[i] z := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
      have h2 := hst i (by omega) h1
      rw [h1] at h2
      exact nextP_congr h2
  funext i
  exact hst i.val i.isLt (hit i.val i.isLt.le)

/-- **Orbit split.**  In a cheapest run, a token whose partner orbit has length `≤ r` at each of its
move times makes at most `m ^ a · G` moves, where `G` is the number of distinct configurations of the
orbit members `a ≤ i < r` at those times.  With `a` the tail length, `G` counts the distinct
partner-CYCLE configurations met at the move times; `orbit_moves` is the case `a = r`. -/
theorem orbit_split_moves (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (z : Fin k) (a r : ℕ)
    (hr : ∀ t, t < L → (∃ s, o t = some (z, s)) → OrbLe I (conf t) z r) :
    (movT o L z).card ≤ m ^ a * ((movT o L z).image (fun t => restG I (conf t) z a r)).card := by
  classical
  set G := (movT o L z).image (fun t => restG I (conf t) z a r)
  have hinj : Set.InjOn (fun t => (orbSeq I (conf t) z a, restG I (conf t) z a r))
      (movT o L z) := by
    intro p hp q hq he
    rw [Finset.mem_coe, mem_movT] at hp hq
    obtain ⟨hpL, s, hps⟩ := hp
    obtain ⟨hqL, s', hqs⟩ := hq
    simp only [Prod.mk.injEq] at he
    have hfull := rest_eq he.1 he.2
    rcases Nat.lt_trichotomy p q with hlt | heq | hgt
    · exact absurd hfull (orbSeq_ne hI hsh hlt hqL.le hps (hr p hpL ⟨s, hps⟩))
    · exact heq
    · exact absurd hfull.symm (orbSeq_ne hI hsh hgt hpL.le hqs (hr q hqL ⟨s', hqs⟩))
  have hmaps : ∀ t ∈ movT o L z, (orbSeq I (conf t) z a, restG I (conf t) z a r) ∈
      (Finset.univ : Finset (Fin a → Fin m)) ×ˢ G := by
    intro t ht
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ ht⟩
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product] at this
  simpa using this

/-- **Orbit split, all tokens.**  If at every move the mover's partner orbit has length `≤ r`, and
for every token the orbit members `a ≤ i < r` take at most `G` distinct configurations at its move
times, a cheapest run has at most `k · m ^ a · G` moves. -/
theorem orbit_split_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (a r G : ℕ)
    (hr : ∀ t z, t < L → (∃ s, o t = some (z, s)) → OrbLe I (conf t) z r)
    (hG : ∀ z, ((movT o L z).image (fun t => restG I (conf t) z a r)).card ≤ G) :
    nMoves o L ≤ k * (m ^ a * G) := by
  classical
  have hsub : (Finset.range L).filter (fun t => o t ≠ none) ⊆
      Finset.univ.biUnion (fun z : Fin k => movT o L z) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htL, hne⟩ := ht
    obtain ⟨⟨i, s⟩, hp⟩ := Option.ne_none_iff_exists'.1 hne
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, mem_movT.2 ⟨htL, s, hp⟩⟩
  unfold nMoves
  calc ((Finset.range L).filter (fun t => o t ≠ none)).card
      ≤ (Finset.univ.biUnion (fun z : Fin k => movT o L z)).card := Finset.card_le_card hsub
    _ ≤ ∑ z : Fin k, (movT o L z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z : Fin k, m ^ a * G := Finset.sum_le_sum (fun z _ =>
        (orbit_split_moves hI hsh z a r (fun t ht hm => hr t z ht hm)).trans
          (Nat.mul_le_mul_left _ (hG z)))
    _ = k * (m ^ a * G) := by simp

end Split

end ZeroPlayer
end MX
