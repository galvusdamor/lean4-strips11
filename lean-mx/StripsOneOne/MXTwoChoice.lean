import StripsOneOne.MXRoundDelete
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Ring

/-!
# Two choice tokens over cycle tokens: cycle-restricted round deletion (HANDOFF.md §47)

Two *choice tokens* `X ≠ Y` with arbitrary digraphs; every other token is a cycle token.  A state
is *rigid* (`Rig`) if entries of rigid states differ by at most `κ` on every window; all states of
cycle tokens are rigid, and a state twinned to a rigid state is rigid.  *Cuts* are times right
after a move of `X` at which both choice tokens sit on rigid states.  If few cuts bound the prefix
(`hpre`) and a rarely entered state bounds the tail (`htail`), the whole run is bounded
(`two_choice_bound`).

**The parked-twin map.**  At a time `T`, let `f := ptw I (conf T)` send each token to the owner of
the twin of its state (to itself if the state is untwinned).  Park the set `K` of all periodic
points of `f` (`round_delete_set`): `K` is closed under `f`, and `f` is injective on `K`
(`cpred_apply`), so every token `F ∈ K` is the owner of the twin of the parked state of exactly
one token of `K`, its cycle predecessor `cpred f F`.  Hence **a choice token on `K` needs cover for
one state only**, `sTw I (conf T) F`, the twin of its predecessor's state, however many lobes its
digraph has.  Cycle tokens get cover from `cyc_cover`.

**Keys.**  The key of a cut `T` (`tcKey`) consists of the positions of `X` and `Y`, the two states
`s_X = sTw … X`, `s_Y = sTw … Y`, the differences `d_F = N(p_F) − N(s_F)` and the difference
`e = N(p_X) − N(p_Y)` of entry counts on `[0, T)`.  All three differences lie in `[−κ, κ]` by
rigidity (`tcKey_mem`), so keys take at most `m⁴ (2κ + 1)³` values.

**Equal keys** (`eqKey_tail`).  Let cuts `T < T'` share a key and `r ≥ 1` be the number of entries
of `X` into `p_X` on `[T, T')`.  Then `Y` enters `p_Y` and each choice token `F` enters `s_F`
exactly `r` times on `[T, T')`.  Either `X` enters `p_X` at most `κ` times after `T'` (then the
tail from `T'` is short by `htail`), or every cycle token re-enters its state at least `r` times
after `T` (by rigidity).  In the latter case park the choice tokens of `K` on `[T, T')` (they stay
after their `r`-th return since the count is exact) and every cycle token of `K` up to its `r`-th
return; `round_delete_set` gives a contradiction.  No case distinction on the shape of the cycles
of `f` is needed: `K` is never empty, and every token of `K` moves inside its window.

**Counting** (`two_choice_bound_of`).  Among the first `N₀ + 1` cuts two share a key; before the
later one the run is short by `hpre`, after it by `htail`.
-/

namespace MX

variable {k m : ℕ}

/-! ### Periodic points of a map -/

section Periodic

open Function

variable {α : Type*} {f : α → α}

/-- The predecessor of a periodic point on its cycle. -/
noncomputable def cpred (f : α → α) (x : α) : α := f^[minimalPeriod f x - 1] x

lemma apply_cpred {x : α} (hx : x ∈ periodicPts f) : f (cpred f x) = x := by
  have h0 := minimalPeriod_pos_of_mem_periodicPts hx
  unfold cpred
  rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one,
    show minimalPeriod f x - 1 + 1 = minimalPeriod f x by omega]
  exact iterate_minimalPeriod

lemma cpred_mem {x : α} (hx : x ∈ periodicPts f) : cpred f x ∈ periodicPts f :=
  mk_mem_periodicPts (minimalPeriod_pos_of_mem_periodicPts hx)
    ((isPeriodicPt_minimalPeriod f x).apply_iterate _)

lemma apply_mem_periodicPts {z : α} (hz : z ∈ periodicPts f) : f z ∈ periodicPts f := by
  obtain ⟨n, hn, hp⟩ := hz
  exact mk_mem_periodicPts hn hp.apply

/-- `f` is injective on its periodic points: the cycle predecessor of `f z` is `z`. -/
lemma cpred_apply {z : α} (hz : z ∈ periodicPts f) : cpred f (f z) = z := by
  have hfz := apply_mem_periodicPts hz
  obtain ⟨n, hn, hp⟩ := hz
  obtain ⟨n', hn', hp'⟩ := cpred_mem hfz
  exact hp'.eq_of_apply_eq hp hn' hn (apply_cpred hfz)

/-- A self-map of `Fin k` with `k ≥ 1` has a periodic point. -/
lemma exists_mem_periodicPts (f : Fin k → Fin k) (x : Fin k) : ∃ y, y ∈ periodicPts f := by
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (k + 1)) (t := (Finset.univ : Finset (Fin k)))
    (f := fun n => f^[n] x) (by simp) (fun _ _ => Finset.mem_univ _)
  have key : ∀ i j, i < j → f^[i] x = f^[j] x → ∃ y, y ∈ periodicPts f := by
    intro i j hlt he
    refine ⟨f^[i] x, mk_mem_periodicPts (n := j - i) (by omega) ?_⟩
    show f^[j - i] (f^[i] x) = f^[i] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact he.symm
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h he
  · exact key j i h he.symm

end Periodic

/-! ### The parked-twin map and the cover state of a choice token -/

/-- The parked-twin map of a configuration: a token points to the owner of the twin of its
state (to itself if the state is untwinned). -/
noncomputable def ptw (I : Inst k m) (c : Conf k m) (z : Fin k) : Fin k :=
  match I.twin (c z) with
  | some s' => I.owner s'
  | none => z

lemma ptw_of_twin {I : Inst k m} {c : Conf k m} {z : Fin k} {s' : Fin m}
    (h : I.twin (c z) = some s') : ptw I c z = I.owner s' := by
  simp [ptw, h]

open Classical in
/-- The cover state of a token `F`: if `F` lies on a cycle of the parked-twin map, the twin of the
state of its cycle predecessor; otherwise (and as a dummy) its own state. -/
noncomputable def sTw (I : Inst k m) (c : Conf k m) (F : Fin k) : Fin m :=
  if F ∈ Function.periodicPts (ptw I c) then (I.twin (c (cpred (ptw I c) F))).getD (c F)
  else c F

/-- The twin of the state of a periodic token `z` is the cover state of its owner. -/
lemma sTw_eq {I : Inst k m} {c : Conf k m} {z : Fin k} {s' : Fin m}
    (hz : z ∈ Function.periodicPts (ptw I c)) (h : I.twin (c z) = some s') :
    sTw I c (I.owner s') = s' := by
  have hf : ptw I c z = I.owner s' := ptw_of_twin h
  have hF : I.owner s' ∈ Function.periodicPts (ptw I c) := hf ▸ apply_mem_periodicPts hz
  have hp : cpred (ptw I c) (I.owner s') = z := by rw [← hf]; exact cpred_apply hz
  simp [sTw, hF, hp, h]

/-- Cover states are rigid if all current states are. -/
lemma sTw_rig {I : Inst k m} (hI : I.SymmTwin) {Rig : Fin m → Prop}
    (hclosed : ∀ s s', I.twin s = some s' → Rig s' → Rig s) {c : Conf k m}
    (hall : ∀ z, Rig (c z)) (F : Fin k) : Rig (sTw I c F) := by
  unfold sTw
  split_ifs
  · cases ht : I.twin (c (cpred (ptw I c) F)) with
    | none => simpa using hall F
    | some s' => simpa using hclosed s' _ (hI _ _ ht) (hall _)
  · exact hall F

/-! ### Keys -/

/-- The key of a time `t`: the positions of `X` and `Y`, their cover states, the differences of
entry counts (on `[0, t)`) between position and cover state, and between the two positions. -/
noncomputable def tcKey (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (X Y : Fin k) (t : ℕ) : Fin m × Fin m × Fin m × Fin m × ℤ × ℤ × ℤ :=
  (conf t X, conf t Y, sTw I (conf t) X, sTw I (conf t) Y,
    (nEnt o X (conf t X) 0 t : ℤ) -
      nEnt o (I.owner (sTw I (conf t) X)) (sTw I (conf t) X) 0 t,
    (nEnt o Y (conf t Y) 0 t : ℤ) -
      nEnt o (I.owner (sTw I (conf t) Y)) (sTw I (conf t) Y) 0 t,
    (nEnt o X (conf t X) 0 t : ℤ) - nEnt o Y (conf t Y) 0 t)

/-- The range of the keys. -/
noncomputable def tcKeySet (κ : ℕ) : Finset (Fin m × Fin m × Fin m × Fin m × ℤ × ℤ × ℤ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ
    Finset.Icc (-(κ : ℤ)) κ ×ˢ Finset.Icc (-(κ : ℤ)) κ ×ˢ Finset.Icc (-(κ : ℤ)) κ

lemma card_tcKeySet (κ : ℕ) : (tcKeySet (m := m) κ).card = m ^ 4 * (2 * κ + 1) ^ 3 := by
  simp only [tcKeySet, Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have e : ((κ : ℤ) + 1 - -(κ : ℤ)).toNat = 2 * κ + 1 := by omega
  rw [e]
  ring

/-- At a time at which every token sits on a rigid state, the key lies in the key range. -/
lemma tcKey_mem {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (hown : ∀ t z, I.owner (conf t z) = z)
    {X Y : Fin k} (Rig : Fin m → Prop) {κ : ℕ}
    (hrig : ∀ s s', Rig s → Rig s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (hclosed : ∀ s s', I.twin s = some s' → Rig s' → Rig s) {T : ℕ} (hTL : T ≤ L)
    (hall : ∀ z, Rig (conf T z)) : tcKey I conf o X Y T ∈ tcKeySet (m := m) κ := by
  have hsX := sTw_rig hI hclosed hall X
  have hsY := sTw_rig hI hclosed hall Y
  have a1 := hrig _ _ (hall X) hsX 0 T hTL
  have a2 := hrig _ _ hsX (hall X) 0 T hTL
  have a3 := hrig _ _ (hall Y) hsY 0 T hTL
  have a4 := hrig _ _ hsY (hall Y) 0 T hTL
  have a5 := hrig _ _ (hall X) (hall Y) 0 T hTL
  have a6 := hrig _ _ (hall Y) (hall X) 0 T hTL
  simp only [hown] at a1 a2 a3 a4 a5 a6
  simp only [tcKey, tcKeySet, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  omega

/-! ### Equal keys -/

/-- **Equal keys.**  Let `T < T'` be times with the same key, `X` rigid at `T`, and `T'` right
after a move of `X`.  Then the tail from `T'` is short.  Otherwise `round_delete_set`, with all
periodic points of the parked-twin map at `T` parked, contradicts minimality. -/
theorem eqKey_tail {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X Y : Fin k} {nxt : Fin k → Fin m → Fin m}
    (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z))
    (Rig : Fin m → Prop) {κ : ℕ}
    (hrig : ∀ s s', Rig s → Rig s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (hRC : ∀ s, I.owner s ≠ X → I.owner s ≠ Y → Rig s) {B₂ : ℕ}
    (htail : ∀ T s, T ≤ L → nEnt o (I.owner s) s T L ≤ κ → nMoves o L ≤ nMoves o T + B₂)
    {T T' : ℕ} (hTT : T < T') (hT'L : T' ≤ L) (hXrig : Rig (conf T X))
    (hmv : ∃ s, o (T' - 1) = some (X, s))
    (hkey : tcKey I conf o X Y T = tcKey I conf o X Y T') :
    nMoves o L ≤ nMoves o T' + B₂ := by
  classical
  simp only [tcKey, Prod.mk.injEq] at hkey
  obtain ⟨hpX, hpY, hsX, hsY, hdX, hdY, he⟩ := hkey
  simp only [← hpX, ← hpY, ← hsX, ← hsY] at hdX hdY he
  -- counts on `[T, T')`
  have sp : ∀ z s, nEnt o z s 0 T' = nEnt o z s 0 T + nEnt o z s T T' :=
    fun z s => nEnt_split o z s (Nat.zero_le T) hTT.le
  have spX := sp X (conf T X)
  have spY := sp Y (conf T Y)
  have spsX := sp (I.owner (sTw I (conf T) X)) (sTw I (conf T) X)
  have spsY := sp (I.owner (sTw I (conf T) Y)) (sTw I (conf T) Y)
  set r := nEnt o X (conf T X) T T' with hrdef
  have hrY : nEnt o Y (conf T Y) T T' = r := by omega
  have hrsX : nEnt o (I.owner (sTw I (conf T) X)) (sTw I (conf T) X) T T' = r := by omega
  have hrsY : nEnt o (I.owner (sTw I (conf T) Y)) (sTw I (conf T) Y) T T' = r := by omega
  -- `r ≥ 1`: the move of `X` at `T' - 1`
  have hr1 : 1 ≤ r := by
    obtain ⟨s, hos⟩ := hmv
    have hm := h.1 (T' - 1) (by omega)
    rw [hos] at hm
    have hc : conf T' X = s := by
      rw [show T' = T' - 1 + 1 by omega, hm.2, Function.update_self]
    rw [← hpX] at hc
    rw [← hc] at hos
    have hmem : T' - 1 ∈ entSet o X (conf T X) T T' := by
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hos⟩
    exact Finset.card_pos.2 ⟨_, hmem⟩
  -- a rarely entered position of `X` after `T'` bounds the tail
  by_cases htl : nEnt o X (conf T X) T' L ≤ κ
  · exact htail T' (conf T' X) hT'L (by rw [hown, ← hpX]; exact htl)
  push Not at htl
  exfalso
  set f := ptw I (conf T) with hfdef
  set K : Finset (Fin k) := Finset.univ.filter (fun z => z ∈ Function.periodicPts f) with hKdef
  have hmemK : ∀ z, z ∈ K ↔ z ∈ Function.periodicPts f := by
    intro z; simp [hKdef]
  -- windows of the choice tokens: `[T, T')`
  have hchoice : ∀ F, conf T' F = conf T F → nEnt o F (conf T F) T T' = r →
      nEnt o (I.owner (sTw I (conf T) F)) (sTw I (conf T) F) T T' = r →
      ∃ Rz, Rz ≤ L ∧ conf Rz F = conf T F ∧ r ≤ nEnt o F (conf T F) T Rz ∧
        (∀ t, T ≤ t → t < Rz → r ≤ nEnt o F (conf T F) T t → conf t F = conf T F) ∧
        (∀ z' ∈ K, ∀ s', I.twin (conf T z') = some s' → I.owner s' = F →
          r ≤ nEnt o F s' T Rz) := by
    intro F h1 h2 h3
    refine ⟨T', hT'L, h1, h2.ge, ?_, ?_⟩
    · intro t ht1 ht2 hn
      by_contra hne
      obtain ⟨u, hu1, hu2, hou⟩ := exists_entry h.1 (z := F) (s := conf T F) (a := t) (b := T')
        hT'L hne h1 ht2.le
      have hsplit := nEnt_split o F (conf T F) (a := T) (b := t) (c := T') ht1 ht2.le
      have hpos : 1 ≤ nEnt o F (conf T F) t T' := by
        have : u ∈ entSet o F (conf T F) t T' := by
          simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨hu1, hu2⟩, hou⟩
        exact Finset.card_pos.2 ⟨u, this⟩
      omega
    · intro z' hz' s' htw hs'
      have hst := sTw_eq ((hmemK z').1 hz') htw
      rw [hs'] at hst
      rw [hst, hs'] at h3
      omega
  -- windows of the cycle tokens: up to the `r`-th return
  have hcycw : ∀ z, z ≠ X → z ≠ Y →
      ∃ Rz, Rz ≤ L ∧ conf Rz z = conf T z ∧ r ≤ nEnt o z (conf T z) T Rz ∧
        (∀ t, T ≤ t → t < Rz → r ≤ nEnt o z (conf T z) T t → conf t z = conf T z) ∧
        (∀ z' ∈ K, ∀ s', I.twin (conf T z') = some s' → I.owner s' = z →
          r ≤ nEnt o z s' T Rz) := by
    intro z hzX hzY
    have hrz : r ≤ nEnt o z (conf T z) T L := by
      have h1 := hrig (conf T X) (conf T z) hXrig
        (hRC _ (by rw [hown]; exact hzX) (by rw [hown]; exact hzY)) T L le_rfl
      simp only [hown] at h1
      have h2 := nEnt_split o X (conf T X) (a := T) (b := T') (c := L) hTT.le hT'L
      omega
    obtain ⟨Rz, -, hRzL, hRzr, hRzc, hRzmin⟩ := exists_rth_entry h.1 (z := z) (p := conf T z)
      (a := T) hr1 le_rfl hrz
    refine ⟨Rz, hRzL, hRzc, hRzr, fun t _ ht hn => absurd hn (by have := hRzmin t ht; omega), ?_⟩
    intro z' _ s' htw hs'
    have hzz : z' ≠ z := by
      have := hnoself _ _ htw
      rw [hs', hown] at this
      exact Ne.symm this
    exact cyc_cover h.1 hown (hcyc z hzX hzY) hs' r T Rz hRzL
      (fun e => hval T z' z hzz (htw.trans (congrArg some e))) hRzr
  have hRex : ∀ z, ∃ Rz, z ∈ K → (Rz ≤ L ∧ conf Rz z = conf T z ∧
      r ≤ nEnt o z (conf T z) T Rz ∧
      (∀ t, T ≤ t → t < Rz → r ≤ nEnt o z (conf T z) T t → conf t z = conf T z) ∧
      (∀ z' ∈ K, ∀ s', I.twin (conf T z') = some s' → I.owner s' = z →
        r ≤ nEnt o z s' T Rz)) := by
    intro z
    by_cases hzX : z = X
    · rw [hzX]
      obtain ⟨Rz, hRz⟩ := hchoice X hpX.symm rfl hrsX
      exact ⟨Rz, fun _ => hRz⟩
    by_cases hzY : z = Y
    · rw [hzY]
      obtain ⟨Rz, hRz⟩ := hchoice Y hpY.symm hrY hrsY
      exact ⟨Rz, fun _ => hRz⟩
    obtain ⟨Rz, hRz⟩ := hcycw z hzX hzY
    exact ⟨Rz, fun _ => hRz⟩
  choose R hR using hRex
  -- some token of `K` moves inside its window
  obtain ⟨z₀, hz₀⟩ := exists_mem_periodicPts f X
  have hz₀K : z₀ ∈ K := (hmemK z₀).2 hz₀
  obtain ⟨τ, hτ⟩ := Finset.card_pos.1 (lt_of_lt_of_le hr1 (hR z₀ hz₀K).2.2.1)
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hτ
  refine round_delete_set hI h hown K (fun _ => r) R
    (fun z hz => ⟨(hR z hz).1, (hR z hz).2.1⟩) (fun z hz => (hR z hz).2.2.2.1) ?_ hz₀K
    hτ.1.1 hτ.1.2 hτ.2
  intro z hz s' htw
  have hoK : I.owner s' ∈ K := by
    rw [hmemK, ← ptw_of_twin htw]
    exact apply_mem_periodicPts ((hmemK z).1 hz)
  exact ⟨hoK, (hR _ hoK).2.2.2.2 z hz s' htw rfl⟩

/-! ### Counting cuts -/

/-- Cuts up to `T + 1` are at most one more than cuts up to `T`. -/
lemma card_cuts_succ (Cut : ℕ → Prop) [DecidablePred Cut] (T : ℕ) :
    ((Finset.range (T + 1 + 1)).filter Cut).card ≤
      ((Finset.range (T + 1)).filter Cut).card + 1 := by
  rw [Finset.range_add_one (n := T + 1), Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_le _ _
  · omega

/-- **Two choice tokens over cycle tokens**, for any key budget `N₀ ≥ m⁴ (2κ + 1)³`.  See the
module docstring. -/
theorem two_choice_bound_of {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X Y : Fin k} {nxt : Fin k → Fin m → Fin m}
    (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z))
    (Rig : Fin m → Prop) {κ : ℕ}
    (hrig : ∀ s s', Rig s → Rig s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (hRC : ∀ s, I.owner s ≠ X → I.owner s ≠ Y → Rig s)
    (hclosed : ∀ s s', I.twin s = some s' → Rig s' → Rig s)
    (Cut : ℕ → Prop) [DecidablePred Cut]
    (hcut : ∀ t, Cut t → 1 ≤ t ∧ t ≤ L ∧ (∃ s, o (t - 1) = some (X, s)) ∧
      Rig (conf t X) ∧ Rig (conf t Y))
    (B₁ : ℕ → ℕ) (B₂ : ℕ)
    (hpre : ∀ T n, T ≤ L → ((Finset.range (T + 1)).filter Cut).card ≤ n → nMoves o T ≤ B₁ n)
    (htail : ∀ T s, T ≤ L → nEnt o (I.owner s) s T L ≤ κ → nMoves o L ≤ nMoves o T + B₂)
    {N₀ : ℕ} (hN₀ : m ^ 4 * (2 * κ + 1) ^ 3 ≤ N₀) :
    nMoves o L ≤ B₁ (N₀ + 1) + B₂ := by
  -- few cuts: the whole run is short
  by_cases hfew : ((Finset.range (L + 1)).filter Cut).card ≤ N₀ + 1
  · have := hpre L (N₀ + 1) le_rfl hfew
    omega
  push Not at hfew
  -- `T₀`: the first time with `N₀ + 1` cuts up to it
  have hP : ∃ T, N₀ + 1 ≤ ((Finset.range (T + 1)).filter Cut).card := ⟨L, hfew.le⟩
  set T₀ := Nat.find hP with hT₀def
  have hT₀spec : N₀ + 1 ≤ ((Finset.range (T₀ + 1)).filter Cut).card := Nat.find_spec hP
  have hT₀L : T₀ ≤ L := Nat.find_min' hP hfew.le
  have hT₀card : ((Finset.range (T₀ + 1)).filter Cut).card ≤ N₀ + 1 := by
    rcases Nat.eq_zero_or_pos T₀ with h0 | hpos
    · rw [h0]
      have := Finset.card_filter_le (Finset.range (0 + 1)) Cut
      simp only [Finset.card_range] at this
      omega
    · have hlt := Nat.find_min hP (show T₀ - 1 < T₀ by omega)
      have hs := card_cuts_succ Cut (T₀ - 1)
      rw [show T₀ - 1 + 1 = T₀ by omega] at hs hlt
      omega
  have hpreT₀ := hpre T₀ (N₀ + 1) hT₀L hT₀card
  -- two cuts up to `T₀` with the same key
  have hmem : ∀ τ ∈ (Finset.range (T₀ + 1)).filter Cut, τ ≤ T₀ ∧ Cut τ := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_range] at hτ
    exact ⟨by omega, hτ.2⟩
  have hall : ∀ τ, Cut τ → ∀ z, Rig (conf τ z) := by
    intro τ hτ z
    obtain ⟨-, -, -, hRX, hRY⟩ := hcut τ hτ
    by_cases hzX : z = X
    · rw [hzX]; exact hRX
    by_cases hzY : z = Y
    · rw [hzY]; exact hRY
    exact hRC _ (by rw [hown]; exact hzX) (by rw [hown]; exact hzY)
  obtain ⟨τa, hτa, τb, hτb, hne, hkey⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.range (T₀ + 1)).filter Cut) (t := tcKeySet (m := m) κ)
    (f := fun τ => tcKey I conf o X Y τ) (by rw [card_tcKeySet]; omega)
    (fun τ hτ => tcKey_mem hI hown Rig hrig hclosed (hcut τ (hmem τ hτ).2).2.1
      (hall τ (hmem τ hτ).2))
  obtain ⟨τ₁, τ₂, h12, hτ₁, hτ₂, hk⟩ : ∃ τ₁ τ₂, τ₁ < τ₂ ∧
      τ₁ ∈ (Finset.range (T₀ + 1)).filter Cut ∧ τ₂ ∈ (Finset.range (T₀ + 1)).filter Cut ∧
      tcKey I conf o X Y τ₁ = tcKey I conf o X Y τ₂ := by
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact ⟨τa, τb, h', hτa, hτb, hkey⟩
    · exact ⟨τb, τa, h', hτb, hτa, hkey.symm⟩
  obtain ⟨hτ₁T, hc₁⟩ := hmem τ₁ hτ₁
  obtain ⟨hτ₂T, hc₂⟩ := hmem τ₂ hτ₂
  obtain ⟨-, -, -, hX₁, -⟩ := hcut τ₁ hc₁
  obtain ⟨-, hτ₂L, hmv₂, -, -⟩ := hcut τ₂ hc₂
  have htl := eqKey_tail hI hnoself h hown hval hcyc Rig hrig hRC htail h12 hτ₂L hX₁ hmv₂ hk
  have hmono := nMoves_mono o hτ₂T
  omega

/-- **Two choice tokens over cycle tokens.**  With `X`, `Y` the only non-cycle tokens, rigid
states closed under twins, and cuts after moves of `X` at rigid positions: if few cuts give a
short prefix (`hpre`) and a rarely entered state a short tail (`htail`), a cheapest run has at
most `B₁ (m⁴ · 4 · (2κ + 1)³ + 1) + B₂` moves.  Only one cover state is needed per choice token
on a cycle of the parked-twin map, so the number of lobes of the choice tokens does not matter. -/
theorem two_choice_bound {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X Y : Fin k} (hXY : X ≠ Y) {nxt : Fin k → Fin m → Fin m}
    (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z))
    (Rig : Fin m → Prop) {κ : ℕ}
    (hrig : ∀ s s', Rig s → Rig s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (hRC : ∀ s, I.owner s ≠ X → I.owner s ≠ Y → Rig s)
    (hclosed : ∀ s s', I.twin s = some s' → Rig s' → Rig s)
    (Cut : ℕ → Prop) [DecidablePred Cut]
    (hcut : ∀ t, Cut t → 1 ≤ t ∧ t ≤ L ∧ (∃ s, o (t - 1) = some (X, s)) ∧
      Rig (conf t X) ∧ Rig (conf t Y))
    (B₁ : ℕ → ℕ) (B₂ : ℕ)
    (hpre : ∀ T n, T ≤ L → ((Finset.range (T + 1)).filter Cut).card ≤ n → nMoves o T ≤ B₁ n)
    (htail : ∀ T s, T ≤ L → nEnt o (I.owner s) s T L ≤ κ → nMoves o L ≤ nMoves o T + B₂) :
    nMoves o L ≤ B₁ (m ^ 4 * 4 * (2 * κ + 1) ^ 3 + 1) + B₂ := by
  have _ := hXY  -- `X ≠ Y` is not needed
  exact two_choice_bound_of hI hnoself h hown hval hcyc Rig hrig hRC hclosed Cut hcut B₁ B₂ hpre
    htail (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by norm_num)))

end MX
