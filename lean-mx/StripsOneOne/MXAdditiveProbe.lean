import StripsOneOne.MXCount

/-!
# Deletion-free runs: what deletion arguments can and cannot prove (additive-accounting probe)

All shortcuts used for MX so far (`return_lemma`, `nEnt_twin_le`, `anchor_vis`, `round_delete`,
`round_delete_set'`, `closed_no_repeat`, the key arguments of `MXManyChoice.lean`) use cheapness
only through `blocked_of_shortest`: *no window family of `window_delete` with a deleted move gives a
valid run.*  Call such runs **deletion-free** (`DelFree`).  Cheapest runs are deletion-free
(`IsShortest.delFree`), but not conversely: the paper theorem accompanying this file (the twisted
doubling chain, see the report of 2026-11-03) gives deletion-free runs of length `≥ 2^(K+2)` with
`k = 2K + 2` tokens and `m = 8K + 6` states.  So no argument that uses cheapness only in this form can
give a polynomial bound, and in particular no additive accounting built from round deletions can.

This file formalises the general part of that theorem: deletion-freeness of a run reduces to its
*return property* plus the exclusion of mutually covering window pairs.

* `DelFree`, `IsShortest.delFree`.
* `RetProp`: whenever a token is on the same state at times `a < b` and moves in between, *another*
  token enters the twin of that state in `[a, b)`.  `DelFree.retProp`: deletion-free runs have it
  (single-token windows).
* `Covers`: the `hfree` condition of `window_delete` (no remaining move enters the twin of a
  parked state during its window).
* **`req_moves`** (requirement propagation): in a run with the return property, if a window family
  covers and `z ∈ K` moves in its window, then the owner `u` of the twin of `z`'s parked state lies in
  `K`, is different from `z`, and moves in its window too.  So every valid family contains an
  infinite forward chain of moving tokens under the (staggered) parked-twin map, hence a cycle.
* **`lockPair_false`** (single-lock pairs never delete): two tokens parked on the two states of one
  twin pair, with mutually covering windows and a move inside one of them, contradict the return
  property.  No validity and no ordering of the windows is needed.
* **`delFree_of_levels`**: if the twin graph of the tokens is a path (an injective level function
  that changes by exactly `1` along twins of different owners), the run has the return property,
  and no two adjacent tokens admit a mutually covering pair of windows across *two different* twin
  pairs, then the run is deletion-free.  (Proof: by `req_moves` a covering family yields an infinite
  chain of moving tokens with level steps `±1`; if it never returns after two steps the levels are
  strictly monotone, which is impossible on finitely many tokens; a 2-cycle is excluded by
  `lockPair_false` or by the hypothesis.)
* **`twistPair_fwd_false`, `twistPair_bwd_false`**: two tokens parked across two different twin
  pairs (a closed configuration of a two-token ring) cannot have mutually covering windows if the
  two parked states are never occupied together and the run follows the *forward* (resp.
  *backward*) order pattern, the two orientations of a nonzero twist.
* **`delFree_of_twisted`**: return property + path-shaped twin graph + a forward or backward pattern
  for every two-lock pair ⇒ deletion-free.

**What is paper only.**  The explicit twisted doubling chain (instance `Ch_K`, nested schedule,
verification of the return property, of the path levels and of the forward/backward patterns) is
in the report; `delFree_of_twisted` then gives its deletion-freeness.
-/

namespace MX

variable {k m : ℕ}

/-! ### Deletion-freeness and the return property -/

/-- **Deletion-freeness.**  Every window family (as in `window_delete`) with a deleted move has a
blocked remaining move, i.e. no window deletion yields a valid run. -/
def DelFree (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    Prop :=
  IsRun I conf o L ∧ ∀ (K : Finset (Fin k)) (T₀ R : Fin k → ℕ),
    (∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T₀ z) z) →
    ∀ t₀, t₀ < L → ∀ i₀ s₀, o t₀ = some (i₀, s₀) → (i₀ ∈ K ∧ T₀ i₀ ≤ t₀ ∧ t₀ < R i₀) →
    ∃ t < L, ∃ i s, o t = some (i, s) ∧ ¬ (i ∈ K ∧ T₀ i ≤ t ∧ t < R i) ∧
      ∃ z ∈ K, z ≠ i ∧ T₀ z ≤ t ∧ t < R z ∧ I.twin s = some (conf (T₀ z) z)

/-- Cheapest runs are deletion-free. -/
theorem IsShortest.delFree {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) :
    DelFree I conf o L :=
  ⟨h.1, fun K T₀ R hw _ ht₀ _ _ hot hdel => blocked_of_shortest h K T₀ R hw ht₀ hot hdel⟩

/-- **The return property**: if a token is on the same state at times `a < b` and moves in
between, another token enters the twin of that state in `[a, b)`. -/
def RetProp (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    Prop :=
  ∀ z a b, b ≤ L → conf b z = conf a z → ∀ t₀, a ≤ t₀ → t₀ < b → ∀ s₀, o t₀ = some (z, s₀) →
    ∃ t, a ≤ t ∧ t < b ∧ ∃ i s, o t = some (i, s) ∧ i ≠ z ∧ I.twin s = some (conf a z)

/-- Deletion-free runs have the return property (single-token windows). -/
theorem DelFree.retProp {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : DelFree I conf o L) : RetProp I conf o L := by
  intro z a b hb hab t₀ h1 h2 s₀ hot
  obtain ⟨t, -, i, s, hot', -, z', hz', hzi, h3, h4, htw⟩ :=
    h.2 {z} (fun _ => a) (fun _ => b)
      (fun z' hz' => by rw [Finset.mem_singleton] at hz'; subst hz'; exact ⟨hb, hab⟩)
      t₀ (by omega) z s₀ hot ⟨Finset.mem_singleton_self z, h1, h2⟩
  rw [Finset.mem_singleton] at hz'
  subst hz'
  exact ⟨t, h3, h4, i, s, hot', Ne.symm hzi, htw⟩

/-- Cheapest runs have the return property. -/
theorem IsShortest.retProp {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) : RetProp I conf o L :=
  h.delFree.retProp

/-- The `hfree` condition of `window_delete`: no remaining move enters the twin of a parked state
during the window of the parked token. -/
def Covers (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (K : Finset (Fin k)) (T₀ R : Fin k → ℕ) : Prop :=
  ∀ t < L, ∀ i s, o t = some (i, s) → ¬ (i ∈ K ∧ T₀ i ≤ t ∧ t < R i) →
    ∀ z ∈ K, z ≠ i → T₀ z ≤ t → t < R z → I.twin s ≠ some (conf (T₀ z) z)

/-- Token `z` moves in `[a, b)`. -/
def MovesIn (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (a b : ℕ) : Prop :=
  ∃ t, a ≤ t ∧ t < b ∧ ∃ s, o t = some (z, s)

/-- A deletion-free run is exactly a run in which no covering window family has a deleted move. -/
theorem delFree_iff {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) :
    DelFree I conf o L ↔ ∀ (K : Finset (Fin k)) (T₀ R : Fin k → ℕ),
      (∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T₀ z) z) → Covers I conf o L K T₀ R →
      ∀ z ∈ K, ¬ MovesIn o z (T₀ z) (R z) := by
  constructor
  · rintro ⟨-, hd⟩ K T₀ R hw hcov z hz ⟨t₀, h1, h2, s₀, hot⟩
    obtain ⟨t, htL, i, s, hot', hnd, z', hz', hzi, h3, h4, htw⟩ :=
      hd K T₀ R hw t₀ (lt_of_lt_of_le h2 (hw z hz).1) z s₀ hot ⟨hz, h1, h2⟩
    exact hcov t htL i s hot' hnd z' hz' hzi h3 h4 htw
  · intro hd
    refine ⟨h, fun K T₀ R hw t₀ _ i₀ s₀ hot hdel => ?_⟩
    by_contra hno
    apply hd K T₀ R hw ?_ i₀ hdel.1 ⟨t₀, hdel.2.1, hdel.2.2, s₀, hot⟩
    intro t htL i s hot' hnd z hz hzi h3 h4 htw
    exact hno ⟨t, htL, i, s, hot', hnd, z, hz, hzi, h3, h4, htw⟩

/-! ### Requirement propagation -/

/-- The witness of the return property is the owner of the twin, entering the twin. -/
lemma ret_twin {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {z : Fin k} {a b t₀ : ℕ} {s₀ : Fin m} (hb : b ≤ L) (hab : conf b z = conf a z) (h1 : a ≤ t₀)
    (h2 : t₀ < b) (hot : o t₀ = some (z, s₀)) :
    ∃ s', I.twin (conf a z) = some s' ∧ I.owner s' ≠ z ∧
      ∃ t, a ≤ t ∧ t < b ∧ o t = some (I.owner s', s') := by
  obtain ⟨t, ht1, ht2, i, s, hot', hiz, htw⟩ := hret z a b hb hab t₀ h1 h2 s₀ hot
  have hmv := h t (by omega)
  rw [hot'] at hmv
  have hown : I.owner s = i := hmv.1.2.1
  refine ⟨s, hI _ _ htw, by rw [hown]; exact hiz, t, ht1, ht2, by rw [hown]; exact hot'⟩

/-- **Requirement propagation.**  Let a window family cover (`Covers`) in a run with the return
property.  If `z ∈ K` moves in its window, then the owner of the twin of its parked state is a
different token of `K` that moves in its own window. -/
theorem req_moves {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {K : Finset (Fin k)} {T₀ R : Fin k → ℕ} (hw : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T₀ z) z)
    (hcov : Covers I conf o L K T₀ R) {z : Fin k} (hz : z ∈ K) (hmz : MovesIn o z (T₀ z) (R z)) :
    ∃ s', I.twin (conf (T₀ z) z) = some s' ∧ I.owner s' ≠ z ∧ I.owner s' ∈ K ∧
      MovesIn o (I.owner s') (T₀ (I.owner s')) (R (I.owner s')) := by
  obtain ⟨t₀, h1, h2, s₀, hot⟩ := hmz
  obtain ⟨s', htw, hne, t, ht1, ht2, hot'⟩ :=
    ret_twin hI h hret (hw z hz).1 (hw z hz).2 h1 h2 hot
  have htL : t < L := lt_of_lt_of_le ht2 (hw z hz).1
  have hdel : I.owner s' ∈ K ∧ T₀ (I.owner s') ≤ t ∧ t < R (I.owner s') := by
    by_contra hc
    exact hcov t htL _ s' hot' hc z hz (Ne.symm hne) ht1 ht2 (hI _ _ htw)
  exact ⟨s', htw, hne, hdel.1, t, hdel.2.1, hdel.2.2, s', hot'⟩

/-! ### Single-lock pairs never delete -/

/-- **Single-lock pairs.**  Let `a ≠ b` be parked on the two states `sa`, `sb` of one twin pair,
`a` on `[Ta, Ra)` (back on `sa` at `Ra`, with a move inside) and `b` from `Tb` on (on `sb` at
`Tb`), with mutually covering windows: every entry of `b` into `sb` during `a`'s window lies in
`b`'s window and vice versa.  Then the return property fails.

Proof: let `e` be the first entry of `b` into `sb` in `a`'s window (it exists by the return
property for `a`).  It lies in `b`'s window, so `b` returns to `sb` at `e`, and the return property
for `b` gives an entry `t' < e` of `a` into `sa` in `b`'s window, hence in `a`'s window.  Then `a`
returns to `sa` at `t'`, and the return property for `a` gives an entry of `b` into `sb` before
`t'`, contradicting the choice of `e`. -/
theorem lockPair_false {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {a b : Fin k} {sa sb : Fin m} (hab : a ≠ b) (htw : I.twin sa = some sb)
    (hoa : I.owner sa = a) (hob : I.owner sb = b)
    {Ta Ra Tb Rb : ℕ} (hRa : Ra ≤ L) (hRb : Rb ≤ L) (hTa : conf Ta a = sa) (hRa' : conf Ra a = sa)
    (hTb : conf Tb b = sb) (hma : MovesIn o a Ta Ra)
    (hca : ∀ t, Ta ≤ t → t < Ra → o t = some (b, sb) → Tb ≤ t ∧ t < Rb)
    (hcb : ∀ t, Tb ≤ t → t < Rb → o t = some (a, sa) → Ta ≤ t ∧ t < Ra) : False := by
  classical
  have htw' : I.twin sb = some sa := hI _ _ htw
  -- an entry of `b` into `sb` in `a`'s window
  obtain ⟨t₀, h1, h2, x, hox⟩ := hma
  have hP : ∃ t, Ta ≤ t ∧ t < Ra ∧ o t = some (b, sb) := by
    obtain ⟨s', hs', -, t, ht1, ht2, hot⟩ :=
      ret_twin hI h hret hRa (by rw [hRa', hTa]) h1 h2 hox
    rw [hTa, htw] at hs'
    cases hs'
    rw [hob] at hot
    exact ⟨t, ht1, ht2, hot⟩
  set e := Nat.find hP with he
  obtain ⟨he1, he2, hoe⟩ := Nat.find_spec hP
  have hmin : ∀ t, t < e → ¬ (Ta ≤ t ∧ t < Ra ∧ o t = some (b, sb)) :=
    fun t ht => Nat.find_min hP ht
  obtain ⟨hb1, hb2⟩ := hca e he1 he2 hoe
  have hce : conf (e + 1) b = sb := by
    have := h e (by omega)
    rw [hoe] at this
    rw [this.2, Function.update_self]
  -- `b` returns to `sb` at `e`: an entry of `a` into `sa` before `e`, in `b`'s window
  obtain ⟨t', ht'1, ht'2, hot'⟩ : ∃ t', Tb ≤ t' ∧ t' < e + 1 ∧ o t' = some (a, sa) := by
    obtain ⟨s', hs', -, t, ht1, ht2, hot⟩ :=
      ret_twin hI h hret (L := L) (z := b) (a := Tb) (b := e + 1) (by omega)
        (by rw [hce, hTb]) hb1 (by omega) hoe
    rw [hTb, htw'] at hs'
    cases hs'
    rw [hoa] at hot
    exact ⟨t, ht1, ht2, hot⟩
  have ht'e : t' ≠ e := by
    rintro rfl
    rw [hoe] at hot'
    simp only [Option.some.injEq, Prod.mk.injEq] at hot'
    exact hab hot'.1.symm
  obtain ⟨ha1, ha2⟩ := hcb t' ht'1 (by omega) hot'
  have hct' : conf (t' + 1) a = sa := by
    have := h t' (by omega)
    rw [hot'] at this
    rw [this.2, Function.update_self]
  -- `a` returns to `sa` at `t'`: an entry of `b` into `sb` before `t'`
  obtain ⟨t'', h''1, h''2, hot''⟩ : ∃ t'', Ta ≤ t'' ∧ t'' < t' + 1 ∧ o t'' = some (b, sb) := by
    obtain ⟨s', hs', -, t, ht1, ht2, hot⟩ :=
      ret_twin hI h hret (L := L) (z := a) (a := Ta) (b := t' + 1) (by omega)
        (by rw [hct', hTa]) ha1 (by omega) hot'
    rw [hTa, htw] at hs'
    cases hs'
    rw [hob] at hot
    exact ⟨t, ht1, ht2, hot⟩
  have ht''t' : t'' ≠ t' := by
    rintro rfl
    rw [hot'] at hot''
    simp only [Option.some.injEq, Prod.mk.injEq] at hot''
    exact hab hot''.1
  exact hmin t'' (by omega) ⟨h''1, by omega, hot''⟩

/-! ### Path-shaped twin graphs -/

open Classical in
/-- The token required by `z`: the owner of the twin of its parked state (itself if untwinned). -/
noncomputable def reqTok (I : Inst k m) (conf : ℕ → Conf k m) (T₀ : Fin k → ℕ) (z : Fin k) :
    Fin k :=
  match I.twin (conf (T₀ z) z) with
  | some s' => I.owner s'
  | none => z

/-- **Deletion-freeness from local conditions on a path.**  Suppose
* the run has the return property;
* the tokens carry an injective level `lev` that changes by exactly `1` along every twin pair of
  different owners (the twin graph of the tokens is a path);
* no two tokens `z ≠ u` admit windows parked on states `p = conf Tz z`, `q = conf Tu u` whose twins
  are owned by `u` resp. `z` but lie in *two different* twin pairs (`twin p ≠ some q`), with moves
  inside both windows and mutual cover.

Then the run is deletion-free.  Single-lock pairs are excluded by `lockPair_false`. -/
theorem delFree_of_levels {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) (hret : RetProp I conf o L)
    (lev : Fin k → ℤ) (hlev : Function.Injective lev)
    (hadj : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s →
      lev (I.owner s') = lev (I.owner s) + 1 ∨ lev (I.owner s') + 1 = lev (I.owner s))
    (hpair : ∀ z u : Fin k, z ≠ u → ∀ Tz Rz Tu Ru : ℕ, Rz ≤ L → Ru ≤ L →
      conf Rz z = conf Tz z → conf Ru u = conf Tu u →
      MovesIn o z Tz Rz → MovesIn o u Tu Ru →
      ∀ sz su : Fin m, I.twin (conf Tz z) = some sz → I.owner sz = u →
        I.twin (conf Tu u) = some su → I.owner su = z → I.twin (conf Tz z) ≠ some (conf Tu u) →
        (∀ t, Tz ≤ t → t < Rz → o t = some (u, sz) → Tu ≤ t ∧ t < Ru) →
        (∀ t, Tu ≤ t → t < Ru → o t = some (z, su) → Tz ≤ t ∧ t < Rz) → False) :
    DelFree I conf o L := by
  classical
  rw [delFree_iff h]
  intro K T₀ R hw hcov z₀ hz₀ hm₀
  -- moving tokens of `K` and the required token
  set P : Fin k → Prop := fun z => z ∈ K ∧ MovesIn o z (T₀ z) (R z) with hPdef
  have hstep : ∀ z, P z → ∃ s', I.twin (conf (T₀ z) z) = some s' ∧ I.owner s' ≠ z ∧
      reqTok I conf T₀ z = I.owner s' ∧ P (I.owner s') := by
    intro z ⟨hz, hm⟩
    obtain ⟨s', htw, hne, hK, hm'⟩ := req_moves hI h hret hw hcov hz hm
    refine ⟨s', htw, hne, ?_, hK, hm'⟩
    simp [reqTok, htw]
  set f := reqTok I conf T₀ with hf
  set zs : ℕ → Fin k := fun n => f^[n] z₀ with hzs
  have hzsucc : ∀ n, zs (n + 1) = f (zs n) := fun n => by
    simp only [hzs]; rw [Function.iterate_succ_apply']
  have hPn : ∀ n, P (zs n) := by
    intro n
    induction n with
    | zero => exact ⟨hz₀, hm₀⟩
    | succ n ih =>
      obtain ⟨s', -, -, he, hP'⟩ := hstep _ ih
      rw [hzsucc, he]; exact hP'
  -- one step changes the level by `±1`
  have hlv : ∀ n, lev (zs (n + 1)) = lev (zs n) + 1 ∨ lev (zs (n + 1)) + 1 = lev (zs n) := by
    intro n
    obtain ⟨s', htw, hne, he, -⟩ := hstep _ (hPn n)
    have := hadj _ _ htw (by rw [hown]; exact hne)
    rw [hown] at this
    rw [hzsucc, he]; exact this
  -- a 2-cycle is impossible
  have hno2 : ∀ n, zs (n + 2) ≠ zs n := by
    intro n heq
    set z := zs n with hz
    set u := zs (n + 1) with hu
    obtain ⟨sz, htwz, hnez, hez, hPu⟩ := hstep z (hPn n)
    obtain ⟨su, htwu, hneu, heu, -⟩ := hstep u (hPn (n + 1))
    have hfu : f z = u := by rw [hu, hzsucc]
    have hfz : f u = z := by rw [← heq, show n + 2 = (n + 1) + 1 by omega, hzsucc]
    have hosz : I.owner sz = u := by rw [← hez]; exact hfu
    have hosu : I.owner su = z := by rw [← heu]; exact hfz
    have hzu : z ≠ u := by rw [← hosz]; exact Ne.symm hnez
    obtain ⟨hzK, hmz⟩ := hPn n
    obtain ⟨huK, hmu⟩ := hPu
    rw [hosz] at huK hmu
    have hcz : ∀ t, T₀ z ≤ t → t < R z → o t = some (u, sz) → T₀ u ≤ t ∧ t < R u := by
      intro t h1 h2 hot
      by_contra hc
      exact hcov t (lt_of_lt_of_le h2 (hw z hzK).1) u sz hot (fun hh => hc ⟨hh.2.1, hh.2.2⟩)
        z hzK hzu h1 h2 (hI _ _ htwz)
    have hcu : ∀ t, T₀ u ≤ t → t < R u → o t = some (z, su) → T₀ z ≤ t ∧ t < R z := by
      intro t h1 h2 hot
      by_contra hc
      exact hcov t (lt_of_lt_of_le h2 (hw u huK).1) z su hot (fun hh => hc ⟨hh.2.1, hh.2.2⟩)
        u huK (Ne.symm hzu) h1 h2 (hI _ _ htwu)
    by_cases hsame : I.twin (conf (T₀ z) z) = some (conf (T₀ u) u)
    · -- one twin pair: `lockPair_false`
      rw [htwz] at hsame
      cases hsame
      exact lockPair_false hI h hret hzu htwz (hown _ z) (hown _ u) (hw z hzK).1 (hw u huK).1 rfl
        (hw z hzK).2 rfl hmz hcz (by
          intro t h1 h2 hot
          have hsu : su = conf (T₀ z) z := by
            rw [hI _ _ htwz] at htwu; exact (Option.some_inj.1 htwu).symm
          exact hcu t h1 h2 (by rw [hsu]; exact hot))
    · exact hpair z u hzu (T₀ z) (R z) (T₀ u) (R u) (hw z hzK).1 (hw u huK).1 (hw z hzK).2
        (hw u huK).2 hmz hmu sz su htwz hosz htwu hosu hsame hcz hcu
  -- hence the level moves monotonically, which is impossible on finitely many tokens
  have hlev2 : ∀ n, lev (zs (n + 2)) ≠ lev (zs n) := fun n he => hno2 n (hlev he)
  have hsign : ∀ n, lev (zs (n + 1)) - lev (zs n) = lev (zs 1) - lev (zs 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have a1 := hlv n
      have a2 := hlv (n + 1)
      have a3 := hlev2 n
      rw [show n + 1 + 1 = n + 2 by omega] at a2 ⊢
      omega
  have hd : lev (zs 1) - lev (zs 0) = 1 ∨ lev (zs 1) - lev (zs 0) = -1 := by
    have := hlv 0
    rw [Nat.zero_add] at this
    omega
  have hinj : Function.Injective zs := by
    rcases hd with hd | hd
    · have hlin : ∀ n : ℕ, lev (zs n) = lev (zs 0) + n := by
        intro n
        induction n with
        | zero => omega
        | succ n ih => have := hsign n; omega
      intro a b hab
      have e := congrArg lev hab
      rw [hlin a, hlin b] at e
      omega
    · have hlin : ∀ n : ℕ, lev (zs n) = lev (zs 0) - n := by
        intro n
        induction n with
        | zero => omega
        | succ n ih => have := hsign n; omega
      intro a b hab
      have e := congrArg lev hab
      rw [hlin a, hlin b] at e
      omega
  exact not_injective_infinite_finite zs hinj

/-! ### Twisted pairs across two twin pairs

Two tokens `z ≠ u` parked on `x` (of `z`) and `y` (of `u`) with `twin x = y'` (of `u`) and
`twin y = x'` (of `z`), two different twin pairs.  In a ring of two tokens with locks `{x, y'}` and
`{y, x'}` such parking is a closed configuration of the ring; the twist of the ring decides whether
it can be deleted.  The two order patterns below are the two orientations of a nonzero twist:
* *forward*: whenever the other token was on its parked state at `a` and I am on mine at `b > a`,
  I entered my other ring state (`x'` resp. `y'`) in `[a, b)`;
* *backward*: whenever I was on my parked state at `a` and the other token is on its parked state
  at `b > a`, I entered my other ring state in `[a, b)`.
Together with "the two parked states are never occupied at the same time", either pattern rules out
mutually covering windows (`twistPair_fwd_false` uses the first required entry and the window
starts, `twistPair_bwd_false` the last required entry and the window ends). -/

/-- **Twisted pairs, forward pattern.** -/
theorem twistPair_fwd_false {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {z u : Fin k} {x x' y y' : Fin m} (hxy' : I.twin x = some y') (hy'o : I.owner y' = u)
    (h0 : ∀ t, ¬ (conf t z = x ∧ conf t u = y))
    (hfz : ∀ a b, a < b → b ≤ L → conf a u = y → conf b z = x →
      ∃ t, a ≤ t ∧ t < b ∧ o t = some (z, x'))
    (hfu : ∀ a b, a < b → b ≤ L → conf a z = x → conf b u = y →
      ∃ t, a ≤ t ∧ t < b ∧ o t = some (u, y'))
    {Tz Rz Tu Ru : ℕ} (hRz : Rz ≤ L) (hTz : conf Tz z = x) (hRz' : conf Rz z = x)
    (hTu : conf Tu u = y) (hmz : MovesIn o z Tz Rz)
    (hcz : ∀ t, Tz ≤ t → t < Rz → o t = some (u, y') → Tu ≤ t ∧ t < Ru)
    (hcu : ∀ t, Tu ≤ t → t < Ru → o t = some (z, x') → Tz ≤ t ∧ t < Rz) : False := by
  classical
  obtain ⟨t₀, h1, h2, s₀, hot⟩ := hmz
  have hP : ∃ t, Tz ≤ t ∧ t < Rz ∧ o t = some (u, y') := by
    obtain ⟨s', hs', -, t, ht1, ht2, hot'⟩ := ret_twin hI h hret hRz (by rw [hRz', hTz]) h1 h2 hot
    rw [hTz, hxy'] at hs'
    cases hs'
    rw [hy'o] at hot'
    exact ⟨t, ht1, ht2, hot'⟩
  set e := Nat.find hP with he
  obtain ⟨he1, he2, hoe⟩ := Nat.find_spec hP
  obtain ⟨hu1, hu2⟩ := hcz e he1 he2 hoe
  rcases lt_trichotomy Tu Tz with hlt | heq | hgt
  · obtain ⟨φ, hφ1, hφ2, hoφ⟩ := hfz Tu Tz hlt (by omega) hTu hTz
    have := hcu φ hφ1 (by omega) hoφ
    omega
  · exact h0 Tz ⟨hTz, by rw [← heq]; exact hTu⟩
  · obtain ⟨π, hπ1, hπ2, hoπ⟩ := hfu Tz Tu hgt (by omega) hTz hTu
    have := Nat.find_min' hP ⟨hπ1, by omega, hoπ⟩
    omega

/-- **Twisted pairs, backward pattern.** -/
theorem twistPair_bwd_false {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {z u : Fin k} {x x' y y' : Fin m} (hxy' : I.twin x = some y') (hy'o : I.owner y' = u)
    (h0 : ∀ t, ¬ (conf t z = x ∧ conf t u = y))
    (hbz : ∀ a b, a < b → b ≤ L → conf a z = x → conf b u = y →
      ∃ t, a ≤ t ∧ t < b ∧ o t = some (z, x'))
    (hbu : ∀ a b, a < b → b ≤ L → conf a u = y → conf b z = x →
      ∃ t, a ≤ t ∧ t < b ∧ o t = some (u, y'))
    {Tz Rz Tu Ru : ℕ} (hRz : Rz ≤ L) (hRu : Ru ≤ L) (hTz : conf Tz z = x) (hRz' : conf Rz z = x)
    (hRu' : conf Ru u = y) (hmz : MovesIn o z Tz Rz)
    (hcz : ∀ t, Tz ≤ t → t < Rz → o t = some (u, y') → Tu ≤ t ∧ t < Ru)
    (hcu : ∀ t, Tu ≤ t → t < Ru → o t = some (z, x') → Tz ≤ t ∧ t < Rz) : False := by
  classical
  obtain ⟨t₀, h1, h2, s₀, hot⟩ := hmz
  set P : ℕ → Prop := fun t => Tz ≤ t ∧ t < Rz ∧ o t = some (u, y') with hPdef
  have hP : ∃ t, t ≤ Rz ∧ P t := by
    obtain ⟨s', hs', -, t, ht1, ht2, hot'⟩ := ret_twin hI h hret hRz (by rw [hRz', hTz]) h1 h2 hot
    rw [hTz, hxy'] at hs'
    cases hs'
    rw [hy'o] at hot'
    exact ⟨t, by omega, ht1, ht2, hot'⟩
  obtain ⟨t₁, ht₁, hPt₁⟩ := hP
  set lam := Nat.findGreatest P Rz with hlam
  have hPl : P lam := Nat.findGreatest_spec ht₁ hPt₁
  have hmax : ∀ t, t ≤ Rz → P t → t ≤ lam := fun t ht hPt => Nat.le_findGreatest ht hPt
  obtain ⟨hl1, hl2, hol⟩ := hPl
  obtain ⟨hu1, hu2⟩ := hcz lam hl1 hl2 hol
  rcases lt_trichotomy Ru Rz with hlt | heq | hgt
  · obtain ⟨κ, hκ1, hκ2, hoκ⟩ := hbu Ru Rz hlt hRz hRu' hRz'
    have := hmax κ (by omega) ⟨by omega, hκ2, hoκ⟩
    omega
  · exact h0 Rz ⟨hRz', by rw [← heq]; exact hRu'⟩
  · obtain ⟨ε, hε1, hε2, hoε⟩ := hbz Rz Ru hgt hRu hRz' hRu'
    have := hcu ε (by omega) hε2 hoε
    omega

/-- **Deletion-freeness from twisted local patterns.**  A run is deletion-free if
* it has the return property;
* the twin graph of the tokens is a path (injective level, steps `±1` along twins of different
  owners);
* whenever two tokens `z ≠ u` can be parked on states `x`, `y` whose twins `y'`, `x'` belong to
  `u` resp. `z` and lie in two different twin pairs (`twin x ≠ some y`), the two parked states are
  never occupied together and the forward or the backward pattern holds for the pair.

This is the formal reduction behind the twisted doubling chain (report of 2026-11-03): there, every
ring between consecutive levels satisfies the forward pattern in one orientation and the backward
pattern in the other, and the explicit nested schedule (paper) has the return property. -/
theorem delFree_of_twisted {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) (hret : RetProp I conf o L)
    (lev : Fin k → ℤ) (hlev : Function.Injective lev)
    (hadj : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s →
      lev (I.owner s') = lev (I.owner s) + 1 ∨ lev (I.owner s') + 1 = lev (I.owner s))
    (hpat : ∀ (z u : Fin k) (x x' y y' : Fin m), z ≠ u → I.owner x = z → I.owner y = u →
      I.twin x = some y' → I.owner y' = u → I.twin y = some x' → I.owner x' = z →
      I.twin x ≠ some y →
      (∀ t, ¬ (conf t z = x ∧ conf t u = y)) ∧
      ((∀ a b, a < b → b ≤ L → conf a u = y → conf b z = x →
          ∃ t, a ≤ t ∧ t < b ∧ o t = some (z, x')) ∧
        (∀ a b, a < b → b ≤ L → conf a z = x → conf b u = y →
          ∃ t, a ≤ t ∧ t < b ∧ o t = some (u, y')) ∨
       (∀ a b, a < b → b ≤ L → conf a z = x → conf b u = y →
          ∃ t, a ≤ t ∧ t < b ∧ o t = some (z, x')) ∧
        (∀ a b, a < b → b ≤ L → conf a u = y → conf b z = x →
          ∃ t, a ≤ t ∧ t < b ∧ o t = some (u, y')))) :
    DelFree I conf o L := by
  refine delFree_of_levels hI h hown hret lev hlev hadj ?_
  intro z u hzu Tz Rz Tu Ru hRz hRu hRz' hRu' hmz _ sz su htwz hosz htwu hosu hne hcz hcu
  obtain ⟨h0, hfw | hbw⟩ := hpat z u (conf Tz z) su (conf Tu u) sz hzu (hown _ _) (hown _ _)
    htwz hosz htwu hosu hne
  · exact twistPair_fwd_false hI h hret htwz hosz h0 hfw.1 hfw.2 hRz rfl hRz' rfl hmz hcz hcu
  · exact twistPair_bwd_false hI h hret htwz hosz h0 hbw.1 hbw.2 hRz hRu rfl hRz' hRu' hmz hcz hcu

end MX
