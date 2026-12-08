import StripsOneOne.MXTwoDoublyCyclic

/-!
# Any fixed number of non-cycle tokens (HANDOFF.md §47)

The two-token theory (`MXTwoChoiceLive.lean`, `MXTwoDoublyCyclic.lean`) with the choice tokens
`X`, `Y` replaced by an arbitrary set `Q` of choice tokens.  Every token outside `Q` follows
`nxt z` and stays in a live set `St z` on which `OnEveryReturn` holds; the tokens of `Q` are
arbitrary.  **Any fixed number of non-cycle (or doubly-cyclic) tokens gives polynomial cheapest
runs; the degree of the polynomial grows with `Q.card`.**  Unbounded numbers of choice tokens
remain the open core (the joint domination problem of HANDOFF §47).

* **Stretches over `Q`** (`StretchQ`, `NextChQ`): the stretch of a cycle of the live parked-twin
  map `ptwL` after a periodic token `F ∈ Q` runs through tokens outside `Q` up to the next token of
  `Q`.  Live states over `Q` (`livePQ`): owned by a token of `Q` or live for the owner, and not
  twinned to a state of the owner.  As before, stretches stay in one class (`cls_stretchLQ`), the
  cover state of the next choice token lies in the class of `p_F` (`cls_nextLQ`), and the orbit of
  a token of `Q` stays in classes of positions of tokens of `Q` (`cls_orbitLQ`).
* **Keys** (`mcKey`): a function on `Q` giving each `F ∈ Q` its position, its cover state
  `sTwL`, the next choice token on its cycle (`chNextQ`, `none` if `F` is not periodic), the class
  difference `N(s_next) − N(p_F) ∈ [−κ, κ]` (`chDiffQ`) and `min(nEnt(p_F)[t, L), κ)`.  At most
  `mcN m k κ Q.card = (m² (k + 1) (2κ + 1) (κ + 1))^Q.card` keys (`card_mcKeySet`).
* **Equal keys** (`eqKey_false_liveQ`): if every token of `Q` moves in `[T, T')` and the keys at
  `T < T'` agree, then every `F ∈ Q` re-enters its position (`r_F ≥ 1`) and stays active after `T'`.
  If some token of `Q` is periodic, park the periodic tokens of `Q` on `[T, T')` and their stretches
  with the round counts `stretchRQ` (the maximum over the tokens of `Q` whose stretch contains the
  token) via `park_false_stLQ`; cover at the end of a stretch is `next_cntQ`.  Otherwise the orbit
  of a token of `Q` ends in a cycle of tokens outside `Q`, parked with one round.
* **Samples** (`samp`): `0`, then repeatedly the first time by which every token of `Q` has moved
  since the previous sample (`nextSamp`).  Between two samples, and after the last one, some token
  of `Q` stands still up to the last step, so a window bound `hone` for windows in which a token of
  `Q` stands still bounds each segment by `B₃ + 1`.  Samples have pairwise different keys, so
  **`many_choice_live`**: `nMoves o L ≤ mcN m k κ Q.card · (B₃ + 1)`.
* **Induction on `Q.card`** (`manyLive_bound`, bound `mlB m k Q.card`): live classes over `Q`
  (`liveClsQ`, `κ = m`, `liveClsQ_rig`).  A window in which `F ∈ Q` stands still is, shifted
  (`isShortest_shift`) and with `F`'s arcs restricted to its frozen state (`Inst.restrict`), a
  cheapest run with choice set `Q.erase F` in which `F` lives on `{conf A F}`; the induction
  hypothesis bounds it.  The base `Q = ∅` is `live_window`.  `mlB m k 0 = dcB k m` and
  `mlB m k (q + 1) = mcN m k m (q + 1) · (mlB m k q + 1)`, a polynomial of degree `O(q²)` in
  `m`, `k` for fixed `q`.
* **`manyDoublyCyclic_bound`**: `twoDoublyCyclic_bound` with a set `Q` of exempt tokens (all other
  tokens almost cyclic: live cycle, bounded states, rank); same segmentation at the special moves,
  each segment bounded by `manyLive_bound`.  Bound `mdcP m k B Q.card`.
-/

namespace MX

variable {k m : ℕ}

/-! ### Stretches of a self-map between the tokens of a set -/

section StretchQ

open Function

variable {α : Type*} {f : α → α} {Q : Finset α}

/-- `z` lies on the *stretch* after the periodic token `F`: `z = f^[i] F` with `i ≥ 1` and no
token of `Q` among `f^[1] F, …, f^[i] F`. -/
def StretchQ (f : α → α) (Q : Finset α) (F z : α) : Prop :=
  F ∈ periodicPts f ∧ ∃ i, 1 ≤ i ∧ f^[i] F = z ∧ ∀ j, 1 ≤ j → j ≤ i → f^[j] F ∉ Q

/-- `G` is the first token of `Q` after `F` along `f` (at distance `≥ 1`). -/
def NextChQ (f : α → α) (Q : Finset α) (F G : α) : Prop :=
  ∃ i, 1 ≤ i ∧ f^[i] F = G ∧ ∀ j, 1 ≤ j → j < i → f^[j] F ∉ Q

lemma stretchQ_first {F : α} (hF : F ∈ periodicPts f) (h1 : f F ∉ Q) : StretchQ f Q F (f F) := by
  refine ⟨hF, 1, le_rfl, rfl, fun j hj1 hj2 => ?_⟩
  have : j = 1 := by omega
  subst this
  exact h1

lemma StretchQ.step {F z : α} (hs : StretchQ f Q F z) (h1 : f z ∉ Q) : StretchQ f Q F (f z) := by
  obtain ⟨hF, i, hi, hz, hall⟩ := hs
  refine ⟨hF, i + 1, by omega, by rw [iterate_succ_apply', hz], fun j hj1 hj2 => ?_⟩
  rcases Nat.lt_or_ge j (i + 1) with hj | hj
  · exact hall j hj1 (by omega)
  · have : j = i + 1 := by omega
    subst this
    rw [iterate_succ_apply', hz]
    exact h1

lemma StretchQ.mem {F z : α} (hs : StretchQ f Q F z) : z ∈ periodicPts f := by
  obtain ⟨hF, i, -, hz, -⟩ := hs
  rw [← hz]
  exact iter_mem_periodicPts hF i

lemma StretchQ.next {F z : α} (hs : StretchQ f Q F z) : NextChQ f Q F (f z) := by
  obtain ⟨-, i, hi, hz, hall⟩ := hs
  exact ⟨i + 1, by omega, by rw [iterate_succ_apply', hz],
    fun j hj1 hj2 => hall j hj1 (by omega)⟩

lemma nextChQ_first (F : α) : NextChQ f Q F (f F) :=
  ⟨1, le_rfl, rfl, fun j hj1 hj2 => by omega⟩

/-- A periodic token of `Q` has a next token of `Q` on its cycle (possibly itself). -/
lemma nextChQ_exists {F : α} (hF : F ∈ periodicPts f) (hc : F ∈ Q) :
    ∃ G ∈ Q, NextChQ f Q F G := by
  classical
  have hP : ∃ i, 1 ≤ i ∧ f^[i] F ∈ Q :=
    ⟨minimalPeriod f F, minimalPeriod_pos_of_mem_periodicPts hF, by
      rw [iterate_minimalPeriod]; exact hc⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hP
  refine ⟨_, h2, _, h1, rfl, fun j hj1 hj2 => ?_⟩
  have := Nat.find_min hP hj2
  push Not at this
  exact this hj1

lemma nextChQ_unique {F G G' : α} (hG : G ∈ Q) (hG' : G' ∈ Q) (h : NextChQ f Q F G)
    (h' : NextChQ f Q F G') : G = G' := by
  obtain ⟨i, hi, hiG, halli⟩ := h
  obtain ⟨j, hj, hjG, hallj⟩ := h'
  rcases lt_trichotomy i j with hl | hl | hl
  · exact absurd (hiG ▸ hG) (hallj i hi hl)
  · subst hl; exact hiG.symm.trans hjG
  · exact absurd (hjG ▸ hG') (halli j hj hl)

end StretchQ

/-! ### Live states and classes along the live parked-twin map -/

/-- A state is *live* for the choice set `Q` if it belongs to a token of `Q` or lies in the live
set of its owner, and no state of its own owner is twinned to it. -/
def livePQ (I : Inst k m) (Q : Finset (Fin k)) (St : Fin k → Set (Fin m)) (s : Fin m) : Prop :=
  (I.owner s ∈ Q ∨ s ∈ St (I.owner s)) ∧ ∀ u, I.twin u = some s → I.owner u ≠ I.owner s

section ClassesQ

open Function

variable {ι : Type*} {I : Inst k m} {Lv : Fin m → Prop} {c : Conf k m} {Q : Finset (Fin k)}
  {St : Fin k → Set (Fin m)} (cls : Fin m → ι)

/-- One step of the live parked-twin map into a token outside `Q` keeps the class. -/
lemma cls_ptwLQ (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ∉ Q → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ∉ Q → c z ∈ St z) {z : Fin k} (h1 : ptwL I Lv c z ∉ Q) :
    cls (c (ptwL I Lv c z)) = cls (c z) := by
  cases ht : I.twin (c z) with
  | none => rw [ptwL_of_none ht]
  | some s' =>
    by_cases hl : Lv s'
    · rw [ptwL_of_live ht hl] at h1 ⊢
      rw [htw _ _ ht hl]
      exact (hcls _ h1 _ (hLv _ hl h1) _ (hcSt _ h1)).symm
    · rw [ptwL_of_dead ht hl]

/-- Iterating the live parked-twin map through tokens outside `Q` keeps the class. -/
lemma cls_iterLQ (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ∉ Q → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ∉ Q → c z ∈ St z) {F : Fin k} :
    ∀ n, (∀ j, 1 ≤ j → j ≤ n → (ptwL I Lv c)^[j] F ∉ Q) →
      cls (c ((ptwL I Lv c)^[n] F)) = cls (c F) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hall
    have hn := hall (n + 1) (by omega) le_rfl
    rw [iterate_succ_apply'] at hn ⊢
    rw [cls_ptwLQ cls htw hcls hLv hcSt hn]
    exact ih (fun j hj1 hj2 => hall j hj1 (by omega))

/-- **Stretches stay in one class.** -/
lemma cls_stretchLQ (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ∉ Q → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ∉ Q → c z ∈ St z) {F z : Fin k}
    (hs : StretchQ (ptwL I Lv c) Q F z) : cls (c z) = cls (c F) := by
  obtain ⟨-, i, -, hz, hall⟩ := hs
  rw [← hz]
  exact cls_iterLQ cls htw hcls hLv hcSt i hall

/-- **The cover state of the next choice token** lies in the class of `F`'s position. -/
lemma cls_nextLQ (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ∉ Q → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ∉ Q → c z ∈ St z) {F G : Fin k}
    (hF : F ∈ periodicPts (ptwL I Lv c)) (hn : NextChQ (ptwL I Lv c) Q F G) :
    cls (sTwL I Lv c G) = cls (c F) := by
  obtain ⟨i, hi, hG, hall⟩ := hn
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hfz : ptwL I Lv c ((ptwL I Lv c)^[j] F) = G := by
    rw [← iterate_succ_apply' (ptwL I Lv c)]; exact hG
  have hzP : (ptwL I Lv c)^[j] F ∈ periodicPts (ptwL I Lv c) := iter_mem_periodicPts hF _
  have hGP : G ∈ periodicPts (ptwL I Lv c) := hfz ▸ apply_mem_periodicPts hzP
  rw [cls_sTwL cls htw hGP, ← hfz, cpred_apply hzP]
  exact cls_iterLQ cls htw hcls hLv hcSt j (fun j' hj1 hj2 => hall j' hj1 (by omega))

/-- The positions along the orbit of a token `F₀ ∈ Q` lie in the class of the position of some
token of `Q`. -/
lemma cls_orbitLQ (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ∉ Q → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ∉ Q → c z ∈ St z) {F₀ : Fin k} (hF₀ : F₀ ∈ Q) :
    ∀ n, ∃ G ∈ Q, cls (c ((ptwL I Lv c)^[n] F₀)) = cls (c G) := by
  intro n
  induction n with
  | zero => exact ⟨F₀, hF₀, rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    by_cases h1 : ptwL I Lv c ((ptwL I Lv c)^[n] F₀) ∈ Q
    · exact ⟨_, h1, rfl⟩
    rw [cls_ptwLQ cls htw hcls hLv hcSt h1]
    exact ih

end ClassesQ

/-! ### Keys over a set of choice tokens -/

section KeysQ

open Function

open Classical in
/-- The next choice token of `Q` after `F` on its cycle of the live parked-twin map (`none` if
`F` is not periodic). -/
noncomputable def chNextQ (I : Inst k m) (Lv : Fin m → Prop) (c : Conf k m) (Q : Finset (Fin k))
    (F : Fin k) : Option (Fin k) :=
  if h : F ∈ periodicPts (ptwL I Lv c) ∧ ∃ G, G ∈ Q ∧ NextChQ (ptwL I Lv c) Q F G then
    some (Classical.choose h.2) else none

/-- The difference `N(s_G) − N(p_F)` of entry counts on `[0, t)` between the cover state of the
next choice token `G` after `F` and the position of `F` (`0` if there is none). -/
noncomputable def chDiffQ (I : Inst k m) (Lv : Fin m → Prop) (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) (Q : Finset (Fin k)) (F : Fin k) (t : ℕ) : ℤ :=
  match chNextQ I Lv (conf t) Q F with
  | some G => (nEnt o G (sTwL I Lv (conf t) G) 0 t : ℤ) - nEnt o F (conf t F) 0 t
  | none => 0

/-- The key of a time `t`: for each choice token `F ∈ Q` its position, its cover state, the next
choice token on its cycle, the difference `N(s_next) − N(p_F)` and its remaining entries
`nEnt(p_F)[t, L)` capped at `κ`. -/
noncomputable def mcKey (I : Inst k m) (Lv : Fin m → Prop) (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) (Q : Finset (Fin k)) (L κ t : ℕ) :
    Q → Fin m × Fin m × Option (Fin k) × ℤ × ℕ :=
  fun F => (conf t F, sTwL I Lv (conf t) F, chNextQ I Lv (conf t) Q F,
    chDiffQ I Lv conf o Q F t, min (nEnt o F (conf t F) t L) κ)

/-- The range of one component of a key. -/
noncomputable def mcComp (κ : ℕ) : Finset (Fin m × Fin m × Option (Fin k) × ℤ × ℕ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.Icc (-(κ : ℤ)) κ ×ˢ Finset.range (κ + 1)

lemma card_mcComp (κ : ℕ) :
    (mcComp (m := m) (k := k) κ).card = m * m * (k + 1) * (2 * κ + 1) * (κ + 1) := by
  simp only [mcComp, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_option,
    Int.card_Icc, Finset.card_range]
  have e : ((κ : ℤ) + 1 - -(κ : ℤ)).toNat = 2 * κ + 1 := by omega
  rw [e]
  ring

/-- The range of the keys. -/
noncomputable def mcKeySet (Q : Finset (Fin k)) (κ : ℕ) :
    Finset (Q → Fin m × Fin m × Option (Fin k) × ℤ × ℕ) :=
  Fintype.piFinset (fun _ => mcComp κ)

lemma card_mcKeySet (Q : Finset (Fin k)) (κ : ℕ) :
    (mcKeySet (m := m) Q κ).card = (m * m * (k + 1) * (2 * κ + 1) * (κ + 1)) ^ Q.card := by
  rw [mcKeySet, Fintype.card_piFinset, Finset.prod_const, card_mcComp, Finset.card_univ,
    Fintype.card_coe]

variable {I : Inst k m} {Lv : Fin m → Prop} {Q : Finset (Fin k)}

lemma chNextQ_eq {c : Conf k m} {F G : Fin k} (hF : F ∈ periodicPts (ptwL I Lv c)) (hG : G ∈ Q)
    (hn : NextChQ (ptwL I Lv c) Q F G) : chNextQ I Lv c Q F = some G := by
  unfold chNextQ
  split_ifs with h
  · obtain ⟨h1, h2⟩ := Classical.choose_spec h.2
    rw [nextChQ_unique h1 hG h2 hn]
  · exact absurd ⟨hF, G, hG, hn⟩ h

lemma chNextQ_some {c : Conf k m} {F G : Fin k} (h : chNextQ I Lv c Q F = some G) :
    F ∈ periodicPts (ptwL I Lv c) ∧ G ∈ Q ∧ NextChQ (ptwL I Lv c) Q F G := by
  unfold chNextQ at h
  split_ifs at h with h'
  · rw [Option.some_inj] at h
    subst h
    exact ⟨h'.1, (Classical.choose_spec h'.2).1, (Classical.choose_spec h'.2).2⟩

variable {St : Fin k → Set (Fin m)}

/-- The recorded difference compares two states of one class, so it lies in `[−κ, κ]`. -/
lemma chDiffQ_mem {ι : Type*} (cls : Fin m → ι) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ∉ Q → s ∈ St (I.owner s))
    {t : ℕ} (hown : ∀ z, I.owner (conf t z) = z) (hcSt : ∀ z, z ∉ Q → conf t z ∈ St z)
    (ht : t ≤ L) (F : Fin k) :
    -(κ : ℤ) ≤ chDiffQ I Lv conf o Q F t ∧ chDiffQ I Lv conf o Q F t ≤ κ := by
  unfold chDiffQ
  split
  · next G hG =>
    obtain ⟨hP, -, hn⟩ := chNextQ_some hG
    have hc := cls_nextLQ cls htw hcls hLv hcSt hP hn
    have a1 := hrig _ _ hc 0 t ht
    have a2 := hrig _ _ hc.symm 0 t ht
    simp only [owner_sTwL hown, hown] at a1 a2
    omega
  · omega

/-- Keys of times up to `L` lie in the key range. -/
lemma mcKey_mem {ι : Type*} (cls : Fin m → ι) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ∉ Q → s ∈ St (I.owner s))
    {t : ℕ} (hown : ∀ z, I.owner (conf t z) = z) (hcSt : ∀ z, z ∉ Q → conf t z ∈ St z)
    (ht : t ≤ L) : mcKey I Lv conf o Q L κ t ∈ mcKeySet (m := m) Q κ := by
  refine Fintype.mem_piFinset.2 (fun F => ?_)
  have d := chDiffQ_mem cls hrig htw hcls hLv hown hcSt ht (F : Fin k)
  simp only [mcKey, mcComp, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and]
  exact ⟨d, by omega⟩

/-- **Equal keys, one choice token.**  If `T ≤ T'` have equal key components for a periodic choice
token `F` and `G ∈ Q` is the next choice token after `F`, then `G` enters its cover state on
`[T, T')` exactly as often as `F` enters its position. -/
lemma next_cntQ {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {T T' : ℕ} (hTT : T ≤ T') {F : Fin k} (hpF : conf T F = conf T' F) {G : Fin k}
    (hsG : sTwL I Lv (conf T) G = sTwL I Lv (conf T') G)
    (ht : chNextQ I Lv (conf T) Q F = chNextQ I Lv (conf T') Q F)
    (hd : chDiffQ I Lv conf o Q F T = chDiffQ I Lv conf o Q F T')
    (hFP : F ∈ periodicPts (ptwL I Lv (conf T))) (hGQ : G ∈ Q)
    (hn : NextChQ (ptwL I Lv (conf T)) Q F G) :
    nEnt o G (sTwL I Lv (conf T) G) T T' = nEnt o F (conf T F) T T' := by
  have h1 : chNextQ I Lv (conf T) Q F = some G := chNextQ_eq hFP hGQ hn
  have h2 : chNextQ I Lv (conf T') Q F = some G := ht ▸ h1
  simp only [chDiffQ, h1, h2] at hd
  rw [← hsG, ← hpF] at hd
  have e1 := nEnt_split o G (sTwL I Lv (conf T) G) (Nat.zero_le T) hTT
  have e2 := nEnt_split o F (conf T F) (Nat.zero_le T) hTT
  omega

end KeysQ

/-! ### Parking with cover only for live twins, choice set `Q` -/

/-- **Parking with per-token round counts over a choice set `Q`** (`park_false_stL` with the
choice tokens `X`, `Y` replaced by the tokens of `Q`). -/
theorem park_false_stLQ {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {Q : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m}
    (St : Fin k → Set (Fin m)) (hfol : ∀ z, z ∉ Q → I.Follows z (nxt z))
    (hcySt : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hSt : ∀ t z, z ∉ Q → conf t z ∈ St z)
    {T T' : ℕ} (hTT : T ≤ T') (hT'L : T' ≤ L) (r : Fin k → ℕ)
    (hch : ∀ F ∈ Q, 1 ≤ r F → r F = nEnt o F (conf T F) T T' ∧ conf T' F = conf T F)
    (hcy : ∀ z, z ∉ Q → r z ≤ nEnt o z (conf T z) T L)
    (hcov : ∀ z, 1 ≤ r z → ∀ s', I.twin (conf T z) = some s' → I.owner s' ≠ z →
      (I.owner s' ∈ Q → 1 ≤ r (I.owner s') ∧ r z ≤ nEnt o (I.owner s') s' T T') ∧
      (I.owner s' ∉ Q → s' ∈ St (I.owner s') → r z ≤ r (I.owner s')))
    {z₀ : Fin k} (hz₀ : 1 ≤ r z₀) : False := by
  classical
  have hRex : ∀ z, ∃ Rz, Rz ≤ L ∧ conf Rz z = conf T z ∧ r z ≤ nEnt o z (conf T z) T Rz ∧
      (∀ t, T ≤ t → t < Rz → r z ≤ nEnt o z (conf T z) T t → conf t z = conf T z) ∧
      (z ∈ Q → 1 ≤ r z → Rz = T') := by
    intro z
    by_cases hr : 1 ≤ r z
    · by_cases hzc : z ∈ Q
      · obtain ⟨h1, h2⟩ := hch z hzc hr
        refine ⟨T', hT'L, h2, h1.le, ?_, fun _ _ => rfl⟩
        intro t ht1 ht2 hn
        by_contra hne
        obtain ⟨u, hu1, hu2, hou⟩ := exists_entry h.1 (z := z) (s := conf T z) (a := t)
          (b := T') hT'L hne h2 ht2.le
        have hsplit := nEnt_split o z (conf T z) (a := T) (b := t) (c := T') ht1 ht2.le
        have hpos : 1 ≤ nEnt o z (conf T z) t T' := by
          have : u ∈ entSet o z (conf T z) t T' := by
            simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨hu1, hu2⟩, hou⟩
          exact Finset.card_pos.2 ⟨u, this⟩
        omega
      · obtain ⟨Rz, -, hRzL, hRzr, hRzc, hRzmin⟩ := exists_rth_entry h.1 (z := z)
          (p := conf T z) (a := T) hr le_rfl (hcy z hzc)
        exact ⟨Rz, hRzL, hRzc, hRzr,
          fun t _ ht hn => absurd hn (by have := hRzmin t ht; omega), fun hc => absurd hc hzc⟩
    · refine ⟨T, by omega, rfl, by omega, fun t h1 h2 _ => by omega, fun _ h' => absurd h' hr⟩
  choose R hR using hRex
  obtain ⟨τ, hτ⟩ := Finset.card_pos.1 (lt_of_lt_of_le hz₀ (hR z₀).2.2.1)
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hτ
  refine round_delete_set' hI h hown Finset.univ r R
    (fun z _ => ⟨(hR z).1, (hR z).2.1⟩) (fun z _ => (hR z).2.2.2.1) ?_ (Finset.mem_univ z₀)
    hτ.1.1 hτ.1.2 hτ.2
  intro z _ s' htw hne
  refine ⟨Finset.mem_univ _, fun hex => ?_⟩
  by_cases hr : 1 ≤ r z
  swap
  · omega
  obtain ⟨hc1, hc2⟩ := hcov z hr s' htw hne
  by_cases hu : I.owner s' ∈ Q
  · obtain ⟨hu1, hu2⟩ := hc1 hu
    rw [(hR _).2.2.2.2 hu hu1]
    exact hu2
  · have hzu : z ≠ I.owner s' := Ne.symm hne
    have hs'St : s' ∈ St (I.owner s') := by
      obtain ⟨t, -, htL, hot⟩ := hex
      have hm := h.1 t htL
      rw [hot] at hm
      have hc' : conf (t + 1) (I.owner s') = s' := by rw [hm.2, Function.update_self]
      have := hSt (t + 1) _ hu
      rwa [hc'] at this
    have hle := hc2 hu hs'St
    exact cyc_cover_st h.1 hown (hfol _ hu) (hcySt _ hu)
      (fun t => hSt t _ hu) hs'St (r z) T (R (I.owner s')) (hR _).1
      (fun e => hval T z _ hzu (htw.trans (congrArg some e))) (le_trans hle (hR _).2.2.1)

/-! ### Round counts along stretches, choice set `Q` -/

section RoundsQ

open Function

open Classical in
/-- Round counts when a choice token is periodic: a periodic choice token `F ∈ Q` gets its count
`rc F`; a token outside `Q` gets the maximum of the counts of the choice tokens whose stretch it
lies on; everything else `0`. -/
noncomputable def stretchRQ (f : Fin k → Fin k) (Q : Finset (Fin k)) (rc : Fin k → ℕ)
    (z : Fin k) : ℕ :=
  if z ∈ Q then (if z ∈ periodicPts f then rc z else 0)
  else Q.sup (fun F => if StretchQ f Q F z then rc F else 0)

variable {f : Fin k → Fin k} {Q : Finset (Fin k)} {rc : Fin k → ℕ}

open Classical in
lemma stretchRQ_ch {z : Fin k} (hz : z ∈ Q) :
    stretchRQ f Q rc z = if z ∈ periodicPts f then rc z else 0 := by
  unfold stretchRQ
  rw [ite_eq_left hz]

open Classical in
lemma stretchRQ_cy {z : Fin k} (hz : z ∉ Q) :
    stretchRQ f Q rc z = Q.sup (fun F => if StretchQ f Q F z then rc F else 0) := by
  unfold stretchRQ
  rw [ite_eq_right hz]

/-- A token with a positive stretch round count is periodic. -/
lemma mem_periodicPts_of_stretchRQ {z : Fin k} (hz : 1 ≤ stretchRQ f Q rc z) :
    z ∈ periodicPts f := by
  classical
  by_cases hzc : z ∈ Q
  · rw [stretchRQ_ch hzc] at hz
    split_ifs at hz with hP
    · exact hP
    · omega
  · rw [stretchRQ_cy hzc] at hz
    by_contra hP
    have : Q.sup (fun F => if StretchQ f Q F z then rc F else 0) ≤ 0 := by
      refine Finset.sup_le (fun F _ => ?_)
      split_ifs with hs
      · exact absurd hs.mem hP
      · exact le_rfl
    omega

/-- Cover for the stretch round counts of the live parked-twin map over `Q`. -/
lemma stretchRQ_covL {I : Inst k m} {Lv : Fin m → Prop} {St : Fin k → Set (Fin m)}
    {c : Conf k m}
    (hLX : ∀ z s, I.twin (c z) = some s → I.owner s ≠ z → I.owner s ∈ Q → Lv s)
    (hLS : ∀ z s, I.twin (c z) = some s → I.owner s ≠ z → s ∈ St (I.owner s) → Lv s)
    {o : ℕ → Option (Fin k × Fin m)} {T T' : ℕ}
    (hrc : ∀ F ∈ Q, 1 ≤ rc F)
    (hnext : ∀ F G, F ∈ Q → F ∈ periodicPts (ptwL I Lv c) → G ∈ Q →
      NextChQ (ptwL I Lv c) Q F G → nEnt o G (sTwL I Lv c G) T T' = rc F)
    (z : Fin k) (hz : 1 ≤ stretchRQ (ptwL I Lv c) Q rc z) (s' : Fin m)
    (htw : I.twin (c z) = some s') (hne : I.owner s' ≠ z) :
    (I.owner s' ∈ Q → 1 ≤ stretchRQ (ptwL I Lv c) Q rc (I.owner s') ∧
        stretchRQ (ptwL I Lv c) Q rc z ≤ nEnt o (I.owner s') s' T T') ∧
    (I.owner s' ∉ Q → s' ∈ St (I.owner s') →
      stretchRQ (ptwL I Lv c) Q rc z ≤ stretchRQ (ptwL I Lv c) Q rc (I.owner s')) := by
  classical
  have hzP : z ∈ periodicPts (ptwL I Lv c) := mem_periodicPts_of_stretchRQ hz
  have core : Lv s' →
      (I.owner s' ∈ Q → 1 ≤ stretchRQ (ptwL I Lv c) Q rc (I.owner s') ∧
        stretchRQ (ptwL I Lv c) Q rc z ≤ nEnt o (I.owner s') s' T T') ∧
      (I.owner s' ∉ Q →
        stretchRQ (ptwL I Lv c) Q rc z ≤ stretchRQ (ptwL I Lv c) Q rc (I.owner s')) := by
    intro hl
    have hu : ptwL I Lv c z = I.owner s' := ptwL_of_live htw hl
    have huP : I.owner s' ∈ periodicPts (ptwL I Lv c) := hu ▸ apply_mem_periodicPts hzP
    have hsTw : sTwL I Lv c (I.owner s') = s' := sTwL_eq hzP htw hl
    refine ⟨fun huc => ⟨?_, ?_⟩, fun hu1 => ?_⟩
    · rw [stretchRQ_ch huc]
      simp only [huP, ↓reduceIte]
      exact hrc _ huc
    · by_cases hzc : z ∈ Q
      · rw [stretchRQ_ch hzc]
        simp only [hzP, ↓reduceIte]
        have := hnext z (I.owner s') hzc hzP huc (by rw [← hu]; exact nextChQ_first z)
        rw [hsTw] at this
        omega
      · rw [stretchRQ_cy hzc]
        refine Finset.sup_le (fun F hF => ?_)
        split_ifs with hs
        · have := hnext F (I.owner s') hF hs.1 huc (by rw [← hu]; exact hs.next)
          rw [hsTw] at this
          omega
        · exact Nat.zero_le _
    · have hu1' : ptwL I Lv c z ∉ Q := by rw [hu]; exact hu1
      rw [stretchRQ_cy hu1]
      by_cases hzc : z ∈ Q
      · rw [stretchRQ_ch hzc]
        simp only [hzP, ↓reduceIte]
        have hs : StretchQ (ptwL I Lv c) Q z (I.owner s') := by
          rw [← hu]; exact stretchQ_first hzP hu1'
        have := Finset.le_sup (f := fun F => if StretchQ (ptwL I Lv c) Q F (I.owner s') then rc F
          else 0) hzc
        simp only [hs, ↓reduceIte] at this
        exact this
      · rw [stretchRQ_cy hzc]
        refine Finset.sup_mono_fun (fun F _ => ?_)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (by rw [← hu]; exact h1.step hu1') h2
        · exact Nat.zero_le _
        · exact le_rfl
  exact ⟨fun huc => (core (hLX _ _ htw hne huc)).1 huc,
    fun hu1 hst => (core (hLS _ _ htw hne hst)).2 hu1⟩

end RoundsQ

/-! ### Equal keys over a choice set -/

open Function in
/-- **Equal keys at samples, choice set `Q`.**  Let `T < T'` have equal keys (`mcKey`, for the live
parked-twin map over `Q`), with every token of `Q` moving in `[T, T')`.  As in
`eqKey_false_live`:
* if some token of `Q` is periodic for `ptwL` at `T`, park the periodic choice tokens on `[T, T')`
  and their stretches with the same round count (`stretchRQ`); stretches stay in one class
  (`cls_stretchLQ`), cover at the end of a stretch is `next_cntQ`, and dead links need no cover;
* otherwise the orbit of a token of `Q` ends in a cycle of tokens outside `Q` (possibly a single
  sink) in the class of the position of a token of `Q`; park it with one round. -/
theorem eqKey_false_liveQ {ι : Type*} {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {Q : Finset (Fin k)} (hQ : Q.Nonempty) {nxt : Fin k → Fin m → Fin m}
    (St : Fin k → Set (Fin m)) (hfol : ∀ z, z ∉ Q → I.Follows z (nxt z))
    (hcySt : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hSt : ∀ t z, z ∉ Q → conf t z ∈ St z)
    (cls : Fin m → ι) {κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s → cls s = cls s')
    (hcls : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    {T T' : ℕ} (hTT : T < T') (hT'L : T' ≤ L)
    (hmv : ∀ F ∈ Q, ∃ t, T ≤ t ∧ t < T' ∧ ∃ s, o t = some (F, s))
    (hkey : mcKey I (livePQ I Q St) conf o Q L κ T = mcKey I (livePQ I Q St) conf o Q L κ T') :
    False := by
  classical
  set Lv := livePQ I Q St
  have hLv : ∀ s, Lv s → I.owner s ∉ Q → s ∈ St (I.owner s) :=
    fun s hs h1 => hs.1.resolve_left h1
  have htwL : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s' :=
    fun s s' ht hl => htw s s' ht (Ne.symm (hl.2 s ht))
  -- the twin of a parked state owned by another token is linked only to that state
  have hother : ∀ z s, I.twin (conf T z) = some s → I.owner s ≠ z →
      ∀ u, I.twin u = some s → I.owner u ≠ I.owner s := by
    intro z s hs hne u hu
    have e := (hI _ _ hu).symm.trans (hI _ _ hs)
    rw [Option.some_inj] at e
    rw [e, hown]
    exact Ne.symm hne
  have hLX : ∀ z s, I.twin (conf T z) = some s → I.owner s ≠ z → I.owner s ∈ Q → Lv s :=
    fun z s hs hne hq => ⟨Or.inl hq, hother z s hs hne⟩
  have hLS : ∀ z s, I.twin (conf T z) = some s → I.owner s ≠ z → s ∈ St (I.owner s) → Lv s :=
    fun z s hs hne hs' => ⟨Or.inr hs', hother z s hs hne⟩
  have hF : ∀ F ∈ Q, conf T F = conf T' F ∧ sTwL I Lv (conf T) F = sTwL I Lv (conf T') F ∧
      chNextQ I Lv (conf T) Q F = chNextQ I Lv (conf T') Q F ∧
      chDiffQ I Lv conf o Q F T = chDiffQ I Lv conf o Q F T' ∧
      min (nEnt o F (conf T F) T L) κ = min (nEnt o F (conf T' F) T' L) κ := by
    intro F hFQ
    have e := congrFun hkey ⟨F, hFQ⟩
    simp only [mcKey, Prod.mk.injEq] at e
    exact e
  have hcSt : ∀ z, z ∉ Q → conf T z ∈ St z := hSt T
  -- the round counts of the choice tokens are positive
  have hr1 : ∀ F ∈ Q, 1 ≤ nEnt o F (conf T F) T T' := by
    intro F hFQ
    obtain ⟨t, ht1, ht2, s, hot⟩ := hmv F hFQ
    exact one_le_nEnt_of_move h.1 hT'L ht1 ht2 hot (hF F hFQ).1.symm
  -- every choice token stays active after `T'`
  have hact : ∀ F ∈ Q, nEnt o F (conf T F) T T' + κ ≤ nEnt o F (conf T F) T L := by
    intro F hFQ
    obtain ⟨hp, -, -, -, hc⟩ := hF F hFQ
    have hs := nEnt_split o F (conf T F) hTT.le hT'L
    have := hr1 F hFQ
    rw [← hp] at hc
    omega
  -- tokens in the class of a choice token re-enter their positions often enough
  have hrcy : ∀ z F, F ∈ Q → cls (conf T z) = cls (conf T F) →
      nEnt o F (conf T F) T T' ≤ nEnt o z (conf T z) T L := by
    intro z F hFQ hc
    have h1 := hrig _ _ hc.symm T L le_rfl
    simp only [hown] at h1
    have := hact F hFQ
    omega
  -- equal keys along stretches
  have hnext : ∀ F G, F ∈ Q → F ∈ periodicPts (ptwL I Lv (conf T)) → G ∈ Q →
      NextChQ (ptwL I Lv (conf T)) Q F G →
      nEnt o G (sTwL I Lv (conf T) G) T T' = nEnt o F (conf T F) T T' := by
    intro F G hFQ hFP hGQ hn
    obtain ⟨hp, -, ht, hd, -⟩ := hF F hFQ
    exact next_cntQ hTT.le hp (hF G hGQ).2.1 ht hd hFP hGQ hn
  by_cases hQP : ∃ F ∈ Q, F ∈ periodicPts (ptwL I Lv (conf T))
  · -- a choice token is periodic: park the stretches
    obtain ⟨z₀, hz₀Q, hz₀P⟩ := hQP
    refine park_false_stLQ hI h hown hval St hfol hcySt hSt hTT.le hT'L
      (stretchRQ (ptwL I Lv (conf T)) Q (fun F => nEnt o F (conf T F) T T')) ?_ ?_
      (stretchRQ_covL hLX hLS (fun F hFQ => hr1 F hFQ) hnext) (z₀ := z₀) ?_
    · intro F hFQ h1
      rw [stretchRQ_ch hFQ] at h1 ⊢
      split_ifs at h1 ⊢ with hP
      · exact ⟨rfl, (hF F hFQ).1.symm⟩
      · omega
    · intro z hz
      rw [stretchRQ_cy hz]
      refine Finset.sup_le (fun F hFQ => ?_)
      split_ifs with hs
      · exact hrcy z F hFQ (cls_stretchLQ cls htwL hcls hLv hcSt hs)
      · exact Nat.zero_le _
    · rw [stretchRQ_ch hz₀Q]
      simp only [hz₀P, ↓reduceIte]
      exact hr1 z₀ hz₀Q
  · -- no choice token is periodic: park the cycle reached from a choice token with one round
    push Not at hQP
    obtain ⟨F₀, hF₀⟩ := hQ
    obtain ⟨n, hn⟩ := exists_iter_mem_periodicPts (ptwL I Lv (conf T)) F₀
    obtain ⟨G₀, hG₀Q, hwcls⟩ := cls_orbitLQ cls htwL hcls hLv hcSt hF₀ n
    set w := (ptwL I Lv (conf T))^[n] F₀ with hw
    have hcycP : ∀ j, (ptwL I Lv (conf T))^[j] w ∈ periodicPts (ptwL I Lv (conf T)) :=
      fun j => iter_mem_periodicPts hn j
    have hcycne : ∀ j, (ptwL I Lv (conf T))^[j] w ∉ Q :=
      fun j hj => hQP _ hj (hcycP j)
    have hcyccls : ∀ j, cls (conf T ((ptwL I Lv (conf T))^[j] w)) = cls (conf T w) := fun j =>
      cls_iterLQ cls htwL hcls hLv hcSt j (fun i _ _ => hcycne i)
    refine park_false_stLQ hI h hown hval St hfol hcySt hSt hTT.le hT'L
      (orbitR (ptwL I Lv (conf T)) w) ?_ ?_ ?_ (z₀ := w) ?_
    · intro F hFQ h1
      exfalso
      simp only [orbitR] at h1
      split_ifs at h1 with hj
      · obtain ⟨j, hj⟩ := hj
        exact hcycne j (by rw [hj]; exact hFQ)
      · omega
    · intro z _
      simp only [orbitR]
      split_ifs with hj
      · obtain ⟨j, rfl⟩ := hj
        exact le_trans (hr1 G₀ hG₀Q) (hrcy _ G₀ hG₀Q ((hcyccls j).trans hwcls))
      · exact Nat.zero_le _
    · intro z hz s' htw' hne
      simp only [orbitR] at hz ⊢
      split_ifs at hz with hj
      swap
      · omega
      obtain ⟨j, rfl⟩ := hj
      -- a live link stays on the cycle
      have hmem : Lv s' → ∃ j', (ptwL I Lv (conf T))^[j'] w = I.owner s' := by
        intro hl
        have hu : ptwL I Lv (conf T) ((ptwL I Lv (conf T))^[j] w) = I.owner s' :=
          ptwL_of_live htw' hl
        exact ⟨j + 1, by rw [iterate_succ_apply', hu]⟩
      refine ⟨fun huc => ?_, fun _ hst => by simp [hmem (hLS _ _ htw' hne hst)]⟩
      exfalso
      obtain ⟨j', hj'⟩ := hmem (hLX _ _ htw' hne huc)
      exact hcycne j' (by rw [hj']; exact huc)
    · simp only [orbitR]
      split_ifs with h0
      · exact le_rfl
      · exact absurd ⟨0, rfl⟩ h0

/-! ### Samples -/

section Samples

variable (o : ℕ → Option (Fin k × Fin m)) (Q : Finset (Fin k)) (L : ℕ)

/-- Every token of `Q` moves in `[a, b)`. -/
def AllMove (a b : ℕ) : Prop := ∀ F ∈ Q, ∃ t, a ≤ t ∧ t < b ∧ ∃ s, o t = some (F, s)

open Classical in
/-- The sample after `a`: the first `b ≤ L` such that every token of `Q` moves in `[a, b)`
(`L + 1` if there is none). -/
noncomputable def nextSamp (a : ℕ) : ℕ :=
  if h : ∃ b, a < b ∧ b ≤ L ∧ AllMove o Q a b then Nat.find h else L + 1

/-- The samples: `samp 0 = 0` and `samp (j + 1) = nextSamp (samp j)`. -/
noncomputable def samp : ℕ → ℕ
  | 0 => 0
  | j + 1 => nextSamp o Q L (samp j)

variable {o Q L}

lemma not_allMove_self (hQ : Q.Nonempty) (a : ℕ) : ¬ AllMove o Q a a := by
  intro h
  obtain ⟨F, hF⟩ := hQ
  obtain ⟨t, h1, h2, -⟩ := h F hF
  omega

lemma frozen_of_not_allMove {a b : ℕ} (h : ¬ AllMove o Q a b) :
    ∃ F ∈ Q, ∀ t, a ≤ t → t < b → ∀ s, o t ≠ some (F, s) := by
  unfold AllMove at h
  push Not at h
  exact h

/-- A sample `b ≤ L` after `a`: every token of `Q` moves in `[a, b)`, but not in `[a, b - 1)`. -/
lemma nextSamp_spec (hQ : Q.Nonempty) {a : ℕ} (h : nextSamp o Q L a ≤ L) :
    a < nextSamp o Q L a ∧ AllMove o Q a (nextSamp o Q L a) ∧
      ¬ AllMove o Q a (nextSamp o Q L a - 1) := by
  classical
  unfold nextSamp at h ⊢
  split_ifs at h ⊢ with hex
  · obtain ⟨h1, -, h3⟩ := Nat.find_spec hex
    refine ⟨h1, h3, fun hc => ?_⟩
    by_cases ha : a < Nat.find hex - 1
    · exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨ha, by omega, hc⟩
    · have e : Nat.find hex - 1 = a := by omega
      rw [e] at hc
      exact not_allMove_self hQ a hc
  · omega

/-- After the last sample `a`, not every token of `Q` moves in `[a, L)`. -/
lemma nextSamp_last (hQ : Q.Nonempty) {a : ℕ} (ha : a ≤ L) (h : L < nextSamp o Q L a) :
    ¬ AllMove o Q a L := by
  classical
  intro hc
  unfold nextSamp at h
  split_ifs at h with hex
  · have := (Nat.find_spec hex).2.1
    omega
  · rcases Nat.lt_or_ge a L with hlt | hge
    · exact hex ⟨L, hlt, le_rfl, hc⟩
    · have e : a = L := by omega
      subst e
      exact not_allMove_self hQ a hc

end Samples

/-! ### Counting -/

/-- The number of keys over a choice set of size `q`. -/
def mcN (m k κ q : ℕ) : ℕ := (m * m * (k + 1) * (2 * κ + 1) * (κ + 1)) ^ q

/-- **Any number of choice tokens over live classes.**  The setting of `two_choice_live` with the
two choice tokens `X`, `Y` replaced by a nonempty set `Q`: every token outside `Q` follows `nxt z`
and stays in its live set `St z` (with `OnEveryReturn` on it), classes are constant on live states
of tokens outside `Q` (`hcls`), twins of different owners share a class (`htw`), and entries inside
a class differ by at most `κ` (`hrig`).  If a window in which some token of `Q` stands still has at
most `B₃` moves (`hone`), a cheapest run has at most `mcN m k κ Q.card · (B₃ + 1)` moves.

*Samples* (`samp`): `0`, then repeatedly the first time by which every token of `Q` has moved since
the previous sample.  Keys (`mcKey`) at samples are pairwise different (`eqKey_false_liveQ`), so
there are at most `mcN m k κ Q.card` samples, and between two samples, and after the last one,
some token of `Q` stands still except for at most one move (`hone`). -/
theorem many_choice_live {ι : Type*} {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {Q : Finset (Fin k)} (hQ : Q.Nonempty) {nxt : Fin k → Fin m → Fin m}
    (St : Fin k → Set (Fin m)) (hfol : ∀ z, z ∉ Q → I.Follows z (nxt z))
    (hcySt : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hSt : ∀ t z, z ∉ Q → conf t z ∈ St z)
    (cls : Fin m → ι) {κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s → cls s = cls s')
    (hcls : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (B₃ : ℕ)
    (hone : ∀ A B, A ≤ B → B ≤ L → (∃ F ∈ Q, ∀ t, A ≤ t → t < B → ∀ s, o t ≠ some (F, s)) →
      segMoves o A B ≤ B₃) :
    nMoves o L ≤ mcN m k κ Q.card * (B₃ + 1) := by
  classical
  have hLv : ∀ s, livePQ I Q St s → I.owner s ∉ Q → s ∈ St (I.owner s) :=
    fun s hs h1 => hs.1.resolve_left h1
  have htwL : ∀ s s', I.twin s = some s' → livePQ I Q St s' → cls s = cls s' :=
    fun s s' ht hl => htw s s' ht (Ne.symm (hl.2 s ht))
  -- one step between samples
  have hstep : ∀ j, samp o Q L (j + 1) ≤ L → samp o Q L j < samp o Q L (j + 1) ∧
      AllMove o Q (samp o Q L j) (samp o Q L (j + 1)) ∧
      segMoves o (samp o Q L j) (samp o Q L (j + 1)) ≤ B₃ + 1 := by
    intro j hj
    have hs : samp o Q L (j + 1) = nextSamp o Q L (samp o Q L j) := rfl
    rw [hs] at hj ⊢
    obtain ⟨h1, h2, h3⟩ := nextSamp_spec hQ hj
    refine ⟨h1, h2, ?_⟩
    have e1 := hone (samp o Q L j) (nextSamp o Q L (samp o Q L j) - 1) (by omega) (by omega)
      (frozen_of_not_allMove h3)
    have e2 := segMoves_split (o := o) (show samp o Q L j ≤ nextSamp o Q L (samp o Q L j) - 1 by
      omega) (show nextSamp o Q L (samp o Q L j) - 1 ≤ nextSamp o Q L (samp o Q L j) by omega)
    have e3 := segMoves_one (o := o) (nextSamp o Q L (samp o Q L j) - 1)
    rw [show nextSamp o Q L (samp o Q L j) - 1 + 1 = nextSamp o Q L (samp o Q L j) by omega]
      at e3
    omega
  -- samples increase while they stay in the run
  have hmono : ∀ j, samp o Q L j ≤ L → ∀ i ≤ j, samp o Q L i ≤ samp o Q L j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      have := (hstep j hj).1
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact le_trans (ih (by omega) i (by omega)) this.le
      · rw [show i = j + 1 by omega]
  have hidx : ∀ j, samp o Q L j ≤ L → j ≤ samp o Q L j := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      have := (hstep j hj).1
      have := ih (by omega)
      omega
  -- the last sample
  have hex : ∃ j, L < samp o Q L (j + 1) := by
    refine ⟨L, ?_⟩
    by_contra hc
    push Not at hc
    have := hidx (L + 1) hc
    omega
  obtain ⟨J, hJdef⟩ : ∃ J, J = Nat.find hex := ⟨_, rfl⟩
  have hJ1 : L < samp o Q L (J + 1) := by rw [hJdef]; exact Nat.find_spec hex
  have hJle : ∀ j ≤ J, samp o Q L j ≤ L := by
    intro j hj
    cases j with
    | zero => exact Nat.zero_le L
    | succ j =>
      have := Nat.find_min hex (show j < Nat.find hex by omega)
      push Not at this
      exact this
  -- samples are separated by moves of every token of `Q`
  have hdist : ∀ i j, i < j → j ≤ J → samp o Q L i < samp o Q L j ∧
      AllMove o Q (samp o Q L i) (samp o Q L j) := by
    intro i j hij hj
    obtain ⟨h1, h2, -⟩ := hstep i (hJle (i + 1) (by omega))
    have h3 := hmono j (hJle j hj) (i + 1) hij
    refine ⟨by omega, fun F hF => ?_⟩
    obtain ⟨t, ht1, ht2, ht3⟩ := h2 F hF
    exact ⟨t, ht1, by omega, ht3⟩
  -- moves up to a sample
  have hpre : ∀ j ≤ J, segMoves o 0 (samp o Q L j) ≤ j * (B₃ + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : segMoves o 0 (samp o Q L 0) = 0 := by
        show segMoves o 0 0 = 0
        unfold segMoves
        simp
      omega
    | succ j ih =>
      intro hj
      obtain ⟨h1, -, h3⟩ := hstep j (hJle (j + 1) hj)
      have e := segMoves_split (o := o) (Nat.zero_le (samp o Q L j)) h1.le
      have := ih (by omega)
      rw [Nat.succ_mul]
      omega
  -- moves after the last sample
  have hlast : segMoves o (samp o Q L J) L ≤ B₃ :=
    hone _ _ (hJle J le_rfl) le_rfl
      (frozen_of_not_allMove (nextSamp_last hQ (hJle J le_rfl) hJ1))
  -- samples have pairwise different keys
  have hcnt : J + 1 ≤ mcN m k κ Q.card := by
    rw [mcN, ← card_mcKeySet (m := m) Q κ]
    have := Finset.card_le_card_of_injOn (s := Finset.range (J + 1))
      (t := mcKeySet (m := m) Q κ)
      (fun j => mcKey I (livePQ I Q St) conf o Q L κ (samp o Q L j)) ?_ ?_
    · simpa using this
    · intro j hj
      have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      exact Finset.mem_coe.2 (mcKey_mem cls hrig htwL hcls hLv (hown _) (hSt _)
        (hJle j (by omega)))
    · intro i hi j hj he
      have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨h1, h2⟩ := hdist i j hlt (by omega)
        exact eqKey_false_liveQ hI h hown hval hQ St hfol hcySt hSt cls hrig htw hcls h1
          (hJle j (by omega)) h2 he
      · obtain ⟨h1, h2⟩ := hdist j i hlt (by omega)
        exact eqKey_false_liveQ hI h hown hval hQ St hfol hcySt hSt cls hrig htw hcls h1
          (hJle i (by omega)) h2 he.symm
  have e0 : nMoves o L = segMoves o 0 L := by
    unfold nMoves segMoves; rw [Finset.range_eq_Ico]
  have e1 := segMoves_split (o := o) (Nat.zero_le (samp o Q L J)) (hJle J le_rfl)
  have e2 := hpre J le_rfl
  calc nMoves o L ≤ J * (B₃ + 1) + B₃ := by omega
    _ ≤ (J + 1) * (B₃ + 1) := by rw [Nat.succ_mul]; omega
    _ ≤ mcN m k κ Q.card * (B₃ + 1) := Nat.mul_le_mul_right _ hcnt

/-! ### Live classes over a choice set -/

/-- The live class graph over a choice set `Q`: the twin pairs of different owners, and pairs of
live states of one token outside `Q`. -/
def liveGraphQ (I : Inst k m) (Q : Finset (Fin k)) (St : Fin k → Set (Fin m)) :
    SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun s s' =>
    (I.twin s = some s' ∧ I.owner s' ≠ I.owner s) ∨ (I.owner s = I.owner s' ∧ I.owner s ∉ Q ∧
      s ∈ St (I.owner s) ∧ s' ∈ St (I.owner s))

/-- The live class of a state over `Q`: its connected component in `liveGraphQ`. -/
def liveClsQ (I : Inst k m) (Q : Finset (Fin k)) (St : Fin k → Set (Fin m)) (s : Fin m) :
    (liveGraphQ I Q St).ConnectedComponent :=
  (liveGraphQ I Q St).connectedComponentMk s

lemma liveClsQ_twin {I : Inst k m} {Q : Finset (Fin k)} {St : Fin k → Set (Fin m)} {s s' : Fin m}
    (htw : I.twin s = some s') (hne : I.owner s' ≠ I.owner s) :
    liveClsQ I Q St s = liveClsQ I Q St s' := by
  by_cases he : s = s'
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl (Or.inl ⟨htw, hne⟩)⟩))

lemma liveClsQ_live {I : Inst k m} {Q : Finset (Fin k)} {z : Fin k} {St : Fin k → Set (Fin m)}
    (hz : z ∉ Q) {s s' : Fin m} (hs : s ∈ St z) (hs' : s' ∈ St z) (ho : I.owner s = z)
    (ho' : I.owner s' = z) : liveClsQ I Q St s = liveClsQ I Q St s' := by
  by_cases he : s = s'
  · rw [he]
  · subst ho
    exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl (Or.inr ⟨ho'.symm, hz, hs, hs'⟩)⟩))

section LiveRigidityQ

variable {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    {Q : Finset (Fin k)} {St : Fin k → Set (Fin m)} {nxt : Fin k → Fin m → Fin m}
    (hfol : ∀ z, z ∉ Q → I.Follows z (nxt z))
    (hcyc : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
include hI h hown hfol hcyc

/-- **One edge of the live class graph over `Q`** changes entry counts by at most one. -/
lemma nEnt_adjLQ {s u : Fin m} (hadj : (liveGraphQ I Q St).Adj s u) (a b : ℕ) (hb : b ≤ L) :
    nEnt o (I.owner s) s a b ≤ nEnt o (I.owner u) u a b + 1 := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 hadj with
    ⟨hne, (⟨htw, hno⟩ | ⟨he, hQ, hs, hu⟩) | (⟨htw, hno⟩ | ⟨he, hQ, hu, hs⟩)⟩
  · exact nEnt_twin_le hI h htw rfl hno a b hb
  · rw [← he]
    exact nEnt_cycle_le h.1 (hfol _ hQ) (hown · _) (Ne.symm hne)
      (hcyc _ hQ u hu s hs (Ne.symm hne)) a b hb
  · exact nEnt_twin_le hI h (hI _ _ htw) rfl (Ne.symm hno) a b hb
  · rw [he]
    rw [he] at hQ hu hs
    exact nEnt_cycle_le h.1 (hfol _ hQ) (hown · _) (Ne.symm hne)
      (hcyc _ hQ u hu s hs (Ne.symm hne)) a b hb

/-- Along a walk of the live class graph over `Q`, entry counts change by at most the length. -/
lemma nEnt_walkLQ (a b : ℕ) (hb : b ≤ L) {s u : Fin m} (p : (liveGraphQ I Q St).Walk s u) :
    nEnt o (I.owner s) s a b ≤ nEnt o (I.owner u) u a b + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := nEnt_adjLQ hI h hown hfol hcyc hadj a b hb
    omega

/-- **Rigidity inside a live class over `Q`** with `κ = m`. -/
theorem liveClsQ_rig : ∀ s s', liveClsQ I Q St s = liveClsQ I Q St s' → ∀ a b, b ≤ L →
    nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + m := by
  intro s s' hc a b hb
  have hr : (liveGraphQ I Q St).Reachable s s' := SimpleGraph.ConnectedComponent.exact hc
  refine hr.elim_path (fun q => ?_)
  have h1 := nEnt_walkLQ hI h hown hfol hcyc a b hb q.1
  have h2 := q.2.length_lt
  simp only [Fintype.card_fin] at h2
  omega

end LiveRigidityQ

/-! ### Induction on the number of choice tokens -/

/-- The bound for `q` choice tokens over live cycles: `dcB k m` for `q = 0`, and
`mcN m k m (q + 1) · (mlB m k q + 1)` for `q + 1`. -/
def mlB (m k : ℕ) : ℕ → ℕ
  | 0 => dcB k m
  | q + 1 => mcN m k m (q + 1) * (mlB m k q + 1)

/-- `manyLive_bound` by induction on the number `q` of choice tokens. -/
theorem manyLive_bound_aux (q : ℕ) : ∀ {I : Inst k m}, I.SymmTwin →
    ∀ (Q : Finset (Fin k)), Q.card = q → ∀ {St : Fin k → Set (Fin m)}
    {nxt : Fin k → Fin m → Fin m},
    (∀ z, z ∉ Q → ∀ s s', I.owner s = z → I.edge s s' →
      s ∈ St z ∧ s' ∈ St z ∧ s' = nxt z s) →
    (∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s) →
    ∀ {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}, IsShortest I conf o L →
    (∀ z, I.owner (conf 0 z) = z) → Valid I (conf 0) →
    (∀ t ≤ L, ∀ z, z ∉ Q → conf t z ∈ St z) →
    nMoves o L ≤ mlB m k q := by
  classical
  induction q with
  | zero =>
    intro I hI Q hq St nxt hed hcyc conf o L h hown hval hSt
    have hQ : Q = ∅ := Finset.card_eq_zero.1 hq
    subst hQ
    have e0 : nMoves o L = segMoves o 0 L := by
      unfold nMoves segMoves; rw [Finset.range_eq_Ico]
    by_cases hk : k = 0
    · subst hk
      have : nMoves o L = 0 := by
        unfold nMoves
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ hne
        cases hot : o t with
        | none => exact hne hot
        | some p => exact p.1.elim0
      rw [this]
      exact Nat.zero_le _
    · have hw := live_window hI h hown hval (W := ⟨0, by omega⟩) (St := St) (nxt := nxt)
        (Nat.zero_le L) le_rfl
        (fun z _ => Or.inl ⟨hed z (Finset.notMem_empty z), hcyc z (Finset.notMem_empty z)⟩)
      rw [e0]
      exact hw
  | succ q ih =>
    intro I hI Q hq St nxt hed hcyc conf o L h hown hval hSt
    have hQ : Q.Nonempty := Finset.card_pos.1 (by omega)
    have hownt := owner_conf h.1 hown
    have hvalt := valid_run hI h.1 hval
    have h' := isShortest_trunc h
    have hown' : ∀ t z, I.owner (conf (min t L) z) = z :=
      fun t z => hownt _ (min_le_right _ _) z
    have hval' : ∀ t z z', z ≠ z' → I.twin (conf (min t L) z) ≠ some (conf (min t L) z') :=
      fun t z z' hzz => hvalt _ (min_le_right _ _) z z' hzz
    have hfol : ∀ z, z ∉ Q → I.Follows z (nxt z) :=
      fun z hz s s' ho he => (hed z hz s s' ho he).2.2
    have hb := many_choice_live hI h' hown' hval' hQ (nxt := nxt)
      (fun z => {s | s ∈ St z ∧ I.owner s = z}) hfol
      (fun z hz s hs s' hs' hne => hcyc z hz s hs.1 s' hs'.1 hne)
      (fun t z hz => ⟨hSt _ (min_le_right _ _) z hz, hown' t z⟩)
      (liveClsQ I Q St) (κ := m)
      (liveClsQ_rig hI h' hown' hfol hcyc) (fun s s' htw hne => liveClsQ_twin htw hne)
      (fun z hz s hs s' hs' => liveClsQ_live hz hs.1 hs'.1 hs.2 hs'.2)
      (mlB m k q) ?_
    · rw [hq] at hb
      exact hb
    · -- a window in which `F ∈ Q` stands still has `q` choice tokens
      rintro A B hAB hBL ⟨F, hFQ, hfr⟩
      have hsh := isShortest_shift h hAB hBL
      have hcF : ∀ r ≤ B - A, conf (A + r) F = conf A F := fun r hr =>
        conf_const h.1 (by omega : A ≤ A + r) (by omega : A + r ≤ L)
          (fun t h1 h2 s => hfr t h1 (by omega) s)
      have hin : ∀ r ≤ B - A, ∀ z, conf (A + r) z ∈
          Function.update (fun _ => (Set.univ : Set (Fin m))) F {conf A F} z := by
        intro r hr z
        by_cases hz : z = F
        · subst hz
          rw [Function.update_self]
          exact hcF r hr
        · rw [Function.update_of_ne hz]
          exact Set.mem_univ _
      have hrun₁ : IsRun (I.restrict (Function.update (fun _ => Set.univ) F {conf A F}))
          (fun r => conf (A + r)) (fun r => o (A + r)) (B - A) :=
        isRun_restrict hsh.1 (fun r hr z => hownt (A + r) (by omega) z) hin
      have hsh₁ : IsShortest (I.restrict (Function.update (fun _ => Set.univ) F {conf A F}))
          (fun r => conf (A + r)) (fun r => o (A + r)) (B - A) := by
        refine ⟨hrun₁, fun N hN => ?_⟩
        obtain ⟨cf, of, Lf, hrf, h0f, hLf, hNf⟩ := hN
        exact hsh.2 N ⟨cf, of, Lf, isRun_of_restrict hrf, h0f, hLf, hNf⟩
      have hb := ih (I := I.restrict (Function.update (fun _ => Set.univ) F {conf A F})) hI
        (Q.erase F) (by rw [Finset.card_erase_of_mem hFQ]; omega)
        (St := Function.update St F {conf A F}) (nxt := Function.update nxt F (fun _ => conf A F))
        (fun z hz s s' hos he => by
          obtain ⟨he', hsSt, hs'St⟩ := he
          have hos' : I.owner s = z := hos
          rw [hos'] at hsSt hs'St
          by_cases hzF : z = F
          · subst hzF
            rw [Function.update_self] at hsSt hs'St
            rw [Function.update_self, Function.update_self]
            exact ⟨hsSt, hs'St, hs'St⟩
          · have hzQ : z ∉ Q := fun hq => hz (Finset.mem_erase.2 ⟨hzF, hq⟩)
            rw [Function.update_of_ne hzF, Function.update_of_ne hzF]
            exact hed z hzQ s s' hos' he')
        (fun z hz s hs s' hs' hne => by
          by_cases hzF : z = F
          · subst hzF
            rw [Function.update_self] at hs hs'
            exact absurd (hs.trans hs'.symm) hne
          · have hzQ : z ∉ Q := fun hq => hz (Finset.mem_erase.2 ⟨hzF, hq⟩)
            rw [Function.update_of_ne hzF] at hs hs' ⊢
            exact hcyc z hzQ s hs s' hs' hne)
        hsh₁ (fun z => hownt A (by omega) z) (hvalt A (by omega))
        (fun t ht z hz => by
          by_cases hzF : z = F
          · subst hzF
            rw [Function.update_self]
            exact hcF t ht
          · have hzQ : z ∉ Q := fun hq => hz (Finset.mem_erase.2 ⟨hzF, hq⟩)
            rw [Function.update_of_ne hzF]
            exact hSt (A + t) (by omega) z hzQ)
      rw [nMoves_shift o A B hAB] at hb
      exact hb

/-- **Any fixed number of choice tokens over live cycles.**  If every token outside a set `Q`
moves only along `nxt z` inside its live set `St z`, with `OnEveryReturn` on `St z`, and stays in
`St z`, a cheapest run has at most `mlB m k Q.card` moves: `many_choice_live` with the live classes
over `Q` (`κ = m`), and `hone` by induction (in a window in which `F ∈ Q` stands still, `F` is
frozen and only `Q.erase F` are choice tokens). -/
theorem manyLive_bound {I : Inst k m} (hI : I.SymmTwin)
    (Q : Finset (Fin k)) {St : Fin k → Set (Fin m)} {nxt : Fin k → Fin m → Fin m}
    (hed : ∀ z, z ∉ Q → ∀ s s', I.owner s = z → I.edge s s' →
      s ∈ St z ∧ s' ∈ St z ∧ s' = nxt z s)
    (hcyc : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    (hSt : ∀ t ≤ L, ∀ z, z ∉ Q → conf t z ∈ St z) :
    nMoves o L ≤ mlB m k Q.card :=
  manyLive_bound_aux Q.card hI Q rfl hed hcyc h hown hval hSt

/-! ### Any fixed number of doubly-cyclic tokens -/

/-- The polynomial bound (for fixed `q`) for `q` doubly-cyclic tokens. -/
def mdcP (m k B q : ℕ) : ℕ :=
  (k * (2 * (m * (m * B + 1)) + 1) + 1) * (mlB m k q + 1)

/-- **Any fixed number of doubly-cyclic tokens among almost-cyclic tokens.**  Every token outside
`Q` has a live cycle `St z` (no chords), a set `Bd z` of states entered at most `B` times, and a
rank as in `almostCyclic_bound`; the tokens of `Q` are arbitrary.  Then a cheapest run has at most
`mdcP m k B Q.card` moves: segment the run at the special moves of the tokens outside `Q` (few, by
`zSp_le` and `nEnt_le_bd`); each segment, shifted and restricted to the live sets
(`Inst.restrict`), is a cheapest run to which `manyLive_bound` applies. -/
theorem manyDoublyCyclic_bound {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0)) (Q : Finset (Fin k))
    (St : Fin k → Set (Fin m)) (nxt : Fin k → Fin m → Fin m)
    (hfol : ∀ z, z ∉ Q → ∀ s s', s ∈ St z → s' ∈ St z → I.edge s s' → I.owner s = z →
      s' = nxt z s)
    (hcyc : ∀ z, z ∉ Q → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (Bd : Fin k → Finset (Fin m)) (ρ : Fin k → Fin m → ℕ)
    (hρc : ∀ z, z ∉ Q → ∀ s s', s ∈ St z → s' ∈ St z → ρ z s = ρ z s')
    (hρ : ∀ z, z ∉ Q → ∀ s s', I.owner s = z → I.edge s s' → s ∉ Bd z → s' ∉ Bd z →
      ¬ (s ∈ St z ∧ s' ∈ St z) → ρ z s < ρ z s')
    {B : ℕ} (hB : ∀ z, z ∉ Q → ∀ d ∈ Bd z, nEnt o z d 0 L ≤ B) :
    nMoves o L ≤ mdcP m k B Q.card := by
  classical
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  let S2 : Fin k → Set (Fin m) := fun z => if z ∈ Q then Set.univ else St z
  have hS2Q : ∀ z, z ∈ Q → S2 z = Set.univ := fun z hz => ite_eq_left hz
  have hS2 : ∀ z, z ∉ Q → S2 z = St z := fun z hz => ite_eq_right hz
  -- the special moves are few
  have hz : ∀ z, zSp S2 conf o z 0 L ≤ 2 * (m * (m * B + 1)) + 1 := by
    intro z
    have e1 := zSp_le h.1 S2 z
    by_cases hzQ : z ∈ Q
    · have : (Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ S2 z)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro s _ hs; rw [hS2Q z hzQ] at hs
        exact hs.2 trivial
      rw [this, Finset.sum_empty] at e1
      omega
    have e2 : (Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ S2 z)).sum
        (fun s => nEnt o z s 0 L) ≤ m * (m * B + 1) := by
      calc _ ≤ ∑ _s ∈ Finset.univ.filter (fun s => I.owner s = z ∧ s ∉ S2 z), (m * B + 1) := by
            apply Finset.sum_le_sum
            intro s hs
            obtain ⟨_, hsS⟩ := (Finset.mem_filter.1 hs).2
            rw [hS2 z hzQ] at hsS
            by_cases hsB : s ∈ Bd z
            · have := hB z hzQ s hsB
              have : B ≤ m * B := Nat.le_mul_of_pos_left B (Fin.pos s)
              omega
            · have e := nEnt_le_bd h.1 hown (hρc z hzQ) (hρ z hzQ) hsS hsB (a := 0)
                (b := L) le_rfl
              have e' : ∑ d ∈ Bd z, nEnt o z d 0 L ≤ ∑ _d ∈ Bd z, B :=
                Finset.sum_le_sum (hB z hzQ)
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
  -- each segment has `Q.card` choice tokens over live cycles
  have hseg : ∀ a b, a ≤ b → b ≤ L → spMoves S2 conf o a b = 0 →
      segMoves o a b ≤ mlB m k Q.card := by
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
    have hbound := manyLive_bound (I := I₁) hI₁ Q (St := St₁) (nxt := nxt₁)
      (fun z hzQ s s' hs he => by
        obtain ⟨he', hsSt, hs'St⟩ := he
        have hos : I.owner s = z := hs
        rw [hos] at hsSt hs'St
        refine ⟨hsSt, hs'St, ?_⟩
        by_cases e : conf a z ∈ S2 z
        · rw [hSt₁y z e, hS2 z hzQ] at hsSt hs'St
          rw [hnxt₁y z e]
          exact hfol z hzQ s s' hsSt hs'St he' hos
        · rw [hSt₁n z e] at hs'St
          rw [hnxt₁n z e]
          exact hs'St)
      (fun z hzQ s hs s' hs' hne => by
        by_cases e : conf a z ∈ S2 z
        · rw [hSt₁y z e, hS2 z hzQ] at hs hs'
          rw [hnxt₁y z e]
          exact hcyc z hzQ s hs s' hs' hne
        · rw [hSt₁n z e] at hs hs'
          exact absurd (hs.trans hs'.symm) hne)
      hsh₁ (fun z => hownt a (by omega) z) (hvalt a (by omega)) (fun t ht z _ => hin t ht z)
    rw [← nMoves_shift o a b hab]
    exact hbound
  calc nMoves o L ≤ (spMoves S2 conf o 0 L + 1) * (mlB m k Q.card + 1) := nMoves_le_of_seg hseg
    _ ≤ mdcP m k B Q.card := Nat.mul_le_mul_right _ (by omega)

end MX
