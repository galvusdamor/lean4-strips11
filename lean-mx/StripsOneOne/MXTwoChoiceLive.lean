import StripsOneOne.MXTwoChoiceClasses

/-!
# Two choice tokens over live classes (HANDOFF.md §47)

The setting of `MXTwoChoiceClasses.lean` (two choice tokens `X ≠ Y`; every other token follows
`nxt z` and stays in a live set `St z` on which `OnEveryReturn` holds), but classes are only
required to be constant on the **live** states of a non-choice token:
`hcls : ∀ z ≠ X, Y, ∀ s s' ∈ St z, cls s = cls s'`.  This is the situation of segments of a run in
which almost-cyclic tokens stay on their live cycles (`doublyCyclic_bound` in `MXLive.lean`): the
classes are the components of the graph with all twin edges but same-token edges only between
live states.  A *dead* state of a non-choice token (outside `St z`) is never entered, but may be
twinned to a live state of another token, and the class may change across it.

**Dead links become sinks.**  A state is *live* (`liveP`) if it belongs to `X` or `Y` or lies in
the live set of its owner, and no state of its own owner is twinned to it.  The *live parked-twin
map* `ptwL` sends a token to the owner of the twin of its position if that twin is live, and to
itself otherwise.  Along a non-sink edge into a non-choice token the class is preserved (`htw`, then
`hcls` on the live twin and the live position, `cls_ptwL`), so stretches between choice tokens stay
inside one class.  At a sink no cover is needed: an untwinned state cannot block, the owner of a
dead twin never enters it, and a twin owned by the parked token itself never blocks it
(`round_delete_set'`, via `park_false_stL`, whose cover is required only for twins of other owners,
and for non-choice owners only for live twins).  So twins need to share a class only if their
owners differ (`htw`), and twin pairs inside one token are allowed: no `owner (twin s) ≠ owner s`
is assumed.

The cover state of a periodic choice token (`sTwL`) is the twin of its cycle predecessor's
position when that link is live; otherwise the token is a fixed point (a dead or missing twin)
and needs no cover, and `sTwL` is its own position.  With these replacements the argument of
`MXTwoChoiceClasses.lean` goes through verbatim: the keys (`ccKeyL`) have the same shape and range
(`ccKeySet`, at most `9 m⁴ (2κ + 1)² (κ + 1)²` values), equal keys at samples contradict
minimality (`eqKey_false_live`; in the case "neither `X` nor `Y` periodic" the orbit of `X` under
`ptwL` ends in a cycle of non-choice tokens — possibly a single sink — in the class of `p_X` or
`p_Y`, parked with one round), and sampling gives `two_choice_live_card` and `two_choice_live`.
-/

namespace MX

variable {k m : ℕ}

/-! ### The live parked-twin map -/

section LiveMap

open Function

/-- A state is *live* if it belongs to one of the choice tokens `X`, `Y` or lies in the live set
of its owner, and no state of its own owner is twinned to it.  A link from a token to a twin it
owns itself is a *sink*: a token never blocks itself, so such a link needs no cover. -/
def liveP (I : Inst k m) (X Y : Fin k) (St : Fin k → Set (Fin m)) (s : Fin m) : Prop :=
  (I.owner s = X ∨ I.owner s = Y ∨ s ∈ St (I.owner s)) ∧
    ∀ u, I.twin u = some s → I.owner u ≠ I.owner s

open Classical in
/-- The *live parked-twin map*: a token points to the owner of the twin of its state if that twin
is live, and to itself otherwise (untwinned state or dead twin: a *sink*). -/
noncomputable def ptwL (I : Inst k m) (Live : Fin m → Prop) (c : Conf k m) (z : Fin k) : Fin k :=
  match I.twin (c z) with
  | some s' => if Live s' then I.owner s' else z
  | none => z

open Classical in
/-- The cover state of a token `F` for the live parked-twin map: if `F` is periodic and the link
from its cycle predecessor is live, the twin of the predecessor's state; otherwise its own state. -/
noncomputable def sTwL (I : Inst k m) (Live : Fin m → Prop) (c : Conf k m) (F : Fin k) : Fin m :=
  if F ∈ periodicPts (ptwL I Live c) then
    match I.twin (c (cpred (ptwL I Live c) F)) with
    | some s' => if Live s' then s' else c F
    | none => c F
  else c F

variable {I : Inst k m} {Lv : Fin m → Prop} {c : Conf k m}

lemma ptwL_of_live {z : Fin k} {s' : Fin m} (h : I.twin (c z) = some s') (hl : Lv s') :
    ptwL I Lv c z = I.owner s' := by
  simp [ptwL, h, hl]

lemma ptwL_of_dead {z : Fin k} {s' : Fin m} (h : I.twin (c z) = some s') (hl : ¬ Lv s') :
    ptwL I Lv c z = z := by
  simp [ptwL, h, hl]

lemma ptwL_of_none {z : Fin k} (h : I.twin (c z) = none) : ptwL I Lv c z = z := by
  simp [ptwL, h]

/-- The live twin of the state of a periodic token `z` is the cover state of its owner. -/
lemma sTwL_eq {z : Fin k} {s' : Fin m} (hz : z ∈ periodicPts (ptwL I Lv c))
    (h : I.twin (c z) = some s') (hl : Lv s') : sTwL I Lv c (I.owner s') = s' := by
  have hf : ptwL I Lv c z = I.owner s' := ptwL_of_live h hl
  have hF : I.owner s' ∈ periodicPts (ptwL I Lv c) := hf ▸ apply_mem_periodicPts hz
  have hp : cpred (ptwL I Lv c) (I.owner s') = z := by rw [← hf]; exact cpred_apply hz
  simp [sTwL, hF, hp, h, hl]

/-- The cover state of a token is owned by it. -/
lemma owner_sTwL (hown : ∀ z, I.owner (c z) = z) (G : Fin k) : I.owner (sTwL I Lv c G) = G := by
  unfold sTwL
  split_ifs with hG
  · cases ht : I.twin (c (cpred (ptwL I Lv c) G)) with
    | none => simp [hown]
    | some s' =>
      by_cases hl : Lv s'
      · simp only [hl, ↓reduceIte]
        rw [← ptwL_of_live ht hl]
        exact apply_cpred hG
      · simp [hl, hown]
  · exact hown G

end LiveMap

/-! ### Classes along the live parked-twin map -/

section ClassesL

open Function

variable {ι : Type*} {I : Inst k m} {Lv : Fin m → Prop} {c : Conf k m} {X Y : Fin k}
  {St : Fin k → Set (Fin m)} (cls : Fin m → ι)

/-- One step of the live parked-twin map into a non-choice token keeps the class of the
position: along a live link by `htw` and `hcls` on live states; at a sink trivially. -/
lemma cls_ptwL (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ≠ X → I.owner s ≠ Y → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ≠ X → z ≠ Y → c z ∈ St z) {z : Fin k}
    (h1 : ptwL I Lv c z ≠ X) (h2 : ptwL I Lv c z ≠ Y) :
    cls (c (ptwL I Lv c z)) = cls (c z) := by
  cases ht : I.twin (c z) with
  | none => rw [ptwL_of_none ht]
  | some s' =>
    by_cases hl : Lv s'
    · rw [ptwL_of_live ht hl] at h1 h2 ⊢
      rw [htw _ _ ht hl]
      exact (hcls _ h1 h2 _ (hLv _ hl h1 h2) _ (hcSt _ h1 h2)).symm
    · rw [ptwL_of_dead ht hl]

/-- Iterating the live parked-twin map through non-choice tokens keeps the class. -/
lemma cls_iterL (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ≠ X → I.owner s ≠ Y → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ≠ X → z ≠ Y → c z ∈ St z) {F : Fin k} :
    ∀ n, (∀ j, 1 ≤ j → j ≤ n → (ptwL I Lv c)^[j] F ≠ X ∧ (ptwL I Lv c)^[j] F ≠ Y) →
      cls (c ((ptwL I Lv c)^[n] F)) = cls (c F) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hall
    have hn := hall (n + 1) (by omega) le_rfl
    rw [iterate_succ_apply'] at hn ⊢
    rw [cls_ptwL cls htw hcls hLv hcSt hn.1 hn.2]
    exact ih (fun j hj1 hj2 => hall j hj1 (by omega))

/-- **Stretches stay in one class.** -/
lemma cls_stretchL (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ≠ X → I.owner s ≠ Y → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ≠ X → z ≠ Y → c z ∈ St z) {F z : Fin k}
    (hs : Stretch (ptwL I Lv c) X Y F z) : cls (c z) = cls (c F) := by
  obtain ⟨-, i, -, hz, hall⟩ := hs
  rw [← hz]
  exact cls_iterL cls htw hcls hLv hcSt i hall

/-- The cover state of a periodic token lies in the class of its cycle predecessor's position. -/
lemma cls_sTwL (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s') {G : Fin k}
    (hG : G ∈ periodicPts (ptwL I Lv c)) :
    cls (sTwL I Lv c G) = cls (c (cpred (ptwL I Lv c) G)) := by
  have hfix : ptwL I Lv c (cpred (ptwL I Lv c) G) = cpred (ptwL I Lv c) G →
      cls (c G) = cls (c (cpred (ptwL I Lv c) G)) := by
    intro h1
    rw [apply_cpred hG] at h1
    rw [← h1]
  unfold sTwL
  rw [ite_eq_left hG]
  cases ht : I.twin (c (cpred (ptwL I Lv c) G)) with
  | none => exact hfix (ptwL_of_none ht)
  | some s' =>
    by_cases hl : Lv s'
    · simp only [hl, ↓reduceIte]
      exact (htw _ _ ht hl).symm
    · simp only [hl, ↓reduceIte]
      exact hfix (ptwL_of_dead ht hl)

/-- **The cover state of the next choice token** lies in the class of `F`'s position. -/
lemma cls_nextL (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ≠ X → I.owner s ≠ Y → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ≠ X → z ≠ Y → c z ∈ St z) {F G : Fin k}
    (hF : F ∈ periodicPts (ptwL I Lv c)) (hn : NextCh (ptwL I Lv c) X Y F G) :
    cls (sTwL I Lv c G) = cls (c F) := by
  obtain ⟨i, hi, hG, hall⟩ := hn
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hfz : ptwL I Lv c ((ptwL I Lv c)^[j] F) = G := by
    rw [← iterate_succ_apply' (ptwL I Lv c)]; exact hG
  have hzP : (ptwL I Lv c)^[j] F ∈ periodicPts (ptwL I Lv c) := iter_mem_periodicPts hF _
  have hGP : G ∈ periodicPts (ptwL I Lv c) := hfz ▸ apply_mem_periodicPts hzP
  rw [cls_sTwL cls htw hGP, ← hfz, cpred_apply hzP]
  exact cls_iterL cls htw hcls hLv hcSt j (fun j' hj1 hj2 => hall j' hj1 (by omega))

/-- The positions along the orbit of `X` lie in the class of `X` or of `Y`. -/
lemma cls_orbitL (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ≠ X → I.owner s ≠ Y → s ∈ St (I.owner s))
    (hcSt : ∀ z, z ≠ X → z ≠ Y → c z ∈ St z) :
    ∀ n, cls (c ((ptwL I Lv c)^[n] X)) = cls (c X) ∨
      cls (c ((ptwL I Lv c)^[n] X)) = cls (c Y) := by
  intro n
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    by_cases h1 : ptwL I Lv c ((ptwL I Lv c)^[n] X) = X
    · rw [h1]; exact Or.inl rfl
    by_cases h2 : ptwL I Lv c ((ptwL I Lv c)^[n] X) = Y
    · rw [h2]; exact Or.inr rfl
    rw [cls_ptwL cls htw hcls hLv hcSt h1 h2]
    exact ih

end ClassesL

/-! ### Keys -/

section KeysL

open Function

open Classical in
/-- The tag of the next choice token after `F` on its cycle of the live parked-twin map: `0` if
`F` is not periodic, `1` for `X`, `2` for `Y`. -/
noncomputable def chTagL (I : Inst k m) (Lv : Fin m → Prop) (c : Conf k m) (X Y F : Fin k) : ℕ :=
  if F ∈ periodicPts (ptwL I Lv c) then (if NextCh (ptwL I Lv c) X Y F X then 1 else 2) else 0

open Classical in
/-- The next choice token after `F` (meaningful if `F` is a periodic choice token). -/
noncomputable def chNextL (I : Inst k m) (Lv : Fin m → Prop) (c : Conf k m) (X Y F : Fin k) :
    Fin k :=
  if NextCh (ptwL I Lv c) X Y F X then X else Y

open Classical in
/-- The difference `N(s_G) − N(p_F)` of entry counts on `[0, t)` between the cover state of the
next choice token `G` after `F` and the position of `F` (`0` if `F` is not periodic). -/
noncomputable def chDiffL (I : Inst k m) (Lv : Fin m → Prop) (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) (X Y F : Fin k) (t : ℕ) : ℤ :=
  if F ∈ periodicPts (ptwL I Lv (conf t)) then
    (nEnt o (chNextL I Lv (conf t) X Y F) (sTwL I Lv (conf t) (chNextL I Lv (conf t) X Y F)) 0 t :
      ℤ) - nEnt o F (conf t F) 0 t
  else 0

/-- The key of a time `t` (as `ccKey`, for the live parked-twin map). -/
noncomputable def ccKeyL (I : Inst k m) (Lv : Fin m → Prop) (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) (X Y : Fin k) (L κ t : ℕ) :
    Fin m × Fin m × Fin m × Fin m × ℕ × ℤ × ℕ × ℤ × ℕ × ℕ :=
  (conf t X, conf t Y, sTwL I Lv (conf t) X, sTwL I Lv (conf t) Y,
    chTagL I Lv (conf t) X Y X, chDiffL I Lv conf o X Y X t,
    chTagL I Lv (conf t) X Y Y, chDiffL I Lv conf o X Y Y t,
    min (nEnt o X (conf t X) t L) κ, min (nEnt o Y (conf t Y) t L) κ)

variable {I : Inst k m} {Lv : Fin m → Prop} {X Y : Fin k}

lemma chNextL_eq (hXY : X ≠ Y) {c : Conf k m} {F G : Fin k} (hG : G = X ∨ G = Y)
    (hn : NextCh (ptwL I Lv c) X Y F G) : chNextL I Lv c X Y F = G := by
  unfold chNextL
  split_ifs with h
  · rcases hG with rfl | rfl
    · rfl
    · exact (nextCh_unique hXY h hn).elim
  · rcases hG with rfl | rfl
    · exact absurd hn h
    · rfl

lemma chNextL_spec {c : Conf k m} {F : Fin k} (hF : F ∈ periodicPts (ptwL I Lv c))
    (hc : F = X ∨ F = Y) : NextCh (ptwL I Lv c) X Y F (chNextL I Lv c X Y F) := by
  unfold chNextL
  split_ifs with h
  · exact h
  · rcases nextCh_exists hF hc with h' | h'
    · exact absurd h' h
    · exact h'

variable {St : Fin k → Set (Fin m)}

/-- The difference recorded for a choice token compares two states of one class, so it lies in
`[−κ, κ]`. -/
lemma chDiffL_mem {ι : Type*} (cls : Fin m → ι) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ≠ X → I.owner s ≠ Y → s ∈ St (I.owner s))
    {t : ℕ} (hown : ∀ z, I.owner (conf t z) = z) (hcSt : ∀ z, z ≠ X → z ≠ Y → conf t z ∈ St z)
    (ht : t ≤ L) {F : Fin k} (hF : F = X ∨ F = Y) :
    -(κ : ℤ) ≤ chDiffL I Lv conf o X Y F t ∧ chDiffL I Lv conf o X Y F t ≤ κ := by
  unfold chDiffL
  split_ifs with hP
  · have hc := cls_nextL cls htw hcls hLv hcSt hP (chNextL_spec hP hF)
    have a1 := hrig _ _ hc 0 t ht
    have a2 := hrig _ _ hc.symm 0 t ht
    simp only [owner_sTwL hown, hown] at a1 a2
    omega
  · omega

/-- Keys of times up to `L` lie in the key range. -/
lemma ccKeyL_mem {ι : Type*} (cls : Fin m → ι) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → Lv s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (hLv : ∀ s, Lv s → I.owner s ≠ X → I.owner s ≠ Y → s ∈ St (I.owner s))
    {t : ℕ} (hown : ∀ z, I.owner (conf t z) = z) (hcSt : ∀ z, z ≠ X → z ≠ Y → conf t z ∈ St z)
    (ht : t ≤ L) : ccKeyL I Lv conf o X Y L κ t ∈ ccKeySet (m := m) κ := by
  have tag : ∀ F, chTagL I Lv (conf t) X Y F < 3 := by
    intro F
    unfold chTagL
    split_ifs <;> omega
  have dX := chDiffL_mem cls hrig htw hcls hLv hown hcSt ht (F := X) (Or.inl rfl)
  have dY := chDiffL_mem cls hrig htw hcls hLv hown hcSt ht (F := Y) (Or.inr rfl)
  simp only [ccKeyL, ccKeySet, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and]
  exact ⟨tag X, dX, tag Y, dY, by omega, by omega⟩

/-- **Equal keys, one choice token.**  If `T ≤ T'` have equal key components for a periodic choice
token `F` and `G` is the next choice token after `F`, then `G` enters its cover state on `[T, T')`
exactly as often as `F` enters its position. -/
lemma next_cntL (hXY : X ≠ Y) {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {T T' : ℕ} (hTT : T ≤ T') {F : Fin k} (hpF : conf T F = conf T' F)
    (hsX : sTwL I Lv (conf T) X = sTwL I Lv (conf T') X)
    (hsY : sTwL I Lv (conf T) Y = sTwL I Lv (conf T') Y)
    (ht : chTagL I Lv (conf T) X Y F = chTagL I Lv (conf T') X Y F)
    (hd : chDiffL I Lv conf o X Y F T = chDiffL I Lv conf o X Y F T')
    (hFP : F ∈ periodicPts (ptwL I Lv (conf T))) {G : Fin k} (hGc : G = X ∨ G = Y)
    (hn : NextCh (ptwL I Lv (conf T)) X Y F G) :
    nEnt o G (sTwL I Lv (conf T) G) T T' = nEnt o F (conf T F) T T' := by
  have hFP' : F ∈ periodicPts (ptwL I Lv (conf T')) := by
    by_contra hc
    simp only [chTagL, hFP, hc, ↓reduceIte] at ht
    split_ifs at ht
  have hGe : chNextL I Lv (conf T) X Y F = G := chNextL_eq hXY hGc hn
  have hGe' : chNextL I Lv (conf T') X Y F = G := by
    rw [← hGe]
    simp only [chTagL, hFP, hFP', ↓reduceIte] at ht
    unfold chNextL
    split_ifs at ht ⊢ <;> first | rfl | omega
  simp only [chDiffL, hFP, hFP', ↓reduceIte, hGe, hGe'] at hd
  have hsG : sTwL I Lv (conf T') G = sTwL I Lv (conf T) G := by
    rcases hGc with rfl | rfl
    · exact hsX.symm
    · exact hsY.symm
  rw [hsG, ← hpF] at hd
  have e1 := nEnt_split o G (sTwL I Lv (conf T) G) (Nat.zero_le T) hTT
  have e2 := nEnt_split o F (conf T F) (Nat.zero_le T) hTT
  omega

end KeysL

/-! ### Parking with cover only for live twins -/

/-- **Parking with per-token round counts, cover only for live twins.**  As `park_false_st`, but
the cover for a parked token whose position is twinned to a state `s'` of a non-choice token is
required only if `s'` is live (`s' ∈ St (owner s')`): the owner of a dead twin never enters it
(`hSt`), so `round_delete_set'` needs no cover there.  Cover is also required only for twins owned
by another token (a token never blocks itself), so twins may share their owner. -/
theorem park_false_stL {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X Y : Fin k} {nxt : Fin k → Fin m → Fin m}
    (St : Fin k → Set (Fin m)) (hfol : ∀ z, z ≠ X → z ≠ Y → I.Follows z (nxt z))
    (hcySt : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hSt : ∀ t z, z ≠ X → z ≠ Y → conf t z ∈ St z)
    {T T' : ℕ} (hTT : T ≤ T') (hT'L : T' ≤ L) (r : Fin k → ℕ)
    (hch : ∀ F, (F = X ∨ F = Y) → 1 ≤ r F →
      r F = nEnt o F (conf T F) T T' ∧ conf T' F = conf T F)
    (hcy : ∀ z, z ≠ X → z ≠ Y → r z ≤ nEnt o z (conf T z) T L)
    (hcov : ∀ z, 1 ≤ r z → ∀ s', I.twin (conf T z) = some s' → I.owner s' ≠ z →
      ((I.owner s' = X ∨ I.owner s' = Y) → 1 ≤ r (I.owner s') ∧
        r z ≤ nEnt o (I.owner s') s' T T') ∧
      (I.owner s' ≠ X → I.owner s' ≠ Y → s' ∈ St (I.owner s') → r z ≤ r (I.owner s')))
    {z₀ : Fin k} (hz₀ : 1 ≤ r z₀) : False := by
  classical
  have hRex : ∀ z, ∃ Rz, Rz ≤ L ∧ conf Rz z = conf T z ∧ r z ≤ nEnt o z (conf T z) T Rz ∧
      (∀ t, T ≤ t → t < Rz → r z ≤ nEnt o z (conf T z) T t → conf t z = conf T z) ∧
      ((z = X ∨ z = Y) → 1 ≤ r z → Rz = T') := by
    intro z
    by_cases hr : 1 ≤ r z
    · by_cases hzc : z = X ∨ z = Y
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
      · push Not at hzc
        obtain ⟨Rz, -, hRzL, hRzr, hRzc, hRzmin⟩ := exists_rth_entry h.1 (z := z)
          (p := conf T z) (a := T) hr le_rfl (hcy z hzc.1 hzc.2)
        refine ⟨Rz, hRzL, hRzc, hRzr,
          fun t _ ht hn => absurd hn (by have := hRzmin t ht; omega), fun hc => ?_⟩
        rcases hc with hc | hc
        · exact absurd hc hzc.1
        · exact absurd hc hzc.2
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
  by_cases hu : I.owner s' = X ∨ I.owner s' = Y
  · obtain ⟨hu1, hu2⟩ := hc1 hu
    rw [(hR _).2.2.2.2 hu hu1]
    exact hu2
  · push Not at hu
    have hzu : z ≠ I.owner s' := Ne.symm hne
    have hs'St : s' ∈ St (I.owner s') := by
      obtain ⟨t, -, htL, hot⟩ := hex
      have hm := h.1 t htL
      rw [hot] at hm
      have hc' : conf (t + 1) (I.owner s') = s' := by rw [hm.2, Function.update_self]
      have := hSt (t + 1) _ hu.1 hu.2
      rwa [hc'] at this
    have hle := hc2 hu.1 hu.2 hs'St
    exact cyc_cover_st h.1 hown (hfol _ hu.1 hu.2) (hcySt _ hu.1 hu.2)
      (fun t => hSt t _ hu.1 hu.2) hs'St (r z) T (R (I.owner s')) (hR _).1
      (fun e => hval T z _ hzu (htw.trans (congrArg some e))) (le_trans hle (hR _).2.2.1)

/-! ### Cover along stretches of the live parked-twin map -/

section RoundsL

open Function

variable {X Y : Fin k} {rc : Fin k → ℕ}

/-- Cover for the stretch round counts of the live parked-twin map.  Cover is required only for
live twins owned by another token, and along a live link the map is the plain parked-twin step,
so the argument of `stretchR_cov` applies. -/
lemma stretchR_covL {I : Inst k m} {Lv : Fin m → Prop} {St : Fin k → Set (Fin m)} {c : Conf k m}
    (hLX : ∀ z s, I.twin (c z) = some s → I.owner s ≠ z → (I.owner s = X ∨ I.owner s = Y) → Lv s)
    (hLS : ∀ z s, I.twin (c z) = some s → I.owner s ≠ z → s ∈ St (I.owner s) → Lv s)
    {o : ℕ → Option (Fin k × Fin m)} {T T' : ℕ}
    (hrc : ∀ F, (F = X ∨ F = Y) → 1 ≤ rc F)
    (hnext : ∀ F G, (F = X ∨ F = Y) → F ∈ periodicPts (ptwL I Lv c) → (G = X ∨ G = Y) →
      NextCh (ptwL I Lv c) X Y F G → nEnt o G (sTwL I Lv c G) T T' = rc F)
    (z : Fin k) (hz : 1 ≤ stretchR (ptwL I Lv c) X Y rc z) (s' : Fin m)
    (htw : I.twin (c z) = some s') (hne : I.owner s' ≠ z) :
    ((I.owner s' = X ∨ I.owner s' = Y) → 1 ≤ stretchR (ptwL I Lv c) X Y rc (I.owner s') ∧
        stretchR (ptwL I Lv c) X Y rc z ≤ nEnt o (I.owner s') s' T T') ∧
    (I.owner s' ≠ X → I.owner s' ≠ Y → s' ∈ St (I.owner s') →
      stretchR (ptwL I Lv c) X Y rc z ≤ stretchR (ptwL I Lv c) X Y rc (I.owner s')) := by
  have hzP : z ∈ periodicPts (ptwL I Lv c) := by
    by_cases hzc : z = X ∨ z = Y
    · rw [stretchR_ch hzc] at hz
      split_ifs at hz with hP
      · exact hP
      · omega
    · push Not at hzc
      rw [stretchR_cy hzc.1 hzc.2] at hz
      by_cases hsX : Stretch (ptwL I Lv c) X Y X z
      · exact hsX.mem
      by_cases hsY : Stretch (ptwL I Lv c) X Y Y z
      · exact hsY.mem
      simp [hsX, hsY] at hz
  have core : Lv s' →
      ((I.owner s' = X ∨ I.owner s' = Y) → 1 ≤ stretchR (ptwL I Lv c) X Y rc (I.owner s') ∧
        stretchR (ptwL I Lv c) X Y rc z ≤ nEnt o (I.owner s') s' T T') ∧
      (I.owner s' ≠ X → I.owner s' ≠ Y →
        stretchR (ptwL I Lv c) X Y rc z ≤ stretchR (ptwL I Lv c) X Y rc (I.owner s')) := by
    intro hl
    have hu : ptwL I Lv c z = I.owner s' := ptwL_of_live htw hl
    have huP : I.owner s' ∈ periodicPts (ptwL I Lv c) := hu ▸ apply_mem_periodicPts hzP
    have hsTw : sTwL I Lv c (I.owner s') = s' := sTwL_eq hzP htw hl
    refine ⟨fun huc => ⟨?_, ?_⟩, fun hu1 hu2 => ?_⟩
    · rw [stretchR_ch huc]
      simp only [huP, ↓reduceIte]
      exact hrc _ huc
    · by_cases hzc : z = X ∨ z = Y
      · rw [stretchR_ch hzc]
        simp only [hzP, ↓reduceIte]
        have := hnext z (I.owner s') hzc hzP huc (by rw [← hu]; exact nextCh_first z)
        rw [hsTw] at this
        omega
      · push Not at hzc
        rw [stretchR_cy hzc.1 hzc.2]
        apply max_le
        · split_ifs with hs
          · have := hnext X (I.owner s') (Or.inl rfl) hs.1 huc (by rw [← hu]; exact hs.next)
            rw [hsTw] at this
            omega
          · exact Nat.zero_le _
        · split_ifs with hs
          · have := hnext Y (I.owner s') (Or.inr rfl) hs.1 huc (by rw [← hu]; exact hs.next)
            rw [hsTw] at this
            omega
          · exact Nat.zero_le _
    · have hu1' : ptwL I Lv c z ≠ X := by rw [hu]; exact hu1
      have hu2' : ptwL I Lv c z ≠ Y := by rw [hu]; exact hu2
      rw [stretchR_cy hu1 hu2]
      by_cases hzc : z = X ∨ z = Y
      · rw [stretchR_ch hzc]
        simp only [hzP, ↓reduceIte]
        have hs : Stretch (ptwL I Lv c) X Y z (I.owner s') := by
          rw [← hu]; exact stretch_first hzP hu1' hu2'
        rcases hzc with rfl | rfl
        · simp [hs]
        · simp [hs]
      · push Not at hzc
        rw [stretchR_cy hzc.1 hzc.2]
        apply max_le_max
        · split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (by rw [← hu]; exact h1.step hu1' hu2') h2
          · exact Nat.zero_le _
          · exact le_rfl
        · split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (by rw [← hu]; exact h1.step hu1' hu2') h2
          · exact Nat.zero_le _
          · exact le_rfl
  exact ⟨fun huc => (core (hLX _ _ htw hne huc)).1 huc,
    fun hu1 hu2 hst => (core (hLS _ _ htw hne hst)).2 hu1 hu2⟩

end RoundsL

/-! ### Equal keys -/

open Function in
/-- **Equal keys at samples, live classes.**  Let `T < T'` have equal keys (for the live
parked-twin map), with both `X` and `Y` moving in `[T, T')`.  As in `eqKey_false_st`:
* if `X` or `Y` is periodic for `ptwL` at `T`, park the periodic choice tokens on `[T, T')` and
  their stretches with the same round count; stretches stay in one class (`cls_stretchL`), cover
  at the end of a stretch is `next_cntL`, and dead links need no cover;
* otherwise the orbit of `X` ends in a cycle of non-choice tokens (possibly a single sink) in the
  class of `X` or `Y`; park it with one round. -/
theorem eqKey_false_live {ι : Type*} {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X Y : Fin k} (hXY : X ≠ Y) {nxt : Fin k → Fin m → Fin m}
    (St : Fin k → Set (Fin m)) (hfol : ∀ z, z ≠ X → z ≠ Y → I.Follows z (nxt z))
    (hcySt : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hSt : ∀ t z, z ≠ X → z ≠ Y → conf t z ∈ St z)
    (cls : Fin m → ι) {κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    {T T' : ℕ} (hTT : T < T') (hT'L : T' ≤ L)
    (hXm : ∃ t, T ≤ t ∧ t < T' ∧ ∃ s, o t = some (X, s))
    (hYm : ∃ t, T ≤ t ∧ t < T' ∧ ∃ s, o t = some (Y, s))
    (hkey : ccKeyL I (liveP I X Y St) conf o X Y L κ T =
      ccKeyL I (liveP I X Y St) conf o X Y L κ T') : False := by
  classical
  set Lv := liveP I X Y St
  have hLv : ∀ s, Lv s → I.owner s ≠ X → I.owner s ≠ Y → s ∈ St (I.owner s) :=
    fun s hs h1 h2 => (hs.1.resolve_left h1).resolve_left h2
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
  have hLX : ∀ z s, I.twin (conf T z) = some s → I.owner s ≠ z →
      (I.owner s = X ∨ I.owner s = Y) → Lv s := by
    rintro z s hs hne (hs' | hs')
    · exact ⟨Or.inl hs', hother z s hs hne⟩
    · exact ⟨Or.inr (Or.inl hs'), hother z s hs hne⟩
  have hLS : ∀ z s, I.twin (conf T z) = some s → I.owner s ≠ z → s ∈ St (I.owner s) → Lv s :=
    fun z s hs hne hs' => ⟨Or.inr (Or.inr hs'), hother z s hs hne⟩
  simp only [ccKeyL, Prod.mk.injEq] at hkey
  obtain ⟨hpX, hpY, hsX, hsY, htX, hdX, htY, hdY, hcX, hcY⟩ := hkey
  have hF : ∀ F, (F = X ∨ F = Y) → conf T F = conf T' F ∧
      chTagL I Lv (conf T) X Y F = chTagL I Lv (conf T') X Y F ∧
      chDiffL I Lv conf o X Y F T = chDiffL I Lv conf o X Y F T' ∧
      min (nEnt o F (conf T F) T L) κ = min (nEnt o F (conf T' F) T' L) κ ∧
      ∃ t, T ≤ t ∧ t < T' ∧ ∃ s, o t = some (F, s) := by
    rintro F (rfl | rfl)
    · exact ⟨hpX, htX, hdX, hcX, hXm⟩
    · exact ⟨hpY, htY, hdY, hcY, hYm⟩
  have hcSt : ∀ z, z ≠ X → z ≠ Y → conf T z ∈ St z := hSt T
  -- the round counts of the choice tokens are positive
  have hr1 : ∀ F, (F = X ∨ F = Y) → 1 ≤ nEnt o F (conf T F) T T' := by
    intro F hFc
    obtain ⟨hp, -, -, -, t, ht1, ht2, s, hot⟩ := hF F hFc
    exact one_le_nEnt_of_move h.1 hT'L ht1 ht2 hot hp.symm
  -- both choice tokens stay active after `T'`
  have hact : ∀ F, (F = X ∨ F = Y) →
      nEnt o F (conf T F) T T' + κ ≤ nEnt o F (conf T F) T L := by
    intro F hFc
    obtain ⟨hp, -, -, hc, -⟩ := hF F hFc
    have hs := nEnt_split o F (conf T F) hTT.le hT'L
    have := hr1 F hFc
    rw [← hp] at hc
    omega
  -- tokens in the class of a choice token re-enter their positions often enough
  have hrcy : ∀ z F, (F = X ∨ F = Y) → cls (conf T z) = cls (conf T F) →
      nEnt o F (conf T F) T T' ≤ nEnt o z (conf T z) T L := by
    intro z F hFc hc
    have h1 := hrig _ _ hc.symm T L le_rfl
    simp only [hown] at h1
    have := hact F hFc
    omega
  -- equal keys along stretches
  have hnext : ∀ F G, (F = X ∨ F = Y) → F ∈ periodicPts (ptwL I Lv (conf T)) →
      (G = X ∨ G = Y) → NextCh (ptwL I Lv (conf T)) X Y F G →
      nEnt o G (sTwL I Lv (conf T) G) T T' = nEnt o F (conf T F) T T' := by
    intro F G hFc hFP hGc hn
    obtain ⟨hp, ht, hd, -, -⟩ := hF F hFc
    exact next_cntL hXY hTT.le hp hsX hsY ht hd hFP hGc hn
  by_cases hXYP : X ∈ periodicPts (ptwL I Lv (conf T)) ∨ Y ∈ periodicPts (ptwL I Lv (conf T))
  · -- a choice token is periodic: park the stretches
    obtain ⟨z₀, hz₀c, hz₀P⟩ : ∃ z₀, (z₀ = X ∨ z₀ = Y) ∧ z₀ ∈ periodicPts (ptwL I Lv (conf T)) := by
      rcases hXYP with hP | hP
      · exact ⟨X, Or.inl rfl, hP⟩
      · exact ⟨Y, Or.inr rfl, hP⟩
    refine park_false_stL hI h hown hval St hfol hcySt hSt hTT.le hT'L
      (stretchR (ptwL I Lv (conf T)) X Y (fun F => nEnt o F (conf T F) T T')) ?_ ?_
      (stretchR_covL hLX hLS (fun F hFc => hr1 F hFc) hnext) (z₀ := z₀) ?_
    · intro F hFc h1
      rw [stretchR_ch hFc] at h1 ⊢
      split_ifs at h1 ⊢ with hP
      · exact ⟨rfl, (hF F hFc).1.symm⟩
      · omega
    · intro z h1 h2
      rw [stretchR_cy h1 h2]
      apply max_le
      · split_ifs with hs
        · exact hrcy z X (Or.inl rfl) (cls_stretchL cls htwL hcls hLv hcSt hs)
        · exact Nat.zero_le _
      · split_ifs with hs
        · exact hrcy z Y (Or.inr rfl) (cls_stretchL cls htwL hcls hLv hcSt hs)
        · exact Nat.zero_le _
    · rw [stretchR_ch hz₀c]
      simp only [hz₀P, ↓reduceIte]
      exact hr1 z₀ hz₀c
  · -- no choice token is periodic: park the cycle reached from `X` with one round
    push Not at hXYP
    obtain ⟨hXP, hYP⟩ := hXYP
    obtain ⟨n, hn⟩ := exists_iter_mem_periodicPts (ptwL I Lv (conf T)) X
    set w := (ptwL I Lv (conf T))^[n] X with hw
    have hwcls := cls_orbitL cls htwL hcls hLv hcSt n
    rw [← hw] at hwcls
    have hcycP : ∀ j, (ptwL I Lv (conf T))^[j] w ∈ periodicPts (ptwL I Lv (conf T)) :=
      fun j => iter_mem_periodicPts hn j
    have hcycne : ∀ j, (ptwL I Lv (conf T))^[j] w ≠ X ∧ (ptwL I Lv (conf T))^[j] w ≠ Y :=
      fun j => ⟨fun e => hXP (e ▸ hcycP j), fun e => hYP (e ▸ hcycP j)⟩
    have hcyccls : ∀ j, cls (conf T ((ptwL I Lv (conf T))^[j] w)) = cls (conf T w) := fun j =>
      cls_iterL cls htwL hcls hLv hcSt j (fun i _ _ => hcycne i)
    refine park_false_stL hI h hown hval St hfol hcySt hSt hTT.le hT'L
      (orbitR (ptwL I Lv (conf T)) w) ?_ ?_ ?_ (z₀ := w) ?_
    · intro F hFc h1
      exfalso
      simp only [orbitR] at h1
      split_ifs at h1 with hj
      · obtain ⟨j, hj⟩ := hj
        rcases hFc with hFc | hFc
        · exact (hcycne j).1 (hj.trans hFc)
        · exact (hcycne j).2 (hj.trans hFc)
      · omega
    · intro z _ _
      simp only [orbitR]
      split_ifs with hj
      · obtain ⟨j, rfl⟩ := hj
        have hc := hcyccls j
        rcases hwcls with hwc | hwc
        · exact le_trans (hr1 X (Or.inl rfl)) (hrcy _ X (Or.inl rfl) (hc.trans hwc))
        · exact le_trans (hr1 Y (Or.inr rfl)) (hrcy _ Y (Or.inr rfl) (hc.trans hwc))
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
      refine ⟨fun huc => ?_, fun _ _ hst => by simp [hmem (hLS _ _ htw' hne hst)]⟩
      exfalso
      obtain ⟨j', hj'⟩ := hmem (hLX _ _ htw' hne huc)
      rcases huc with huc | huc
      · exact (hcycne j').1 (hj'.trans huc)
      · exact (hcycne j').2 (hj'.trans huc)
    · simp only [orbitR]
      split_ifs with h0
      · exact le_rfl
      · exact absurd ⟨0, rfl⟩ h0

/-! ### Sampling and counting -/

/-- **Two choice tokens over live classes, counting form.**  Classes need to be constant only on
the live states of a non-choice token (`hcls`).  The number of moves of `X` is at most `B₃` times
the number of keys: the samples (last moves of `X` before a move of `Y`) have pairwise different
keys (`eqKey_false_live`), and the moves of `X` with a common sample lie in a window without moves
of `Y` (`hone`). -/
theorem two_choice_live_card {ι : Type*} {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X Y : Fin k} (hXY : X ≠ Y) {nxt : Fin k → Fin m → Fin m}
    (St : Fin k → Set (Fin m)) (hfol : ∀ z, z ≠ X → z ≠ Y → I.Follows z (nxt z))
    (hcySt : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hSt : ∀ t z, z ≠ X → z ≠ Y → conf t z ∈ St z)
    (cls : Fin m → ι) {κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (B₃ : ℕ)
    (hone : ∀ A B, A ≤ B → B ≤ L → (∀ t, A ≤ t → t < B → ∀ s, o t ≠ some (Y, s)) →
      ((Finset.Ico A B).filter (fun t => ∃ s, o t = some (X, s))).card ≤ B₃) :
    ((Finset.range L).filter (fun t => ∃ s, o t = some (X, s))).card ≤
      B₃ * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2) := by
  classical
  have hLv : ∀ s, liveP I X Y St s → I.owner s ≠ X → I.owner s ≠ Y → s ∈ St (I.owner s) :=
    fun s hs h1 h2 => (hs.1.resolve_left h1).resolve_left h2
  have htwL : ∀ s s', I.twin s = some s' → liveP I X Y St s' → cls s = cls s' :=
    fun s s' ht hl => htw s s' ht (Ne.symm (hl.2 s ht))
  set XM := (Finset.range L).filter (fun t => ∃ s, o t = some (X, s)) with hXM
  have hmemXM : ∀ x, x ∈ XM ↔ x < L ∧ ∃ s, o x = some (X, s) := by
    intro x
    simp [hXM]
  have hrepXM : ∀ x ∈ XM, yrep o X Y L x ∈ XM := fun x hx =>
    (Finset.mem_filter.1 (yrep_mem hXY hx)).1
  -- after a sample, `Y` moves before the next move of `X` beyond it
  have hsep : ∀ x ∈ XM, ∀ b ∈ XM, yrep o X Y L x < b →
      ∃ t, yrep o X Y L x < t ∧ t ≤ b ∧ ∃ s, o t = some (Y, s) := by
    intro x hx b hb hlt
    have hr := yrep_mem hXY hx
    simp only [ywin, Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨-, hxr, hnoY⟩ := hr
    by_contra hno
    push Not at hno
    have hmem : b ∈ ywin o X Y L x := by
      simp only [ywin, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨Finset.mem_filter.1 hb, by omega, fun t ht s => ?_⟩
      by_cases htr : t ≤ yrep o X Y L x
      · exact hnoY t ⟨ht.1, htr⟩ s
      · exact hno t (by omega) ht.2 s
    have := le_yrep hmem
    omega
  calc XM.card ≤ B₃ * (XM.image (yrep o X Y L)).card := by
        refine Finset.card_le_mul_card_image XM B₃ ?_
        intro b hb
        obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hb
        set Fb := XM.filter (fun a => yrep o X Y L a = yrep o X Y L x₀) with hFb
        have hFne : Fb.Nonempty := ⟨x₀, Finset.mem_filter.2 ⟨hx₀, rfl⟩⟩
        have hA : Fb.min' hFne ∈ Fb := Fb.min'_mem hFne
        obtain ⟨hAXM, hAb⟩ := Finset.mem_filter.1 hA
        have hbw := yrep_mem hXY hAXM
        rw [hAb] at hbw
        simp only [ywin, Finset.mem_filter, Finset.mem_Icc] at hbw
        obtain ⟨hbXM, hAle, hnoY⟩ := hbw
        have hbL := Finset.mem_range.1 hbXM.1
        have hcard := hone (Fb.min' hFne) (yrep o X Y L x₀ + 1) (by omega) (by omega)
          (fun t h1 h2 s => hnoY t ⟨h1, by omega⟩ s)
        refine le_trans (Finset.card_le_card ?_) hcard
        intro x hx
        obtain ⟨hxXM, hxb⟩ := Finset.mem_filter.1 hx
        have hAx : Fb.min' hFne ≤ x := Fb.min'_le x hx
        have hxr := yrep_mem hXY hxXM
        rw [hxb] at hxr
        simp only [ywin, Finset.mem_filter, Finset.mem_Icc] at hxr
        rw [hmemXM] at hxXM
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hAx, by omega⟩, hxXM.2⟩
    _ ≤ B₃ * (ccKeySet (m := m) κ).card := by
        refine Nat.mul_le_mul_left _ (Finset.card_le_card_of_injOn
          (fun b => ccKeyL I (liveP I X Y St) conf o X Y L κ (b + 1)) ?_ ?_)
        · intro b hb
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
          have := ((hmemXM _).1 (hrepXM x hx)).1
          exact ccKeyL_mem cls hrig htwL hcls hLv (hown _) (hSt _) (by omega)
        · intro b₁ hb₁ b₂ hb₂ he
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb₁)
          obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb₂)
          have hm₁ := (hmemXM _).1 (hrepXM x₁ hx₁)
          have hm₂ := (hmemXM _).1 (hrepXM x₂ hx₂)
          simp only at he
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · obtain ⟨t, ht1, ht2, hYt⟩ := hsep x₁ hx₁ _ (hrepXM x₂ hx₂) hlt
            exact eqKey_false_live hI h hown hval hXY St hfol hcySt hSt cls hrig htw hcls
              (by omega : yrep o X Y L x₁ + 1 < yrep o X Y L x₂ + 1) (by omega)
              ⟨_, by omega, by omega, hm₂.2⟩ ⟨t, by omega, by omega, hYt⟩ he
          · obtain ⟨t, ht1, ht2, hYt⟩ := hsep x₂ hx₂ _ (hrepXM x₁ hx₁) hlt
            exact eqKey_false_live hI h hown hval hXY St hfol hcySt hSt cls hrig htw hcls
              (by omega : yrep o X Y L x₂ + 1 < yrep o X Y L x₁ + 1) (by omega)
              ⟨_, by omega, by omega, hm₁.2⟩ ⟨t, by omega, by omega, hYt⟩ he.symm
    _ = B₃ * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2) := by rw [card_ccKeySet]

/-- **Two choice tokens over live classes.**  See the module docstring.  If few moves of `X` give
a short run (`hpre`) and a window without moves of `Y` contains at most `B₃` moves of `X`
(`hone`), a cheapest run has at most `B₁ ((9 m⁴ (2κ + 1)² (2κ + 2)² + 1) (B₃ + 1))` moves; the
number of classes does not matter, classes need to be constant only on live states, and twins need
to share a class only if their owners differ (a token may own a state and its twin). -/
theorem two_choice_live {ι : Type*} {I : Inst k m} (hI : I.SymmTwin)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X Y : Fin k} (hXY : X ≠ Y) {nxt : Fin k → Fin m → Fin m}
    (St : Fin k → Set (Fin m)) (hfol : ∀ z, z ≠ X → z ≠ Y → I.Follows z (nxt z))
    (hcySt : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, s ≠ s' → OnEveryReturn (nxt z) s' s)
    (hSt : ∀ t z, z ≠ X → z ≠ Y → conf t z ∈ St z)
    (cls : Fin m → ι) {κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s ∈ St z, ∀ s' ∈ St z, cls s = cls s')
    (B₁ : ℕ → ℕ) (B₃ : ℕ)
    (hpre : ∀ n, ((Finset.range L).filter (fun t => ∃ s, o t = some (X, s))).card ≤ n →
      nMoves o L ≤ B₁ n)
    (hone : ∀ A B, A ≤ B → B ≤ L → (∀ t, A ≤ t → t < B → ∀ s, o t ≠ some (Y, s)) →
      ((Finset.Ico A B).filter (fun t => ∃ s, o t = some (X, s))).card ≤ B₃) :
    nMoves o L ≤ B₁ ((9 * m ^ 4 * (2 * κ + 1) ^ 2 * (2 * κ + 2) ^ 2 + 1) * (B₃ + 1)) := by
  apply hpre
  have hc := two_choice_live_card hI h hown hval hXY St hfol hcySt hSt cls hrig htw hcls B₃ hone
  have hK : 9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2 ≤
      9 * m ^ 4 * (2 * κ + 1) ^ 2 * (2 * κ + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  calc _ ≤ B₃ * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2) := hc
    _ ≤ B₃ * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (2 * κ + 2) ^ 2) := Nat.mul_le_mul_left _ hK
    _ ≤ (B₃ + 1) * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (2 * κ + 2) ^ 2 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = _ := Nat.mul_comm _ _

end MX
