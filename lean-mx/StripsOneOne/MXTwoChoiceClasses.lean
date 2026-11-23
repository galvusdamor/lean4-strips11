import StripsOneOne.MXTwoChoice

/-!
# Two choice tokens over arbitrary cycle components (HANDOFF.md §47)

Two *choice tokens* `X ≠ Y` with arbitrary digraphs; every other token is a cycle token, in any
number of components.  States carry classes `cls : Fin m → ι`: twins share a class (`htw`), all
states of a cycle token share a class (`hcls`), and rigidity holds only *inside* a class (`hrig`:
entries of two states of one class differ by at most `κ` on every window).  Classes may drift
against each other, so `two_choice_bound` (one rigidity class) does not apply.

**Per-token round counts keep every comparison inside one class.**  Let `f := ptw I (conf T)` be
the parked-twin map.  A token and the owner of the twin of its position share the class of that
twin, so the *stretch* of a cycle of `f` from a choice token `F` up to the next choice token `G`
(cycle tokens only) lies in `cls p_F`, and so does `G`'s cover state `s_G = sTw … G`, the twin of
its predecessor's position (`cls_stretch`, `cls_next`).  Park each periodic choice token `F` on
`[T, T')` with round count `r_F` = entries of `p_F`, and the stretch after `F` up to its
`r_F`-th return (`stretchR`); then cover at `G` asks for `entries(s_G) ≥ r_F`, a comparison inside
`cls p_F`.  `park_false_st` runs `round_delete_set` on all tokens with per-token round counts
(unparked tokens have empty windows).

**Keys** (`ccKey`): the positions `p_X`, `p_Y`; the cover states `sTw … X`, `sTw … Y`; for each
choice token `F` the tag of the next choice token on its cycle (`chTag`: `0` = not periodic,
`1` = `X`, `2` = `Y`) and the difference `N(s_next) − N(p_F)` of entry counts on `[0, T)`
(`chDiff`, in `[−κ, κ]` because it compares two states of one class); and for each choice token
its remaining entries `nEnt(p_F)[T, L)` capped at `κ`.  At most `9 m⁴ (2κ + 1)² (κ + 1)²` keys
(`card_ccKeySet`), **independent of the number of classes**.  The capped count plays the role of
the "frozen" flag of the paper: if it agrees at `T` and `T'` and `F` re-enters `p_F` on `[T, T')`,
then `p_F` has at least `κ` entries in `[T', L)`, so `cls p_F` is active after `T'`.

**Equal keys at samples** (`eqKey_false_st`).  Let `T < T'` have equal keys and let both `X` and `Y`
move in `[T, T')`.  Both re-enter their positions (`r_X, r_Y ≥ 1`), both are active after `T'`,
and by rigidity on `[T, L)` every token in the class of `p_F` re-enters its position at least
`r_F` times after `T`.  If `X` or `Y` is periodic for `f`, park the stretches; the key equality
gives cover at the end of each stretch (`next_cnt`).  Otherwise the orbit of `X` ends in a cycle
of cycle tokens in the class of `p_X` or `p_Y` (`cls_orbit`); park it with one round.  Either way
`round_delete_set` contradicts minimality.

**Sampling and counting** (`two_choice_classes_card_st`, `two_choice_classes_st`).  The *sample* of a
move `x` of `X` is the last move of `X` before the next move of `Y` (`yrep`).  Two different
samples are separated by a move of `Y`, so the cuts right after them have different keys; the
moves of `X` with a common sample lie in a window without moves of `Y`, so there are at most `B₃`
of them (`hone`).  Hence `X` moves at most `B₃ · 9 m⁴ (2κ + 1)² (κ + 1)²` times, and the prefix
bound `hpre` ("few moves of `X` ⇒ short run") bounds the whole run.
-/

namespace MX

variable {k m : ℕ}

/-! ### Stretches of a self-map between choice tokens -/

section Stretch

open Function

variable {α : Type*} {f : α → α} {X Y : α}

/-- Iterates of a periodic point are periodic. -/
lemma iter_mem_periodicPts {x : α} (hx : x ∈ periodicPts f) (n : ℕ) :
    f^[n] x ∈ periodicPts f := by
  obtain ⟨p, hp, hpp⟩ := hx
  exact mk_mem_periodicPts hp (hpp.apply_iterate n)

/-- Some iterate of every point of `Fin k` under a self-map is periodic. -/
lemma exists_iter_mem_periodicPts (f : Fin k → Fin k) (x : Fin k) :
    ∃ n, f^[n] x ∈ periodicPts f := by
  obtain ⟨i, -, j, -, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (k + 1)) (t := (Finset.univ : Finset (Fin k)))
    (f := fun n => f^[n] x) (by simp) (fun _ _ => Finset.mem_univ _)
  have key : ∀ i j, i < j → f^[i] x = f^[j] x → ∃ n, f^[n] x ∈ periodicPts f := by
    intro i j hlt he
    refine ⟨i, mk_mem_periodicPts (n := j - i) (by omega) ?_⟩
    show f^[j - i] (f^[i] x) = f^[i] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact he.symm
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h he
  · exact key j i h he.symm

/-- `z` lies on the *stretch* after the periodic choice token `F`: `z = f^[i] F` with `i ≥ 1`
and no choice token (`X` or `Y`) among `f^[1] F, …, f^[i] F`. -/
def Stretch (f : α → α) (X Y F z : α) : Prop :=
  F ∈ periodicPts f ∧ ∃ i, 1 ≤ i ∧ f^[i] F = z ∧ ∀ j, 1 ≤ j → j ≤ i → f^[j] F ≠ X ∧ f^[j] F ≠ Y

/-- `G` is the first choice token after `F` along `f` (at distance `≥ 1`). -/
def NextCh (f : α → α) (X Y F G : α) : Prop :=
  ∃ i, 1 ≤ i ∧ f^[i] F = G ∧ ∀ j, 1 ≤ j → j < i → f^[j] F ≠ X ∧ f^[j] F ≠ Y

lemma stretch_first {F : α} (hF : F ∈ periodicPts f) (h1 : f F ≠ X) (h2 : f F ≠ Y) :
    Stretch f X Y F (f F) := by
  refine ⟨hF, 1, le_rfl, rfl, fun j hj1 hj2 => ?_⟩
  have : j = 1 := by omega
  subst this
  exact ⟨h1, h2⟩

lemma Stretch.step {F z : α} (hs : Stretch f X Y F z) (h1 : f z ≠ X) (h2 : f z ≠ Y) :
    Stretch f X Y F (f z) := by
  obtain ⟨hF, i, hi, hz, hall⟩ := hs
  refine ⟨hF, i + 1, by omega, by rw [iterate_succ_apply', hz], fun j hj1 hj2 => ?_⟩
  rcases Nat.lt_or_ge j (i + 1) with hj | hj
  · exact hall j hj1 (by omega)
  · have : j = i + 1 := by omega
    subst this
    rw [iterate_succ_apply', hz]
    exact ⟨h1, h2⟩

lemma Stretch.mem {F z : α} (hs : Stretch f X Y F z) : z ∈ periodicPts f := by
  obtain ⟨hF, i, -, hz, -⟩ := hs
  rw [← hz]
  exact iter_mem_periodicPts hF i

lemma Stretch.next {F z : α} (hs : Stretch f X Y F z) : NextCh f X Y F (f z) := by
  obtain ⟨-, i, hi, hz, hall⟩ := hs
  exact ⟨i + 1, by omega, by rw [iterate_succ_apply', hz],
    fun j hj1 hj2 => hall j hj1 (by omega)⟩

lemma nextCh_first (F : α) : NextCh f X Y F (f F) :=
  ⟨1, le_rfl, rfl, fun j hj1 hj2 => by omega⟩

/-- A periodic choice token has a next choice token on its cycle (possibly itself). -/
lemma nextCh_exists {F : α} (hF : F ∈ periodicPts f) (hc : F = X ∨ F = Y) :
    NextCh f X Y F X ∨ NextCh f X Y F Y := by
  classical
  have hP : ∃ i, 1 ≤ i ∧ (f^[i] F = X ∨ f^[i] F = Y) :=
    ⟨minimalPeriod f F, minimalPeriod_pos_of_mem_periodicPts hF, by
      rw [iterate_minimalPeriod]; exact hc⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hP
  have hmin : ∀ j, 1 ≤ j → j < Nat.find hP → f^[j] F ≠ X ∧ f^[j] F ≠ Y := by
    intro j hj1 hj2
    have := Nat.find_min hP hj2
    push Not at this
    exact this hj1
  rcases h2 with h2 | h2
  · exact Or.inl ⟨_, h1, h2, hmin⟩
  · exact Or.inr ⟨_, h1, h2, hmin⟩

lemma nextCh_unique (hXY : X ≠ Y) {F : α} (hX : NextCh f X Y F X) (hY : NextCh f X Y F Y) :
    False := by
  obtain ⟨i, hi, hiX, halli⟩ := hX
  obtain ⟨j, hj, hjY, hallj⟩ := hY
  rcases lt_trichotomy i j with h | h | h
  · exact (hallj i hi h).1 hiX
  · subst h; exact hXY (hiX.symm.trans hjY)
  · exact (halli j hj h).2 hjY

end Stretch

/-! ### Classes along the parked-twin map -/

section Classes

open Function

variable {ι : Type*} {I : Inst k m} {c : Conf k m} {X Y : Fin k} (cls : Fin m → ι)

/-- One step of the parked-twin map into a cycle token keeps the class of the position. -/
lemma cls_ptw (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    (hown : ∀ z, I.owner (c z) = z) {z : Fin k} (h1 : ptw I c z ≠ X) (h2 : ptw I c z ≠ Y) :
    cls (c (ptw I c z)) = cls (c z) := by
  cases ht : I.twin (c z) with
  | none => simp [ptw, ht]
  | some s' =>
    rw [ptw_of_twin ht] at h1 h2 ⊢
    rw [htw _ _ ht]
    exact hcls _ h1 h2 _ _ (hown _) rfl

/-- Iterating the parked-twin map through cycle tokens keeps the class of the position. -/
lemma cls_iter (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    (hown : ∀ z, I.owner (c z) = z) {F : Fin k} :
    ∀ n, (∀ j, 1 ≤ j → j ≤ n → (ptw I c)^[j] F ≠ X ∧ (ptw I c)^[j] F ≠ Y) →
      cls (c ((ptw I c)^[n] F)) = cls (c F) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hall
    have hn := hall (n + 1) (by omega) le_rfl
    rw [iterate_succ_apply'] at hn ⊢
    rw [cls_ptw cls htw hcls hown hn.1 hn.2]
    exact ih (fun j hj1 hj2 => hall j hj1 (by omega))

/-- **Stretches stay in one class**: the stretch after `F` lies in the class of `F`'s position. -/
lemma cls_stretch (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    (hown : ∀ z, I.owner (c z) = z) {F z : Fin k} (hs : Stretch (ptw I c) X Y F z) :
    cls (c z) = cls (c F) := by
  obtain ⟨-, i, -, hz, hall⟩ := hs
  rw [← hz]
  exact cls_iter cls htw hcls hown i hall

/-- The cover state of a token is owned by it. -/
lemma owner_sTw (hown : ∀ z, I.owner (c z) = z) (G : Fin k) : I.owner (sTw I c G) = G := by
  unfold sTw
  split_ifs with hG
  · cases ht : I.twin (c (cpred (ptw I c) G)) with
    | none => simp [hown]
    | some s' =>
      simp only [Option.getD_some]
      rw [← ptw_of_twin ht]
      exact apply_cpred hG
  · exact hown G

/-- The cover state of a periodic token lies in the class of its cycle predecessor's position. -/
lemma cls_sTw (htw : ∀ s s', I.twin s = some s' → cls s = cls s') {G : Fin k}
    (hG : G ∈ periodicPts (ptw I c)) :
    cls (sTw I c G) = cls (c (cpred (ptw I c) G)) := by
  unfold sTw
  rw [ite_eq_left hG]
  cases ht : I.twin (c (cpred (ptw I c) G)) with
  | none =>
    simp only [Option.getD_none]
    have h1 : ptw I c (cpred (ptw I c) G) = cpred (ptw I c) G := by simp [ptw, ht]
    rw [apply_cpred hG] at h1
    rw [← h1]
  | some s' =>
    simp only [Option.getD_some]
    exact (htw _ _ ht).symm

/-- **The cover state of the next choice token** lies in the class of `F`'s position. -/
lemma cls_next (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    (hown : ∀ z, I.owner (c z) = z) {F G : Fin k} (hF : F ∈ periodicPts (ptw I c))
    (hn : NextCh (ptw I c) X Y F G) : cls (sTw I c G) = cls (c F) := by
  obtain ⟨i, hi, hG, hall⟩ := hn
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hfz : ptw I c ((ptw I c)^[j] F) = G := by rw [← iterate_succ_apply' (ptw I c)]; exact hG
  have hzP : (ptw I c)^[j] F ∈ periodicPts (ptw I c) := iter_mem_periodicPts hF _
  have hGP : G ∈ periodicPts (ptw I c) := hfz ▸ apply_mem_periodicPts hzP
  rw [cls_sTw cls htw hGP, ← hfz, cpred_apply hzP]
  exact cls_iter cls htw hcls hown j (fun j' hj1 hj2 => hall j' hj1 (by omega))

/-- The positions along the orbit of `X` lie in the class of `X` or of `Y`. -/
lemma cls_orbit (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    (hown : ∀ z, I.owner (c z) = z) :
    ∀ n, cls (c ((ptw I c)^[n] X)) = cls (c X) ∨ cls (c ((ptw I c)^[n] X)) = cls (c Y) := by
  intro n
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    by_cases h1 : ptw I c ((ptw I c)^[n] X) = X
    · rw [h1]; exact Or.inl rfl
    by_cases h2 : ptw I c ((ptw I c)^[n] X) = Y
    · rw [h2]; exact Or.inr rfl
    rw [cls_ptw cls htw hcls hown h1 h2]
    exact ih

end Classes

/-! ### Keys -/

section Keys

open Function

open Classical in
/-- The tag of the next choice token after `F` on its cycle of the parked-twin map: `0` if `F`
is not periodic, `1` for `X`, `2` for `Y`. -/
noncomputable def chTag (I : Inst k m) (c : Conf k m) (X Y F : Fin k) : ℕ :=
  if F ∈ periodicPts (ptw I c) then (if NextCh (ptw I c) X Y F X then 1 else 2) else 0

open Classical in
/-- The next choice token after `F` (meaningful if `F` is a periodic choice token). -/
noncomputable def chNext (I : Inst k m) (c : Conf k m) (X Y F : Fin k) : Fin k :=
  if NextCh (ptw I c) X Y F X then X else Y

open Classical in
/-- The difference `N(s_G) − N(p_F)` of entry counts on `[0, t)` between the cover state of the
next choice token `G` after `F` and the position of `F` (`0` if `F` is not periodic). -/
noncomputable def chDiff (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (X Y F : Fin k) (t : ℕ) : ℤ :=
  if F ∈ periodicPts (ptw I (conf t)) then
    (nEnt o (chNext I (conf t) X Y F) (sTw I (conf t) (chNext I (conf t) X Y F)) 0 t : ℤ) -
      nEnt o F (conf t F) 0 t
  else 0

/-- The key of a time `t`: positions and cover states of `X` and `Y`; for each choice token the
tag of the next choice token on its cycle and the difference `N(s_next) − N(p_F)`; for each choice
token its remaining entries `nEnt(p_F)[t, L)`, capped at `κ`. -/
noncomputable def ccKey (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (X Y : Fin k) (L κ t : ℕ) : Fin m × Fin m × Fin m × Fin m × ℕ × ℤ × ℕ × ℤ × ℕ × ℕ :=
  (conf t X, conf t Y, sTw I (conf t) X, sTw I (conf t) Y,
    chTag I (conf t) X Y X, chDiff I conf o X Y X t,
    chTag I (conf t) X Y Y, chDiff I conf o X Y Y t,
    min (nEnt o X (conf t X) t L) κ, min (nEnt o Y (conf t Y) t L) κ)

/-- The range of the keys. -/
noncomputable def ccKeySet (κ : ℕ) :
    Finset (Fin m × Fin m × Fin m × Fin m × ℕ × ℤ × ℕ × ℤ × ℕ × ℕ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.range 3 ×ˢ
    Finset.Icc (-(κ : ℤ)) κ ×ˢ Finset.range 3 ×ˢ Finset.Icc (-(κ : ℤ)) κ ×ˢ
    Finset.range (κ + 1) ×ˢ Finset.range (κ + 1)

lemma card_ccKeySet (κ : ℕ) :
    (ccKeySet (m := m) κ).card = 9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2 := by
  simp only [ccKeySet, Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc,
    Finset.card_range]
  have e : ((κ : ℤ) + 1 - -(κ : ℤ)).toNat = 2 * κ + 1 := by omega
  rw [e]
  ring

variable {I : Inst k m} {X Y : Fin k}

lemma chNext_eq (hXY : X ≠ Y) {c : Conf k m} {F G : Fin k} (hG : G = X ∨ G = Y)
    (hn : NextCh (ptw I c) X Y F G) : chNext I c X Y F = G := by
  unfold chNext
  split_ifs with h
  · rcases hG with rfl | rfl
    · rfl
    · exact (nextCh_unique hXY h hn).elim
  · rcases hG with rfl | rfl
    · exact absurd hn h
    · rfl

lemma chNext_spec {c : Conf k m} {F : Fin k} (hF : F ∈ periodicPts (ptw I c))
    (hc : F = X ∨ F = Y) : NextCh (ptw I c) X Y F (chNext I c X Y F) := by
  unfold chNext
  split_ifs with h
  · exact h
  · rcases nextCh_exists hF hc with h' | h'
    · exact absurd h' h
    · exact h'

/-- The difference recorded for a choice token is a comparison inside one class, so it lies in
`[−κ, κ]`. -/
lemma chDiff_mem {ι : Type*} (cls : Fin m → ι) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    {t : ℕ} (hown : ∀ z, I.owner (conf t z) = z) (ht : t ≤ L) {F : Fin k}
    (hF : F = X ∨ F = Y) :
    -(κ : ℤ) ≤ chDiff I conf o X Y F t ∧ chDiff I conf o X Y F t ≤ κ := by
  unfold chDiff
  split_ifs with hP
  · have hc := cls_next cls htw hcls hown hP (chNext_spec hP hF)
    have a1 := hrig _ _ hc 0 t ht
    have a2 := hrig _ _ hc.symm 0 t ht
    simp only [owner_sTw hown, hown] at a1 a2
    omega
  · omega

/-- Keys of times up to `L` lie in the key range. -/
lemma ccKey_mem {ι : Type*} (cls : Fin m → ι) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    {t : ℕ} (hown : ∀ z, I.owner (conf t z) = z) (ht : t ≤ L) :
    ccKey I conf o X Y L κ t ∈ ccKeySet (m := m) κ := by
  have tag : ∀ F, chTag I (conf t) X Y F < 3 := by
    intro F
    unfold chTag
    split_ifs <;> omega
  have dX := chDiff_mem cls hrig htw hcls hown ht (F := X) (Or.inl rfl)
  have dY := chDiff_mem cls hrig htw hcls hown ht (F := Y) (Or.inr rfl)
  simp only [ccKey, ccKeySet, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and]
  exact ⟨tag X, dX, tag Y, dY, by omega, by omega⟩

/-- **Equal keys, one choice token.**  If `T ≤ T'` have equal key components for a periodic choice
token `F` and `G` is the next choice token after `F`, then `G` enters its cover state on `[T, T')`
exactly as often as `F` enters its position. -/
lemma next_cnt (hXY : X ≠ Y) {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {T T' : ℕ} (hTT : T ≤ T') {F : Fin k} (hpF : conf T F = conf T' F)
    (hsX : sTw I (conf T) X = sTw I (conf T') X) (hsY : sTw I (conf T) Y = sTw I (conf T') Y)
    (ht : chTag I (conf T) X Y F = chTag I (conf T') X Y F)
    (hd : chDiff I conf o X Y F T = chDiff I conf o X Y F T')
    (hFP : F ∈ periodicPts (ptw I (conf T))) {G : Fin k} (hGc : G = X ∨ G = Y)
    (hn : NextCh (ptw I (conf T)) X Y F G) :
    nEnt o G (sTw I (conf T) G) T T' = nEnt o F (conf T F) T T' := by
  have hFP' : F ∈ periodicPts (ptw I (conf T')) := by
    by_contra hc
    simp only [chTag, hFP, hc, ↓reduceIte] at ht
    split_ifs at ht
  have hGe : chNext I (conf T) X Y F = G := chNext_eq hXY hGc hn
  have hGe' : chNext I (conf T') X Y F = G := by
    rw [← hGe]
    simp only [chTag, hFP, hFP', ↓reduceIte] at ht
    unfold chNext
    split_ifs at ht ⊢ <;> first | rfl | omega
  simp only [chDiff, hFP, hFP', ↓reduceIte, hGe, hGe'] at hd
  have hsG : sTw I (conf T') G = sTw I (conf T) G := by
    rcases hGc with rfl | rfl
    · exact hsX.symm
    · exact hsY.symm
  rw [hsG, ← hpF] at hd
  have e1 := nEnt_split o G (sTw I (conf T) G) (Nat.zero_le T) hTT
  have e2 := nEnt_split o F (conf T F) (Nat.zero_le T) hTT
  omega

end Keys

/-! ### Parking with per-token round counts -/

/-- A token that moves in `[T, T')` and is on the same state at `T` and `T'` re-enters it. -/
lemma one_le_nEnt_of_move {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {F : Fin k} {T T' t : ℕ} (hT'L : T' ≤ L) (ht1 : T ≤ t)
    (ht2 : t < T') {s : Fin m} (hot : o t = some (F, s)) (hret : conf T' F = conf T F) :
    1 ≤ nEnt o F (conf T F) T T' := by
  by_cases hs : s = conf T F
  · subst hs
    have : t ∈ entSet o F (conf T F) T T' := by
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨ht1, ht2⟩, hot⟩
    exact Finset.card_pos.2 ⟨t, this⟩
  · have hc : conf (t + 1) F = s := by
      have := h t (by omega)
      rw [hot] at this
      rw [this.2, Function.update_self]
    obtain ⟨u, hu1, hu2, hou⟩ := exists_entry h (z := F) (s := conf T F) (a := t + 1) (b := T')
      hT'L (by rw [hc]; exact hs) hret (by omega)
    have : u ∈ entSet o F (conf T F) T T' := by
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hu2⟩, hou⟩
    exact Finset.card_pos.2 ⟨u, this⟩

/-- **Parking with per-token round counts.**  Let `r` assign round counts with
* choice tokens: `r F ≥ 1` only if `F` returns at `T'` and enters its position exactly `r F` times
  on `[T, T')` (window `[T, T')`);
* cycle tokens: `r z` re-entries of the position after `T` (window up to the `r z`-th return);
* cover: for a parked `z` with twin `s'` of its position, the owner of `s'` is parked, and either
  it is a choice token entering `s'` at least `r z` times on `[T, T')`, or a cycle token with
  `r z ≤ r (owner s')`.

Then a parked token gives a contradiction (`round_delete_set` on all tokens; unparked tokens have
empty windows). -/
theorem park_false_st {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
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
    (hcov : ∀ z, 1 ≤ r z → ∀ s', I.twin (conf T z) = some s' →
      ((I.owner s' = X ∨ I.owner s' = Y) → 1 ≤ r (I.owner s') ∧
        r z ≤ nEnt o (I.owner s') s' T T') ∧
      (I.owner s' ≠ X → I.owner s' ≠ Y → r z ≤ r (I.owner s')))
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
  intro z _ s' htw _
  refine ⟨Finset.mem_univ _, fun hex => ?_⟩
  by_cases hr : 1 ≤ r z
  swap
  · omega
  obtain ⟨hc1, hc2⟩ := hcov z hr s' htw
  by_cases hu : I.owner s' = X ∨ I.owner s' = Y
  · obtain ⟨hu1, hu2⟩ := hc1 hu
    rw [(hR _).2.2.2.2 hu hu1]
    exact hu2
  · push Not at hu
    have hle := hc2 hu.1 hu.2
    have hzu : z ≠ I.owner s' := by
      have := hnoself _ _ htw
      rw [hown] at this
      exact Ne.symm this
    have hs'St : s' ∈ St (I.owner s') := by
      obtain ⟨t, -, htL, hot⟩ := hex
      have hm := h.1 t htL
      rw [hot] at hm
      have hc' : conf (t + 1) (I.owner s') = s' := by rw [hm.2, Function.update_self]
      have := hSt (t + 1) _ hu.1 hu.2
      rwa [hc'] at this
    exact cyc_cover_st h.1 hown (hfol _ hu.1 hu.2) (hcySt _ hu.1 hu.2)
      (fun t => hSt t _ hu.1 hu.2) hs'St (r z) T (R (I.owner s')) (hR _).1
      (fun e => hval T z _ hzu (htw.trans (congrArg some e))) (le_trans hle (hR _).2.2.1)

section Rounds

open Function

open Classical in
/-- Round counts when a choice token is periodic: a periodic choice token `F` gets its count
`rc F`; a cycle token gets the count of the choice token whose stretch it lies on (the maximum,
for definiteness); everything else `0`. -/
noncomputable def stretchR (f : Fin k → Fin k) (X Y : Fin k) (rc : Fin k → ℕ) (z : Fin k) : ℕ :=
  if z = X ∨ z = Y then (if z ∈ periodicPts f then rc z else 0)
  else max (if Stretch f X Y X z then rc X else 0) (if Stretch f X Y Y z then rc Y else 0)

open Classical in
/-- Round counts when no choice token is periodic: `1` on the cycle through `w`, else `0`. -/
noncomputable def orbitR (f : Fin k → Fin k) (w z : Fin k) : ℕ :=
  if ∃ j, f^[j] w = z then 1 else 0

variable {f : Fin k → Fin k} {X Y : Fin k} {rc : Fin k → ℕ}

open Classical in
lemma stretchR_ch {z : Fin k} (hz : z = X ∨ z = Y) :
    stretchR f X Y rc z = if z ∈ periodicPts f then rc z else 0 := by
  unfold stretchR
  rw [ite_eq_left hz]

open Classical in
lemma stretchR_cy {z : Fin k} (h1 : z ≠ X) (h2 : z ≠ Y) :
    stretchR f X Y rc z =
      max (if Stretch f X Y X z then rc X else 0) (if Stretch f X Y Y z then rc Y else 0) := by
  unfold stretchR
  rw [ite_eq_right (by push Not; exact ⟨h1, h2⟩)]

/-- Cover for the stretch round counts: along a stretch the counts are constant, and at the end
of a stretch the next choice token enters its cover state as often as the stretch's choice token
entered its position (`hnext`, from equal keys). -/
lemma stretchR_cov {I : Inst k m} {c : Conf k m} {o : ℕ → Option (Fin k × Fin m)} {T T' : ℕ}
    (hrc : ∀ F, (F = X ∨ F = Y) → 1 ≤ rc F)
    (hnext : ∀ F G, (F = X ∨ F = Y) → F ∈ periodicPts (ptw I c) → (G = X ∨ G = Y) →
      NextCh (ptw I c) X Y F G → nEnt o G (sTw I c G) T T' = rc F)
    (z : Fin k) (hz : 1 ≤ stretchR (ptw I c) X Y rc z) (s' : Fin m)
    (htw : I.twin (c z) = some s') :
    ((I.owner s' = X ∨ I.owner s' = Y) → 1 ≤ stretchR (ptw I c) X Y rc (I.owner s') ∧
        stretchR (ptw I c) X Y rc z ≤ nEnt o (I.owner s') s' T T') ∧
    (I.owner s' ≠ X → I.owner s' ≠ Y →
      stretchR (ptw I c) X Y rc z ≤ stretchR (ptw I c) X Y rc (I.owner s')) := by
  have hu : ptw I c z = I.owner s' := ptw_of_twin htw
  have hzP : z ∈ periodicPts (ptw I c) := by
    by_cases hzc : z = X ∨ z = Y
    · rw [stretchR_ch hzc] at hz
      split_ifs at hz with hP
      · exact hP
      · omega
    · push Not at hzc
      rw [stretchR_cy hzc.1 hzc.2] at hz
      by_cases hsX : Stretch (ptw I c) X Y X z
      · exact hsX.mem
      by_cases hsY : Stretch (ptw I c) X Y Y z
      · exact hsY.mem
      simp [hsX, hsY] at hz
  have huP : I.owner s' ∈ periodicPts (ptw I c) := hu ▸ apply_mem_periodicPts hzP
  have hsTw : sTw I c (I.owner s') = s' := sTw_eq hzP htw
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
  · have hu1' : ptw I c z ≠ X := by rw [hu]; exact hu1
    have hu2' : ptw I c z ≠ Y := by rw [hu]; exact hu2
    rw [stretchR_cy hu1 hu2]
    by_cases hzc : z = X ∨ z = Y
    · rw [stretchR_ch hzc]
      simp only [hzP, ↓reduceIte]
      have hs : Stretch (ptw I c) X Y z (I.owner s') := by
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

end Rounds

/-! ### Equal keys -/

open Function in
/-- **Equal keys at samples.**  Let `T < T'` have equal keys, with both `X` and `Y` moving in
`[T, T')`.  Then `X` and `Y` re-enter their positions (`r_X, r_Y ≥ 1`), so by the capped remaining
counts in the key both stay active after `T'`, and every token in the class of `X` or `Y`
re-enters its position at least `r_X` resp. `r_Y` times after `T`.
* If `X` or `Y` is periodic for the parked-twin map at `T`: park the periodic choice tokens on
  `[T, T')` and their stretches with the same round count (`stretchR`); cover at the end of a
  stretch is the key equality `next_cnt`, a comparison inside one class.
* Otherwise the orbit of `X` ends in a cycle of cycle tokens in the class of `X` or `Y`; park it
  with one round (`orbitR`). -/
theorem eqKey_false_st {ι : Type*} {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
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
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    {T T' : ℕ} (hTT : T < T') (hT'L : T' ≤ L)
    (hXm : ∃ t, T ≤ t ∧ t < T' ∧ ∃ s, o t = some (X, s))
    (hYm : ∃ t, T ≤ t ∧ t < T' ∧ ∃ s, o t = some (Y, s))
    (hkey : ccKey I conf o X Y L κ T = ccKey I conf o X Y L κ T') : False := by
  classical
  simp only [ccKey, Prod.mk.injEq] at hkey
  obtain ⟨hpX, hpY, hsX, hsY, htX, hdX, htY, hdY, hcX, hcY⟩ := hkey
  have hF : ∀ F, (F = X ∨ F = Y) → conf T F = conf T' F ∧
      chTag I (conf T) X Y F = chTag I (conf T') X Y F ∧
      chDiff I conf o X Y F T = chDiff I conf o X Y F T' ∧
      min (nEnt o F (conf T F) T L) κ = min (nEnt o F (conf T' F) T' L) κ ∧
      ∃ t, T ≤ t ∧ t < T' ∧ ∃ s, o t = some (F, s) := by
    rintro F (rfl | rfl)
    · exact ⟨hpX, htX, hdX, hcX, hXm⟩
    · exact ⟨hpY, htY, hdY, hcY, hYm⟩
  have hown' : ∀ z, I.owner (conf T z) = z := hown T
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
  have hnext : ∀ F G, (F = X ∨ F = Y) → F ∈ periodicPts (ptw I (conf T)) → (G = X ∨ G = Y) →
      NextCh (ptw I (conf T)) X Y F G →
      nEnt o G (sTw I (conf T) G) T T' = nEnt o F (conf T F) T T' := by
    intro F G hFc hFP hGc hn
    obtain ⟨hp, ht, hd, -, -⟩ := hF F hFc
    exact next_cnt hXY hTT.le hp hsX hsY ht hd hFP hGc hn
  by_cases hXYP : X ∈ periodicPts (ptw I (conf T)) ∨ Y ∈ periodicPts (ptw I (conf T))
  · -- a choice token is periodic: park the stretches
    obtain ⟨z₀, hz₀c, hz₀P⟩ : ∃ z₀, (z₀ = X ∨ z₀ = Y) ∧ z₀ ∈ periodicPts (ptw I (conf T)) := by
      rcases hXYP with hP | hP
      · exact ⟨X, Or.inl rfl, hP⟩
      · exact ⟨Y, Or.inr rfl, hP⟩
    refine park_false_st hI hnoself h hown hval St hfol hcySt hSt hTT.le hT'L
      (stretchR (ptw I (conf T)) X Y (fun F => nEnt o F (conf T F) T T')) ?_ ?_
      (stretchR_cov (fun F hFc => hr1 F hFc) hnext) (z₀ := z₀) ?_
    · intro F hFc h1
      rw [stretchR_ch hFc] at h1 ⊢
      split_ifs at h1 ⊢ with hP
      · exact ⟨rfl, (hF F hFc).1.symm⟩
      · omega
    · intro z h1 h2
      rw [stretchR_cy h1 h2]
      apply max_le
      · split_ifs with hs
        · exact hrcy z X (Or.inl rfl) (cls_stretch cls htw hcls hown' hs)
        · exact Nat.zero_le _
      · split_ifs with hs
        · exact hrcy z Y (Or.inr rfl) (cls_stretch cls htw hcls hown' hs)
        · exact Nat.zero_le _
    · rw [stretchR_ch hz₀c]
      simp only [hz₀P, ↓reduceIte]
      exact hr1 z₀ hz₀c
  · -- no choice token is periodic: park the cycle reached from `X` with one round
    push Not at hXYP
    obtain ⟨hXP, hYP⟩ := hXYP
    obtain ⟨n, hn⟩ := exists_iter_mem_periodicPts (ptw I (conf T)) X
    set w := (ptw I (conf T))^[n] X with hw
    have hwcls := cls_orbit cls htw hcls hown' n
    rw [← hw] at hwcls
    have hcycP : ∀ j, (ptw I (conf T))^[j] w ∈ periodicPts (ptw I (conf T)) :=
      fun j => iter_mem_periodicPts hn j
    have hcycne : ∀ j, (ptw I (conf T))^[j] w ≠ X ∧ (ptw I (conf T))^[j] w ≠ Y := fun j =>
      ⟨fun e => hXP (e ▸ hcycP j), fun e => hYP (e ▸ hcycP j)⟩
    have hcyccls : ∀ j, cls (conf T ((ptw I (conf T))^[j] w)) = cls (conf T w) := fun j =>
      cls_iter cls htw hcls hown' j (fun i _ _ => hcycne i)
    refine park_false_st hI hnoself h hown hval St hfol hcySt hSt hTT.le hT'L (orbitR (ptw I (conf T)) w)
      ?_ ?_ ?_ (z₀ := w) ?_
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
    · intro z hz s' htw'
      simp only [orbitR] at hz ⊢
      split_ifs at hz with hj
      swap
      · omega
      obtain ⟨j, rfl⟩ := hj
      have hu : ptw I (conf T) ((ptw I (conf T))^[j] w) = I.owner s' := ptw_of_twin htw'
      have hmem : ∃ j', (ptw I (conf T))^[j'] w = I.owner s' :=
        ⟨j + 1, by rw [iterate_succ_apply', hu]⟩
      refine ⟨fun huc => ?_, fun _ _ => by simp [hmem]⟩
      exfalso
      obtain ⟨j', hj'⟩ := hmem
      rcases huc with huc | huc
      · exact (hcycne j').1 (hj'.trans huc)
      · exact (hcycne j').2 (hj'.trans huc)
    · simp only [orbitR]
      split_ifs with h0
      · exact le_rfl
      · exact absurd ⟨0, rfl⟩ h0

/-! ### Sampling and counting -/

/-- The moves `x' ≥ x` of `X` (before `L`) such that `Y` does not move in `[x, x']`. -/
noncomputable def ywin (o : ℕ → Option (Fin k × Fin m)) (X Y : Fin k) (L x : ℕ) : Finset ℕ :=
  ((Finset.range L).filter (fun t => ∃ s, o t = some (X, s))).filter
    (fun x' => x ≤ x' ∧ ∀ t ∈ Finset.Icc x x', ∀ s, o t ≠ some (Y, s))

/-- The sample of a move `x` of `X`: the last move of `X` before the next move of `Y`. -/
noncomputable def yrep (o : ℕ → Option (Fin k × Fin m)) (X Y : Fin k) (L x : ℕ) : ℕ :=
  if hx : (ywin o X Y L x).Nonempty then (ywin o X Y L x).max' hx else x

section Sampling

variable {o : ℕ → Option (Fin k × Fin m)} {X Y : Fin k} {L : ℕ}

lemma self_mem_ywin (hXY : X ≠ Y) {x : ℕ}
    (hx : x ∈ (Finset.range L).filter (fun t => ∃ s, o t = some (X, s))) :
    x ∈ ywin o X Y L x := by
  obtain ⟨hxL, s₀, hs₀⟩ := Finset.mem_filter.1 hx
  simp only [ywin, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hxL, s₀, hs₀⟩, le_rfl, fun t ht s hts => ?_⟩
  have : t = x := by omega
  subst this
  rw [hs₀] at hts
  exact hXY (Prod.ext_iff.1 (Option.some_inj.1 hts)).1

lemma yrep_mem (hXY : X ≠ Y) {x : ℕ}
    (hx : x ∈ (Finset.range L).filter (fun t => ∃ s, o t = some (X, s))) :
    yrep o X Y L x ∈ ywin o X Y L x := by
  have hne : (ywin o X Y L x).Nonempty := ⟨x, self_mem_ywin hXY hx⟩
  unfold yrep
  rw [dite_eq_left hne]
  exact Finset.max'_mem _ _

lemma le_yrep {x x' : ℕ} (hx' : x' ∈ ywin o X Y L x) : x' ≤ yrep o X Y L x := by
  have hne : (ywin o X Y L x).Nonempty := ⟨x', hx'⟩
  unfold yrep
  rw [dite_eq_left hne]
  exact Finset.le_max' _ _ hx'

end Sampling

/-- **Two choice tokens over arbitrary cycle components, counting form.**  The number of moves of
`X` is at most `B₃` times the number of keys: the samples (last moves of `X` before a move of `Y`)
have pairwise different keys (`eqKey_false_st`), and the moves of `X` with a common sample lie in a
window without moves of `Y` (`hone`). -/
theorem two_choice_classes_card_st {ι : Type*} {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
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
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    (B₃ : ℕ)
    (hone : ∀ A B, A ≤ B → B ≤ L → (∀ t, A ≤ t → t < B → ∀ s, o t ≠ some (Y, s)) →
      ((Finset.Ico A B).filter (fun t => ∃ s, o t = some (X, s))).card ≤ B₃) :
    ((Finset.range L).filter (fun t => ∃ s, o t = some (X, s))).card ≤
      B₃ * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2) := by
  classical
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
          (fun b => ccKey I conf o X Y L κ (b + 1)) ?_ ?_)
        · intro b hb
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
          have := ((hmemXM _).1 (hrepXM x hx)).1
          exact ccKey_mem cls hrig htw hcls (hown _) (by omega)
        · intro b₁ hb₁ b₂ hb₂ he
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb₁)
          obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb₂)
          have hm₁ := (hmemXM _).1 (hrepXM x₁ hx₁)
          have hm₂ := (hmemXM _).1 (hrepXM x₂ hx₂)
          simp only at he
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · obtain ⟨t, ht1, ht2, hYt⟩ := hsep x₁ hx₁ _ (hrepXM x₂ hx₂) hlt
            exact eqKey_false_st hI hnoself h hown hval hXY St hfol hcySt hSt cls hrig htw hcls
              (by omega : yrep o X Y L x₁ + 1 < yrep o X Y L x₂ + 1) (by omega)
              ⟨_, by omega, by omega, hm₂.2⟩ ⟨t, by omega, by omega, hYt⟩ he
          · obtain ⟨t, ht1, ht2, hYt⟩ := hsep x₂ hx₂ _ (hrepXM x₁ hx₁) hlt
            exact eqKey_false_st hI hnoself h hown hval hXY St hfol hcySt hSt cls hrig htw hcls
              (by omega : yrep o X Y L x₂ + 1 < yrep o X Y L x₁ + 1) (by omega)
              ⟨_, by omega, by omega, hm₁.2⟩ ⟨t, by omega, by omega, hYt⟩ he.symm
    _ = B₃ * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2) := by rw [card_ccKeySet]

/-- **Two choice tokens over arbitrary cycle components.**  See the module docstring.  If few
moves of `X` give a short run (`hpre`) and a window without moves of `Y` contains at most `B₃`
moves of `X` (`hone`), a cheapest run has at most
`B₁ ((9 m⁴ (2κ + 1)² (2κ + 2)² + 1) (B₃ + 1))` moves; the number of classes does not matter. -/
theorem two_choice_classes_st {ι : Type*} [DecidableEq ι] {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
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
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    (B₁ : ℕ → ℕ) (B₃ : ℕ)
    (hpre : ∀ n, ((Finset.range L).filter (fun t => ∃ s, o t = some (X, s))).card ≤ n →
      nMoves o L ≤ B₁ n)
    (hone : ∀ A B, A ≤ B → B ≤ L → (∀ t, A ≤ t → t < B → ∀ s, o t ≠ some (Y, s)) →
      ((Finset.Ico A B).filter (fun t => ∃ s, o t = some (X, s))).card ≤ B₃) :
    nMoves o L ≤ B₁ ((9 * m ^ 4 * (2 * κ + 1) ^ 2 * (2 * κ + 2) ^ 2 + 1) * (B₃ + 1)) := by
  apply hpre
  have hc := two_choice_classes_card_st hI hnoself h hown hval hXY St hfol hcySt hSt cls hrig htw hcls B₃ hone
  have hK : 9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2 ≤
      9 * m ^ 4 * (2 * κ + 1) ^ 2 * (2 * κ + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  calc _ ≤ B₃ * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2) := hc
    _ ≤ B₃ * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (2 * κ + 2) ^ 2) := Nat.mul_le_mul_left _ hK
    _ ≤ (B₃ + 1) * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (2 * κ + 2) ^ 2 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = _ := Nat.mul_comm _ _

/-! ### Cycle-token versions -/

/-- `two_choice_classes_card_st` when every other token is a cycle token. -/
theorem two_choice_classes_card {ι : Type*} {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X Y : Fin k} (hXY : X ≠ Y) {nxt : Fin k → Fin m → Fin m}
    (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z))
    (cls : Fin m → ι) {κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    (B₃ : ℕ)
    (hone : ∀ A B, A ≤ B → B ≤ L → (∀ t, A ≤ t → t < B → ∀ s, o t ≠ some (Y, s)) →
      ((Finset.Ico A B).filter (fun t => ∃ s, o t = some (X, s))).card ≤ B₃) :
    ((Finset.range L).filter (fun t => ∃ s, o t = some (X, s))).card ≤
      B₃ * (9 * m ^ 4 * (2 * κ + 1) ^ 2 * (κ + 1) ^ 2) :=
  two_choice_classes_card_st hI hnoself h hown hval hXY (fun z => {s | I.owner s = z})
    (fun z h1 h2 => (hcyc z h1 h2).1)
    (fun z h1 h2 s hs s' hs' hne => (hcyc z h1 h2).2 s s' hs hs' hne)
    (fun t z _ _ => hown t z) cls hrig htw hcls B₃ hone

/-- `two_choice_classes_st` when every other token is a cycle token. -/
theorem two_choice_classes {ι : Type*} [DecidableEq ι] {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    {X Y : Fin k} (hXY : X ≠ Y) {nxt : Fin k → Fin m → Fin m}
    (hcyc : ∀ z, z ≠ X → z ≠ Y → I.CycleTok z (nxt z))
    (cls : Fin m → ι) {κ : ℕ}
    (hrig : ∀ s s', cls s = cls s' → ∀ a b, b ≤ L →
      nEnt o (I.owner s) s a b ≤ nEnt o (I.owner s') s' a b + κ)
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s')
    (hcls : ∀ z, z ≠ X → z ≠ Y → ∀ s s', I.owner s = z → I.owner s' = z → cls s = cls s')
    (B₁ : ℕ → ℕ) (B₃ : ℕ)
    (hpre : ∀ n, ((Finset.range L).filter (fun t => ∃ s, o t = some (X, s))).card ≤ n →
      nMoves o L ≤ B₁ n)
    (hone : ∀ A B, A ≤ B → B ≤ L → (∀ t, A ≤ t → t < B → ∀ s, o t ≠ some (Y, s)) →
      ((Finset.Ico A B).filter (fun t => ∃ s, o t = some (X, s))).card ≤ B₃) :
    nMoves o L ≤ B₁ ((9 * m ^ 4 * (2 * κ + 1) ^ 2 * (2 * κ + 2) ^ 2 + 1) * (B₃ + 1)) :=
  two_choice_classes_st hI hnoself h hown hval hXY (fun z => {s | I.owner s = z})
    (fun z h1 h2 => (hcyc z h1 h2).1)
    (fun z h1 h2 s hs s' hs' hne => (hcyc z h1 h2).2 s s' hs hs' hne)
    (fun t z _ _ => hown t z) cls hrig htw hcls B₁ B₃ hpre hone

end MX
