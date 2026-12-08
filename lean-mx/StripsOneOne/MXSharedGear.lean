import StripsOneOne.MXChoice
import StripsOneOne.MXBridgeStar

/-!
# The shared-gear lemma: mutual stars over one cycle component (HANDOFF.md §44, §45)

Let `X`, `Y` be stars with hubs `hx`, `hy` and `twin hx = hy` (`MutualStars`), let `D` be a set of
cycle tokens joined inside `D` within distance `δ`, and let all other tokens rest.  The leaves may be
twinned arbitrarily.  Then a cheapest run has at most `2·m(m(2δ + 2) + 1) + 2` moves
(`sharedGear_bound`).  This is the open core left by `StarTop.core_moves_le`.

**The virtual token.**  In `I.virt`, `X` becomes a single token `W` on the leaves of both stars
(the *ports*).  It has an arc between an `X`-leaf and a `Y`-leaf in both directions unless they are
twins.  `Y` rests on its hub, and only `W` and `D` have arcs.
* *Projection* (`vproj_run`): `W` sits on the leaf that `X` or `Y` entered last (`wpos`).  Every real
  move of `X` or `Y` is at most one `W`-move, and moves of `D` stay legal because `W` blocks a
  subset of what `X`, `Y` block.
* *Lift* (`lift_rb`): a `W`-move from an `X`-leaf `a` to a `Y`-leaf `c` becomes `Y: hy → c`, then
  `X: a → hx`; the reverse direction is symmetric.  So `W`-runs lift with two real moves per move.
* `choice_bound'` bounds a cheapest `W`-run, since `W` is one choice token over the cycle tokens `D`.
-/

namespace MX

variable {k m : ℕ}

/-- Two stars with twinned hubs. -/
structure MutualStars (I : Inst k m) (X Y : Fin k) (hx hy : Fin m) : Prop where
  ne : X ≠ Y
  hxo : I.owner hx = X
  hyo : I.owner hy = Y
  htw : I.twin hx = some hy
  starX : ∀ s s', I.owner s = X →
    (I.edge s s' ↔ (s = hx ∧ I.owner s' = X ∧ s' ≠ hx) ∨ (s ≠ hx ∧ s' = hx))
  starY : ∀ s s', I.owner s = Y →
    (I.edge s s' ↔ (s = hy ∧ I.owner s' = Y ∧ s' ≠ hy) ∨ (s ≠ hy ∧ s' = hy))

lemma StarTop.mutualStars {I : Inst k m} {X Y : Fin k} {hx hy : Fin m} {cmp : Fin k → ℕ}
    (hB : StarTop I X Y hx hy cmp) : MutualStars I X Y hx hy :=
  ⟨hB.ne, hB.hxo, hB.hyo, hB.htw, hB.starX, hB.starY⟩

/-- The virtual-token instance. -/
def Inst.virt (I : Inst k m) (X Y : Fin k) (hx hy : Fin m) (D : Finset (Fin k)) : Inst k m where
  owner s := if I.owner s = Y ∧ s ≠ hy then X else I.owner s
  twin := I.twin
  edge s s' := (I.owner s ∈ D ∧ I.edge s s') ∨ (I.twin s ≠ some s' ∧
    ((I.owner s = X ∧ s ≠ hx ∧ I.owner s' = Y ∧ s' ≠ hy) ∨
      (I.owner s = Y ∧ s ≠ hy ∧ I.owner s' = X ∧ s' ≠ hx)))

/-- The virtual configuration: `W` on `w`, `Y` on its hub. -/
def vconf (X Y : Fin k) (hy : Fin m) (c : Conf k m) (w : Fin m) : Conf k m :=
  fun z => if z = X then w else if z = Y then hy else c z

/-- The real configuration of a virtual one. -/
def lconf (I : Inst k m) (X Y : Fin k) (hx hy : Fin m) (c : Conf k m) : Conf k m :=
  fun z => if z = X then (if I.owner (c X) = X then c X else hx)
    else if z = Y then (if I.owner (c X) = X then hy else c X) else c z

/-- The position of `W` along a real run: the leaf entered last by `X` or `Y`. -/
def wpos (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (X Y : Fin k) (hx hy : Fin m)
    (w₀ : Fin m) : ℕ → Fin m
  | 0 => w₀
  | t + 1 => match o t with
    | some (i, s) => if i = X then (if s = hx then conf (t + 1) Y else s)
        else if i = Y then (if s = hy then conf (t + 1) X else s)
        else wpos conf o X Y hx hy w₀ t
    | none => wpos conf o X Y hx hy w₀ t

/-- The projected steps. -/
def vstep (o : ℕ → Option (Fin k × Fin m)) (w : ℕ → Fin m) (X Y : Fin k) (t : ℕ) :
    Option (Fin k × Fin m) :=
  match o t with
  | some (i, s) => if i = X ∨ i = Y then (if w (t + 1) = w t then none else some (X, w (t + 1)))
      else some (i, s)
  | none => none

section Virtual

variable {I : Inst k m} {X Y : Fin k} {hx hy : Fin m} {D : Finset (Fin k)}
  (hM : MutualStars I X Y hx hy) (hI : I.SymmTwin)
include hM hI

lemma MutualStars.twin_hy : I.twin hy = some hx := hI _ _ hM.htw

lemma MutualStars.eq_hx_of_twin {s : Fin m} (h : I.twin s = some hy) : s = hx := by
  have := hI _ _ h; rw [hM.twin_hy hI] at this; exact (Option.some_inj.1 this).symm

lemma MutualStars.eq_hy_of_twin {s : Fin m} (h : I.twin s = some hx) : s = hy := by
  have := hI _ _ h; rw [hM.htw] at this; exact (Option.some_inj.1 this).symm

end Virtual

section Proj

variable {I : Inst k m} {X Y : Fin k} {hx hy : Fin m} {D : Finset (Fin k)}
  (hM : MutualStars I X Y hx hy) (hI : I.SymmTwin) (hXD : X ∉ D) (hYD : Y ∉ D)
  {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
  (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) (hval : ∀ t ≤ L, Valid I (conf t))
  (hfroz : ∀ t < L, ∀ i s, o t = some (i, s) → i = X ∨ i = Y ∨ i ∈ D) {w₀ : Fin m}
  (hw₀ : (w₀ = conf 0 X ∧ conf 0 X ≠ hx) ∨ (w₀ = conf 0 Y ∧ conf 0 Y ≠ hy))

/-- The invariant of `wpos`: `W` sits on a leaf held by `X` or `Y`. -/
def WInv (conf : ℕ → Conf k m) (X Y : Fin k) (hx hy : Fin m) (w : ℕ → Fin m) (t : ℕ) : Prop :=
  (w t = conf t X ∧ conf t X ≠ hx) ∨ (w t = conf t Y ∧ conf t Y ≠ hy)

include hM h hval hw₀ in
theorem wpos_inv : ∀ t ≤ L, WInv conf X Y hx hy (wpos conf o X Y hx hy w₀) t := by
  intro t
  induction t with
  | zero => intro _; exact hw₀
  | succ t ih =>
    intro ht
    have hv1 := hval (t + 1) ht
    have hst := h t (by omega)
    unfold WInv
    cases hot : o t with
    | none =>
      rw [hot] at hst
      simp only [wpos, hot]
      rw [hst]; exact ih (by omega)
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hst
      obtain ⟨_, hnext⟩ := hst
      simp only [wpos, hot]
      by_cases hiX : i = X
      · subst hiX
        rw [ite_eq_left rfl]
        by_cases hs : s = hx
        · rw [ite_eq_left hs]
          right
          refine ⟨rfl, fun hY => ?_⟩
          have hcX : conf (t + 1) i = hx := by rw [hnext, Function.update_self, hs]
          exact hv1 i Y hM.ne (by rw [hcX, hY]; exact hM.htw)
        · rw [ite_eq_right hs]
          left
          have hcX : conf (t + 1) i = s := by rw [hnext, Function.update_self]
          exact ⟨hcX.symm, by rw [hcX]; exact hs⟩
      · rw [ite_eq_right hiX]
        by_cases hiY : i = Y
        · subst hiY
          rw [ite_eq_left rfl]
          by_cases hs : s = hy
          · rw [ite_eq_left hs]
            left
            refine ⟨rfl, fun hX' => ?_⟩
            have hcY : conf (t + 1) i = hy := by rw [hnext, Function.update_self, hs]
            exact hv1 X i hM.ne (by rw [hcY, hX']; exact hM.htw)
          · rw [ite_eq_right hs]
            right
            have hcY : conf (t + 1) i = s := by rw [hnext, Function.update_self]
            exact ⟨hcY.symm, by rw [hcY]; exact hs⟩
        · rw [ite_eq_right hiY]
          have e1 : conf (t + 1) X = conf t X := by
            rw [hnext, Function.update_of_ne (Ne.symm hiX)]
          have e2 : conf (t + 1) Y = conf t Y := by
            rw [hnext, Function.update_of_ne (Ne.symm hiY)]
          rw [e1, e2]; exact ih (by omega)

lemma vconf_X (c : Conf k m) (w : Fin m) : vconf X Y hy c w X = w := by simp [vconf]

lemma vconf_Y (hXY : X ≠ Y) (c : Conf k m) (w : Fin m) : vconf X Y hy c w Y = hy := by
  simp [vconf, Ne.symm hXY]

lemma vconf_of_ne {z : Fin k} (h1 : z ≠ X) (h2 : z ≠ Y) (c : Conf k m) (w : Fin m) :
    vconf X Y hy c w z = c z := by simp [vconf, h1, h2]

lemma virt_owner_of_ne {s : Fin m} (h : I.owner s ≠ Y) : (I.virt X Y hx hy D).owner s = I.owner s := by
  simp [Inst.virt, h]

lemma virt_owner_leafY {s : Fin m} (h : I.owner s = Y) (hs : s ≠ hy) :
    (I.virt X Y hx hy D).owner s = X := by
  simp [Inst.virt, h, hs]

include hM hI h hown hval hfroz hw₀ in
/-- **Projection: a real run gives a virtual run.** -/
theorem vproj_run : IsRun (I.virt X Y hx hy D)
    (fun t => vconf X Y hy (conf t) (wpos conf o X Y hx hy w₀ t))
    (vstep o (wpos conf o X Y hx hy w₀) X Y) L := by
  intro t ht
  set w := wpos conf o X Y hx hy w₀ with hwdef
  have hinv : WInv conf X Y hx hy w t := wpos_inv hM h hval hw₀ t (by omega)
  have hv0 := hval t (by omega)
  have hv1 := hval (t + 1) ht
  have ho0 := hown t (by omega)
  have hst := h t ht
  have hXY := hM.ne
  show match vstep o w X Y t with
    | none => vconf X Y hy (conf (t + 1)) (w (t + 1)) = vconf X Y hy (conf t) (w t)
    | some (i, s) => (I.virt X Y hx hy D).CanMove (vconf X Y hy (conf t) (w t)) i s ∧
        vconf X Y hy (conf (t + 1)) (w (t + 1)) = Function.update (vconf X Y hy (conf t) (w t)) i s
  cases hot : o t with
  | none =>
    rw [hot] at hst
    have hw : w (t + 1) = w t := by rw [hwdef]; simp only [wpos, hot]
    have hvs : vstep o w X Y t = none := by simp only [vstep, hot]
    rw [hvs]
    show vconf X Y hy (conf (t + 1)) (w (t + 1)) = vconf X Y hy (conf t) (w t)
    rw [hst, hw]
  | some p =>
    obtain ⟨i, s⟩ := p
    rw [hot] at hst
    obtain ⟨hcan, hnext⟩ := hst
    -- the update equation for moves of `X` or `Y`
    have hupdXY : i = X ∨ i = Y → ∀ w', vconf X Y hy (conf (t + 1)) w' =
        Function.update (vconf X Y hy (conf t) (w t)) X w' := by
      intro hi w'
      funext z
      by_cases hzX : z = X
      · subst hzX; rw [Function.update_self, vconf_X]
      · rw [Function.update_of_ne hzX]
        by_cases hzY : z = Y
        · subst hzY; rw [vconf_Y hXY, vconf_Y hXY]
        · rw [vconf_of_ne hzX hzY, vconf_of_ne hzX hzY, hnext,
            Function.update_of_ne (by rcases hi with rfl | rfl <;> assumption)]
    have hstay : i = X ∨ i = Y → w (t + 1) = w t →
        vconf X Y hy (conf (t + 1)) (w (t + 1)) = vconf X Y hy (conf t) (w t) := by
      intro hi hweq
      rw [hupdXY hi, hweq]
      funext z
      by_cases hzX : z = X
      · subst hzX; rw [Function.update_self, vconf_X]
      · rw [Function.update_of_ne hzX]
    by_cases hiXY : i = X ∨ i = Y
    · have hvs : vstep o w X Y t = if w (t + 1) = w t then none else some (X, w (t + 1)) := by
        simp only [vstep, hot, hiXY, ite_true]
      rw [hvs]
      by_cases hweq : w (t + 1) = w t
      · rw [ite_eq_left hweq]; exact hstay hiXY hweq
      · rw [ite_eq_right hweq]
        refine ⟨?_, hupdXY hiXY _⟩
        unfold Inst.CanMove
        rw [vconf_X]
        -- the virtual move is from one held leaf to the other
        have hoX := ho0 X
        have hoY := ho0 Y
        rcases hiXY with rfl | rfl
        · have hw1 : w (t + 1) = if s = hx then conf (t + 1) Y else s := by
            rw [hwdef]; simp only [wpos, hot, ite_true]
          rcases (hM.starX _ _ hoX).1 hcan.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
          · -- `X` leaves its hub for the leaf `s`
            rw [ite_eq_right h3] at hw1
            have hwY : w t = conf t i ∧ conf t i ≠ hx → False := fun hh => hh.2 h1
            obtain ⟨hwt, hYne⟩ := hinv.resolve_left hwY
            rw [hw1, hwt]
            have hc1X : conf (t + 1) i = s := by rw [hnext, Function.update_self]
            have hc1Y : conf (t + 1) Y = conf t Y := by
              rw [hnext, Function.update_of_ne (Ne.symm hXY)]
            refine ⟨Or.inr ⟨?_, Or.inr ⟨hoY, hYne, h2, h3⟩⟩, ?_, ?_⟩
            · have := hv1 Y i (Ne.symm hXY); rwa [hc1X, hc1Y] at this
            · rw [virt_owner_of_ne (by rw [h2]; exact hXY)]; exact h2
            · intro j hj
              by_cases hjY : j = Y
              · subst hjY; rw [vconf_Y hXY]
                intro htw; exact h3 (hM.eq_hx_of_twin hI htw)
              · rw [vconf_of_ne hj hjY]; exact hcan.2.2 j hj
          · -- `X` returns to its hub from the leaf it holds
            rw [ite_eq_left h2] at hw1
            have hc1Y : conf (t + 1) Y = conf t Y := by
              rw [hnext, Function.update_of_ne (Ne.symm hXY)]
            rw [hc1Y] at hw1
            have hwX : w t = conf t i := by
              rcases hinv with ⟨e, _⟩ | ⟨e, _⟩
              · exact e
              · exact absurd (hw1.trans e.symm) hweq
            have hYne : conf t Y ≠ hy := by
              intro hY
              have hc1X : conf (t + 1) i = hx := by rw [hnext, Function.update_self, h2]
              exact hv1 i Y hXY (by rw [hc1X, hc1Y, hY]; exact hM.htw)
            rw [hw1, hwX]
            refine ⟨Or.inr ⟨hv0 i Y hXY, Or.inl ⟨hoX, h1, hoY, hYne⟩⟩, ?_, ?_⟩
            · exact virt_owner_leafY hoY hYne
            · intro j hj
              by_cases hjY : j = Y
              · subst hjY; rw [vconf_Y hXY]
                intro htw
                have := hM.eq_hx_of_twin hI htw
                rw [this, hM.hxo] at hoY; exact hXY hoY
              · rw [vconf_of_ne hj hjY]; exact hv0 Y j (Ne.symm hjY)
        · have hw1 : w (t + 1) = if s = hy then conf (t + 1) X else s := by
            rw [hwdef]; simp only [wpos, hot, Ne.symm hXY, ite_true, ite_false]
          rcases (hM.starY _ _ hoY).1 hcan.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
          · -- `Y` leaves its hub for the leaf `s`
            rw [ite_eq_right h3] at hw1
            have hwX : w t = conf t i ∧ conf t i ≠ hy → False := fun hh => hh.2 h1
            obtain ⟨hwt, hXne⟩ := hinv.resolve_right hwX
            rw [hw1, hwt]
            have hc1Y : conf (t + 1) i = s := by rw [hnext, Function.update_self]
            have hc1X : conf (t + 1) X = conf t X := by rw [hnext, Function.update_of_ne hXY]
            refine ⟨Or.inr ⟨?_, Or.inl ⟨hoX, hXne, h2, h3⟩⟩, ?_, ?_⟩
            · have := hv1 X i hXY; rwa [hc1Y, hc1X] at this
            · exact virt_owner_leafY h2 h3
            · intro j hj
              by_cases hjY : j = i
              · subst hjY; rw [vconf_Y hXY]
                intro htw
                have := hM.eq_hx_of_twin hI htw
                rw [this, hM.hxo] at h2; exact hXY h2
              · rw [vconf_of_ne hj hjY]; exact hcan.2.2 j hjY
          · -- `Y` returns to its hub from the leaf it holds
            rw [ite_eq_left h2] at hw1
            have hc1X : conf (t + 1) X = conf t X := by rw [hnext, Function.update_of_ne hXY]
            rw [hc1X] at hw1
            have hwY : w t = conf t i := by
              rcases hinv with ⟨e, _⟩ | ⟨e, _⟩
              · exact absurd (hw1.trans e.symm) hweq
              · exact e
            have hXne : conf t X ≠ hx := by
              intro hX
              have hc1Y : conf (t + 1) i = hy := by rw [hnext, Function.update_self, h2]
              exact hv1 X i hXY (by rw [hc1X, hc1Y, hX]; exact hM.htw)
            rw [hw1, hwY]
            refine ⟨Or.inr ⟨hv0 i X (Ne.symm hXY), Or.inr ⟨hoY, h1, hoX, hXne⟩⟩, ?_, ?_⟩
            · rw [virt_owner_of_ne (by rw [hoX]; exact hXY)]; exact hoX
            · intro j hj
              by_cases hjY : j = i
              · subst hjY; rw [vconf_Y hXY]
                intro htw; exact hXne (hM.eq_hx_of_twin hI htw)
              · rw [vconf_of_ne hj hjY]; exact hv0 X j (Ne.symm hj)
    · -- a move of `D`
      push Not at hiXY
      obtain ⟨hiX, hiY⟩ := hiXY
      have hiD : i ∈ D := by
        rcases hfroz t ht i s hot with h1 | h1 | h1
        · exact absurd h1 hiX
        · exact absurd h1 hiY
        · exact h1
      have hw : w (t + 1) = w t := by rw [hwdef]; simp only [wpos, hot, hiX, hiY, ite_false]
      have hvs : vstep o w X Y t = some (i, s) := by simp only [vstep, hot, hiX, hiY, or_self,
        ite_false]
      rw [hvs]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [vconf_of_ne hiX hiY]; exact Or.inl ⟨by rw [ho0 i]; exact hiD, hcan.1⟩
      · rw [virt_owner_of_ne (by rw [hcan.2.1]; exact hiY)]; exact hcan.2.1
      · intro j hj
        by_cases hjX : j = X
        · subst hjX; rw [vconf_X]
          rcases hinv with ⟨e, _⟩ | ⟨e, _⟩
          · rw [e]; exact hcan.2.2 j (Ne.symm hiX)
          · rw [e]; exact hcan.2.2 Y (Ne.symm hiY)
        · by_cases hjY : j = Y
          · subst hjY; rw [vconf_Y hXY]
            intro htw
            have hsx := hM.eq_hx_of_twin hI htw
            have ho := hcan.2.1
            rw [hsx, hM.hxo] at ho; exact hiX ho.symm
          · rw [vconf_of_ne hjX hjY]; exact hcan.2.2 j hj
      · rw [hw]
        funext z
        by_cases hzi : z = i
        · subst hzi; rw [Function.update_self, vconf_of_ne hiX hiY, hnext, Function.update_self]
        · rw [Function.update_of_ne hzi]
          by_cases hzX : z = X
          · subst hzX; rw [vconf_X, vconf_X]
          · by_cases hzY : z = Y
            · subst hzY; rw [vconf_Y hXY, vconf_Y hXY]
            · rw [vconf_of_ne hzX hzY, vconf_of_ne hzX hzY, hnext, Function.update_of_ne hzi]

end Proj

/-! ### Lifting virtual runs -/

section Lift

variable {I : Inst k m} {X Y : Fin k} {hx hy : Fin m} {D : Finset (Fin k)}
  (hM : MutualStars I X Y hx hy) (hI : I.SymmTwin) (hXD : X ∉ D) (hYD : Y ∉ D)

lemma nMoves_succ_eq (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) :
    nMoves o (t + 1) = nMoves o t + if o t ≠ none then 1 else 0 := by
  rw [nMoves_eq_sum, nMoves_eq_sum, Finset.sum_range_succ]

include hM in
lemma virt_owner_hy : (I.virt X Y hx hy D).owner hy = Y := by
  simp [Inst.virt, hM.hyo]

include hXD in
lemma virt_owner_mem {s : Fin m} {z : Fin k} (hz : z ∈ D)
    (h : (I.virt X Y hx hy D).owner s = z) : I.owner s = z := by
  simp only [Inst.virt] at h
  split_ifs at h
  · subst h; exact absurd hz hXD
  · exact h

lemma lconf_X (c : Conf k m) : lconf I X Y hx hy c X = if I.owner (c X) = X then c X else hx := by
  simp [lconf]

lemma lconf_Y (hXY : X ≠ Y) (c : Conf k m) :
    lconf I X Y hx hy c Y = if I.owner (c X) = X then hy else c X := by
  simp [lconf, Ne.symm hXY]

lemma lconf_of_ne {z : Fin k} (h1 : z ≠ X) (h2 : z ≠ Y) (c : Conf k m) :
    lconf I X Y hx hy c z = c z := by
  simp [lconf, h1, h2]

include hM hXD hYD in
/-- The two kinds of virtual moves. -/
lemma virt_move_cases {c : Conf k m} (hown : ∀ z, (I.virt X Y hx hy D).owner (c z) = z) {i : Fin k}
    {s : Fin m} (hc : (I.virt X Y hx hy D).CanMove c i s) :
    (i ∈ D ∧ i ≠ X ∧ i ≠ Y ∧ I.edge (c i) s ∧ I.owner s = i) ∨
    (i = X ∧ I.twin (c X) ≠ some s ∧ ((I.owner (c X) = X ∧ c X ≠ hx ∧ I.owner s = Y ∧ s ≠ hy) ∨
      (I.owner (c X) = Y ∧ c X ≠ hy ∧ I.owner s = X ∧ s ≠ hx))) := by
  obtain ⟨he, hos, _⟩ := hc
  have hoi := hown i
  rcases he with ⟨hD, he⟩ | ⟨htw, hh⟩
  · have hnY : I.owner (c i) ≠ Y := fun e => hYD (e ▸ hD)
    have hoi' : I.owner (c i) = i := (virt_owner_of_ne hnY).symm.trans hoi
    have hiD : i ∈ D := hoi' ▸ hD
    exact Or.inl ⟨hiD, fun e => hXD (e ▸ hiD), fun e => hYD (e ▸ hiD), he,
      virt_owner_mem hXD hiD hos⟩
  · have hpX : (I.virt X Y hx hy D).owner (c i) = X := by
      rcases hh with ⟨h1, _, _, _⟩ | ⟨h1, h2, _, _⟩
      · rw [virt_owner_of_ne (by rw [h1]; exact hM.ne)]; exact h1
      · exact virt_owner_leafY h1 h2
    have hiX : i = X := hoi.symm.trans hpX
    subst hiX
    exact Or.inr ⟨rfl, htw, hh⟩

include hM hI hXD hYD in
/-- **One virtual move lifts to at most two real moves.** -/
lemma lift_step {c c' : Conf k m} (hown : ∀ z, (I.virt X Y hx hy D).owner (c z) = z) {i : Fin k}
    {s : Fin m} (hc : (I.virt X Y hx hy D).CanMove c i s) (he : c' = Function.update c i s) :
    RB I (lconf I X Y hx hy c) (lconf I X Y hx hy c') 2 := by
  have hXY := hM.ne
  have hcX' : c' X = if i = X then s else c X := by
    rw [he]; by_cases hi : i = X
    · subst hi; simp
    · rw [Function.update_of_ne (Ne.symm hi), ite_eq_right hi]
  rcases virt_move_cases hM hXD hYD hown hc with ⟨hiD, hiX, hiY, hedge, hos⟩ | ⟨hiX, htw, hh⟩
  · -- a move of `D` is the same real move
    refine RB.mono (reach_one ⟨?_, hos, ?_⟩ ?_) (by omega)
    · rw [lconf_of_ne hiX hiY]; exact hedge
    · intro j hj
      by_cases hjX : j = X
      · subst hjX; rw [lconf_X]
        split_ifs
        · exact hc.2.2 j (Ne.symm hiX)
        · intro htw; have := hM.eq_hy_of_twin hI htw; rw [this, hM.hyo] at hos; exact hiY hos.symm
      · by_cases hjY : j = Y
        · subst hjY; rw [lconf_Y hXY]
          split_ifs
          · intro htw; have := hM.eq_hx_of_twin hI htw; rw [this, hM.hxo] at hos
            exact hiX hos.symm
          · exact hc.2.2 X (Ne.symm hiX)
        · rw [lconf_of_ne hjX hjY]; exact hc.2.2 j hj
    · funext z
      have hc'X : c' X = c X := by rw [hcX', ite_eq_right hiX]
      by_cases hzi : z = i
      · subst hzi; rw [Function.update_self, lconf_of_ne hiX hiY, he, Function.update_self]
      · rw [Function.update_of_ne hzi]
        by_cases hzX : z = X
        · subst hzX; rw [lconf_X, lconf_X, hc'X]
        · by_cases hzY : z = Y
          · subst hzY; rw [lconf_Y hXY, lconf_Y hXY, hc'X]
          · rw [lconf_of_ne hzX hzY, lconf_of_ne hzX hzY, he, Function.update_of_ne hzi]
  · have hXi : X = i := hiX.symm
    subst hXi
    have hc'X : c' X = s := by rw [hcX', ite_eq_left rfl]
    have hoth : ∀ z, z ≠ X → c' z = c z := fun z hz => by rw [he, Function.update_of_ne hz]
    have htw' : I.twin s ≠ some (c X) := fun e => htw (hI _ _ e)
    rcases hh with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · -- from an `X`-leaf to a `Y`-leaf: `Y` enters `s`, then `X` returns to its hub
      have hL : lconf I X Y hx hy c X = c X := by rw [lconf_X, ite_eq_left h1]
      have hLY : lconf I X Y hx hy c Y = hy := by rw [lconf_Y hXY, ite_eq_left h1]
      have m1 : I.CanMove (lconf I X Y hx hy c) Y s := by
        refine ⟨?_, h3, ?_⟩
        · rw [hLY]; exact (hM.starY _ _ hM.hyo).2 (Or.inl ⟨rfl, h3, h4⟩)
        · intro j hj
          by_cases hjX : j = X
          · subst hjX; rw [hL]; exact htw'
          · rw [lconf_of_ne hjX hj]; exact hc.2.2 j hjX
      refine RB.cast (RB.trans (reach_one m1 rfl) (reach_one (i := X) (s := hx) ⟨?_, hM.hxo, ?_⟩
        rfl)) rfl ?_
      · rw [Function.update_of_ne hXY, hL]
        exact (hM.starX _ _ h1).2 (Or.inr ⟨h2, rfl⟩)
      · intro j hj
        rw [hM.htw]
        by_cases hjY : j = Y
        · subst hjY; rw [Function.update_self]; exact fun e => h4 (Option.some_inj.1 e).symm
        · rw [Function.update_of_ne hjY, lconf_of_ne hj hjY]
          intro e
          have := hown j
          rw [← Option.some_inj.1 e, virt_owner_hy hM] at this
          exact hjY this.symm
      · funext z
        by_cases hzX : z = X
        · subst hzX
          rw [Function.update_self, lconf_X, hc'X, ite_eq_right (by rw [h3]; exact Ne.symm hXY)]
        · rw [Function.update_of_ne hzX]
          by_cases hzY : z = Y
          · subst hzY
            rw [Function.update_self, lconf_Y hXY, hc'X, ite_eq_right (by rw [h3]; exact Ne.symm hXY)]
          · rw [Function.update_of_ne hzY, lconf_of_ne hzX hzY, lconf_of_ne hzX hzY, hoth z hzX]
    · -- from a `Y`-leaf to an `X`-leaf: `X` enters `s`, then `Y` returns to its hub
      have hL : lconf I X Y hx hy c X = hx := by rw [lconf_X, ite_eq_right (by rw [h1]; exact Ne.symm hXY)]
      have hLY : lconf I X Y hx hy c Y = c X := by
        rw [lconf_Y hXY, ite_eq_right (by rw [h1]; exact Ne.symm hXY)]
      have m1 : I.CanMove (lconf I X Y hx hy c) X s := by
        refine ⟨?_, h3, ?_⟩
        · rw [hL]; exact (hM.starX _ _ hM.hxo).2 (Or.inl ⟨rfl, h3, h4⟩)
        · intro j hj
          by_cases hjY : j = Y
          · subst hjY; rw [hLY]; exact htw'
          · rw [lconf_of_ne hj hjY]; exact hc.2.2 j hj
      refine RB.cast (RB.trans (reach_one m1 rfl) (reach_one (i := Y) (s := hy) ⟨?_, hM.hyo, ?_⟩
        rfl)) rfl ?_
      · rw [Function.update_of_ne (Ne.symm hXY), hLY]
        exact (hM.starY _ _ h1).2 (Or.inr ⟨h2, rfl⟩)
      · intro j hj
        rw [hM.twin_hy hI]
        by_cases hjX : j = X
        · subst hjX; rw [Function.update_self]; exact fun e => h4 (Option.some_inj.1 e).symm
        · rw [Function.update_of_ne hjX, lconf_of_ne hjX hj]
          intro e
          have := hown j
          rw [← Option.some_inj.1 e, virt_owner_of_ne (by rw [hM.hxo]; exact hXY), hM.hxo] at this
          exact hjX this.symm
      · funext z
        by_cases hzY : z = Y
        · subst hzY
          rw [Function.update_self, lconf_Y hXY, hc'X, ite_eq_left h3]
        · rw [Function.update_of_ne hzY]
          by_cases hzX : z = X
          · subst hzX
            rw [Function.update_self, lconf_X, hc'X, ite_eq_left h3]
          · rw [Function.update_of_ne hzX, lconf_of_ne hzX hzY, lconf_of_ne hzX hzY, hoth z hzX]

include hM hI hXD hYD in
/-- **Lifting: a virtual run gives a real run with at most twice the moves.** -/
theorem lift_rb {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun (I.virt X Y hx hy D) conf o L)
    (hown : ∀ t ≤ L, ∀ z, (I.virt X Y hx hy D).owner (conf t z) = z) :
    RB I (lconf I X Y hx hy (conf 0)) (lconf I X Y hx hy (conf L)) (2 * nMoves o L) := by
  suffices ∀ t ≤ L, RB I (lconf I X Y hx hy (conf 0)) (lconf I X Y hx hy (conf t))
      (2 * nMoves o t) from this L le_rfl
  intro t
  induction t with
  | zero => intro _; exact RB.refl _ _
  | succ t ih =>
    intro ht
    have hst := h t (by omega)
    rw [nMoves_succ_eq]
    cases hot : o t with
    | none =>
      rw [hot] at hst
      rw [hst]
      exact RB.mono (ih (by omega)) (by omega)
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hst
      exact RB.mono (RB.trans (ih (by omega))
        (lift_step hM hI hXD hYD (hown t (by omega)) hst.1 hst.2)) (by simp; omega)

end Lift

/-! ### The shared-gear lemma -/

section Main

variable {I : Inst k m} {X Y : Fin k} {hx hy : Fin m} {D : Finset (Fin k)}
  (hM : MutualStars I X Y hx hy) (hI : I.SymmTwin)

include hM hI in
/-- Normalising the held leaves: one real move from a configuration to its virtual image and
back. -/
lemma lconf_vconf_rb {c : Conf k m} (hown : ∀ z, I.owner (c z) = z) (hval : Valid I c) {w : Fin m}
    (hw : (w = c X ∧ c X ≠ hx) ∨ (w = c Y ∧ c Y ≠ hy)) :
    RB I c (lconf I X Y hx hy (vconf X Y hy c w)) 1 ∧
      RB I (lconf I X Y hx hy (vconf X Y hy c w)) c 1 := by
  have hXY := hM.ne
  set Lc := lconf I X Y hx hy (vconf X Y hy c w) with hLcdef
  have hLo : ∀ z, z ≠ X → z ≠ Y → Lc z = c z := fun z h1 h2 => by
    rw [hLcdef, lconf_of_ne h1 h2, vconf_of_ne h1 h2]
  rcases hw with ⟨rfl, hXne⟩ | ⟨rfl, hYne⟩
  · have hLX : Lc X = c X := by rw [hLcdef, lconf_X, vconf_X, ite_eq_left (hown X)]
    have hLY : Lc Y = hy := by rw [hLcdef, lconf_Y hXY, vconf_X, ite_eq_left (hown X)]
    by_cases hY : c Y = hy
    · have : Lc = c := by
        funext z
        by_cases hzX : z = X
        · rw [hzX]; exact hLX
        by_cases hzY : z = Y
        · rw [hzY, hLY, hY]
        exact hLo z hzX hzY
      rw [this]; exact ⟨RB.refl _ _, RB.refl _ _⟩
    · have hLu : Lc = Function.update c Y hy := by
        funext z
        by_cases hzY : z = Y
        · rw [hzY, hLY, Function.update_self]
        rw [Function.update_of_ne hzY]
        by_cases hzX : z = X
        · rw [hzX]; exact hLX
        exact hLo z hzX hzY
      constructor
      · refine reach_one ⟨?_, hM.hyo, ?_⟩ hLu
        · exact (hM.starY _ _ (hown Y)).2 (Or.inr ⟨hY, rfl⟩)
        · intro j hj
          rw [hM.twin_hy hI]
          intro e
          have e' := Option.some_inj.1 e
          by_cases hjX : j = X
          · rw [hjX] at e'; exact hXne e'.symm
          · have := hown j; rw [← e', hM.hxo] at this; exact hjX this.symm
      · refine reach_one (i := Y) (s := c Y) ⟨?_, hown Y, ?_⟩ ?_
        · rw [hLY]; exact (hM.starY _ _ hM.hyo).2 (Or.inl ⟨rfl, hown Y, hY⟩)
        · intro j hj
          by_cases hjX : j = X
          · rw [hjX, hLX]; exact hval Y X (Ne.symm hXY)
          · rw [hLo j hjX hj]; exact hval Y j (Ne.symm hj)
        · funext z
          by_cases hzY : z = Y
          · rw [hzY, Function.update_self]
          rw [Function.update_of_ne hzY]
          by_cases hzX : z = X
          · rw [hzX]; exact hLX.symm
          exact (hLo z hzX hzY).symm
  · have hnX : I.owner (c Y) ≠ X := by rw [hown Y]; exact Ne.symm hXY
    have hLX : Lc X = hx := by rw [hLcdef, lconf_X, vconf_X, ite_eq_right hnX]
    have hLY : Lc Y = c Y := by rw [hLcdef, lconf_Y hXY, vconf_X, ite_eq_right hnX]
    by_cases hX : c X = hx
    · have : Lc = c := by
        funext z
        by_cases hzX : z = X
        · rw [hzX, hLX, hX]
        by_cases hzY : z = Y
        · rw [hzY]; exact hLY
        exact hLo z hzX hzY
      rw [this]; exact ⟨RB.refl _ _, RB.refl _ _⟩
    · have hLu : Lc = Function.update c X hx := by
        funext z
        by_cases hzX : z = X
        · rw [hzX, hLX, Function.update_self]
        rw [Function.update_of_ne hzX]
        by_cases hzY : z = Y
        · rw [hzY]; exact hLY
        exact hLo z hzX hzY
      constructor
      · refine reach_one ⟨?_, hM.hxo, ?_⟩ hLu
        · exact (hM.starX _ _ (hown X)).2 (Or.inr ⟨hX, rfl⟩)
        · intro j hj
          rw [hM.htw]
          intro e
          have e' := Option.some_inj.1 e
          by_cases hjY : j = Y
          · rw [hjY] at e'; exact hYne e'.symm
          · have := hown j; rw [← e', hM.hyo] at this; exact hjY this.symm
      · refine reach_one (i := X) (s := c X) ⟨?_, hown X, ?_⟩ ?_
        · rw [hLX]; exact (hM.starX _ _ hM.hxo).2 (Or.inl ⟨rfl, hown X, hX⟩)
        · intro j hj
          by_cases hjY : j = Y
          · rw [hjY, hLY]; exact hval X Y hXY
          · rw [hLo j hj hjY]; exact hval X j (Ne.symm hj)
        · funext z
          by_cases hzX : z = X
          · rw [hzX, Function.update_self]
          rw [Function.update_of_ne hzX]
          by_cases hzY : z = Y
          · rw [hzY]; exact hLY.symm
          exact (hLo z hzX hzY).symm

include hM hI in
/-- The virtual image of a valid configuration is valid, with the virtual owners. -/
lemma vconf_inv {c : Conf k m} (hown : ∀ z, I.owner (c z) = z) (hval : Valid I c) {w : Fin m}
    (hw : (w = c X ∧ c X ≠ hx) ∨ (w = c Y ∧ c Y ≠ hy)) :
    (∀ z, (I.virt X Y hx hy D).owner (vconf X Y hy c w z) = z) ∧
      Valid (I.virt X Y hx hy D) (vconf X Y hy c w) := by
  have hXY := hM.ne
  have hwX : (I.virt X Y hx hy D).owner w = X := by
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, hYne⟩
    · rw [virt_owner_of_ne (by rw [hown X]; exact hXY)]; exact hown X
    · exact virt_owner_leafY (hown Y) hYne
  have hwhx : w ≠ hx := by
    rcases hw with ⟨rfl, hXne⟩ | ⟨rfl, _⟩
    · exact hXne
    · intro e; have := hown Y; rw [e, hM.hxo] at this; exact hXY this
  -- the positions of `w`'s twin partners
  have hwv : ∀ j, j ≠ X → j ≠ Y → I.twin w ≠ some (c j) ∧ I.twin (c j) ≠ some w := by
    intro j h1 h2
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨hval X j (Ne.symm h1), hval j X h1⟩
    · exact ⟨hval Y j (Ne.symm h2), hval j Y h2⟩
  refine ⟨fun z => ?_, fun i j hij => ?_⟩
  · by_cases hzX : z = X
    · rw [hzX, vconf_X]; exact hwX
    by_cases hzY : z = Y
    · rw [hzY, vconf_Y hXY]; exact virt_owner_hy hM
    rw [vconf_of_ne hzX hzY, virt_owner_of_ne (by rw [hown z]; exact hzY)]; exact hown z
  · show I.twin (vconf X Y hy c w i) ≠ some (vconf X Y hy c w j)
    have hhy : ∀ z, z ≠ Y → c z ≠ hy := fun z hz e => by
      have := hown z; rw [e, hM.hyo] at this; exact hz this.symm
    have hhx : ∀ z, z ≠ X → c z ≠ hx := fun z hz e => by
      have := hown z; rw [e, hM.hxo] at this; exact hz this.symm
    by_cases hiX : i = X
    · rw [hiX, vconf_X]
      by_cases hjY : j = Y
      · rw [hjY, vconf_Y hXY]; intro e; exact hwhx (hM.eq_hx_of_twin hI e)
      · rw [vconf_of_ne (hiX ▸ Ne.symm hij) hjY]; exact (hwv j (hiX ▸ Ne.symm hij) hjY).1
    by_cases hiY : i = Y
    · rw [hiY, vconf_Y hXY, hM.twin_hy hI]
      by_cases hjX : j = X
      · rw [hjX, vconf_X]; intro e; exact hwhx (Option.some_inj.1 e).symm
      · rw [vconf_of_ne hjX (hiY ▸ Ne.symm hij)]; intro e
        exact hhx j hjX (Option.some_inj.1 e).symm
    rw [vconf_of_ne hiX hiY]
    by_cases hjX : j = X
    · rw [hjX, vconf_X]; exact (hwv i hiX hiY).2
    by_cases hjY : j = Y
    · rw [hjY, vconf_Y hXY]; intro e; exact hiX (by
        have := hown i; rw [hM.eq_hx_of_twin hI e, hM.hxo] at this; exact this.symm)
    rw [vconf_of_ne hjX hjY]; exact hval i j hij

omit hM hI in
lemma virt_cycleTok (hXD : X ∉ D) (hYD : Y ∉ D) {z : Fin k} (hz : z ∈ D)
    {nxt : Fin m → Fin m} (h : I.CycleTok z nxt) : (I.virt X Y hx hy D).CycleTok z nxt := by
  refine ⟨fun s s' hs he => ?_, fun s s' hs hs' hne => ?_⟩
  · have hs0 := virt_owner_mem hXD hz hs
    rcases he with ⟨_, he⟩ | ⟨_, hh⟩
    · exact h.1 s s' hs0 he
    · rcases hh with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hs0] at h1; subst h1; exact absurd hz hXD
      · rw [hs0] at h1; subst h1; exact absurd hz hYD
  · exact h.2 s s' (virt_owner_mem hXD hz hs) (virt_owner_mem hXD hz hs') hne

omit hM hI in
lemma virt_within (hYD : Y ∉ D) {a z : Fin k} {d : ℕ} (ha : a ∈ D)
    (hw : Within I (ownStates I) D a z d) :
    Within (I.virt X Y hx hy D) (ownStates (I.virt X Y hx hy D)) D a z d := by
  induction hw with
  | base => exact Within.base
  | @step z z' d hw hz' hadj ih =>
    refine Within.step ih hz' ?_
    obtain ⟨s, hs, s', hs', htw, h1, h2, hne⟩ := hadj
    have hz : z ∈ D := within_mem hw ha
    have e1 : (I.virt X Y hx hy D).owner s = z := by
      rw [virt_owner_of_ne (by rw [h1]; exact fun e => hYD (e ▸ hz))]; exact h1
    have e2 : (I.virt X Y hx hy D).owner s' = z' := by
      rw [virt_owner_of_ne (by rw [h2]; exact fun e => hYD (e ▸ hz'))]; exact h2
    exact ⟨s, e1, s', e2, htw, e1, e2, hne⟩

include hM hI in
/-- **The shared-gear lemma.**  Two stars with twinned hubs over a connected set of cycle tokens,
all other tokens resting: a cheapest run has at most `2·m(m(2δ + 2) + 1) + 2` moves. -/
theorem sharedGear_bound (hXD : X ∉ D) (hYD : Y ∉ D) (hD : D.Nonempty)
    {nxt : Fin k → Fin m → Fin m} (hS : ∀ z ∈ D, I.CycleTok z (nxt z)) {δ : ℕ}
    (hconn : ∀ a ∈ D, ∀ z ∈ D, ∃ d ≤ δ, Within I (ownStates I) D a z d)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ z, I.owner (conf 0 z) = z) (hval : Valid I (conf 0))
    (hfroz : ∀ t < L, ∀ i s, o t = some (i, s) → i = X ∨ i = Y ∨ i ∈ D) :
    nMoves o L ≤ 2 * (m * (m * (2 * δ + 2) + 1)) + 2 := by
  classical
  have hXY := hM.ne
  have hownt := owner_conf h.1 hown
  have hvalt := valid_run hI h.1 hval
  -- the start of `W`
  set w₀ := if conf 0 X ≠ hx then conf 0 X else conf 0 Y with hw₀def
  have hw₀ : (w₀ = conf 0 X ∧ conf 0 X ≠ hx) ∨ (w₀ = conf 0 Y ∧ conf 0 Y ≠ hy) := by
    by_cases hX : conf 0 X ≠ hx
    · exact Or.inl ⟨by rw [hw₀def, ite_eq_left hX], hX⟩
    · refine Or.inr ⟨by rw [hw₀def, ite_eq_right hX], fun hY => hval X Y hXY ?_⟩
      rw [not_not.1 hX, hY]; exact hM.htw
  have hwL : WInv conf X Y hx hy (wpos conf o X Y hx hy w₀) L :=
    wpos_inv hM h.1 hvalt hw₀ L le_rfl
  have hproj := vproj_run (D := D) hM hI h.1 hownt hvalt hfroz hw₀
  set V := I.virt X Y hx hy D with hVdef
  have hV : V.SymmTwin := hI
  have hreach : ∃ N, Reach V (vconf X Y hy (conf 0) w₀)
      (vconf X Y hy (conf L) (wpos conf o X Y hx hy w₀ L)) N :=
    ⟨_, _, _, L, hproj, rfl, rfl, rfl⟩
  obtain ⟨conf', o', L', hr', h0', hL', hN'⟩ := Nat.find_spec hreach
  have hsh : IsShortest V conf' o' L' := by
    refine ⟨hr', fun N hN => ?_⟩
    rw [h0', hL'] at hN
    rw [hN']
    exact Nat.find_min' hreach hN
  obtain ⟨hvo, hvv⟩ := vconf_inv (D := D) hM hI hown hval hw₀
  have hown' := owner_conf hr' (by rw [h0']; exact hvo)
  have hval' := valid_run hV hr' (by rw [h0']; exact hvv)
  have hfroz' : ∀ t < L', ∀ i s, o' t = some (i, s) → i = X ∨ i ∈ D := by
    intro t ht i s hot
    have hst := hr' t ht
    rw [hot] at hst
    rcases virt_move_cases hM hXD hYD (hown' t (by omega)) hst.1 with ⟨hiD, _⟩ | ⟨hiX, _⟩
    · exact Or.inr hiD
    · exact Or.inl hiX
  have hP := choice_bound' (I := V) hV hXD hD (fun z hz => virt_cycleTok hXD hYD hz (hS z hz))
    (fun a ha z hz => by
      obtain ⟨d, hd, hw⟩ := hconn a ha z hz
      exact ⟨d, hd, virt_within hYD ha hw⟩)
    (isShortest_trunc hsh) (fun t z => hown' _ (min_le_right _ _) z)
    (fun t z z' hzz => hval' _ (min_le_right _ _) z z' hzz) hfroz'
  have hlift := lift_rb hM hI hXD hYD hr' hown'
  rw [h0', hL'] at hlift
  obtain ⟨e₀, _⟩ := lconf_vconf_rb hM hI hown hval hw₀
  obtain ⟨_, e₁⟩ := lconf_vconf_rb hM hI (hownt L le_rfl) (hvalt L le_rfl) hwL
  obtain ⟨N, hN, hr⟩ := RB.trans (RB.trans e₀ hlift) e₁
  have := h.2 N hr
  set P := m * (m * (2 * δ + 2) + 1)
  omega

end Main

end MX
