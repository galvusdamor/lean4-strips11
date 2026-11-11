/-
  GATE REALISATION FOR THE ENGINE FAMILY (swarm smwcgu6ee, member m8).

  `M1Hub.hub_lower` is conditional on the greedy emitter phase of the hub word `l` of a plan
  clearing: `(phGo hubNone l L 0).1 = 0`.  This file discharges that hypothesis for an arbitrary
  solving plan of `engTask L`, and concludes

      7 + 8*(L/2)  <=  wcntE pi (Sum.inl 4)      for every solving plan, every L >= 1.

  MECHANISM.  The plan is folded through a provenance state recording, for every track cell, the
  index of the emission that last wrote its value.  Provenance is antitone along the track, so a
  final track equal to `patB L` forces `L` strictly decreasing provenance indices, whose emission
  values alternate `true, false, true, …`.  Each of those emissions happens at a hub state offering
  the matching gate (validity + precondition), so reading them off gives a nondecreasing gate
  schedule in the hub word; `M1Gate.gfold_clears` then clears the phase process, and `hub_lower`
  gives the count.  No zigzag/`alt` invariant and no plan-level phase fold is needed.
-/
import Mathlib
import Strips11.M1Gate
import Strips11.M1Plan

set_option maxRecDepth 100000

namespace Strips11
namespace M8Gate

open M10Engine M1Hub M1Gate

variable {L : ℕ}

/-! ## 1. The provenance automaton of a plan -/

/-- Set a value in a `ℕ → ℕ` function. -/
def setN (t : ℕ → ℕ) (i : ℕ) (b : ℕ) : ℕ → ℕ := fun j => if j = i then b else t j

theorem setN_same (t : ℕ → ℕ) (i b : ℕ) : setN t i b i = b := by simp [setN]

theorem setN_of_ne {t : ℕ → ℕ} {i j : ℕ} (h : j ≠ i) (b : ℕ) : setN t i b j = t j := by
  simp [setN, h]

/-- Gate index of an emitted value: `true` (an `emitP`) needs `hub 0 = true`, `false` (an
`emitM`) needs `hub 3 = false`. -/
def gidx (v : Bool) : ℕ := if v then 0 else 1

theorem gidx_true : gidx true = 0 := rfl
theorem gidx_false : gidx false = 1 := rfl

/-- The provenance state of a plan prefix.

`hs` is the list of hub states visited so far (the hub-state sequence of the hub word read so
far); `evp k` / `evg k` are the hub-word position and the open-gate flag of the `k`-th emission;
`prod i` is the index of the emission that last wrote track cell `i`. -/
structure St (L : ℕ) where
  hub : Hub
  tr : ℕ → Bool
  prod : ℕ → ℕ
  evs : List Bool
  evp : ℕ → ℕ
  evg : ℕ → Bool
  hs : List Hub

namespace St

variable {L : ℕ}

/-- Number of emissions so far. -/
def cnt (w : St L) : ℕ := w.evs.length

/-- Value of the `k`-th emission (`k ≥ 1`). -/
def evAt (w : St L) (k : ℕ) : Bool := w.evs.getD (k - 1) false

/-- Current position in the hub word (index of the last visited hub state). -/
def pos (w : St L) : ℕ := w.hs.length - 1

def init (L : ℕ) : St L :=
  ⟨hubNone, (fun _ => false), (fun _ => 0), [], (fun _ => 0), (fun _ => true), [hubNone]⟩

/-- Record an emission of value `v` into track cell `0`. -/
def emit (w : St L) (v : Bool) : St L where
  hub := w.hub
  tr := setAt w.tr 0 v
  prod := setN w.prod 0 (w.cnt + 1)
  evs := w.evs ++ [v]
  evp := fun j => if w.cnt + 1 ≤ j then w.pos else w.evp j
  evg := fun j => if j = w.cnt + 1 then gateOK w.hub (gidx v) else w.evg j
  hs := w.hs

/-- Shift track cell `j-1` into cell `j` (copying the value `v`). -/
def shift (w : St L) (j : ℕ) (v : Bool) : St L where
  hub := w.hub
  tr := setAt w.tr j v
  prod := setN w.prod j (w.prod (j - 1))
  evs := w.evs
  evp := w.evp
  evg := w.evg
  hs := w.hs

/-- Move the hub to `h`. -/
def hmove (w : St L) (h : Hub) : St L where
  hub := h
  tr := w.tr
  prod := w.prod
  evs := w.evs
  evp := fun j => if w.cnt + 1 ≤ j then w.hs.length else w.evp j
  evg := w.evg
  hs := w.hs ++ [h]

/-- One plan step. -/
def fstep (w : St L) (a : Action (V L)) : St L :=
  match hubOf a with
  | some p => hmove w (hstep w.hub p)
  | none =>
      match a.eff.var with
      | Sum.inl _ => w
      | Sum.inr j => if (j : ℕ) = 0 then emit w a.eff.val else shift w j.val a.eff.val

/-- Fold over a plan. -/
def frun (w : St L) (π : List (Action (V L))) : St L := π.foldl fstep w

/-- Fold over a plan from the initial state. -/
def go (π : List (Action (V L))) : St L := frun (init L) π

/-! ### Field computation rules -/

@[simp] theorem emit_hub (w : St L) (v : Bool) : (emit w v).hub = w.hub := rfl
@[simp] theorem emit_tr (w : St L) (v : Bool) : (emit w v).tr = setAt w.tr 0 v := rfl
@[simp] theorem emit_prod (w : St L) (v : Bool) : (emit w v).prod = setN w.prod 0 (w.cnt + 1) := rfl
@[simp] theorem emit_evs (w : St L) (v : Bool) : (emit w v).evs = w.evs ++ [v] := rfl
@[simp] theorem emit_evp (w : St L) (v : Bool) :
    (emit w v).evp = fun j => if w.cnt + 1 ≤ j then w.pos else w.evp j := rfl
@[simp] theorem emit_evg (w : St L) (v : Bool) :
    (emit w v).evg = fun j => if j = w.cnt + 1 then gateOK w.hub (gidx v) else w.evg j := rfl
@[simp] theorem emit_hs (w : St L) (v : Bool) : (emit w v).hs = w.hs := rfl

@[simp] theorem shift_hub (w : St L) (j : ℕ) (v : Bool) : (shift w j v).hub = w.hub := rfl
@[simp] theorem shift_tr (w : St L) (j : ℕ) (v : Bool) : (shift w j v).tr = setAt w.tr j v := rfl
@[simp] theorem shift_prod (w : St L) (j : ℕ) (v : Bool) :
    (shift w j v).prod = setN w.prod j (w.prod (j - 1)) := rfl
@[simp] theorem shift_evs (w : St L) (j : ℕ) (v : Bool) : (shift w j v).evs = w.evs := rfl
@[simp] theorem shift_evp (w : St L) (j : ℕ) (v : Bool) : (shift w j v).evp = w.evp := rfl
@[simp] theorem shift_evg (w : St L) (j : ℕ) (v : Bool) : (shift w j v).evg = w.evg := rfl
@[simp] theorem shift_hs (w : St L) (j : ℕ) (v : Bool) : (shift w j v).hs = w.hs := rfl

@[simp] theorem hmove_hub (w : St L) (h : Hub) : (hmove w h).hub = h := rfl
@[simp] theorem hmove_tr (w : St L) (h : Hub) : (hmove w h).tr = w.tr := rfl
@[simp] theorem hmove_prod (w : St L) (h : Hub) : (hmove w h).prod = w.prod := rfl
@[simp] theorem hmove_evs (w : St L) (h : Hub) : (hmove w h).evs = w.evs := rfl
@[simp] theorem hmove_evp (w : St L) (h : Hub) :
    (hmove w h).evp = fun j => if w.cnt + 1 ≤ j then w.hs.length else w.evp j := rfl
@[simp] theorem hmove_evg (w : St L) (h : Hub) : (hmove w h).evg = w.evg := rfl
@[simp] theorem hmove_hs (w : St L) (h : Hub) : (hmove w h).hs = w.hs ++ [h] := rfl

theorem cnt_emit (w : St L) (v : Bool) : (emit w v).cnt = w.cnt + 1 := by
  simp [cnt]

theorem cnt_shift (w : St L) (j : ℕ) (v : Bool) : (shift w j v).cnt = w.cnt := rfl
theorem cnt_hmove (w : St L) (h : Hub) : (hmove w h).cnt = w.cnt := rfl

theorem pos_emit (w : St L) (v : Bool) : (emit w v).pos = w.pos := rfl
theorem pos_shift (w : St L) (j : ℕ) (v : Bool) : (shift w j v).pos = w.pos := rfl
theorem pos_hmove (w : St L) (h : Hub) : (hmove w h).pos = w.hs.length := by
  simp only [pos, hmove_hs, List.length_append, List.length_singleton]
  omega

/-! ### Classification of one fold step -/

theorem fstep_hub {w : St L} {a : Action (V L)} {p : HA} (h : hubOf a = some p) :
    fstep w a = hmove w (hstep w.hub p) := by simp [fstep, h]

theorem fstep_inl {w : St L} {a : Action (V L)} {i : Fin 5} (h1 : hubOf a = none)
    (h2 : a.eff.var = Sum.inl i) : fstep w a = w := by simp [fstep, h1, h2]

theorem fstep_emit {w : St L} {a : Action (V L)} {j : Fin L} (h1 : hubOf a = none)
    (h2 : a.eff.var = Sum.inr j) (h3 : (j : ℕ) = 0) :
    fstep w a = emit w a.eff.val := by simp [fstep, h1, h2, h3]

theorem fstep_shift {w : St L} {a : Action (V L)} {j : Fin L} (h1 : hubOf a = none)
    (h2 : a.eff.var = Sum.inr j) (h3 : (j : ℕ) ≠ 0) :
    fstep w a = shift w j.val a.eff.val := by simp [fstep, h1, h2, h3]

theorem fstep_hub_none {w : St L} {a : Action (V L)} (h : hubOf a = none) :
    (fstep w a).hub = w.hub := by
  cases hev : a.eff.var with
  | inl i => rw [fstep_inl h hev]
  | inr j =>
      by_cases h3 : (j : ℕ) = 0
      · rw [fstep_emit h hev h3]; rfl
      · rw [fstep_shift h hev h3]; rfl

/-! ### Semantic correspondence: one fold step is one plan step -/

theorem fstep_sem (hL : 0 < L) {w : St L} {a : Action (V L)} (ha : a ∈ (engTask L hL).acts)
    (hpre : (toSt2 (L := L) (w.hub, w.tr)).Sat a.pre) :
    step (toSt2 (L := L) (w.hub, w.tr)) a
      = toSt2 (L := L) ((fstep w a).hub, (fstep w a).tr) := by
  rcases M1Class.classify hL ha with ⟨p, hp, rfl⟩ | rfl | rfl | ⟨i, b, hb, rfl⟩
  · rw [fstep_hub (hubOf_hAct p), step2_hAct]
    rfl
  · rw [fstep_emit (hubOf_emitP hL) rfl rfl,
      show step (toSt2 (L := L) (w.hub, w.tr)) (emitP hL)
        = toSt2 (L := L) (w.hub, setAt w.tr 0 true) from step2_htAct _ 0 true 0 hL true]
    rfl
  · rw [fstep_emit (hubOf_emitM hL) rfl rfl,
      show step (toSt2 (L := L) (w.hub, w.tr)) (emitM hL)
        = toSt2 (L := L) (w.hub, setAt w.tr 0 false) from step2_htAct _ 3 false 0 hL false]
    rfl
  · rw [fstep_shift (hubOf_tAct i b ⟨i.val + 1, hb⟩ b) rfl (by simp),
      show step (toSt2 (L := L) (w.hub, w.tr)) (tAct i b ⟨i.val + 1, hb⟩ b)
        = toSt2 (L := L) (w.hub, setAt w.tr (i.val + 1) b) from
        step2_tAct _ i.val i.isLt b (i.val + 1) hb b]
    rfl

/-- The semantic state after a prefix of a valid plan is the fold state. -/
theorem frun_sem (hL : 0 < L) (π : List (Action (V L))) (w : St L)
    (hval : (engTask L hL).Valid (toSt2 (L := L) (w.hub, w.tr)) π) :
    run (toSt2 (L := L) (w.hub, w.tr)) π
      = toSt2 (L := L) ((frun w π).hub, (frun w π).tr) := by
  induction π generalizing w with
  | nil => rfl
  | cons a l ih =>
      obtain ⟨ha, hpre, htl⟩ := hval
      have hstep := fstep_sem hL ha hpre
      rw [show frun w (a :: l) = frun (fstep w a) l from rfl]
      rw [run_cons, hstep]
      exact ih (fstep w a) (by rwa [hstep] at htl)

/-- The hub state of the fold follows the hub word. -/
theorem hub_frun (π : List (Action (V L))) (w : St L) :
    (frun w π).hub = hrun w.hub (hubWord π) := by
  induction π generalizing w with
  | nil => rfl
  | cons a l ih =>
      have h1 : (frun w (a :: l)).hub = (frun (fstep w a) l).hub := rfl
      rw [h1]
      cases hh : hubOf a with
      | some p =>
          rw [hubWord_cons_some hh]
          have hhub : (fstep w a).hub = hstep w.hub p := by rw [fstep_hub hh]; rfl
          rw [show hrun w.hub (p :: hubWord l) = hrun (hstep w.hub p) (hubWord l) from rfl,
            ← hhub]
          exact ih _
      | none =>
          rw [hubWord_cons_none hh]
          have hhub : (fstep w a).hub = w.hub := fstep_hub_none hh
          rw [← hhub]
          exact ih _

/-- The visited-hub-state list of the fold is the hub-state sequence of the hub word. -/
theorem hs_frun (π : List (Action (V L))) (w : St L) :
    (frun w π).hs = w.hs ++ (hseq w.hub (hubWord π)).tail := by
  induction π generalizing w with
  | nil => simp [frun, hseq, hubWord]
  | cons a l ih =>
      have h1 : (frun w (a :: l)).hs = (frun (fstep w a) l).hs := rfl
      rw [h1, ih]
      cases hh : hubOf a with
      | some p =>
          rw [hubWord_cons_some hh, fstep_hub hh]
          have htail : (hseq w.hub (p :: hubWord l)).tail
              = hseq (M10Engine.hstep w.hub p) (hubWord l) := rfl
          rw [htail]
          simp only [hmove_hub, hmove_hs]
          rw [List.append_assoc]
          cases hubWord l with
          | nil => rfl
          | cons q t => rfl
      | none =>
          rw [hubWord_cons_none hh]
          have hhub : (fstep w a).hub = w.hub := fstep_hub_none hh
          have hhs : (fstep w a).hs = w.hs := by
            cases hev : a.eff.var with
            | inl i => rw [fstep_inl hh hev]
            | inr j =>
                by_cases h3 : (j : ℕ) = 0
                · rw [fstep_emit hh hev h3]; rfl
                · rw [fstep_shift hh hev h3]; rfl
          rw [hhs, hhub]


/-! ## 2. The provenance invariant -/

/-- The invariant of the provenance fold. -/
structure Inv (L : ℕ) (w : St L) : Prop where
  /-- a provenance index never exceeds the number of emissions -/
  prod_le : ∀ i, w.prod i ≤ w.cnt
  /-- provenance is antitone along the track -/
  prod_anti : ∀ i, w.prod (i + 1) ≤ w.prod i
  /-- a cell's value is the value of the emission recorded in its provenance -/
  tr_val : ∀ i, w.tr i = (if w.prod i = 0 then false else w.evAt (w.prod i))
  /-- an emission position is a position of the visited hub-state list -/
  evp_le_pos : ∀ i, 0 < i → i ≤ w.cnt → w.evp i ≤ w.pos
  /-- emission positions are nondecreasing -/
  evp_mono : ∀ i, 0 < i → i < w.cnt → w.evp i ≤ w.evp (i + 1)
  /-- the not yet used emission positions are the current position -/
  evp_future : ∀ j, w.cnt + 1 ≤ j → w.evp j = w.pos
  /-- every recorded emission happened at an open gate -/
  evg_ok : ∀ i, 0 < i → i ≤ w.cnt → w.evg i = true
  /-- the recorded flag is the gate condition at the recorded hub state -/
  evg_gate : ∀ i, 0 < i → i ≤ w.cnt →
    w.evg i = gateOK (w.hs.getD (w.evp i) hubNone) (gidx (w.evAt i))
  /-- the last visited hub state is the current hub state -/
  hs_last : w.hs.getD (w.hs.length - 1) hubNone = w.hub
  /-- the visited list is nonempty -/
  hs_ne : w.hs ≠ []

theorem inv_init (L : ℕ) : Inv L (init L) := by
  have hpos : (init L).pos = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [init, cnt]
  · intro i; simp [init]
  · intro i; simp [init]
  · intro i hi hle; simp [init, cnt] at hle ⊢
  · intro i hi hlt; simp [init, cnt] at hlt
  · intro j hj; rw [hpos]; simp [init]
  · intro i hi hle; simp [init, cnt] at hle; omega
  · intro i hi hle; simp [init, cnt] at hle; omega
  · simp [init]
  · simp [init]

/-! ### Reading emissions of the extended list -/

theorem getD_concat : ∀ (l : List Bool) (v : Bool), (l ++ [v]).getD l.length false = v
  | [], v => rfl
  | a :: l, v => getD_concat l v

theorem evAt_emit_self (w : St L) (v : Bool) : (emit w v).evAt (w.cnt + 1) = v := by
  have h : (emit w v).evAt (w.cnt + 1) = (w.evs ++ [v]).getD w.cnt false := by
    simp [evAt, cnt]
  rw [h]
  exact getD_concat w.evs v

theorem evAt_emit_other (w : St L) (v : Bool) {k : ℕ} (hk : 0 < k) (hk' : k ≤ w.cnt) :
    (emit w v).evAt k = w.evAt k := by
  have h1 : (emit w v).evAt k = (w.evs ++ [v]).getD (k - 1) false := rfl
  have h2 : w.evAt k = w.evs.getD (k - 1) false := rfl
  rw [h1, h2]
  exact List.getD_append _ _ _ _ (by simp [cnt] at hk' ⊢; omega)

theorem prod_emit_zero (w : St L) (v : Bool) : (emit w v).prod 0 = w.cnt + 1 :=
  setN_same w.prod 0 (w.cnt + 1)

theorem prod_emit_succ (w : St L) (v : Bool) (i : ℕ) :
    (emit w v).prod (i + 1) = w.prod (i + 1) :=
  setN_of_ne (t := w.prod) (i := 0) (j := i + 1) (by omega) (w.cnt + 1)

/-- The last entry of a nonempty visited list. -/
theorem hs_last_append (l : List Hub) (h : Hub) :
    (l ++ [h]).getD ((l ++ [h]).length - 1) hubNone = h := by
  rw [List.length_append, List.length_singleton]
  rw [show l.length + 1 - 1 = l.length from by omega]
  rw [List.getD_append_right]
  · simp
  · omega

theorem getD_append_mono (l l' : List Hub) (d : Hub) (n : ℕ) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := List.getD_append _ _ _ _ h

/-! ### Evaluation rules for the position / flag fields -/

theorem emit_evp_le (w : St L) (v : Bool) {j : ℕ} (h : w.cnt + 1 ≤ j) :
    (emit w v).evp j = w.pos := by
  rw [emit_evp]; exact if_pos h

theorem emit_evp_gt (w : St L) (v : Bool) {j : ℕ} (h : ¬ w.cnt + 1 ≤ j) :
    (emit w v).evp j = w.evp j := by
  rw [emit_evp]; exact if_neg h

theorem emit_evg_eq (w : St L) (v : Bool) :
    (emit w v).evg (w.cnt + 1) = gateOK w.hub (gidx v) := by
  rw [emit_evg]; exact if_pos rfl

theorem emit_evg_ne (w : St L) (v : Bool) {j : ℕ} (h : j ≠ w.cnt + 1) :
    (emit w v).evg j = w.evg j := by
  rw [emit_evg]; exact if_neg h

theorem hmove_evp_le (w : St L) (h : Hub) {j : ℕ} (hj : w.cnt + 1 ≤ j) :
    (hmove w h).evp j = w.hs.length := by
  rw [hmove_evp]; exact if_pos hj

theorem hmove_evp_gt (w : St L) (h : Hub) {j : ℕ} (hj : ¬ w.cnt + 1 ≤ j) :
    (hmove w h).evp j = w.evp j := by
  rw [hmove_evp]; exact if_neg hj

/-! ### Preservation -/

theorem inv_emit {w : St L} {v : Bool} (hi : Inv L w)
    (hg : gateOK w.hub (gidx v) = true) : Inv L (emit w v) := by
  have hcnt : (emit w v).cnt = w.cnt + 1 := cnt_emit w v
  have hpos : (emit w v).pos = w.pos := rfl
  have hgl : w.hs.getD w.pos hubNone = w.hub := by
    rw [show w.pos = w.hs.length - 1 from rfl]; exact hi.hs_last
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- prod_le
    intro i
    rw [hcnt]
    cases i with
    | zero => rw [prod_emit_zero]
    | succ i =>
        rw [prod_emit_succ]
        have := hi.prod_le (i + 1)
        omega
  · -- prod_anti
    intro i
    cases i with
    | zero =>
        have h1 : w.prod 1 ≤ w.cnt := hi.prod_le 1
        have h2 : (emit w v).prod 0 = w.cnt + 1 := prod_emit_zero w v
        have h3 : (emit w v).prod (0 + 1) = w.prod (0 + 1) := prod_emit_succ w v 0
        rw [h2, h3]
        show w.prod 1 ≤ w.cnt + 1
        omega
    | succ i =>
        rw [prod_emit_succ, prod_emit_succ]
        exact hi.prod_anti (i + 1)
  · -- tr_val
    intro i
    cases i with
    | zero =>
        have h2 : (emit w v).prod 0 = w.cnt + 1 := prod_emit_zero w v
        have h3 : (emit w v).evAt (w.cnt + 1) = v := evAt_emit_self w v
        rw [emit_tr, setAt_same, h2, h3]
        simp
    | succ i =>
        have h2 : (emit w v).prod (i + 1) = w.prod (i + 1) := prod_emit_succ w v i
        rw [emit_tr, setAt_of_ne (i := 0) (j := i + 1) (by omega) v, h2]
        by_cases h0 : w.prod (i + 1) = 0
        · rw [if_pos h0, hi.tr_val (i + 1), if_pos h0]
        · have hv : 0 < w.prod (i + 1) := Nat.pos_of_ne_zero h0
          rw [if_neg h0, evAt_emit_other w v hv (hi.prod_le (i + 1)), hi.tr_val (i + 1),
            if_neg h0]
  · -- evp_le_pos
    intro i hi0 hle
    rw [hcnt] at hle
    rw [hpos]
    by_cases hb : w.cnt + 1 ≤ i
    · rw [emit_evp_le w v hb]
    · rw [emit_evp_gt w v hb]
      exact hi.evp_le_pos i hi0 (by omega)
  · -- evp_mono
    intro i hi0 hlt
    rw [hcnt] at hlt
    by_cases hbig : w.cnt + 1 ≤ i + 1
    · rw [emit_evp_le w v hbig]
      by_cases hib : w.cnt + 1 ≤ i
      · rw [emit_evp_le w v hib]
      · rw [emit_evp_gt w v hib]
        exact hi.evp_le_pos i hi0 (by omega)
    · have hib : ¬ (w.cnt + 1 ≤ i) := by omega
      rw [emit_evp_gt w v hbig, emit_evp_gt w v hib]
      exact hi.evp_mono i hi0 (by omega)
  · -- evp_future
    intro j hj
    rw [hcnt] at hj
    rw [hpos]
    exact emit_evp_le w v (by omega)
  · -- evg_ok
    intro i hi0 hle
    rw [hcnt] at hle
    by_cases heq : i = w.cnt + 1
    · rw [heq, emit_evg_eq]; exact hg
    · rw [emit_evg_ne w v heq]
      exact hi.evg_ok i hi0 (by omega)
  · -- evg_gate
    intro i hi0 hle
    rw [hcnt] at hle
    by_cases heq : i = w.cnt + 1
    · subst heq
      simp only [emit_evg_eq, emit_hs, emit_evp_le w v (le_refl _), evAt_emit_self, hgl, hg]
    · rw [emit_evg_ne w v heq, emit_evp_gt w v (by omega),
        evAt_emit_other w v hi0 (by omega)]
      exact hi.evg_gate i hi0 (by omega)
  · exact hi.hs_last
  · exact hi.hs_ne

theorem setN_anti {P : ℕ → ℕ} {j : ℕ} (hj : 0 < j) (hanti : ∀ i, P (i + 1) ≤ P i) :
    ∀ i, setN P j (P (j - 1)) (i + 1) ≤ setN P j (P (j - 1)) i := by
  intro i
  by_cases h1 : i + 1 = j
  · rw [h1, setN_same]
    have hi : i = j - 1 := by omega
    rw [hi, setN_of_ne (i := j) (j := j - 1) (by omega)]
  · rw [setN_of_ne (i := j) (j := i + 1) h1]
    by_cases h2 : i = j
    · rw [h2, setN_same]
      exact le_trans (hanti j)
        (by rw [show j = (j - 1) + 1 from by omega]; exact hanti (j - 1))
    · rw [setN_of_ne (i := j) (j := i) h2]
      exact hanti i

theorem inv_shift {w : St L} {j : ℕ} {v : Bool} (hj : 0 < j) (hi : Inv L w)
    (hjv : w.tr (j - 1) = v) : Inv L (shift w j v) := by
  have hcnt : (shift w j v).cnt = w.cnt := rfl
  have hpos : (shift w j v).pos = w.pos := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- prod_le
    intro i
    rw [shift_prod]
    by_cases h : i = j
    · rw [h, setN_same]; exact hi.prod_le (j - 1)
    · rw [setN_of_ne (i := j) (j := i) h]; exact hi.prod_le i
  · -- prod_anti
    intro i
    exact setN_anti hj hi.prod_anti i
  · -- tr_val
    intro i
    rw [shift_tr, shift_prod]
    by_cases hi0 : i = j
    · rw [hi0, setAt_same, setN_same, ← hjv]
      exact hi.tr_val (j - 1)
    · rw [setAt_of_ne (i := j) (j := i) hi0 v, setN_of_ne (i := j) (j := i) hi0]
      exact hi.tr_val i
  · intro i hi0 hle; rw [hcnt] at hle; rw [hpos]; exact hi.evp_le_pos i hi0 hle
  · intro i hi0 hlt; rw [hcnt] at hlt; exact hi.evp_mono i hi0 hlt
  · intro j' hj'; rw [hcnt] at hj'; rw [hpos]; exact hi.evp_future j' hj'
  · intro i hi0 hle; rw [hcnt] at hle; exact hi.evg_ok i hi0 hle
  · intro i hi0 hle
    rw [hcnt] at hle
    exact hi.evg_gate i hi0 hle
  · exact hi.hs_last
  · exact hi.hs_ne

theorem inv_hmove {w : St L} (h : Hub) (hi : Inv L w) : Inv L (hmove w h) := by
  have hcnt : (hmove w h).cnt = w.cnt := rfl
  have hpos : (hmove w h).pos = w.hs.length := pos_hmove w h
  have hposold : w.pos = w.hs.length - 1 := rfl
  have hlen : 0 < w.hs.length := by
    have h : w.hs.length ≠ 0 := fun h0 => hi.hs_ne (List.eq_nil_of_length_eq_zero h0)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact hi.prod_le i
  · intro i; exact hi.prod_anti i
  · intro i; exact hi.tr_val i
  · -- evp_le_pos
    intro i hi0 hle
    rw [hcnt] at hle
    rw [hpos]
    by_cases hb : w.cnt + 1 ≤ i
    · rw [hmove_evp_le w h hb]
    · rw [hmove_evp_gt w h hb]
      exact le_trans (hi.evp_le_pos i hi0 hle) (by omega)
  · -- evp_mono
    intro i hi0 hlt
    rw [hcnt] at hlt
    by_cases hb : w.cnt + 1 ≤ i
    · rw [hmove_evp_le w h hb, hmove_evp_le w h (by omega)]
    · have hb' : ¬ (w.cnt + 1 ≤ i + 1) := by omega
      rw [hmove_evp_gt w h hb, hmove_evp_gt w h hb']
      exact hi.evp_mono i hi0 hlt
  · -- evp_future
    intro j hj
    rw [hcnt] at hj
    rw [hpos]
    exact hmove_evp_le w h hj
  · -- evg_ok
    intro i hi0 hle
    rw [hcnt] at hle
    exact hi.evg_ok i hi0 hle
  · -- evg_gate
    intro i hi0 hle
    rw [hcnt] at hle
    have hlt : w.evp i < w.hs.length := by
      have h1 := hi.evp_le_pos i hi0 hle
      omega
    have hevp : (hmove w h).evp i = w.evp i := hmove_evp_gt w h (by omega)
    have hev : (hmove w h).evAt i = w.evAt i := rfl
    have hhs : (hmove w h).hs = w.hs ++ [h] := rfl
    rw [hevp, hev, hhs, getD_append_mono w.hs [h] hubNone (w.evp i) hlt]
    exact hi.evg_gate i hi0 hle
  · -- hs_last
    show (w.hs ++ [h]).getD ((w.hs ++ [h]).length - 1) hubNone = h
    exact hs_last_append w.hs h
  · show w.hs ++ [h] ≠ []
    simp


/-! ## 3. Step and run invariants -/

theorem valid_mem {hL : 0 < L} {s : State (V L)} {π : List (Action (V L))}
    (h : (engTask L hL).Valid s π) : ∀ a ∈ π, a ∈ (engTask L hL).acts := by
  induction π generalizing s with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | cons b l ih =>
      obtain ⟨hb, hpre, htl⟩ := h
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact hb
      · exact ih htl a ha'

theorem inv_step (hL : 0 < L) {w : St L} {a : Action (V L)}
    (ha : a ∈ (engTask L hL).acts) (hpre : (toSt2 (L := L) (w.hub, w.tr)).Sat a.pre)
    (hi : Inv L w) : Inv L (fstep w a) := by
  rcases M1Class.classify hL ha with ⟨p, hp, rfl⟩ | rfl | rfl | ⟨i, b, hb, rfl⟩
  · rw [fstep_hub (hubOf_hAct p)]
    exact inv_hmove _ hi
  · have hstep : fstep w (emitP hL) = emit w true := by
      simp [fstep, emitP, htAct, hb, tb, hubOf]
    rw [hstep]
    refine inv_emit hi ?_
    have h0 : w.hub 0 = true := hpre
    show gateOK w.hub (gidx true) = true
    simp [gidx, gateOK, h0]
  · have hstep : fstep w (emitM hL) = emit w false := by
      simp [fstep, emitM, htAct, hb, tb, hubOf]
    rw [hstep]
    refine inv_emit hi ?_
    have h3 : w.hub 3 = false := hpre
    show gateOK w.hub (gidx false) = true
    simp [gidx, gateOK, h3]
  · rw [fstep_shift (hubOf_tAct i b ⟨i.val + 1, hb⟩ b) rfl (by simp)]
    refine inv_shift (j := i.val + 1) (by omega) hi ?_
    show w.tr (i.val + 1 - 1) = b
    rw [show i.val + 1 - 1 = i.val from by omega]
    exact hpre

theorem inv_frun (hL : 0 < L) (π : List (Action (V L))) (w : St L) (hi : Inv L w)
    (hval : (engTask L hL).Valid (toSt2 (L := L) (w.hub, w.tr)) π) : Inv L (frun w π) := by
  induction π generalizing w with
  | nil => exact hi
  | cons a l ih =>
      obtain ⟨ha, hpre, htl⟩ := hval
      have hs := inv_step hL ha hpre hi
      have hsem := fstep_sem hL ha hpre
      rw [show frun w (a :: l) = frun (fstep w a) l from rfl]
      exact ih (fstep w a) hs (by rwa [hsem] at htl)

/-- A valid run's hub word is legal. -/
theorem hOk_of_valid (hL : 0 < L) (π : List (Action (V L))) (w : St L)
    (hval : (engTask L hL).Valid (toSt2 (L := L) (w.hub, w.tr)) π) :
    HOk w.hub (hubWord π) := by
  induction π generalizing w with
  | nil => trivial
  | cons a l ih =>
      obtain ⟨ha, hpre, htl⟩ := hval
      have hsem := fstep_sem hL ha hpre
      have htl' : (engTask L hL).Valid (toSt2 (L := L) ((fstep w a).hub, (fstep w a).tr)) l := by
        rwa [hsem] at htl
      cases hh : hubOf a with
      | some p =>
          have hae : a = hAct p := eq_hAct_of_hubOf hh
          rw [hubWord_cons_some hh]
          have hpv : w.hub p.pi = p.pv := by
            rw [hae] at hpre
            exact hpre
          refine ⟨hpv, ?_⟩
          have hhub : (fstep w a).hub = hstep w.hub p := by rw [fstep_hub hh]; rfl
          rw [← hhub]
          exact ih (fstep w a) htl'
      | none =>
          rw [hubWord_cons_none hh]
          have hhub : (fstep w a).hub = w.hub := fstep_hub_none hh
          rw [← hhub]
          exact ih (fstep w a) htl'

theorem hmem_hubWord (hL : 0 < L) (π : List (Action (V L)))
    (hmem : ∀ a ∈ π, a ∈ (engTask L hL).acts) :
    ∀ p ∈ hubWord π, p ∈ hubList := by
  induction π with
  | nil => intro p hp; rw [hubWord_nil] at hp; exact absurd hp List.not_mem_nil
  | cons a l ih =>
      have ha := hmem a (by simp)
      have hmem' : ∀ b ∈ l, b ∈ (engTask L hL).acts := fun b hb => hmem b (by simp [hb])
      intro p hp
      cases hh : hubOf a with
      | some p0 =>
          rw [hubWord_cons_some hh] at hp
          rcases List.mem_cons.1 hp with hpq | hp'
          · rcases M1Class.classify hL ha with ⟨r, hr, har⟩ | h1 | h1 | ⟨i, b, hb, h1⟩
            · have hqr : r = p0 := by
                rw [har, hubOf_hAct] at hh
                exact Option.some.inj hh
              rw [hpq, ← hqr]
              exact hr
            · rw [h1, hubOf_emitP hL] at hh; exact absurd hh (by simp)
            · rw [h1, hubOf_emitM hL] at hh; exact absurd hh (by simp)
            · rw [h1, hubOf_tAct] at hh; exact absurd hh (by simp)
          · exact ih hmem' p hp'
      | none =>
          rw [hubWord_cons_none hh] at hp
          exact ih hmem' p hp

/-- The final phase index of a hub-word fold is `0` or `1`. -/
theorem phGo_snd_le (h : Hub) : ∀ (l : List HA) (m s : ℕ), s ≤ 1 → (phGo h l m s).2 ≤ 1
  | [], m, s, hs => advM_s_le h m s hs
  | a :: l, m, s, hs => phGo_snd_le (hstep h a) l _ _ (advM_s_le h m s hs)

/-! ## 4. Parity of the target pattern -/

theorem mod2_succ_eq (b : ℕ) : ((b + 1) % 2 == 1) = ((b % 2) == 0) := by
  have hb : b % 2 < 2 := Nat.mod_lt _ (by omega)
  rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h | h
  · have h' : (b + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (b + 1) % 2 = 0 := by omega
    simp [h, h']

theorem mod2_succ_eq' (b : ℕ) : ((b + 1) % 2 == 1) = !((b % 2) == 1) := by
  have hb : b % 2 < 2 := Nat.mod_lt _ (by omega)
  rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h | h
  · have h' : (b + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (b + 1) % 2 = 0 := by omega
    simp [h, h']

theorem patB_gate {m i : ℕ} (h : i < m) : patB m i = (((m - i - 1) % 2) == 0) := by
  unfold patB
  have h1 : m - i = (m - i - 1) + 1 := by omega
  rw [h1]
  exact mod2_succ_eq (m - i - 1)

theorem patB_last {m : ℕ} (h : 0 < m) : patB m (m - 1) = true := by
  rw [patB_gate (by omega : m - 1 < m)]
  have h1 : m - (m - 1) - 1 = 0 := by omega
  rw [h1]
  rfl

theorem patB_ne {m i : ℕ} (h : i + 1 < m) : patB m i = !(patB m (i + 1)) := by
  unfold patB
  have h1 : m - i = m - (i + 1) + 1 := by omega
  rw [h1]
  exact mod2_succ_eq' (m - (i + 1))

/-- The gate index of the `k`-th requirement is `k mod 2`. -/
theorem patB_parity {m k : ℕ} (hk : k < m) : gidx (patB m (m - 1 - k)) = k % 2 := by
  rw [patB_gate (by omega : m - 1 - k < m)]
  have h : m - (m - 1 - k) - 1 = k := by omega
  rw [h]
  unfold gidx
  by_cases h2 : k % 2 = 0
  · rw [show ((k % 2 == 0)) = true from by simp [h2]]
    simp [h2]
  · rw [show ((k % 2 == 0)) = false from by simp [h2]]
    have h1 : k % 2 = 1 := by omega
    simp [h1]

/-! ## 5. Monotonicity helpers on the provenance -/

theorem prod_mono {w : St L} (hi : Inv L w) (i : ℕ) : ∀ j, i ≤ j → w.prod j ≤ w.prod i := by
  intro j
  induction j with
  | zero =>
      intro h
      have h0 : i = 0 := by omega
      rw [h0]
  | succ j ih =>
      intro h
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · rw [← heq]
      · exact le_trans (hi.prod_anti j) (ih (by omega))

/-- The emission index of the writer of track cell `L-1-k` (the `k`-th requirement). -/
def slot {L : ℕ} (w : St L) (k : Fin L) : ℕ := w.prod (L - 1 - k.val)

/-- The hub-word position at which the `k`-th requirement is emitted. -/
def sched {L : ℕ} (w : St L) (k : Fin L) : ℕ := w.evp (w.slot k)

theorem slot_eq {L : ℕ} (w : St L) (k : Fin L) : w.slot k = w.prod (L - 1 - k.val) := rfl
theorem sched_eq {L : ℕ} (w : St L) (k : Fin L) : w.sched k = w.evp (w.slot k) := rfl

theorem evp_le_of_le {w : St L} (hi : Inv L w) (i : ℕ) (hi0 : 0 < i) :
    ∀ j, i ≤ j → j ≤ w.cnt → w.evp i ≤ w.evp j := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
      intro hij hj
      rcases Nat.eq_or_lt_of_le hij with heq | hlt
      · rw [← heq]
      · have h1 : w.evp j ≤ w.evp (j + 1) := hi.evp_mono j (by omega) (by omega)
        exact le_trans (ih (by omega) (by omega)) h1


end St

/-! ## 6. The gate-realisation lemma and the profile bound -/

/-- Write count of a variable, in the shape of `M2Delta.wcnt`. -/
def wcntE (π : List (Action (V L))) (v : V L) : ℕ := (π.filter (fun a => a.eff.var = v)).length

theorem wcntE_cons (a : Action (V L)) (l : List (Action (V L))) (v : V L) :
    wcntE (a :: l) v = (if a.eff.var = v then 1 else 0) + wcntE l v := by
  simp [wcntE, List.filter_cons]
  split <;> simp <;> omega

theorem hcost_hubWord (hL : 0 < L) (π : List (Action (V L)))
    (hmem : ∀ a ∈ π, a ∈ (engTask L hL).acts) :
    hcost (hubWord π) = wcntE π (Sum.inl (4 : Fin 5)) := by
  induction π with
  | nil => rfl
  | cons a l ih =>
      have ha := hmem a (by simp)
      have hmem' : ∀ b ∈ l, b ∈ (engTask L hL).acts := fun b hb => hmem b (by simp [hb])
      have hih := ih hmem'
      cases hh : hubOf a with
      | some p =>
          have hae : a = hAct p := eq_hAct_of_hubOf hh
          rw [hubWord_cons_some hh]
          rw [show hcost (p :: hubWord l) = wt p + hcost (hubWord l) from rfl, hih, wcntE_cons,
            hae]
          simp [wt, hAct, hb]
      | none =>
          have hne : a.eff.var ≠ Sum.inl (4 : Fin 5) := by
            rcases M1Class.classify hL ha with ⟨r, hr, har⟩ | h1 | h1 | ⟨i', b, hb, h1⟩
            · rw [har, hubOf_hAct] at hh
              exact absurd hh (by simp)
            · rw [h1, emitP]; simp [htAct, tb]
            · rw [h1, emitM]; simp [htAct, tb]
            · rw [h1, tAct]; simp [tb]
          rw [hubWord_cons_none hh, hih, wcntE_cons]
          simp [hne]

theorem hseq_cons_tail (h : Hub) (l : List HA) : h :: (hseq h l).tail = hseq h l := by
  cases l with
  | nil => rfl
  | cons a t => rfl

/-- **THE GATE-REALISATION LEMMA.**  For every solving plan of the engine task, the greedy
emitter phase of its hub word clears all `L` requirements. -/
theorem eng_phGo_clears (hL : 0 < L) (π : List (Action (V L)))
    (hπ : (engTask L hL).Solves π) : (phGo hubNone (hubWord π) L 0).1 = 0 := by
  obtain ⟨hval, hgoal⟩ := hπ
  have hinit : (engTask L hL).init = toSt2 (L := L) (hubNone, fun _ => false) := by
    funext v; cases v <;> rfl
  have hval' : (engTask L hL).Valid (toSt2 (L := L) (hubNone, fun _ => false)) π := by
    rwa [hinit] at hval
  have hsem : run (toSt2 (L := L) (hubNone, fun _ => false)) π
      = toSt2 (L := L) ((St.go π).hub, (St.go π).tr) :=
    St.frun_sem hL π (St.init L) hval'
  have hi : St.Inv L (St.go π) := St.inv_frun hL π (St.init L) (St.inv_init L) hval'
  -- the final hub state and track
  have hhub : (St.go π).hub = hubAll := by
    funext i
    have hg : (hb i true : Lit (V L)) ∈ (engTask L hL).goal := by
      simp only [engTask, Finset.mem_union, hubGoal]
      exact Or.inl (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
    have h1 := hgoal (hb i true) hg
    rw [hinit, hsem] at h1
    exact h1
  have htrack : ∀ i : Fin L, (St.go π).tr i.val = patB L i.val := by
    intro i
    have hg : (tb i (patB L i.val) : Lit (V L)) ∈ (engTask L hL).goal := by
      simp only [engTask, Finset.mem_union, trackGoal]
      exact Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
    have h1 := hgoal (tb i (patB L i.val)) hg
    rw [hinit, hsem] at h1
    exact h1
  -- the visited-hub-state list is the hub-state sequence of the hub word
  have hhs : (St.go π).hs = hseq hubNone (hubWord π) := by
    show (St.frun (St.init L) π).hs = hseq hubNone (hubWord π)
    have h1 := St.hs_frun π (St.init L)
    rw [show (St.init L).hub = hubNone from rfl] at h1
    rw [h1, show (St.init L).hs = [hubNone] from rfl]
    exact hseq_cons_tail hubNone (hubWord π)
  -- provenance facts on the requirement slots
  have hprodpos0 : 0 < (St.go π).prod (L - 1) := by
    rcases Nat.eq_zero_or_pos ((St.go π).prod (L - 1)) with h | h
    · exfalso
      have h1 := htrack ⟨L - 1, by omega⟩
      rw [hi.tr_val (L - 1), h] at h1
      rw [St.patB_last hL] at h1
      exact Bool.noConfusion h1
    · exact h
  have hslotpos : ∀ k : Fin L, 0 < (St.go π).slot k := by
    intro k
    have h1 : (St.go π).prod (L - 1) ≤ (St.go π).prod (L - 1 - k.val) :=
      St.prod_mono hi (L - 1 - k.val) (L - 1) (by omega)
    exact Nat.lt_of_lt_of_le hprodpos0 h1
  have hslotcnt : ∀ k : Fin L, (St.go π).slot k ≤ (St.go π).cnt := by
    intro k
    exact hi.prod_le _
  have hslotmono : ∀ k k' : Fin L, k ≤ k' → (St.go π).slot k ≤ (St.go π).slot k' := by
    intro k k' hkk
    exact St.prod_mono hi _ _ (by omega)
  have hschedmono : ∀ k k' : Fin L, k ≤ k' → (St.go π).sched k ≤ (St.go π).sched k' := by
    intro k k' hkk
    exact St.evp_le_of_le hi ((St.go π).slot k) (hslotpos k) _ (hslotmono k k' hkk)
      (hslotcnt k')
  -- the emitted value of each requirement
  have hval_k : ∀ k : Fin L, (St.go π).evAt ((St.go π).slot k) = patB L (L - 1 - k.val) := by
    intro k
    show (St.go π).evAt ((St.go π).prod (L - 1 - k.val)) = patB L (L - 1 - k.val)
    have hne : (St.go π).prod (L - 1 - k.val) ≠ 0 := by
      have := hslotpos k
      rw [St.slot_eq] at this
      omega
    have h1 := hi.tr_val (L - 1 - k.val)
    rw [if_neg hne] at h1
    rw [← h1]
    exact htrack ⟨L - 1 - k.val, by omega⟩
  -- the gate offered at each requirement position
  have hgate : ∀ k : Fin L,
      gateOK ((St.go π).hs.getD ((St.go π).sched k) hubNone) (k.val % 2) = true := by
    intro k
    rw [St.sched_eq]
    have h1 := hi.evg_gate ((St.go π).slot k) (hslotpos k) (hslotcnt k)
    have h2 := hi.evg_ok ((St.go π).slot k) (hslotpos k) (hslotcnt k)
    have h3 : gateOK ((St.go π).hs.getD ((St.go π).evp ((St.go π).slot k)) hubNone)
        (gidx ((St.go π).evAt ((St.go π).slot k))) = true := by
      rw [← h1, h2]
    rw [hval_k k, St.patB_parity k.isLt] at h3
    exact h3
  -- convert to the hub-state list
  set H := hseq hubNone (hubWord π) with hHdef
  have hpos : ∀ k : Fin L, (St.go π).sched k < H.length := by
    intro k
    rw [St.sched_eq]
    have hlen : 0 < (St.go π).hs.length := by
      have h : (St.go π).hs.length ≠ 0 := fun h0 => hi.hs_ne (List.eq_nil_of_length_eq_zero h0)
      omega
    have h1 : (St.go π).evp ((St.go π).slot k) ≤ (St.go π).pos :=
      hi.evp_le_pos _ (hslotpos k) (hslotcnt k)
    have h2 : (St.go π).pos = (St.go π).hs.length - 1 := rfl
    have h3 : (St.go π).hs.length = H.length := by rw [hhs]
    omega
  have hgateH : ∀ k : Fin L, gateOK (H[(St.go π).sched k]'(hpos k)) (k.val % 2) = true := by
    intro k
    have h2 : H.getD ((St.go π).sched k) hubNone = H[(St.go π).sched k]'(hpos k) :=
      List.getD_eq_getElem H hubNone (hpos k)
    have h3 : H.getD ((St.go π).sched k) hubNone
        = (St.go π).hs.getD ((St.go π).sched k) hubNone := by rw [hhs]
    rw [← h2, h3]
    exact hgate k
  have hclears := gfold_clears H L (fun k => (St.go π).sched k) hpos hschedmono hgateH hL
  rw [phGo_eq_gfold hubNone (hubWord π) L 0]
  exact hclears

/-- **THE ENGINE PROFILE LAW, LOWER SIDE, UNCONDITIONAL.**  Every solving plan of `engTask L`
writes hub variable `4` at least `7 + 8*(L/2)` times. -/
theorem eng_writes_ge (hL : 0 < L) (π : List (Action (V L)))
    (hπ : (engTask L hL).Solves π) :
    7 + 8 * (L / 2) ≤ wcntE π (Sum.inl (4 : Fin 5)) := by
  obtain ⟨hval, hgoal⟩ := hπ
  have hinit : (engTask L hL).init = toSt2 (L := L) (hubNone, fun _ => false) := by
    funext v; cases v <;> rfl
  have hval' : (engTask L hL).Valid (toSt2 (L := L) (hubNone, fun _ => false)) π := by
    rwa [hinit] at hval
  have hmem : ∀ a ∈ π, a ∈ (engTask L hL).acts := St.valid_mem hval'
  have hhubword : hrun hubNone (hubWord π) = hubAll := by
    have h := St.hub_frun π (St.init L)
    rw [show (St.init L).hub = hubNone from rfl] at h
    have h2 : (St.go π).hub = hubAll := by
      funext i
      have hg : (hb i true : Lit (V L)) ∈ (engTask L hL).goal := by
        simp only [engTask, Finset.mem_union, hubGoal]
        exact Or.inl (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
      have h1 := hgoal (hb i true) hg
      rw [hinit] at h1
      have hsem : run (toSt2 (L := L) (hubNone, fun _ => false)) π
          = toSt2 (L := L) ((St.go π).hub, (St.go π).tr) :=
        St.frun_sem hL π (St.init L) hval'
      rw [hsem] at h1
      exact h1
    have h3 : ((St.init L).frun π).hub = hubAll := h2
    rw [h3] at h
    exact h.symm
  have hok : HOk hubNone (hubWord π) := St.hOk_of_valid hL π (St.init L) hval'
  have hphase : (phGo hubNone (hubWord π) L 0).2 ≤ 1 :=
    St.phGo_snd_le hubNone (hubWord π) L 0 (by omega)
  have hclears := eng_phGo_clears hL π ⟨hval, hgoal⟩
  have h1 := M1Hub.hub_lower (hubWord π) (St.hmem_hubWord hL π hmem) hok hhubword L hphase hclears
  calc 7 + 8 * (L / 2) ≤ hcost (hubWord π) := h1
    _ = wcntE π (Sum.inl (4 : Fin 5)) := hcost_hubWord hL π hmem


/-! ## 7. Sharpness: the canonical plan attains the bound -/

/-- `M1Plan.costA` is the write count of hub cell `4`. -/
theorem costA_eq_wcntE (π : List (Action (V L))) :
    M1Plan.costA π = wcntE π (Sum.inl (4 : Fin 5)) := by
  induction π with
  | nil => rfl
  | cons a l ih =>
      show M1Plan.wtA a + M1Plan.costA l = wcntE (a :: l) (Sum.inl (4 : Fin 5))
      rw [ih, wcntE_cons]
      rfl

/-- The bound is attained by the canonical plan: the law is an equality there, so the lower
bound is sharp for every `L`. -/
theorem eng_writes_eq_plan (hL : 0 < L) :
    wcntE (plan hL) (Sum.inl (4 : Fin 5)) = 7 + 8 * (L / 2) := by
  rw [← costA_eq_wcntE, M1Plan.plan_cost hL]

/-- The lower bound instantiated at the canonical solving plan (a non-vacuity check: the
hypothesis `Solves` is inhabited). -/
theorem eng_writes_ge_plan (hL : 0 < L) :
    7 + 8 * (L / 2) ≤ wcntE (plan hL) (Sum.inl (4 : Fin 5)) :=
  eng_writes_ge hL (plan hL) (engine_solves hL)

/-! ## 8. Statement check -/

#check @Strips11.M8Gate.eng_phGo_clears
#check @Strips11.M8Gate.eng_writes_ge
#check @Strips11.M8Gate.eng_writes_eq_plan

#print axioms Strips11.M8Gate.costA_eq_wcntE
#print axioms Strips11.M8Gate.eng_writes_eq_plan
#print axioms Strips11.M8Gate.eng_writes_ge_plan


/-! ## 9. Concrete computed instances (computation, not proof: kernel evaluation) -/

theorem wcntE_plan_one : wcntE (plan (L := 1) (by omega)) (Sum.inl (4 : Fin 5)) = 7 := by decide
theorem wcntE_plan_two : wcntE (plan (L := 2) (by omega)) (Sum.inl (4 : Fin 5)) = 15 := by decide
theorem wcntE_plan_three : wcntE (plan (L := 3) (by omega)) (Sum.inl (4 : Fin 5)) = 15 := by decide
theorem wcntE_plan_four : wcntE (plan (L := 4) (by omega)) (Sum.inl (4 : Fin 5)) = 23 := by decide

#print axioms Strips11.M8Gate.wcntE_plan_one
#print axioms Strips11.M8Gate.wcntE_plan_four

/-! ## Audit lines (in-file) -/

#print axioms Strips11.M8Gate.St.inv_init
#print axioms Strips11.M8Gate.St.inv_emit
#print axioms Strips11.M8Gate.St.inv_shift
#print axioms Strips11.M8Gate.St.inv_hmove
#print axioms Strips11.M8Gate.St.inv_frun
#print axioms Strips11.M8Gate.eng_phGo_clears
#print axioms Strips11.M8Gate.eng_writes_ge

end M8Gate
end Strips11
