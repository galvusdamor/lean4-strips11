/-
THE PARITY LEMMA FOR WINDOWS.

For a plan `π` and a window `a < b < d` of consecutive writes of a variable `x`, call two steps
*dependent* (`Dep i j`, `i < j`) if they share a variable that at least one of them writes.  `Below a`
is the set of steps reaching `a` backwards by dependency chains, `Above d` the set reached from `d`
forwards, and `C` the steps in neither (`InC`).  Then `b ∈ C`, and:

* `delete_valid` -- if every variable `y ≠ x` is written an EVEN number of times by `C`, and `π` has no
  idle step (true of every shortest plan), then deleting `C` from `π` gives a plan that still solves
  the task.  (Steps below `a` see the same state; a kept step above `d` sees the same value of `y`
  because all `C`-writes of `y` precede it and there are evenly many of them, so the alternating
  values cancel; the only `C`-write of `x` is `b`, and `d` rewrites `x` before any reader of `x` above.)
* `window_parity` -- hence in a shortest plan of a `NoSelf` task, for every window of `x` some variable
  `y ≠ x` is written an ODD number of times by `C`.

No extra hypotheses beyond `NoSelf` and `π.length = minLen T` (no-idleness is derived from shortness
by `Bounds.shortest_plan_no_noop`).
-/
import Strips11.PairAlt
import Strips11.Bounds
import Strips11.M2Delta

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Justify
open Strips11.PairAlt

namespace WindowParity

variable {n : ℕ}

/-! ### Dependency, `Below`, `Above`, `C` -/

/-- Steps `i < j` are dependent if they share a variable that at least one of them writes. -/
def Dep (π : List (Action (Fin n))) (i j : Fin π.length) : Prop :=
  i < j ∧ (wvar π i = wvar π j ∨ wvar π i = rvar π j ∨ rvar π i = wvar π j)

/-- Steps reaching `a` backwards along dependency chains. -/
inductive Below (π : List (Action (Fin n))) (a : Fin π.length) : Fin π.length → Prop
  | refl : Below π a a
  | dep {i j : Fin π.length} : Dep π i j → Below π a j → Below π a i

/-- Steps reached from `d` forwards along dependency chains. -/
inductive Above (π : List (Action (Fin n))) (d : Fin π.length) : Fin π.length → Prop
  | refl : Above π d d
  | dep {i j : Fin π.length} : Above π d i → Dep π i j → Above π d j

theorem Below.le {π : List (Action (Fin n))} {a i : Fin π.length} (h : Below π a i) : i ≤ a := by
  induction h with
  | refl => exact le_rfl
  | dep hd _ ih => exact hd.1.le.trans ih

theorem Above.ge {π : List (Action (Fin n))} {d i : Fin π.length} (h : Above π d i) : d ≤ i := by
  induction h with
  | refl => exact le_rfl
  | dep _ hd ih => exact ih.trans hd.1.le

/-- The steps that are neither below `a` nor above `d`. -/
def InC (π : List (Action (Fin n))) (a d i : Fin π.length) : Prop :=
  ¬ Below π a i ∧ ¬ Above π d i

/-- A window of `x`: consecutive writes `a < b < d`. -/
structure Win (π : List (Action (Fin n))) (x : Fin n) (a b d : Fin π.length) : Prop where
  ha : wvar π a = x
  hb : wvar π b = x
  hd : wvar π d = x
  hab : a < b
  hbd : b < d
  h1 : ∀ k : Fin π.length, a < k → k < b → wvar π k ≠ x
  h2 : ∀ k : Fin π.length, b < k → k < d → wvar π k ≠ x

variable {π : List (Action (Fin n))} {x : Fin n} {a b d : Fin π.length}

theorem inC_b (W : Win π x a b d) : InC π a d b :=
  ⟨fun h => absurd (h.le) (not_le.mpr W.hab), fun h => absurd (h.ge) (not_le.mpr W.hbd)⟩

theorem not_inC_d : ¬ InC π a d d := fun h => h.2 Above.refl

/-- The only step of `C` writing `x` is `b`. -/
theorem inC_write_x (W : Win π x a b d) {w : Fin π.length} (hw : wvar π w = x)
    (hc : InC π a d w) : w = b := by
  by_contra hne
  rcases lt_trichotomy w a with h | h | h
  · exact hc.1 (Below.dep ⟨h, Or.inl (hw.trans W.ha.symm)⟩ Below.refl)
  · subst h; exact hc.1 Below.refl
  · rcases lt_trichotomy w b with h' | h' | h'
    · exact W.h1 w h h' hw
    · exact hne h'
    · rcases lt_trichotomy w d with h'' | h'' | h''
      · exact W.h2 w h' h'' hw
      · subst h''; exact hc.2 Above.refl
      · exact hc.2 (Above.dep Above.refl ⟨h'', Or.inl (W.hd.trans hw.symm)⟩)

/-! ### Counting `C`-writes -/

/-- Number of steps of `C` before index `k` that write `y`. -/
noncomputable def cnt (π : List (Action (Fin n))) (a d : Fin π.length) (y : Fin n) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin π.length => w.1 < k ∧ InC π a d w ∧ wvar π w = y)).card

theorem cnt_zero (y : Fin n) : cnt π a d y 0 = 0 := by simp [cnt]

theorem cnt_succ_of_not (i : Fin π.length) (y : Fin n) (h : ¬ (InC π a d i ∧ wvar π i = y)) :
    cnt π a d y (i.1 + 1) = cnt π a d y i.1 := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro w _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h3 | h3
    · exact h3
    · obtain rfl : w = i := Fin.ext h3
      exact absurd h2 h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

theorem cnt_succ_of_yes (i : Fin π.length) (y : Fin n) (h : InC π a d i ∧ wvar π i = y) :
    cnt π a d y (i.1 + 1) = cnt π a d y i.1 + 1 := by
  unfold cnt
  have : (Finset.univ.filter (fun w : Fin π.length => w.1 < i.1 + 1 ∧ InC π a d w ∧ wvar π w = y)) =
      insert i (Finset.univ.filter (fun w : Fin π.length => w.1 < i.1 ∧ InC π a d w ∧ wvar π w = y)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hw : w = i
      · exact Or.inl hw
      · right
        have : w.1 ≠ i.1 := fun e => hw (Fin.ext e)
        exact ⟨by omega, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h2⟩
  rw [this, Finset.card_insert_of_notMem]
  simp

/-- Evenness hypothesis, in terms of `cnt`: every other variable is written evenly often by `C`. -/
def EvenC (π : List (Action (Fin n))) (a d : Fin π.length) (x : Fin n) : Prop :=
  ∀ y, y ≠ x → Even (cnt π a d y π.length)

/-- A kept step sees an even number of earlier `C`-writes of every variable it reads or writes. -/
theorem cnt_even_of_kept (hev : EvenC π a d x) (i : Fin π.length) (hk : ¬ InC π a d i) (y : Fin n)
    (hy : y ≠ x) (hyi : wvar π i = y ∨ rvar π i = y) : Even (cnt π a d y i.1) := by
  by_cases hb : Below π a i
  · have : cnt π a d y i.1 = 0 := by
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w _ ⟨h1, hc, hw⟩
      apply hc.1
      have hlt : w < i := h1
      refine Below.dep ⟨hlt, ?_⟩ hb
      rcases hyi with h | h
      · exact Or.inl (hw.trans h.symm)
      · exact Or.inr (Or.inl (hw.trans h.symm))
    rw [this]; exact ⟨0, rfl⟩
  · have hAb : Above π d i := by
      by_contra hna; exact hk ⟨hb, hna⟩
    have : cnt π a d y i.1 = cnt π a d y π.length := by
      unfold cnt
      congr 1
      apply Finset.filter_congr
      intro w _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨w.2, h2⟩
      · rintro ⟨_, hc, hw⟩
        refine ⟨?_, hc, hw⟩
        by_contra hnl
        have hle : i ≤ w := by
          have : i.1 ≤ w.1 := by omega
          exact this
        have hne : i ≠ w := fun e => hk (e ▸ hc)
        have hlt : i < w := lt_of_le_of_ne hle hne
        apply hc.2
        refine Above.dep hAb ⟨hlt, ?_⟩
        rcases hyi with h | h
        · exact Or.inl (h.trans hw.symm)
        · exact Or.inr (Or.inr (h.trans hw.symm))
    rw [this]; exact hev y hy

/-! ### The simulation invariant -/

/-- Variable `y` is "flipped" (the simulating state differs from the original) before index `k`. -/
def dev (π : List (Action (Fin n))) (a d b : Fin π.length) (x y : Fin n) (k : ℕ) : Prop :=
  (y = x ∧ b.1 < k ∧ k ≤ d.1) ∨ (y ≠ x ∧ Odd (cnt π a d y k))

theorem not_dev_read (W : Win π x a b d) (hev : EvenC π a d x) (i : Fin π.length)
    (hk : ¬ InC π a d i) (hd : i = d → rvar π i ≠ x) :
    ¬ dev π a d b x (rvar π i) i.1 := by
  rintro (⟨hyx, h1, h2⟩ | ⟨hyx, hodd⟩)
  · by_cases hb : Below π a i
    · have := hb.le
      have h3 : i.1 ≤ a.1 := this
      have : a.1 < b.1 := W.hab
      omega
    · have hAb : Above π d i := by by_contra hna; exact hk ⟨hb, hna⟩
      have h3 : d.1 ≤ i.1 := hAb.ge
      have : i = d := Fin.ext (by omega)
      exact hd this hyx
  · exact (Nat.not_even_iff_odd.mpr hodd) (cnt_even_of_kept hev i hk _ hyx (Or.inr rfl))

theorem not_dev_write (W : Win π x a b d) (hev : EvenC π a d x) (i : Fin π.length)
    (hk : ¬ InC π a d i) : ¬ dev π a d b x (wvar π i) (i.1 + 1) := by
  rintro (⟨hyx, h1, h2⟩ | ⟨hyx, hodd⟩)
  · by_cases hb : Below π a i
    · have h3 : i.1 ≤ a.1 := hb.le
      have : a.1 < b.1 := W.hab
      omega
    · have hAb : Above π d i := by by_contra hna; exact hk ⟨hb, hna⟩
      have h3 : d.1 ≤ i.1 := hAb.ge
      omega
  · rw [cnt_succ_of_not i _ (fun h => hk h.1)] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (cnt_even_of_kept hev i hk _ hyx (Or.inl rfl))

theorem dev_succ_kept (W : Win π x a b d) (i : Fin π.length) (hk : ¬ InC π a d i) (y : Fin n)
    (hy : y ≠ wvar π i) : dev π a d b x y (i.1 + 1) ↔ dev π a d b x y i.1 := by
  by_cases hyx : y = x
  · have h1 : i.1 ≠ b.1 := fun e => hk (by
      have : i = b := Fin.ext e
      rw [this]; exact inC_b W)
    have h2 : i.1 ≠ d.1 := fun e => hy (by
      have : i = d := Fin.ext e
      rw [this, W.hd, hyx])
    simp only [dev, hyx, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor <;> intro h <;> omega
  · simp only [dev, hyx, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [cnt_succ_of_not i _ (fun h => hk h.1)]

theorem dev_succ_del (W : Win π x a b d) (i : Fin π.length) (hk : InC π a d i) (y : Fin n)
    (hy : y ≠ wvar π i) : dev π a d b x y (i.1 + 1) ↔ dev π a d b x y i.1 := by
  by_cases hyx : y = x
  · have h1 : i.1 ≠ b.1 := fun e => hy (by
      have : i = b := Fin.ext e
      rw [this, W.hb, hyx])
    have h2 : i.1 ≠ d.1 := fun e => by
      have : i = d := Fin.ext e
      subst this
      exact not_inC_d hk
    simp only [dev, hyx, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor <;> intro h <;> omega
  · simp only [dev, hyx, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [cnt_succ_of_not i _ (fun h => hy h.2.symm)]

theorem dev_flip_del (W : Win π x a b d) (i : Fin π.length) (hk : InC π a d i) :
    dev π a d b x (wvar π i) (i.1 + 1) ↔ ¬ dev π a d b x (wvar π i) i.1 := by
  by_cases hyx : wvar π i = x
  · have e : i = b := inC_write_x W hyx hk
    have e1 : i.1 = b.1 := by rw [e]
    have : b.1 < d.1 := W.hbd
    simp only [dev, hyx, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · intro h h'; omega
    · intro h; omega
  · simp only [dev, hyx, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [cnt_succ_of_yes i _ ⟨hk, rfl⟩]
    exact Nat.odd_add_one

theorem bool_flip {bY bX v : Bool} {D : Prop} (hne : bX ≠ v) (h : bY = bX ↔ ¬ D) :
    bY = v ↔ D := by
  by_cases hD : D <;> cases bY <;> cases bX <;> cases v <;> simp_all

theorem step_at_eff (s : State (Fin n)) (c : Action (Fin n)) : step s c c.eff.var = c.eff.val :=
  State.set_same s c.eff

theorem step_other (s : State (Fin n)) (c : Action (Fin n)) {y : Fin n} (h : y ≠ c.eff.var) :
    step s c y = s y :=
  State.set_other s c.eff h

theorem run_take_succ (s : State (Fin n)) {k : ℕ} (hk : k < π.length) :
    run s (π.take (k + 1)) = step (run s (π.take k)) π[k] := by
  have htake : π.take (k + 1) = π.take k ++ [π[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  rw [htake, Bounds.run_append]
  rfl

section Main

variable {T : Task (Fin n)}

/-- The invariant: `X` is the original state, and `Y` agrees with it off the flipped variables. -/
def Inv (π : List (Action (Fin n))) (T : Task (Fin n)) (a d b : Fin π.length) (x : Fin n)
    (k : ℕ) (X Y : State (Fin n)) : Prop :=
  X = run T.init (π.take k) ∧ ∀ y, (Y y = X y ↔ ¬ dev π a d b x y k)

theorem step_kept (hNS : M2Delta.NoSelf T) (W : Win π x a b d) (hev : EvenC π a d x)
    (i : Fin π.length) (hk : ¬ InC π a d i) (haT : π[i.1] ∈ T.acts) (X Y : State (Fin n))
    (hI : Inv π T a d b x i.1 X Y) (hsat : X.Sat π[i.1].pre) :
    Y.Sat π[i.1].pre ∧ Inv π T a d b x (i.1 + 1) (step X π[i.1]) (step Y π[i.1]) := by
  obtain ⟨hX, hY⟩ := hI
  have hdd : i = d → rvar π i ≠ x := by
    intro e h
    have h1 : rvar π i ≠ wvar π i := hNS _ haT
    apply h1
    rw [h]; rw [e]; exact W.hd.symm
  have hr := (hY (rvar π i)).mpr (not_dev_read W hev i hk hdd)
  refine ⟨hr.trans hsat, ?_, ?_⟩
  · rw [hX]; exact (run_take_succ T.init i.2).symm
  · intro y
    by_cases hyw : y = wvar π i
    · subst hyw
      have e1 : step Y π[i.1] (wvar π i) = step X π[i.1] (wvar π i) :=
        (step_at_eff Y _).trans (step_at_eff X _).symm
      exact ⟨fun _ => not_dev_write W hev i hk, fun _ => e1⟩
    · rw [step_other Y _ hyw, step_other X _ hyw]
      exact (hY y).trans (not_congr (dev_succ_kept W i hk y hyw).symm)

theorem step_del (W : Win π x a b d)
    (hni : ∀ (i : ℕ) (hi : i < π.length),
      step (run T.init (π.take i)) π[i] ≠ run T.init (π.take i))
    (i : Fin π.length) (hk : InC π a d i) (X Y : State (Fin n))
    (hI : Inv π T a d b x i.1 X Y) :
    Inv π T a d b x (i.1 + 1) (step X π[i.1]) Y := by
  obtain ⟨hX, hY⟩ := hI
  refine ⟨by rw [hX]; exact (run_take_succ T.init i.2).symm, ?_⟩
  intro y
  by_cases hyw : y = wvar π i
  · subst hyw
    have hne : X (wvar π i) ≠ π[i.1].eff.val := by
      intro h
      apply hni i.1 i.2
      rw [← hX]
      exact State.set_eq_self (s := X) (l := π[i.1].eff) h
    have e1 : step X π[i.1] (wvar π i) = π[i.1].eff.val := step_at_eff X _
    rw [e1]
    refine (bool_flip hne (hY _)).trans ?_
    rw [dev_flip_del W i hk]
    exact not_not.symm
  · rw [step_other X _ hyw]
    exact (hY y).trans (not_congr (dev_succ_del W i hk y hyw).symm)

/-- The deleted indices. -/
def delSet (π : List (Action (Fin n))) (a d : Fin π.length) (k : ℕ) : Prop :=
  ∃ h : k < π.length, InC π a d ⟨k, h⟩

/-- **Deletion of `C`.**  If `C` writes every variable `y ≠ x` evenly often, the plan with `C` removed
still solves the task, and it is strictly shorter. -/
theorem delete_valid (hNS : M2Delta.NoSelf T) (hsol : T.Solves π)
    (hni : ∀ (i : ℕ) (hi : i < π.length),
      step (run T.init (π.take i)) π[i] ≠ run T.init (π.take i))
    (W : Win π x a b d) (hev : EvenC π a d x) :
    T.Solves (delIdx (delSet π a d) 0 π) ∧ (delIdx (delSet π a d) 0 π).length < π.length := by
  have H1 : ∀ k c, π[k]? = some c → ¬ delSet π a d k → c ∈ T.acts → ∀ X Y,
      Inv π T a d b x k X Y → X.Sat c.pre →
        Y.Sat c.pre ∧ Inv π T a d b x (k + 1) (step X c) (step Y c) := by
    intro k c hk hnd hcT X Y hI hsat
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    exact step_kept hNS W hev ⟨k, hlt⟩ (fun h => hnd ⟨hlt, h⟩) hcT X Y hI hsat
  have H2 : ∀ k c, π[k]? = some c → delSet π a d k → ∀ X Y,
      Inv π T a d b x k X Y → Inv π T a d b x (k + 1) (step X c) Y := by
    intro k c hk hd X Y hI
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    obtain ⟨_, hc⟩ := hd
    exact step_del W hni ⟨k, hlt⟩ hc X Y hI
  have P0 : Inv π T a d b x 0 T.init T.init := by
    refine ⟨by simp [run], fun y => ?_⟩
    have h0 : ¬ dev π a d b x y 0 := by
      rintro (⟨_, h, _⟩ | ⟨_, h⟩)
      · omega
      · rw [cnt_zero] at h; exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) h
    exact ⟨fun _ => h0, fun _ => rfl⟩
  obtain ⟨hvalid', hP⟩ := valid_delIdx (T := T) π (delSet π a d) (Inv π T a d b x) H1 H2 π 0
    T.init T.init (by simp) P0 hsol.1
  have hsol' : T.Solves (delIdx (delSet π a d) 0 π) := by
    refine ⟨hvalid', fun l hl => ?_⟩
    obtain ⟨hX, hY⟩ := hP
    have hnd : ¬ dev π a d b x l.var (0 + π.length) := by
      rintro (⟨_, _, h⟩ | ⟨hy, hodd⟩)
      · have := W.hbd; have : d.1 < π.length := d.2; have : b.1 < d.1 := W.hbd; omega
      · rw [Nat.zero_add] at hodd
        exact (Nat.not_even_iff_odd.mpr hodd) (hev _ hy)
    have h1 := (hY l.var).mpr hnd
    have hX' : run T.init (π.take (0 + π.length)) = run T.init π := by simp
    rw [hX'] at hX
    have := hsol.2 l hl
    show run T.init (delIdx (delSet π a d) 0 π) l.var = l.val
    rw [h1, ← hX]
    rw [hX] at *
    exact this
  refine ⟨hsol', ?_⟩
  exact delIdx_length_lt (delSet π a d) π 0
    ⟨b.1, b.2, by simp only [Nat.zero_add]; exact ⟨b.2, inC_b W⟩⟩

theorem cnt_len_eq (y : Fin n) :
    cnt π a d y π.length =
      (Finset.univ.filter (fun w : Fin π.length => InC π a d w ∧ wvar π w = y)).card := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro w _
  exact ⟨fun h => h.2, fun h => ⟨w.2, h⟩⟩

/-- **THE PARITY LEMMA.**  In a shortest plan of a `NoSelf` task, for every window `(a, b, d)` of a
variable `x` (consecutive writes), the set `C` of steps that are neither below `a` nor above `d` in the
dependency order writes some other variable `y ≠ x` an odd number of times. -/
theorem window_parity (hNS : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (W : Win π x a b d) :
    ∃ y : Fin n, y ≠ x ∧
      Odd (Finset.univ.filter (fun w : Fin π.length => InC π a d w ∧ wvar π w = y)).card := by
  by_contra hcon
  push_neg at hcon
  have hev : EvenC π a d x := by
    intro y hy
    rw [cnt_len_eq]
    exact Nat.not_odd_iff_even.mp (hcon y hy)
  obtain ⟨hs, hl⟩ := delete_valid hNS hsol (Bounds.shortest_plan_no_noop T hsol hlen) W hev
  have := Witness.minLen_le hs
  omega

end Main

end WindowParity

end Strips11
