/-
DELETION OF A DIFFERENCE OF IDEALS.

Generalises `WindowParity.delete_valid` from the window region `C` to `R = J \ I` for ideals `I ⊆ J`
of a plan `π` (ideal = downward closed under `Dep`).  If every variable is written an even number of
times by `R`, and `π` has no idle step, then deleting `R` gives a strictly shorter plan that still
solves the task.  Consequently (`ideal_odd`) in a shortest plan of a `NoSelf` task every nonempty
`J \ I` writes some variable an odd number of times.
-/
import Strips11.WindowParity

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Justify
open Strips11.PairAlt
open Strips11.WindowParity

namespace IdealDelete

variable {n : ℕ}

/-- A set of steps is an ideal if it is downward closed under dependency. -/
def IsIdeal (π : List (Action (Fin n))) (S : Fin π.length → Prop) : Prop :=
  ∀ i j : Fin π.length, Dep π j i → S i → S j

theorem ideal_below (π : List (Action (Fin n))) (a : Fin π.length) : IsIdeal π (Below π a) :=
  fun _ _ hd hb => Below.dep hd hb

theorem ideal_compl_above (π : List (Action (Fin n))) (d : Fin π.length) :
    IsIdeal π (fun i => ¬ Above π d i) :=
  fun _ _ hd hb ha => hb (Above.dep ha hd)

/-- The window region `C` is the difference `compl Above d \ Below a` (for `a < d`). -/
theorem below_sub_compl_above (π : List (Action (Fin n))) {a d : Fin π.length} (h : a < d)
    (i : Fin π.length) (hi : Below π a i) : ¬ Above π d i := fun ha =>
  absurd (lt_of_lt_of_le h (ha.ge.trans hi.le)) (lt_irrefl _)

variable {π : List (Action (Fin n))} {I J : Fin π.length → Prop}

/-- The region `R = J \ I`. -/
def Reg (I J : Fin π.length → Prop) (i : Fin π.length) : Prop := J i ∧ ¬ I i

/-- Number of steps of `R` before index `k` writing `y`. -/
noncomputable def rcnt (I J : Fin π.length → Prop) (y : Fin n) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin π.length => w.1 < k ∧ Reg I J w ∧ wvar π w = y)).card

theorem rcnt_zero (y : Fin n) : rcnt (π := π) I J y 0 = 0 := by simp [rcnt]

theorem rcnt_succ_of_not (i : Fin π.length) (y : Fin n) (h : ¬ (Reg I J i ∧ wvar π i = y)) :
    rcnt I J y (i.1 + 1) = rcnt I J y i.1 := by
  unfold rcnt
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

theorem rcnt_succ_of_yes (i : Fin π.length) (y : Fin n) (h : Reg I J i ∧ wvar π i = y) :
    rcnt I J y (i.1 + 1) = rcnt I J y i.1 + 1 := by
  unfold rcnt
  have : (Finset.univ.filter (fun w : Fin π.length => w.1 < i.1 + 1 ∧ Reg I J w ∧ wvar π w = y)) =
      insert i (Finset.univ.filter (fun w : Fin π.length => w.1 < i.1 ∧ Reg I J w ∧ wvar π w = y)) := by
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

theorem rcnt_len_eq (y : Fin n) :
    rcnt I J y π.length =
      (Finset.univ.filter (fun w : Fin π.length => Reg I J w ∧ wvar π w = y)).card := by
  unfold rcnt
  congr 1
  apply Finset.filter_congr
  intro w _
  exact ⟨fun h => h.2, fun h => ⟨w.2, h⟩⟩

/-- A kept step sees an even number of earlier `R`-writes of every variable it reads or writes. -/
theorem rcnt_even_of_kept (hI : IsIdeal π I) (hJ : IsIdeal π J)
    (hev : ∀ y, Even (rcnt I J y π.length)) (hsub : ∀ i, I i → J i)
    (i : Fin π.length) (hk : ¬ Reg I J i) (y : Fin n)
    (hyi : wvar π i = y ∨ rvar π i = y) : Even (rcnt I J y i.1) := by
  by_cases hi : I i
  · have : rcnt I J y i.1 = 0 := by
      unfold rcnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w _ ⟨h1, hc, hw⟩
      apply hc.2
      have hlt : w < i := h1
      refine hI i w ⟨hlt, ?_⟩ hi
      rcases hyi with h | h
      · exact Or.inl (hw.trans h.symm)
      · exact Or.inr (Or.inl (hw.trans h.symm))
    rw [this]; exact ⟨0, rfl⟩
  · have hnJ : ¬ J i := fun h => hk ⟨h, hi⟩
    have : rcnt I J y i.1 = rcnt I J y π.length := by
      unfold rcnt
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
        apply hnJ
        refine hJ w i ⟨hlt, ?_⟩ hc.1
        rcases hyi with h | h
        · exact Or.inl (h.trans hw.symm)
        · exact Or.inr (Or.inr (h.trans hw.symm))
    rw [this]; exact hev y

/-! ### Simulation invariant -/

/-- The simulating state differs from the original at `y` before index `k`. -/
def dev (I J : Fin π.length → Prop) (y : Fin n) (k : ℕ) : Prop := Odd (rcnt I J y k)

/-- Invariant: `X` is the original state, `Y` agrees with it off the flipped variables. -/
def Inv (π : List (Action (Fin n))) (T : Task (Fin n)) (I J : Fin π.length → Prop)
    (k : ℕ) (X Y : State (Fin n)) : Prop :=
  X = run T.init (π.take k) ∧ ∀ y, (Y y = X y ↔ ¬ dev I J y k)

section Main

variable {T : Task (Fin n)}

theorem step_kept (hI : IsIdeal π I) (hJ : IsIdeal π J) (hsub : ∀ i, I i → J i)
    (hev : ∀ y, Even (rcnt I J y π.length))
    (i : Fin π.length) (hk : ¬ Reg I J i) (X Y : State (Fin n))
    (hInv : Inv π T I J i.1 X Y) (hsat : X.Sat π[i.1].pre) :
    Y.Sat π[i.1].pre ∧ Inv π T I J (i.1 + 1) (step X π[i.1]) (step Y π[i.1]) := by
  obtain ⟨hX, hY⟩ := hInv
  have hr := (hY (rvar π i)).mpr (fun hodd =>
    (Nat.not_even_iff_odd.mpr hodd) (rcnt_even_of_kept hI hJ hev hsub i hk _ (Or.inr rfl)))
  refine ⟨hr.trans hsat, ?_, ?_⟩
  · rw [hX]; exact (run_take_succ T.init i.2).symm
  · intro y
    by_cases hyw : y = wvar π i
    · subst hyw
      have e1 : step Y π[i.1] (wvar π i) = step X π[i.1] (wvar π i) :=
        (step_at_eff Y _).trans (step_at_eff X _).symm
      refine ⟨fun _ => ?_, fun _ => e1⟩
      intro hodd
      rw [dev, rcnt_succ_of_not i _ (fun h => hk h.1)] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (rcnt_even_of_kept hI hJ hev hsub i hk _ (Or.inl rfl))
    · rw [step_other Y _ hyw, step_other X _ hyw]
      refine (hY y).trans (not_congr ?_)
      unfold dev
      rw [rcnt_succ_of_not i _ (fun h => hk h.1)]

theorem step_del
    (hni : ∀ (i : ℕ) (hi : i < π.length),
      step (run T.init (π.take i)) π[i] ≠ run T.init (π.take i))
    (i : Fin π.length) (hk : Reg I J i) (X Y : State (Fin n))
    (hInv : Inv π T I J i.1 X Y) :
    Inv π T I J (i.1 + 1) (step X π[i.1]) Y := by
  obtain ⟨hX, hY⟩ := hInv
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
    unfold dev
    rw [rcnt_succ_of_yes i _ ⟨hk, rfl⟩, Nat.odd_add_one]
    exact not_not.symm
  · rw [step_other X _ hyw]
    refine (hY y).trans (not_congr ?_)
    unfold dev
    rw [rcnt_succ_of_not i _ (fun h => hyw h.2.symm)]

/-- The deleted indices. -/
def delSet (I J : Fin π.length → Prop) (k : ℕ) : Prop :=
  ∃ h : k < π.length, Reg I J ⟨k, h⟩

/-- **Deletion of a difference of ideals.** -/
theorem ideal_delete_valid (hsol : T.Solves π)
    (hni : ∀ (i : ℕ) (hi : i < π.length),
      step (run T.init (π.take i)) π[i] ≠ run T.init (π.take i))
    (hI : IsIdeal π I) (hJ : IsIdeal π J) (hsub : ∀ i, I i → J i)
    (hne : ∃ r, Reg I J r)
    (hev : ∀ y, Even (Finset.univ.filter (fun w : Fin π.length => Reg I J w ∧ wvar π w = y)).card) :
    T.Solves (delIdx (delSet I J) 0 π) ∧ (delIdx (delSet I J) 0 π).length < π.length := by
  have hev' : ∀ y, Even (rcnt I J y π.length) := fun y => by rw [rcnt_len_eq]; exact hev y
  have H1 : ∀ k c, π[k]? = some c → ¬ delSet I J k → c ∈ T.acts → ∀ X Y,
      Inv π T I J k X Y → X.Sat c.pre →
        Y.Sat c.pre ∧ Inv π T I J (k + 1) (step X c) (step Y c) := by
    intro k c hk hnd _ X Y hInv hsat
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    exact step_kept hI hJ hsub hev' ⟨k, hlt⟩ (fun h => hnd ⟨hlt, h⟩) X Y hInv hsat
  have H2 : ∀ k c, π[k]? = some c → delSet I J k → ∀ X Y,
      Inv π T I J k X Y → Inv π T I J (k + 1) (step X c) Y := by
    intro k c hk hd X Y hInv
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    obtain ⟨_, hc⟩ := hd
    exact step_del hni ⟨k, hlt⟩ hc X Y hInv
  have P0 : Inv π T I J 0 T.init T.init := by
    refine ⟨by simp [run], fun y => ?_⟩
    have h0 : ¬ dev I J y 0 := by
      intro h; rw [dev, rcnt_zero] at h
      exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) h
    exact ⟨fun _ => h0, fun _ => rfl⟩
  obtain ⟨hvalid', hP⟩ := valid_delIdx (T := T) π (delSet I J) (Inv π T I J) H1 H2 π 0
    T.init T.init (by simp) P0 hsol.1
  have hsol' : T.Solves (delIdx (delSet I J) 0 π) := by
    refine ⟨hvalid', fun l hl => ?_⟩
    obtain ⟨hX, hY⟩ := hP
    have hnd : ¬ dev I J l.var (0 + π.length) := by
      intro hodd
      rw [dev, Nat.zero_add] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (hev' _)
    have h1 := (hY l.var).mpr hnd
    have hX' : run T.init (π.take (0 + π.length)) = run T.init π := by simp
    rw [hX'] at hX
    have := hsol.2 l hl
    show run T.init (delIdx (delSet I J) 0 π) l.var = l.val
    rw [h1, ← hX]
    rw [hX] at *
    exact this
  refine ⟨hsol', ?_⟩
  obtain ⟨r, hr⟩ := hne
  exact delIdx_length_lt (delSet I J) π 0
    ⟨r.1, r.2, by simp only [Nat.zero_add]; exact ⟨r.2, hr⟩⟩

/-- **Odd parity of every nonempty `J \ I` in a shortest plan.** -/
theorem ideal_odd (hNS : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hI : IsIdeal π I) (hJ : IsIdeal π J) (hsub : ∀ i, I i → J i) (hne : ∃ r, Reg I J r) :
    ∃ y : Fin n, Odd (Finset.univ.filter (fun w : Fin π.length => Reg I J w ∧ wvar π w = y)).card := by
  by_contra hcon
  push_neg at hcon
  have hev : ∀ y, Even (Finset.univ.filter (fun w : Fin π.length => Reg I J w ∧ wvar π w = y)).card :=
    fun y => Nat.not_odd_iff_even.mp (hcon y)
  obtain ⟨hs, hl⟩ := ideal_delete_valid hsol (Bounds.shortest_plan_no_noop T hsol hlen) hI hJ hsub hne hev
  have := Witness.minLen_le hs
  omega

end Main

end IdealDelete

end Strips11
