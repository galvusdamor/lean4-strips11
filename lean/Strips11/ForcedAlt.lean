/-
FORCED ALTERNATION (AGENDA §5, M2).

Let `π` be a shortest plan of a `NoSelf` task and `b < c < d` three consecutive writes of `x`
(`Tri π x b c d`).  `R1` = steps strictly between `b` and `c` reading `x`, `R2` = steps strictly
between `c` and `d` reading `x`.  `Dep'` is the dependency relation of `WindowParity.Dep` with the
single reason "`i` writes `x` and `j` reads `x`" removed (the other reasons stay).  `Past` is the
`Dep'`-past of `R2` inside the window `[b, d) \ {c}`.

`forced_alt`: some step of `R1 ∪ {b}` lies in the `Dep'`-past of `R2`.  (In particular `R2` is
nonempty.)  Proof: otherwise `A = Past` is moved (in order) before `b`, and `c`, `d` are deleted;
the resulting plan is valid, solves the task and is shorter.
-/
import Strips11.IdealOpt

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Justify
open Strips11.PairAlt
open Strips11.WindowParity
open Strips11.IdealOpt

namespace ForcedAlt

variable {n : ℕ}

/-- Three consecutive writes `b < c < d` of `x`. -/
structure Tri (π : List (Action (Fin n))) (x : Fin n) (b c d : Fin π.length) : Prop where
  hb : wvar π b = x
  hc : wvar π c = x
  hd : wvar π d = x
  hbc : b < c
  hcd : c < d
  h1 : ∀ k : Fin π.length, b < k → k < c → wvar π k ≠ x
  h2 : ∀ k : Fin π.length, c < k → k < d → wvar π k ≠ x

/-- Readers of `x` between `b` and `c`. -/
def R1 (π : List (Action (Fin n))) (x : Fin n) (b c j : Fin π.length) : Prop :=
  b < j ∧ j < c ∧ rvar π j = x

/-- Readers of `x` between `c` and `d`. -/
def R2 (π : List (Action (Fin n))) (x : Fin n) (c d j : Fin π.length) : Prop :=
  c < j ∧ j < d ∧ rvar π j = x

/-- `Dep` minus the reason "`i` writes `x`, `j` reads `x`". -/
def Dep' (π : List (Action (Fin n))) (x : Fin n) (i j : Fin π.length) : Prop :=
  i < j ∧ (wvar π i = wvar π j ∨ rvar π i = wvar π j ∨ (wvar π i = rvar π j ∧ wvar π i ≠ x))

/-- The `Dep'`-past of `R2` inside the window `[b, d) \ {c}`. -/
inductive Past (π : List (Action (Fin n))) (x : Fin n) (b c d : Fin π.length) :
    Fin π.length → Prop
  | base {j : Fin π.length} : R2 π x c d j → Past π x b c d j
  | dep {i j : Fin π.length} : b.1 ≤ i.1 → i.1 < d.1 → i ≠ c → Dep' π x i j →
      Past π x b c d j → Past π x b c d i

/-- The properties of the moved set `A` used by the construction. -/
structure Good (π : List (Action (Fin n))) (x : Fin n) (b c d : Fin π.length)
    (A : Fin π.length → Prop) : Prop where
  tri : Tri π x b c d
  inW : ∀ i, A i → b < i ∧ i < d ∧ i ≠ c
  r2 : ∀ j, R2 π x c d j → A j
  r1 : ∀ i, A i → rvar π i = x → c < i
  clos : ∀ j i : Fin π.length, b.1 ≤ j.1 → j.1 < d.1 → j ≠ c → Dep' π x j i → A i → A j

theorem bool3 {p q r : Bool} (h1 : p ≠ q) (h2 : q ≠ r) : p = r := by
  cases p <;> cases q <;> cases r <;> simp_all

section Facts

variable {T : Task (Fin n)} {π : List (Action (Fin n))} {x : Fin n} {b c d : Fin π.length}
  {A : Fin π.length → Prop}

theorem run_take_x (w : ℕ) (hw : w < π.length) (hx : (π[w]'hw).eff.var = x) :
    ∀ t : ℕ, w + 1 + t ≤ π.length →
      (∀ j : Fin π.length, w < j.1 → j.1 < w + 1 + t → wvar π j ≠ x) →
      run T.init (π.take (w + 1 + t)) x = (π[w]'hw).eff.val := by
  intro t
  induction t with
  | zero =>
      intro _ _
      rw [Nat.add_zero, run_take_succ T.init hw, ← hx]
      exact step_at_eff _ _
  | succ t ih =>
      intro hm hno
      have hk : w + 1 + t < π.length := by omega
      have e : w + 1 + (t + 1) = (w + 1 + t) + 1 := by omega
      rw [e, run_take_succ T.init hk]
      have h1 := ih (by omega) (fun j a b' => hno j a (by omega))
      have h2 : x ≠ (π[w + 1 + t]'hk).eff.var :=
        (hno ⟨w + 1 + t, hk⟩ (by show w < w + 1 + t; omega)
          (by show w + 1 + t < w + 1 + (t + 1); omega)).symm
      rw [step_other _ _ h2]
      exact h1

theorem run_take_x' (w m : ℕ) (hw : w < π.length) (hx : (π[w]'hw).eff.var = x) (hwm : w < m)
    (hm : m ≤ π.length) (hno : ∀ j : Fin π.length, w < j.1 → j.1 < m → wvar π j ≠ x) :
    run T.init (π.take m) x = (π[w]'hw).eff.val := by
  obtain ⟨t, rfl⟩ : ∃ t, m = w + 1 + t := ⟨m - w - 1, by omega⟩
  exact run_take_x w hw hx t hm hno

theorem noop_at
    (hni : ∀ (i : ℕ) (hi : i < π.length),
      step (run T.init (π.take i)) π[i] ≠ run T.init (π.take i)) (i : ℕ) (hi : i < π.length) :
    run T.init (π.take i) (π[i]'hi).eff.var ≠ (π[i]'hi).eff.val := by
  intro h
  apply hni i hi
  exact State.set_eq_self (s := run T.init (π.take i)) (l := (π[i]'hi).eff) h

theorem xfacts
    (hni : ∀ (i : ℕ) (hi : i < π.length),
      step (run T.init (π.take i)) π[i] ≠ run T.init (π.take i)) (tri : Tri π x b c d) :
    (∀ k, c.1 < k → k ≤ d.1 → run T.init (π.take k) x = (π[c.1]'c.2).eff.val) ∧
    run T.init (π.take c.1) x = (π[b.1]'b.2).eff.val ∧
    run T.init (π.take b.1) x = (π[c.1]'c.2).eff.val ∧
    (π[b.1]'b.2).eff.val ≠ (π[c.1]'c.2).eff.val ∧
    (π[c.1]'c.2).eff.val ≠ (π[d.1]'d.2).eff.val := by
  have hbc : b.1 < c.1 := tri.hbc
  have hcd : c.1 < d.1 := tri.hcd
  have hXd : ∀ k, c.1 < k → k ≤ d.1 → run T.init (π.take k) x = (π[c.1]'c.2).eff.val := by
    intro k h1 h2
    refine run_take_x' c.1 k c.2 tri.hc h1 (by have := d.2; omega) (fun j hj1 hj2 => ?_)
    exact tri.h2 j hj1 (by show j.1 < d.1; omega)
  have hXc : run T.init (π.take c.1) x = (π[b.1]'b.2).eff.val := by
    refine run_take_x' b.1 c.1 b.2 tri.hb hbc (by have := c.2; omega) (fun j hj1 hj2 => ?_)
    exact tri.h1 j hj1 hj2
  have nb := noop_at hni b.1 b.2
  have nc := noop_at hni c.1 c.2
  have nd := noop_at hni d.1 d.2
  have e1 : (π[b.1]'b.2).eff.var = x := tri.hb
  have e2 : (π[c.1]'c.2).eff.var = x := tri.hc
  have e3 : (π[d.1]'d.2).eff.var = x := tri.hd
  rw [e1] at nb
  rw [e2, hXc] at nc
  rw [e3, hXd d.1 hcd le_rfl] at nd
  exact ⟨hXd, hXc, bool3 nb nc, nc, nd⟩

end Facts

section Defs

variable (π : List (Action (Fin n))) (A : Fin π.length → Prop)

/-- The steps of `A` from index `k` on, in order. -/
noncomputable abbrev Al (k : ℕ) : List (Action (Fin n)) := delIdx (delC π A) k (π.drop k)

/-- Deleted in the second pass: `A`, `c`, `d`. -/
def D2 (c d : Fin π.length) (k : ℕ) : Prop :=
  ∃ h : k < π.length, A ⟨k, h⟩ ∨ (⟨k, h⟩ : Fin π.length) = c ∨ (⟨k, h⟩ : Fin π.length) = d

end Defs

section Lemmas

variable {T : Task (Fin n)} {π : List (Action (Fin n))} {x : Fin n} {b c d : Fin π.length}
  {A : Fin π.length → Prop}

theorem mem_Al {k : ℕ} {a : Action (Fin n)} (h : a ∈ Al π A k) :
    ∃ i : Fin π.length, A i ∧ k ≤ i.1 ∧ a = π[i.1] := by
  obtain ⟨i, hi, hki, hnd, rfl⟩ := mem_delIdx (delC π A) _ k rfl a h
  refine ⟨⟨i, hi⟩, ?_, hki, rfl⟩
  by_contra h'
  exact hnd ⟨hi, h'⟩

theorem Al_succ_of_not {k : ℕ} (hlt : k < π.length) (hnA : ¬ A ⟨k, hlt⟩) :
    Al π A k = Al π A (k + 1) := by
  have hdk : delC π A k := ⟨hlt, hnA⟩
  show delIdx (delC π A) k (π.drop k) = delIdx (delC π A) (k + 1) (π.drop (k + 1))
  rw [List.drop_eq_getElem_cons hlt]; simp [delIdx, hdk]

theorem Al_succ_of_A {k : ℕ} (hlt : k < π.length) (hA : A ⟨k, hlt⟩) :
    Al π A k = π[k] :: Al π A (k + 1) := by
  have hdk : ¬ delC π A k := fun ⟨_, h⟩ => h hA
  show delIdx (delC π A) k (π.drop k) = π[k] :: delIdx (delC π A) (k + 1) (π.drop (k + 1))
  rw [List.drop_eq_getElem_cons hlt]; simp [delIdx, hdk]

theorem Al_end : Al π A π.length = [] := by
  simp [Al, delIdx]

theorem wx_A (G : Good π x b c d A) {i : Fin π.length} (hA : A i) : wvar π i ≠ x := by
  obtain ⟨h1, h2, h3⟩ := G.inW i hA
  rcases lt_trichotomy i c with h | h | h
  · exact G.tri.h1 i h1 h
  · exact absurd h h3
  · exact G.tri.h2 i h h2

theorem indep (G : Good π x b c d A) {j i : Fin π.length} (hj : b.1 ≤ j.1) (hjc : j ≠ c)
    (hnA : ¬ A j) (hi : A i) (hlt : j < i) :
    wvar π j ≠ wvar π i ∧ rvar π j ≠ wvar π i ∧ (wvar π j = rvar π i → wvar π j = x) := by
  have hjd : j.1 < d.1 := lt_trans hlt (G.inW i hi).2.1
  refine ⟨fun h => hnA (G.clos j i hj hjd hjc ⟨hlt, Or.inl h⟩ hi),
    fun h => hnA (G.clos j i hj hjd hjc ⟨hlt, Or.inr (Or.inl h)⟩ hi), fun h => ?_⟩
  by_contra hx
  exact hnA (G.clos j i hj hjd hjc ⟨hlt, Or.inr (Or.inr ⟨h, hx⟩)⟩ hi)

/-- A non-`A` step `j ≥ b` is independent of the `A`-steps from `j` on. -/
theorem Al_indep (G : Good π x b c d A) {k : ℕ} (hlt : k < π.length) (hbk : b.1 ≤ k)
    (hjc : (⟨k, hlt⟩ : Fin π.length) ≠ c) (hnA : ¬ A ⟨k, hlt⟩) :
    ∀ a ∈ Al π A k, rvar π ⟨k, hlt⟩ ≠ a.eff.var ∧ wvar π ⟨k, hlt⟩ ≠ a.eff.var := by
  intro a ha
  obtain ⟨i, hi, hki, rfl⟩ := mem_Al ha
  have hne : k ≠ i.1 := by
    intro e
    apply hnA
    have : (⟨k, hlt⟩ : Fin π.length) = i := Fin.ext e
    rw [this]; exact hi
  have hlt' : (⟨k, hlt⟩ : Fin π.length) < i := by show k < i.1; omega
  obtain ⟨h1, h2, _⟩ := indep G hbk hjc hnA hi hlt'
  exact ⟨h2, h1⟩

theorem Al_nox (G : Good π x b c d A) {k : ℕ} : ∀ a ∈ Al π A k, x ≠ a.eff.var := by
  intro a ha
  obtain ⟨i, hi, _, rfl⟩ := mem_Al ha
  exact fun h => wx_A G hi h.symm

theorem wx_cases (tri : Tri π x b c d) {j : Fin π.length} (hj : b.1 ≤ j.1) (hjc : j ≠ c)
    (hjd : j ≠ d) (hw : wvar π j = x) : j.1 = b.1 ∨ d.1 < j.1 := by
  have hjc' : j.1 ≠ c.1 := fun e => hjc (Fin.ext e)
  have hjd' : j.1 ≠ d.1 := fun e => hjd (Fin.ext e)
  have hbc : b.1 < c.1 := tri.hbc
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hbj : b < j := by show b.1 < j.1; omega
  rcases lt_trichotomy j c with h | h | h
  · exact tri.h1 j hbj h hw
  · exact hjc h
  · exact tri.h2 j h (by show j.1 < d.1; omega) hw

/-! ### Pass 1: the moved set `A`, run from `S` -/

def P1 (π : List (Action (Fin n))) (T : Task (Fin n)) (x : Fin n) (A : Fin π.length → Prop)
    (b : Fin π.length) (S : State (Fin n)) (k : ℕ) (X Y : State (Fin n)) : Prop :=
  b.1 ≤ k ∧ X = run T.init (π.take k) ∧ Y x = S x ∧
    ∀ y, y ≠ x → (∃ i : Fin π.length, A i ∧ k ≤ i.1 ∧ (wvar π i = y ∨ rvar π i = y)) →
      Y y = X y

theorem pass1 (hv : T.Valid T.init π) (G : Good π x b c d A)
    (hX : ∀ k, c.1 < k → k ≤ d.1 → run T.init (π.take k) x = (π[c.1]'c.2).eff.val)
    (hS : run T.init (π.take b.1) x = (π[c.1]'c.2).eff.val) :
    T.Valid (run T.init (π.take b.1)) (Al π A b.1) ∧
      run (run T.init (π.take b.1)) (Al π A b.1) x = run T.init (π.take b.1) x := by
  have hv2 : T.Valid (run T.init (π.take b.1)) (π.drop b.1) :=
    ((Bounds.valid_append T T.init (π.take b.1) (π.drop b.1)).1
      (by rw [List.take_append_drop]; exact hv)).2
  have H1 : ∀ k a, π[k]? = some a → ¬ delC π A k → a ∈ T.acts → ∀ X Y,
      P1 π T x A b (run T.init (π.take b.1)) k X Y → X.Sat a.pre →
        Y.Sat a.pre ∧ P1 π T x A b (run T.init (π.take b.1)) (k + 1) (step X a) (step Y a) := by
    intro k a hk hnd _ X Y hP hsat
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have hAk : A ⟨k, hlt⟩ := by
      by_contra h; exact hnd ⟨hlt, h⟩
    obtain ⟨hbk, hXe, hYx, hY⟩ := hP
    have hxw : wvar π ⟨k, hlt⟩ ≠ x := wx_A G hAk
    refine ⟨?_, hbk.trans (Nat.le_succ _), ?_, ?_, ?_⟩
    · by_cases hr : rvar π ⟨k, hlt⟩ = x
      · have hck : c.1 < k := G.r1 _ hAk hr
        have hkd : k < d.1 := (G.inW _ hAk).2.1
        have h1 : Y (π[k]'hlt).pre.var = X (π[k]'hlt).pre.var := by
          have hr' : (π[k]'hlt).pre.var = x := hr
          rw [hr', hYx, hS, hXe, hX k hck hkd.le]
        exact h1.trans hsat
      · exact (hY _ hr ⟨⟨k, hlt⟩, hAk, le_refl _, Or.inr rfl⟩).trans hsat
    · rw [hXe]; exact (run_take_succ T.init hlt).symm
    · rw [step_other Y _ (fun h => hxw h.symm)]; exact hYx
    · intro y hyx ⟨i, hi, hki, hy⟩
      by_cases hyw : y = (π[k]'hlt).eff.var
      · subst hyw
        exact (step_at_eff Y _).trans (step_at_eff X _).symm
      · rw [step_other Y _ hyw, step_other X _ hyw]
        exact hY y hyx ⟨i, hi, by omega, hy⟩
  have H2 : ∀ k a, π[k]? = some a → delC π A k → ∀ X Y,
      P1 π T x A b (run T.init (π.take b.1)) k X Y →
        P1 π T x A b (run T.init (π.take b.1)) (k + 1) (step X a) Y := by
    intro k a hk hd X Y hP
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    obtain ⟨_, hnA⟩ := hd
    obtain ⟨hbk, hXe, hYx, hY⟩ := hP
    refine ⟨hbk.trans (Nat.le_succ _), ?_, hYx, ?_⟩
    · rw [hXe]; exact (run_take_succ T.init hlt).symm
    · intro y hyx ⟨i, hi, hki, hy⟩
      have hyw : y ≠ (π[k]'hlt).eff.var := by
        intro hyw
        have hjw : wvar π ⟨k, hlt⟩ = y := hyw.symm
        have hjc : (⟨k, hlt⟩ : Fin π.length) ≠ c := by
          intro e; apply hyx; rw [← hjw, e]; exact G.tri.hc
        have hjlt : (⟨k, hlt⟩ : Fin π.length) < i := by show k < i.1; omega
        obtain ⟨h1, h2, h3⟩ := indep G hbk hjc hnA hi hjlt
        rcases hy with h | h
        · exact h1 (hjw.trans h.symm)
        · exact hyx (hjw.symm.trans (h3 (hjw.trans h.symm)))
      rw [step_other X _ hyw]
      exact hY y hyx ⟨i, hi, by omega, hy⟩
  have P0 : P1 π T x A b (run T.init (π.take b.1)) b.1 (run T.init (π.take b.1))
      (run T.init (π.take b.1)) := ⟨le_rfl, rfl, rfl, fun _ _ _ => rfl⟩
  obtain ⟨h1, h2⟩ := valid_delIdx (T := T) π (delC π A) _ H1 H2 (π.drop b.1) b.1
    (run T.init (π.take b.1)) (run T.init (π.take b.1)) rfl P0 hv2
  exact ⟨h1, h2.2.2.1⟩

/-! ### Pass 2: the rest, with `A`, `c`, `d` deleted -/

def P2 (π : List (Action (Fin n))) (T : Task (Fin n)) (x : Fin n) (A : Fin π.length → Prop)
    (b c d : Fin π.length) (k : ℕ) (X Y : State (Fin n)) : Prop :=
  b.1 ≤ k ∧ X = run T.init (π.take k) ∧ (∀ y, y ≠ x → Y y = run X (Al π A k) y) ∧
    (Y x = X x ↔ ¬ (c.1 < k ∧ k ≤ d.1))

theorem pass2 (hNS : M2Delta.NoSelf T) (hv : T.Valid T.init π) (G : Good π x b c d A)
    (hX : ∀ k, c.1 < k → k ≤ d.1 → run T.init (π.take k) x = (π[c.1]'c.2).eff.val)
    (hXc : run T.init (π.take c.1) x = (π[b.1]'b.2).eff.val)
    (hbc : (π[b.1]'b.2).eff.val ≠ (π[c.1]'c.2).eff.val)
    (hcd : (π[c.1]'c.2).eff.val ≠ (π[d.1]'d.2).eff.val)
    (hs1 : run (run T.init (π.take b.1)) (Al π A b.1) x = run T.init (π.take b.1) x) :
    T.Valid (run (run T.init (π.take b.1)) (Al π A b.1))
        (delIdx (D2 π A c d) b.1 (π.drop b.1)) ∧
      run (run (run T.init (π.take b.1)) (Al π A b.1)) (delIdx (D2 π A c d) b.1 (π.drop b.1)) =
        run T.init π := by
  have hv2 : T.Valid (run T.init (π.take b.1)) (π.drop b.1) :=
    ((Bounds.valid_append T T.init (π.take b.1) (π.drop b.1)).1
      (by rw [List.take_append_drop]; exact hv)).2
  have tri := G.tri
  have hbc' : b.1 < c.1 := tri.hbc
  have hcd' : c.1 < d.1 := tri.hcd
  have H1 : ∀ k a, π[k]? = some a → ¬ D2 π A c d k → a ∈ T.acts → ∀ X Y,
      P2 π T x A b c d k X Y → X.Sat a.pre →
        Y.Sat a.pre ∧ P2 π T x A b c d (k + 1) (step X a) (step Y a) := by
    intro k a hk hnd haT X Y hP hsat
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have hn : ¬ (A ⟨k, hlt⟩ ∨ (⟨k, hlt⟩ : Fin π.length) = c ∨ (⟨k, hlt⟩ : Fin π.length) = d) :=
      fun h => hnd ⟨hlt, h⟩
    push Not at hn
    obtain ⟨hnA, hjc, hjd⟩ := hn
    have hjc' : k ≠ c.1 := fun e => hjc (Fin.ext e)
    have hjd' : k ≠ d.1 := fun e => hjd (Fin.ext e)
    obtain ⟨hbk, hXe, hY, hcl⟩ := hP
    have hind := Al_indep G hlt hbk hjc hnA
    have hns : rvar π ⟨k, hlt⟩ ≠ wvar π ⟨k, hlt⟩ := hNS _ haT
    refine ⟨?_, hbk.trans (Nat.le_succ _), ?_, ?_, ?_⟩
    · by_cases hr : rvar π ⟨k, hlt⟩ = x
      · have hnot : ¬ (c.1 < k ∧ k ≤ d.1) := by
          rintro ⟨h1, h2⟩
          exact hnA (G.r2 _ ⟨(show c < ⟨k, hlt⟩ from h1),
            (show (⟨k, hlt⟩ : Fin π.length) < d from by show k < d.1; omega), hr⟩)
        have h1 : Y (π[k]'hlt).pre.var = X (π[k]'hlt).pre.var := by
          have hr' : (π[k]'hlt).pre.var = x := hr
          rw [hr']; exact hcl.mpr hnot
        exact h1.trans hsat
      · have h1 : Y (rvar π ⟨k, hlt⟩) = X (rvar π ⟨k, hlt⟩) := by
          rw [hY _ hr]
          exact run_noWrite X _ _ (fun a' ha' => (hind a' ha').1)
        exact h1.trans hsat
    · rw [hXe]; exact (run_take_succ T.init hlt).symm
    · intro y hyx
      have e : Al π A (k + 1) = Al π A k := (Al_succ_of_not hlt hnA).symm
      have comm : run (step X (π[k]'hlt)) (Al π A (k + 1)) =
          step (run X (Al π A (k + 1))) (π[k]'hlt) := by
        refine run_step_comm _ _ X (fun a' ha' => ?_)
        rw [e] at ha'
        exact (hind a' ha').2
      by_cases hyw : y = (π[k]'hlt).eff.var
      · subst hyw
        rw [comm]
        exact (step_at_eff Y _).trans (step_at_eff _ _).symm
      · rw [step_other Y _ hyw, comm, step_other _ _ hyw, e]
        exact hY y hyx
    · by_cases hwx : (π[k]'hlt).eff.var = x
      · have hw : wvar π ⟨k, hlt⟩ = x := hwx
        have hnot : ¬ (c.1 < k + 1 ∧ k + 1 ≤ d.1) := by
          rcases wx_cases tri hbk hjc hjd hw with h | h
          · have : k = b.1 := h
            omega
          · have : d.1 < k := h
            omega
        rw [← hwx, step_at_eff, step_at_eff]
        exact ⟨fun _ => hnot, fun _ => rfl⟩
      · rw [step_other Y _ (fun h => hwx h.symm), step_other X _ (fun h => hwx h.symm), hcl]
        omega
  have H2 : ∀ k a, π[k]? = some a → D2 π A c d k → ∀ X Y,
      P2 π T x A b c d k X Y → P2 π T x A b c d (k + 1) (step X a) Y := by
    intro k a hk hd X Y hP
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    obtain ⟨_, hd'⟩ := hd
    obtain ⟨hbk, hXe, hY, hcl⟩ := hP
    have hXe' : step X (π[k]'hlt) = run T.init (π.take (k + 1)) := by
      rw [hXe]; exact (run_take_succ T.init hlt).symm
    rcases hd' with hA | hjc | hjd
    · have hxw : wvar π ⟨k, hlt⟩ ≠ x := wx_A G hA
      obtain ⟨_, h2, h3⟩ := G.inW _ hA
      have hjc' : k ≠ c.1 := fun e => h3 (Fin.ext e)
      have hjd' : k ≠ d.1 := by
        have : k < d.1 := h2
        omega
      refine ⟨hbk.trans (Nat.le_succ _), hXe', ?_, ?_⟩
      · intro y hyx
        rw [hY y hyx, Al_succ_of_A hlt hA]
        rfl
      · rw [step_other X _ (fun h => hxw h.symm), hcl]
        omega
    · have hkc : k = c.1 := congrArg Fin.val hjc
      have hnA : ¬ A ⟨k, hlt⟩ := by
        rw [hjc]; exact fun h => (G.inW _ h).2.2 rfl
      have hw : wvar π ⟨k, hlt⟩ = x := by rw [hjc]; exact tri.hc
      have hwx : (π[k]'hlt).eff.var = x := hw
      have e : Al π A k = Al π A (k + 1) := Al_succ_of_not hlt hnA
      refine ⟨hbk.trans (Nat.le_succ _), hXe', ?_, ?_⟩
      · intro y hyx
        have hyw : y ≠ (π[k]'hlt).eff.var := by rw [hwx]; exact hyx
        rw [run_step_comm _ _ X (fun a' ha' => by rw [hwx]; exact Al_nox G a' ha'),
          step_other _ _ hyw, ← e]
        exact hY y hyx
      · have hs : step X (π[k]'hlt) x = (π[k]'hlt).eff.val := by
          rw [← hwx]; exact step_at_eff _ _
        subst hkc
        have h0 : Y x = X x := hcl.mpr (by omega)
        rw [hs]
        constructor
        · intro h
          exfalso
          rw [h0, hXe, hXc] at h
          exact hbc h
        · intro h
          exfalso
          exact h ⟨by omega, by omega⟩
    · have hkd : k = d.1 := congrArg Fin.val hjd
      have hnA : ¬ A ⟨k, hlt⟩ := by
        rw [hjd]; exact fun h => lt_irrefl _ (G.inW _ h).2.1
      have hw : wvar π ⟨k, hlt⟩ = x := by rw [hjd]; exact tri.hd
      have hwx : (π[k]'hlt).eff.var = x := hw
      have e : Al π A k = Al π A (k + 1) := Al_succ_of_not hlt hnA
      refine ⟨hbk.trans (Nat.le_succ _), hXe', ?_, ?_⟩
      · intro y hyx
        have hyw : y ≠ (π[k]'hlt).eff.var := by rw [hwx]; exact hyx
        rw [run_step_comm _ _ X (fun a' ha' => by rw [hwx]; exact Al_nox G a' ha'),
          step_other _ _ hyw, ← e]
        exact hY y hyx
      · have hs : step X (π[k]'hlt) x = (π[k]'hlt).eff.val := by
          rw [← hwx]; exact step_at_eff _ _
        subst hkd
        have h0 : Y x ≠ X x := fun h => (hcl.mp h) ⟨hcd', le_rfl⟩
        have hXd : X x = (π[c.1]'c.2).eff.val := by rw [hXe]; exact hX d.1 hcd' le_rfl
        rw [hs]
        constructor
        · intro _ h'
          omega
        · intro _
          refine bool3 h0 ?_
          rw [hXd]; exact hcd
  have P0 : P2 π T x A b c d b.1 (run T.init (π.take b.1))
      (run (run T.init (π.take b.1)) (Al π A b.1)) := by
    refine ⟨le_rfl, rfl, fun y _ => rfl, ?_⟩
    rw [hs1]
    exact ⟨fun _ h => by omega, fun _ => rfl⟩
  obtain ⟨h1, h2⟩ := valid_delIdx (T := T) π (D2 π A c d) (P2 π T x A b c d) H1 H2
    (π.drop b.1) b.1 (run T.init (π.take b.1)) (run (run T.init (π.take b.1)) (Al π A b.1))
    rfl P0 hv2
  refine ⟨h1, ?_⟩
  have hk : b.1 + (π.drop b.1).length = π.length := by
    have := b.2; simp only [List.length_drop]; omega
  rw [hk] at h2
  obtain ⟨_, hXe, hY, hcl⟩ := h2
  have hXf : run (run T.init (π.take b.1)) (π.drop b.1) = run T.init π := by
    rw [← Bounds.run_append, List.take_append_drop]
  rw [hXf] at hXe hY hcl
  rw [List.take_length] at hXe
  funext y
  by_cases hyx : y = x
  · subst hyx
    exact hcl.mpr (by have := d.2; omega)
  · rw [hY y hyx, Al_end]; rfl

/-! ### Counting -/

theorem len_le (p q : ℕ → Prop) :
    ∀ (L : List (Action (Fin n))) (k : ℕ), (∀ m < L.length, p (k + m) ∨ q (k + m)) →
      (delIdx p k L).length + (delIdx q k L).length ≤ L.length := by
  intro L
  induction L with
  | nil => intro k _; simp [delIdx]
  | cons a t ih =>
      intro k h
      have h' := ih (k + 1) (fun m hm => by
        have := h (m + 1) (by simp; omega)
        rwa [show k + (m + 1) = k + 1 + m by omega] at this)
      have h0 := h 0 (by simp)
      simp only [Nat.add_zero] at h0
      by_cases hp : p k <;> by_cases hq : q k <;> simp [delIdx, hp, hq] <;>
        first | omega | (exfalso; tauto)

theorem len_lt (p q : ℕ → Prop) :
    ∀ (L : List (Action (Fin n))) (k : ℕ), (∀ m < L.length, p (k + m) ∨ q (k + m)) →
      (∃ m < L.length, p (k + m) ∧ q (k + m)) →
      (delIdx p k L).length + (delIdx q k L).length < L.length := by
  intro L
  induction L with
  | nil => intro k _ ⟨m, hm, _⟩; simp at hm
  | cons a t ih =>
      intro k h ⟨m, hm, hpq⟩
      have h' : ∀ m < t.length, p (k + 1 + m) ∨ q (k + 1 + m) := fun m hm => by
        have := h (m + 1) (by simp; omega)
        rwa [show k + (m + 1) = k + 1 + m by omega] at this
      have hle := len_le p q t (k + 1) h'
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp only [Nat.add_zero] at hpq
        obtain ⟨hp, hq⟩ := hpq
        simp [delIdx, hp, hq]
        omega
      · have hs := ih (k + 1) h' ⟨m - 1, by simp at hm; omega, by
          rw [show k + 1 + (m - 1) = k + m by omega]; exact hpq⟩
        have h0 := h 0 (by simp)
        simp only [Nat.add_zero] at h0
        by_cases hp : p k <;> by_cases hq : q k <;> simp [delIdx, hp, hq] <;>
          first | omega | (exfalso; tauto)

/-! ### The shorter plan -/

theorem exists_shorter (hNS : M2Delta.NoSelf T) (hsol : T.Solves π)
    (hni : ∀ (i : ℕ) (hi : i < π.length),
      step (run T.init (π.take i)) π[i] ≠ run T.init (π.take i))
    (G : Good π x b c d A) : ∃ σ, T.Solves σ ∧ σ.length < π.length := by
  obtain ⟨hX, hXc, hS, hbc, hcd⟩ := xfacts hni G.tri
  obtain ⟨p1v, p1x⟩ := pass1 hsol.1 G hX hS
  obtain ⟨p2v, p2r⟩ := pass2 hNS hsol.1 G hX hXc hbc hcd p1x
  have hv1 : T.Valid T.init (π.take b.1) :=
    ((Bounds.valid_append T T.init (π.take b.1) (π.drop b.1)).1
      (by rw [List.take_append_drop]; exact hsol.1)).1
  refine ⟨π.take b.1 ++ (Al π A b.1 ++ delIdx (D2 π A c d) b.1 (π.drop b.1)), ⟨?_, ?_⟩, ?_⟩
  · exact (Bounds.valid_append T _ _ _).2 ⟨hv1, (Bounds.valid_append T _ _ _).2 ⟨p1v, p2v⟩⟩
  · intro l hl
    rw [Bounds.run_append, Bounds.run_append, p2r]
    exact hsol.2 l hl
  · have hb := b.2
    have hlen := len_lt (delC π A) (D2 π A c d) (π.drop b.1) b.1
      (fun m hm => by
        by_cases h : delC π A (b.1 + m)
        · exact Or.inl h
        · right
          have hm' : b.1 + m < π.length := by simp at hm; omega
          refine ⟨hm', Or.inl ?_⟩
          by_contra hA
          exact h ⟨hm', hA⟩)
      ⟨c.1 - b.1, by
        have hbc : b.1 < c.1 := G.tri.hbc
        have := c.2
        simp only [List.length_drop]; omega, by
        have hbc : b.1 < c.1 := G.tri.hbc
        rw [show b.1 + (c.1 - b.1) = c.1 by omega]
        exact ⟨⟨c.2, fun h => (G.inW _ h).2.2 rfl⟩, ⟨c.2, Or.inr (Or.inl rfl)⟩⟩⟩
    have hlen' : (Al π A b.1).length + (delIdx (D2 π A c d) b.1 (π.drop b.1)).length <
        π.length - b.1 := by
      simpa only [List.length_drop] using hlen
    simp only [List.length_append, List.length_take]
    omega

end Lemmas

/-! ### The forced-alternation lemma -/

variable {T : Task (Fin n)} {π : List (Action (Fin n))} {x : Fin n} {b c d : Fin π.length}

/-- **Forced alternation (M2).**  In a shortest plan of a `NoSelf` task, for three consecutive writes
`b < c < d` of `x`, some step of `R1 ∪ {b}` lies in the `Dep'`-past of `R2` (inside the window
`[b, d) \ {c}`).  In particular `R2` is nonempty. -/
theorem forced_alt (hNS : M2Delta.NoSelf T) (hsol : T.Solves π) (hlen : π.length = minLen T)
    (tri : Tri π x b c d) :
    ∃ i, (R1 π x b c i ∨ i = b) ∧ Past π x b c d i := by
  by_contra hcon
  push Not at hcon
  have hni := Bounds.shortest_plan_no_noop T hsol hlen
  have inW : ∀ i, Past π x b c d i → b < i ∧ i < d ∧ i ≠ c := by
    intro i hi
    have hi' := hi
    cases hi with
    | base h => exact ⟨lt_trans tri.hbc h.1, h.2.1, h.1.ne'⟩
    | dep hb hid hic _ _ =>
        refine ⟨lt_of_le_of_ne (by exact hb) (fun e => hcon i (Or.inr e.symm) hi'), hid, hic⟩
  have G : Good π x b c d (Past π x b c d) :=
    { tri := tri
      inW := inW
      r2 := fun j h => Past.base h
      r1 := by
        intro i hi hr
        by_contra hc
        obtain ⟨h1, h2, h3⟩ := inW i hi
        have : i < c := lt_of_le_of_ne (not_lt.mp hc) h3
        exact hcon i (Or.inl ⟨h1, this, hr⟩) hi
      clos := fun j i hj hjd hjc hdep hA => Past.dep hj hjd hjc hdep hA }
  obtain ⟨σ, hs, hl⟩ := exists_shorter hNS hsol hni G
  have := Witness.minLen_le hs
  omega

end ForcedAlt

end Strips11
