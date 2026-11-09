import Strips11.Bounds
import Strips11.GateTrack

/-!
  A POLYNOMIAL CLASS BOUND FOR A CYCLIC-`D` CLASS THAT CONTAINS `gateT`
  (swarm smw96ztbe, member m1, direction d4.)

  `2 * minLen T <= n * (n + 3)` for every `n`-variable task whose action set is the closed
  track (pure copies `(u,b) -> (u+1,b)` on the edges `0 .. n-2`) plus the three-action
  monotone gate on the closing edge `n-1 -> 0`.  Holds for EVERY initial state and EVERY
  goal that does not force `x 0 = false` together with `x (n-1) = true`.

  The proof is an explicit plan; no rank and no potential is used anywhere.

  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace Strips11
namespace M1Ring

open Strips11.Witness
open Strips11.Bounds

variable {n : ℕ}

/-- The copy action on the edge `u -> u+1`, carrying the value `b`. -/
def cpA (u : Fin (n - 1)) (b : Bool) : Action (Fin n) :=
  { pre := ⟨⟨u.val, by omega⟩, b⟩, eff := ⟨⟨u.val + 1, by omega⟩, b⟩ }

/-- The gate action `(n-1, false) -> (i0, c)`. -/
def gAd (i0 : Fin n) (c : Bool) : Action (Fin n) :=
  { pre := ⟨⟨n - 1, by have := i0.isLt; omega⟩, false⟩, eff := ⟨i0, c⟩ }

/-- The gate action `(n-1, true) -> (i0, true)`. -/
def gBd (i0 : Fin n) : Action (Fin n) :=
  { pre := ⟨⟨n - 1, by have := i0.isLt; omega⟩, true⟩, eff := ⟨i0, true⟩ }

/-- **The class**: the closed track with the three-action monotone gate. -/
structure RingClass (T : Task (Fin n)) (i0 : Fin n) : Prop where
  copy_mem : ∀ (u : Fin (n - 1)) (b : Bool), cpA u b ∈ T.acts
  gA_mem : ∀ c : Bool, gAd i0 c ∈ T.acts
  gB_mem : gBd i0 ∈ T.acts
  all_acts : ∀ a ∈ T.acts,
    (∃ (u : Fin (n - 1)) (b : Bool), a = cpA u b) ∨ a = gAd i0 false ∨
      a = gAd i0 true ∨ a = gBd i0

/-- The first position. -/
def ifst (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

/-- The last position. -/
def jtop (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

@[simp] theorem ifst_val (hn : 2 ≤ n) : (ifst hn).val = 0 := rfl

@[simp] theorem jtop_val (hn : 2 ≤ n) : (jtop hn).val = n - 1 := rfl

theorem ifst_ne_jtop (hn : 2 ≤ n) : ifst hn ≠ jtop hn := by
  intro h
  have hh := congrArg Fin.val h
  simp at hh
  omega

theorem pos_ext {i j : Fin n} (h : i.val = j.val) : i = j := Fin.ext h

/-! ### The value of a state after one step -/

theorem step_eff_val (s : State (Fin n)) (a : Action (Fin n)) : step s a a.eff.var = a.eff.val :=
  State.set_same s a.eff

theorem step_ne (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n} (h : v ≠ a.eff.var) :
    step s a v = s v := State.set_other s a.eff h

theorem run_append_one (s : State (Fin n)) (l : List (Action (Fin n))) (a : Action (Fin n)) :
    run s (l ++ [a]) = step (run s l) a := by
  rw [run_append]
  rfl

/-! ### `copyUp`: carry the value at position `0` up to position `p` -/

/-- The copies at the edges `0, 1, ..., p-1`, all carrying `b`. -/
def copyUp : (p : ℕ) → p ≤ n - 1 → Bool → List (Action (Fin n))
  | 0, _, _ => []
  | p + 1, hp, b => copyUp p (by omega) b ++ [cpA ⟨p, by omega⟩ b]

theorem copyUp_zero (hp : 0 ≤ n - 1) (b : Bool) : copyUp 0 hp b = [] := rfl

/-- Running `copyUp p` from a state whose position `0` is `b` makes positions `0 .. p` `b`. -/
theorem run_copyUp (hn : 2 ≤ n) (s : State (Fin n)) (b : Bool) (h0 : s (ifst hn) = b) :
    ∀ (p : ℕ) (hp : p ≤ n - 1),
      (∀ i : Fin n, i.val ≤ p → run s (copyUp p hp b) i = b) ∧
      (∀ i : Fin n, p < i.val → run s (copyUp p hp b) i = s i) := by
  intro p
  induction p with
  | zero =>
    intro hp
    constructor
    · intro i hi
      have hi0 : i = ifst hn := by
        apply pos_ext
        rw [ifst_val]
        omega
      rw [copyUp_zero, hi0]
      exact h0
    · intro i _
      rw [copyUp_zero]
      rfl
  | succ k ih =>
    intro hp
    have hkfin : k < n := by omega
    have hk : k ≤ n - 1 := by omega
    have hsucc : copyUp (k + 1) hp b = copyUp k hk b ++ [cpA (n := n) ⟨k, by omega⟩ b] := rfl
    obtain ⟨ih1, ih2⟩ := ih hk
    have heff : (cpA (n := n) ⟨k, by omega⟩ b).eff.var = ⟨k + 1, by omega⟩ := rfl
    constructor
    · intro i hi
      rw [hsucc, run_append_one]
      by_cases hik : i.val = k + 1
      · have hie : i = (cpA (n := n) ⟨k, by omega⟩ b).eff.var := by
          rw [heff]; exact pos_ext (by simp [hik])
        rw [hie, step_eff_val]
        rfl
      · have hne : i ≠ (cpA (n := n) ⟨k, by omega⟩ b).eff.var := by
          rw [heff]
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        rw [step_ne _ _ hne]
        exact ih1 i (by omega)
    · intro i hi
      have hne : i ≠ (cpA (n := n) ⟨k, by omega⟩ b).eff.var := by
        rw [heff]
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      rw [hsucc, run_append_one, step_ne _ _ hne]
      exact ih2 i (by omega)

/-- The `copyUp` list is valid. -/
theorem valid_copyUp (hn : 2 ≤ n) (T : Task (Fin n)) (hmem : ∀ (u : Fin (n - 1)) (b : Bool),
      cpA u b ∈ T.acts) (s : State (Fin n)) (b : Bool) (h0 : s (ifst hn) = b) :
    ∀ (p : ℕ) (hp : p ≤ n - 1), T.Valid s (copyUp p hp b) := by
  intro p
  induction p with
  | zero => intro hp; exact trivial
  | succ k ih =>
    intro hp
    have hkfin : k < n := by omega
    have hk : k ≤ n - 1 := by omega
    have hsucc : copyUp (k + 1) hp b = copyUp k hk b ++ [cpA (n := n) ⟨k, by omega⟩ b] := rfl
    rw [hsucc, valid_append]
    refine ⟨ih hk, hmem _ b, ?_, trivial⟩
    exact (run_copyUp hn s b h0 k hk).1 ⟨k, hkfin⟩ (le_refl k)

theorem length_copyUp : ∀ (p : ℕ) (hp : p ≤ n - 1) (b : Bool),
    (copyUp (n := n) p hp b).length = p := by
  intro p
  induction p with
  | zero => intro hp b; rfl
  | succ k ih =>
    intro hp b
    have hstep : copyUp (n := n) (k + 1) hp b =
        copyUp (n := n) k (by omega) b ++ [cpA (n := n) ⟨k, by omega⟩ b] := rfl
    rw [hstep, List.length_append, ih, List.length_singleton]

/-! ### `upCopies`: carry a `false` from position `m` up to position `n-1` -/

/-- The copies at the edges `m, m+1, ..., n-2`, all carrying `false`. -/
def upCopies : (k : ℕ) → (m : ℕ) → m + k = n - 1 → List (Action (Fin n))
  | 0, _, _ => []
  | k + 1, m, h => cpA (n := n) ⟨m, by omega⟩ false :: upCopies k (m + 1) (by omega)

theorem length_upCopies (k : ℕ) : ∀ (m : ℕ) (h : m + k = n - 1),
    (upCopies (n := n) k m h).length = k := by
  induction k with
  | zero => intro m h; rfl
  | succ k ih =>
    intro m h
    have hstep : upCopies (n := n) (k + 1) m h =
        cpA (n := n) ⟨m, by omega⟩ false :: upCopies (n := n) k (m + 1) (by omega) := rfl
    rw [hstep, List.length_cons, ih]

theorem run_upCopies (hn : 2 ≤ n) :
    ∀ (k : ℕ) (s : State (Fin n)) (m : ℕ) (h : m + k = n - 1) (hm : m < n),
      s ⟨m, hm⟩ = false →
      (∀ i : Fin n, m ≤ i.val → run s (upCopies k m h) i = false) ∧
      (∀ i : Fin n, i.val < m → run s (upCopies k m h) i = s i) := by
  intro k
  induction k with
  | zero =>
    intro s m h hm hs
    constructor
    · intro i hi
      rw [show upCopies (n := n) 0 m h = [] from rfl]
      have hie : i = ⟨m, hm⟩ := pos_ext (by simp; omega)
      rw [hie]
      exact hs
    · intro i _
      rw [show upCopies (n := n) 0 m h = [] from rfl]
      rfl
  | succ k ih =>
    intro s m h hm hs
    have hmk : m < n - 1 := by omega
    have hm1 : m + 1 < n := by omega
    have hstep : upCopies (n := n) (k + 1) m h =
        cpA (n := n) ⟨m, hmk⟩ false :: upCopies (n := n) k (m + 1) (by omega) := rfl
    have heff1 : (cpA (n := n) ⟨m, hmk⟩ false).eff.var = ⟨m + 1, hm1⟩ := rfl
    have hs1 : step s (cpA (n := n) ⟨m, hmk⟩ false) ⟨m + 1, hm1⟩ = false := by
      rw [← heff1]; exact step_eff_val s _
    obtain ⟨ih1, ih2⟩ := ih (step s (cpA (n := n) ⟨m, hmk⟩ false)) (m + 1) (by omega) hm1 hs1
    have hkey : run s (upCopies (n := n) (k + 1) m h) =
        run (step s (cpA (n := n) ⟨m, hmk⟩ false)) (upCopies (n := n) k (m + 1) (by omega)) := by
      rw [hstep]; rfl
    constructor
    · intro i hi
      rw [hkey]
      by_cases him : i.val = m
      · have hie : i = ⟨m, hm⟩ := pos_ext (by simp [him])
        have hlt : i.val < m + 1 := by omega
        rw [ih2 i hlt]
        have hne : i ≠ (cpA (n := n) ⟨m, hmk⟩ false).eff.var := by
          rw [heff1]; intro hh; have := congrArg Fin.val hh; simp at this; omega
        rw [step_ne _ _ hne, hie]
        exact hs
      · exact ih1 i (by omega)
    · intro i hi
      have hne : i ≠ (cpA (n := n) ⟨m, hmk⟩ false).eff.var := by
        rw [heff1]; intro hh; have := congrArg Fin.val hh; simp at this; omega
      rw [hkey, ih2 i (by omega), step_ne _ _ hne]

theorem valid_upCopies (hn : 2 ≤ n) (T : Task (Fin n))
    (hmem : ∀ (u : Fin (n - 1)) (b : Bool), cpA (n := n) u b ∈ T.acts) :
    ∀ (k : ℕ) (s : State (Fin n)) (m : ℕ) (h : m + k = n - 1) (hm : m < n),
      s ⟨m, hm⟩ = false → T.Valid s (upCopies k m h) := by
  intro k
  induction k with
  | zero => intro s m h hm hs; exact trivial
  | succ k ih =>
    intro s m h hm hs
    have hmk : m < n - 1 := by omega
    have hm1 : m + 1 < n := by omega
    have hstep : upCopies (n := n) (k + 1) m h =
        cpA (n := n) ⟨m, hmk⟩ false :: upCopies (n := n) k (m + 1) (by omega) := rfl
    rw [hstep]
    have heff1 : (cpA (n := n) ⟨m, hmk⟩ false).eff.var = ⟨m + 1, hm1⟩ := rfl
    have hs1 : step s (cpA (n := n) ⟨m, hmk⟩ false) ⟨m + 1, hm1⟩ = false := by
      rw [← heff1]; exact step_eff_val s _
    exact ⟨hmem _ false, hs, ih (step s (cpA (n := n) ⟨m, hmk⟩ false)) (m + 1) (by omega) hm1 hs1⟩

/-! ### One block: fire the gate, then copy up -/

/-- Fire the gate to write `U p` at position `0`, then copy it up to position `p`. -/
def wr (hn : 2 ≤ n) (U : Fin n → Bool) (p : ℕ) (hp : p ≤ n - 2) : List (Action (Fin n)) :=
  gAd (n := n) (ifst hn) (U ⟨p, by omega⟩) :: copyUp p (by omega) (U ⟨p, by omega⟩)

theorem run_wr (hn : 2 ≤ n) (U : Fin n → Bool) (s : State (Fin n)) (hlast : s (jtop hn) = false)
    (p : ℕ) (hp : p ≤ n - 2) :
    (∀ i : Fin n, i.val ≤ p → run s (wr hn U p hp) i = U ⟨p, by omega⟩) ∧
    (∀ i : Fin n, p < i.val → run s (wr hn U p hp) i = s i) ∧
    run s (wr hn U p hp) (jtop hn) = false := by
  have hpn : p < n := by omega
  have hb : (step s (gAd (n := n) (ifst hn) (U ⟨p, hpn⟩))) (ifst hn) = U ⟨p, hpn⟩ :=
    step_eff_val s _
  have hkey : run s (wr hn U p hp) =
      run (step s (gAd (n := n) (ifst hn) (U ⟨p, hpn⟩))) (copyUp p (by omega) (U ⟨p, hpn⟩)) := by
    rw [wr]; rfl
  obtain ⟨hc1, hc2⟩ := run_copyUp hn _ _ hb p (by omega)
  have heffG : (gAd (n := n) (ifst hn) (U ⟨p, hpn⟩)).eff.var = ifst hn := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [hkey]
    exact hc1 i hi
  · intro i hi
    rw [hkey, hc2 i hi]
    have hne : i ≠ (gAd (n := n) (ifst hn) (U ⟨p, hpn⟩)).eff.var := by
      rw [heffG]
      intro h
      have hz : i.val = 0 := by rw [h]; exact ifst_val hn
      omega
    exact step_ne _ _ hne
  · rw [hkey, hc2 (jtop hn) (by rw [jtop_val hn]; omega)]
    have hne : jtop hn ≠ (gAd (n := n) (ifst hn) (U ⟨p, hpn⟩)).eff.var := by
      rw [heffG]; exact fun h => ifst_ne_jtop hn h.symm
    rw [step_ne _ _ hne]
    exact hlast

theorem valid_wr (hn : 2 ≤ n) (T : Task (Fin n)) (hclass : RingClass T (ifst hn))
    (U : Fin n → Bool) (s : State (Fin n)) (hlast : s (jtop hn) = false)
    (p : ℕ) (hp : p ≤ n - 2) : T.Valid s (wr hn U p hp) := by
  have hpn : p < n := by omega
  rw [wr]
  have hb : (step s (gAd (n := n) (ifst hn) (U ⟨p, hpn⟩))) (ifst hn) = U ⟨p, hpn⟩ :=
    step_eff_val s _
  exact ⟨hclass.gA_mem _, hlast, valid_copyUp hn T hclass.copy_mem _ _ hb p (by omega)⟩

/-! ### The phase that writes positions `0 .. n-2` -/

/-- The blocks for `p, p-1, ..., 0`. -/
def blocks (hn : 2 ≤ n) (U : Fin n → Bool) : (p : ℕ) → p ≤ n - 2 → List (Action (Fin n))
  | 0, _ => wr hn U 0 (by omega)
  | p + 1, hp => wr hn U (p + 1) (by omega) ++ blocks hn U p (by omega)

theorem length_wr (hn : 2 ≤ n) (U : Fin n → Bool) (p : ℕ) (hp : p ≤ n - 2) :
    (wr hn U p hp).length = p + 1 := by
  rw [wr, List.length_cons, length_copyUp]

theorem length_blocks (hn : 2 ≤ n) (U : Fin n → Bool) :
    ∀ (p : ℕ) (hp : p ≤ n - 2), 2 * (blocks hn U p hp).length = (p + 1) * (p + 2) := by
  intro p
  induction p with
  | zero =>
    intro hp
    have hb : blocks hn U 0 hp = wr hn U 0 hp := rfl
    rw [hb, length_wr]
  | succ k ih =>
    intro hp
    have h0 : k ≤ n - 2 := by omega
    have hb : blocks hn U (k + 1) hp = wr hn U (k + 1) (by omega) ++ blocks hn U k (by omega) := rfl
    have hih : 2 * (blocks hn U k (by omega)).length = (k + 1) * (k + 2) := ih h0
    have hsub : blocks hn U k (by omega) = blocks hn U k h0 := by congr
    rw [hb, List.length_append, length_wr, hsub]
    have hexp : 2 * (k + 1 + 1 + (blocks hn U k h0).length)
        = 2 * (k + 1 + 1) + 2 * (blocks hn U k h0).length := by ring
    rw [hexp, hih]
    ring

theorem run_blocks (hn : 2 ≤ n) (U : Fin n → Bool) :
    ∀ (p : ℕ) (s : State (Fin n)), s (jtop hn) = false → ∀ (hp : p ≤ n - 2),
      (∀ i : Fin n, i.val ≤ p → run s (blocks hn U p hp) i = U i) ∧
      (∀ i : Fin n, p < i.val → run s (blocks hn U p hp) i = s i) ∧
      run s (blocks hn U p hp) (jtop hn) = false := by
  intro p
  induction p with
  | zero =>
    intro s hlast hp
    have hb : blocks hn U 0 hp = wr hn U 0 hp := rfl
    have h0n : (0 : ℕ) < n := by omega
    obtain ⟨hw1, hw2, hw3⟩ := run_wr hn U s hlast 0 hp
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [hb]
      have hie : i = ⟨0, h0n⟩ := pos_ext (by simp; omega)
      rw [hie, hw1 ⟨0, h0n⟩ (by omega)]
    · intro i hi; rw [hb]; exact hw2 i hi
    · rw [hb]; exact hw3
  | succ k ih =>
    intro s hlast hp
    have h0 : k ≤ n - 2 := by omega
    have hb : blocks hn U (k + 1) hp = wr hn U (k + 1) (by omega) ++ blocks hn U k (by omega) := rfl
    have hsub : blocks hn U k (by omega) = blocks hn U k h0 := by congr
    obtain ⟨hw1, hw2, hw3⟩ := run_wr hn U s hlast (k + 1) (by omega)
    obtain ⟨hb1, hb2, hb3⟩ := ih (run s (wr hn U (k + 1) (by omega))) hw3 h0
    have hkey : run s (blocks hn U (k + 1) hp) =
        run (run s (wr hn U (k + 1) (by omega))) (blocks hn U k (by omega)) := by
      rw [hb, run_append]
    rw [hsub] at hkey hb1 hb2 hb3
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [hkey]
      by_cases hik : i.val = k + 1
      · have hie : i = ⟨k + 1, by omega⟩ := pos_ext (by simp [hik])
        rw [hb2 i (by omega), hw1 i (by omega), hie]
      · rw [hb1 i (by omega)]
    · intro i hi
      rw [hkey, hb2 i (by omega)]
      exact hw2 i (by omega)
    · rw [hkey]; exact hb3

theorem valid_blocks (hn : 2 ≤ n) (T : Task (Fin n)) (hclass : RingClass T (ifst hn))
    (U : Fin n → Bool) :
    ∀ (p : ℕ) (s : State (Fin n)), s (jtop hn) = false → ∀ (hp : p ≤ n - 2),
      T.Valid s (blocks hn U p hp) := by
  intro p
  induction p with
  | zero => intro s hlast hp; rw [blocks]; exact valid_wr hn T hclass U s hlast 0 hp
  | succ k ih =>
    intro s hlast hp
    have h0 : k ≤ n - 2 := by omega
    have hb : blocks hn U (k + 1) hp = wr hn U (k + 1) (by omega) ++ blocks hn U k (by omega) := rfl
    have hsub : blocks hn U k (by omega) = blocks hn U k h0 := by congr
    obtain ⟨_, _, hw3⟩ := run_wr hn U s hlast (k + 1) (by omega)
    rw [hb, valid_append]
    refine ⟨valid_wr hn T hclass U s hlast (k + 1) (by omega), ?_⟩
    rw [← hsub]
    exact ih (run s (wr hn U (k + 1) (by omega))) hw3 h0

/-! ### The descending pass -/

/-- The copies at the edges `p, p-1, ..., 0`. -/
def passd (hn : 2 ≤ n) (U : Fin n → Bool) : (p : ℕ) → p ≤ n - 2 → List (Action (Fin n))
  | 0, _ => [cpA (n := n) ⟨0, by omega⟩ (U ⟨0, by omega⟩)]
  | p + 1, hp => cpA (n := n) ⟨p + 1, by omega⟩ (U ⟨p + 1, by omega⟩) ::
      passd hn U p (by omega)

theorem length_passd (hn : 2 ≤ n) (U : Fin n → Bool) :
    ∀ (p : ℕ) (hp : p ≤ n - 2), (passd hn U p hp).length = p + 1 := by
  intro p
  induction p with
  | zero => intro hp; rfl
  | succ k ih =>
    intro hp
    have hstep : passd hn U (k + 1) hp =
        cpA (n := n) ⟨k + 1, by omega⟩ (U ⟨k + 1, by omega⟩) ::
          passd hn U k (by omega) := rfl
    rw [hstep, List.length_cons, ih]

theorem run_passd (hn : 2 ≤ n) (U : Fin n → Bool) :
    ∀ (p : ℕ) (s : State (Fin n)), (∀ i : Fin n, i.val ≤ p + 1 → s i = U i) →
      ∀ (hp : p ≤ n - 2),
      (run s (passd hn U p hp) (ifst hn) = U (ifst hn)) ∧
      (∀ i : Fin n, 1 ≤ i.val → i.val ≤ p + 1 →
          run s (passd hn U p hp) i = U ⟨i.val - 1, by omega⟩) ∧
      (∀ i : Fin n, p + 1 < i.val → run s (passd hn U p hp) i = s i) := by
  intro p
  induction p with
  | zero =>
    intro s hU hp
    have heff : (cpA (n := n) ⟨0, by omega⟩ (U ⟨0, by omega⟩)).eff.var =
        ⟨1, by omega⟩ := rfl
    have hkey : run s (passd hn U 0 hp) =
        step s (cpA (n := n) ⟨0, by omega⟩ (U ⟨0, by omega⟩)) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hkey]
      have hne : ifst hn ≠ (cpA (n := n) ⟨0, by omega⟩ (U ⟨0, by omega⟩)).eff.var := by
        rw [heff]
        intro h
        have := congrArg Fin.val h
        simp [ifst_val] at this
      rw [step_ne _ _ hne]
      exact hU (ifst hn) (by rw [ifst_val]; omega)
    · intro i hi1 hi2
      rw [hkey]
      have hie : i = (cpA (n := n) ⟨0, by omega⟩ (U ⟨0, by omega⟩)).eff.var := by
        rw [heff]
        exact pos_ext (by simp; omega)
      rw [hie, step_eff_val]
      rfl
    · intro i hi
      rw [hkey]
      have hne : i ≠ (cpA (n := n) ⟨0, by omega⟩ (U ⟨0, by omega⟩)).eff.var := by
        rw [heff]
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      exact step_ne _ _ hne
  | succ k ih =>
    intro s hU hp
    have hk1 : k + 1 < n := by omega
    have hk2 : k + 2 < n := by omega
    have hsup : k + 1 < n - 1 := by omega
    have hkey : run s (passd hn U (k + 1) hp) =
        run (step s (cpA (n := n) ⟨k + 1, hsup⟩ (U ⟨k + 1, hk1⟩))) (passd hn U k (by omega)) := rfl
    have heffv : (cpA (n := n) ⟨k + 1, hsup⟩ (U ⟨k + 1, hk1⟩)).eff.var = ⟨k + 1 + 1, hk2⟩ := rfl
    have heffx : (cpA (n := n) ⟨k + 1, hsup⟩ (U ⟨k + 1, hk1⟩)).eff.val = U ⟨k + 1, hk1⟩ := rfl
    have hU' : ∀ i : Fin n, i.val ≤ k + 1 →
        step s (cpA (n := n) ⟨k + 1, hsup⟩ (U ⟨k + 1, hk1⟩)) i = U i := by
      intro i hi
      have hne : i ≠ (cpA (n := n) ⟨k + 1, hsup⟩ (U ⟨k + 1, hk1⟩)).eff.var := by
        rw [heffv]
        intro h
        have hc := congrArg Fin.val h
        simp at hc
        omega
      rw [step_ne _ _ hne]
      exact hU i (by omega)
    obtain ⟨ih1, ih2, ih3⟩ := ih _ hU' (by omega)
    refine ⟨ih1, ?_, ?_⟩
    · intro i hi1 hi2
      rw [hkey]
      by_cases hik : i.val = k + 2
      · have hstep2 : step s (cpA (n := n) ⟨k + 1, hsup⟩ (U ⟨k + 1, hk1⟩)) i
            = U ⟨k + 1, hk1⟩ := by
          have h2 : i = ⟨k + 2, hk2⟩ := pos_ext (by simp [hik])
          rw [h2]
          rw [show (⟨k + 2, hk2⟩ : Fin n) = (cpA (n := n) ⟨k + 1, hsup⟩ (U ⟨k + 1, hk1⟩)).eff.var
            from rfl, step_eff_val, heffx]
        rw [ih3 i (by omega), hstep2]
        exact congrArg U (pos_ext (by simp; omega))
      · exact ih2 i hi1 (by omega)
    · intro i hi
      rw [hkey, ih3 i (by omega)]
      have hne : i ≠ (cpA (n := n) ⟨k + 1, hsup⟩ (U ⟨k + 1, hk1⟩)).eff.var := by
        rw [heffv]
        intro h
        have hc := congrArg Fin.val h
        simp at hc
        omega
      exact step_ne _ _ hne

theorem valid_passd (hn : 2 ≤ n) (T : Task (Fin n))
    (hmem : ∀ (u : Fin (n - 1)) (b : Bool), cpA (n := n) u b ∈ T.acts)
    (U : Fin n → Bool) :
    ∀ (p : ℕ) (s : State (Fin n)), (∀ i : Fin n, i.val ≤ p + 1 → s i = U i) →
      ∀ (hp : p ≤ n - 2), T.Valid s (passd hn U p hp) := by
  intro p
  induction p with
  | zero =>
    intro s hU hp
    have heff : (cpA (n := n) ⟨0, by omega⟩ (U ⟨0, by omega⟩)).pre =
        (⟨⟨0, by omega⟩, U ⟨0, by omega⟩⟩ : Lit (Fin n)) := rfl
    refine ⟨hmem _ _, ?_, trivial⟩
    rw [heff]
    exact hU ⟨0, by omega⟩ (by simp)
  | succ k ih =>
    intro s hU hp
    have hkn : k < n := by omega
    have hstep : passd hn U (k + 1) hp =
        cpA (n := n) ⟨k + 1, by omega⟩ (U ⟨k + 1, by omega⟩) :: passd hn U k (by omega) := rfl
    rw [hstep]
    have hpre : s.Sat (cpA (n := n) ⟨k + 1, by omega⟩ (U ⟨k + 1, by omega⟩)).pre :=
      hU (⟨k + 1, by omega⟩ : Fin n) (by simp)
    refine ⟨hmem _ _, hpre, ?_⟩
    have hU' : ∀ i : Fin n, i.val ≤ k + 1 →
        step s (cpA (n := n) ⟨k + 1, by omega⟩ (U ⟨k + 1, by omega⟩)) i = U i := by
      intro i hi
      have heff : (cpA (n := n) ⟨k + 1, by omega⟩ (U ⟨k + 1, by omega⟩)).eff.var = ⟨k + 2, by omega⟩ := rfl
      have hne : i ≠ (cpA (n := n) ⟨k + 1, by omega⟩ (U ⟨k + 1, by omega⟩)).eff.var := by
        rw [heff]
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      rw [step_ne _ _ hne]
      exact hU i (by omega)
    exact ih _ hU' (by omega)

/-! ### The shifted goal, the final gate, and the plan -/

/-- The goal shifted down by one place, with the top position forced to `false`. -/
def shG (G : Fin n → Bool) : Fin n → Bool :=
  fun j => if h : j.val + 1 < n then G ⟨j.val + 1, h⟩ else false

theorem shG_top (hn : 2 ≤ n) (G : Fin n → Bool) : shG G (jtop hn) = false := by
  rw [shG, dif_neg (by rw [jtop_val hn]; omega)]

theorem shG_of_le (hn : 2 ≤ n) (G : Fin n → Bool) {j : Fin n} (hj : j.val ≤ n - 2) :
    shG G j = G ⟨j.val + 1, by omega⟩ := by
  rw [shG, dif_pos (by omega)]

theorem shG_prev (hn : 2 ≤ n) (G : Fin n → Bool) {i : Fin n} (hi : 1 ≤ i.val) :
    shG G (⟨i.val - 1, by omega⟩ : Fin n) = G i := by
  rw [shG, dif_pos (by simp only [Fin.val_mk]; omega)]
  refine congrArg G (Fin.ext ?_)
  show (i.val - 1) + 1 = i.val
  omega

theorem shG_ifst (hn : 2 ≤ n) (G : Fin n → Bool) :
    shG G (ifst hn) = G (⟨1, by omega⟩ : Fin n) := by
  rw [shG, dif_pos (by rw [ifst_val hn]; omega)]
  exact congrArg G (Fin.ext (by simp))

/-- The final gate firing. -/
def finAct (hn : 2 ≤ n) (G : Fin n → Bool) : Action (Fin n) :=
  if G (jtop hn) = false then gAd (n := n) (ifst hn) (G (ifst hn)) else gBd (n := n) (ifst hn)

/-- The whole plan, run from a state whose top position is `false`. -/
def mainPlan (hn : 2 ≤ n) (G : Fin n → Bool) : List (Action (Fin n)) :=
  blocks hn (shG G) (n - 2) (by omega) ++ passd hn (shG G) (n - 2) (by omega) ++ [finAct hn G]

theorem mainPlan_spec (hn : 2 ≤ n) (T : Task (Fin n)) (hclass : RingClass T (ifst hn))
    (G : Fin n → Bool)
    (hlic : G (ifst hn) = true ∨ (G (ifst hn) = false ∧ G (jtop hn) = false))
    (s : State (Fin n)) (hlast : s (jtop hn) = false) :
    T.Valid s (mainPlan hn G) ∧ ∀ i : Fin n, run s (mainPlan hn G) i = G i := by
  have hle : n - 2 ≤ n - 2 := le_rfl
  obtain ⟨hb1, hb2, hb3⟩ := run_blocks hn (shG G) (n - 2) s hlast hle
  set s1 : State (Fin n) := run s (blocks hn (shG G) (n - 2) hle) with hs1
  have hU : ∀ i : Fin n, i.val ≤ (n - 2) + 1 → s1 i = shG G i := by
    intro i hi
    by_cases hic : i.val ≤ n - 2
    · exact hb1 i hic
    · have hie : i = jtop hn := pos_ext (by rw [jtop_val hn]; omega)
      rw [hie, hb3, shG_top hn G]
  obtain ⟨hp1, hp2, hp3⟩ := run_passd hn (shG G) (n - 2) s1 hU hle
  set s2 : State (Fin n) := run s1 (passd hn (shG G) (n - 2) hle) with hs2
  have htop2 : s2 (jtop hn) = G (jtop hn) := by
    have h1 : 1 ≤ (jtop hn).val := by rw [jtop_val hn]; omega
    have h2 : (jtop hn).val ≤ (n - 2) + 1 := by rw [jtop_val hn]; omega
    have h3 : (jtop hn).val - 1 ≤ n - 2 := by rw [jtop_val hn]; omega
    rw [hp2 (jtop hn) h1 h2, shG_prev hn G h1]
  have hval2 : ∀ i : Fin n, i ≠ ifst hn → s2 i = G i := by
    intro i hi
    have hne0 : i.val ≠ 0 := by
      intro h0
      exact hi (pos_ext (by rw [ifst_val hn]; omega))
    have hi1 : 1 ≤ i.val := by omega
    have hi2 : i.val ≤ (n - 2) + 1 := by have := i.isLt; omega
    have h3 : i.val - 1 ≤ n - 2 := by omega
    rw [hp2 i hi1 hi2, shG_prev hn G hi1]
  set a : Action (Fin n) := finAct hn G with ha
  have hact_mem : a ∈ T.acts := by
    rw [ha, finAct]
    by_cases hG : G (jtop hn) = false
    · rw [if_pos hG]; exact hclass.gA_mem _
    · rw [if_neg hG]; exact hclass.gB_mem
  have hpre : s2.Sat a.pre := by
    rw [ha, finAct]
    by_cases hG : G (jtop hn) = false
    · rw [if_pos hG]
      show s2 (jtop hn) = false
      rw [htop2]; exact hG
    · rw [if_neg hG]
      show s2 (jtop hn) = true
      rw [htop2]
      cases hg : G (jtop hn) <;> simp_all
  have heffvar : a.eff.var = ifst hn := by
    rw [ha, finAct]
    by_cases hG : G (jtop hn) = false
    · rw [if_pos hG]; rfl
    · rw [if_neg hG]; rfl
  have heffval : a.eff.val = G (ifst hn) := by
    rw [ha, finAct]
    by_cases hG : G (jtop hn) = false
    · rw [if_pos hG]; rfl
    · rw [if_neg hG]
      have hthis : G (ifst hn) = true := by
        rcases hlic with h | ⟨h, h2⟩
        · exact h
        · exact absurd h2 hG
      simp only [gBd]
      have : G (ifst hn) = true := by
        rcases hlic with h | ⟨h, h2⟩
        · exact h
        · exact absurd h2 hG
      rw [this]
  have hsplit : run s (mainPlan hn G) = step s2 a := by
    rw [mainPlan, ha, run_append, run_append, hs2, hs1]
    rfl
  have hrun : ∀ i : Fin n, run s (mainPlan hn G) i = G i := by
    intro i
    rw [hsplit]
    by_cases hi : i = ifst hn
    · rw [hi, ← heffvar, step_eff_val, heffval, heffvar]
    · rw [step_ne _ _ (by rw [heffvar]; exact hi), hval2 i hi]
  refine ⟨?_, hrun⟩
  have hbV : T.Valid s (blocks hn (shG G) (n - 2) hle) :=
    valid_blocks hn T hclass (shG G) (n - 2) s hlast hle
  have hpV : T.Valid (run s (blocks hn (shG G) (n - 2) hle)) (passd hn (shG G) (n - 2) hle) := by
    show T.Valid s1 (passd hn (shG G) (n - 2) hle)
    exact valid_passd hn T hclass.copy_mem (shG G) (n - 2) s1 hU hle
  have hfV : T.Valid (run (run s (blocks hn (shG G) (n - 2) hle)) (passd hn (shG G) (n - 2) hle))
      [finAct hn G] := by
    show T.Valid s2 [a]
    exact ⟨hact_mem, hpre, trivial⟩
  rw [mainPlan, valid_append, valid_append]
  have hfpre : (run s (blocks hn (shG G) (n - 2) hle ++ passd hn (shG G) (n - 2) hle)).Sat
      (finAct hn G).pre := by
    rw [run_append]
    exact hfV.2.1
  exact ⟨⟨hbV, hpV⟩, hfV.1, hfpre, trivial⟩

/-! ### The initial state is all-true: nothing can be done, so nothing need be -/

theorem run_of_all_true (hn : 2 ≤ n) (T : Task (Fin n)) (hclass : RingClass T (ifst hn))
    {s : State (Fin n)} (hs : ∀ i : Fin n, s i = true) :
    ∀ (π : List (Action (Fin n))), T.Valid s π → ∀ i : Fin n, run s π i = true := by
  intro π
  induction π with
  | nil => intro _ i; exact hs i
  | cons a t ih =>
    intro hv i
    obtain ⟨ha, hsat, ht⟩ := hv
    have hstep : step s a = s := by
      rcases hclass.all_acts a ha with ⟨u, b, rfl⟩ | rfl | rfl | rfl
      · have hb : b = true := by
          have h1 : s (⟨u.val, by omega⟩ : Fin n) = b := hsat
          rw [hs] at h1
          exact h1.symm
        refine State.set_eq_self ?_
        show s (⟨u.val + 1, by omega⟩ : Fin n) = b
        rw [hs, hb]
      · exfalso
        have h1 : s (jtop hn) = false := hsat
        rw [hs] at h1
        exact Bool.noConfusion h1
      · refine State.set_eq_self ?_
        show s (ifst hn) = true
        exact hs _
      · refine State.set_eq_self ?_
        show s (ifst hn) = true
        exact hs _
    rw [hstep] at ht
    rw [show run s (a :: t) = run (step s a) t from rfl, hstep]
    exact ih ht i

/-! ### The class bound -/

theorem arith_key (hn : 2 ≤ n) : (n - 1) * n + 4 * n = n * (n + 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : (m + 1 - 1) * (m + 1) = m * (m + 1) := by rw [Nat.add_sub_cancel]
  rw [h1]
  ring

/-- **A polynomial class bound for a cyclic-`D` class containing `gateT`.**
Every task whose action set is the closed track with the three-action monotone gate on the
closing edge, and whose goal does not force `x 0 = false` together with `x (n-1) = true`,
has a solving plan of length at most `n(n+3)/2`. -/
theorem minLen_le_ringClass (hn : 2 ≤ n) (T : Task (Fin n))
    (hclass : RingClass T (ifst hn))
    (hgoal : ¬ ((⟨ifst hn, false⟩ : Lit (Fin n)) ∈ T.goal ∧
      (⟨jtop hn, true⟩ : Lit (Fin n)) ∈ T.goal))
    (hsol : T.Solvable) : 2 * minLen T + 2 ≤ n * (n + 3) := by
  classical
  obtain ⟨π₀, hπ₀v, hπ₀g⟩ := hsol
  set s₀ : State (Fin n) := run T.init π₀ with hs₀
  have hcons := Task.goal_consistent (T := T) (s := s₀) hπ₀g
  have hGex : ∃ G : Fin n → Bool, (∀ l ∈ T.goal, G l.var = l.val) ∧
      (G (ifst hn) = true ∨ (G (ifst hn) = false ∧ G (jtop hn) = false)) := by
    by_cases hc : (⟨ifst hn, false⟩ : Lit (Fin n)) ∈ T.goal
    · have hnt : (⟨jtop hn, true⟩ : Lit (Fin n)) ∉ T.goal := fun h => hgoal ⟨hc, h⟩
      refine ⟨fun i => if i = ifst hn ∨ i = jtop hn then false else s₀ i, ?_,
        Or.inr ⟨by simp, by simp⟩⟩
      intro l hl
      obtain ⟨v, b⟩ := l
      by_cases h1 : v = ifst hn
      · subst h1
        have h2 : b = false := hcons (ifst hn) b false hl hc
        simp [h2]
      · by_cases h2 : v = jtop hn
        · subst h2
          have h3 : b = false := by
            cases b
            · rfl
            · exact absurd hl hnt
          simp [h1, h3]
        · simp [h1, h2]
          exact hπ₀g ⟨v, b⟩ hl
    · refine ⟨fun i => if i = ifst hn then true else s₀ i, ?_, Or.inl (by simp)⟩
      intro l hl
      obtain ⟨v, b⟩ := l
      by_cases h1 : v = ifst hn
      · subst h1
        have h2 : b = true := by
          cases b
          · exact absurd hl hc
          · rfl
        simp [h2]
      · simp [h1]
        exact hπ₀g ⟨v, b⟩ hl
  obtain ⟨G, hGsat, hGlic⟩ := hGex
  have hbl : 2 * (blocks hn (shG G) (n - 2) (by omega)).length = (n - 1) * n := by
    have h := length_blocks hn (shG G) (n - 2) (by omega)
    have e1 : n - 2 + 1 = n - 1 := by omega
    have e2 : n - 2 + 2 = n := by omega
    rw [h, e1, e2]
  have hpa : (passd hn (shG G) (n - 2) (by omega)).length = n - 1 := by
    have h := length_passd hn (shG G) (n - 2) (by omega)
    rw [h]
    omega
  have hplanlen : (mainPlan hn G).length =
      (blocks hn (shG G) (n - 2) (by omega)).length + (n - 1) + 1 := by
    rw [mainPlan, List.length_append, List.length_append, List.length_singleton, hpa]
  by_cases hlast : T.init (jtop hn) = false
  · have hspec := mainPlan_spec hn T hclass G hGlic T.init hlast
    have hsolves : T.Solves (mainPlan hn G) :=
      ⟨hspec.1, fun l hl => by
        have hh : run T.init (mainPlan hn G) l.var = G l.var := hspec.2 l.var
        show run T.init (mainPlan hn G) l.var = l.val
        rw [hh]
        exact hGsat l hl⟩
    have h1 := minLen_le hsolves
    have hkey := arith_key hn
    omega
  · by_cases hex : ∃ q : Fin n, T.init q = false
    · obtain ⟨q, hq⟩ := hex
      have hqtop : q ≠ jtop hn := by
        intro h
        have h2 : T.init (jtop hn) = false := by rw [← h]; exact hq
        exact hlast h2
      have hqm : q.val ≤ n - 2 := by
        rcases Nat.lt_or_ge q.val (n - 1) with h | h
        · omega
        · exfalso
          exact hqtop (pos_ext (by rw [jtop_val hn]; omega))
      have hsum : q.val + (n - 1 - q.val) = n - 1 := by omega
      have hboot := (run_upCopies hn (n - 1 - q.val) T.init q.val hsum q.isLt hq).1
      have h1top : run T.init (upCopies (n - 1 - q.val) q.val hsum) (jtop hn) = false := by
        apply hboot
        rw [jtop_val hn]; omega
      have hspec := mainPlan_spec hn T hclass G hGlic _ h1top
      have hbv : T.Valid T.init (upCopies (n - 1 - q.val) q.val hsum) :=
        valid_upCopies hn T hclass.copy_mem (n - 1 - q.val) T.init q.val hsum q.isLt hq
      have hsolves : T.Solves (upCopies (n - 1 - q.val) q.val hsum ++ mainPlan hn G) := by
        refine ⟨?_, ?_⟩
        · rw [valid_append]; exact ⟨hbv, hspec.1⟩
        · intro l hl
          have hh : run (run T.init (upCopies (n - 1 - q.val) q.val hsum)) (mainPlan hn G) l.var
              = G l.var := hspec.2 l.var
          rw [run_append]
          show run (run T.init (upCopies (n - 1 - q.val) q.val hsum)) (mainPlan hn G) l.var = l.val
          rw [hh]
          exact hGsat l hl
      have h1 := minLen_le hsolves
      have hbootlen : (upCopies (n - 1 - q.val) q.val hsum).length = n - 1 - q.val :=
        length_upCopies (n := n) (n - 1 - q.val) q.val hsum
      have hlen : (upCopies (n - 1 - q.val) q.val hsum ++ mainPlan hn G).length
          = (n - 1 - q.val) + ((blocks hn (shG G) (n - 2) (by omega)).length + (n - 1) + 1) := by
        rw [List.length_append, hbootlen, hplanlen]
      have hkey := arith_key hn
      omega
    · have hall : ∀ q : Fin n, T.init q = true := by
        intro q
        cases h : T.init q
        · exact absurd ⟨q, h⟩ hex
        · rfl
      have hrun := run_of_all_true hn T hclass hall π₀ hπ₀v
      have hsolv : T.Solves [] := ⟨trivial, fun l hl => by
        have h1 := hπ₀g l hl
        have h2 : run T.init π₀ l.var = true := hrun l.var
        have h3 : l.val = true := by
          have e : run T.init π₀ l.var = l.val := h1
          rw [h2] at e
          exact e.symm
        show T.init l.var = l.val
        rw [hall l.var, h3]⟩
      have h0 : minLen T = 0 := by
        have h1 := minLen_le hsolv
        simpa using h1
      have h2 : 2 ≤ n * (n + 3) := by
        have h3 : n * 1 ≤ n * (n + 3) := Nat.mul_le_mul_left n (by omega)
        have h4 : 2 ≤ n * 1 := by simpa using hn
        exact le_trans h4 h3
      rw [h0]
      simpa using h2

/-! ### `gateT` is an instance -/

theorem gateT_mem_ringClass (L : ℕ) (hL : 1 ≤ L) :
    RingClass (M4Gate.gateT L) (ifst (n := L + 1) (by omega)) := by
  have hn : 2 ≤ L + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u b
    exact M4Gate.cp_mem L u b
  · intro c
    cases c
    · exact M4Gate.gw_mem L false
    · exact M4Gate.gw_mem L true
  · exact M4Gate.gcopy_mem L
  · intro a ha
    have ha' : a ∈ M4Gate.acts L := ha
    rw [M4Gate.acts] at ha'
    rcases Finset.mem_union.mp ha' with h | h
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h
      obtain ⟨u, b⟩ := p
      exact Or.inl ⟨u, b, hp.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

theorem gateT_goal_ok (L : ℕ) (hL : 1 ≤ L) :
    ¬ ((⟨ifst (n := L + 1) (by omega), false⟩ : Lit (Fin (L + 1))) ∈ (M4Gate.gateT L).goal ∧
      (⟨jtop (n := L + 1) (by omega), true⟩ : Lit (Fin (L + 1))) ∈ (M4Gate.gateT L).goal) := by
  have hn : 2 ≤ L + 1 := by omega
  rintro ⟨h1, -⟩
  have h1' : (⟨ifst (n := L + 1) hn, false⟩ : Lit (Fin (L + 1))) ∈ M4Gate.ggoal L := h1
  rw [M4Gate.mem_ggoal] at h1'
  have hv : (ifst (n := L + 1) hn).val = 0 := ifst_val hn
  simp [M4Gate.gtgt, hv] at h1'

/-- **The class bound instantiated at `gateT`**, independently of `GateExact`'s exact law:
`minLen (gateT L) <= (L+1)(L+4)/2`. -/
theorem gateT_bound (L : ℕ) (hL : 1 ≤ L) :
    2 * minLen (M4Gate.gateT L) + 2 ≤ (L + 1) * (L + 4) := by
  have hn : 2 ≤ L + 1 := by omega
  have h := minLen_le_ringClass hn (M4Gate.gateT L) (gateT_mem_ringClass L hL)
    (gateT_goal_ok L hL) (M4Gate.gateT_solvable L hL)
  simpa using h

end M1Ring
end Strips11




#check @Strips11.M1Ring.minLen_le_ringClass
#check @Strips11.M1Ring.gateT_bound
#check @Strips11.M1Ring.RingClass
#print axioms Strips11.M1Ring.minLen_le_ringClass
#print axioms Strips11.M1Ring.gateT_bound
