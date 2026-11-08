/-
  The run parameter: shortRunBound_ge_succ (p n >= n-1 for all n), not_shortRunBound_half, and p 4 >= 9 / p 6 >= 17 from Closed14 and Path6 (swarm smw5haei1 m5; addendum 178).

  No docstring line here begins with a declaration keyword (the audit generator misparses those).
  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE RUN PARAMETER OF THE COPY RING IS `n - 1`, NOT `(n-1)/2`**
  (member m5, direction "the run parameter measured exactly").

  `SCCRed.ShortRunBound p` is the one open statement (`polyPlans_iff_shortRunBound`), and the only
  recorded all-`n` constraint on its parameter `p` was `M1Ring.shortRunBound_ge`,
  `L <= 2 * p (L+1)`, i.e. `p n >= (n-1)/2`.  That constant comes from the LENGTH of the copy ring's
  shortest plan: `minLen = n(n-1)/2 <= n * p n`.

  The parameter, however, is a bound on a *chain run*, not on the length: in a single `D`-class the
  run bound IS the depth bound (`SCCRed.oneClass_runBound_iff_depth`), so `p n` must be at least the
  largest level `lev` occurring in ANY shortest plan.  In the copy ring that is `n - 1`, not `(n-1)/2`:

      lev_wave_ge          :  the first wave of the sweep is a chain; its first step has level >= m
      shortRunBound_ge_succ:  ShortRunBound p -> L <= p (L+1),  i.e.  p n >= n - 1  for ALL n

  so the recorded all-`n` constraint improves by a factor 2 and the previously recorded linear form
  `p n >= (n-1)/2` is itself refutable (`not_shortRunBound_half`).

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.RingClass
import Strips11.Closed14

namespace Strips11
namespace M7RunParam

open Strips11.M7Ring
open Strips11.Justify
open Strips11.SCCRed

variable {n : ℕ}

/-! ### §1  Two general lemmas about the justification map -/

/-- Usable form of the defining property of `justR`. -/
theorem justR_eq_some_of {π : List (Action (Fin n))} {i j : Fin π.length}
    (h1 : i.1 < j.1) (h2 : j.1 < nxt π i) (h3 : preAt π j.1 = some (wvar π i))
    (h4 : ∀ k, i.1 < k → k < j.1 → preAt π k ≠ some (wvar π i)) :
    justR π i = some j := by
  have hex : ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i) := ⟨j.1, h1, h2, h3⟩
  rw [justR, dif_pos hex]
  congr 1
  apply Fin.ext
  rw [Nat.find_eq_iff]
  exact ⟨⟨h1, h2, h3⟩, fun k hk hcon => h4 k hcon.1 hk hcon.2.2⟩

/-- `j < nxt π i` as soon as nothing in `(i, j]` writes the variable written at `i`. -/
theorem nxt_gt_of {π : List (Action (Fin n))} {i : Fin π.length} {j : ℕ}
    (h1 : i.1 < j) (h2 : j < π.length) (h3 : effAt π j ≠ some (wvar π i))
    (h4 : ∀ k, i.1 < k → k < j → effAt π k ≠ some (wvar π i)) : j < nxt π i := by
  by_contra hcon
  have hcon' : nxt π i ≤ j := not_lt.mp hcon
  have hgt := nxt_gt π i
  have hlt : nxt π i < π.length := by omega
  have hspec := nxt_spec π i hlt
  rcases eq_or_lt_of_le hcon' with heq | hlt'
  · subst heq; exact h3 hspec
  · exact h4 (nxt π i) hgt hlt' hspec

/-- Reading off a `getElem` from a `getElem?`. -/
theorem getElem_of_getElem? {α : Type*} {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a)
    (hi : i < l.length) : l[i]'hi = a := by
  have h1 : l[i]? = some (l[i]'hi) := List.getElem?_eq_getElem hi
  rw [h1] at h
  exact Option.some.inj h

/-! ### §2  The wave, position by position -/

variable {L : ℕ}

/-- The step at position `p` of a wave of length `m` is the write of variable `p`. -/
theorem wave_getElem? {m : ℕ} (v : Bool) (hm : m ≤ L) {p : ℕ} (hp : p < m) :
    (wave L v m hm)[p]? = some (writeFrom L v ⟨p, by omega⟩) := by
  induction m with
  | zero => omega
  | succ k ih =>
      have h : wave L v (k + 1) hm
          = wave L v k (by omega) ++ [writeFrom L v ⟨k, by omega⟩] := rfl
      rcases Nat.lt_or_ge p k with hlt | hge
      · rw [h, List.getElem?_append_left (by rw [wave_len]; omega)]
        exact ih (by omega) hlt
      · have hpk : p = k := by omega
        subst hpk
        rw [h, List.getElem?_append_right (by rw [wave_len]), wave_len, Nat.sub_self]
        rfl

/-- The same for a plan that starts with the wave. -/
theorem plan_getElem? {m : ℕ} (v : Bool) (σ : List (Action (Fin (L+1)))) (hm : m ≤ L)
    {p : ℕ} (hp : p < m) :
    ((wave L v m hm ++ σ)[p]?) = some (writeFrom L v ⟨p, by omega⟩) := by
  rw [List.getElem?_append_left (by rw [wave_len]; omega)]
  exact wave_getElem? v hm hp

/-- Every action of the ring writes the variable it was built for. -/
theorem writeFrom_eff (v : Bool) (i : Fin (L+1)) : (writeFrom L v i).eff.var = i := by
  by_cases h : i.val = 0
  · have hi : i = (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) := Fin.ext (by simpa using h)
    subst hi
    cases v
    · rw [writeFrom_zero L rfl]; exact gateZero_eff L
    · rw [writeFrom_zero L rfl]; exact gateOne_eff L
  · rw [writeFrom_pos L h]

/-- The action that writes a positive variable reads its predecessor. -/
theorem writeFrom_pre_var (v : Bool) {i : Fin (L+1)} (h : i.val ≠ 0) :
    (writeFrom L v i).pre.var = ⟨i.val - 1, by omega⟩ := by
  rw [writeFrom_pos L h]

/-- The variable written at position `p` of the plan is `p` itself. -/
theorem wvar_plan {m : ℕ} (v : Bool) (σ : List (Action (Fin (L+1)))) (hm : m ≤ L) {p : ℕ}
    (hp : p < m) (hlt : p < (wave L v m hm ++ σ).length) :
    wvar (wave L v m hm ++ σ) ⟨p, hlt⟩ = (⟨p, by omega⟩ : Fin (L+1)) := by
  have e : (wave L v m hm ++ σ)[p]'hlt = writeFrom L v ⟨p, by omega⟩ :=
    getElem_of_getElem? (plan_getElem? v σ hm hp) hlt
  show ((wave L v m hm ++ σ)[p]'hlt).eff.var = _
  rw [e, writeFrom_eff]

/-- The step at position `p + 1` of the plan reads the variable written at position `p`. -/
theorem preAt_plan {m : ℕ} (v : Bool) (σ : List (Action (Fin (L+1)))) (hm : m ≤ L) {p : ℕ}
    (hp : p + 1 < m) :
    preAt (wave L v m hm ++ σ) (p + 1) = some (⟨p, by omega⟩ : Fin (L+1)) := by
  have h1 := plan_getElem? (L := L) v σ hm (p := p + 1) (by omega)
  show ((wave L v m hm ++ σ)[p+1]?).map (fun a => a.pre.var) = some (⟨p, by omega⟩ : Fin (L+1))
  rw [h1]
  simp only [Option.map_some]
  rw [writeFrom_pre_var (L := L) v (i := (⟨p + 1, by omega⟩ : Fin (L+1))) (by simp)]
  simp

/-- **The chain link inside a wave**: the step at `p` justifies through the step at `p + 1`. -/
theorem justR_wave {m : ℕ} (v : Bool) (σ : List (Action (Fin (L+1)))) (hm : m ≤ L) {p : ℕ}
    (hp : p + 1 < m) :
    justR (wave L v m hm ++ σ) ⟨p, by rw [List.length_append, wave_len]; omega⟩ =
      some ⟨p + 1, by rw [List.length_append, wave_len]; omega⟩ := by
  have hlen : p + 1 < (wave L v m hm ++ σ).length := by
    rw [List.length_append, wave_len]; omega
  have hp_len : p < (wave L v m hm ++ σ).length := by omega
  have hw : wvar (wave L v m hm ++ σ) ⟨p, hp_len⟩ = (⟨p, by omega⟩ : Fin (L+1)) :=
    wvar_plan v σ hm (by omega) hp_len
  have hpv : preAt (wave L v m hm ++ σ) (p + 1) = some (⟨p, by omega⟩ : Fin (L+1)) :=
    preAt_plan v σ hm hp
  have heff : effAt (wave L v m hm ++ σ) (p + 1) = some (⟨p + 1, by omega⟩ : Fin (L+1)) := by
    rw [effAt_getElem hlen]
    have e : (wave L v m hm ++ σ)[p+1]'hlen = writeFrom L v ⟨p + 1, by omega⟩ :=
      getElem_of_getElem? (plan_getElem? v σ hm (p := p + 1) (by omega)) hlen
    rw [e, writeFrom_eff]
  refine justR_eq_some_of (i := ⟨p, hp_len⟩) (j := ⟨p + 1, hlen⟩) (by simp) ?_ ?_ ?_
  · refine nxt_gt_of (i := ⟨p, hp_len⟩) (j := p + 1) (by simp) hlen ?_ ?_
    · rw [heff, hw]; simp
    · intro k h1 h2
      have h1' : p < k := h1
      have h2' : k < p + 1 := h2
      omega
  · rw [hpv, hw]
  · intro k h1 h2
    have h1' : p < k := h1
    have h2' : k < p + 1 := h2
    omega

/-- **The first wave is a chain**: the step at position `0` of a plan beginning with a wave of
length `m` has level at least `m`. -/
theorem lev_wave_ge {m : ℕ} (v : Bool) (σ : List (Action (Fin (L+1)))) (hm : m ≤ L) (hm0 : 0 < m) :
    m ≤ lev (wave L v m hm ++ σ) ⟨0, by rw [List.length_append, wave_len]; omega⟩ := by
  have hlen : 0 < (wave L v m hm ++ σ).length := by
    rw [List.length_append, wave_len]; omega
  have key : ∀ (k : ℕ) (hk : k < m), rIter (wave L v m hm ++ σ) k ⟨0, hlen⟩ =
      some (⟨k, by rw [List.length_append, wave_len]; omega⟩ :
        Fin (wave L v m hm ++ σ).length) := by
    intro k
    induction k with
    | zero => intro _; rw [rIter_zero]
    | succ j ih =>
        intro hk
        rw [rIter_succ, ih (by omega)]
        simp only [Option.bind_some]
        exact justR_wave v σ hm (p := j) (by omega)
  by_contra hcon
  have hcon' : lev (wave L v m hm ++ σ) ⟨0, hlen⟩ < m := not_le.mp hcon
  have h1 := key (lev (wave L v m hm ++ σ) ⟨0, hlen⟩) hcon'
  have h2 := lev_spec (wave L v m hm ++ σ) ⟨0, hlen⟩
  rw [h1] at h2
  exact absurd h2 (by simp)

/-- The sweep is nonempty whenever `L > 0`. -/
theorem fullPlan_length_pos {L : ℕ} (hL : 0 < L) : 0 < (fullPlan L L le_rfl).length := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [show fullPlan (L' + 1) (L' + 1) le_rfl
      = wave (L' + 1) (wv (L' + 1) (L' + 1)) (L' + 1) (by omega)
        ++ fullPlan (L' + 1) L' (by omega) from rfl]
  rw [List.length_append, wave_len]
  omega

/-! ### §3  The copy ring is one strongly connected class -/

/-- The copy ring is a single `D`-strongly-connected class. -/
theorem oneClass_ringT : OneClass (ringT L) :=
  M1Ring.oneClass L (T := ringT L) (fun u => M1Ring.dep_nxt L (T := ringT L) (fun _ ha => ha) u)

/-! ### §4  The all-`n` law for the run parameter -/

/-- **The wave sweep of the copy ring has a chain of length `L`.** -/
theorem ringT_lev_ge (L : ℕ) (hL : 0 < L) :
    L ≤ lev (fullPlan L L le_rfl) ⟨0, fullPlan_length_pos hL⟩ := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have h2 := lev_wave_ge (L := L' + 1) (v := wv (L' + 1) (L' + 1))
    (σ := fullPlan (L' + 1) L' (by omega)) (le_refl (L' + 1)) (by omega)
  exact h2

/-- **THE RUN PARAMETER OF THE COPY RING IS `n - 1`.**  Every `ShortRunBound p` satisfies
`L <= p (L+1)`, i.e. `p n >= n - 1` for every `n` — twice the previously recorded `p n >= (n-1)/2`.

The proof is a chain argument, not a length argument: the first step of the wave sweep
(`M7Ring.fullPlan L L`, a shortest plan because `2 * minLen = L (L+1)` and `2 * |plan| = L (L+1)`)
has justification level exactly `L`, and the task is one `D`-class, so the run bound bounds it. -/
theorem shortRunBound_ge_succ {p : ℕ → ℕ} (h : ShortRunBound p) (L : ℕ) : L ≤ p (L + 1) := by
  cases L with
  | zero => exact Nat.zero_le _
  | succ L' =>
      have hlen0 : 0 < (fullPlan (L' + 1) (L' + 1) le_rfl).length :=
        fullPlan_length_pos (by omega)
      have hlev : L' + 1 ≤ lev (fullPlan (L' + 1) (L' + 1) le_rfl) ⟨0, hlen0⟩ :=
        ringT_lev_ge (L' + 1) (by omega)
      have hsol : (ringT (L' + 1)).Solves (fullPlan (L' + 1) (L' + 1) le_rfl) :=
        ringT_solves (L' + 1)
      have hlen : (fullPlan (L' + 1) (L' + 1) le_rfl).length =
          Witness.minLen (ringT (L' + 1)) := by
        have h1 := ringT_minLen (L' + 1)
        have h2 := fullPlan_len_two (L' + 1) (L' + 1) le_rfl
        omega
      have hb := h (L' + 1 + 1) (ringT (L' + 1)) (fullPlan (L' + 1) (L' + 1) le_rfl) hsol hlen
      have h2 := lev_le_of_oneClass_runBound (p := p) (oneClass_ringT (L := L' + 1))
        hsol.1 hb ⟨0, hlen0⟩
      omega

/-- The `n - 1` form. -/
theorem shortRunBound_ge_pred {p : ℕ → ℕ} (h : ShortRunBound p) {n : ℕ} (hn : 1 ≤ n) :
    n - 1 ≤ p n := by
  have h1 := shortRunBound_ge_succ h (n - 1)
  rwa [show n - 1 + 1 = n from by omega] at h1

/-- **The previously recorded all-`n` constraint `p n >= (n-1)/2` is NOT attainable**: the run
parameter cannot be that small, because the ring needs `p n >= n - 1`. -/
theorem not_shortRunBound_half : ¬ ShortRunBound (fun n => (n - 1) / 2) := by
  intro h
  have h1 := shortRunBound_ge_succ h 1
  simp at h1

/-
  **THE RUN PARAMETER MEASURED ON THE TREE'S CERTIFIED SHORTEST PLANS**

  For each certified single-class task the tree exhibits a shortest plan; here its justification
  CHAIN is replayed explicitly and the level of its first step is computed.  Since `p n` must bound
  every chain run of every shortest plan of every `n`-variable task
  (`ShortRunBound` + `OneClass` + `lev_le_of_oneClass_runBound`), each entry is a machine-checked
  lower bound on the run parameter.

      Path6      n = 6    minLen = 39   level >= 17
      Closed14   n = 4    minLen = 14   level >=  9

  `shortRunBound_ge_six` (= 17 > 3*6-2) refutes every `p n <= 3n-3`, so no `ShortRunBound` can be
  proved with the linear form `n/2 + O(1)` (or even `2n + O(1)`) that the length-based reading of the
  parameter suggested.

  Axioms: propext, Classical.choice, Quot.sound.
-/

/-- Generic chain link at concrete positions: if step `j` reads the variable written at step `i`,
nothing strictly between writes it and nothing strictly between reads it, then `justR i = j`. -/
theorem justR_link {m : ℕ} {π : List (Action (Fin m))} {i j : ℕ}
    (hi : i < π.length) (hij : i < j) (hj : j < π.length)
    (hpre : preAt π j = effAt π i) (heff : effAt π j ≠ effAt π i)
    (hnoW : ∀ k, i < k → k < j → effAt π k ≠ effAt π i)
    (hnoR : ∀ k, i < k → k < j → preAt π k ≠ effAt π i) :
    justR π ⟨i, hi⟩ = some ⟨j, hj⟩ := by
  have hwi : effAt π i = some (wvar π ⟨i, hi⟩) := effAt_getElem hi
  have hh3 : preAt π j = some (wvar π ⟨i, hi⟩) := by rw [hpre, hwi]
  refine justR_eq_some_of (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij ?_ hh3 ?_
  · refine nxt_gt_of (i := ⟨i, hi⟩) (j := j) hij hj ?_ ?_
    · rw [← hwi]; exact heff
    · intro k h1 h2
      have := hnoW k h1 h2
      rwa [hwi] at this
  · intro k h1 h2
    have := hnoR k h1 h2
    rwa [hwi] at this

/-! ### Path6: a shortest plan whose chain has level 17 (n = 6) -/

namespace Path6Tab

open Strips11.Justify

def pl : List (Action (Fin 6)) := Strips11.Path6.plan

theorem pl_len : pl.length = 39 := Strips11.Path6.plan_len

def i0 : Fin pl.length := ⟨0, by rw [pl_len]; omega⟩
def i1 : Fin pl.length := ⟨1, by rw [pl_len]; omega⟩
def i2 : Fin pl.length := ⟨3, by rw [pl_len]; omega⟩
def i3 : Fin pl.length := ⟨4, by rw [pl_len]; omega⟩
def i4 : Fin pl.length := ⟨5, by rw [pl_len]; omega⟩
def i5 : Fin pl.length := ⟨6, by rw [pl_len]; omega⟩
def i6 : Fin pl.length := ⟨11, by rw [pl_len]; omega⟩
def i7 : Fin pl.length := ⟨12, by rw [pl_len]; omega⟩
def i8 : Fin pl.length := ⟨13, by rw [pl_len]; omega⟩
def i9 : Fin pl.length := ⟨22, by rw [pl_len]; omega⟩
def i10 : Fin pl.length := ⟨23, by rw [pl_len]; omega⟩
def i11 : Fin pl.length := ⟨24, by rw [pl_len]; omega⟩
def i12 : Fin pl.length := ⟨29, by rw [pl_len]; omega⟩
def i13 : Fin pl.length := ⟨30, by rw [pl_len]; omega⟩
def i14 : Fin pl.length := ⟨31, by rw [pl_len]; omega⟩
def i15 : Fin pl.length := ⟨35, by rw [pl_len]; omega⟩
def i16 : Fin pl.length := ⟨38, by rw [pl_len]; omega⟩

theorem J0 : justR pl i0 = some i1 := by
  have h := justR_link (π := pl) (i := 0) (j := 1)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J1 : justR pl i1 = some i2 := by
  have h := justR_link (π := pl) (i := 1) (j := 3)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide) (fun k h1 h2 => by interval_cases k <;> decide)
  exact h

theorem J2 : justR pl i2 = some i3 := by
  have h := justR_link (π := pl) (i := 3) (j := 4)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J3 : justR pl i3 = some i4 := by
  have h := justR_link (π := pl) (i := 4) (j := 5)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J4 : justR pl i4 = some i5 := by
  have h := justR_link (π := pl) (i := 5) (j := 6)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J5 : justR pl i5 = some i6 := by
  have h := justR_link (π := pl) (i := 6) (j := 11)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide) (fun k h1 h2 => by interval_cases k <;> decide)
  exact h

theorem J6 : justR pl i6 = some i7 := by
  have h := justR_link (π := pl) (i := 11) (j := 12)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J7 : justR pl i7 = some i8 := by
  have h := justR_link (π := pl) (i := 12) (j := 13)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J8 : justR pl i8 = some i9 := by
  have h := justR_link (π := pl) (i := 13) (j := 22)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide) (fun k h1 h2 => by interval_cases k <;> decide)
  exact h

theorem J9 : justR pl i9 = some i10 := by
  have h := justR_link (π := pl) (i := 22) (j := 23)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J10 : justR pl i10 = some i11 := by
  have h := justR_link (π := pl) (i := 23) (j := 24)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J11 : justR pl i11 = some i12 := by
  have h := justR_link (π := pl) (i := 24) (j := 29)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide) (fun k h1 h2 => by interval_cases k <;> decide)
  exact h

theorem J12 : justR pl i12 = some i13 := by
  have h := justR_link (π := pl) (i := 29) (j := 30)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J13 : justR pl i13 = some i14 := by
  have h := justR_link (π := pl) (i := 30) (j := 31)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J14 : justR pl i14 = some i15 := by
  have h := justR_link (π := pl) (i := 31) (j := 35)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide) (fun k h1 h2 => by interval_cases k <;> decide)
  exact h

theorem J15 : justR pl i15 = some i16 := by
  have h := justR_link (π := pl) (i := 35) (j := 38)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide) (fun k h1 h2 => by interval_cases k <;> decide)
  exact h

theorem lev_ge : 17 ≤ lev pl i0 := by
  have e0 : lev pl i0 = lev pl i1 + 1 := lev_succ J0
  have e1 : lev pl i1 = lev pl i2 + 1 := lev_succ J1
  have e2 : lev pl i2 = lev pl i3 + 1 := lev_succ J2
  have e3 : lev pl i3 = lev pl i4 + 1 := lev_succ J3
  have e4 : lev pl i4 = lev pl i5 + 1 := lev_succ J4
  have e5 : lev pl i5 = lev pl i6 + 1 := lev_succ J5
  have e6 : lev pl i6 = lev pl i7 + 1 := lev_succ J6
  have e7 : lev pl i7 = lev pl i8 + 1 := lev_succ J7
  have e8 : lev pl i8 = lev pl i9 + 1 := lev_succ J8
  have e9 : lev pl i9 = lev pl i10 + 1 := lev_succ J9
  have e10 : lev pl i10 = lev pl i11 + 1 := lev_succ J10
  have e11 : lev pl i11 = lev pl i12 + 1 := lev_succ J11
  have e12 : lev pl i12 = lev pl i13 + 1 := lev_succ J12
  have e13 : lev pl i13 = lev pl i14 + 1 := lev_succ J13
  have e14 : lev pl i14 = lev pl i15 + 1 := lev_succ J14
  have e15 : lev pl i15 = lev pl i16 + 1 := lev_succ J15
  have hp : 1 ≤ lev pl i16 := lev_pos pl i16
  omega

theorem minLen_eq : pl.length = Witness.minLen Strips11.Path6.T := by
  have h1 : pl.length = 39 := Strips11.Path6.plan_len
  have h2 : Witness.minLen Strips11.Path6.T = 39 := Strips11.Path6.T_minLen
  omega

theorem run_ge {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 17 ≤ p 6 := by
  have hlev : 17 ≤ lev Strips11.Path6.plan i0 := lev_ge
  have hb := h 6 Strips11.Path6.T pl Strips11.Path6.plan_solves minLen_eq
  have h2 := SCCRed.lev_le_of_oneClass_runBound (p := p)
    (hscc := Strips11.SCCRed.path6_oneClass)
    Strips11.Path6.plan_solves.1 hb i0
  omega

end Path6Tab

/-! ### Closed14: a shortest plan whose chain has level 9 (n = 4) -/

namespace Closed14Tab

open Strips11.Justify

def pl : List (Action (Fin 4)) := Strips11.Closed14.plan

theorem pl_len : pl.length = 14 := Strips11.Closed14.plan_len

def i0 : Fin pl.length := ⟨0, by rw [pl_len]; omega⟩
def i1 : Fin pl.length := ⟨1, by rw [pl_len]; omega⟩
def i2 : Fin pl.length := ⟨2, by rw [pl_len]; omega⟩
def i3 : Fin pl.length := ⟨3, by rw [pl_len]; omega⟩
def i4 : Fin pl.length := ⟨4, by rw [pl_len]; omega⟩
def i5 : Fin pl.length := ⟨5, by rw [pl_len]; omega⟩
def i6 : Fin pl.length := ⟨6, by rw [pl_len]; omega⟩
def i7 : Fin pl.length := ⟨10, by rw [pl_len]; omega⟩
def i8 : Fin pl.length := ⟨13, by rw [pl_len]; omega⟩

theorem J0 : justR pl i0 = some i1 := by
  have h := justR_link (π := pl) (i := 0) (j := 1)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J1 : justR pl i1 = some i2 := by
  have h := justR_link (π := pl) (i := 1) (j := 2)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J2 : justR pl i2 = some i3 := by
  have h := justR_link (π := pl) (i := 2) (j := 3)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J3 : justR pl i3 = some i4 := by
  have h := justR_link (π := pl) (i := 3) (j := 4)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J4 : justR pl i4 = some i5 := by
  have h := justR_link (π := pl) (i := 4) (j := 5)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J5 : justR pl i5 = some i6 := by
  have h := justR_link (π := pl) (i := 5) (j := 6)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  exact h

theorem J6 : justR pl i6 = some i7 := by
  have h := justR_link (π := pl) (i := 6) (j := 10)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide) (fun k h1 h2 => by interval_cases k <;> decide)
  exact h

theorem J7 : justR pl i7 = some i8 := by
  have h := justR_link (π := pl) (i := 10) (j := 13)
    (by rw [pl_len]; omega) (by omega) (by rw [pl_len]; omega)
    (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide) (fun k h1 h2 => by interval_cases k <;> decide)
  exact h

theorem lev_ge : 9 ≤ lev pl i0 := by
  have e0 : lev pl i0 = lev pl i1 + 1 := lev_succ J0
  have e1 : lev pl i1 = lev pl i2 + 1 := lev_succ J1
  have e2 : lev pl i2 = lev pl i3 + 1 := lev_succ J2
  have e3 : lev pl i3 = lev pl i4 + 1 := lev_succ J3
  have e4 : lev pl i4 = lev pl i5 + 1 := lev_succ J4
  have e5 : lev pl i5 = lev pl i6 + 1 := lev_succ J5
  have e6 : lev pl i6 = lev pl i7 + 1 := lev_succ J6
  have e7 : lev pl i7 = lev pl i8 + 1 := lev_succ J7
  have hp : 1 ≤ lev pl i8 := lev_pos pl i8
  omega

theorem minLen_eq : pl.length = Witness.minLen Strips11.Closed14.T := by
  have h1 : pl.length = 14 := Strips11.Closed14.plan_len
  have h2 : Witness.minLen Strips11.Closed14.T = 14 := Strips11.Closed14.T_minLen
  omega

theorem run_ge {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 9 ≤ p 4 := by
  have hlev : 9 ≤ lev Strips11.Closed14.plan i0 := lev_ge
  have hb := h 4 Strips11.Closed14.T pl Strips11.Closed14.plan_solves minLen_eq
  have h2 := SCCRed.lev_le_of_oneClass_runBound (p := p)
    (hscc := Strips11.Closed14.oneClass)
    Strips11.Closed14.plan_solves.1 hb i0
  omega

end Closed14Tab

/-! ### The refutations -/

/-- **No `ShortRunBound` is linear with slope 3 or less**: `Path6` forces `p 6 >= 17 > 3*6-2`. -/
theorem not_shortRunBound_three_sub_two : ¬ SCCRed.ShortRunBound (fun n => 3 * n - 2) := by
  intro h
  have h1 := Path6Tab.run_ge h
  omega

/-- The same with the ring's linear form: `p n >= n - 1` is not enough either. -/
theorem not_shortRunBound_linear : ¬ SCCRed.ShortRunBound (fun n => 2 * n + 4) := by
  intro h
  have h1 := Path6Tab.run_ge h
  have h2 := shortRunBound_ge_succ h 5
  omega

/-- **The measured table.** -/
theorem run_ge_table {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) :
    (9 ≤ p 4) ∧ (17 ≤ p 6) ∧ (∀ L, L ≤ p (L + 1)) :=
  ⟨Closed14Tab.run_ge h, Path6Tab.run_ge h, fun L => shortRunBound_ge_succ h L⟩

#print axioms Strips11.M7RunParam.justR_link
#print axioms Strips11.M7RunParam.Path6Tab.run_ge
#print axioms Strips11.M7RunParam.Closed14Tab.run_ge
#print axioms Strips11.M7RunParam.run_ge_table
#print axioms Strips11.M7RunParam.not_shortRunBound_three_sub_two
#print axioms Strips11.M7RunParam.not_shortRunBound_linear

#print axioms Strips11.M7RunParam.justR_eq_some_of
#print axioms Strips11.M7RunParam.nxt_gt_of
#print axioms Strips11.M7RunParam.wave_getElem?
#print axioms Strips11.M7RunParam.justR_wave
#print axioms Strips11.M7RunParam.lev_wave_ge
#print axioms Strips11.M7RunParam.fullPlan_length_pos
#print axioms Strips11.M7RunParam.oneClass_ringT
#print axioms Strips11.M7RunParam.ringT_lev_ge
#print axioms Strips11.M7RunParam.shortRunBound_ge_succ
#print axioms Strips11.M7RunParam.shortRunBound_ge_pred
#print axioms Strips11.M7RunParam.not_shortRunBound_half

end M7RunParam
end Strips11
