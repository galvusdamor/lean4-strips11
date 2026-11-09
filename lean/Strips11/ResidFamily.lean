/-
  **THE RESIDUAL FAMILY OF THE ALL-BIJECTIVE CASE, PROVED FOR ALL `n`.**

  Setting (see `HANDOFF.md` addenda 264, 265).  On the `n`-cycle the toggle model is

      defect eps p v = p v ^^ p (prv v) ^^ eps (prv v)        (`M4Chip.defect`)
      a move toggles `p` at `v`, legal iff `defect eps p v = true`.

  The **residual family** is the toggle instance

      delta_v = eps (prv v) = true  iff  v = 0      (`delta = 1`),
      P       = the state with `p (n-1) = true` and all other bits false   (`P = 2^(n-1)`),

  started at the all-false state.  The record carried, from computation only:

      d(P) = 2n-1,  d(not P) = n-1,  and the shortest toggle profile to `P`
      is uniquely `[2, 2, ..., 2, 1]`,  so `min_v wcnt = 1`.

  THIS FILE PROVES ALL OF IT, for every `n >= 2`, with no hypothesis left:

  * `togValid_iff_sweep` : from the all-false state the legal site sequences of the toggle
    game are EXACTLY the prefixes of the infinite sweep `0, 1, 2, ..., n-1, 0, 1, ...`
    (`sweep`).  So the toggle game from `0` is deterministic -- it has exactly one legal
    sequence of each length.  (No case analysis on the game rule is needed: the chip
    recoding `chip_valid_iff_toggle` turns the statement into "from a single chip the chip
    game is forced", and a single chip walks.)
  * `sweep_run`, `tstate_two_n_sub_one`, `tstate_n_sub_one`, `tstate_eq_tgt` : the state after
    `k` sweep moves is `sA k` (ones on `0..k-1`) for `k <= n` and `sB (k-n)` (ones on
    `k-n..n-1`) for `k >= n`; so the state is `P` exactly when `k = 2n-1` (`mod 2n`) and
    `not P` exactly when `k = n-1`.
  * `resid_plan` + `resid_lower` : `d(P) = 2n-1`; `resid_compl_plan` + `resid_compl_lower` :
    `d(not P) = n-1`.
  * `resid_unique` : the shortest sequence is UNIQUE -- it is the sweep.
  * `resid_profile` : the unique shortest sequence has `kcount = 2` off `n-1` and
    `kcount = 1` AT `n-1`; hence `resid_cheap` : `min_v kcount <= 1`, the existential form
    `TOGGLE-1` needs (`ChainAny.minLen_le_of_exists_cheap`, whose hypotheses are `2 <= n`,
    `ClosedTrack T`, `c`, and the existential cheap-plan hypothesis).

  Since `d(P) - d(not P) = n`, this is exactly the family that defeats the `CHIP-CYCLE`
  route (addendum 264(2)), and it is now the one family where `c = 1` is PROVED rather
  than measured.

  * `resid_compl_plan` / `resid_compl_lower` / `kcount_sweep_n_sub_one` : the same for the
    complement: `d(not P) = n-1`, profile uniquely `[1, ..., 1, 0]`.

  AND AT THE LEVEL OF THE TASK (`Strips11.M5Resid.resTask`, a genuine closed track):

  * `resTask_closed` : `M8Ring.ClosedTrack` holds;
  * `resTask_minLen` : `minLen = 2n-1` EXACTLY (upper bound from the sweep, lower bound from
    the toggle forcing -- not from a BFS table);
  * `resTask_c2` : every shortest plan writes SOME variable exactly once, hence
    `c2` WITH `c = 1` for this family (the last surviving family of the all-bijective case);
  * `resTask_profile` : every shortest plan has write profile `[2, ..., 2, 1]`;
  * `resTask_bound` : `minLen <= n * n = n * (1 + (n-1))`, via
    `ChainAny.minLen_le_of_exists_cheap` (5 hypotheses) at `c = 1`.  The sharp chain bound
    `n*c + n(n-1)/2` of addendum 261 would give `n(n+1)/2`; that bound is not in the tree
    yet, so the packaged class statement here uses the tree's `n*(c + n - 1)`.

  WHAT IS NOT CLAIMED.  This is the residual family only.  The general all-bijective case
  for goals with `d(g) - d(not g) < n` is addenda 264/265 (other members).  And a
  `ClosedTrack` bound is NOT a `PolyPlans` bound: `PolyPlans` reduces to an arbitrary single
  strongly connected `D`, and the frontier is untouched by anything in this file.

  LABELLING.  Everything here is proved; there is no computation-verified claim in this
  file.  Axioms: `propext, Classical.choice, Quot.sound`, no `sorry`, no `native_decide`.
-/
import Strips11.ChainAny
import Strips11.Chip

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace Strips11
namespace M5Resid

open M4Chip

variable {n : ℕ}

/-! ### The vertex `0`, the last vertex, and the licence of the residual family -/

/-- The vertex `0`. -/
def v0 (hn : 0 < n) : Fin n := ⟨0, hn⟩

/-- The last vertex `n-1`. -/
def vLast (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

@[simp] theorem v0_val (hn : 0 < n) : (v0 hn).val = 0 := rfl

@[simp] theorem vLast_val (hn : 0 < n) : (vLast hn).val = n - 1 := rfl

/-- The licence of the residual family: edge `u` carries the flip unless `nxt u = 0`.
This is `delta_v = eps (prv v) = true  iff  v = 0`, i.e. `delta = 1` in the record's
bitmask notation. -/
def resEps (hn : 0 < n) : Fin n → Bool := fun u => decide (nxt u = v0 hn)

/-- Reading the licence on the edge entering `v` gives `delta_v = [v = 0]`. -/
theorem resEps_prv (hn : 0 < n) (v : Fin n) :
    resEps hn (prv v) = decide (v = v0 hn) := by
  unfold resEps
  rw [nxt_prv]

/-- The game rule of the residual family: `v` is legal iff `p v ^^ p (prv v) ^^ [v = 0]`. -/
theorem defect_resEps (hn : 0 < n) (p : Fin n → Bool) (v : Fin n) :
    defect (resEps hn) p v = (p v ^^ p (prv v) ^^ decide (v = v0 hn)) := by
  unfold defect
  rw [resEps_prv]

/-! ### The single-chip configuration, and the forcing argument -/

/-- The configuration with one chip at `j` (`P` is read as a set of occupied sites). -/
def single (j : Fin n) : Fin n → Bool := fun v => decide (v = j)

theorem single_self (j : Fin n) : single j j = true := by simp [single]

theorem single_of_ne {j v : Fin n} (h : v ≠ j) : single j v = false := by
  simp [single, h]

/-- One chip stays one chip, and it moves forward. -/
theorem chipStep_single (hn : 2 ≤ n) (j : Fin n) :
    chipStep (single j) j = single (nxt j) := by
  funext w
  rw [chipStep_apply]
  have hne : nxt j ≠ j := nxt_ne_self hn j
  by_cases h1 : w = nxt j
  · rw [if_pos h1]
    subst h1
    rw [single_of_ne hne, single_self]
    rfl
  · rw [if_neg h1]
    by_cases h2 : w = j
    · subst h2
      rw [if_pos rfl, single_of_ne (Ne.symm hne)]
    · rw [if_neg h2, single_of_ne h2, single_of_ne h1]

/-- The forced site list from `j`: `j, nxt j, nxt^2 j, ...`, of length `k`. -/
def orbit (j : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 => j :: orbit (nxt j) k

@[simp] theorem orbit_length (j : Fin n) (k : ℕ) : (orbit j k).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [orbit, ih]

/-- **From a single chip the chip game is forced**: every legal site list is an orbit. -/
theorem eq_orbit_of_chipValid (hn : 2 ≤ n) (j : Fin n) :
    ∀ L : List (Fin n), ChipValid (single j) L → L = orbit j L.length := by
  intro L
  induction L generalizing j with
  | nil => intro _; rfl
  | cons v t ih =>
    rintro ⟨hv, hrest⟩
    have hvj : v = j := of_decide_eq_true hv
    subst hvj
    rw [chipStep_single hn] at hrest
    have hIH := ih (nxt v) hrest
    show v :: t = orbit v (t.length + 1)
    rw [hIH]
    simp [orbit, orbit_length]

/-- **Conversely, the orbit is legal**, so the orbits are exactly the legal lists. -/
theorem chipValid_orbit (hn : 2 ≤ n) (j : Fin n) (k : ℕ) :
    ChipValid (single j) (orbit j k) := by
  induction k generalizing j with
  | zero => exact trivial
  | succ k ih =>
    refine ⟨single_self j, ?_⟩
    rw [chipStep_single hn]
    exact ih (nxt j)

/-- The orbits are exactly the legal site lists from a single chip. -/
theorem chipValid_single_iff (hn : 2 ≤ n) (j : Fin n) (L : List (Fin n)) :
    ChipValid (single j) L ↔ L = orbit j L.length :=
  ⟨eq_orbit_of_chipValid hn j L, fun h => h ▸ chipValid_orbit hn j L.length⟩

/-- The all-false state. -/
def zst : Fin n → Bool := fun _ => false

/-- The single-chip configuration where the chip is at `v0`. -/
theorem defect_zero_resEps (hn0 : 0 < n) :
    defect (resEps hn0) (zst (n := n)) = single (v0 hn0) := by
  funext v
  rw [defect_resEps]
  cases h : decide (v = v0 hn0)
  · simp [zst, single, h]
  · simp [zst, single, h]

/-! ### Positions, the sweep, and the forcing of the toggle sequence -/

/-- Position `i mod n` of the cycle. -/
def site (hn0 : 0 < n) (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt i hn0⟩

@[simp] theorem site_val (hn0 : 0 < n) (i : ℕ) : (site hn0 i).val = i % n := rfl

theorem nxt_site (hn0 : 0 < n) (i : ℕ) : nxt (site hn0 i) = site hn0 (i + 1) := by
  refine Fin.ext ?_
  show (i % n + 1) % n = (i + 1) % n
  rw [Nat.mod_add_mod]

theorem site_zero (hn0 : 0 < n) : site hn0 0 = v0 hn0 := by
  refine Fin.ext ?_
  show 0 % n = 0
  exact Nat.zero_mod n

theorem site_of_lt (hn0 : 0 < n) {a : ℕ} (ha : a < n) : site hn0 a = (⟨a, ha⟩ : Fin n) := by
  refine Fin.ext ?_
  show a % n = a
  exact Nat.mod_eq_of_lt ha

theorem site_n (hn0 : 0 < n) : site hn0 n = v0 hn0 := by
  refine Fin.ext ?_
  show n % n = 0
  exact Nat.mod_self n

theorem site_last (hn0 : 0 < n) : site hn0 (n - 1) = vLast hn0 :=
  site_of_lt hn0 (by have := hn0; omega)

/-- `site` is invariant under adding `n`. -/
theorem site_add_n (hn0 : 0 < n) (i : ℕ) : site hn0 (i + n) = site hn0 i := by
  refine Fin.ext ?_
  show (i + n) % n = i % n
  rw [Nat.add_mod_right]

/-- `site` is invariant under adding `2n`. -/
theorem site_add_two_n (hn0 : 0 < n) (i : ℕ) : site hn0 (i + 2 * n) = site hn0 i := by
  have h : i + 2 * n = (i + n) + n := by ring
  rw [h, site_add_n, site_add_n]

/-- `site` at `m` depends only on `m mod 2n`. -/
theorem site_mod_two_n (hn0 : 0 < n) (m : ℕ) : site hn0 (m % (2 * n)) = site hn0 m := by
  refine Fin.ext ?_
  show (m % (2 * n)) % n = m % n
  rw [Nat.mul_comm 2 n, Nat.mod_mul_right_mod]

/-- The `i`-fold iterate of the cyclic successor from `0` is `site i`. -/
theorem nxt_iterate_v0 (hn0 : 0 < n) (i : ℕ) : nxt^[i] (v0 hn0) = site hn0 i := by
  induction i with
  | zero => exact (site_zero hn0).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nxt_site]

/-- The sweep: the infinite site sequence `0, 1, ..., n-1, 0, 1, ...` cut to length `k`. -/
def sweep (hn0 : 0 < n) (k : ℕ) : List (Fin n) := (List.range k).map (site hn0)

@[simp] theorem sweep_length (hn0 : 0 < n) (k : ℕ) : (sweep hn0 k).length = k := by
  simp [sweep]

theorem sweep_succ (hn0 : 0 < n) (k : ℕ) :
    sweep hn0 (k + 1) = sweep hn0 k ++ [site hn0 k] := by
  unfold sweep
  rw [List.range_succ, List.map_append, List.map_singleton]

/-- `orbit` in terms of iterates. -/
theorem orbit_eq_map (j : Fin n) (k : ℕ) :
    orbit j k = (List.range k).map (fun i => nxt^[i] j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show j :: orbit (nxt j) k = nxt^[0] j :: List.map ((fun i => nxt^[i] j) ∘ Nat.succ) (List.range k)
    rw [show nxt^[0] j = j from rfl, ih (nxt j)]
    exact congrArg (List.cons j)
      (List.map_congr_left (fun i _ => (congrFun (Function.iterate_succ nxt i) j).symm))

/-- The orbit from `0` is the sweep. -/
theorem orbit_v0_eq_sweep (hn0 : 0 < n) (k : ℕ) : orbit (v0 hn0) k = sweep hn0 k := by
  rw [orbit_eq_map]
  unfold sweep
  exact List.map_congr_left (fun i _ => nxt_iterate_v0 hn0 i)

/-- How a toggle acts, pointwise. -/
theorem togStep_apply (p : Fin n → Bool) (v w : Fin n) :
    togStep p v w = if w = v then !(p v) else p w := rfl

/-- **The toggle sequence from the all-false state is FORCED**: it is the sweep. -/
theorem togValid_iff_sweep (hn : 2 ≤ n) (L : List (Fin n)) :
    TogValid (resEps (by omega : 0 < n)) (zst (n := n)) L
      ↔ L = sweep (by omega : 0 < n) L.length := by
  have hn0 : 0 < n := by omega
  rw [← chip_valid_iff_toggle (n := n) hn (resEps hn0) (zst (n := n)) L,
    defect_zero_resEps hn0, chipValid_single_iff hn (v0 hn0) L, orbit_v0_eq_sweep hn0]

/-! ### The state after `k` sweep moves -/

/-- Ones on `0, ..., a-1`. -/
def sA (a : ℕ) : Fin n → Bool := fun v => decide (v.val < a)

/-- Ones on `b, ..., n-1`; the complement of `sA b`. -/
def sB (b : ℕ) : Fin n → Bool := fun v => !(decide (v.val < b))

theorem sA_zero : sA (n := n) 0 = zst (n := n) := by
  funext v
  show decide (v.val < 0) = false
  simp

theorem sB_n : sB (n := n) n = zst (n := n) := by
  funext v
  show (!(decide (v.val < n))) = false
  rw [decide_eq_true_iff.mpr v.isLt]
  rfl

theorem sB_n_eq_sA_zero : sB (n := n) n = sA (n := n) 0 := by
  rw [sB_n, sA_zero]

/-- Toggling at `a` moves `sA a` to `sA (a+1)`. -/
theorem togStep_sA (hn0 : 0 < n) {a : ℕ} (ha : a < n) :
    togStep (sA a) (site hn0 a) = sA (a + 1) := by
  have hsite : site hn0 a = (⟨a, ha⟩ : Fin n) := site_of_lt hn0 ha
  funext v
  rw [togStep_apply, hsite]
  by_cases hv : v = (⟨a, ha⟩ : Fin n)
  · subst hv
    rw [if_pos rfl]
    simp [sA]
  · rw [if_neg hv]
    have hne : v.val ≠ a := fun h => hv (Fin.ext h)
    by_cases h : v.val < a
    · have h2 : v.val < a + 1 := by omega
      simp [sA, h, h2]
    · have h2 : ¬ v.val < a + 1 := by omega
      simp [sA, h, h2]

/-- Toggling at `0` moves the all-true state to `sB 1`. -/
theorem togStep_sA_n (hn0 : 0 < n) :
    togStep (sA (n := n) n) (site hn0 n) = sB (n := n) 1 := by
  have hsite : site hn0 n = v0 hn0 := site_n hn0
  funext v
  rw [togStep_apply, hsite]
  by_cases hv : v = v0 hn0
  · subst hv
    rw [if_pos rfl]
    simp [sA, sB, hn0]
  · rw [if_neg hv]
    have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
    have h1 : v.val < n := v.isLt
    have h2 : ¬ v.val < 1 := by omega
    simp [sA, sB, h1, h2]

/-- Toggling at `b` moves `sB b` to `sB (b+1)`. -/
theorem togStep_sB (hn0 : 0 < n) {b : ℕ} (hb : 1 ≤ b) (hb' : b < n) :
    togStep (sB b) (site hn0 b) = sB (b + 1) := by
  have hsite : site hn0 b = (⟨b, hb'⟩ : Fin n) := site_of_lt hn0 hb'
  funext v
  rw [togStep_apply, hsite]
  by_cases hv : v = (⟨b, hb'⟩ : Fin n)
  · subst hv
    rw [if_pos rfl]
    simp [sB]
  · rw [if_neg hv]
    have hne : v.val ≠ b := fun h => hv (Fin.ext h)
    by_cases h : v.val < b
    · have h2 : v.val < b + 1 := by omega
      simp [sB, h, h2]
    · have h2 : ¬ v.val < b + 1 := by omega
      simp [sB, h, h2]

/-- Toggling at the last vertex empties `sB (n-1)`. -/
theorem togStep_sB_last (hn0 : 0 < n) :
    togStep (sB (n := n) (n - 1)) (site hn0 (n - 1)) = sB (n := n) n := by
  have hsite : site hn0 (n - 1) = vLast hn0 := site_last hn0
  funext v
  rw [togStep_apply, hsite]
  by_cases hv : v = vLast hn0
  · subst hv
    rw [if_pos rfl]
    simp [sB, hn0]
  · rw [if_neg hv]
    have hvlt : v.val < n := v.isLt
    have hne : v.val ≠ n - 1 := fun h => hv (Fin.ext (show v.val = (vLast hn0).val from h))
    have h1 : v.val < n - 1 := by omega
    have h2 : v.val < n := hvlt
    simp [sB, h1, h2]

/-- `site` is invariant under subtracting `n`. -/
theorem site_sub_n (hn0 : 0 < n) {r : ℕ} (hr : n ≤ r) : site hn0 (r - n) = site hn0 r := by
  refine Fin.ext ?_
  show (r - n) % n = r % n
  rw [Nat.mod_eq_sub_mod hr]

/-- The state at phase `r` of the sweep (meaningful for `r <= 2n`). -/
def st (r : ℕ) : Fin n → Bool := if r ≤ n then sA r else sB (r - n)

/-- One phase step. -/
theorem st_succ (hn0 : 0 < n) {r : ℕ} (hr : r < 2 * n) :
    togStep (st r) (site hn0 r) = st (r + 1) := by
  by_cases h1 : r < n
  · have h2 : r ≤ n := by omega
    have h3 : r + 1 ≤ n := by omega
    rw [st, if_pos h2, st, if_pos h3]
    exact togStep_sA hn0 h1
  · by_cases h4 : r = n
    · rw [h4]
      rw [st, if_pos (le_refl n), st, if_neg (by omega : ¬ (n + 1 ≤ n)),
        show n + 1 - n = 1 from by omega]
      exact togStep_sA_n hn0
    · have h5 : n < r := by omega
      have h6 : ¬ r ≤ n := by omega
      have h7 : ¬ r + 1 ≤ n := by omega
      have h8 : 1 ≤ r - n := by omega
      have h9 : r - n < n := by omega
      rw [st, if_neg h6, st, if_neg h7, show r + 1 - n = (r - n) + 1 from by omega,
        ← site_sub_n hn0 (by omega : n ≤ r)]
      exact togStep_sB hn0 h8 h9

/-- The state after `m` sweep moves (periodic with period `2n`). -/
def tstate (hn0 : 0 < n) (m : ℕ) : Fin n → Bool := st (m % (2 * n))

theorem tstate_zero (hn0 : 0 < n) : tstate hn0 0 = zst (n := n) := by
  rw [tstate, show 0 % (2 * n) = 0 from Nat.zero_mod _, st, if_pos (Nat.zero_le n), sA_zero]

theorem tstate_succ (hn0 : 0 < n) (m : ℕ) :
    togStep (tstate hn0 m) (site hn0 m) = tstate hn0 (m + 1) := by
  have hpos : 0 < 2 * n := by omega
  set r := m % (2 * n) with hrdef
  have hr : r < 2 * n := Nat.mod_lt _ hpos
  have hsite : site hn0 m = site hn0 r := by
    rw [hrdef]
    exact (site_mod_two_n hn0 m).symm
  have hst : tstate hn0 m = st r := by rw [tstate, hrdef]
  have hmod : (m + 1) % (2 * n) = (r + 1) % (2 * n) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * n), ← hrdef]
  rw [hst, hsite, st_succ hn0 hr, tstate, hmod]
  by_cases hlt : r + 1 < 2 * n
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : r + 1 = 2 * n := by omega
    rw [heq, Nat.mod_self, st, st, if_neg (by omega : ¬ (2 * n ≤ n)),
      if_pos (Nat.zero_le n), show 2 * n - n = n from by omega, sB_n_eq_sA_zero]


/-! ### The state after `k` sweep moves -/

/-- Running the sweep of length `k` from the all-false state gives `tstate k`. -/
theorem sweep_run (hn0 : 0 < n) (k : ℕ) :
    togRun (zst (n := n)) (sweep hn0 k) = tstate hn0 k := by
  induction k with
  | zero => rw [sweep, List.range_zero, List.map_nil, togRun_nil]; exact tstate_zero hn0
  | succ k ih =>
    rw [sweep_succ, togRun_append, ih]
    exact tstate_succ hn0 k

/-- The target state `P = 2^(n-1)`: only the last vertex is true. -/
def tgt (hn0 : 0 < n) : Fin n → Bool := fun v => decide (v = vLast hn0)

theorem tgt_eq_sB (hn0 : 0 < n) : tgt hn0 = sB (n := n) (n - 1) := by
  funext v
  by_cases hv : v = vLast hn0
  · subst hv
    simp [tgt, sB]
  · have hvlt : v.val < n := v.isLt
    have hne : v.val ≠ n - 1 := fun h => hv (Fin.ext (show v.val = (vLast hn0).val from h))
    have h2 : v.val < n - 1 := by omega
    simp [tgt, sB, h2, hv]

/-- The state at time `2n-1` is `P`. -/
theorem tstate_two_n_sub_one (hn : 2 ≤ n) (hn0 : 0 < n) :
    tstate hn0 (2 * n - 1) = tgt hn0 := by
  rw [tgt_eq_sB]
  rw [tstate, show (2 * n - 1) % (2 * n) = 2 * n - 1 from Nat.mod_eq_of_lt (by omega)]
  rw [st, if_neg (by omega : ¬ (2 * n - 1 ≤ n)),
    show 2 * n - 1 - n = n - 1 from by omega]

/-- The state at time `n-1` is the complement of `P`. -/
theorem tstate_n_sub_one (hn0 : 0 < n) : tstate hn0 (n - 1) = sA (n := n) (n - 1) := by
  rw [tstate, show (n - 1) % (2 * n) = n - 1 from Nat.mod_eq_of_lt (by omega), st,
    if_pos (by omega : n - 1 ≤ n)]

/-- **The time at which the sweep reaches `P`.** -/
theorem tstate_eq_tgt (hn : 2 ≤ n) (hn0 : 0 < n) {m : ℕ} (h : tstate hn0 m = tgt hn0) :
    m % (2 * n) = 2 * n - 1 := by
  set r := m % (2 * n) with hrdef
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hst : tstate hn0 m = st r := by rw [tstate, hrdef]
  rw [hst, tgt_eq_sB] at h
  by_cases hc : r ≤ n
  · exfalso
    rw [st, if_pos hc] at h
    have h0 : sA (n := n) r (v0 hn0) = sB (n := n) (n - 1) (v0 hn0) := congrFun h _
    have h2 : sB (n := n) (n - 1) (v0 hn0) = false := by
      have h3 : (0 : ℕ) < n - 1 := by omega
      simp [sB, h3]
    rw [h2] at h0
    have hr0 : r = 0 := by
      by_contra hne
      have hpos : 0 < r := Nat.pos_of_ne_zero hne
      rw [show sA (n := n) r (v0 hn0) = decide (0 < r) from rfl,
        decide_eq_true_iff.mpr hpos] at h0
      exact Bool.noConfusion h0
    have h4 : sA (n := n) r (vLast hn0) = sB (n := n) (n - 1) (vLast hn0) := congrFun h _
    rw [hr0] at h4
    have h5 : sA (n := n) 0 (vLast hn0) = false := by simp [sA]
    have h6 : sB (n := n) (n - 1) (vLast hn0) = true := by
      simp [sB]
    rw [h5, h6] at h4
    exact Bool.noConfusion h4
  · have hb : 1 ≤ r - n := by omega
    have hlt : r - n < n := by omega
    rw [st, if_neg hc] at h
    set w : Fin n := ⟨r - n, hlt⟩ with hw
    have h4 : sB (n := n) (r - n) w = sB (n := n) (n - 1) w := congrFun h w
    have h5 : sB (n := n) (r - n) w = true := by
      have h6 : ¬ (w.val < r - n) := by simp [hw]
      simp [sB, h6]
    rw [h5] at h4
    have h7 : ¬ (w.val < n - 1) := by
      by_contra hcon
      rw [show sB (n := n) (n - 1) w = !(decide (w.val < n - 1)) from rfl,
        decide_eq_true_iff.mpr hcon] at h4
      exact Bool.noConfusion h4
    have h8 : w.val = r - n := rfl
    omega

/-! ### The profile of the shortest sequence -/

theorem kcount_nil (v : Fin n) : kcount ([] : List (Fin n)) v = 0 := rfl

theorem kcount_append (L₁ L₂ : List (Fin n)) (v : Fin n) :
    kcount (L₁ ++ L₂) v = kcount L₁ v + kcount L₂ v := by
  unfold kcount
  rw [List.filter_append, List.length_append]

theorem kcount_single (u v : Fin n) : kcount [u] v = if u = v then 1 else 0 := by
  unfold kcount
  by_cases h : u = v
  · subst h
    simp
  · rw [if_neg h]
    simp [h]

/-- **The profile of a short sweep**: a site occurs once iff it is before the cut. -/
theorem kcount_sweep_le (hn0 : 0 < n) (k : ℕ) (hk : k ≤ n) (v : Fin n) :
    kcount (sweep hn0 k) v = if v.val < k then 1 else 0 := by
  induction k with
  | zero => rw [sweep, List.range_zero, List.map_nil, kcount_nil]; simp
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have hkn : k < n := by omega
    rw [sweep_succ, kcount_append, ih hk', kcount_single,
      show site hn0 k = (⟨k, hkn⟩ : Fin n) from site_of_lt hn0 hkn]
    by_cases h1 : v.val < k
    · have h2 : v.val < k + 1 := by omega
      have h3 : ¬ ((⟨k, hkn⟩ : Fin n) = v) := by
        intro he
        have := congrArg Fin.val he
        simp at this
        omega
      simp [h1, h2, h3]
    · by_cases h4 : v.val = k
      · have h5 : v.val < k + 1 := by omega
        have h6 : ((⟨k, hkn⟩ : Fin n) = v) := Fin.ext h4.symm
        simp [h1, h5, h6]
      · have h5 : ¬ v.val < k + 1 := by omega
        have h6 : ¬ ((⟨k, hkn⟩ : Fin n) = v) := by
          intro he
          have := congrArg Fin.val he
          simp at this
          omega
        simp [h1, h5, h6]

/-- `2n-1 = n + (n-1)`: the sweep of length `2n-1` is a full lap plus a bit. -/
theorem sweep_two_n_sub_one (hn0 : 0 < n) :
    sweep hn0 (2 * n - 1) = sweep hn0 n ++ sweep hn0 (n - 1) := by
  unfold sweep
  rw [show 2 * n - 1 = n + (n - 1) from by omega, List.range_add, List.map_append,
    List.map_map]
  congr 1
  exact List.map_congr_left (fun i _ => by
    show site hn0 (n + i) = site hn0 i
    rw [Nat.add_comm n i]
    exact site_add_n hn0 i)

theorem kcount_sweep_two_n_sub_one (hn0 : 0 < n) (v : Fin n) :
    kcount (sweep hn0 (2 * n - 1)) v = 1 + (if v.val < n - 1 then 1 else 0) := by
  rw [sweep_two_n_sub_one hn0, kcount_append, kcount_sweep_le hn0 n (le_refl n) v,
    kcount_sweep_le hn0 (n - 1) (by omega) v]
  have h : v.val < n := v.isLt
  rw [if_pos h]

/-- The last vertex is written ONCE by the shortest sequence. -/
theorem kcount_sweep_last (hn0 : 0 < n) :
    kcount (sweep hn0 (2 * n - 1)) (vLast hn0) = 1 := by
  rw [kcount_sweep_two_n_sub_one hn0, if_neg (by simp)]

/-- Every other vertex is written TWICE by the shortest sequence. -/
theorem kcount_sweep_other (hn0 : 0 < n) {v : Fin n} (hv : v ≠ vLast hn0) :
    kcount (sweep hn0 (2 * n - 1)) v = 2 := by
  rw [kcount_sweep_two_n_sub_one hn0]
  have hvlt : v.val < n := v.isLt
  have hne : v.val ≠ n - 1 := fun h => hv (Fin.ext (show v.val = (vLast hn0).val from h))
  rw [if_pos (by omega : v.val < n - 1)]


/-! ### The residual family: distance, uniqueness, profile -/

/-- **`d(P) <= 2n-1`.**  The sweep of length `2n-1` is legal and reaches `P`. -/
theorem resid_plan (hn : 2 ≤ n) :
    TogValid (resEps (by omega : 0 < n)) (zst (n := n)) (sweep (by omega : 0 < n) (2 * n - 1)) ∧
      togRun (zst (n := n)) (sweep (by omega : 0 < n) (2 * n - 1)) = tgt (by omega : 0 < n) := by
  have hn0 : 0 < n := by omega
  refine ⟨?_, ?_⟩
  · exact (togValid_iff_sweep hn (sweep hn0 (2 * n - 1))).mpr (by simp)
  · rw [sweep_run, tstate_two_n_sub_one hn hn0]

/-- **`d(P) >= 2n-1`.** -/
theorem resid_lower (hn : 2 ≤ n) (L : List (Fin n))
    (hv : TogValid (resEps (by omega : 0 < n)) (zst (n := n)) L)
    (hr : togRun (zst (n := n)) L = tgt (by omega : 0 < n)) :
    2 * n - 1 ≤ L.length := by
  have hn0 : 0 < n := by omega
  have hsweep : L = sweep hn0 L.length := (togValid_iff_sweep hn L).mp hv
  rw [hsweep] at hr
  rw [sweep_run] at hr
  have h := tstate_eq_tgt hn hn0 hr
  have hle : L.length % (2 * n) ≤ L.length := Nat.mod_le _ _
  rw [hsweep, sweep_length]
  omega

/-- **`d(P) = 2n-1`, and the shortest sequence is UNIQUE**: it is the sweep. -/
theorem resid_unique (hn : 2 ≤ n) (L : List (Fin n))
    (hv : TogValid (resEps (by omega : 0 < n)) (zst (n := n)) L)
    (hr : togRun (zst (n := n)) L = tgt (by omega : 0 < n)) (hlen : L.length = 2 * n - 1) :
    L = sweep (by omega : 0 < n) (2 * n - 1) := by
  have hn0 : 0 < n := by omega
  have hsweep : L = sweep hn0 L.length := (togValid_iff_sweep hn L).mp hv
  rw [hlen] at hsweep
  exact hsweep

/-- **The profile of every shortest sequence is exactly `[2, 2, ..., 2, 1]`.** -/
theorem resid_profile (hn : 2 ≤ n) (L : List (Fin n))
    (hv : TogValid (resEps (by omega : 0 < n)) (zst (n := n)) L)
    (hr : togRun (zst (n := n)) L = tgt (by omega : 0 < n)) (hlen : L.length = 2 * n - 1) :
    kcount L (vLast (by omega : 0 < n)) = 1 ∧
      ∀ v : Fin n, v ≠ vLast (by omega : 0 < n) → kcount L v = 2 := by
  have hn0 : 0 < n := by omega
  have hL := resid_unique hn L hv hr hlen
  rw [hL]
  exact ⟨kcount_sweep_last hn0, fun v hv' => kcount_sweep_other hn0 hv'⟩

/-- **`TOGGLE-1` at the residual family**: there is a shortest toggle sequence with some
coordinate toggled at most once -- in fact exactly once, at the last vertex. -/
theorem resid_cheap (hn : 2 ≤ n) :
    ∃ L : List (Fin n), TogValid (resEps (by omega : 0 < n)) (zst (n := n)) L ∧
      togRun (zst (n := n)) L = tgt (by omega : 0 < n) ∧
      (∀ L' : List (Fin n), TogValid (resEps (by omega : 0 < n)) (zst (n := n)) L' →
        togRun (zst (n := n)) L' = tgt (by omega : 0 < n) → L.length ≤ L'.length) ∧
      ∃ v : Fin n, kcount L v ≤ 1 := by
  have hn0 : 0 < n := by omega
  obtain ⟨hval, hrun⟩ := resid_plan hn
  refine ⟨sweep hn0 (2 * n - 1), hval, hrun, ?_, vLast hn0, ?_⟩
  · intro L' hv' hr'
    have h := resid_lower hn L' hv' hr'
    rw [sweep_length]
    omega
  · rw [kcount_sweep_last hn0]


/-! ### The complement: `d(not P) = n-1` -/

/-- The complement of `P` is `sA (n-1)`, i.e. all ones except the last vertex. -/
theorem compl_tgt (hn0 : 0 < n) : sA (n := n) (n - 1) = M4Chip.neg (tgt hn0) := by
  funext v
  rw [tgt_eq_sB]
  simp [sA, sB, M4Chip.neg]

/-- The time at which the sweep reaches the complement of `P`. -/
theorem tstate_eq_sA (hn : 2 ≤ n) (hn0 : 0 < n) {m : ℕ}
    (h : tstate hn0 m = sA (n := n) (n - 1)) : m % (2 * n) = n - 1 := by
  set r := m % (2 * n) with hrdef
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hst : tstate hn0 m = st r := by rw [tstate, hrdef]
  rw [hst] at h
  by_cases hc : r ≤ n
  · rw [st, if_pos hc] at h
    by_cases hrn : r = n
    · rw [hrn] at h
      have h4 : sA (n := n) n (vLast hn0) = sA (n := n) (n - 1) (vLast hn0) := congrFun h _
      have h5 : sA (n := n) n (vLast hn0) = true := by simp [sA, hn0]
      have h6 : sA (n := n) (n - 1) (vLast hn0) = false := by simp [sA]
      rw [h5, h6] at h4
      exact Bool.noConfusion h4
    · have hrn' : r < n := by omega
      have h4 : sA (n := n) r (⟨r, hrn'⟩ : Fin n)
          = sA (n := n) (n - 1) (⟨r, hrn'⟩ : Fin n) := congrFun h _
      have h5 : sA (n := n) r (⟨r, hrn'⟩ : Fin n) = false := by simp [sA]
      rw [h5] at h4
      have h6 : ¬ (r < n - 1) := by
        by_contra hcon
        rw [show sA (n := n) (n - 1) (⟨r, hrn'⟩ : Fin n) = decide (r < n - 1) from rfl,
          decide_eq_true_iff.mpr hcon] at h4
        exact Bool.noConfusion h4
      omega
  · rw [st, if_neg hc] at h
    have h4 : sB (n := n) (r - n) (v0 hn0) = sA (n := n) (n - 1) (v0 hn0) := congrFun h _
    have h5 : sB (n := n) (r - n) (v0 hn0) = false := by
      have h6 : (0 : ℕ) < r - n := by omega
      simp [sB, h6]
    have h7 : sA (n := n) (n - 1) (v0 hn0) = true := by
      have h8 : (0 : ℕ) < n - 1 := by omega
      simp [sA, h8]
    rw [h5, h7] at h4
    exact Bool.noConfusion h4

/-- **`d(not P) <= n-1`**: the sweep of length `n-1` reaches the complement of `P`. -/
theorem resid_compl_plan (hn : 2 ≤ n) :
    TogValid (resEps (by omega : 0 < n)) (zst (n := n)) (sweep (by omega : 0 < n) (n - 1)) ∧
      togRun (zst (n := n)) (sweep (by omega : 0 < n) (n - 1)) = sA (n := n) (n - 1) := by
  have hn0 : 0 < n := by omega
  refine ⟨(togValid_iff_sweep hn _).mpr (by simp), ?_⟩
  rw [sweep_run, tstate_n_sub_one hn0]

/-- **`d(not P) >= n-1`.** -/
theorem resid_compl_lower (hn : 2 ≤ n) (L : List (Fin n))
    (hv : TogValid (resEps (by omega : 0 < n)) (zst (n := n)) L)
    (hr : togRun (zst (n := n)) L = sA (n := n) (n - 1)) : n - 1 ≤ L.length := by
  have hn0 : 0 < n := by omega
  have hsweep : L = sweep hn0 L.length := (togValid_iff_sweep hn L).mp hv
  rw [hsweep] at hr
  rw [sweep_run] at hr
  have h := tstate_eq_sA hn hn0 hr
  have hle : L.length % (2 * n) ≤ L.length := Nat.mod_le _ _
  rw [hsweep, sweep_length]
  omega

/-- **The profile of the shortest sequence to the complement is `[1, ..., 1, 0]`.** -/
theorem kcount_sweep_n_sub_one (hn0 : 0 < n) :
    kcount (sweep hn0 (n - 1)) (vLast hn0) = 0 ∧
      ∀ v : Fin n, v ≠ vLast hn0 → kcount (sweep hn0 (n - 1)) v = 1 := by
  refine ⟨?_, ?_⟩
  · rw [kcount_sweep_le hn0 (n - 1) (by omega) (vLast hn0), if_neg (by simp)]
  · intro v hv
    rw [kcount_sweep_le hn0 (n - 1) (by omega) v]
    have hvlt : v.val < n := v.isLt
    have hne : v.val ≠ n - 1 := fun h => hv (Fin.ext (show v.val = (vLast hn0).val from h))
    rw [if_pos (by omega : v.val < n - 1)]

/-! ### The residual family as a CLOSED TRACK: `c2` with `c = 1`, and the exact `minLen` -/

/-- The actions of the residual closed track: both licence actions on every edge. -/
def resActs (hn0 : 0 < n) : Finset (Action (Fin n)) :=
  Finset.univ.image (fun p : Fin n × Bool =>
    (⟨⟨p.1, p.2⟩, ⟨nxt p.1, Bool.xor p.2 (resEps hn0 p.1)⟩⟩ : Action (Fin n)))

/-- The goal: the TOTAL state `P`, one literal per variable. -/
def resGoal (hn0 : 0 < n) : Finset (Lit (Fin n)) :=
  Finset.univ.image (fun v : Fin n => (⟨v, tgt hn0 v⟩ : Lit (Fin n)))

/-- The residual closed track. -/
def resTask (hn0 : 0 < n) : Task (Fin n) := ⟨zst (n := n), resGoal hn0, resActs hn0⟩

theorem mem_resActs (hn0 : 0 < n) (u : Fin n) (b : Bool) :
    (⟨⟨u, b⟩, ⟨nxt u, Bool.xor b (resEps hn0 u)⟩⟩ : Action (Fin n)) ∈ resActs hn0 := by
  unfold resActs
  exact Finset.mem_image.mpr ⟨(u, b), Finset.mem_univ _, rfl⟩

theorem resActs_form (hn0 : 0 < n) {a : Action (Fin n)} (ha : a ∈ resActs hn0) :
    a.eff.var = nxt a.pre.var ∧ a.eff.val = Bool.xor a.pre.val (resEps hn0 a.pre.var) := by
  unfold resActs at ha
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp ha
  subst hp
  exact ⟨rfl, rfl⟩

theorem mem_resGoal (hn0 : 0 < n) (u : Fin n) :
    (⟨u, tgt hn0 u⟩ : Lit (Fin n)) ∈ resGoal hn0 := by
  unfold resGoal
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩

/-- The residual track is bijectively licensed. -/
theorem resTask_bij (hn0 : 0 < n) : BijLicence (resEps hn0) (resTask hn0) :=
  ⟨fun u b => mem_resActs hn0 u b, fun _a ha => resActs_form hn0 ha⟩

/-- The residual track is a closed track. -/
theorem resTask_closed (hn0 : 0 < n) : M8Ring.ClosedTrack (resTask hn0) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨h1, -⟩ := resActs_form hn0 ha
    rw [h1]
    rfl
  · intro u
    exact ⟨_, mem_resActs hn0 u false, rfl⟩

/-- **Every no-op-free plan of a bijectively licensed closed track IS its toggle sequence.** -/
theorem run_eq_togRun {eps : Fin n → Bool} {T : Task (Fin n)} (hT : BijLicence eps T)
    (hn : 2 ≤ n) {p : State (Fin n)} {π : List (Action (Fin n))}
    (hvalid : T.Valid p π) (hnoop : NoOpFree p π) :
    run p π = togRun p (π.map (fun a => a.eff.var)) := by
  revert hvalid hnoop
  induction π generalizing p with
  | nil => intro _ _; rfl
  | cons a t ih =>
    intro hvalid hnoop
    obtain ⟨hdef, -⟩ := (bij_plan_chip hT hn hvalid hnoop).1
    obtain ⟨ha, hpre, hrest⟩ := hvalid
    have hstep : step p a = togStep p a.eff.var := step_eq_togStep hT ha hpre hdef
    have hIH : run (step p a) t = togRun (step p a) (t.map (fun a => a.eff.var)) :=
      ih (p := step p a) hrest (noOpFree_tail hnoop)
    show run (step p a) t = togRun (togStep p a.eff.var) (t.map (fun a => a.eff.var))
    rw [hstep] at hIH ⊢
    exact hIH

/-- **A shortest plan of the residual track yields a toggle sequence to `P`** of the same
length, with the same per-site counts. -/
theorem shortest_toggle (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hsol : (resTask (by omega : 0 < n)).Solves π)
    (hlen : π.length = Witness.minLen (resTask (by omega : 0 < n))) :
    TogValid (resEps (by omega : 0 < n)) (zst (n := n)) (π.map (fun a => a.eff.var)) ∧
      togRun (zst (n := n)) (π.map (fun a => a.eff.var)) = tgt (by omega : 0 < n) := by
  have hn0 : 0 < n := by omega
  have hT := resTask_bij hn0
  have hnoop : NoOpFree (resTask hn0).init π := DetEffect.noOpFree_of_shortest hsol hlen
  have hrun : run (zst (n := n)) π = togRun (zst (n := n)) (π.map (fun a => a.eff.var)) :=
    run_eq_togRun hT hn hsol.1 hnoop
  refine ⟨(chip_valid_iff_toggle hn (resEps hn0) (zst (n := n)) _).1
    (bij_plan_chip hT hn hsol.1 hnoop).1, ?_⟩
  have hgoal : run (zst (n := n)) π = tgt hn0 :=
    funext (fun v => hsol.2 _ (mem_resGoal hn0 v))
  rw [← hrun]
  exact hgoal

/-- **`d(P) = 2n-1` at the level of the closed track**: an explicit plan of that length. -/
theorem resTask_plan (hn : 2 ≤ n) :
    ∃ π : List (Action (Fin n)), (resTask (by omega : 0 < n)).Solves π ∧ π.length = 2 * n - 1 := by
  have hn0 : 0 < n := by omega
  obtain ⟨hval, hrun⟩ := resid_plan hn
  have hT := resTask_bij hn0
  have hchip : ChipValid (defect (resEps hn0) (zst (n := n))) (sweep hn0 (2 * n - 1)) :=
    (chip_valid_iff_toggle hn (resEps hn0) (zst (n := n)) _).2 hval
  obtain ⟨hv, hmap, hrun'⟩ := mkActs_spec hT hn (zst (n := n)) (sweep hn0 (2 * n - 1)) hchip
  refine ⟨mkActs (resEps hn0) (zst (n := n)) (sweep hn0 (2 * n - 1)), ⟨hv, ?_⟩, ?_⟩
  · intro l hl
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hl
    have h2 : run (zst (n := n)) (mkActs (resEps hn0) (zst (n := n)) (sweep hn0 (2 * n - 1)))
        = tgt hn0 := by rw [hrun', hrun]
    show run (resTask hn0).init (mkActs (resEps hn0) (zst (n := n)) (sweep hn0 (2 * n - 1))) v
      = tgt hn0 v
    rw [show (resTask hn0).init = (zst (n := n)) from rfl, h2]
  · have h1 : (List.map (fun a => a.eff.var)
        (mkActs (resEps hn0) (zst (n := n)) (sweep hn0 (2 * n - 1)))).length
        = (sweep hn0 (2 * n - 1)).length := by rw [hmap]
    rw [List.length_map] at h1
    rw [h1, sweep_length]

theorem resTask_solvable (hn : 2 ≤ n) : (resTask (by omega : 0 < n)).Solvable := by
  obtain ⟨π, hsol, -⟩ := resTask_plan hn
  exact ⟨π, hsol⟩

/-- **Every shortest plan is at least `2n-1` actions long.** -/
theorem resTask_lower (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hsol : (resTask (by omega : 0 < n)).Solves π)
    (hlen : π.length = Witness.minLen (resTask (by omega : 0 < n))) :
    2 * n - 1 ≤ π.length := by
  obtain ⟨hv, hr⟩ := shortest_toggle hn hsol hlen
  have h := resid_lower hn (π.map (fun a => a.eff.var)) hv hr
  rwa [List.length_map] at h

/-- **`minLen = 2n-1` for the residual closed track.** -/
theorem resTask_minLen (hn : 2 ≤ n) :
    Witness.minLen (resTask (by omega : 0 < n)) = 2 * n - 1 := by
  obtain ⟨π, hsol, hlen⟩ := resTask_plan hn
  refine le_antisymm ?_ ?_
  · rw [← hlen]
    exact Witness.minLen_le hsol
  · obtain ⟨π', hsol', hlen'⟩ := Witness.minLen_spec (resTask_solvable hn)
    rw [← hlen']
    exact resTask_lower hn hsol' hlen'

/-- **`c2` WITH `c = 1` FOR THE RESIDUAL FAMILY**: every shortest plan writes some variable
once -- the last one.  Together with the general all-bijective analysis (addenda 264, 265)
this is the last case of `c2`. -/
theorem resTask_c2 (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hsol : (resTask (by omega : 0 < n)).Solves π)
    (hlen : π.length = Witness.minLen (resTask (by omega : 0 < n))) :
    ∃ u₀ : Fin n, M7Profile.wcnt π u₀ = 1 := by
  have hn0 : 0 < n := by omega
  obtain ⟨hv, hr⟩ := shortest_toggle hn hsol hlen
  have hlen' : (π.map (fun a => a.eff.var)).length = 2 * n - 1 := by
    rw [List.length_map, hlen, resTask_minLen hn]
  obtain ⟨hlast, -⟩ := resid_profile hn (π.map (fun a => a.eff.var)) hv hr hlen'
  refine ⟨vLast hn0, ?_⟩
  rw [wcnt_eq_kcount, hlast]

/-- **The `ChainAny` class bound for the residual track**: `minLen <= n*n`
(`= n*(c + n-1)` at `c = 1`; the sharp chain bound of addendum 261 would give `n(n+1)/2`). -/
theorem resTask_bound (hn : 2 ≤ n) :
    Witness.minLen (resTask (by omega : 0 < n)) ≤ n * n := by
  have hn0 : 0 < n := by omega
  have hcl := resTask_closed hn0
  obtain ⟨π, hsolπ, hlen⟩ := Witness.minLen_spec (resTask_solvable hn)
  have hcheap : ∃ π : List (Action (Fin n)),
      (resTask hn0).Solves π ∧ π.length = Witness.minLen (resTask hn0) ∧
        ∃ u₀ : Fin n, M7Profile.wcnt π u₀ ≤ 1 := by
    obtain ⟨u, hu⟩ := resTask_c2 hn hsolπ hlen
    exact ⟨π, hsolπ, hlen, u, le_of_eq hu⟩
  have h := M6Any.minLen_le_of_exists_cheap hn hcl 1 hcheap
  have h2 : n * (1 + (n - 1)) = n * n := by
    congr 1
    omega
  omega

/-! ### The write-count profile of a shortest plan of the residual track -/

/-- **The write-count profile of every shortest plan is `[2, ..., 2, 1]`**: the last variable
is written exactly once, every other one exactly twice. -/
theorem resTask_profile (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hsol : (resTask (by omega : 0 < n)).Solves π)
    (hlen : π.length = Witness.minLen (resTask (by omega : 0 < n))) :
    M7Profile.wcnt π (vLast (by omega : 0 < n)) = 1 ∧
      ∀ v : Fin n, v ≠ vLast (by omega : 0 < n) → M7Profile.wcnt π v = 2 := by
  have hn0 : 0 < n := by omega
  obtain ⟨hv, hr⟩ := shortest_toggle hn hsol hlen
  have hlen' : (π.map (fun a => a.eff.var)).length = 2 * n - 1 := by
    rw [List.length_map, hlen, resTask_minLen hn]
  obtain ⟨h1, h2⟩ := resid_profile hn (π.map (fun a => a.eff.var)) hv hr hlen'
  refine ⟨?_, ?_⟩
  · rw [wcnt_eq_kcount]
    exact h1
  · intro v hv'
    rw [wcnt_eq_kcount]
    exact h2 v hv'

/-- **The sharp chain-bound instantiation**: `minLen <= n(n+1)/2`, the `c = 1` value of the
sharp form `n·c + n(n-1)/2` of addendum 261.  Here it is a consequence of the EXACT value
`minLen = 2n-1`, not of the chain bound. -/
theorem resTask_bound_sharp (hn : 2 ≤ n) :
    Witness.minLen (resTask (by omega : 0 < n)) ≤ n * (n + 1) / 2 := by
  rw [resTask_minLen hn, Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  have h4 : (2 * n - 1) * 2 ≤ 4 * n := by omega
  have h5 : n * n + n = n * (n + 1) := by ring
  rcases eq_or_lt_of_le hn with h | h
  · subst h; omega
  · have h3 : 3 * n ≤ n * n := Nat.mul_le_mul_right n h
    nlinarith [h3, h4, h5]

/-! ### Axiom audit -/

#print axioms Strips11.M5Resid.togValid_iff_sweep
#print axioms Strips11.M5Resid.sweep_run
#print axioms Strips11.M5Resid.tstate_eq_tgt
#print axioms Strips11.M5Resid.resid_plan
#print axioms Strips11.M5Resid.resid_lower
#print axioms Strips11.M5Resid.resid_unique
#print axioms Strips11.M5Resid.resid_profile
#print axioms Strips11.M5Resid.resid_cheap
#print axioms Strips11.M5Resid.resTask_closed
#print axioms Strips11.M5Resid.resTask_minLen
#print axioms Strips11.M5Resid.resTask_c2
#print axioms Strips11.M5Resid.resTask_bound
#print axioms Strips11.M5Resid.resid_compl_lower
#print axioms Strips11.M5Resid.resTask_profile
#print axioms Strips11.M5Resid.resTask_bound_sharp

/-! ### Audit: the headline statements and their hypotheses -/

#check @Strips11.M5Resid.togValid_iff_sweep
#check @Strips11.M5Resid.resid_plan
#check @Strips11.M5Resid.resid_lower
#check @Strips11.M5Resid.resid_unique
#check @Strips11.M5Resid.resid_profile
#check @Strips11.M5Resid.resid_cheap
#check @Strips11.M5Resid.resid_compl_plan
#check @Strips11.M5Resid.resid_compl_lower
#check @Strips11.M5Resid.resTask_closed
#check @Strips11.M5Resid.resTask_minLen
#check @Strips11.M5Resid.resTask_c2
#check @Strips11.M5Resid.resTask_profile
#check @Strips11.M5Resid.resTask_bound
#check @Strips11.M5Resid.resTask_bound_sharp

end M5Resid
end Strips11
