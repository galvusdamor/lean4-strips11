/-
  ROUND-TWENTY AUDIT (swarm smw9npk78, member m4), machine-checked findings.

  The audit's six target modules are rebuilt and signature-checked (`AuditSigs.lean`).  This file
  carries the findings that are THEOREMS rather than readings:

  §1  `M4Lip.wcnt_le_of_srcAt_funSrc`'s `NoOpFree` hypothesis CANNOT be replaced by `T.Valid`:
      a 2-variable task with `SrcAt`, `FunSrc`, `u ≠ v`, a VALID plan writing `v` twice and `u`
      never.  (So the answer to "is `Valid` enough?" is no; in the applications `NoOpFree` is
      derived from shortestness, `DetEffect.noOpFree_of_shortest`, so the law is unconditional
      there.)

  §2  `M3Arc.Gating` and `M4Chip.BijLicence` are INCOMPATIBLE: an all-bijective closed track has no
      gating position.  This is the machine-checked form of `Gating.lean`'s prose ("it covers
      everything except the all-bijective (toggle) case") and it is why `GatingG.minLen_le_of_gates`
      read at `|G| = n` (`2n`) does not conflict with the toggle diameter `⌊n²/4⌋+n`: the two
      licences are disjoint.

  §3  `M9Gen.effMap_singleSCC_orbit` upgraded: under `EffMap` + one `D`-SCC the effect map is a
      BIJECTION whose orbit from any base point is a single cycle through all `n` variables.  The
      module states only `∀ v, ∃ k, f^[k] u₀ = v` (coverage); "i.e. the task is a closed track up to
      relabelling" was prose.  `effMap_singleSCC_bij` + `effMap_singleSCC_conj` machine-check it.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.DelFirst
import Strips11.GatingG
import Strips11.LevMech
import Strips11.M4Lip
import Strips11.ProfileGen
import Strips11.ResetRank

set_option maxHeartbeats 1000000

namespace Strips11
namespace M4Audit

open Strips11.M2Delta

/-! ## §1  `NoOpFree` is not removable from `wcnt_le_of_srcAt_funSrc` -/

/-- The single action: read `x0 = true`, write `x1 := true`. -/
def lipA : Action (Fin 2) := ⟨⟨⟨0, by omega⟩, true⟩, ⟨⟨1, by omega⟩, true⟩⟩

/-- Two variables, one action, both variables already `true`.  The action is a no-op forever. -/
def lipT : Task (Fin 2) where
  init := fun _ => true
  goal := ∅
  acts := {lipA}

theorem lipT_srcAt : M4Lip.SrcAt lipT 0 1 := by
  intro a ha
  have ha' : a = lipA := by simpa [lipT] using ha
  subst ha'
  intro _
  rfl

theorem lipT_funSrc : M4Lip.FunSrc lipT 0 1 := by
  intro a ha b hb _ _ _ _
  have ha' : a = lipA := by simpa [lipT] using ha
  have hb' : b = lipA := by simpa [lipT] using hb
  subst ha'
  subst hb'
  intro _
  rfl

theorem lipT_valid : lipT.Valid lipT.init [lipA, lipA] := by
  refine ⟨Finset.mem_singleton_self _, ?_, ⟨Finset.mem_singleton_self _, ?_, trivial⟩⟩
  · show lipT.init lipA.pre.var = lipA.pre.val
    rfl
  · show (step (step lipT.init lipA) lipA) lipA.pre.var = lipA.pre.val
    show (step lipT.init lipA) 0 = true
    rw [M4Lip.step_other (h := by decide)]
    rfl

theorem lipT_wcnt : wcnt [lipA, lipA] 1 = 2 ∧ wcnt [lipA, lipA] 0 = 0 := by
  constructor <;> decide

/-- **THE COUNTEREXAMPLE**: `SrcAt`, `FunSrc`, `u ≠ v` and a VALID plan violate the conclusion.
So `wcnt_le_of_srcAt_funSrc` is false with `NoOpFree` replaced by `T.Valid`. -/
theorem srcAt_funSrc_noOpFree_necessary :
    M4Lip.SrcAt lipT 0 1 ∧ M4Lip.FunSrc lipT 0 1 ∧ (0 : Fin 2) ≠ 1 ∧
      lipT.Valid lipT.init [lipA, lipA] ∧
        ¬ (wcnt [lipA, lipA] 1 ≤ wcnt [lipA, lipA] 0 + 1) :=
  ⟨lipT_srcAt, lipT_funSrc, by decide, lipT_valid, by
    rw [lipT_wcnt.1, lipT_wcnt.2]
    omega⟩

/-! ## §2  A gating position and a bijective licence are incompatible -/

/-- **NO GATE IN THE ALL-BIJECTIVE CLASS.**  If every action is a toggle action
(`BijLicence`), no position carries both effects `false` and `true` from one guard value.  Hence
`GatingG.minLen_le_of_gates` gives nothing on the all-bijective closed tracks, and the two class
constants of addendum 271's table are about disjoint classes. -/
theorem not_gating_of_bijLicence {n : ℕ} {eps : Fin n → Bool} {T : Task (Fin n)}
    (hB : M4Chip.BijLicence eps T) (u : Fin n) (b : Bool) : ¬ M3Arc.Gating T u b := by
  rintro ⟨h1, h2⟩
  have e1 := (hB.2 _ h1).2
  have e2 := (hB.2 _ h2).2
  have h3 : (false : Bool) = (b ^^ eps u) := e1
  have h4 : (true : Bool) = (b ^^ eps u) := e2
  have h5 : (true : Bool) = false := h4.trans h3.symm
  exact Bool.noConfusion h5


/-! ## §3  The `EffMap` + single-`D`-SCC class is a single cycle (the collapse, machine-checked) -/

namespace EffCycle

variable {n : ℕ} {T : Task (Fin n)} {f : Fin n → Fin n}

/-- A positive period of the orbit at the base point exists: coverage applied at `f u₀` returns
`u₀`, which is the `f^[k+1]`-image of `u₀`. -/
theorem exists_pos_period (h : M9Gen.EffMap T f) (hscc : ∀ u v : Fin n, ACap.DepReach T u v)
    (u₀ : Fin n) : ∃ k, 0 < k ∧ (f^[k]) u₀ = u₀ := by
  obtain ⟨k, hk⟩ := M9Gen.effMap_singleSCC_orbit h hscc (f u₀) u₀
  exact ⟨k + 1, Nat.succ_pos k, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- `f` is SURJECTIVE (so, on `Fin n`, bijective): every value is an iterate value with exponent
at least one, using the positive period for the base point. -/
theorem surjective_f (h : M9Gen.EffMap T f) (hscc : ∀ u v : Fin n, ACap.DepReach T u v)
    (u₀ : Fin n) : Function.Surjective f := by
  intro v
  obtain ⟨k, hk⟩ := M9Gen.effMap_singleSCC_orbit h hscc u₀ v
  match k with
  | 0 =>
      obtain ⟨p, hp0, hp⟩ := exists_pos_period h hscc u₀
      refine ⟨(f^[p - 1]) u₀, ?_⟩
      have hps : (p - 1).succ = p := by omega
      have hstep : f ((f^[p - 1]) u₀) = (f^[p]) u₀ := by
        rw [← Function.iterate_succ_apply' f (p - 1) u₀, hps]
      rw [hstep, hp]
      exact hk
  | k + 1 =>
      refine ⟨(f^[k]) u₀, ?_⟩
      rw [← Function.iterate_succ_apply' f k u₀]
      exact hk

theorem injective_f (h : M9Gen.EffMap T f) (hscc : ∀ u v : Fin n, ACap.DepReach T u v)
    (u₀ : Fin n) : Function.Injective f :=
  Finite.injective_iff_surjective.mpr (surjective_f h hscc u₀)

/-- The values of a MINIMAL period are distinct, so the period is at most `n`. -/
theorem period_le (h : M9Gen.EffMap T f) (hscc : ∀ u v : Fin n, ACap.DepReach T u v)
    (u₀ : Fin n) {p : ℕ} (hp0 : 0 < p) (hp : (f^[p]) u₀ = u₀)
    (hmin : ∀ k, 0 < k → k < p → (f^[k]) u₀ ≠ u₀) : p ≤ n := by
  have hinj : Function.Injective f := injective_f h hscc u₀
  have hiter : ∀ m, Function.Injective (f^[m]) := fun m => hinj.iterate m
  have hinjOn : Set.InjOn (fun k : Fin p => (f^[k.val]) u₀) Set.univ := by
    intro i _ j _ hij
    by_contra hne
    have hval : i.val ≠ j.val := fun hh => hne (Fin.ext hh)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
    · have hd0 : 0 < j.val - i.val := by omega
      have hdp : j.val - i.val < p := by omega
      have hsum : i.val + (j.val - i.val) = j.val := by omega
      have heq : (f^[i.val]) u₀ = (f^[i.val]) ((f^[j.val - i.val]) u₀) := by
        rw [← Function.iterate_add_apply, hsum]
        exact hij
      have := hiter i.val heq
      exact hmin (j.val - i.val) hd0 hdp this.symm
    · have hd0 : 0 < i.val - j.val := by omega
      have hdp : i.val - j.val < p := by omega
      have hsum : j.val + (i.val - j.val) = i.val := by omega
      have heq : (f^[j.val]) u₀ = (f^[j.val]) ((f^[i.val - j.val]) u₀) := by
        rw [← Function.iterate_add_apply, hsum]
        exact hij.symm
      have := hiter j.val heq
      exact hmin (i.val - j.val) hd0 hdp this.symm
  have hcard := Finset.card_image_of_injOn (s := (Finset.univ : Finset (Fin p)))
    (f := fun k : Fin p => (f^[k.val]) u₀) (by simpa using hinjOn)
  have hle : (Finset.univ.image (fun k : Fin p => (f^[k.val]) u₀)).card ≤ n := by
    have hsub : (Finset.univ.image (fun k : Fin p => (f^[k.val]) u₀)) ⊆
        (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    simpa using Finset.card_le_card hsub
  rw [hcard] at hle
  simpa using hle

/-- Conversely every value of the orbit is reached INSIDE the period, so `n ≤ p`. -/
theorem period_ge (h : M9Gen.EffMap T f) (hscc : ∀ u v : Fin n, ACap.DepReach T u v)
    (u₀ : Fin n) {p : ℕ} (hp0 : 0 < p) (hp : (f^[p]) u₀ = u₀) : n ≤ p := by
  have hfix : ∀ m, (f^[p]) ((f^[m]) u₀) = (f^[m]) u₀ := by
    intro m
    have h1 : (f^[p]) ((f^[m]) u₀) = (f^[p + m]) u₀ := (Function.iterate_add_apply f p m u₀).symm
    rw [h1, Nat.add_comm p m, Function.iterate_add_apply, hp]
  have hred : ∀ k : ℕ, (f^[k]) u₀ = (f^[k % p]) u₀ := by
    intro k
    have hkdec : p * (k / p) + k % p = k := Nat.div_add_mod k p
    conv_lhs => rw [← hkdec]
    rw [Function.iterate_add_apply, Function.iterate_mul]
    exact Function.iterate_fixed (f := f^[p]) (hfix (k % p)) (k / p)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆
      Finset.univ.image (fun k : Fin p => (f^[k.val]) u₀) := by
    intro v _
    obtain ⟨k, hk⟩ := M9Gen.effMap_singleSCC_orbit h hscc u₀ v
    rw [Finset.mem_image]
    refine ⟨⟨k % p, Nat.mod_lt _ hp0⟩, Finset.mem_univ _, ?_⟩
    show (f^[k % p]) u₀ = v
    rw [← hred k]
    exact hk
  have h1 := Finset.card_le_card hsub
  have h2 : (Finset.univ.image (fun k : Fin p => (f^[k.val]) u₀)).card ≤ p := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin p)))
      (f := fun k : Fin p => (f^[k.val]) u₀)
  simpa using le_trans h1 h2

/-- **THE COLLAPSE, AS A THEOREM.**  Under `EffMap` plus one `D`-SCC, the orbit map
`k ↦ f^[k] u₀` is a BIJECTION `Fin n → Fin n`: the effect map is a single cycle through all `n`
variables, i.e. exactly the closed track's shape. -/
theorem effMap_singleSCC_bij (h : M9Gen.EffMap T f)
    (hscc : ∀ u v : Fin n, ACap.DepReach T u v) (u₀ : Fin n) :
    Function.Bijective (fun k : Fin n => (f^[k.val]) u₀) := by
  have hex : ∃ k, 0 < k ∧ (f^[k]) u₀ = u₀ := exists_pos_period h hscc u₀
  have hp0 : 0 < Nat.find hex := (Nat.find_spec hex).1
  have hp : (f^[Nat.find hex]) u₀ = u₀ := (Nat.find_spec hex).2
  have hmin : ∀ k, 0 < k → k < Nat.find hex → (f^[k]) u₀ ≠ u₀ := by
    intro k hk0 hkp hkeq
    exact Nat.find_min hex hkp ⟨hk0, hkeq⟩
  have hfix : ∀ m, (f^[Nat.find hex]) ((f^[m]) u₀) = (f^[m]) u₀ := by
    intro m
    have h1 : (f^[Nat.find hex]) ((f^[m]) u₀) = (f^[Nat.find hex + m]) u₀ :=
      (Function.iterate_add_apply f _ m u₀).symm
    rw [h1, Nat.add_comm (Nat.find hex) m, Function.iterate_add_apply, hp]
  have hred : ∀ k : ℕ, (f^[k]) u₀ = (f^[k % Nat.find hex]) u₀ := by
    intro k
    have hkdec : Nat.find hex * (k / Nat.find hex) + k % Nat.find hex = k :=
      Nat.div_add_mod k (Nat.find hex)
    conv_lhs => rw [← hkdec]
    rw [Function.iterate_add_apply, Function.iterate_mul]
    exact Function.iterate_fixed (f := f^[Nat.find hex]) (hfix (k % Nat.find hex)) _
  have hpn : Nat.find hex = n :=
    le_antisymm (period_le h hscc u₀ hp0 hp hmin) (period_ge h hscc u₀ hp0 hp)
  have hsurj : Function.Surjective (fun k : Fin n => (f^[k.val]) u₀) := by
    intro v
    obtain ⟨k, hk⟩ := M9Gen.effMap_singleSCC_orbit h hscc u₀ v
    refine ⟨⟨k % Nat.find hex, lt_of_lt_of_eq (Nat.mod_lt _ hp0) hpn⟩, ?_⟩
    show (f^[k % Nat.find hex]) u₀ = v
    rw [← hred k]
    exact hk
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- **The cycle closes**: the `n`-th iterate returns to the base point. -/
theorem effMap_singleSCC_iterate_n (h : M9Gen.EffMap T f)
    (hscc : ∀ u v : Fin n, ACap.DepReach T u v) (u₀ : Fin n) : (f^[n]) u₀ = u₀ := by
  have hex : ∃ k, 0 < k ∧ (f^[k]) u₀ = u₀ := exists_pos_period h hscc u₀
  have hp : (f^[Nat.find hex]) u₀ = u₀ := (Nat.find_spec hex).2
  have hpn : Nat.find hex = n :=
    le_antisymm
      (period_le h hscc u₀ (Nat.find_spec hex).1 hp
        (fun k hk0 hkp hkeq => Nat.find_min hex hkp ⟨hk0, hkeq⟩))
      (period_ge h hscc u₀ (Nat.find_spec hex).1 hp)
  have hfun : (f^[Nat.find hex]) u₀ = (f^[n]) u₀ := by rw [hpn]
  rw [← hfun]
  exact hp

/-- **The relabelling**: conjugating `f` by the orbit bijection gives the closed track's successor
`M7Profile.succ`.  So an `EffMap` task with one `D`-SCC IS a closed track after renaming the
variables — the report's "up to relabelling", machine-checked. -/
theorem effMap_singleSCC_conj (h : M9Gen.EffMap T f)
    (hscc : ∀ u v : Fin n, ACap.DepReach T u v) (u₀ : Fin n) :
    ∃ e : Fin n ≃ Fin n, (∀ k : Fin n, e k = (f^[k.val]) u₀) ∧
      ∀ k : Fin n, f (e k) = e (M7Profile.succ k) := by
  have hbij := effMap_singleSCC_bij h hscc u₀
  have hiter : (f^[n]) u₀ = u₀ := effMap_singleSCC_iterate_n h hscc u₀
  refine ⟨Equiv.ofBijective _ hbij, fun k => rfl, ?_⟩
  intro k
  show f ((f^[k.val]) u₀) = (f^[(M7Profile.succ k).val]) u₀
  have hval : (M7Profile.succ k).val = (k.val + 1) % n := rfl
  rw [hval, ← Function.iterate_succ_apply' f k.val u₀]
  by_cases hk : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt hk]
  · have hkn : k.val + 1 = n := by have := k.isLt; omega
    have h1 : k.val.succ = n := hkn
    rw [h1, hiter]
    have h2 : k.val + 1 = n := hkn
    rw [h2, Nat.mod_self]
    rfl

end EffCycle

#print axioms Strips11.M4Audit.srcAt_funSrc_noOpFree_necessary
#print axioms Strips11.M4Audit.not_gating_of_bijLicence
#print axioms Strips11.M4Audit.EffCycle.effMap_singleSCC_bij
#print axioms Strips11.M4Audit.EffCycle.effMap_singleSCC_iterate_n
#print axioms Strips11.M4Audit.EffCycle.effMap_singleSCC_conj

/-! ## §4  `LevMech`: the `hjust` condition is FREE on shortest plans

`Justify.exists_shortest_justified` produces ONE shortest plan in which every write that is followed
by another write of the same variable has a witness.  `Justify.justDepth` is the least depth over
such plans, and `LevMech.path6_levels`'s docstring reads the conclusion as "no shortest plan of
`Path6` has at most `n` levels".  The gap is that the `hjust`/`justDepth` restriction might exclude
shortest plans.  It does not: `hjust_of_shortest` proves the condition for EVERY shortest plan, so
`justDepth` is the minimum of `depth` over ALL shortest plans and the docstring's reading is exact.
(Consequently the `hjust` hypotheses carried by `ACap`, `ACSplit` and `NoFreeLap` are not
restrictions on shortest plans either.) -/

namespace Levels

open Strips11.Justify

/-- **EVERY shortest plan has a justification witness for every write that is followed by another
write of the same variable.**  Same argument as `exists_shortest_justified`, but with the plan `π`
given rather than chosen: a missing read would let the first write be deleted. -/
theorem hjust_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none := by
  have hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ relocCount π →
      π.length ≤ π'.length := by
    intro π' hsol' _
    rw [hlen]
    exact Witness.minLen_le hsol'
  intro i hn hj
  obtain ⟨k, h1, h2, h3⟩ := exists_read_between hsol (le_rfl) hmin
    (DetEffect.noOpFree_of_shortest hsol hlen) hn
  have hex : ∃ m, i.1 < m ∧ m < nxt π i ∧ preAt π m = some (wvar π i) := ⟨k.1, h1, h2, h3⟩
  have hsome : (justR π i).isSome := justR_isSome hex
  rw [hj] at hsome
  exact absurd hsome (by simp)

/-- **`minLen ≤ n · depth` FOR EVERY SHORTEST PLAN** (not only for the `justDepth`-minimal one). -/
theorem minLen_le_n_mul_depth_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    Witness.minLen T ≤ n * depth π := by
  have h1 := length_le_n_mul_depth π (hjust_of_shortest hsol hlen)
  rw [hlen] at h1
  exact h1

/-- **`justDepth` is the minimum of `depth` over ALL shortest plans** — the `hjust` restriction
removes nothing. -/
theorem justDepth_le_depth_of_shortest {T : Task (Fin n)} (hT : T.Solvable)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    justDepth T ≤ depth π := by
  classical
  have h1 := Nat.find_min' (exists_justified_depth T hT)
    (m := depth π) ⟨π, hsol, hlen, hjust_of_shortest hsol hlen, rfl⟩
  rwa [justDepth, dif_pos hT]

/-- **THE SHARPENED LEVEL STATEMENT**: if `minLen > n²` then EVERY shortest plan has more than `n`
levels — the literal reading of `LevMech.path6_levels`'s docstring. -/
theorem levels_gt_of_sq_lt_minLen_every {T : Task (Fin n)} (h : n * n < Witness.minLen T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    n < depth π := by
  have h1 := minLen_le_n_mul_depth_of_shortest hsol hlen
  by_contra hc
  have h2 : n * depth π ≤ n * n := Nat.mul_le_mul_left n (by omega)
  omega

/-- `Path6`: EVERY shortest plan has at least 7 levels. -/
theorem path6_every_shortest_ge_seven {π : List (Action (Fin 6))}
    (hsol : Path6.T.Solves π) (hlen : π.length = Witness.minLen Path6.T) :
    7 ≤ depth π := by
  have h : (6 : ℕ) * 6 < Witness.minLen Path6.T := by
    rw [Path6.T_minLen]; decide
  have := levels_gt_of_sq_lt_minLen_every (T := Path6.T) h hsol hlen
  omega

end Levels

#print axioms Strips11.M4Audit.Levels.hjust_of_shortest
#print axioms Strips11.M4Audit.Levels.minLen_le_n_mul_depth_of_shortest
#print axioms Strips11.M4Audit.Levels.justDepth_le_depth_of_shortest
#print axioms Strips11.M4Audit.Levels.path6_every_shortest_ge_seven

/-! ## §5  `M4Lip`'s `T 5` census: the wording "the ten `D`-edges" is off by one

`M4Lip.tn5_srcAt_census` proves `¬ SrcAt` at NINE ordered pairs `(u,v)`, `u ≠ v`, and `SrcAt` at
`(3,4)`.  Addendum 272 reports that as "`SrcAt` holds at exactly one of the ten `D`-edges".  The
census is over the ten ORDERED PAIRS, not over the `D`-edges: `(4,3)` is one of the nine and it is
NOT a `D`-edge of `T 5` (no action reads `x4` and writes `x3`), so the correct count is one of the
NINE `D`-edges among those ten pairs.  Both halves are machine-checked below. -/
namespace Census

open Strips11.TwoGoalAll

/-- No action of `T 5` reads `x4` and writes `x3` (a computable check on the action list). -/
theorem T5_no_dep_43 :
    ¬ ACap.Dep M4Lip.T5 4 3 := by
  have hall : (plan (n := 5) (by omega)).all
      (fun b => !(b.pre.var == (4 : Fin 5) && b.eff.var == (3 : Fin 5))) = true := by decide
  rintro ⟨a, ha, h1, h2⟩
  have hmem : a ∈ plan (n := 5) (by omega) := List.mem_toFinset.mp ha
  rw [List.all_eq_true] at hall
  have h := hall a hmem
  rw [h1, h2] at h
  exact absurd h (by decide)

/-- The nine `D`-edges among the ten ordered pairs of `T 5`, and the non-edge `(4,3)`. -/
theorem T5_dep_census :
    ACap.Dep M4Lip.T5 1 0 ∧ ACap.Dep M4Lip.T5 0 1 ∧ ACap.Dep M4Lip.T5 2 1 ∧
      ACap.Dep M4Lip.T5 4 1 ∧ ACap.Dep M4Lip.T5 0 2 ∧ ACap.Dep M4Lip.T5 1 2 ∧
        ACap.Dep M4Lip.T5 3 2 ∧ ACap.Dep M4Lip.T5 2 3 ∧ ACap.Dep M4Lip.T5 3 4 ∧
          ¬ ACap.Dep M4Lip.T5 4 3 :=
  ⟨⟨dn 1 (by omega), by decide, rfl, rfl⟩, ⟨up 0 (by omega), by decide, rfl, rfl⟩,
   ⟨dn 2 (by omega), by decide, rfl, rfl⟩,
   ⟨jumpUp 1 (by omega) (by omega), by decide, rfl, rfl⟩,
   ⟨jumpDn 1 (by omega) (by omega), by decide, rfl, rfl⟩,
   ⟨up 1 (by omega), by decide, rfl, rfl⟩, ⟨dn 3 (by omega), by decide, rfl, rfl⟩,
   ⟨up 2 (by omega), by decide, rfl, rfl⟩, ⟨up 3 (by omega), by decide, rfl, rfl⟩,
   T5_no_dep_43⟩

end Census

#print axioms Strips11.M4Audit.Census.T5_dep_census

#print axioms Strips11.M4Audit.Census.T5_dep_census
#print axioms Strips11.M4Audit.Census.T5_no_dep_43

end M4Audit
end Strips11
