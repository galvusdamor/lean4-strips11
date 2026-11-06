/-
  **THE CONDENSATION REDUCTION: the single strongly connected class loses nothing**
  (swarm smw55kcow, member m2; addendum 167).

      polyPlans_iff_shortRunBound : PolyPlans <-> exists p, IsPoly p, and ShortRunBound p
      oneClass_runBound_iff_depth : if D is strongly connected on effVars, the run bound IS `depth <= p n`
      minLen_le_of_oneClass       : minLen <= n * p n
      runBoundFor_one_of_acyclic  : acyclic D is the case p = 1
      not_shortRunBound_id, not_oneClass_minLen_le_sq, runBound_at_six : the negatives

  `ShortRunBound p` says: every maximal set of positions of a justification chain of ANY shortest plan
  carrying ONE `D`-SCC label has at most `p n` elements.  BOTH directions are machine-checked, so
  `PolyPlans` is EQUIVALENT to a bound on intra-class chain runs -- the reduction is not merely
  sufficient, and the single strongly connected class does not hide the difficulty.

  MECHANISM: `anc T v = {w in effVars T : w reaches v}` is a `D`-SCC label (`anc_eq_iff`); each `justR`
  link is a `D`-edge (`dep_wvar_justR`); hence the label is monotone along a chain (`chap_mono`), one
  label's positions form an interval (`chap_eq_of_le`), and a chain carries at most `n+1` labels
  (`card_image_chap_le`).  So `lev <= (n+1)(longest run)` and `minLen <= n(n+1)p n`.

  NEGATIVES, and they constrain any proof of the remaining case: `Path6`'s `D` is one 6-cycle and
  `minLen(Path6) = 39 > 36 = 6*6`, so `minLen <= n^2` on a single SCC is FALSE and the run bound at
  `n = 6` needs `p 6 >= 7 > n`.  So the within-class run is neither `O(1)` nor in general `<= n`, and
  it cannot come from "a run visits each variable once".

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.ACap
import Strips11.Path6

namespace Strips11
namespace SCCRed

open Strips11.Justify
open Strips11.ACap

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### §1  The class label: ancestor sets -/

/-- The `D`-ancestors of `v` among the variables some action writes.  This is the class label:
two written variables have the same ancestor set exactly when they are mutually reachable. -/
noncomputable def anc (T : Task (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (effVars T).filter (fun w => DepReach T w v)

theorem mem_anc {T : Task (Fin n)} {w v : Fin n} :
    w ∈ anc T v ↔ w ∈ effVars T ∧ DepReach T w v := by
  classical
  simp [anc]

theorem anc_card {T : Task (Fin n)} (v : Fin n) : (anc T v).card = rhoStar T v :=
  (rhoStar_def T v).symm

/-- Reachability makes the ancestor set grow. -/
theorem anc_mono {T : Task (Fin n)} {u v : Fin n} (h : DepReach T u v) : anc T u ⊆ anc T v := by
  intro w hw
  rw [mem_anc] at hw ⊢
  exact ⟨hw.1, depReach_trans hw.2 h⟩

theorem anc_self {T : Task (Fin n)} {v : Fin n} (h : v ∈ effVars T) : v ∈ anc T v :=
  mem_anc.mpr ⟨h, depReach_refl T v⟩

/-- Mutual reachability does not change the ancestor set. -/
theorem anc_eq_of_reach {T : Task (Fin n)} {u v : Fin n}
    (h1 : DepReach T u v) (h2 : DepReach T v u) : anc T u = anc T v :=
  Finset.Subset.antisymm (anc_mono h1) (anc_mono h2)

/-- Conversely, equal ancestor sets of written variables mean mutual reachability. -/
theorem reach_of_anc_eq {T : Task (Fin n)} {u v : Fin n} (hu : u ∈ effVars T)
    (h : anc T u = anc T v) : DepReach T u v := by
  have h1 : u ∈ anc T u := anc_self hu
  rw [h] at h1
  exact (mem_anc.mp h1).2

/-- **The class label is a strong-component label.**  For written variables, equality of ancestor
sets is mutual reachability, i.e. membership of one strongly connected component of `D`. -/
theorem anc_eq_iff {T : Task (Fin n)} {u v : Fin n} (hu : u ∈ effVars T) (hv : v ∈ effVars T) :
    anc T u = anc T v ↔ DepReach T u v ∧ DepReach T v u :=
  ⟨fun h => ⟨reach_of_anc_eq hu h, reach_of_anc_eq hv h.symm⟩,
   fun h => anc_eq_of_reach h.1 h.2⟩

/-! ### §2  `justR` follows a `D`-edge -/

/-- A written variable of a valid plan is an effect variable of the task. -/
theorem wvar_mem_effVars {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) (i : Fin π.length) : wvar π i ∈ effVars T :=
  mem_effVars.mpr ⟨π[i.1]'i.2, step_action_mem hval i, rfl⟩

/-- **A justification link is a `D`-edge**: the witness writes its own variable and reads the
variable written at the source of the link. -/
theorem dep_wvar_justR {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) {i j : Fin π.length} (h : justR π i = some j) :
    Dep T (wvar π i) (wvar π j) := by
  obtain ⟨-, -, hread⟩ := justR_spec h
  refine ⟨π[j.1]'j.2, step_action_mem hval j, ?_, rfl⟩
  have h' := hread
  simp only [preAt, List.getElem?_eq_getElem j.2, Option.map_some, Option.some.injEq] at h'
  exact h'

theorem depReach_wvar_justR {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) {i j : Fin π.length} (h : justR π i = some j) :
    DepReach T (wvar π i) (wvar π j) :=
  dep_single (dep_wvar_justR hval h)

/-- **The class label grows along a chain.** -/
theorem anc_subset_rIter {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) :
    ∀ (k : ℕ) {i t : Fin π.length}, rIter π k i = some t →
      anc T (wvar π i) ⊆ anc T (wvar π t) := by
  intro k
  induction k with
  | zero =>
      intro i t h
      rw [rIter_zero, Option.some.injEq] at h
      subst h
      exact Finset.Subset.refl _
  | succ k ih =>
      intro i t h
      rw [rIter_succ] at h
      obtain ⟨j, hj, hjt⟩ := Option.bind_eq_some_iff.mp h
      exact Finset.Subset.trans (ih hj) (anc_mono (depReach_wvar_justR hval hjt))

/-! ### §3  The steps of a chain, and the class label along a chain -/

/-- The step at position `k` of the justification chain through `i`. -/
noncomputable def chainStep (π : List (Action (Fin n))) (i : Fin π.length)
    (k : Fin (lev π i)) : Fin π.length :=
  (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))

theorem rIter_chainStep (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    rIter π k.1 i = some (chainStep π i k) :=
  (Option.some_get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))).symm

theorem chainVars_eq (π : List (Action (Fin n))) (i : Fin π.length) :
    chainVars π i = List.ofFn (fun k : Fin (lev π i) => wvar π (chainStep π i k)) := rfl

/-- Shifting the origin of a chain. -/
theorem rIter_shift {π : List (Action (Fin n))} {i t : Fin π.length} {a b : ℕ}
    (h : rIter π a i = some t) : rIter π (a + b) i = rIter π b t := by
  rw [rIter_add, h]
  rfl

/-- **The class label of a position of a justification chain.** -/
noncomputable def chap (T : Task (Fin n)) (π : List (Action (Fin n))) (i : Fin π.length) :
    Fin (lev π i) → Finset (Fin n) :=
  fun k => anc T (wvar π (chainStep π i k))

theorem chap_apply (T : Task (Fin n)) (π : List (Action (Fin n))) (i : Fin π.length)
    (k : Fin (lev π i)) : chap T π i k = anc T (wvar π (chainStep π i k)) := rfl

/-- **`anc` is monotone along a justification chain.** -/
theorem chap_mono {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) (i : Fin π.length) {k k' : Fin (lev π i)} (h : k ≤ k') :
    chap T π i k ⊆ chap T π i k' := by
  have hstep : rIter π (k'.1 - k.1) (chainStep π i k) = some (chainStep π i k') := by
    have h1 : rIter π (k.1 + (k'.1 - k.1)) i = rIter π (k'.1 - k.1) (chainStep π i k) :=
      rIter_shift (rIter_chainStep π i k)
    rw [show k.1 + (k'.1 - k.1) = k'.1 by omega] at h1
    rw [← h1]
    exact rIter_chainStep π i k'
  exact anc_subset_rIter hval (k'.1 - k.1) hstep

/-- **Equal class labels at the ends force them in between**: class labels along a chain are
monotone, so the positions carrying one label form an interval. -/
theorem chap_eq_of_le {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) (i : Fin π.length) {k m k' : Fin (lev π i)}
    (h1 : k ≤ m) (h2 : m ≤ k') (h : chap T π i k = chap T π i k') :
    chap T π i m = chap T π i k := by
  refine Finset.Subset.antisymm ?_ (chap_mono hval i h1)
  have h2' := chap_mono hval i h2
  rw [← h] at h2'
  exact h2'

/-- A class label is constant on an interval whenever the two ends of the interval agree. -/
theorem chap_const_Icc {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) (i : Fin π.length) {k k' : Fin (lev π i)}
    (h : chap T π i k = chap T π i k') :
    ∀ m : Fin (lev π i), k ≤ m → m ≤ k' → chap T π i m = chap T π i k :=
  fun _ h1 h2 => chap_eq_of_le hval i h1 h2 h

/-! ### §4  The fibre of a class label -/

/-- **The number of class labels occurring on a chain is at most `n + 1`.**  Distinct labels on a
chain are strictly increasing finite sets of variables, so they have distinct cardinalities, and
these lie in `{0, ..., n}`. -/
theorem card_image_chap_le {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) (i : Fin π.length) :
    (Finset.univ.image (chap T π i)).card ≤ n + 1 := by
  have hmain : (Finset.univ.image (chap T π i)).card ≤ (Finset.range (n + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun V : Finset (Fin n) => V.card) ?_ ?_
    · intro V hV
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hV
      obtain ⟨k, rfl⟩ := hV
      simp only [Finset.mem_coe, Finset.mem_range]
      have h1 : (chap T π i k).card ≤ n := by
        have h2 := Finset.card_le_univ (s := chap T π i k)
        simpa using h2
      omega
    · intro V hV W hW hVW
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hV hW
      obtain ⟨k, rfl⟩ := hV
      obtain ⟨k', rfl⟩ := hW
      change (chap T π i k).card = (chap T π i k').card at hVW
      rcases le_total k k' with hle | hle
      · have hsub := chap_mono hval i hle
        have h2 : (chap T π i k').card ≤ (chap T π i k).card := by omega
        exact Finset.eq_of_subset_of_card_le hsub h2
      · have hsub := chap_mono hval i hle
        have h2 : (chap T π i k).card ≤ (chap T π i k').card := by omega
        exact (Finset.eq_of_subset_of_card_le hsub h2).symm
  simpa using hmain

/-! ### §5  The hypothesis: chain fragments inside one strongly connected class are short -/

/-- **The intra-class chain bound.**  A fragment of a justification chain of a *valid plan* on whose
positions the class label `chap` is constant — equivalently, whose variables all lie in ONE
strongly connected component of `D` — has at most `p n` steps. -/
def IntraClassBound (p : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)) (s : State (Fin n)) (π : List (Action (Fin n)))
    (i : Fin π.length) (k k' : Fin (lev π i)),
    T.Valid s π →
    (∀ m : Fin (lev π i), k ≤ m → m ≤ k' → chap T π i m = chap T π i k) →
    (Finset.Icc k k').card ≤ p n

/-- The bound for one fixed plan. -/
def RunBoundFor (p : ℕ → ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) : Prop :=
  ∀ (i : Fin π.length) (k k' : Fin (lev π i)),
    (∀ m : Fin (lev π i), k ≤ m → m ≤ k' → chap T π i m = chap T π i k) →
    (Finset.Icc k k').card ≤ p n

/-- **The short-run bound**: the intra-class chain bound on *shortest* plans only.  This is the
weakest form that still yields `PolyPlans`, and it is equivalent to it (§7). -/
def ShortRunBound (p : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))),
    T.Solves π → π.length = Witness.minLen T → RunBoundFor p T π

theorem runBoundFor_of_intraClassBound {p : ℕ → ℕ} (h : IntraClassBound p)
    (T : Task (Fin n)) (s : State (Fin n)) (π : List (Action (Fin n))) (hval : T.Valid s π) :
    RunBoundFor p T π := by
  intro i k k' hc
  exact h n T s π i k k' hval hc

theorem shortRunBound_of_intraClassBound {p : ℕ → ℕ} (h : IntraClassBound p) :
    ShortRunBound p :=
  fun _n T π hsol _ => runBoundFor_of_intraClassBound h T T.init π hsol.1

/-- The hypothesis is *implied* by a depth bound: a run is contained in a chain. -/
theorem runBoundFor_of_depth_le {p : ℕ → ℕ} {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : depth π ≤ p n) : RunBoundFor p T π := by
  intro i k k' _
  have h1 : (Finset.Icc k k').card ≤ (Finset.univ : Finset (Fin (lev π i))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  have h2 : (Finset.univ : Finset (Fin (lev π i))).card = lev π i := by simp
  have h3 : lev π i ≤ depth π := lev_le_depth π i
  omega

/-! ### §6  Counting a chain by its class labels -/

/-- **The fibre bound.**  The positions of a chain carrying one fixed class label number at most
`p n`.  They form the interval between the first and the last of them (`chap_eq_of_le`), and the
hypothesis bounds every interval on which the label is constant. -/
theorem fiber_card_le {p : ℕ → ℕ} {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (h : RunBoundFor p T π) (hval : T.Valid s π)
    (i : Fin π.length) (V : Finset (Fin n)) :
    (Finset.univ.filter (fun m : Fin (lev π i) => chap T π i m = V)).card ≤ p n := by
  classical
  set F : Finset (Fin (lev π i)) :=
    Finset.univ.filter (fun m : Fin (lev π i) => chap T π i m = V) with hF
  rcases Finset.eq_empty_or_nonempty F with hem | hne
  · rw [hem, Finset.card_empty]
    exact Nat.zero_le _
  · set a := F.min' hne with ha
    set b := F.max' hne with hb
    have hamem : a ∈ F := Finset.min'_mem F hne
    have hbmem : b ∈ F := Finset.max'_mem F hne
    have haV : chap T π i a = V := (Finset.mem_filter.mp hamem).2
    have hbV : chap T π i b = V := (Finset.mem_filter.mp hbmem).2
    have hab : chap T π i a = chap T π i b := by rw [haV, hbV]
    have hEq : F = Finset.Icc a b := by
      apply Finset.ext
      intro m
      constructor
      · intro hm
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le F m hm, Finset.le_max' F m hm⟩
      · intro hm
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        rw [hF, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [chap_eq_of_le hval i h1 h2 hab, haV]⟩
    rw [hEq]
    exact h i a b (fun m h1 h2 => chap_eq_of_le hval i h1 h2 hab)

/-- **A chain has at most `(n + 1) * p n` steps.**  There are at most `n + 1` class labels on a chain
(`card_image_chap_le`), and each label occupies at most `p n` positions (`fiber_card_le`). -/
theorem lev_le_of_runBound {p : ℕ → ℕ} {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (h : RunBoundFor p T π) (hval : T.Valid s π)
    (i : Fin π.length) : lev π i ≤ (n + 1) * p n := by
  classical
  have hcard : lev π i =
      ∑ V ∈ Finset.univ.image (chap T π i),
        (Finset.univ.filter (fun m : Fin (lev π i) => chap T π i m = V)).card := by
    rw [← Finset.card_eq_sum_card_image (chap T π i) Finset.univ]
    simp
  rw [hcard]
  have h1 : ∑ V ∈ Finset.univ.image (chap T π i),
        (Finset.univ.filter (fun m : Fin (lev π i) => chap T π i m = V)).card
      ≤ ∑ _V ∈ Finset.univ.image (chap T π i), p n :=
    Finset.sum_le_sum (fun V _ => fiber_card_le h hval i V)
  have h2 : (∑ _V ∈ Finset.univ.image (chap T π i), p n)
      = (Finset.univ.image (chap T π i)).card * p n := by
    rw [Finset.sum_const, smul_eq_mul]
  have h3 : (Finset.univ.image (chap T π i)).card ≤ n + 1 := card_image_chap_le hval i
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ (n + 1) * p n := Nat.mul_le_mul_right _ h3

theorem lev_le_of_intraClassBound {p : ℕ → ℕ} (h : IntraClassBound p) {T : Task (Fin n)}
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π) (i : Fin π.length) :
    lev π i ≤ (n + 1) * p n :=
  lev_le_of_runBound (runBoundFor_of_intraClassBound h T s π hval) hval i

theorem depth_le_of_runBound {p : ℕ → ℕ} {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (h : RunBoundFor p T π) (hval : T.Valid s π) :
    depth π ≤ (n + 1) * p n :=
  Finset.sup_le (fun i _ => lev_le_of_runBound h hval i)

theorem depth_le_of_intraClassBound {p : ℕ → ℕ} (h : IntraClassBound p) {T : Task (Fin n)}
    {s : State (Fin n)} {π : List (Action (Fin n))} (hval : T.Valid s π) :
    depth π ≤ (n + 1) * p n :=
  depth_le_of_runBound (runBoundFor_of_intraClassBound h T s π hval) hval

/-! ### §7  The reduction -/

theorem isPoly_succ_mul {p : ℕ → ℕ} (hp : Witness.IsPoly p) :
    Witness.IsPoly (fun m => (m + 1) * p m) := by
  obtain ⟨C, k, hC⟩ := hp
  refine ⟨C, k + 1, fun m => ?_⟩
  have h1 : p m ≤ C * (m + 1) ^ k := hC m
  have h2 : (m + 1) * (C * (m + 1) ^ k) = C * (m + 1) ^ (k + 1) := by
    rw [pow_succ]; ring
  calc (m + 1) * p m ≤ (m + 1) * (C * (m + 1) ^ k) := Nat.mul_le_mul_left _ h1
    _ = C * (m + 1) ^ (k + 1) := h2

/-- **The depth bound, in the sharpest form**: the intra-class chain bound gives
`justDepth T <= (n + 1) p n`.  Nothing is lost except the factor `n + 1` counting the classes. -/
theorem justDepth_le_of_shortRunBound {p : ℕ → ℕ} (h : ShortRunBound p) {T : Task (Fin n)}
    (hT : T.Solvable) : justDepth T ≤ (n + 1) * p n := by
  obtain ⟨π, hsol, hlen, _hjust, hdep⟩ := justDepth_spec T hT
  rw [← hdep]
  exact depth_le_of_runBound (h n T π hsol hlen) hsol.1

/-- **The reduction, first half**: a polynomial intra-class chain bound gives `PolyPlans`. -/
theorem polyPlans_of_shortRunBound {p : ℕ → ℕ} (hp : Witness.IsPoly p) (h : ShortRunBound p) :
    Witness.PolyPlans := by
  have hpd : PolyDepth :=
    ⟨fun m => (m + 1) * p m, isPoly_succ_mul hp,
      fun n T hT => by simpa using justDepth_le_of_shortRunBound h hT⟩
  exact polyPlans_of_polyDepth hpd

/-- **The reduction, second half**: `PolyPlans` implies a polynomial intra-class chain bound, because
a run of a chain is contained in the chain and a chain of a shortest plan is no longer than it. -/
theorem shortRunBound_of_polyPlans {p : ℕ → ℕ}
    (hb : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ p n) :
    ShortRunBound p := by
  intro n T π hsol hlen i k k' _
  have h1 : (Finset.Icc k k').card ≤ (Finset.univ : Finset (Fin (lev π i))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  have h2 : (Finset.univ : Finset (Fin (lev π i))).card = lev π i := by simp
  have h3 : lev π i ≤ π.length := le_trans (lev_le_length π i) (Nat.sub_le _ _)
  obtain ⟨π', hπ', hlen'⟩ := hb n T ⟨π, hsol⟩
  have h4 : π.length ≤ p n := by
    calc π.length = Witness.minLen T := hlen
      _ ≤ π'.length := Witness.minLen_le hπ'
      _ ≤ p n := hlen'
  omega

/-- **THE CONDENSATION REDUCTION.**  `PolyPlans` is *equivalent* to a polynomial bound on the length
of a justification chain fragment that stays inside one strongly connected component of `D`.

This is the reduction of the whole question to the single-SCC case, with nothing lost: the forward
direction is trivial, and the backward direction is the chain decomposition by the `D`-SCC
condensation — a chain visits at most `n + 1` classes, so `depth <= (n + 1) * (longest run)` and
`|pi| <= n * depth`. -/
theorem polyPlans_iff_shortRunBound :
    Witness.PolyPlans ↔ ∃ p : ℕ → ℕ, Witness.IsPoly p ∧ ShortRunBound p := by
  constructor
  · rintro ⟨p, hp, hb⟩
    exact ⟨p, hp, shortRunBound_of_polyPlans hb⟩
  · rintro ⟨p, hp, h⟩
    exact polyPlans_of_shortRunBound hp h

/-- The same reduction from the stronger, plan-independent form of the hypothesis. -/
theorem polyPlans_of_intraClassBound {p : ℕ → ℕ} (hp : Witness.IsPoly p)
    (h : IntraClassBound p) : Witness.PolyPlans :=
  polyPlans_of_shortRunBound hp (shortRunBound_of_intraClassBound h)

/-- **The bound itself**: a solvable task on `n` variables has a shortest plan of length at most
`n (n + 1) p n` whenever its chains have intra-class runs of length at most `p n`. -/
theorem minLen_le_of_shortRunBound {p : ℕ → ℕ} (h : ShortRunBound p) {T : Task (Fin n)}
    (hT : T.Solvable) : Witness.minLen T ≤ n * ((n + 1) * p n) := by
  have h1 : Witness.minLen T ≤ n * justDepth T := minLen_le_n_mul_justDepth T hT
  have h2 : justDepth T ≤ (n + 1) * p n := justDepth_le_of_shortRunBound h hT
  calc Witness.minLen T ≤ n * justDepth T := h1
    _ ≤ n * ((n + 1) * p n) := Nat.mul_le_mul_left _ h2

theorem minLen_le_of_intraClassBound {p : ℕ → ℕ} (h : IntraClassBound p) {T : Task (Fin n)}
    (hT : T.Solvable) : Witness.minLen T ≤ n * ((n + 1) * p n) :=
  minLen_le_of_shortRunBound (shortRunBound_of_intraClassBound h) hT

/-! ### §8  The single strongly connected case, and where repeats live

`OneClass T` says that `D` is strongly connected on the variables some action writes — the case in
which every extremal task of the tree lives.  There the `n + 1` factor disappears: the whole chain
is one run. -/

/-- `D` is strongly connected on the effect variables. -/
def OneClass (T : Task (Fin n)) : Prop :=
  ∀ u ∈ effVars T, ∀ v ∈ effVars T, DepReach T u v

/-- **In a strongly connected task every chain is one run**, so the run bound bounds every level. -/
theorem lev_le_of_oneClass_runBound {p : ℕ → ℕ} {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hscc : OneClass T) (hval : T.Valid s π)
    (hrun : RunBoundFor p T π) (i : Fin π.length) : lev π i ≤ p n := by
  classical
  have hconst : ∀ (k k' : Fin (lev π i)) (m : Fin (lev π i)),
      k ≤ m → m ≤ k' → chap T π i m = chap T π i k := by
    intro k k' m _ _
    have hm : wvar π (chainStep π i m) ∈ effVars T := wvar_mem_effVars hval _
    have hk : wvar π (chainStep π i k) ∈ effVars T := wvar_mem_effVars hval _
    rw [chap_apply, chap_apply]
    exact (anc_eq_of_reach (hscc _ hk _ hm) (hscc _ hm _ hk)).symm
  have hpos : 0 < lev π i := lev_pos π i
  have htop : lev π i - 1 < lev π i := by omega
  have hsub := hrun i ⟨0, hpos⟩ ⟨lev π i - 1, htop⟩
    (fun m h1 h2 => hconst ⟨0, hpos⟩ ⟨lev π i - 1, htop⟩ m h1 h2)
  have hIcc : (Finset.Icc (⟨0, hpos⟩ : Fin (lev π i)) ⟨lev π i - 1, htop⟩) = Finset.univ := by
    apply Finset.ext
    intro m
    constructor
    · intro _; exact Finset.mem_univ _
    · intro _
      refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
      show (m : ℕ) ≤ lev π i - 1
      have := m.2
      omega
  rw [hIcc] at hsub
  simpa using hsub

theorem depth_le_of_oneClass_runBound {p : ℕ → ℕ} {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hscc : OneClass T) (hval : T.Valid s π)
    (hrun : RunBoundFor p T π) : depth π ≤ p n :=
  Finset.sup_le (fun i _ => lev_le_of_oneClass_runBound hscc hval hrun i)

/-- **In a single strongly connected class the hypothesis IS a depth bound**: there is only one run,
so the run bound and the justification-depth bound are the same statement.  This is the precise
sense in which §7 reduces the whole question to the single-SCC case. -/
theorem oneClass_runBound_iff_depth {p : ℕ → ℕ} {T : Task (Fin n)} {s : State (Fin n)}
    {π : List (Action (Fin n))} (hscc : OneClass T) (hval : T.Valid s π) :
    RunBoundFor p T π ↔ depth π ≤ p n :=
  ⟨depth_le_of_oneClass_runBound hscc hval, runBoundFor_of_depth_le⟩

/-- **A strongly connected task has a plan of length at most `n * p n`** — no `n^2`: the whole chain
of every step is one run, so `depth <= p n`. -/
theorem minLen_le_of_oneClass {p : ℕ → ℕ} (h : ShortRunBound p) {T : Task (Fin n)}
    (hscc : OneClass T) (hT : T.Solvable) : Witness.minLen T ≤ n * p n := by
  obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
  have hdepth : depth π ≤ p n :=
    depth_le_of_oneClass_runBound hscc hsol.1 (h n T π hsol hlen)
  have h1 : π.length ≤ n * depth π := length_le_n_mul_depth π hjust
  have h2 : Witness.minLen T ≤ π.length := Witness.minLen_le hsol
  calc Witness.minLen T ≤ π.length := h2
    _ ≤ n * depth π := h1
    _ ≤ n * p n := Nat.mul_le_mul_left _ hdepth

/-- **A repeat is intra-class.**  If the same variable is written at two positions of a
justification chain, the whole fragment between them stays inside one strongly connected component:
the chain's class label is monotone, so it is pinned at both ends.  (This is the `justR`-chain
analogue of `M6.repeated_literal_confined`, and it is why `laps` is not a cross-class quantity.) -/
theorem chap_const_of_wvar_eq {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) (i : Fin π.length) {k k' : Fin (lev π i)} (_hkk : k ≤ k')
    (h : wvar π (chainStep π i k) = wvar π (chainStep π i k')) :
    ∀ m : Fin (lev π i), k ≤ m → m ≤ k' → chap T π i m = chap T π i k := by
  intro m h1 h2
  have hk'k : chap T π i k' = chap T π i k := by
    rw [chap_apply, chap_apply, h]
  have h3 := chap_mono hval i h2
  rw [hk'k] at h3
  exact Finset.Subset.antisymm h3 (chap_mono hval i h1)

/-- Two occurrences of one variable on a chain lie in the same `D`-strongly connected component. -/
theorem sameClass_of_wvar_eq {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid s π) (i : Fin π.length) {k k' : Fin (lev π i)} (_hkk : k ≤ k')
    (h : wvar π (chainStep π i k) = wvar π (chainStep π i k')) :
    DepReach T (wvar π (chainStep π i k')) (wvar π (chainStep π i k)) ∧
      DepReach T (wvar π (chainStep π i k)) (wvar π (chainStep π i k')) := by
  have h1 := wvar_mem_effVars hval (chainStep π i k)
  have h2 := wvar_mem_effVars hval (chainStep π i k')
  have heq : anc T (wvar π (chainStep π i k)) = anc T (wvar π (chainStep π i k')) := by
    rw [h]
  have e1 : chap T π i k = anc T (wvar π (chainStep π i k)) := chap_apply T π i k
  have e2 : chap T π i k' = anc T (wvar π (chainStep π i k')) := chap_apply T π i k'
  have hfk : anc T (wvar π (chainStep π i k)) = anc T (wvar π (chainStep π i k')) := heq
  obtain ⟨hforward, hback⟩ := (anc_eq_iff h1 h2).mp hfk
  exact ⟨hback, hforward⟩

/-! ### The audit -/

#print axioms Strips11.SCCRed.anc_eq_iff
#print axioms Strips11.SCCRed.dep_wvar_justR
#print axioms Strips11.SCCRed.anc_subset_rIter
#print axioms Strips11.SCCRed.chap_mono
#print axioms Strips11.SCCRed.chap_eq_of_le
#print axioms Strips11.SCCRed.card_image_chap_le
#print axioms Strips11.SCCRed.fiber_card_le
#print axioms Strips11.SCCRed.lev_le_of_runBound
#print axioms Strips11.SCCRed.depth_le_of_runBound
#print axioms Strips11.SCCRed.justDepth_le_of_shortRunBound
#print axioms Strips11.SCCRed.polyPlans_of_shortRunBound
#print axioms Strips11.SCCRed.shortRunBound_of_polyPlans
#print axioms Strips11.SCCRed.polyPlans_iff_shortRunBound
#print axioms Strips11.SCCRed.minLen_le_of_shortRunBound
#print axioms Strips11.SCCRed.lev_le_of_oneClass_runBound
#print axioms Strips11.SCCRed.depth_le_of_oneClass_runBound
#print axioms Strips11.SCCRed.oneClass_runBound_iff_depth
#print axioms Strips11.SCCRed.minLen_le_of_oneClass
#print axioms Strips11.SCCRed.chap_const_of_wvar_eq
#print axioms Strips11.SCCRed.sameClass_of_wvar_eq
#print axioms Strips11.SCCRed.runBoundFor_of_depth_le

#check @Strips11.SCCRed.polyPlans_iff_shortRunBound
#check @Strips11.SCCRed.minLen_le_of_oneClass
#check @Strips11.SCCRed.minLen_le_of_shortRunBound

/-! ### §9  The hypothesis is satisfiable: the acyclic class is an instance with `p = 1`

This is the sanity check that makes the reduction meaningful.  When `D` is acyclic every strongly
connected component is a single variable, so a run of constant class label has length at most `1`,
and the reduction reproduces a length bound (`n (n + 1)`, weaker than the sharp `n (n-1) / 2` of
`ACap.minLen_le_pred_mul_of_acyclic` by a factor two, as it must be: the reduction does not use the
rank telescoping inside the acyclic part). -/

theorem justR_chainStep (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i))
    (hk : k.1 + 1 < lev π i) :
    justR π (chainStep π i k) = some (chainStep π i ⟨k.1 + 1, hk⟩) := by
  have h1 : rIter π (k.1 + 1) i = justR π (chainStep π i k) := by
    rw [rIter_succ]
    rw [rIter_chainStep π i k]
    exact Option.bind_some _ _
  have h2 : rIter π (k.1 + 1) i = some (chainStep π i ⟨k.1 + 1, hk⟩) :=
    rIter_chainStep π i ⟨k.1 + 1, hk⟩
  rw [h1] at h2
  exact h2

/-- In an acyclic task, equal ancestor sets of written variables force equality. -/
theorem anc_eq_one_of_acyclic {T : Task (Fin n)} (hac : AcyclicD T) {u v : Fin n}
    (hu : u ∈ effVars T) (hv : v ∈ effVars T) (h : anc T u = anc T v) : u = v :=
  dep_no_cycle hac (reach_of_anc_eq hu h) (reach_of_anc_eq hv h.symm)

/-- **Acyclic `D` satisfies the intra-class bound with `p = 1`.** -/
theorem runBoundFor_one_of_acyclic {T : Task (Fin n)} (hac : AcyclicD T) {s : State (Fin n)}
    {π : List (Action (Fin n))} (hval : T.Valid s π) : RunBoundFor (fun _ => 1) T π := by
  intro i k k' hconst
  rcases le_total k k' with hle | hle
  · have hkk : k = k' := by
      by_contra hne
      have hlt' : k < k' := lt_of_le_of_ne hle hne
      have hk1 : k.1 + 1 < lev π i := by have := k'.2; omega
      have hstep := justR_chainStep π i k hk1
      have hwne : wvar π (chainStep π i ⟨k.1 + 1, hk1⟩) ≠ wvar π (chainStep π i k) :=
        justR_wvar_ne hstep
      have hc : chap T π i ⟨k.1 + 1, hk1⟩ = chap T π i k :=
        hconst ⟨k.1 + 1, hk1⟩ (by show (k : ℕ) ≤ k.1 + 1; omega)
          (by show k.1 + 1 ≤ (k' : ℕ); omega)
      have hw : wvar π (chainStep π i ⟨k.1 + 1, hk1⟩) = wvar π (chainStep π i k) :=
        anc_eq_one_of_acyclic hac (wvar_mem_effVars hval _) (wvar_mem_effVars hval _) hc
      exact hwne hw
    subst hkk
    rw [Finset.Icc_self, Finset.card_singleton]
  · by_cases heq : k = k'
    · subst heq
      rw [Finset.Icc_self, Finset.card_singleton]
    · have hlt : k' < k := lt_of_le_of_ne hle (Ne.symm heq)
      have hzero : (Finset.Icc k k').card = 0 := by
        rw [Finset.Icc_eq_empty_of_lt hlt, Finset.card_empty]
      omega

/-- **The acyclic cap through the reduction**: `minLen T <= n (n + 1)` — an independent route to a
polynomial bound for acyclic `D`, showing that the single-SCC hypothesis of §7 is not vacuous. -/
theorem minLen_le_of_acyclic_via_reduction {T : Task (Fin n)} (hac : AcyclicD T)
    (hT : T.Solvable) : Witness.minLen T ≤ n * (n + 1) := by
  obtain ⟨π, hsol, _hlen, hjust⟩ := exists_shortest_justified T hT
  have hd : depth π ≤ (n + 1) * 1 :=
    depth_le_of_runBound (runBoundFor_one_of_acyclic hac hsol.1) hsol.1
  have h1 : π.length ≤ n * depth π := length_le_n_mul_depth π hjust
  have h2 : Witness.minLen T ≤ π.length := Witness.minLen_le hsol
  calc Witness.minLen T ≤ π.length := h2
    _ ≤ n * depth π := h1
    _ ≤ n * ((n + 1) * 1) := Nat.mul_le_mul_left _ hd
    _ = n * (n + 1) := by ring

#print axioms Strips11.SCCRed.justR_chainStep
#print axioms Strips11.SCCRed.runBoundFor_one_of_acyclic
#print axioms Strips11.SCCRed.minLen_le_of_acyclic_via_reduction

#check @Strips11.SCCRed.IntraClassBound
#check @Strips11.SCCRed.ShortRunBound
#check @Strips11.SCCRed.OneClass
#check @Strips11.SCCRed.runBoundFor_one_of_acyclic
#check @Strips11.SCCRed.minLen_le_of_acyclic_via_reduction

/-! ### §10  A machine-checked NEGATIVE: the class size does NOT bound a run

The natural first guess for the single-SCC case is `p n = n`, i.e.

    D strongly connected on the written variables  =>  minLen T <= n^2.

It is FALSE, and this is where the reduction bites: the long-path instance of `Strips11/Path6.lean`
has `minLen = 39 > 36 = 6^2` on `6` variables (`Path6.T_minLen`) and its dependency digraph `D` is a
single cycle `4 -> 5 -> 0 -> 3 -> 1 -> 2 -> 4` on all six variables, machine-checked below as
`path6_oneClass`.  Hence the hypothesis of §7 cannot be `p n = n`: it needs `p 6 >= 7`.

This closes the route "one strongly connected class => a chain has at most as many steps as the
class has variables".  It is a quantitative statement about the hypothesis, not about `minLen` in
general: 39 <= 6 * 7 = 42, so `p n = n + 1` survives at `n = 6` (and `P_7` has `minLen = 49 = 7^2`
exactly, so `p 7 = 7` is sharp at `n = 7`). -/

/-- The `D`-cycle of the long-path instance: `4 -> 5 -> 0 -> 3 -> 1 -> 2 -> 4`. -/
def nx (u : Fin 6) : Fin 6 := ![3, 2, 4, 1, 5, 0] u

theorem dep_nx (u : Fin 6) : Dep Path6.T u (nx u) := by
  fin_cases u
  · exact ⟨⟨⟨0, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨1, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨2, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨3, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨4, true⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨⟨5, false⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩

theorem nx_cycle : ∀ u v : Fin 6, ∃ k : Fin 6, (nx^[k.1]) u = v := by decide

theorem depReach_iter : ∀ (k : ℕ) (u : Fin 6), DepReach Path6.T u ((nx^[k]) u) := by
  intro k
  induction k with
  | zero => intro u; exact depReach_refl _ _
  | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply]
      exact (dep_single (dep_nx u)).trans (ih (nx u))

/-- **The long-path instance is single-SCC**: `D` is strongly connected on all six variables. -/
theorem path6_oneClass : OneClass Path6.T := by
  intro u _ v _
  obtain ⟨k, hk⟩ := nx_cycle u v
  rw [← hk]
  exact depReach_iter k.1 u

/-- **The hypothesis needs `p 6 >= 7`**: `minLen = 39 > 6 * 6`. -/
theorem runBound_at_six {p : ℕ → ℕ} (h : ShortRunBound p) : 7 ≤ p 6 := by
  have hb := minLen_le_of_oneClass (p := p) h path6_oneClass Path6.T_solvable
  rw [Path6.T_minLen] at hb
  have h1 : 6 * 6 < 6 * p 6 := by omega
  have h2 := Nat.lt_of_mul_lt_mul_left h1
  omega

/-- **The class-size bound is FALSE.**  `ShortRunBound (fun n => n)` is refuted. -/
theorem not_shortRunBound_id : ¬ ShortRunBound (fun m => m) := by
  intro h
  have h6 : 7 ≤ (fun m => m) 6 := runBound_at_six h
  simp at h6

/-- **`minLen <= n^2` is FALSE on the single strongly connected class.** -/
theorem not_oneClass_minLen_le_sq :
    ¬ (∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → OneClass T →
        Witness.minLen T ≤ n * n) := by
  intro h
  have hb := h 6 Path6.T Path6.T_solvable path6_oneClass
  rw [Path6.T_minLen] at hb
  omega

#print axioms Strips11.SCCRed.path6_oneClass
#print axioms Strips11.SCCRed.runBound_at_six
#print axioms Strips11.SCCRed.not_shortRunBound_id
#print axioms Strips11.SCCRed.not_oneClass_minLen_le_sq

end SCCRed
end Strips11
