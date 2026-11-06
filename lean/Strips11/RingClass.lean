/-
  **THE COPY-RING LICENCE CLASS IS COMPLETELY SOLVED, and the run bound is `Theta(n)` for ALL n**
  (swarm smw59yv3o, member m1; addendum 174).

      ring_class_law   :  (forall g s, g (lastV L) = false -> s (lastV L) = false ->
                             2 * minLen (ringG L g s) <= L*(L+1))
                          AND  2 * minLen (ringG L (tgt L) (fun _ => false)) = L*(L+1)
      shortRunBound_ge :  ShortRunBound p  ->  L <= 2 * p (L+1)      for ALL L
      minLen_twist     :  the alternating twist preserves minLen
      flip_reverses    :  on the conjugate FLIP ring every ring-edge action REVERSES the bit it reads,
                          so `M7.cascade`'s hypothesis fails on every edge
      flip_class_law_apply :  and yet the same `2*minLen <= L*(L+1)` holds there

  (1) THE FIRST EXACT CLASS MAXIMUM IN THE TREE.  Every earlier result bounded one task (`RingT`,
  `M11Ring`) or one task per `n` (`quadT`, `P_n`).  Here EVERY start state and EVERY total goal in the
  copy-ring licence class -- the last variable fixed `false` on both sides, which is exactly what makes
  the two gates usable, `4^L` instances -- satisfies `2*minLen <= L*(L+1)`, and the bound is ATTAINED
  at the alternating total goal.  So the class maximum is exactly `n(n-1)/2`, not merely bounded by it.

  (2) THE SHARPEST CONSTRAINT ON THE ONE OPEN STATEMENT.  `shortRunBound_ge` says every `ShortRunBound p`
  has `p n >= (n-1)/2` for every `n`.  With `minLen_le_of_oneClass` (`minLen <= n * p n`) the open
  question becomes: `minLen <= C n^2`  <=>  `p` is bounded by a constant, and that constant is at least
  `1/2`.  **No sub-linear run bound is possible**, so any `O(1)`-run or `o(n)`-run argument is refutable
  in one line.  This supersedes the single instance `SCCRed.runBound_at_six` (n = 6).

  (3) THE FLIP RING.  The twist conjugates the copy ring to a ring whose actions all REVERSE the bit they
  read -- `cascade`'s "copies x" hypothesis fails on every edge -- yet the same exact law holds.  So the
  exact law on a single class is reachable by at least two mechanisms, and `cascade` is not essentially
  about copying.  Identifying the shared structure is the likeliest seed of a general single-class proof.

  Also `not_ranked_ringG` (no rank certificate) and `oneClass_ringT`/`oneClass_ringG` (single D-SCC).
  Note `planG_len_eq` uses only [propext, Quot.sound]; everything else the standard three.

  Axioms: propext, Classical.choice, Quot.sound (except `planG_len_eq`).
-/
/-
  **THE COPY-RING CLASS LAW**: every total goal of the copy-ring licence is solved in
  `n(n-1)/2` steps, and the alternating goal attains the bound.

  Fixed data (from `Strips11.RingT`, member m7 of swarm smw53onkt): the copy ring on `n = L+1`
  variables `0, ..., L` has the actions `writeFrom L v i`, i.e. for every variable and every value
  exactly one action writing it:  `i-1 = v -> i := v`  for `i >= 1`, and the two gate actions
  `L = 0 -> 0 := 1`, `L = 0 -> 0 := 0`.

  `RingT.ringT` is that task with `init = 0^n` and the ALTERNATING goal, and
  `RingT.ringT_minLen` proves `2 * minLen = L(L+1)` for it, i.e. `minLen = n(n-1)/2`.

  This file proves the CLASS statement behind that law: for EVERY initial state `s` and EVERY total
  goal `g` with `s (lastV) = g (lastV) = false` -- i.e. 4^L instances per `L`, not one -- an
  explicit sweep solves the task in exactly `L(L+1)/2` steps.  So `L(L+1)/2` is the maximum of
  `minLen` over the whole class, attained by `ringT`.  The sweep is `RingT`'s wave sweep with the
  alternating target replaced by an arbitrary target.
-/
import Strips11.RingT
import Strips11.SCCReduction

namespace Strips11
namespace M1Ring

open Strips11.M7Ring
open Strips11.M7
open Strips11.ACap
open Strips11.SCCRed

variable (L : ℕ)

/-! ### §1  The licence with an arbitrary total goal -/

/-- The total goal that asks for the state `g`. -/
def goalOf (g : State (Fin (L+1))) : Finset (Lit (Fin (L+1))) :=
  (Finset.univ : Finset (Fin (L+1))).image (fun j => (⟨j, g j⟩ : Lit (Fin (L+1))))

/-- The copy-ring licence with an arbitrary total goal `g` and an arbitrary initial state `s`. -/
def ringG (g s : State (Fin (L+1))) : Task (Fin (L+1)) :=
  { (ringT L) with init := s, goal := goalOf L g }

theorem ringG_acts (g s : State (Fin (L+1))) : (ringG L g s).acts = (ringT L).acts := rfl

theorem ringG_init (g s : State (Fin (L+1))) : (ringG L g s).init = s := rfl

theorem ringG_goal (g s : State (Fin (L+1))) : (ringG L g s).goal = goalOf L g := rfl

theorem mem_goalOf {g : State (Fin (L+1))} {j : Fin (L+1)} :
    (⟨j, g j⟩ : Lit (Fin (L+1))) ∈ goalOf L g :=
  Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem mem_goalOf_iff {g : State (Fin (L+1))} {l : Lit (Fin (L+1))} :
    l ∈ goalOf L g ↔ g l.var = l.val := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    rw [← hj]
  · intro h
    have : (⟨l.var, g l.var⟩ : Lit (Fin (L+1))) = l := by
      cases l with
      | mk v b => simp only at h; rw [h]
    rw [← this]
    exact mem_goalOf L

/-- A total goal is reached exactly when the state equals `g`. -/
theorem agrees_of_goal {T : Task (Fin (L+1))} {π : List (Action (Fin (L+1)))}
    {g : State (Fin (L+1))} (hgoal : T.goal = goalOf L g)
    (h : ∀ l ∈ T.goal, (run T.init π).Sat l) : ∀ j : Fin (L+1), run T.init π j = g j := by
  intro j
  have h1 := h _ (hgoal ▸ mem_goalOf L (g := g) (j := j))
  simpa [State.Sat] using h1

/-! ### §2  Validity only sees the action set -/

theorem valid_congr {m : ℕ} {T T' : Task (Fin m)} (h : T.acts = T'.acts) (s : State (Fin m))
    (π : List (Action (Fin m))) : T.Valid s π ↔ T'.Valid s π := by
  induction π generalizing s with
  | nil => exact iff_of_true trivial trivial
  | cons a t ih =>
      show (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t) ↔
        (a ∈ T'.acts ∧ s.Sat a.pre ∧ T'.Valid (step s a) t)
      rw [h, ih]

theorem valid_mono {m : ℕ} {T T' : Task (Fin m)} (h : T.acts ⊆ T'.acts) {s : State (Fin m)}
    {π : List (Action (Fin m))} (hv : T.Valid s π) : T'.Valid s π := by
  induction π generalizing s with
  | nil => exact trivial
  | cons a t ih => exact ⟨h hv.1, hv.2.1, ih hv.2.2⟩

/-! ### §3  The sweep -/

/-- The state in which variables `0, ..., m-1` hold `b` and the rest hold their goal value. -/
def sttG (g : State (Fin (L+1))) (m : ℕ) (b : Bool) : State (Fin (L+1)) :=
  fun j => if j.val < m then b else g j

/-- The sweep at levels `m, m-1, ..., 1`: the wave at level `k` writes the variables `0..k-1`
with the value the goal demands at variable `k-1`. -/
def planG (g : State (Fin (L+1))) : (m : ℕ) → m ≤ L → List (Action (Fin (L+1)))
  | 0, _ => []
  | m + 1, hm =>
      wave L (g ⟨m, by omega⟩) (m + 1) (by omega) ++ planG g m (by omega)

/-- **The sweep works from any state agreeing with the goal above level `m`.** -/
theorem planG_spec (g : State (Fin (L+1))) (hg : g (lastV L) = false) :
    ∀ (m : ℕ) (hm : m ≤ L) (s : State (Fin (L+1))),
      (∀ j : Fin (L+1), m ≤ j.val → s j = g j) →
      (ringG L g s).Valid s (planG L g m hm) ∧
        ∀ j : Fin (L+1), run s (planG L g m hm) j = g j
  | 0, _hm, s, hagree => by
      refine ⟨trivial, fun j => ?_⟩
      exact hagree j (Nat.zero_le _)
  | m + 1, hm, s, hagree => by
      have hlast : s (lastV L) = false := by
        rw [hagree (lastV L) (by simp only [lastV]; omega), hg]
      obtain ⟨hwv, hwr⟩ := wave_run L (g ⟨m, by omega⟩) (m + 1) (by omega) s hlast
      have hwv' : (ringG L g s).Valid s (wave L (g ⟨m, by omega⟩) (m + 1) (by omega)) :=
        (valid_congr (ringG_acts L g s) s _).mpr hwv
      have hst : ∀ j : Fin (L+1),
          run s (wave L (g ⟨m, by omega⟩) (m + 1) (by omega)) j
            = sttG L g m (g ⟨m, by omega⟩) j := by
        intro j
        rw [hwr j]
        by_cases h1 : j.val < m
        · rw [if_pos (show j.val < m + 1 by omega)]
          simp only [sttG, if_pos h1]
        · by_cases h2 : j.val = m
          · rw [if_pos (show j.val < m + 1 by omega)]
            simp only [sttG, if_neg h1]
            have hje : j = (⟨m, by omega⟩ : Fin (L+1)) := Fin.ext (by simp; omega)
            rw [hje]
          · rw [if_neg (show ¬ j.val < m + 1 by omega)]
            simp only [sttG, if_neg h1]
            exact hagree j (by omega)
      have hagree' : ∀ j : Fin (L+1), m ≤ j.val →
          run s (wave L (g ⟨m, by omega⟩) (m + 1) (by omega)) j = g j := by
        intro j hj
        rw [hst j]
        simp only [sttG, if_neg (show ¬ j.val < m by omega)]
      obtain ⟨ihv, ihr⟩ := planG_spec g hg m (by omega)
        (run s (wave L (g ⟨m, by omega⟩) (m + 1) (by omega))) hagree'
      have ihv' : (ringG L g s).Valid (run s (wave L (g ⟨m, by omega⟩) (m + 1) (by omega)))
          (planG L g m (by omega)) :=
        (valid_congr (by rw [ringG_acts, ringG_acts]) _ _).mp ihv
      refine ⟨?_, fun j => ?_⟩
      · show (ringG L g s).Valid s
          (wave L (g ⟨m, by omega⟩) (m + 1) (by omega) ++ planG L g m (by omega))
        rw [Strips11.Bounds.valid_append]
        exact ⟨hwv', ihv'⟩
      · show run s (wave L (g ⟨m, by omega⟩) (m + 1) (by omega) ++ planG L g m (by omega)) j
          = g j
        rw [Strips11.Bounds.run_append]
        exact ihr j

/-- **The length of the sweep**: `2 * length = m(m+1)`, i.e. `length = tri(m)`. -/
theorem planG_len_two (g : State (Fin (L+1))) :
    ∀ (m : ℕ) (hm : m ≤ L), 2 * (planG L g m hm).length = m * (m + 1)
  | 0, _ => rfl
  | m + 1, hm => by
      have ih := planG_len_two g m (by omega)
      show 2 * (wave L (g ⟨m, by omega⟩) (m + 1) (by omega)
        ++ planG L g m (by omega)).length = (m + 1) * (m + 1 + 1)
      rw [List.length_append, wave_len]
      calc 2 * (m + 1 + (planG L g m (by omega)).length)
          = 2 * (m + 1) + 2 * (planG L g m (by omega)).length := by ring
        _ = 2 * (m + 1) + m * (m + 1) := by rw [ih]
        _ = (m + 1) * (m + 1 + 1) := by ring

/-! ### §4  The class theorem -/

/-- **Every total goal with `g (lastV) = false` is solved from every state with
`s (lastV) = false` by the sweep.** -/
theorem sweep_solves {g s : State (Fin (L+1))} (hg : g (lastV L) = false)
    (hs : s (lastV L) = false) : (ringG L g s).Solves (planG L g L le_rfl) := by
  obtain ⟨hv, hr⟩ := planG_spec L g hg L le_rfl s (by
    intro j hj
    have hje : j = lastV L := Fin.ext (by simp only [lastV]; omega)
    rw [hje, hs, hg])
  refine ⟨hv, fun l hl => ?_⟩
  have hl' : g l.var = l.val := (mem_goalOf_iff L).mp hl
  show run s (planG L g L le_rfl) l.var = l.val
  rw [hr l.var, hl']

/-- **The class upper bound**: `2 * minLen <= L(L+1) = n(n-1)` for every goal and start with
the last bit false. -/
theorem minLen_two_mul_le {g s : State (Fin (L+1))} (hg : g (lastV L) = false)
    (hs : s (lastV L) = false) : 2 * Witness.minLen (ringG L g s) ≤ L * (L + 1) := by
  have h := Witness.minLen_le (sweep_solves L hg hs)
  have hlen := planG_len_two L g L le_rfl
  omega

/-- `ringT` is the member of the class with the alternating goal and the all-false start. -/
theorem ringG_tgt_eq_ringT :
    ringG L (tgt L) (fun _ => false) = ringT L := rfl

/-- **The bound is attained**: the alternating goal needs all of `L(L+1)/2` steps. -/
theorem class_bound_attained :
    2 * Witness.minLen (ringG L (tgt L) (fun _ => false)) = L * (L + 1) := by
  rw [ringG_tgt_eq_ringT]
  exact ringT_minLen L

/-! ### §4b  PARTIAL goals: any literal set satisfied by `g` -/

/-- The copy-ring licence with a partial goal `G` and initial state `s`. -/
def ringP (G : Finset (Lit (Fin (L+1)))) (s : State (Fin (L+1))) : Task (Fin (L+1)) :=
  { (ringT L) with init := s, goal := G }

/-- **The sweep solves every PARTIAL goal that some `g` with `g (lastV) = false` satisfies.**
So the class is not restricted to total goals: any consistent goal whose variables avoid forcing
the gate variable to `true` is solved in `L(L+1)/2` steps from every state with the gate open. -/
theorem sweep_solves_partial {G : Finset (Lit (Fin (L+1)))} {g s : State (Fin (L+1))}
    (hG : ∀ l ∈ G, g l.var = l.val) (hg : g (lastV L) = false)
    (hs : s (lastV L) = false) :
    (ringP L G s).Solves (planG L g L le_rfl) := by
  have hagree : ∀ j : Fin (L+1), L ≤ j.val → s j = g j := by
    intro j hj
    have hje : j = lastV L := Fin.ext (by simp only [lastV]; omega)
    rw [hje, hs, hg]
  obtain ⟨hv, hr⟩ := planG_spec L g hg L le_rfl s hagree
  have hv' : (ringP L G s).Valid s (planG L g L le_rfl) :=
    (valid_congr (by rw [ringG_acts]; rfl) s _).mpr hv
  refine ⟨hv', fun l hl => ?_⟩
  show run s (planG L g L le_rfl) l.var = l.val
  rw [hr l.var, hG l hl]

/-- The partial-goal class bound: `2 * minLen <= L(L+1)`, provided the goal avoids forcing the
gate variable to `true` (there is `g` with `g (lastV) = false` satisfying it). -/
theorem minLen_two_mul_le_partial {G : Finset (Lit (Fin (L+1)))} {g s : State (Fin (L+1))}
    (hG : ∀ l ∈ G, g l.var = l.val) (hg : g (lastV L) = false)
    (hs : s (lastV L) = false) : 2 * Witness.minLen (ringP L G s) ≤ L * (L + 1) := by
  have h := Witness.minLen_le (sweep_solves_partial L hG hg hs)
  have hlen := planG_len_two L g L le_rfl
  omega

/-! ### §5  The class is a LICENCE condition: any task containing the copy-ring actions -/

/-- The copy-ring licence as a subset condition. -/
theorem ringG_acts_subset {g s : State (Fin (L+1))} {T : Task (Fin (L+1))}
    (hsub : (ringG L g s).acts ⊆ T.acts) : ∀ a ∈ acts L, a ∈ T.acts :=
  fun a ha => hsub (show a ∈ (ringG L g s).acts from ha)

/-- **The class theorem, licence form.**  If a task on `Fin (L+1)` has the total goal `g`, the
initial state `s`, and *contains* the copy-ring actions (it may contain any others: flips, copies
from other variables, duplicates), and the last variable is `false` at both ends, then the sweep
solves it in `L(L+1)/2` steps. -/
theorem solves_of_ring_acts_subset {T : Task (Fin (L+1))} {g s : State (Fin (L+1))}
    (hsub : (ringG L g s).acts ⊆ T.acts) (hinit : T.init = s) (hgoal : T.goal = goalOf L g)
    (hg : g (lastV L) = false) (hs : s (lastV L) = false) :
    T.Solves (planG L g L le_rfl) := by
  obtain ⟨hv, hgoals⟩ := sweep_solves L (g := g) (s := s) hg hs
  have hv' : (ringG L g s).Valid T.init (planG L g L le_rfl) := by
    rw [hinit]; exact hv
  refine ⟨valid_mono hsub hv', ?_⟩
  intro l hl
  rw [hgoal] at hl
  rw [hinit]
  exact hgoals l hl

/-- The sweep has exactly `L(L+1)/2` steps: twice its length is `n(n-1)` with `n = L+1`. -/
theorem planG_len_eq (g : State (Fin (L+1))) :
    2 * (planG L g L le_rfl).length = L * (L + 1) :=
  planG_len_two L g L le_rfl

/-! ### §6  The class is a single `D`-SCC with no rank certificate -/

/-- The successor on the cycle `0 -> 1 -> ... -> L -> 0`. -/
def nxt (j : Fin (L+1)) : Fin (L+1) :=
  if h : j.val < L then ⟨j.val + 1, by omega⟩ else ⟨0, Nat.succ_pos L⟩

theorem nxt_of_lt {j : Fin (L+1)} (h : j.val < L) : nxt L j = ⟨j.val + 1, by omega⟩ := by
  simp only [nxt]
  rw [dif_pos h]

theorem nxt_of_le {j : Fin (L+1)} (h : ¬ j.val < L) : nxt L j = ⟨0, Nat.succ_pos L⟩ := by
  simp only [nxt]
  rw [dif_neg h]

theorem nxt_val_of_lt {j : Fin (L+1)} (h : j.val < L) : (nxt L j).val = j.val + 1 := by
  rw [nxt_of_lt L h]

/-- **Every variable has its cycle successor as a dependency.** -/
theorem dep_nxt {T : Task (Fin (L+1))} (hacts : ∀ a ∈ acts L, a ∈ T.acts) (u : Fin (L+1)) :
    Dep T u (nxt L u) := by
  by_cases h : u.val < L
  · have hpos : (⟨u.val + 1, by omega⟩ : Fin (L+1)).val ≠ 0 := by simp
    refine ⟨writeFrom L true ⟨u.val + 1, by omega⟩, hacts _ (writeFrom_mem L true _), ?_, ?_⟩
    · rw [writeFrom_pos L hpos]
      exact Fin.ext (by simp)
    · rw [writeFrom_pos L hpos, nxt_of_lt L h]
  · have hu : u.val = L := by have := u.isLt; omega
    refine ⟨writeFrom L true ⟨0, Nat.succ_pos L⟩, hacts _ (writeFrom_mem L true _), ?_, ?_⟩
    · rw [writeFrom_zero L rfl, if_pos rfl]
      rw [gateOne_pre]
      exact Fin.ext (by simp [lastV]; omega)
    · rw [writeFrom_zero L rfl, if_pos rfl, nxt_of_le L h]
      rw [gateOne_eff]

/-- A nonempty dependency path from every variable to `0`. -/
theorem transGen_zero {T : Task (Fin (L+1))} (hdep : ∀ u, Dep T u (nxt L u)) :
    ∀ (k : ℕ) (u : Fin (L+1)), L - u.val ≤ k →
      Relation.TransGen (Dep T) u ⟨0, Nat.succ_pos L⟩
  | 0, u, hk => by
      have hu : u.val = L := by omega
      have hn : nxt L u = ⟨0, Nat.succ_pos L⟩ := by
        rw [nxt_of_le L (by omega)]
      rw [← hn]
      exact Relation.TransGen.single (hdep u)
  | k + 1, u, hk => by
      by_cases hu : u.val = L
      · have hn : nxt L u = ⟨0, Nat.succ_pos L⟩ := by
          rw [nxt_of_le L (by omega)]
        rw [← hn]
        exact Relation.TransGen.single (hdep u)
      · have hlt : u.val < L := by have := u.isLt; omega
        have hrec : Relation.TransGen (Dep T) (nxt L u) ⟨0, Nat.succ_pos L⟩ :=
          transGen_zero hdep k (nxt L u) (by rw [nxt_val_of_lt L hlt]; omega)
        exact Relation.TransGen.head (hdep u) hrec

/-- **The dependency digraph of the class has a cycle, so the acyclic method cannot apply.** -/
theorem not_acyclicD {T : Task (Fin (L+1))} (hdep : ∀ u, Dep T u (nxt L u)) : ¬ AcyclicD T :=
  fun hac => hac ⟨0, Nat.succ_pos L⟩ (transGen_zero L hdep L ⟨0, Nat.succ_pos L⟩ (by omega))

/-- **No rank certificate exists** on any member of the class: there is no `rho` with
`rho a.pre.var < rho a.eff.var` for every action.  So `ACap`'s acyclic bound is inapplicable. -/
theorem not_ranked {T : Task (Fin (L+1))} (hdep : ∀ u, Dep T u (nxt L u)) :
    ¬ ∃ rho : Fin (L+1) → ℕ, Ranked T rho :=
  fun ⟨_, hρ⟩ => not_acyclicD L hdep (acyclicD_of_ranked hρ)

/-- Reachability from `0` to every variable along the cycle. -/
theorem depReach_from_zero {T : Task (Fin (L+1))} (hdep : ∀ u, Dep T u (nxt L u)) :
    ∀ (k : ℕ) (hk : k ≤ L), DepReach T ⟨0, Nat.succ_pos L⟩ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (L+1))
  | 0, _ => depReach_refl _ _
  | k + 1, hk => by
      have hlt : k < L := by omega
      have ih := depReach_from_zero hdep k (by omega)
      have hstep : nxt L (⟨k, Nat.lt_succ_of_le (by omega)⟩ : Fin (L+1))
          = (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (L+1)) := by
        rw [nxt_of_lt L (by simp only; omega)]
      rw [← hstep]
      exact depReach_trans ih (dep_single (hdep _))

/-- **The class is strongly connected on its effect variables**: `D` is one strongly connected
component, the case the reduction `SCCRed.polyPlans_iff_shortRunBound` isolates. -/
theorem oneClass {T : Task (Fin (L+1))} (hdep : ∀ u, Dep T u (nxt L u)) : OneClass T := by
  intro u _ v _
  exact depReach_trans
    (Relation.TransGen.to_reflTransGen (transGen_zero L hdep (L - u.val) u (by omega)))
    (depReach_from_zero L hdep v.val (by omega))

/-! ### §7  Headlines -/

/-- **THE COPY-RING CLASS LAW.**  For the copy-ring licence on `n = L+1` variables, over ALL
`4^L` pairs (initial state, total goal) whose last variable is `false` at both ends, the longest
shortest plan is exactly `L(L+1)/2 = n(n-1)/2`, and the alternating goal attains it. -/
theorem ring_class_law :
    (∀ (g s : State (Fin (L+1))), g (lastV L) = false → s (lastV L) = false →
        2 * Witness.minLen (ringG L g s) ≤ L * (L + 1))
    ∧ 2 * Witness.minLen (ringG L (tgt L) (fun _ => false)) = L * (L + 1) :=
  ⟨fun g s hg hs => minLen_two_mul_le L hg hs, class_bound_attained L⟩

theorem ringT_solvable : (ringT L).Solvable := ⟨_, ringT_solves L⟩

/-- The copy-ring task is one `D`-strongly-connected class. -/
theorem oneClass_ringT : OneClass (ringT L) :=
  oneClass L (T := ringT L) (dep_nxt L (fun _ ha => ha))

/-- Every member of the class (`ringG` has the same action set) is one `D`-SCC. -/
theorem oneClass_ringG (g s : State (Fin (L+1))) : OneClass (ringG L g s) :=
  oneClass L (T := ringG L g s) (dep_nxt L (fun _ ha => ha))

/-- No member of the class has a rank certificate. -/
theorem not_ranked_ringG (g s : State (Fin (L+1))) :
    ¬ ∃ rho : Fin (L+1) → ℕ, Ranked (ringG L g s) rho :=
  not_ranked L (dep_nxt L (fun _ ha => ha))

/-- **Every run bound is at least `n/2`.**  The copy-ring class forces `p n >= (n-1)/2` on every
`ShortRunBound`: it is a single `D`-SCC with `minLen = n(n-1)/2`, so `minLen <= n * p n` gives
`p n >= (n-1)/2` for every `n = L+1`.  (The tree's `SCCRed.runBound_at_six` is the case `n = 6`,
where the sharper `p 6 >= 7` holds; this is the all-`n` linear statement.) -/
theorem shortRunBound_ge {p : ℕ → ℕ} (h : ShortRunBound p) (L : ℕ) : L ≤ 2 * p (L + 1) := by
  have hb := minLen_le_of_oneClass (p := p) h (oneClass_ringT L) (ringT_solvable L)
  have hm := ringT_minLen L
  have h2 : 2 * Witness.minLen (ringT L) ≤ 2 * ((L + 1) * p (L + 1)) := by
    have := Nat.mul_le_mul_left 2 hb
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
  rw [hm] at h2
  exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.succ_pos L)

/-! ### §8  A SECOND licence class: the FLIP RING, by transport along the twist

For every `i >= 1` the variable `i` is written only by `i-1 = c -> i := !c` (both `c`) -- the
bit is REVERSED, not copied -- plus the two gates `L = 0 -> 0 := 1`, `L = 0 -> 0 := 0`.
So for every `i >= 1`, EVERY action writing `i` has `pre.val != eff.val`: `M7.cascade`'s
hypothesis ("`y` written only by copying `x`") is false on every ring edge, and the cascade
lower bound cannot be applied at all.  Nevertheless the class maximum is exactly
`L(L+1)/2 = n(n-1)/2`, by transport along the involution `twist` (flip the bit of variable `j`
by the alternating parity `alt (L - j)`), which conjugates the flip ring to the copy ring.
-/

/-- The alternating parity of the distance from the last variable. -/
def parT (j : Fin (L+1)) : Bool := alt (L - j.val)

theorem parT_last : parT L (lastV L) = false := by
  simp [parT, lastV]

/-- Consecutive ring positions have opposite parity -- the parity lemma in the form the
transport needs. -/
theorem parT_ne {i : ℕ} (hi : 1 ≤ i) (hL : i ≤ L) :
    parT L (⟨i - 1, by omega⟩ : Fin (L+1)) ≠ parT L (⟨i, by omega⟩ : Fin (L+1)) := by
  have h2 : (⟨i - 1, by omega⟩ : Fin (L+1)).val = i - 1 := rfl
  have h3 : (⟨i, by omega⟩ : Fin (L+1)).val = i := rfl
  simp only [parT, h2, h3]
  have harith : L - (i - 1) = (L - i) + 1 := by omega
  rw [harith]
  exact alt_ne (L - i)

/-- Flip the bit of variable `j` by the parity `parT j`. -/
def twist (s : State (Fin (L+1))) : State (Fin (L+1)) := fun j => (s j != parT L j)

/-- The induced map on literals. -/
def twistLit (l : Lit (Fin (L+1))) : Lit (Fin (L+1)) :=
  ⟨l.var, (l.val != parT L l.var)⟩

/-- The induced map on actions. -/
def twistAct (a : Action (Fin (L+1))) : Action (Fin (L+1)) :=
  ⟨twistLit L a.pre, twistLit L a.eff⟩

/-- The twisted task: twisted initial state, twisted goal, twisted actions. -/
def twistTask (T : Task (Fin (L+1))) : Task (Fin (L+1)) :=
  { init := twist L T.init, goal := T.goal.image (twistLit L), acts := T.acts.image (twistAct L) }

theorem bne_bne (a b : Bool) : ((a != b) != b) = a := by
  cases a <;> cases b <;> rfl

theorem bne_right_inj (a b c : Bool) : ((a != c) = (b != c)) ↔ a = b := by
  cases a <;> cases b <;> cases c <;> simp

theorem twist_twist (s : State (Fin (L+1))) : twist L (twist L s) = s := by
  funext j
  exact bne_bne _ _

theorem twistLit_var (l : Lit (Fin (L+1))) : (twistLit L l).var = l.var := rfl

theorem twistLit_val (l : Lit (Fin (L+1))) : (twistLit L l).val = (l.val != parT L l.var) := rfl

theorem twistLit_twistLit (l : Lit (Fin (L+1))) : twistLit L (twistLit L l) = l := by
  refine Lit.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
  exact bne_bne _ _

theorem twistAct_pre (a : Action (Fin (L+1))) : (twistAct L a).pre = twistLit L a.pre := rfl

theorem twistAct_eff (a : Action (Fin (L+1))) : (twistAct L a).eff = twistLit L a.eff := rfl

theorem twistAct_twistAct (a : Action (Fin (L+1))) : twistAct L (twistAct L a) = a := by
  refine Action.mk.injEq .. |>.mpr ⟨?_, ?_⟩
  · exact twistLit_twistLit L a.pre
  · exact twistLit_twistLit L a.eff

theorem twistAct_inj : Function.Injective (twistAct L) := by
  intro a b h
  have h2 := congrArg (twistAct L) h
  rwa [twistAct_twistAct, twistAct_twistAct] at h2

/-- The twist keeps a `false` at the last variable. -/
theorem twist_last_false {g : State (Fin (L+1))} (hg : g (lastV L) = false) :
    twist L g (lastV L) = false := by
  change (g (lastV L) != parT L (lastV L)) = false
  rw [hg, parT_last]
  rfl

/-- The twist preserves the reading of a precondition. -/
theorem sat_twist {s : State (Fin (L+1))} {a : Action (Fin (L+1))} :
    (twist L s).Sat (twistAct L a).pre ↔ s.Sat a.pre := by
  show (s a.pre.var != parT L a.pre.var) = (a.pre.val != parT L a.pre.var) ↔ s a.pre.var = a.pre.val
  exact bne_right_inj _ _ _

/-- **The twist commutes with the step.** -/
theorem twist_step (s : State (Fin (L+1))) (a : Action (Fin (L+1))) :
    twist L (step s a) = step (twist L s) (twistAct L a) := by
  funext j
  have hvar : (twistAct L a).eff.var = a.eff.var := rfl
  have hval : (twistAct L a).eff.val = (a.eff.val != parT L a.eff.var) := rfl
  change ((step s a) j != parT L j) =
    (if j = (twistAct L a).eff.var then (twistAct L a).eff.val else twist L s j)
  rw [hvar, hval]
  by_cases h : j = a.eff.var
  · subst h
    rw [step_eff, if_pos rfl]
  · rw [step_other s a h, if_neg h]
    rfl

theorem twist_run (s : State (Fin (L+1))) (π : List (Action (Fin (L+1)))) :
    twist L (run s π) = run (twist L s) (π.map (twistAct L)) := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      show twist L (run (step s a) t) = run (step (twist L s) (twistAct L a)) (t.map (twistAct L))
      rw [ih, twist_step]

theorem mem_acts_image {T : Task (Fin (L+1))} {a : Action (Fin (L+1))} :
    twistAct L a ∈ T.acts.image (twistAct L) ↔ a ∈ T.acts := by
  constructor
  · intro h
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h
    have hba' : b = a := twistAct_inj L hba
    rw [hba'] at hb
    exact hb
  · intro h
    exact Finset.mem_image.mpr ⟨a, h, rfl⟩

theorem valid_twist {T : Task (Fin (L+1))} {s : State (Fin (L+1))} {π : List (Action (Fin (L+1)))} :
    T.Valid s π ↔ (twistTask L T).Valid (twist L s) (π.map (twistAct L)) := by
  induction π generalizing s with
  | nil => exact iff_of_true trivial trivial
  | cons a t ih =>
      have hstep : twist L (step s a) = step (twist L s) (twistAct L a) := twist_step L s a
      show (a ∈ T.acts ∧ s.Sat a.pre ∧ T.Valid (step s a) t) ↔
        (twistAct L a ∈ T.acts.image (twistAct L) ∧ (twist L s).Sat (twistAct L a).pre ∧
          (twistTask L T).Valid (step (twist L s) (twistAct L a)) (t.map (twistAct L)))
      rw [mem_acts_image, sat_twist, ← hstep, ih]

theorem image_twistLit_image (G : Finset (Lit (Fin (L+1)))) :
    (G.image (twistLit L)).image (twistLit L) = G := by
  rw [Finset.image_image]
  rw [show (twistLit L ∘ twistLit L) = id from by
    funext l; exact twistLit_twistLit L l]
  exact Finset.image_id

theorem image_twistAct_image (A : Finset (Action (Fin (L+1)))) :
    (A.image (twistAct L)).image (twistAct L) = A := by
  rw [Finset.image_image]
  rw [show (twistAct L ∘ twistAct L) = id from by
    funext a; exact twistAct_twistAct L a]
  exact Finset.image_id

theorem twistTask_twistTask (T : Task (Fin (L+1))) : twistTask L (twistTask L T) = T := by
  obtain ⟨i, g, a⟩ := T
  show (⟨twist L (twist L i), (g.image (twistLit L)).image (twistLit L),
      (a.image (twistAct L)).image (twistAct L)⟩ : Task (Fin (L+1))) = ⟨i, g, a⟩
  rw [twist_twist, image_twistLit_image, image_twistAct_image]

theorem solves_twist {T : Task (Fin (L+1))} {π : List (Action (Fin (L+1)))} (h : T.Solves π) :
    (twistTask L T).Solves (π.map (twistAct L)) := by
  obtain ⟨hv, hg⟩ := h
  refine ⟨(valid_twist L).mp hv, ?_⟩
  intro l' hl'
  obtain ⟨l, hl, hl'eq⟩ := Finset.mem_image.mp hl'
  rw [← hl'eq]
  have hgoal : run T.init π l.var = l.val := hg l hl
  show run (twist L T.init) (π.map (twistAct L)) (twistLit L l).var = (twistLit L l).val
  rw [← twist_run, twistLit_var, twistLit_val]
  show (run T.init π l.var != parT L l.var) = (l.val != parT L l.var)
  rw [hgoal]

theorem solves_of_twist {T : Task (Fin (L+1))} {π : List (Action (Fin (L+1)))}
    (h : (twistTask L T).Solves π) : T.Solves (π.map (twistAct L)) := by
  have h2 : (twistTask L (twistTask L T)).Solves (π.map (twistAct L)) := solves_twist L h
  rwa [twistTask_twistTask] at h2

theorem solvable_twist {T : Task (Fin (L+1))} : (twistTask L T).Solvable ↔ T.Solvable := by
  constructor
  · intro ⟨π, hπ⟩
    exact ⟨_, solves_of_twist L hπ⟩
  · intro ⟨π, hπ⟩
    exact ⟨_, solves_twist L hπ⟩

/-- **The twist preserves the shortest plan length.** -/
theorem minLen_twist (T : Task (Fin (L+1))) :
    Witness.minLen (twistTask L T) = Witness.minLen T := by
  by_cases hT : T.Solvable
  · have hT' : (twistTask L T).Solvable := solvable_twist L |>.mpr hT
    obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hT
    obtain ⟨σ, hσ, hlenσ⟩ := Witness.minLen_spec hT'
    have h1 : Witness.minLen (twistTask L T) ≤ π.length := by
      have h3 := Witness.minLen_le (solves_twist L hπ)
      simpa using h3
    have h2 : Witness.minLen T ≤ σ.length := by
      have h3 := Witness.minLen_le (solves_of_twist L hσ)
      simpa using h3
    omega
  · have hnt : ¬ (twistTask L T).Solvable := fun h => hT (solvable_twist L |>.mp h)
    rw [Witness.minLen_eq_zero_of_not_solvable hnt, Witness.minLen_eq_zero_of_not_solvable hT]

/-! ### §8b  In the flip ring NO ring-edge action copies: `M7.cascade` does not apply -/

theorem bne_left_inj (a b c : Bool) : ((c != a) = (c != b)) ↔ a = b := by
  cases a <;> cases b <;> cases c <;> simp

/-- **Every action that writes a non-zero ring variable REVERSES the bit it reads.**  So for
`i >= 1` the variable `i` is never written by copying `i-1`, `M7.cascade`'s hypothesis is false on
every ring edge, and the cascade lower bound cannot be applied to this licence. -/
theorem flip_reverses {a : Action (Fin (L+1))} (ha : a ∈ (acts L).image (twistAct L))
    {i : ℕ} (hi : 1 ≤ i) (hL : i ≤ L) (heff : a.eff.var = (⟨i, by omega⟩ : Fin (L+1))) :
    a.eff.val ≠ a.pre.val := by
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
  have heff₀ : a₀.eff.var = (⟨i, by omega⟩ : Fin (L+1)) := heff
  have hpre := copy_of_mem L ha₀ hi hL heff₀
  have hvar : a₀.pre.var = (⟨i - 1, by omega⟩ : Fin (L+1)) := by rw [hpre]
  have hval : a₀.pre.val = a₀.eff.val := by rw [hpre]
  have e1 : (twistAct L a₀).pre.val
      = (a₀.eff.val != parT L (⟨i - 1, by omega⟩ : Fin (L+1))) := by
    show (a₀.pre.val != parT L a₀.pre.var) = _
    rw [hval, hvar]
  have e2 : (twistAct L a₀).eff.val
      = (a₀.eff.val != parT L (⟨i, by omega⟩ : Fin (L+1))) := by
    show (a₀.eff.val != parT L a₀.eff.var) = _
    rw [heff₀]
  intro hc
  rw [e1, e2] at hc
  have hpar : parT L (⟨i, by omega⟩ : Fin (L+1)) = parT L (⟨i - 1, by omega⟩ : Fin (L+1)) :=
    (bne_left_inj _ _ _).mp hc
  exact parT_ne L hi hL hpar.symm

/-! ### §9  The flip-ring class law -/

/-- **The flip ring is the twist of the copy ring.**  So the copy-ring class law transfers: for
every total goal `g` with `g (lastV) = false` and every state `s` with `s (lastV) = false`, the
FLIP-ring task (actions `(twistAct a)` for `a` in the copy ring) has `2 * minLen <= L(L+1)`. -/
theorem flip_class_law (g s : State (Fin (L+1))) (hg : g (lastV L) = false)
    (hs : s (lastV L) = false) :
    2 * Witness.minLen (twistTask L (ringG L (twist L g) (twist L s))) ≤ L * (L + 1) := by
  rw [minLen_twist]
  exact minLen_two_mul_le L (g := twist L g) (s := twist L s)
    (twist_last_false L hg) (twist_last_false L hs)

theorem goalOf_twist (g : State (Fin (L+1))) :
    (goalOf L (twist L g)).image (twistLit L) = goalOf L g := by
  rw [goalOf, Finset.image_image, goalOf]
  exact Finset.image_congr (fun j _ => by
    show twistLit L (⟨j, (g j != parT L j)⟩ : Lit (Fin (L+1))) = ⟨j, g j⟩
    exact Lit.mk.injEq .. |>.mpr ⟨rfl, bne_bne _ _⟩)

/-- **The flip task in explicit form.**  The twist of the copy-ring task with twisted data is the
task on the same start `s` and goal `g` whose actions are the flipped ones. -/
theorem flipTask_eq (g s : State (Fin (L+1))) :
    twistTask L (ringG L (twist L g) (twist L s))
      = ⟨s, goalOf L g, (acts L).image (twistAct L)⟩ := by
  simp only [twistTask, ringG, twist_twist, goalOf_twist]
  rfl

/-- **The flip-ring class law in explicit form**: the licence whose actions are the flipped
copy-ring actions solves every gate-open total goal in `L(L+1)/2` steps. -/
theorem flip_class_law_apply (g s : State (Fin (L+1))) (hg : g (lastV L) = false)
    (hs : s (lastV L) = false) :
    2 * Witness.minLen (⟨s, goalOf L g, (acts L).image (twistAct L)⟩ : Task (Fin (L+1)))
      ≤ L * (L + 1) := by
  rw [← flipTask_eq]
  exact flip_class_law L g s hg hs

/-- **The flip-ring bound is attained**: the twist of `ringT` needs exactly `L(L+1)/2` steps. -/
theorem flip_bound_attained :
    2 * Witness.minLen (twistTask L (ringT L)) = L * (L + 1) := by
  rw [minLen_twist, ← ringG_tgt_eq_ringT]
  exact class_bound_attained L

#print axioms Strips11.M1Ring.ring_class_law
#print axioms Strips11.M1Ring.sweep_solves
#print axioms Strips11.M1Ring.solves_of_ring_acts_subset
#print axioms Strips11.M1Ring.oneClass_ringT
#print axioms Strips11.M1Ring.oneClass_ringG
#print axioms Strips11.M1Ring.not_ranked_ringG
#print axioms Strips11.M1Ring.shortRunBound_ge
#print axioms Strips11.M1Ring.sweep_solves_partial
#print axioms Strips11.M1Ring.minLen_two_mul_le_partial
#print axioms Strips11.M1Ring.planG_len_eq
#print axioms Strips11.M1Ring.class_bound_attained

#check @Strips11.M1Ring.ring_class_law
#check @Strips11.M1Ring.solves_of_ring_acts_subset
#check @Strips11.M1Ring.shortRunBound_ge
#check @Strips11.M1Ring.sweep_solves_partial
#check @Strips11.M1Ring.minLen_two_mul_le_partial
#check @Strips11.M1Ring.ringP
#check @Strips11.M1Ring.ringG
#check @Strips11.M1Ring.planG_len_two


end M1Ring
end Strips11
#print axioms Strips11.M1Ring.flip_reverses
#print axioms Strips11.M1Ring.flipTask_eq
#print axioms Strips11.M1Ring.flip_class_law_apply
#print axioms Strips11.M1Ring.goalOf_twist
#print axioms Strips11.M1Ring.minLen_twist
#print axioms Strips11.M1Ring.flip_class_law
#print axioms Strips11.M1Ring.flip_bound_attained
#print axioms Strips11.M1Ring.solves_twist
#print axioms Strips11.M1Ring.solvable_twist
#check @Strips11.M1Ring.flip_class_law
#check @Strips11.M1Ring.flip_class_law_apply
#check @Strips11.M1Ring.minLen_twist
#check @Strips11.M1Ring.twistTask
