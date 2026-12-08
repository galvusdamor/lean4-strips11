/-
  THE RUNS PROBLEM: the maximal runs of `S`-writes in a shortest plan.

  `ResetRank` records the frontier exactly: an acyclic rank off `S` charges every `S`-write, and no
  rank on `V \ S` can bound the `S`-writes at all, so the only handle on them is `2^|S|` per
  *maximal run*, and the number of runs is invisible to the rank.  This file makes that a theorem
  and settles the three candidate classes the round's brief proposed.

  * `runs S pi` -- the maximal runs of `S`-writes of `pi`, in order;
  * `card_filter_le_runs` : in a shortest plan `#S-writes <= #runs * 2^|S|` (the per-run
    `ResetRank.block_le_two_pow` summed over the runs);
  * `minLen_le_of_runs` : the framework with the number of runs as its ONE parameter,
    `minLen T <= (K * 2^|S| + 1) * (Sigma rho + 1)`; so the runs problem is exactly "bound `K`";
  * `length_le_runs_singleton` : for `|S| = 1` every run is a single step, so `K` is the write
    profile of that variable.  In a single `D`-SCC the only `S` with an acyclic rank off `S` is a
    feedback vertex set, so on the reduced case the runs problem and the profile problem are the
    same problem, not two;
  * `minLen_le_sum_rank_of_unread` : candidate (b) is not a new class.  If a variable of `S` is
    read by no action and `brTask T S` carries a rank, then `T` itself carries a rank, so the task
    is in `ACap` and the bound is `tri n`;
  * `runs_length_le_succ_offCount` : candidate (c) is a tally, not a constraint: the number of runs
    is at most the number of non-`S` writes plus one, always;
  * `Ex4.class_A_fails` : candidate (a) FAILS as a one-run class.  A certified 4-variable task whose
    `S`-writes are read-closed, with `S` a two-variable `D`-cycle, where `minLen = 3` and the
    shortest plan has TWO maximal runs of `S`-writes (the two `S`-writes are gated by the off-`S`
    variable `x1` in opposite directions and `x1` can only be turned on);
  * `minLen_le_of_one_run`, `length_le_of_feedback_vertex` : the framework at `K = 1`, and at a
    single feedback vertex, where it says `|pi| <= (2 * wcnt pi v + 1) * (Sigma rho + 1)` -- the
    runs problem on the reduced case is the write-profile problem.

  Nothing here bounds `K` on a class with cyclic `D`; that is the remaining problem, and §3 says
  precisely what it is.  No `sorry`.
-/
import Strips11.ResetRank
import Strips11.SegBound

namespace Strips11
namespace Runs

open Strips11.CoreRank
open Strips11.ACap
open Strips11.ResetRank

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-! ### §1  The maximal runs of `S`-writes -/

/-- The predicate "this action writes into `S`", as a `Bool`. -/
def wB (S : Finset (Fin n)) (a : Action (Fin n)) : Bool := a.eff.var ∈ S

theorem wB_eq (S : Finset (Fin n)) (a : Action (Fin n)) : wB S a = true ↔ a.eff.var ∈ S := by
  simp [wB]

theorem filter_wB (S : Finset (Fin n)) (l : List (Action (Fin n))) :
    l.filter (wB S) = l.filter (fun a => a.eff.var ∈ S) := rfl

theorem wB_eq_false (S : Finset (Fin n)) (a : Action (Fin n)) :
    wB S a = false ↔ a.eff.var ∉ S := by
  simp [wB]

/-- The maximal runs of `S`-writes of a plan, in order.  The head run is the first step together
with the `S`-writes that immediately follow it. -/
def runs (S : Finset (Fin n)) : List (Action (Fin n)) → List (List (Action (Fin n)))
  | [] => []
  | a :: t =>
      if wB S a then
        (a :: t.takeWhile (wB S)) :: runs S (t.dropWhile (wB S))
      else runs S t
termination_by π => π.length
decreasing_by
  · have h := List.length_dropWhile_le (p := wB S) t
    simp_wf
    omega
  · simp_wf

/-- **The runs cover exactly the `S`-writes.** -/
theorem runs_flatten (S : Finset (Fin n)) (π : List (Action (Fin n))) :
    (runs S π).flatten = π.filter (wB S) := by
  induction π using runs.induct S with
  | case1 => rw [runs]; rfl
  | case2 a t ha ih =>
      have hsplit : t.takeWhile (wB S) ++ t.dropWhile (wB S) = t :=
        List.takeWhile_append_dropWhile ..
      have htw : (t.takeWhile (wB S)).filter (wB S) = t.takeWhile (wB S) :=
        List.filter_eq_self.mpr (fun b hb => List.mem_takeWhile_imp hb)
      have h1 : (t.filter (wB S))
          = (t.takeWhile (wB S)) ++ (t.dropWhile (wB S)).filter (wB S) := by
        conv_lhs => rw [← hsplit]
        rw [List.filter_append, htw]
      have hR : (a :: t).filter (wB S)
          = (a :: t.takeWhile (wB S)) ++ (t.dropWhile (wB S)).filter (wB S) := by
        simp only [List.filter_cons, if_pos ha, h1, List.cons_append]
      have step : ((a :: t.takeWhile (wB S)) :: runs S (t.dropWhile (wB S))).flatten
          = (a :: t.takeWhile (wB S)) ++ (t.dropWhile (wB S)).filter (wB S) := by
        simp only [List.flatten_cons, ih, List.cons_append]
      rw [runs, if_pos ha, step]
      exact hR.symm
  | case3 a t ha ih =>
      rw [runs, if_neg ha, List.filter_cons, if_neg ha]
      exact ih

/-- Every run consists of `S`-writes. -/
theorem mem_runs_imp (S : Finset (Fin n)) :
    ∀ {π : List (Action (Fin n))} {σ : List (Action (Fin n))}, σ ∈ runs S π →
      ∀ a ∈ σ, a.eff.var ∈ S := by
  intro π
  induction π using runs.induct S with
  | case1 => intro σ h; rw [runs] at h; exact absurd h (List.not_mem_nil)
  | case2 a t ha ih =>
      intro σ h
      rw [runs, if_pos ha] at h
      rcases List.mem_cons.mp h with rfl | hmem
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact wB_eq S b |>.mp ha
        · exact wB_eq S b |>.mp (List.mem_takeWhile_imp hb')
      · exact ih hmem
  | case3 a t ha ih =>
      intro σ h
      rw [runs, if_neg ha] at h
      exact ih h

/-- Runs are never empty. -/
theorem runs_ne_nil (S : Finset (Fin n)) :
    ∀ {π : List (Action (Fin n))} {σ : List (Action (Fin n))}, σ ∈ runs S π → σ ≠ [] := by
  intro π
  induction π using runs.induct S with
  | case1 => intro σ h; rw [runs] at h; exact absurd h (List.not_mem_nil)
  | case2 a t ha ih =>
      intro σ h
      rw [runs, if_pos ha] at h
      rcases List.mem_cons.mp h with rfl | hmem
      · simp
      · exact ih hmem
  | case3 a t ha ih =>
      intro σ h
      rw [runs, if_neg ha] at h
      exact ih h

/-- **Every run is a contiguous interval of the plan**: it has a prefix/suffix decomposition,
which is what `ResetRank.block_le_two_pow` consumes. -/
theorem exists_split_of_mem_runs (S : Finset (Fin n)) :
    ∀ {π : List (Action (Fin n))} {σ : List (Action (Fin n))}, σ ∈ runs S π →
      ∃ π₁ π₂, π = π₁ ++ σ ++ π₂ := by
  intro π
  induction π using runs.induct S with
  | case1 => intro σ h; rw [runs] at h; exact absurd h (List.not_mem_nil)
  | case2 a t ha ih =>
      intro σ h
      rw [runs, if_pos ha] at h
      rcases List.mem_cons.mp h with rfl | hmem
      · refine ⟨[], t.dropWhile (wB S), ?_⟩
        rw [List.nil_append, List.cons_append, List.takeWhile_append_dropWhile]
      · obtain ⟨π₁, π₂, hdec⟩ := ih hmem
        have hid : a :: t = (a :: t.takeWhile (wB S)) ++ t.dropWhile (wB S) := by
          rw [List.cons_append, List.takeWhile_append_dropWhile]
        refine ⟨(a :: t.takeWhile (wB S)) ++ π₁, π₂, ?_⟩
        rw [hid, hdec]
        simp [List.append_assoc]
  | case3 a t ha ih =>
      intro σ h
      rw [runs, if_neg ha] at h
      obtain ⟨π₁, π₂, hdec⟩ := ih h
      exact ⟨a :: π₁, π₂, by rw [hdec]; simp [List.append_assoc]⟩

/-- The `S`-writes add up over the runs. -/
theorem card_filter_eq_sum_runs (S : Finset (Fin n)) (π : List (Action (Fin n))) :
    (π.filter (fun a => a.eff.var ∈ S)).length = ((runs S π).map List.length).sum := by
  rw [← filter_wB S π]
  conv_lhs => rw [← runs_flatten S π]
  exact List.length_flatten

/-! ### §2  The counting: `#S-writes <= #runs * 2^|S|` in a shortest plan -/

/-- A list of runs, each of length at most `c`, has total length at most `c` per run. -/
theorem sum_map_length_le (l : List (List (Action (Fin n)))) (c : ℕ)
    (h : ∀ σ ∈ l, σ.length ≤ c) : (l.map List.length).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons σ t ih =>
      have hσ : σ.length ≤ c := h σ (by simp)
      have ht : ∀ x ∈ t, x.length ≤ c := fun x hx => h x (by simp [hx])
      have h1 : (t.map List.length).sum ≤ t.length * c := ih ht
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

/-- **THE RUN BOUND, SUMMED.**  In a shortest plan the number of `S`-writes is at most `2^|S|` per
maximal run: `ResetRank.block_le_two_pow` applied to each run, using that every run is a contiguous
interval of the plan. -/
theorem card_filter_le_runs (T : Task (Fin n)) (S : Finset (Fin n))
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    (π.filter (fun a => a.eff.var ∈ S)).length ≤ (runs S π).length * 2 ^ S.card := by
  rw [card_filter_eq_sum_runs S π]
  refine sum_map_length_le _ _ ?_
  intro σ hσ
  obtain ⟨π₁, π₂, hdec⟩ := exists_split_of_mem_runs S hσ
  have h := block_le_two_pow T S hsol hlen (π₁ := π₁) (σ := σ) (π₂ := π₂) hdec
    (mem_runs_imp S hσ)
  omega

/-- If every run is nonempty, the number of runs is at most the total of their lengths. -/
theorem length_le_sum_map_length (l : List (List (Action (Fin n))))
    (h : ∀ σ ∈ l, 0 < σ.length) : l.length ≤ (l.map List.length).sum := by
  induction l with
  | nil => simp
  | cons σ t ih =>
      have hσ : 0 < σ.length := h σ (by simp)
      have ht : ∀ x ∈ t, 0 < x.length := fun x hx => h x (by simp [hx])
      have h1 := ih ht
      rw [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-! ### §3  The framework with the number of runs as its only parameter -/

/-- **THE RUNS FRAMEWORK.**  If a shortest plan `π` has `K` maximal runs of `S`-writes then
`|π| <= (K * 2^|S| + 1) * (Sigma rho + 1)`, for any rank `rho` off `S`.  Bounding `minLen` on a
class therefore reduces to bounding `K` and `Sigma rho` there, and to nothing else. -/
theorem length_le_of_shortest_runs (T : Task (Fin n)) (hT : T.Solvable)
    (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : Ranked (brTask T S) ρ)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    π.length ≤ ((runs S π).length * 2 ^ S.card + 1)
      * (∑ v ∈ effVars (brTask T S), ρ v + 1) := by
  have h1 := length_le_of_shortest_rank_off T hT S ρ hρ hsol hlen
  have h2 := card_filter_le_runs T S hsol hlen
  set j := (π.filter (fun a => a.eff.var ∈ S)).length with hj
  set P := (∑ v ∈ effVars (brTask T S), ρ v) with hP
  set K := (runs S π).length * 2 ^ S.card + 1 with hK
  have h3 : j + 1 ≤ K := by omega
  calc π.length ≤ (j + 1) * P + j := h1
    _ ≤ (j + 1) * P + K := by omega
    _ ≤ K * P + K := by
        have := Nat.mul_le_mul_right P h3
        omega
    _ = K * (P + 1) := by ring

/-- **`minLen` from a runs bound.**  If every shortest plan of `T` has at most `K` maximal runs of
`S`-writes then `minLen T <= (K * 2^|S| + 1) * (Sigma rho + 1)`. -/
theorem minLen_le_of_runs (T : Task (Fin n)) (hT : T.Solvable)
    (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : Ranked (brTask T S) ρ) (K : ℕ)
    (hK : ∀ (π : List (Action (Fin n))), T.Solves π → π.length = Witness.minLen T →
      (runs S π).length ≤ K) :
    Witness.minLen T ≤ (K * 2 ^ S.card + 1) * (∑ v ∈ effVars (brTask T S), ρ v + 1) := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec hT
  have h1 := length_le_of_shortest_runs T hT S ρ hρ hsol hlen
  have h2 := hK π hsol hlen
  have h3 : (runs S π).length * 2 ^ S.card + 1 ≤ K * 2 ^ S.card + 1 := by
    have h4 := Nat.mul_le_mul_right (2 ^ S.card) h2
    omega
  have h4 := Nat.mul_le_mul_right (∑ v ∈ effVars (brTask T S), ρ v + 1) h3
  rw [← hlen]
  exact le_trans h1 h4

/-! ### §4  `|S| = 1`: the runs problem IS the write-profile problem -/

/-- **With `|S| = 1` every run is a single step** (`block_le_two_pow` at `|S| = 1`), hence the
number of runs is at most the write count of that variable.  In a single `D`-SCC the only `S` with
an acyclic rank off `S` is a feedback vertex set, so on the reduced case the runs problem and the
profile problem `wcnt pi v` coincide: bounding one bounds the other. -/
theorem runs_length_eq_wcnt (T : Task (Fin n)) (S : Finset (Fin n)) (hS1 : S.card = 1)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    (runs S π).length = (π.filter (fun a => a.eff.var ∈ S)).length := by
  have hbound : ∀ σ ∈ runs S π, σ.length ≤ 1 := by
    intro σ hσ
    obtain ⟨π₁, π₂, hdec⟩ := exists_split_of_mem_runs S hσ
    have h := block_le_two_pow T S hsol hlen (π₁ := π₁) (σ := σ) (π₂ := π₂) hdec
      (mem_runs_imp S hσ)
    rw [hS1] at h
    simpa using h
  have hne : ∀ σ ∈ runs S π, 0 < σ.length := by
    intro σ hσ
    exact List.length_pos_iff.mpr (runs_ne_nil S hσ)
  have h1 : (runs S π).length ≤ ((runs S π).map List.length).sum :=
    length_le_sum_map_length _ hne
  have h2 : ((runs S π).map List.length).sum ≤ (runs S π).length * 1 :=
    sum_map_length_le (runs S π) 1 hbound
  rw [card_filter_eq_sum_runs S π]
  omega

/-- The `<=` half, in the form used below. -/
theorem length_le_runs_singleton (T : Task (Fin n)) (S : Finset (Fin n)) (hS1 : S.card = 1)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    (runs S π).length ≤ (π.filter (fun a => a.eff.var ∈ S)).length :=
  le_of_eq (runs_length_eq_wcnt T S hS1 hsol hlen)

/-! ### §5  Candidate (b) of the brief: unread `S` puts the task in `ACap` -/

/-- **A variable that no action reads has no `D`-out-edge.** -/
theorem not_dep_of_unread (T : Task (Fin n)) {v : Fin n}
    (hread : ∀ a ∈ T.acts, a.pre.var ≠ v) {w : Fin n} : ¬ Dep T v w := by
  intro h
  obtain ⟨a, ha, hpre, -⟩ := h
  exact hread a ha hpre

/-- **Candidate (b) of the brief is not a new class.**  If no action reads a variable of `S` and
`brTask T S` carries a rank, then `T` itself carries a rank (`0` on `S`, `1 + rho` off it).  So the
"ignorable" class of `ResetRank.minLen_le_of_ignorable` on an unread `S` sits inside the acyclic
class and inherits `tri n`, with no unipolarity and no hypothesis on the goal. -/
theorem ranked_of_unread_brTask (T : Task (Fin n)) (S : Finset (Fin n))
    (hread : ∀ a ∈ T.acts, a.pre.var ∉ S) {ρ : Fin n → ℕ} (hρ : Ranked (brTask T S) ρ) :
    Ranked T (fun v => if v ∈ S then (∑ w, ρ w) + 2 else ρ v + 1) := by
  intro a ha
  have hpre : a.pre.var ∉ S := hread a ha
  have hle : ρ a.pre.var ≤ ∑ w, ρ w := Finset.single_le_sum (fun i _ => Nat.zero_le _)
    (Finset.mem_univ _)
  by_cases heff : a.eff.var ∈ S
  · simp only [hpre, heff, if_false, if_true]
    omega
  · have hlt : ρ a.pre.var < ρ a.eff.var := hρ a (mem_brTask.mpr ⟨ha, heff⟩)
    simp only [hpre, heff, if_false]
    omega

/-- The resulting `ACap` bound on an unread `S`: no unipolarity, and the goal may mention `S`
freely.  So candidate (b) adds nothing to the record. -/
theorem minLen_le_sum_rank_of_unread (T : Task (Fin n)) (hT : T.Solvable) (S : Finset (Fin n))
    (hread : ∀ a ∈ T.acts, a.pre.var ∉ S) {ρ : Fin n → ℕ} (hρ : Ranked (brTask T S) ρ) :
    Witness.minLen T ≤ ∑ v ∈ effVars T, (if v ∈ S then (∑ w, ρ w) + 2 else ρ v + 1) :=
  minLen_le_sum_rank T hT (ranked_of_unread_brTask T S hread hρ)

/-! ### §6  Candidate (c) of the brief: the run count is at most the non-`S` write count -/

/-- The `dropWhile` of the `S`-writes is empty, or starts with a non-`S` write. -/
theorem dropWhile_runs_head (S : Finset (Fin n)) (t : List (Action (Fin n))) :
    t.dropWhile (wB S) = []
      ∨ ∃ b u, t.dropWhile (wB S) = b :: u ∧ wB S b = false := by
  induction t with
  | nil => exact Or.inl rfl
  | cons a u ih =>
      by_cases ha : wB S a = true
      · rw [List.dropWhile_cons_of_pos ha]; exact ih
      · exact Or.inr ⟨a, u, List.dropWhile_cons_of_neg ha, by simpa using ha⟩

/-- The slack: `1` if the plan is empty or starts with an `S`-write, `0` otherwise. -/
def headSlack (S : Finset (Fin n)) : List (Action (Fin n)) → ℕ
  | [] => 1
  | a :: _ => if a.eff.var ∈ S then 1 else 0

theorem headSlack_le_one (S : Finset (Fin n)) (π : List (Action (Fin n))) :
    headSlack S π ≤ 1 := by
  match π with
  | [] => simp [headSlack]
  | a :: _ => by_cases ha : a.eff.var ∈ S <;> simp [headSlack, ha]

/-- **THE BLOCK ACCOUNTING**: the number of maximal runs of `S`-writes of a plan is at most the
number of non-`S` writes plus the head slack. -/
theorem runs_length_le_add_headSlack (S : Finset (Fin n)) :
    ∀ (m : ℕ) (π : List (Action (Fin n))), π.length = m →
      (runs S π).length ≤ (π.filter (fun a => a.eff.var ∉ S)).length + headSlack S π := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro π hlen
    match π with
    | [] => simp [runs, headSlack]
    | b :: t =>
      by_cases hb : b.eff.var ∈ S
      · -- the head writes `S`: the head run is consumed, and the rest starts with a non-`S` write
        set τ := t.dropWhile (wB S) with hτdef
        have hsplit : (b :: t)
            = (b :: t.takeWhile (wB S)) ++ τ := by
          rw [hτdef, List.cons_append, List.takeWhile_append_dropWhile]
        have hoff : ((b :: t).filter (fun a => a.eff.var ∉ S))
            = τ.filter (fun a => a.eff.var ∉ S) := by
          conv_lhs => rw [hsplit]
          rw [List.filter_append]
          have hnil : (b :: t.takeWhile (wB S)).filter
              (fun a => a.eff.var ∉ S) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · simp [hb]
            · have hxS : wB S x = true := List.mem_takeWhile_imp hx'
              simp [wB_eq S x |>.mp hxS]
          rw [hnil, List.nil_append]
        have hlenτ : τ.length < m := by
          have h1 : (b :: t.takeWhile (wB S)).length + τ.length
              = (b :: t).length := by
            rw [← List.length_append, hsplit]
          have h2 : 0 < (b :: t.takeWhile (wB S)).length := Nat.zero_lt_succ _
          omega
        have hb' : wB S b = true := wB_eq S b |>.mpr hb
        have hruns : runs S (b :: t)
            = (b :: t.takeWhile (wB S)) :: runs S τ := by
          rw [runs, if_pos hb', hτdef]
        have hrec := ih τ.length hlenτ τ rfl
        rw [hruns, List.length_cons, hoff]
        have hslack : headSlack S (b :: t) = 1 := by
          simp [headSlack, hb]
        rw [hslack]
        rcases dropWhile_runs_head S t with h | ⟨c, u, hu, hc⟩
        · have hτnil : τ = [] := by rw [hτdef]; exact h
          rw [hτnil]
          simp [runs]
        · have hτcons : τ = c :: u := by rw [hτdef]; exact hu
          have hslackτ : headSlack S τ = 0 := by
            rw [hτcons]
            simp [headSlack, wB_eq_false S c |>.mp hc]
          rw [hslackτ] at hrec
          omega
      · -- the head does not write `S`: skip it
        have hb0 : wB S b = false := wB_eq_false S b |>.mpr hb
        have hruns : runs S (b :: t) = runs S t := by rw [runs]; simp [hb0]
        have hslack : headSlack S (b :: t) = 0 := by simp [headSlack, hb]
        have hlen' : t.length < m := by
          have h2 := hlen
          rw [List.length_cons] at h2
          omega
        have hrec := ih t.length hlen' t rfl
        rw [hruns, hslack, List.filter_cons, if_pos (by simpa using hb)]
        simp only [List.length_cons]
        have h1 := headSlack_le_one S t
        omega

/-- **Candidate (c) of the brief is a tally, not a constraint.**  The number of maximal runs of
`S`-writes is at most the number of non-`S` writes plus one -- always, for every plan.  So "each run
of `S`-writes is preceded by a write outside `S` whose read is outside `S`" cannot bound the number
of runs: the count on the right is as large as the plan. -/
theorem runs_length_le_succ_offCount (S : Finset (Fin n)) (π : List (Action (Fin n))) :
    (runs S π).length ≤ (π.filter (fun a => a.eff.var ∉ S)).length + 1 := by
  have h := runs_length_le_add_headSlack S π.length π rfl
  have h1 := headSlack_le_one S π
  omega

/-! ### §7  Candidate (a) of the brief fails: the read-side closure does not bound the runs

The task below satisfies candidate (a)'s closure hypothesis -- every action that READS a variable of
`S` writes into `S` -- and `S` is a `D`-cycle of two variables, yet its shortest plan has TWO maximal
runs of `S`-writes.  The `S`-writes are gated by the off-`S` variable `x1` in opposite directions,
and `x1` can only be turned on (there is no action that turns it off), so the two `S`-writes cannot
be put next to each other.  So (a) gives no bound on the number of runs, let alone a bound of `1`. -/

namespace Ex4

/-- `x1 = 0 -> x2 := 1` (an `S`-write gated by the off-`S` variable `x1`). -/
def aA : Action (Fin 4) := ⟨⟨⟨1, by omega⟩, false⟩, ⟨⟨2, by omega⟩, true⟩⟩
/-- `x0 = 1 -> x1 := 1` (off-`S`). -/
def aB : Action (Fin 4) := ⟨⟨⟨0, by omega⟩, true⟩, ⟨⟨1, by omega⟩, true⟩⟩
/-- `x1 = 1 -> x3 := 1` (an `S`-write gated by `x1` the other way round). -/
def aC : Action (Fin 4) := ⟨⟨⟨1, by omega⟩, true⟩, ⟨⟨3, by omega⟩, true⟩⟩
/-- `x2 = 0 -> x3 := 0` (closes the `D`-cycle on `S`; never useful). -/
def aG : Action (Fin 4) := ⟨⟨⟨2, by omega⟩, false⟩, ⟨⟨3, by omega⟩, false⟩⟩
/-- `x3 = 0 -> x2 := 0` (closes the `D`-cycle on `S`; never useful). -/
def aH : Action (Fin 4) := ⟨⟨⟨3, by omega⟩, false⟩, ⟨⟨2, by omega⟩, false⟩⟩

/-- The variable indices used below. -/
def x0 : Fin 4 := ⟨0, by omega⟩
def x1 : Fin 4 := ⟨1, by omega⟩
def x2 : Fin 4 := ⟨2, by omega⟩
def x3 : Fin 4 := ⟨3, by omega⟩

/-- The task: `x0` starts true, everything else false; goal `x2 = 1` and `x3 = 1`. -/
def T : Task (Fin 4) where
  init := fun v => decide (v = x0)
  goal := {(⟨x2, true⟩ : Lit (Fin 4)), ⟨x3, true⟩}
  acts := {aA, aB, aC, aG, aH}

/-- The set `S`: a two-variable `D`-cycle. -/
def S4 : Finset (Fin 4) := {⟨2, by omega⟩, ⟨3, by omega⟩}

theorem mem_acts_cases {a : Action (Fin 4)} (ha : a ∈ T.acts) :
    a = aA ∨ a = aB ∨ a = aC ∨ a = aG ∨ a = aH := by
  simpa [T] using ha

theorem goal_cases {l : Lit (Fin 4)} (hl : l ∈ T.goal) :
    l = (⟨x2, true⟩ : Lit (Fin 4)) ∨ l = (⟨x3, true⟩ : Lit (Fin 4)) := by
  simpa [T] using hl

/-- The two goal bits of a state, as a `Bool`. -/
def ok (π : List (Action (Fin 4))) : Bool :=
  (run T.init π x2) && (run T.init π x3)

theorem solves_imp_ok {π : List (Action (Fin 4))} (h : T.Solves π) : ok π = true := by
  have h2 : run T.init π x2 = true :=
    h.2 (⟨x2, true⟩ : Lit (Fin 4)) (by simp [T])
  have h3 : run T.init π x3 = true :=
    h.2 (⟨x3, true⟩ : Lit (Fin 4)) (by simp [T])
  simp [ok, h2, h3]

theorem no_good_nil : ¬ (T.Valid T.init ([] : List (Action (Fin 4))) ∧ ok [] = true) := by
  decide

theorem no_good_one (a : Action (Fin 4)) (ha : a ∈ T.acts) :
    ¬ (T.Valid T.init [a] ∧ ok [a] = true) := by
  rcases mem_acts_cases ha with rfl | rfl | rfl | rfl | rfl <;> decide

theorem no_good_two (a b : Action (Fin 4)) (ha : a ∈ T.acts) (hb : b ∈ T.acts) :
    ¬ (T.Valid T.init [a, b] ∧ ok [a, b] = true) := by
  rcases mem_acts_cases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_acts_cases hb with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **No plan of length at most two solves `T`.** -/
theorem not_solves_short (π : List (Action (Fin 4))) (hlen : π.length ≤ 2) : ¬ T.Solves π := by
  intro hsol
  have hok := solves_imp_ok hsol
  have hmem : ∀ a ∈ π, a ∈ T.acts := fun a ha => Witness.valid_imp_mem_acts hsol.1 a ha
  match π, hlen with
  | [], _ => exact no_good_nil ⟨hsol.1, hok⟩
  | [x], _ => exact no_good_one x (hmem x (by simp)) ⟨hsol.1, hok⟩
  | x :: y :: t, hlen =>
      match t, hlen with
      | [], _ => exact no_good_two x y (hmem x (by simp)) (hmem y (by simp)) ⟨hsol.1, hok⟩
      | z :: t', hlen => simp at hlen

theorem plan_solves : T.Solves [aA, aB, aC] := by
  refine ⟨by decide, ?_⟩
  intro l hl
  rcases goal_cases hl with rfl | rfl
  · show run T.init [aA, aB, aC] x2 = true
    decide
  · show run T.init [aA, aB, aC] x3 = true
    decide

theorem solvable : T.Solvable := ⟨_, plan_solves⟩

/-- **`minLen T = 3`**: the plan `aA, aB, aC` is optimal. -/
theorem minLen_eq_three : Witness.minLen T = 3 := by
  refine le_antisymm ?_ ?_
  · have := Witness.minLen_le plan_solves
    simpa using this
  · by_contra hcon
    obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec solvable
    exact not_solves_short π (by omega) hsol

/-- **The closure hypothesis of candidate (a)** holds: every action that reads a variable of `S4`
writes into `S4`. -/
theorem read_closed : ∀ a ∈ T.acts, a.pre.var ∈ S4 → a.eff.var ∈ S4 := by
  intro a ha
  rcases mem_acts_cases ha with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `S4` is a `D`-cycle: both edges are present. -/
theorem dep_cycle : Dep T x2 x3 ∧ Dep T x3 x2 := by
  constructor
  · exact ⟨aG, by simp [T], rfl, rfl⟩
  · exact ⟨aH, by simp [T], rfl, rfl⟩

/-- **The shortest plan has two maximal runs of `S4`-writes.** -/
theorem shortest_plan_two_runs : (runs S4 [aA, aB, aC]).length = 2 := by
  have e2 : ([aB, aC] : List (Action (Fin 4))).takeWhile (wB S4) = [] := by decide
  have e1 : ([aB, aC] : List (Action (Fin 4))).dropWhile (wB S4) = [aB, aC] := by decide
  rw [runs, if_pos (by decide : wB S4 aA = true), e2, e1]
  rw [runs, if_neg (by decide : ¬(wB S4 aB = true))]
  rw [runs, if_pos (by decide : wB S4 aC = true)]
  simp [runs]

/-- **The shortest plan is unique**: the only solving plan of length three is `aA, aB, aC`
(exhaustive check over `T.acts × T.acts × T.acts`). -/
theorem shortest_plan_unique (a b c : Action (Fin 4)) (ha : a ∈ T.acts) (hb : b ∈ T.acts)
    (hc : c ∈ T.acts) (hv : T.Valid T.init [a, b, c]) (hok : ok [a, b, c] = true) :
    a = aA ∧ b = aB ∧ c = aC := by
  rcases mem_acts_cases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_acts_cases hb with rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_acts_cases hc with rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact ⟨rfl, rfl, rfl⟩
          | exact absurd hok (by decide)
          | exact absurd hv (by decide)

/-- **Every shortest plan has two maximal runs of `S4`-writes**: `minLen T = 3` and the unique
shortest plan is `aA, aB, aC`. -/
theorem all_shortest_two_runs (π : List (Action (Fin 4))) (hsol : T.Solves π)
    (hlen : π.length = 3) : (runs S4 π).length = 2 := by
  match π, hlen with
  | [a, b, c], _ =>
      have hok := solves_imp_ok hsol
      have ha : a ∈ T.acts := Witness.valid_imp_mem_acts hsol.1 a (by simp)
      have hb : b ∈ T.acts := Witness.valid_imp_mem_acts hsol.1 b (by simp)
      have hc : c ∈ T.acts := Witness.valid_imp_mem_acts hsol.1 c (by simp)
      obtain ⟨rfl, rfl, rfl⟩ := shortest_plan_unique a b c ha hb hc hsol.1 hok
      exact shortest_plan_two_runs
  | [], h => simp at h
  | [_], h => simp at h
  | [_, _], h => simp at h
  | _ :: _ :: _ :: _ :: _, h => simp at h

/-- **CANDIDATE (a) FAILS.**  A task whose `S`-writes are read-closed, with `S` a two-variable
`D`-cycle, whose shortest plan has TWO maximal runs of `S`-writes.  So the closure condition of (a)
does not bound the number of runs; the framework's `K` is at least `2` here and the "one run"
reading of (a) is false. -/
theorem class_A_fails :
    (∀ a ∈ T.acts, a.pre.var ∈ S4 → a.eff.var ∈ S4)
    ∧ Dep T x2 x3 ∧ Dep T x3 x2
    ∧ Witness.minLen T = 3
    ∧ (runs S4 [aA, aB, aC]).length = 2
    ∧ (∀ (π : List (Action (Fin 4))), T.Solves π → π.length = 3 → (runs S4 π).length = 2) :=
  ⟨read_closed, dep_cycle.1, dep_cycle.2, minLen_eq_three, shortest_plan_two_runs,
    all_shortest_two_runs⟩

end Ex4

/-! ### §8  Consequences: one run, and the feedback-vertex case -/

/-- **The one-run class**: if every shortest plan of `T` has at most one maximal run of `S`-writes,
then `minLen T <= (2^|S| + 1) * (Sigma rho + 1)`. -/
theorem minLen_le_of_one_run (T : Task (Fin n)) (hT : T.Solvable)
    (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : Ranked (brTask T S) ρ)
    (hK : ∀ (π : List (Action (Fin n))), T.Solves π → π.length = Witness.minLen T →
      (runs S π).length ≤ 1) :
    Witness.minLen T ≤ (2 ^ S.card + 1) * (∑ v ∈ effVars (brTask T S), ρ v + 1) := by
  have h := minLen_le_of_runs T hT S ρ hρ 1 hK
  simpa using h

/-- **The write-free class**: if a shortest plan has no `S`-write at all, then
`minLen T <= Sigma rho + 1` (this is `ResetRank.minLen_le_of_rank_off` at `Q = 0`, recorded for
consistency). -/
theorem minLen_le_of_no_run (T : Task (Fin n)) (hT : T.Solvable)
    (S : Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : Ranked (brTask T S) ρ)
    (hK : ∀ (π : List (Action (Fin n))), T.Solves π → π.length = Witness.minLen T →
      (π.filter (fun a => a.eff.var ∈ S)).length = 0) :
    Witness.minLen T ≤ (∑ v ∈ effVars (brTask T S), ρ v) + 1 := by
  have hle : (∑ v ∈ effVars (brTask T S), ρ v) ≤ (∑ v ∈ effVars (brTask T S), ρ v) + 1 :=
    Nat.le_add_right _ 1
  have h := minLen_le_of_rank_off T hT S ρ hρ 0 (fun π h1 h2 => by rw [hK π h1 h2])
  have h' : Witness.minLen T ≤ ∑ v ∈ effVars (brTask T S), ρ v := by simpa using h
  exact h'.trans hle


/-- **The feedback-vertex case, in profile form.**  If `S = {v}` and `rho` ranks the task with `v`
removed (i.e. every `D`-cycle of `T` passes through `v`), then

    minLen T <= (2 * wcnt pi v + 1) * (Sigma rho + 1)

for a shortest plan `pi`.  So on the reduced (`D` a single SCC) case the runs problem and the
write-profile problem are literally the same inequality, and any polynomial bound on the write
profile of one feedback vertex is a polynomial bound on `minLen`. -/
theorem length_le_of_feedback_vertex (T : Task (Fin n)) (hT : T.Solvable)
    {v : Fin n} (ρ : Fin n → ℕ) (hρ : Ranked (brTask T ({v} : Finset (Fin n))) ρ)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    π.length ≤ (2 * (π.filter (fun a => a.eff.var = v)).length + 1)
      * (∑ w ∈ effVars (brTask T ({v} : Finset (Fin n))), ρ w + 1) := by
  have h1 := length_le_of_shortest_runs T hT ({v} : Finset (Fin n)) ρ hρ hsol hlen
  have h2 : (runs ({v} : Finset (Fin n)) π).length
      ≤ (π.filter (fun a => a.eff.var ∈ ({v} : Finset (Fin n)))).length :=
    length_le_runs_singleton T _ (by simp) hsol hlen
  have h3 : (π.filter (fun a => a.eff.var ∈ ({v} : Finset (Fin n)))).length
      = (π.filter (fun a => a.eff.var = v)).length := by
    simp
  rw [h3] at h2
  have h4 : (runs ({v} : Finset (Fin n)) π).length * 2 ^ ({v} : Finset (Fin n)).card + 1
      ≤ 2 * (π.filter (fun a => a.eff.var = v)).length + 1 := by
    rw [Finset.card_singleton, pow_one]
    omega
  refine le_trans h1 (Nat.mul_le_mul_right _ h4)

end Runs
end Strips11

/-! ### Axiom audit -/

#print axioms Strips11.Runs.runs_flatten
#print axioms Strips11.Runs.mem_runs_imp
#print axioms Strips11.Runs.runs_ne_nil
#print axioms Strips11.Runs.exists_split_of_mem_runs
#print axioms Strips11.Runs.card_filter_eq_sum_runs
#print axioms Strips11.Runs.card_filter_le_runs
#print axioms Strips11.Runs.length_le_of_shortest_runs
#print axioms Strips11.Runs.minLen_le_of_runs
#print axioms Strips11.Runs.runs_length_eq_wcnt
#print axioms Strips11.Runs.length_le_runs_singleton
#print axioms Strips11.Runs.not_dep_of_unread
#print axioms Strips11.Runs.ranked_of_unread_brTask
#print axioms Strips11.Runs.minLen_le_sum_rank_of_unread
#print axioms Strips11.Runs.runs_length_le_add_headSlack
#print axioms Strips11.Runs.runs_length_le_succ_offCount
#print axioms Strips11.Runs.Ex4.not_solves_short
#print axioms Strips11.Runs.Ex4.plan_solves
#print axioms Strips11.Runs.Ex4.minLen_eq_three
#print axioms Strips11.Runs.Ex4.read_closed
#print axioms Strips11.Runs.Ex4.dep_cycle
#print axioms Strips11.Runs.Ex4.shortest_plan_two_runs
#print axioms Strips11.Runs.Ex4.shortest_plan_unique
#print axioms Strips11.Runs.Ex4.all_shortest_two_runs
#print axioms Strips11.Runs.Ex4.class_A_fails
#print axioms Strips11.Runs.minLen_le_of_one_run
#print axioms Strips11.Runs.minLen_le_of_no_run
#print axioms Strips11.Runs.length_le_of_feedback_vertex
