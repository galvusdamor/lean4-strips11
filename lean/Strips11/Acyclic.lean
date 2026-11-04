/-
An unconditional polynomial class: acyclic literal digraphs.

If the literals can be ranked so that every action `(p, e)` satisfies `rk e < rk p`, then every
token-game step strictly decreases the potential

    pot P = (sum over variables) of `rk` of the token's literal, or `B` if the variable is free,

provided `B` exceeds every rank: a move replaces `rk p` by `rk e < rk p` at one variable and
fills a free slot, and a split fills a free slot (`B`) with `rk e < B`.  Hence a run of length
`L` has `L <= pot P₀ <= n · B`, so with `B = 2n` every solvable task whose literal digraph is
acyclic (in this ranked sense) has a plan of length at most `2n²`: an unconditional polynomial
class, and NP membership for it by `inNP_of_polyPlans`.
-/
import Strips11.Cost

namespace Strips11

namespace Witness

variable {n : ℕ}

/-- The potential of a configuration: a free variable contributes `B`, an occupied one the
rank of its literal. -/
def pot (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) : ℕ :=
  ∑ v : Fin n, (match P v with | none => B | some b => rk ⟨v, b⟩)

/-- Changing one coordinate of a configuration changes the potential by the difference of the
two values at that coordinate. -/
theorem pot_update (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (i : Fin n)
    (val : Option Bool) :
    pot rk B (fun v => if v = i then val else P v)
        + (match P i with | none => B | some b => rk ⟨i, b⟩)
      = pot rk B P + (match val with | none => B | some b => rk ⟨i, b⟩) := by
  have key : ∀ (Q : Cfg (Fin n)),
      (∑ v : Fin n, (match Q v with | none => B | some b => rk ⟨v, b⟩))
        = (match Q i with | none => B | some b => rk ⟨i, b⟩)
          + ∑ v ∈ Finset.univ.erase i, (match Q v with | none => B | some b => rk ⟨v, b⟩) := by
    intro Q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsub : ∑ v ∈ Finset.univ.erase i,
      (match (if v = i then val else P v) with | none => B | some b => rk ⟨v, b⟩)
      = ∑ v ∈ Finset.univ.erase i,
        (match P v with | none => B | some b => rk ⟨v, b⟩) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [if_neg (Finset.ne_of_mem_erase hv)]
  unfold pot
  rw [key (fun v => if v = i then val else P v), key P, hsub]
  have hi : (fun v : Fin n => if v = i then val else P v) i = val := by simp
  rw [hi]
  omega

/-- A split: a free slot is filled by a literal of rank `< B`. -/
theorem pot_set_le (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (e : Lit (Fin n))
    (hfree : P e.var = none) (hB : rk e < B) :
    pot rk B (P.set e) + 1 ≤ pot rk B P := by
  change pot rk B (fun v : Fin n => if v = e.var then some e.val else P v) + 1 ≤ pot rk B P
  have hu := pot_update rk B P e.var (some e.val)
  have hval : (⟨e.var, e.val⟩ : Lit (Fin n)) = e := by cases e with
    | mk v b => rfl
  simp only [hfree, hval] at hu
  omega

/-- The rank condition: every action strictly decreases the rank. -/
def IsRank (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) : Prop :=
  ∀ a ∈ T.acts, rk a.eff < rk a.pre

/-- A split, as an equality. -/
theorem pot_set_eq (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (e : Lit (Fin n))
    (hfree : P e.var = none) :
    pot rk B (P.set e) + B = pot rk B P + rk e := by
  change pot rk B (fun v : Fin n => if v = e.var then some e.val else P v) + B = pot rk B P + rk e
  have hu := pot_update rk B P e.var (some e.val)
  have hval : (⟨e.var, e.val⟩ : Lit (Fin n)) = e := by cases e with
    | mk v b => rfl
  simp only [hfree, hval] at hu
  exact hu

/-- Clearing an occupied variable, as an equality. -/
theorem pot_clear_eq (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (v : Fin n) (b : Bool)
    (h : P v = some b) :
    pot rk B (P.clear v) + rk ⟨v, b⟩ = pot rk B P + B := by
  change pot rk B (fun w : Fin n => if w = v then (none : Option Bool) else P w) + rk ⟨v, b⟩
    = pot rk B P + B
  have hu := pot_update rk B P v none
  simp only [h] at hu
  exact hu

/-- A move towards a free variable strictly decreases the potential. -/
theorem pot_move_free (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (p e : Lit (Fin n))
    (hp : P p.var = some p.val) (hne : p.var ≠ e.var) (hfree : P e.var = none)
    (hrk : rk e < rk p) :
    pot rk B ((P.clear p.var).set e) + 1 ≤ pot rk B P := by
  have hpe : (⟨p.var, p.val⟩ : Lit (Fin n)) = p := by cases p with
    | mk v b => rfl
  have h1 := pot_clear_eq rk B P p.var p.val hp
  rw [hpe] at h1
  have h2 := pot_set_eq rk B (P.clear p.var) e (by
    rw [Cfg.clear_apply_of_ne _ hne.symm]; exact hfree)
  omega

/-- A flip on one variable strictly decreases the potential. -/
theorem pot_move_same (rk : Lit (Fin n) → ℕ) (B : ℕ) (P : Cfg (Fin n)) (p e : Lit (Fin n))
    (hp : P p.var = some p.val) (hsame : p.var = e.var) (hrk : rk e < rk p) :
    pot rk B ((P.clear p.var).set e) + 1 ≤ pot rk B P := by
  have hfun : (P.clear p.var).set e = P.set e := by
    funext w
    by_cases hw : w = e.var
    · rw [hw, Cfg.set_apply_same, Cfg.set_apply_same]
    · have hw' : w ≠ p.var := by rw [hsame]; exact hw
      rw [Cfg.set_apply_of_ne _ _ hw, Cfg.set_apply_of_ne _ _ hw, Cfg.clear_apply_of_ne _ hw']
  rw [hfun]
  change pot rk B (fun v : Fin n => if v = e.var then some e.val else P v) + 1 ≤ pot rk B P
  have hu := pot_update rk B P e.var (some e.val)
  have hv : (⟨e.var, p.val⟩ : Lit (Fin n)) = p := by
    rw [← hsame]
  have hsome : P e.var = some p.val := by rw [← hsame]; exact hp
  simp only [hsome, hv] at hu
  have hval : (⟨e.var, e.val⟩ : Lit (Fin n)) = e := by cases e with
    | mk v b => rfl
  simp only [hval] at hu
  omega

/-- Every token-game step strictly decreases the potential. -/
theorem pot_tgStep (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ)
    (hrank : IsRank T rk) (hB : ∀ l : Lit (Fin n), rk l < B) :
    ∀ {P P' : Cfg (Fin n)} {a : Action (Fin n)}, TGStep T P a P' →
      pot rk B P' + 1 ≤ pot rk B P := by
  intro P P' a hstep
  cases hstep with
  | move ha hp hfree hP' =>
      rw [hP']
      have hlt : rk a.eff < rk a.pre := hrank a ha
      rcases hfree with hsame | hfree
      · exact pot_move_same rk B P a.pre a.eff hp hsame hlt
      · have hne : a.pre.var ≠ a.eff.var := by
          intro h
          have h1 : P a.eff.var = some a.pre.val := by rw [← h]; exact hp
          rw [hfree] at h1
          exact absurd h1 (by simp)
        exact pot_move_free rk B P a.pre a.eff hp hne hfree hlt
  | split ha hp hfree hP' =>
      rw [hP']
      exact pot_set_le rk B P a.eff hfree (hB a.eff)

/-- **A run is no longer than the initial potential.** -/
theorem tgRun_length_le_pot (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ)
    (hrank : IsRank T rk) (hB : ∀ l : Lit (Fin n), rk l < B) :
    ∀ {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))}, TGRun T P π Pf →
      π.length + pot rk B Pf ≤ pot rk B P := by
  intro P Pf π hrun
  induction hrun with
  | nil P =>
      simp
  | @cons P P' Pf a π hstep hrest ih =>
      have hstep' := pot_tgStep T rk B hrank hB hstep
      simp only [List.length_cons]
      omega

/-- The potential is at most `n * B`. -/
theorem pot_le (rk : Lit (Fin n) → ℕ) (B : ℕ) (hB : ∀ l : Lit (Fin n), rk l ≤ B)
    (P : Cfg (Fin n)) : pot rk B P ≤ n * B := by
  unfold pot
  have h1 : ∑ v : Fin n, (match P v with | none => B | some b => rk ⟨v, b⟩) ≤ ∑ _v : Fin n, B := by
    apply Finset.sum_le_sum
    intro v _
    cases h : P v with
    | none => simp
    | some b => simpa using hB ⟨v, b⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
  simpa [smul_eq_mul, mul_comm] using h1

/-- **Acyclic literal digraphs have short plans.**  If the actions strictly decrease a rank
that is bounded by `B`, every solvable task has a plan of length at most `n * B`. -/
theorem exists_plan_length_le_of_rank (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ) (B : ℕ)
    (hrank : IsRank T rk) (hB : ∀ l : Lit (Fin n), rk l < B) :
    T.Solvable → ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ n * B := by
  intro hT
  obtain ⟨π₀, hπ₀⟩ := hT
  obtain ⟨hv, hgoal⟩ := hπ₀
  obtain ⟨π', P₀, hag, hrun, hlen⟩ := exists_tgRun_of_solves ⟨hv, hgoal⟩
  have hbound : π'.length ≤ pot rk B P₀ := by
    have := tgRun_length_le_pot T rk B hrank hB hrun
    omega
  have hpot : pot rk B P₀ ≤ n * B := pot_le rk B (fun l => le_of_lt (hB l)) P₀
  exact ⟨π', solves_of_tgRun hag hrun (isGoal_goalCfg T (Task.goal_consistent hgoal)),
    le_trans hbound hpot⟩

/-- **Corollary.**  If the rank of every literal is below `2n`, plans are at most `2n²` long. -/
theorem exists_plan_length_le_two_n_sq (T : Task (Fin n)) (rk : Lit (Fin n) → ℕ)
    (hrank : IsRank T rk) (hB : ∀ l : Lit (Fin n), rk l < 2 * n) :
    T.Solvable → ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length ≤ 2 * n ^ 2 := by
  intro hT
  obtain ⟨π, hπ, hlen⟩ := exists_plan_length_le_of_rank T rk (2 * n) hrank hB hT
  exact ⟨π, hπ, by nlinarith [hlen]⟩

end Witness

end Strips11
