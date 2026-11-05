/-
  CERTIFICATES OF "ABSTRACTED TRAJECTORY" TYPE ARE EXACTLY PLANS (swarm smw3zfbu4, member m1).

  A `CertChain T P pi R` is a chain of subcubes `P = P0, ..., Pd = R` (partial assignments) where each
  `P_{i+1}` CONTAINS the image of `P_i` under the corresponding legal action and the last one meets the
  goal.  That is strictly more general than a plan and is the natural poly-checkable non-plan witness.

  Machine-checked:

      cert_sound            :  every point of `R` ends a legal run of length `|pi|` from a point of `P`
      solve_of_cert         :  a goal-meeting chain of length d yields a PLAN of length d
      cert_of_solve         :  conversely, a plan yields such a chain (singletons)
      minLen_eq_certMinLen  :  **the shortest certificate length EQUALS minLen**
      polyCert_iff_polyPlans:  PolyCert <=> Witness.PolyPlans

  So this whole family is empty as evidence: the chain must carry one witness point per step backwards,
  hence it is at least as long as the run it certifies.  Every trajectorial/derivational scheme
  (`Witness.GR`, `Dichotomy`, `RepairBound`, `(KE)`, abstract plans, subcube derivations) is worthless
  here, and **a short certificate must be non-trajectorial** (an invariant, or something not of this
  shape at all).

  Companion data (member's `cert_data.py`): on the engine family the subcube closure of the reachable set
  has `25 * 2^L` members -- exponential in `n` -- while `minLen` is quadratic; and the chain depth equals
  `minLen` on all nine instances, forced because a point is a subcube.
-/
import Strips11.Cost
import Strips11.Sum2

namespace Strips11
namespace M1Cert

universe u

variable {V : Type u} [DecidableEq V]

/-! ### Applicability (the `acts`-free part of `Task.Valid`) -/

/-- `π` can be run from `s`: every precondition holds when it is reached. -/
def Applies : State V → List (Action V) → Prop
  | _, [] => True
  | s, a :: t => s.Sat a.pre ∧ Applies (step s a) t

theorem valid_of_applies {T : Task V} {s : State V} {π : List (Action V)}
    (ha : ∀ a ∈ π, a ∈ T.acts) (h : Applies s π) : T.Valid s π := by
  induction π generalizing s with
  | nil => exact True.intro
  | cons a t ih =>
      obtain ⟨h1, h2⟩ := h
      exact ⟨ha a (by simp), h1, ih (fun b hb => ha b (by simp [hb])) h2⟩

theorem applies_of_valid {T : Task V} {s : State V} {π : List (Action V)}
    (h : T.Valid s π) : Applies s π := by
  induction π generalizing s with
  | nil => exact True.intro
  | cons a t ih =>
      obtain ⟨-, h1, h2⟩ := h
      exact ⟨h1, ih h2⟩

/-- A subcube, as the set of states agreeing with a partial assignment. -/
def Sub (P : Cfg V) : Set (State V) := {s | P.agrees s}

/-- The image of a set of states under an action. -/
def imgSet (S : Set (State V)) (a : Action V) : Set (State V) :=
  {s | ∃ s0, s0 ∈ S ∧ s0.Sat a.pre ∧ step s0 a = s}

/-- **Certificate chains.**  `P` is abstracted to `Q` by one legal action of the task whose
image covers `Q`, and the rest is a chain. -/
inductive CertChain (T : Task V) : Cfg V → List (Action V) → Cfg V → Prop
  | nil (P : Cfg V) : CertChain T P [] P
  | step {P Q R : Cfg V} {a : Action V} {t : List (Action V)} :
      a ∈ T.acts → Sub Q ⊆ imgSet (Sub P) a → CertChain T Q t R → CertChain T P (a :: t) R

/-- **Soundness**: a point of the last subcube of a certificate chain is the end of a legal run
of the chain's length.  This is the collapse: the chain already contains a plan that long. -/
theorem cert_sound {T : Task V} {P R : Cfg V} {π : List (Action V)} (h : CertChain T P π R) :
    ∀ s : State V, R.agrees s → ∃ s0 : State V, P.agrees s0 ∧ T.Valid s0 π ∧ run s0 π = s := by
  induction h with
  | nil P => intro s hs; exact ⟨s, hs, True.intro, rfl⟩
  | @step P Q R a t hamem hsub _ ih =>
      intro s hs
      obtain ⟨s1, hs1, hval, hrun⟩ := ih s hs
      obtain ⟨s0, hs0, hguard, hstep⟩ := hsub hs1
      refine ⟨s0, hs0, ⟨hamem, hguard, ?_⟩, ?_⟩
      · rw [hstep]; exact hval
      · show run (step s0 a) t = s
        rw [hstep]; exact hrun

/-- **Completeness**: a legal run of length `d` gives a certificate chain of length `d`. -/
theorem cert_complete {T : Task V} {s0 : State V} {π : List (Action V)} (h : T.Valid s0 π) :
    ∃ R : Cfg V, CertChain T (fun v => some (s0 v)) π R ∧ R.agrees (run s0 π) := by
  induction π generalizing s0 with
  | nil => exact ⟨_, CertChain.nil _, fun v b hb => Option.some.inj hb⟩
  | cons a t ih =>
      obtain ⟨hamem, h1, h2⟩ := h
      obtain ⟨R, hR, hag⟩ := ih h2
      refine ⟨R, CertChain.step hamem ?_ hR, hag⟩
      refine fun s hs => ⟨s0, ?_, h1, ?_⟩
      · intro v b hb; exact Option.some.inj hb
      · funext w; exact (hs w ((step s0 a) w) rfl).symm

/-- A subcube meeting the goal. -/
def MeetsGoal (T : Task V) (P : Cfg V) : Prop :=
  ∃ s : State V, P.agrees s ∧ ∀ l ∈ T.goal, s.Sat l

/-- The certificate length: the least `d` such that a certificate chain of length `d` from the
initial point-subcube reaches a goal-meeting subcube. -/
noncomputable def certMinLen (T : Task V) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, ∃ (π : List (Action V)) (P : Cfg V),
      π.length = d ∧ CertChain T (fun v => some (T.init v)) π P ∧ MeetsGoal T P
  then Nat.find h else 0

/-- **The collapse, certificate to plan**: a goal-meeting certificate chain of length `d` gives a
solving plan of length `d`.  Hence a polynomial bound on certificate size is a polynomial bound
on plan length. -/
theorem solve_of_cert {T : Task V} {π : List (Action V)} {P : Cfg V}
    (hc : CertChain T (fun v => some (T.init v)) π P) (hg : MeetsGoal T P) : T.Solves π := by
  obtain ⟨s, hs, hgoal⟩ := hg
  obtain ⟨s0, hs0, hval, hrun⟩ := cert_sound hc s hs
  have hs0' : s0 = T.init := by funext v; exact hs0 v (T.init v) rfl
  subst hs0'
  refine ⟨hval, ?_⟩
  rw [hrun]; exact hgoal

/-- **The collapse, plan to certificate**: a solving plan of length `d` is a certificate chain of
length `d`.  (So the abstraction loses nothing.) -/
theorem cert_of_solve {T : Task V} {π : List (Action V)} (h : T.Solves π) :
    ∃ P : Cfg V, CertChain T (fun v => some (T.init v)) π P ∧ MeetsGoal T P := by
  obtain ⟨hv, hgoal⟩ := h
  obtain ⟨P, hP, hag⟩ := cert_complete (s0 := T.init) hv
  exact ⟨P, hP, run T.init π, hag, hgoal⟩

/-- **The certificate form of the missing lemma**: shortest certificate length = shortest plan
length.  So "short certificates" of this class and "short plans" are literally the same
statement; the disjunction in the question is not a disjunction here. -/
theorem minLen_le_certMinLen (T : Task V) : SumTask.minLen T ≤ certMinLen T := by
  classical
  by_cases hex : ∃ d : ℕ, ∃ (π : List (Action V)) (P : Cfg V),
      π.length = d ∧ CertChain T (fun v => some (T.init v)) π P ∧ MeetsGoal T P
  · obtain ⟨π, P, hlen, hc, hg⟩ := Nat.find_spec hex
    have hd : certMinLen T = π.length := by
      dsimp only [certMinLen]
      rw [dif_pos hex]
      exact hlen.symm
    rw [hd]
    exact SumTask.minLen_le (solve_of_cert hc hg)
  · have hns : ¬ T.Solvable := by
      intro hs
      obtain ⟨π, hπ, -⟩ := SumTask.minLen_spec hs
      obtain ⟨P, hc, hg⟩ := cert_of_solve hπ
      exact hex ⟨π.length, π, P, rfl, hc, hg⟩
    dsimp only [certMinLen]
    rw [dif_neg hex, SumTask.minLen_eq_zero_of_not_solvable hns]

theorem certMinLen_le_minLen (T : Task V) : certMinLen T ≤ SumTask.minLen T := by
  classical
  by_cases hs : T.Solvable
  · obtain ⟨π, hπ, hlen⟩ := SumTask.minLen_spec hs
    obtain ⟨P, hc, hg⟩ := cert_of_solve hπ
    have hex : ∃ d : ℕ, ∃ (π : List (Action V)) (P : Cfg V),
        π.length = d ∧ CertChain T (fun v => some (T.init v)) π P ∧ MeetsGoal T P :=
      ⟨π.length, π, P, rfl, hc, hg⟩
    have h1 : certMinLen T = Nat.find hex := by dsimp only [certMinLen]; rw [dif_pos hex]
    calc certMinLen T = Nat.find hex := h1
      _ ≤ π.length := Nat.find_min' hex ⟨π, P, rfl, hc, hg⟩
      _ = SumTask.minLen T := hlen
  · have hex : ¬ ∃ d : ℕ, ∃ (π : List (Action V)) (P : Cfg V),
        π.length = d ∧ CertChain T (fun v => some (T.init v)) π P ∧ MeetsGoal T P := by
      rintro ⟨d, π, P, hlen, hc, hg⟩
      exact hs ⟨π, solve_of_cert hc hg⟩
    dsimp only [certMinLen]
    rw [dif_neg hex, SumTask.minLen_eq_zero_of_not_solvable hs]

/-- **The certificate form of the missing lemma**: shortest certificate length = shortest plan
length.  So "short certificates" of this class and "short plans" are literally the same
statement: the disjunction in the question is not a disjunction here. -/
theorem minLen_eq_certMinLen (T : Task V) :
    SumTask.minLen T = certMinLen T :=
  le_antisymm (minLen_le_certMinLen T) (certMinLen_le_minLen T)

/-- `PolyCert`: some polynomial bounds the size of a goal-meeting certificate chain. -/
def PolyCert : Prop :=
  ∃ p : ℕ → ℕ, Witness.IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → certMinLen T ≤ p n

/-- **Poly certificates of this class <=> PolyPlans.**  A polynomial bound on certificate size is
*equivalent* to the polynomial plan-length hypothesis. -/
theorem polyCert_iff_polyPlans : PolyCert ↔ Witness.PolyPlans := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, fun n T hT => ?_⟩
    obtain ⟨π, hπ, hlen⟩ := SumTask.minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    have h1 : SumTask.minLen T ≤ p n := by
      rw [minLen_eq_certMinLen]; exact h n T hT
    rw [hlen]; exact h1
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, fun n T hT => ?_⟩
    obtain ⟨π, hπ, hlen⟩ := h n T hT
    rw [← minLen_eq_certMinLen]
    exact le_trans (SumTask.minLen_le hπ) hlen

end M1Cert
end Strips11
