/-
  UNCONDITIONAL UNSOLVABILITY CERTIFICATES, and a correction to HANDOFF addendum 18
  (swarm smw41nhmq, member m4).

  With goal values `G`, a set `S` closed under `sigma`, `sigma` fixed-point-free on `S`, and every
  `v in S` wrong initially:

  * `unsolvable_of_negCycle`: if every producer of `v`'s goal literal reads `<sigma v, not G(sigma v)>`
    then NO plan exists;
  * `unsolvable_of_posCycle`: if every producer reads `<sigma v, G(sigma v)>` then all of `S` stays
    wrong, so again no plan exists.

  Both are poly-time checkable certificates of UNSOLVABILITY -- the opposite side from the solvability
  certificate branch.  They do not touch the missing lemma (plan existence is NP-hard, so the obstruction
  cannot be complete).

  CORRECTION to addendum 18 (`(+) digraph acyclic => L <= |G|`, FALSE): the witness `T2` (`n = 2`,
  `init = 0^2`, goal `x0 = 1, x1 = 1`, actions `(x1=0 -> x0:=1)` and `(x0=0 -> x1:=1)`) has an EMPTY (+)
  digraph (`T2_posDigraph_empty`) and is UNSOLVABLE (`T2_unsolvable`): the reachable set is
  `{00, 10, 01}` and both non-start states are dead ends.  So the criterion needs (-)-acyclicity as well.
  `n = 2` is minimal (`no_fixedFree_fin1`); `T2p` is the dual POS witness; and `Tmix` (one sign flipped)
  IS solvable in `|G|` steps -- so what bites is the UNANIMITY of the sign, not the cyclicity.
-/
import Strips11.Basic

namespace Strips11
namespace M4

variable {V : Type} [DecidableEq V]

/-! ### The negative sign: some goal variable stays wrong -/

/-- **NEG cycle.**  If every producer of `v`'s goal literal reads the negation of `σ v`'s goal
literal, then any run from a state wrong somewhere on `S` ends wrong somewhere on `S`. -/
theorem exists_wrong_of_negCycle (T : Task V) (S : V → Prop) (G : V → Bool) (σ : V → V)
    (hσne : ∀ v, S v → σ v ≠ v)
    (hS : ∀ v, S v → S (σ v))
    (hprod : ∀ a ∈ T.acts, ∀ v, S v → a.eff.var = v → a.eff.val = G v →
      a.pre = (⟨σ v, !(G (σ v))⟩ : Lit V)) :
    ∀ (s : State V), (∃ v, S v ∧ s v ≠ G v) → ∀ (π : List (Action V)),
      T.Valid s π → ∃ v, S v ∧ (run s π) v ≠ G v := by
  intro s hs π
  induction π generalizing s with
  | nil => intro _; exact hs
  | cons a t ih =>
      intro hval
      obtain ⟨hact, hpre, hrest⟩ := hval
      have hstep : ∃ v, S v ∧ (step s a) v ≠ G v := by
        by_cases hex : ∃ v, S v ∧ a.eff.var = v ∧ a.eff.val = G v
        · obtain ⟨v, hvS, hvar, hval⟩ := hex
          have hp : a.pre = (⟨σ v, !(G (σ v))⟩ : Lit V) := hprod a hact v hvS hvar hval
          have hsat : s (σ v) = !(G (σ v)) := by
            have h := hpre
            rw [hp] at h
            exact h
          refine ⟨σ v, hS v hvS, ?_⟩
          have hne : ¬ (σ v = a.eff.var) := by
            intro h
            exact hσne v hvS (h.trans hvar)
          have hset : (step s a) (σ v) = s (σ v) := State.set_other s a.eff hne
          rw [hset, hsat]
          cases hg : G (σ v) <;> simp
        · obtain ⟨v, hvS, hvne⟩ := hs
          refine ⟨v, hvS, ?_⟩
          by_cases hvar : a.eff.var = v
          · have hval' : a.eff.val ≠ G v := by
              intro hc
              exact hex ⟨v, hvS, hvar, hc⟩
            have hset : (step s a) v = a.eff.val := by
              have h2 : (s.set a.eff) a.eff.var = a.eff.val := State.set_same s a.eff
              rw [hvar] at h2
              exact h2
            rw [hset]
            exact hval'
          · have hset : (step s a) v = s v :=
              State.set_other s a.eff (fun h => hvar h.symm)
            rw [hset]
            exact hvne
      exact ih (step s a) hstep hrest

/-- A forced NEGATIVE cycle makes the task unsolvable. -/
theorem unsolvable_of_negCycle (T : Task V) (S : V → Prop) (G : V → Bool) (σ : V → V)
    (hσne : ∀ v, S v → σ v ≠ v)
    (hS : ∀ v, S v → S (σ v))
    (hprod : ∀ a ∈ T.acts, ∀ v, S v → a.eff.var = v → a.eff.val = G v →
      a.pre = (⟨σ v, !(G (σ v))⟩ : Lit V))
    (hw : ∃ v, S v)
    (hinit : ∀ v, S v → T.init v = !(G v))
    (hgoal : ∀ v, S v → (⟨v, G v⟩ : Lit V) ∈ T.goal) :
    ¬ T.Solvable := by
  rintro ⟨π, hv, hg⟩
  obtain ⟨w, hwS⟩ := hw
  have h0 : ∃ v, S v ∧ T.init v ≠ G v := by
    refine ⟨w, hwS, ?_⟩
    rw [hinit w hwS]
    cases h : G w <;> simp
  obtain ⟨v, hvS, hne⟩ := exists_wrong_of_negCycle T S G σ hσne hS hprod T.init h0 π hv
  have hsat : (run T.init π).Sat (⟨v, G v⟩ : Lit V) := hg _ (hgoal v hvS)
  exact hne hsat

/-! ### The positive sign: every goal variable stays wrong -/

/-- **POS cycle.**  If every producer of `v`'s goal literal reads the goal literal of `σ v`,
then a run from a state wrong on all of `S` keeps all of `S` wrong. -/
theorem allWrong_of_posCycle (T : Task V) (S : V → Prop) (G : V → Bool) (σ : V → V)
    (hS : ∀ v, S v → S (σ v))
    (hprod : ∀ a ∈ T.acts, ∀ v, S v → a.eff.var = v → a.eff.val = G v →
      a.pre = (⟨σ v, G (σ v)⟩ : Lit V)) :
    ∀ (s : State V), (∀ v, S v → s v ≠ G v) → ∀ (π : List (Action V)),
      T.Valid s π → ∀ v, S v → (run s π) v ≠ G v := by
  intro s hs π
  induction π generalizing s with
  | nil => intro _; exact hs
  | cons a t ih =>
      intro hval v hvS
      obtain ⟨hact, hpre, hrest⟩ := hval
      have hstep : ∀ w, S w → (step s a) w ≠ G w := by
        intro w hw
        by_cases heff : a.eff.var = w ∧ a.eff.val = G w
        · exfalso
          obtain ⟨hvar, hval⟩ := heff
          have hp : a.pre = (⟨σ w, G (σ w)⟩ : Lit V) := hprod a hact w hw hvar hval
          have hsat : s (σ w) = G (σ w) := by
            have h := hpre
            rw [hp] at h
            exact h
          exact hs (σ w) (hS w hw) hsat
        · by_cases hvar : a.eff.var = w
          · have hval' : a.eff.val ≠ G w := by
              intro hc
              exact heff ⟨hvar, hc⟩
            have hset : (step s a) w = a.eff.val := by
              have h2 : (s.set a.eff) a.eff.var = a.eff.val := State.set_same s a.eff
              rw [hvar] at h2
              exact h2
            rw [hset]
            exact hval'
          · have hset : (step s a) w = s w :=
              State.set_other s a.eff (fun h => hvar h.symm)
            rw [hset]
            exact hs w hw
      exact ih (step s a) hstep hrest v hvS

/-- A forced POSITIVE cycle makes the task unsolvable. -/
theorem unsolvable_of_posCycle (T : Task V) (S : V → Prop) (G : V → Bool) (σ : V → V)
    (hS : ∀ v, S v → S (σ v))
    (hprod : ∀ a ∈ T.acts, ∀ v, S v → a.eff.var = v → a.eff.val = G v →
      a.pre = (⟨σ v, G (σ v)⟩ : Lit V))
    (hw : ∃ v, S v)
    (hinit : ∀ v, S v → T.init v = !(G v))
    (hgoal : ∀ v, S v → (⟨v, G v⟩ : Lit V) ∈ T.goal) :
    ¬ T.Solvable := by
  rintro ⟨π, hv, hg⟩
  obtain ⟨w, hwS⟩ := hw
  have h0 : ∀ v, S v → T.init v ≠ G v := by
    intro v hvS
    rw [hinit v hvS]
    cases h : G v <;> simp
  have h1 := allWrong_of_posCycle T S G σ hS hprod T.init h0 π hv w hwS
  have hsat : (run T.init π).Sat (⟨w, G w⟩ : Lit V) := hg _ (hgoal w hwS)
  exact h1 hsat

/-- On one variable there is no fixed-point-free map: a forced-sign cycle needs `n >= 2`. -/
theorem no_fixedFree_fin1 : ∀ σ : Fin 1 → Fin 1, ∃ v, σ v = v := by decide

/-! ### The smallest witness: a negative 2-cycle with an EMPTY positive digraph -/

/-- `Lit`-pair coding, so that `decide` can run over `Action (Fin 2)`. -/
instance instFintypeActionFin2 : Fintype (Action (Fin 2)) :=
  Fintype.ofEquiv (Lit (Fin 2) × Lit (Fin 2))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by cases p with | mk a b => rfl
      right_inv := fun a => by cases a with | mk p e => rfl }

/-- The transposition of the two variables. -/
def swap2 : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0

theorem swap2_ne (v : Fin 2) : swap2 v ≠ v := by
  fin_cases v <;> decide

/-- **`T2`**: `x0 = x1 = 0` initially, goal `x0 = x1 = 1`, actions `(not x1 -> x0)` and
`(not x0 -> x1)`.  Setting `x0` needs `not x1` and setting `x1` needs `not x0`: a negative
2-cycle. -/
def T2 : Task (Fin 2) where
  init := fun _ => false
  goal := {⟨0, true⟩, ⟨1, true⟩}
  acts := {⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨0, false⟩, ⟨1, true⟩⟩}

theorem T2_negProd :
    ∀ a ∈ T2.acts, ∀ v : Fin 2, True → a.eff.var = v → a.eff.val = true →
      a.pre = (⟨swap2 v, false⟩ : Lit (Fin 2)) := by
  decide

theorem T2_init_eq : ∀ v : Fin 2, True → T2.init v = !((fun _ => true) v) := by
  intro v _; rfl

theorem T2_goal : ∀ v : Fin 2, True → (⟨v, true⟩ : Lit (Fin 2)) ∈ T2.goal := by
  intro v _; fin_cases v <;> decide

/-- **`T2` is unsolvable**: the negative 2-cycle obstruction. -/
theorem T2_unsolvable : ¬ T2.Solvable :=
  unsolvable_of_negCycle T2 (fun _ => True) (fun _ => true) swap2
    (fun v _ => swap2_ne v) (fun _ _ => trivial) T2_negProd ⟨0, trivial⟩
    T2_init_eq T2_goal

/-- No action of `T2` is a producer with a positive precondition: the (+) dependency digraph
of `T2` is empty, in particular acyclic. -/
theorem T2_posDigraph_empty :
    ¬ ∃ a ∈ T2.acts, ∃ v u : Fin 2,
      a.eff.var = v ∧ a.eff.val = true ∧ a.pre.var = u ∧ a.pre.val = true := by
  decide

/-- **The announced criterion is false.**  "The (+) dependency digraph is acyclic" does not
imply "a plan of length `<= |G|` exists" -- `T2` has no positive producer edge at all and no
plan whatsoever. -/
theorem posAcyclic_not_sufficient :
    ¬ T2.Solvable ∧
      ¬ ∃ a ∈ T2.acts, ∃ v u : Fin 2,
        a.eff.var = v ∧ a.eff.val = true ∧ a.pre.var = u ∧ a.pre.val = true :=
  ⟨T2_unsolvable, T2_posDigraph_empty⟩

/-- The witness has the smallest possible number of variables for a forced-sign cycle. -/
theorem T2_dimension_minimal : (∀ σ : Fin 1 → Fin 1, ∃ v, σ v = v) ∧ ¬ T2.Solvable :=
  ⟨no_fixedFree_fin1, T2_unsolvable⟩

/-- **`T2p`**: the same shape with POSITIVE producers `(x1 -> x0)` and `(x0 -> x1)`.  Nothing
can be established, because every producer of a goal literal needs the other goal literal. -/
def T2p : Task (Fin 2) where
  init := fun _ => false
  goal := {⟨0, true⟩, ⟨1, true⟩}
  acts := {⟨⟨1, true⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩}

theorem T2p_posProd :
    ∀ a ∈ T2p.acts, ∀ v : Fin 2, True → a.eff.var = v → a.eff.val = true →
      a.pre = (⟨swap2 v, true⟩ : Lit (Fin 2)) := by
  decide

theorem T2p_init_eq : ∀ v : Fin 2, True → T2p.init v = !((fun _ => true) v) := by
  intro v _; rfl

theorem T2p_goal : ∀ v : Fin 2, True → (⟨v, true⟩ : Lit (Fin 2)) ∈ T2p.goal := by
  intro v _; fin_cases v <;> decide

/-- **`T2p` is unsolvable**: the positive 2-cycle obstruction. -/
theorem T2p_unsolvable : ¬ T2p.Solvable :=
  unsolvable_of_posCycle T2p (fun _ => True) (fun _ => true) swap2
    (fun _ _ => trivial) T2p_posProd ⟨0, trivial⟩ T2p_init_eq T2p_goal

/-- **`Tmix`**: `T2` with the sign of one producer flipped (`(not x1 -> x0)`, `(x0 -> x1)`).
The same cyclic shape, but now the two "must come before" constraints agree, and the task is
solvable in `|G| = 2` steps.  So unanimity of the sign, not cyclicity, is what makes the
obstruction bite. -/
def Tmix : Task (Fin 2) where
  init := fun _ => false
  goal := {⟨0, true⟩, ⟨1, true⟩}
  acts := {⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩}

theorem Tmix_run :
    run Tmix.init [⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩] = fun _ => true := by
  funext v
  fin_cases v <;> decide

theorem Tmix_solvable :
    Tmix.Solves [⟨⟨1, false⟩, ⟨0, true⟩⟩, ⟨⟨0, true⟩, ⟨1, true⟩⟩] := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, trivial⟩
  · intro l hl
    rw [Tmix_run]
    simp only [Tmix, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> rfl

end M4
end Strips11

#print axioms Strips11.M4.unsolvable_of_negCycle
#print axioms Strips11.M4.unsolvable_of_posCycle
#print axioms Strips11.M4.T2_unsolvable
#print axioms Strips11.M4.posAcyclic_not_sufficient
#print axioms Strips11.M4.T2_dimension_minimal
#print axioms Strips11.M4.T2p_unsolvable
#print axioms Strips11.M4.Tmix_solvable
