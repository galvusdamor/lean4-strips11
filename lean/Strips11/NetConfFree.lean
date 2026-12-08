/-
  L1 (swarm smw3svo6y, member m3): the Petri-net reading of STRIPS-1-1, and one positive class.

  Compilation: a task becomes a 1-safe conservative net on the 2n literal places, with one token on
  each literal true in the state (a "selection"), and every action a transition with one input place,
  one output place and one read arc.  Reachable markings are exactly the selections, firing sequences
  are exactly the no-op-free plans, and `minLen` is the distance to the nearest goal marking -- so
  STRIPS-1-1 IS the diameter question for this net class.

  Positive result: `minLen_le_of_confFree` -- if every literal is written by at most one action, or is
  killed by no action, then `minLen T <= n`.  The class is incomparable with the published
  conflict-free class (it contains the 4-cycle ~x1->x2->~x3->x4->~x1, which is not ranked, and the
  n = 2 task {~x2->x1, ~x2->~x1}, which is not effects-determined), it is non-vacuous
  (`confFree_of_flip`) and sharp (flip-everything has `minLen = n`).

  NEGATIVE, and the reason this does not touch the open case: `Path6` violates `ConfFree` at all 12
  literals (postset sizes up to 6, load 10, `39 > 2n = 12`), and the engine family has literal load
  ~4n.  The published poly-diameter classes (conflict-free, persistent, degree-bounded) are all
  degree/no-chaining conditions, and safe persistent nets have exponential shortest paths (Mishra).
-/
import Strips11.DetEffect
import Strips11.Reloc

namespace Strips11
namespace Net

variable {n : ℕ}

/-! ### The hypothesis (Mishra, IJMMS 2004, Def 4.3, for the net of the task) -/

noncomputable def postset (T : Task (Fin n)) (l : Lit (Fin n)) : Finset (Action (Fin n)) :=
  T.acts.filter (fun a => a.pre = l ∨ a.eff = Lit.twin l)

noncomputable def killers (T : Task (Fin n)) (l : Lit (Fin n)) : Finset (Action (Fin n)) :=
  T.acts.filter (fun a => a.eff = Lit.twin l)

def ConfFree (T : Task (Fin n)) : Prop :=
  ∀ l : Lit (Fin n), (postset T l).card ≤ 1 ∨ (killers T l).card = 0

theorem killers_subset_postset (T : Task (Fin n)) (l : Lit (Fin n)) :
    killers T l ⊆ postset T l := by
  intro a ha
  simp only [killers, postset, Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, Or.inr ha.2⟩

theorem cf_elim {T : Task (Fin n)} (h : ConfFree T) (l : Lit (Fin n))
    (hl : 1 < (postset T l).card) : (killers T l).card = 0 := by
  rcases h l with h1 | h1
  · omega
  · exact h1

theorem writes_lit_le_one (T : Task (Fin n)) (hcf : ConfFree T) (l : Lit (Fin n)) :
    (T.acts.filter (fun a => a.eff = l)).card ≤ 1 := by
  have hk : killers T (Lit.twin l) = T.acts.filter (fun a => a.eff = l) := by
    simp [killers]
  rw [← hk]
  by_contra hc
  push_neg at hc
  have hpost : 1 < (postset T (Lit.twin l)).card :=
    lt_of_lt_of_le hc (Finset.card_le_card (killers_subset_postset T _))
  have hzero := cf_elim hcf (Lit.twin l) hpost
  omega

/-- If both values of a variable are written, every action that reads that variable writes it. -/
theorem reads_write_of_both (T : Task (Fin n)) (hcf : ConfFree T) {v : Fin n}
    {c₀ c₁ : Action (Fin n)} (hc₀ : c₀ ∈ T.acts) (hc₁ : c₁ ∈ T.acts)
    (h0 : c₀.eff = (⟨v, false⟩ : Lit (Fin n))) (h1 : c₁.eff = (⟨v, true⟩ : Lit (Fin n)))
    {a : Action (Fin n)} (ha : a ∈ T.acts) (hread : a.pre.var = v) : a.eff.var = v := by
  by_contra hne
  obtain ⟨c, hc, hcw⟩ : ∃ c, c ∈ T.acts ∧ c.eff = Lit.twin a.pre := by
    cases hb : a.pre.val
    · exact ⟨c₁, hc₁, by rw [h1]; simp [Lit.twin, hb, hread]⟩
    · exact ⟨c₀, hc₀, by rw [h0]; simp [Lit.twin, hb, hread]⟩
  have hmem_a : a ∈ postset T a.pre := by
    simp only [postset, Finset.mem_filter]
    exact ⟨ha, Or.inl trivial⟩
  have hmem_c : c ∈ postset T a.pre := by
    simp only [postset, Finset.mem_filter]
    exact ⟨hc, Or.inr hcw⟩
  have hca : c ≠ a := by
    intro h
    subst h
    exact hne (by rw [hcw]; exact hread)
  have hcard : 2 ≤ (postset T a.pre).card := by
    have hsub : ({a, c} : Finset (Action (Fin n))) ⊆ postset T a.pre := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hmem_a
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact hmem_c
    have h2 : ({a, c} : Finset (Action (Fin n))).card = 2 := Finset.card_pair hca.symm
    calc 2 = ({a, c} : Finset (Action (Fin n))).card := h2.symm
      _ ≤ (postset T a.pre).card := Finset.card_le_card hsub
  have hk : killers T a.pre = ∅ :=
    Finset.card_eq_zero.mp (cf_elim hcf a.pre (by omega))
  have hmemk : c ∈ killers T a.pre := by
    simp only [killers, Finset.mem_filter]
    exact ⟨hc, hcw⟩
  rw [hk] at hmemk
  simp at hmemk

/-! ### Deleting two consecutive writes of one variable -/

theorem step_erase_pair {s : State (Fin n)} {v : Fin n} {σ : List (Action (Fin n))}
    {a b : Action (Fin n)} (hwa : a.eff.var = v) (hwb : b.eff.var = v)
    (hσW : ∀ c ∈ σ, c.eff.var ≠ v) (hvb : b.eff.val = s v) :
    step (run (step s a) σ) b = run s σ := by
  have hagree : AgreeOff v (run s σ) (run (step s a) σ) :=
    run_agreeOff (agreeOff_self_step v s hwa) hσW
  have hv : run (step s a) σ v = a.eff.val := by
    rw [run_apply_of_no_write (s := step s a) (v := v) hσW]
    exact (by simpa [step, hwa] using State.set_same s a.eff)
  funext w
  by_cases hw : w = v
  · rw [hw]
    have h' : (run (step s a) σ).set b.eff b.eff.var = b.eff.val := State.set_same _ _
    rw [hwb] at h'
    rw [show step (run (step s a) σ) b v = (run (step s a) σ).set b.eff v from rfl, h',
      run_apply_of_no_write (s := s) (v := v) hσW]
    exact hvb
  · have hwb' : w ≠ b.eff.var := by rw [hwb]; exact hw
    rw [show step (run (step s a) σ) b w = (run (step s a) σ).set b.eff w from rfl,
      State.set_other _ _ hwb']
    exact (hagree w hw).symm

theorem run_erase_pair {s : State (Fin n)} {v : Fin n}
    {π₁ σ π₂ : List (Action (Fin n))} {a b : Action (Fin n)}
    (hwa : a.eff.var = v) (hwb : b.eff.var = v)
    (hσW : ∀ c ∈ σ, c.eff.var ≠ v)
    (hvb : b.eff.val = (run s π₁) v) :
    run s (π₁ ++ σ ++ π₂) = run s (π₁ ++ a :: (σ ++ b :: π₂)) := by
  have hL : run s (π₁ ++ σ ++ π₂) = run (run (run s π₁) σ) π₂ := by
    rw [List.append_assoc, run_append, run_append]
  have hinner : run s (π₁ ++ a :: (σ ++ b :: π₂)) =
      run (step (run s π₁) a) (σ ++ b :: π₂) := by
    rw [run_append]; rfl
  rw [hL, hinner, run_append]
  show run (run (run s π₁) σ) π₂ = run (step (run (step (run s π₁) a) σ) b) π₂
  rw [step_erase_pair hwa hwb hσW hvb]

/-! ### The class theorem -/

theorem writes_var_le_one (T : Task (Fin n)) (hcf : ConfFree T) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (v : Fin n) :
    (π.filter (fun a => a.eff.var = v)).length ≤ 1 := by
  have hval : T.Valid T.init π := hsol.1
  have hgoal : ∀ l ∈ T.goal, (run T.init π).Sat l := hsol.2
  have hnoop := DetEffect.noOpFree_of_shortest hsol hlen
  by_contra hcon
  push_neg at hcon
  set L := π.filter (fun a => a.eff.var = v) with hL
  have h2 : 2 ≤ L.length := by omega
  obtain ⟨L₁, a, b, L₂, hf⟩ := DetEffect.exists_two_cons (α := Action (Fin n)) h2
  have hf' : π.filter (fun a => a.eff.var = v) = L₁ ++ a :: b :: L₂ := by rw [← hL, hf]
  obtain ⟨π₁, ρ, hπ, _h1f, h2f⟩ := filter_eq_append_cons (p := fun a => a.eff.var = v) hf'
  obtain ⟨σ, π₂, hρ, h3f, _h4f⟩ :=
    filter_eq_append_cons (p := fun a => a.eff.var = v) (L₁ := []) h2f
  have hσnil := List.filter_eq_nil_iff.mp h3f
  have hσW : ∀ c ∈ σ, c.eff.var ≠ v := by
    intro c hc hcv
    refine hσnil c hc ?_
    rw [hcv]
    simp
  have hdecA : π = π₁ ++ a :: (σ ++ b :: π₂) := by
    rw [hπ, hρ]
  have hdecB : π = (π₁ ++ a :: σ) ++ b :: π₂ := by
    rw [hπ, hρ, List.append_assoc]
    rfl
  have haW : a.eff.var = v := by
    have h1 : a ∈ π.filter (fun a => a.eff.var = v) := by rw [hf']; simp
    simpa using (List.mem_filter.mp h1).2
  have hbW : b.eff.var = v := by
    have h1 : b ∈ π.filter (fun a => a.eff.var = v) := by rw [hf']; simp
    simpa using (List.mem_filter.mp h1).2
  have hacts : a ∈ T.acts := Witness.valid_imp_mem_acts hval a (by rw [hdecB]; simp)
  have hbalso : b ∈ T.acts := Witness.valid_imp_mem_acts hval b (by rw [hdecB]; simp)
  by_cases hboth : (∃ c ∈ T.acts, c.eff = (⟨v, false⟩ : Lit (Fin n))) ∧
                   (∃ c ∈ T.acts, c.eff = (⟨v, true⟩ : Lit (Fin n)))
  · obtain ⟨⟨c₀, hc₀, hc₀'⟩, ⟨c₁, hc₁, hc₁'⟩⟩ := hboth
    have hread : ∀ c ∈ π, c.pre.var = v → c.eff.var = v := by
      intro c hc hcv
      exact reads_write_of_both T hcf hc₀ hc₁ hc₀' hc₁'
        (Witness.valid_imp_mem_acts hval c hc) hcv
    have hσR : ∀ c ∈ σ, c.pre.var ≠ v := by
      intro c hc hcv
      have hcπ : c ∈ π := by
        rw [hdecB]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
      exact hσW c hc (hread c hcπ hcv)
    have hne_a : (run T.init π₁) v ≠ a.eff.val := by
      have h1 := hnoop π₁ (σ ++ b :: π₂) a hdecA
      intro hcon'
      exact h1 (by show (run T.init π₁) a.eff.var = a.eff.val; rw [haW]; exact hcon')
    have hne_ab : a.eff.val ≠ b.eff.val :=
      DetEffect.val_ne_of_block hnoop hdecB (by rw [haW, hbW])
        (fun c hc => by rw [hbW]; exact hσW c hc)
    have hvb : b.eff.val = (run T.init π₁) v := by
      cases hx : (run T.init π₁) v <;> cases hz : a.eff.val <;> cases hy : b.eff.val <;>
        simp_all
    have hvA : T.Valid T.init (π₁ ++ a :: (σ ++ b :: π₂)) := by
      rw [← hdecA]; exact hval
    obtain ⟨hv1, hv2⟩ := (valid_append T T.init π₁ (a :: (σ ++ b :: π₂))).1 hvA
    obtain ⟨-, -, hv3⟩ := (valid_cons T (run T.init π₁) a (σ ++ b :: π₂)).1 hv2
    obtain ⟨hv4, hv5⟩ := (valid_append T (step (run T.init π₁) a) σ (b :: π₂)).1 hv3
    have hv4' : T.Valid (run T.init π₁) σ :=
      (valid_congr (agreeOff_self_step v (run T.init π₁) haW) hσR hσW).2 hv4
    obtain ⟨-, -, hv6⟩ := (valid_cons T (run (step (run T.init π₁) a) σ) b π₂).1 hv5
    have hkey : step (run (step (run T.init π₁) a) σ) b = run (run T.init π₁) σ :=
      step_erase_pair haW hbW hσW hvb
    rw [hkey] at hv6
    have hvalid' : T.Valid T.init (π₁ ++ σ ++ π₂) := by
      rw [List.append_assoc, valid_append, valid_append]
      exact ⟨hv1, hv4', hv6⟩
    have hEq : run T.init (π₁ ++ σ ++ π₂) = run T.init π := by
      have h2 : run T.init (π₁ ++ σ ++ π₂) =
          run T.init (π₁ ++ a :: (σ ++ b :: π₂)) :=
        run_erase_pair (s := T.init) haW hbW hσW hvb
      rw [hdecA]
      exact h2
    have hgoal' : ∀ l ∈ T.goal, (run T.init (π₁ ++ σ ++ π₂)).Sat l := by
      intro l hl
      rw [hEq]
      exact hgoal l hl
    have hshort : (π₁ ++ σ ++ π₂).length < π.length := by
      rw [hdecB]; simp
    have hmin := Witness.minLen_le ⟨hvalid', hgoal'⟩
    rw [← hlen] at hmin
    omega
  · have huniq : ∀ c ∈ T.acts, c.eff.var = v → c = a := by
      intro c hc hcv
      have hcf_lit : c.eff = (⟨v, c.eff.val⟩ : Lit (Fin n)) := by rw [← hcv]
      have haf_lit : a.eff = (⟨v, a.eff.val⟩ : Lit (Fin n)) := by rw [← haW]
      have hsame : c.eff.val = a.eff.val := by
        cases hca : a.eff.val <;> cases hcc : c.eff.val
        · rfl
        · exact absurd ⟨⟨a, hacts, by rw [haf_lit, hca]⟩,
            ⟨c, hc, by rw [hcf_lit, hcc]⟩⟩ hboth
        · exact absurd ⟨⟨c, hc, by rw [hcf_lit, hcc]⟩,
            ⟨a, hacts, by rw [haf_lit, hca]⟩⟩ hboth
        · rfl
      have hsub : ({a, c} : Finset (Action (Fin n))) ⊆
          T.acts.filter (fun x => x.eff = (⟨v, a.eff.val⟩ : Lit (Fin n))) := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · simp only [Finset.mem_filter]
          exact ⟨hacts, haf_lit⟩
        · rw [Finset.mem_singleton] at hx
          subst hx
          simp only [Finset.mem_filter]
          exact ⟨hc, by rw [hcf_lit, hsame]⟩
      have hle := writes_lit_le_one T hcf (⟨v, a.eff.val⟩ : Lit (Fin n))
      have hcard := Finset.card_le_card hsub
      by_contra hne'
      have h2c : ({a, c} : Finset (Action (Fin n))).card = 2 :=
        Finset.card_pair (fun h => hne' h.symm)
      omega
    have hba : b = a := huniq b hbalso hbW
    have hstate : (run T.init (π₁ ++ a :: σ)) v = a.eff.val := by
      rw [run_append]
      show run (step (run T.init π₁) a) σ v = a.eff.val
      rw [run_apply_of_no_write (s := step (run T.init π₁) a) (v := v) hσW]
      exact (by simpa [step, haW] using State.set_same (run T.init π₁) a.eff)
    have hnoop' := hnoop (π₁ ++ a :: σ) π₂ b hdecB
    have hsat : (run T.init (π₁ ++ a :: σ)).Sat b.eff := by
      show (run T.init (π₁ ++ a :: σ)) b.eff.var = b.eff.val
      rw [hba, haW]
      exact hstate
    exact hnoop' hsat

/-- **The class theorem**: a solvable conflict-free task has a plan of length at most `n`. -/
theorem minLen_le_of_confFree (T : Task (Fin n)) (hcf : ConfFree T) (hT : T.Solvable) :
    Witness.minLen T ≤ n := by
  obtain ⟨π, hsol, hlen⟩ := Witness.minLen_spec hT
  have hsum : π.length = ∑ v : Fin n, (π.filter (fun a => a.eff.var = v)).length :=
    Bounds.plan_length_eq_sum_writes π
  rw [← hlen, hsum]
  calc ∑ v : Fin n, (π.filter (fun a => a.eff.var = v)).length
      ≤ ∑ _v : Fin n, 1 :=
        Finset.sum_le_sum (fun v _ => writes_var_le_one T hcf hsol hlen v)
    _ = n := by simp


/-! ### Non-vacuity: all-proper-flip tasks are conflict-free -/

/-- A task all of whose actions are proper flips (`pre = twin eff`) is conflict-free: every
action in the postset of a literal reads it, and a literal is read by at most one such action.
So the hypothesis of `minLen_le_of_confFree` is satisfiable (and on the all-flip tasks the bound
`minLen ≤ n` is sharp: flipping every variable once needs `n` steps). -/
theorem confFree_of_flip (T : Task (Fin n))
    (h : ∀ a ∈ T.acts, a.pre = Lit.twin a.eff) : ConfFree T := by
  intro l
  left
  have hsub : postset T l ⊆ T.acts.filter (fun a => a.pre = l) := by
    intro a ha
    simp only [postset, Finset.mem_filter] at ha
    obtain ⟨hact, hpre | heff⟩ := ha
    · exact Finset.mem_filter.2 ⟨hact, hpre⟩
    · exact Finset.mem_filter.2 ⟨hact, by rw [h a hact, heff, Lit.twin_twin]⟩
  have hcard : (T.acts.filter (fun a => a.pre = l)).card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    have hpa : a.pre = b.pre := by rw [ha.2, hb.2]
    have heff : a.eff = b.eff := by
      have h1 : a.eff = Lit.twin a.pre := by rw [h a ha.1, Lit.twin_twin]
      have h2 : b.eff = Lit.twin b.pre := by rw [h b hb.1, Lit.twin_twin]
      rw [h1, h2, hpa]
    obtain ⟨pa, ea⟩ := a
    obtain ⟨pb, eb⟩ := b
    simp only at hpa heff
    rw [hpa, heff]
  exact le_trans (Finset.card_le_card hsub) hcard

/-! ### Audit -/

#print axioms minLen_le_of_confFree
#print axioms writes_var_le_one
#print axioms run_erase_pair
#print axioms step_erase_pair
#print axioms reads_write_of_both
#print axioms writes_lit_le_one
#print axioms confFree_of_flip

end Net
end Strips11
