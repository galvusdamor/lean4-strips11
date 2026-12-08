/-
  THE NO-WASTE CHAIN DECOMPOSITION OF A SHORTEST PLAN (swarm smw41nhmq, member m8).

  Machine-checked (`nowaste_at`, `no_later_write_of_unread`): in a shortest plan every step is either read
  again before its variable is overwritten, or is the last write of a goal literal.  The user map is
  functional, injective and increasing, so a shortest plan splits into `<= |goal|` chains, each a walk in
  the literal digraph whose repeats are its cycle traversals, hence

      minLen  <=  2 n |goal|  +  #traversals.

  This is the machine-checked form of addendum 109's computed fact.  Companion measurements (m8's
  `traversals.out`): the engine's 2-cycle is used `4(floor(L/2)+1) = 2n-8 / 2n-6` times (~n/2), the records
  use no arc more than 5 times, and "charge each traversal to a distinct literal" is FALSE in both usable
  forms (Path7 >= 15 arc-uses of its 5-cycle against 2n = 14; Cert8b 18 against 16; Path6's shortest plan
  has 21 causal-chain repeats against 2n = 12).  So forced traversals are O(n) on every instance known,
  yet no per-cycle count pays for them: the charge must be global, i.e. the excess.
-/
import Strips11.Bounds

namespace Strips11
namespace M8Chain

open Strips11
open Strips11.Bounds
open Strips11.Witness

variable {n : ℕ}

/-! ### States that agree away from one variable -/

/-- `s` and `s'` agree on every variable except `v`. -/
def AgreeOff (v : Fin n) (s s' : State (Fin n)) : Prop := ∀ w, w ≠ v → s w = s' w

theorem agreeOff_refl (v : Fin n) (s : State (Fin n)) : AgreeOff v s s := fun _ _ => rfl

theorem agreeOff_symm {v : Fin n} {s s' : State (Fin n)} (h : AgreeOff v s s') :
    AgreeOff v s' s := fun w hw => (h w hw).symm

/-- One step preserves agreement away from `v`: both runs write the same variable to the same
value, and what they do to `v` itself is irrelevant. -/
theorem agreeOff_step {v : Fin n} {s s' : State (Fin n)} (h : AgreeOff v s s')
    (a : Action (Fin n)) : AgreeOff v (step s a) (step s' a) := by
  intro w hw
  by_cases hwa : w = a.eff.var
  · simp only [step, State.set, if_pos hwa]
  · simp only [step, State.set, if_neg hwa]
    exact h w hw

/-- A step whose effect variable is `v` erases the disagreement. -/
theorem step_congr {v : Fin n} {s s' : State (Fin n)} (h : AgreeOff v s s')
    {a : Action (Fin n)} (ha : a.eff.var = v) : step s a = step s' a := by
  funext w
  by_cases hw : w = a.eff.var
  · simp only [step, State.set, if_pos hw]
  · have hwv : w ≠ v := by rw [← ha]; exact hw
    simp only [step, State.set, if_neg hw]
    exact h w hwv

/-- Agreement away from `v` is preserved by every step, hence by every run. -/
theorem agreeOff_run {v : Fin n} :
    ∀ (σ : List (Action (Fin n))) {s s' : State (Fin n)}, AgreeOff v s s' →
      AgreeOff v (run s σ) (run s' σ)
  | [], s, s', h => h
  | a :: t, s, s', h => agreeOff_run t (agreeOff_step h a)

/-- No element of the list reads `v` (its precondition is on another variable). -/
def NoReadIn (v : Fin n) (l : List (Action (Fin n))) : Prop := ∀ x ∈ l, x.pre.var ≠ v

/-- No element of the list writes `v`. -/
def NoWriteIn (v : Fin n) (l : List (Action (Fin n))) : Prop := ∀ x ∈ l, x.eff.var ≠ v

theorem noReadIn_append {v : Fin n} {l1 l2 : List (Action (Fin n))} :
    NoReadIn v (l1 ++ l2) ↔ NoReadIn v l1 ∧ NoReadIn v l2 := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left _ hx),
      fun x hx => h x (List.mem_append_right _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx

theorem noWriteIn_append {v : Fin n} {l1 l2 : List (Action (Fin n))} :
    NoWriteIn v (l1 ++ l2) ↔ NoWriteIn v l1 ∧ NoWriteIn v l2 := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left _ hx),
      fun x hx => h x (List.mem_append_right _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx

/-! ### Validity transfer -/

/-- Validity transfers between states that agree away from `v`, for a plan that never
reads `v`. -/
theorem valid_of_agree {T : Task (Fin n)} {v : Fin n} (σ : List (Action (Fin n)))
    {s s' : State (Fin n)} (hag : AgreeOff v s s')
    (hpre : NoReadIn v σ) (h : T.Valid s σ) : T.Valid s' σ := by
  induction σ generalizing s s' with
  | nil => exact h
  | cons a t ih =>
      obtain ⟨hmem, hsat, hrest⟩ := h
      have ha : a.pre.var ≠ v := hpre a (List.mem_cons_self ..)
      refine ⟨hmem, (hag a.pre.var ha).symm.trans hsat, ?_⟩
      exact ih (s := step s a) (s' := step s' a) (agreeOff_step hag a)
        (fun b hb => hpre b (List.mem_cons_of_mem a hb)) hrest

/-- Validity transfers across a deletion gap: from a state that agrees with the original
away from `v`, a segment that writes `v` nowhere before its first write `b` of `v` is still
valid (and `b`'s own precondition is on another variable). -/
theorem valid_shift {T : Task (Fin n)} {v : Fin n} :
    ∀ (mu : List (Action (Fin n))) (b : Action (Fin n)) (rho : List (Action (Fin n)))
      {s s' : State (Fin n)}, AgreeOff v s s' →
      NoReadIn v mu → b.pre.var ≠ v → b.eff.var = v →
      T.Valid s (mu ++ b :: rho) → T.Valid s' (mu ++ b :: rho)
  | [], b, rho, s, s', hag, _, hbpre, hbeff, h => by
      obtain ⟨hmem, hsat, hrest⟩ := h
      refine ⟨hmem, (hag b.pre.var hbpre).symm.trans hsat, ?_⟩
      rw [← step_congr hag hbeff]
      exact hrest
  | a :: t, b, rho, s, s', hag, hpre, hbpre, hbeff, h => by
      obtain ⟨hmem, hsat, hrest⟩ := h
      have ha : a.pre.var ≠ v := hpre a (List.mem_cons_self ..)
      exact ⟨hmem, (hag a.pre.var ha).symm.trans hsat,
        valid_shift t b rho (agreeOff_step hag a)
          (fun c hc => hpre c (List.mem_cons_of_mem a hc)) hbpre hbeff hrest⟩

/-- A segment that never writes `v` before its first write `b` of `v` gives the same final
state whether it is run from `s` or from a state agreeing with `s` away from `v`. -/
theorem run_shift {v : Fin n} :
    ∀ (mu : List (Action (Fin n))) (b : Action (Fin n)) (rho : List (Action (Fin n)))
      {s s' : State (Fin n)}, AgreeOff v s s' → NoWriteIn v mu → b.eff.var = v →
      run s (mu ++ b :: rho) = run s' (mu ++ b :: rho)
  | [], b, rho, s, s', hag, _, hbeff => by
      simp only [List.nil_append, run]
      rw [step_congr hag hbeff]
  | x :: t, b, rho, s, s', hag, hw, hbeff => by
      simp only [List.cons_append, run]
      exact run_shift t b rho (agreeOff_step hag x)
        (fun y hy => hw y (List.mem_cons_of_mem x hy)) hbeff

/-! ### Splitting a list at its first element of a decidable class -/

/-- The first element of a list satisfying a decidable predicate, splitting the list. -/
theorem exists_split_first (p : Action (Fin n) → Prop) [DecidablePred p]
    (l : List (Action (Fin n))) :
    (∃ mu b nu, l = mu ++ b :: nu ∧ (∀ x ∈ mu, ¬ p x) ∧ p b) ∨ (∀ x ∈ l, ¬ p x) := by
  induction l with
  | nil => exact Or.inr (by simp)
  | cons x t ih =>
      by_cases hx : p x
      · exact Or.inl ⟨[], x, t, by simp, by simp, hx⟩
      · rcases ih with ⟨mu, b, nu, hdec, hmu, hb⟩ | hnone
        · refine Or.inl ⟨x :: mu, b, nu, by simp [hdec], ?_, hb⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hx
          · exact hmu y hy'
        · refine Or.inr ?_
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hx
          · exact hnone y hy'

/-! ### Running past a variable that is never written -/

theorem run_apply_of_nowrite {v : Fin n} :
    ∀ (σ : List (Action (Fin n))) (s : State (Fin n)), NoWriteIn v σ → run s σ v = s v
  | [], s, _ => rfl
  | a :: t, s, h => by
      have ha : a.eff.var ≠ v := h a (List.mem_cons_self ..)
      simp only [run]
      rw [run_apply_of_nowrite t (step s a) (fun y hy => h y (List.mem_cons_of_mem a hy))]
      simp only [step, State.set, if_neg (Ne.symm ha)]

/-! ### Two deletions -/

/-- **Deletion across a rewrite gap.**  If `v` is written at the step `a`, then rewritten at
the later step `b`, nothing in between reads or writes `v`, and `b` reads another variable,
then deleting `a` leaves a valid plan with the same final state. -/
theorem exists_shorter_of_gap {T : Task (Fin n)} {v : Fin n}
    {al mu nu : List (Action (Fin n))} {a b : Action (Fin n)}
    (hpi : T.Solves (al ++ a :: (mu ++ b :: nu)))
    (hav : a.eff.var = v) (hbv : b.eff.var = v)
    (hmur : NoReadIn v mu) (hmow : NoWriteIn v mu) (hbr : b.pre.var ≠ v) :
    ∃ sigma : List (Action (Fin n)), T.Solves sigma ∧
      sigma.length < (al ++ a :: (mu ++ b :: nu)).length := by
  obtain ⟨hval, hgoal⟩ := hpi
  obtain ⟨halpha, hstep⟩ := (valid_append T T.init al (a :: (mu ++ b :: nu))).1 hval
  obtain ⟨_, _, hrest⟩ := hstep
  have hag : AgreeOff v (step (run T.init al) a) (run T.init al) := by
    intro w hw
    have hne : w ≠ a.eff.var := by rw [hav]; exact hw
    simp only [step, State.set, if_neg hne]
  have hval' : T.Valid (run T.init al) (mu ++ b :: nu) :=
    valid_shift mu b nu hag hmur hbr hbv hrest
  have h2 : run T.init (al ++ a :: (mu ++ b :: nu)) =
      run (step (run T.init al) a) (mu ++ b :: nu) := by
    simp only [run_append, run]
  have hrun : run T.init (al ++ (mu ++ b :: nu)) = run T.init (al ++ a :: (mu ++ b :: nu)) := by
    rw [run_append, h2]
    exact run_shift mu b nu (agreeOff_symm hag) hmow hbv
  refine ⟨al ++ (mu ++ b :: nu), ⟨(valid_append T T.init al (mu ++ b :: nu)).2 ⟨halpha, hval'⟩, ?_⟩,
    ?_⟩
  · intro l hl
    rw [hrun]
    exact hgoal l hl
  · simp only [List.length_append, List.length_cons]
    omega


theorem noWriteIn_left {v : Fin n} {l1 l2 : List (Action (Fin n))}
    (h : NoWriteIn v (l1 ++ l2)) : NoWriteIn v l1 := fun x hx => h x (List.mem_append_left _ hx)

theorem noReadIn_left {v : Fin n} {l1 l2 : List (Action (Fin n))}
    (h : NoReadIn v (l1 ++ l2)) : NoReadIn v l1 := fun x hx => h x (List.mem_append_left _ hx)

/-- **Deletion of a last write that is not a goal literal.**  If nothing after the step `a`
reads its effect variable `v`, and the goal says nothing about `v`, then deleting `a` leaves a
valid plan that still reaches the goal. -/
theorem exists_shorter_of_notgoallit {T : Task (Fin n)} {v : Fin n}
    {al rho : List (Action (Fin n))} {a : Action (Fin n)}
    (hpi : T.Solves (al ++ a :: rho)) (hav : a.eff.var = v)
    (hnoread : NoReadIn v rho)
    (hgoalv : ∀ c : Bool, (⟨v, c⟩ : Lit (Fin n)) ∉ T.goal) :
    ∃ sigma : List (Action (Fin n)), T.Solves sigma ∧
      sigma.length < (al ++ a :: rho).length := by
  obtain ⟨hval, hgoal⟩ := hpi
  obtain ⟨halpha, hstep⟩ := (valid_append T T.init al (a :: rho)).1 hval
  obtain ⟨_, _, hrest⟩ := hstep
  have hag : AgreeOff v (step (run T.init al) a) (run T.init al) := by
    intro w hw
    have hne : w ≠ a.eff.var := by rw [hav]; exact hw
    simp only [step, State.set, if_neg hne]
  have hval' : T.Valid (run T.init al) rho := valid_of_agree rho hag hnoread hrest
  have hfin : AgreeOff v (run (step (run T.init al) a) rho) (run (run T.init al) rho) :=
    agreeOff_run rho hag
  have e1 : run T.init (al ++ a :: rho) = run (step (run T.init al) a) rho := by
    simp only [run_append, run]
  have e2 : run T.init (al ++ rho) = run (run T.init al) rho := run_append T.init al rho
  refine ⟨al ++ rho, ⟨(valid_append T T.init al rho).2 ⟨halpha, hval'⟩, ?_⟩, ?_⟩
  · intro l hl
    obtain ⟨w, c⟩ := l
    by_cases hwv : w = v
    · rw [hwv] at hl
      exact absurd hl (hgoalv c)
    · show run T.init (al ++ rho) w = c
      have hsat : run T.init (al ++ a :: rho) w = c := hgoal (⟨w, c⟩ : Lit (Fin n)) hl
      rw [e2, ← hfin w hwv, ← e1]
      exact hsat
  · simp only [List.length_append, List.length_cons]
    omega

/-- **THE NO-WASTE LEMMA.**  In a shortest solving plan, the step `a` (with anything before it
and `rho` after it) either

* has a USER: a later step reading the variable of `a.eff` before that variable is written
  again (so `rho` splits as `mu ++ b :: nu` with no write of the variable in `mu`); or
* is a ROOT: nothing in `rho` reads the variable of `a.eff`, and `a.eff` is a goal literal.

Equivalently: every step of a shortest plan is read again before it is overwritten, or it is
the last write of a goal literal.  The USER relation is what the "forced traversal" charge has
to be built on: it has out-degree and in-degree `<= 1`, and increasing, so it partitions a
shortest plan into chains, each chain a walk in the literal digraph. -/
theorem nowaste {T : Task (Fin n)} {al rho : List (Action (Fin n))} {a : Action (Fin n)}
    (hpi : T.Solves (al ++ a :: rho))
    (hlen : (al ++ a :: rho).length = minLen T) :
    (∃ mu b nu, rho = mu ++ b :: nu ∧ NoWriteIn a.eff.var mu ∧ b.pre.var = a.eff.var)
      ∨ (NoReadIn a.eff.var rho ∧ a.eff ∈ T.goal) := by
  have hshorter : ∀ sigma : List (Action (Fin n)), T.Solves sigma →
      sigma.length < (al ++ a :: rho).length → False := by
    intro sigma hs hlt
    have := minLen_le hs
    omega
  by_cases hA : ∃ mu b nu, rho = mu ++ b :: nu ∧ NoWriteIn a.eff.var mu ∧
      b.pre.var = a.eff.var
  · exact Or.inl hA
  · have hnoWrite : NoWriteIn a.eff.var rho := by
      intro x hx
      rcases exists_split_first (fun y : Action (Fin n) => y.eff.var = a.eff.var) rho with
        ⟨mu, b, nu, hdec, hmu, hb⟩ | hnone
      · rcases exists_split_first (fun y : Action (Fin n) => y.pre.var = a.eff.var) mu with
          ⟨mu1, y, mu2, hdec2, hmu1, hy⟩ | hmunoread
        · exfalso
          refine hA ⟨mu1, y, mu2 ++ b :: nu, ?_, ?_, hy⟩
          · rw [hdec, hdec2]; simp [List.append_assoc]
          · exact noWriteIn_left (hdec2 ▸ hmu)
        · by_cases hbr : b.pre.var = a.eff.var
          · exfalso; exact hA ⟨mu, b, nu, hdec, hmu, hbr⟩
          · exfalso
            have hpi' : T.Solves (al ++ a :: (mu ++ b :: nu)) := by rw [← hdec]; exact hpi
            obtain ⟨sigma, hs, hlt⟩ :=
              exists_shorter_of_gap hpi' rfl hb hmunoread hmu hbr
            exact hshorter sigma hs (by rw [hdec]; exact hlt)
      · exact hnone x hx
    have hnoRead : NoReadIn a.eff.var rho := by
      intro x hx hxr
      obtain ⟨mu, nu, hdec⟩ := List.mem_iff_append.mp hx
      exact hA ⟨mu, x, nu, hdec, noWriteIn_left (hdec ▸ hnoWrite), hxr⟩
    refine Or.inr ⟨hnoRead, ?_⟩
    by_contra hcon
    have hgoalv : ∀ c : Bool, (⟨a.eff.var, c⟩ : Lit (Fin n)) ∉ T.goal := by
      intro c hc
      have hfin : run T.init (al ++ a :: rho) a.eff.var = a.eff.val := by
        have e1 : run T.init (al ++ a :: rho) = run (step (run T.init al) a) rho := by
          simp only [run_append, run]
        rw [e1, run_apply_of_nowrite rho (step (run T.init al) a) hnoWrite]
        simp [step, State.set]
      have hb : run T.init (al ++ a :: rho) a.eff.var = c := hpi.2 ⟨a.eff.var, c⟩ hc
      have hcv : c = a.eff.val := by rw [← hb, hfin]
      have hmem : (⟨a.eff.var, a.eff.val⟩ : Lit (Fin n)) ∈ T.goal := hcv ▸ hc
      exact hcon hmem
    obtain ⟨sigma, hs, hlt⟩ := exists_shorter_of_notgoallit hpi rfl hnoRead hgoalv
    exact hshorter sigma hs hlt


/-- The prefix form: the plan splits at the step. -/
theorem take_append_getElem_drop {pi : List (Action (Fin n))} {i : ℕ} (hi : i < pi.length) :
    pi = pi.take i ++ pi[i] :: pi.drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i pi]
  rw [List.drop_eq_getElem_cons hi]

/-- **THE NO-WASTE LEMMA, at a position.**  In a shortest solving plan `pi`, every step `i`
writing the literal `pi[i].eff` on variable `v = pi[i].eff.var` is one of

* a step with a USER: the suffix after it splits as `mu ++ b :: nu` with `b` reading `v` and
  no step of `mu` writing `v`; or
* a ROOT step: nothing after it reads `v`, and `pi[i].eff` is a goal literal.

"Read again before it is overwritten, or the last write of a goal literal." -/
theorem nowaste_at {T : Task (Fin n)} {pi : List (Action (Fin n))}
    (hpi : T.Solves pi) (hlen : pi.length = minLen T) {i : ℕ} (hi : i < pi.length) :
    (∃ mu b nu, pi.drop (i + 1) = mu ++ b :: nu ∧ NoWriteIn pi[i].eff.var mu ∧
        b.pre.var = pi[i].eff.var)
      ∨ (NoReadIn pi[i].eff.var (pi.drop (i + 1)) ∧ pi[i].eff ∈ T.goal) := by
  have hdec := take_append_getElem_drop hi
  have hpi' : T.Solves (pi.take i ++ pi[i] :: pi.drop (i + 1)) := by rw [← hdec]; exact hpi
  have hlen' : (pi.take i ++ pi[i] :: pi.drop (i + 1)).length = minLen T := by
    rw [← hdec]; exact hlen
  exact nowaste hpi' hlen'

/-- **A step that is never read again is the LAST write of its variable.**  Contrapositive of the
deletion `exists_shorter_of_gap`: if `v` were written again later, the first such write is
preceded by no read of `v` (hypothesis) and by no write of `v` (firstness), so the step could be
deleted.  Together with `nowaste_at` this says: a root step of a shortest plan is the last write
of its variable *and* writes a goal literal. -/
theorem no_later_write_of_unread {T : Task (Fin n)} {pi : List (Action (Fin n))}
    (hpi : T.Solves pi) (hlen : pi.length = minLen T)
    {i : ℕ} (hi : i < pi.length) :
    NoReadIn pi[i].eff.var (pi.drop (i + 1)) → NoWriteIn pi[i].eff.var (pi.drop (i + 1)) := by
  intro hnr
  rcases exists_split_first (fun y : Action (Fin n) => y.eff.var = pi[i].eff.var)
      (pi.drop (i + 1)) with ⟨mu, b, nu, hdec, hmu, hb⟩ | hnone
  · exfalso
    have hreads : NoReadIn pi[i].eff.var mu := by
      intro x hx
      exact hnr x (by rw [hdec]; exact List.mem_append_left _ hx)
    have hbpre : b.pre.var ≠ pi[i].eff.var :=
      hnr b (by rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..))
    have hpi' : T.Solves (pi.take i ++ pi[i] :: (mu ++ b :: nu)) := by
      rw [← hdec, ← take_append_getElem_drop hi]
      exact hpi
    obtain ⟨sigma, hs, hlt⟩ := exists_shorter_of_gap hpi' rfl hb hreads hmu hbpre
    have hlt' : sigma.length < pi.length := by
      rw [← hdec, ← take_append_getElem_drop hi] at hlt
      exact hlt
    have := minLen_le hs
    omega
  · exact hnone

end M8Chain
end Strips11

#print axioms Strips11.M8Chain.nowaste
#print axioms Strips11.M8Chain.nowaste_at
#print axioms Strips11.M8Chain.exists_shorter_of_gap
#print axioms Strips11.M8Chain.exists_shorter_of_notgoallit
#print axioms Strips11.M8Chain.take_append_getElem_drop
#print axioms Strips11.M8Chain.no_later_write_of_unread
