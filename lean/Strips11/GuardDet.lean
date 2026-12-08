/-
  The GUARD-determined class: `minLen <= 2n` when every variable is read with one sign
  (swarm smw3zfbu4, member m14).

  `PreDetermined T` := every action reading a variable `v` demands the same value of `v` -- the exact
  guard dual of `DetEffect.EffectsDetermined`.  Then `minLen_le_two_mul : minLen T <= 2 * n` for every
  solvable such task, via `writes_card_le_two` (in a shortest plan every variable is written at most
  twice).

  The structural lemma is `no_block_of_guard`: let `g` be the value every read of `v` demands.  A
  write of `v` to a value `!= g` cannot be followed by any further write of `v`, because nothing
  between the two can read `v` (the value there is the wrong one), so the first write is deletable.
  And two consecutive writes of `v` with the same value are a no-op, hence deletable.  So the writes
  of `v` alternate in value, and there are at most two.

  Non-vacuity is machine-checked (`exTask`: solvable, `PreDetermined`, **not**
  `EffectsDetermined`, `|G| = 2`, `minLen = 1`), so the class is incomparable with `DetEffect`'s.
  Parameterised version (member's `results.md`, paper): with `k` = the number of sign-MIXED variables,
  `minLen <= 2^k * (2n + 1)` -- at most `2(n-k)` useful writes and at most `2^k - 1` idle steps
  between them, since a repeated pattern of the `k` mixed values repeats the state and is deletable.
  Trivial at `k = n`.

  Limit: every extremal instance in the tree is maximally mixed (`Path6` `k = n`, engine `k = n - 1`),
  so this class does not touch the missing lemma.
-/
import Strips11.DetEffect
import Strips11.Bellman

namespace Strips11
namespace GuardDet

variable {n : ℕ}

/-! ### The class -/

/-- Two actions of the task that read the same variable demand the same value of it. -/
def PreDetermined (T : Task (Fin n)) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.pre.var = b.pre.var → a.pre.val = b.pre.val

/-- A guard-determined variable has a single "guard value" (any value if it is never read). -/
theorem guard_unique {T : Task (Fin n)} (hgd : PreDetermined T) (v : Fin n) :
    ∃ g : Bool, ∀ c ∈ T.acts, c.pre.var = v → c.pre.val = g := by
  by_cases h : ∃ d : Action (Fin n), d ∈ T.acts ∧ d.pre.var = v
  · obtain ⟨d, hd, hdv⟩ := h
    exact ⟨d.pre.val, fun c hc hcv => hgd c hc d hd (by rw [hcv, hdv])⟩
  · push_neg at h
    exact ⟨false, fun c hc hcv => absurd hcv (h c hc)⟩

/-! ### List API for plans -/

/-- The action at a given position of a valid plan belongs to the task, and its precondition holds
in the state reached by the prefix. -/
theorem valid_at {T : Task (Fin n)} {s : State (Fin n)} {α β : List (Action (Fin n))}
    {c : Action (Fin n)} (h : T.Valid s (α ++ (c :: β))) :
    c ∈ T.acts ∧ (run s α).Sat c.pre := by
  induction α generalizing s with
  | nil =>
      rw [List.nil_append] at h
      exact ⟨h.1, h.2.1⟩
  | cons a α ih =>
      rw [List.cons_append] at h
      exact ih h.2.2

/-- A member of a list splits the list there. -/
theorem exists_append_cons_of_mem {α : Type} :
    ∀ {l : List α} {c : α}, c ∈ l → ∃ l₁ l₂ : List α, l = l₁ ++ (c :: l₂)
  | [], c, h => by simp at h
  | a :: t, c, h => by
      by_cases hc : a = c
      · exact ⟨[], t, by simp [hc]⟩
      · have ht : c ∈ t := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h'.symm hc
          · exact h'
        obtain ⟨l₁, l₂, hl⟩ := exists_append_cons_of_mem (l := t) ht
        exact ⟨a :: l₁, l₂, by rw [hl]; rfl⟩

/-- A list of length at least three starts with three elements. -/
theorem exists_three_cons {α : Type} : ∀ {l : List α}, 3 ≤ l.length →
    ∃ (a b c : α) (L₂ : List α), l = a :: b :: c :: L₂
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | x :: y :: z :: rest, _ => ⟨x, y, z, rest, rfl⟩

/-! ### The block lemma -/

/-- **The guard block.**  Let `π` be shortest among the plans solving `T`, let `v` be a variable
whose every read in `T` demands the value `g`, and let `π = π₁ ++ a :: σ ++ b :: π₂` where `a`
and `b` write `v`, nothing in `σ` writes `v`, and `a` writes a value different from `g`.  Then
deleting `a` leaves a shorter plan that solves `T` — contradiction. -/
theorem no_block_of_guard {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → π.length ≤ π'.length)
    {π₁ σ π₂ : List (Action (Fin n))} {a b : Action (Fin n)} {v : Fin n} {g : Bool}
    (hdec : π = π₁ ++ (a :: (σ ++ (b :: π₂))))
    (haW : a.eff.var = v) (hbW : b.eff.var = v) (hσW : ∀ c ∈ σ, c.eff.var ≠ v)
    (hg : ∀ c ∈ T.acts, c.pre.var = v → c.pre.val = g) (hne : a.eff.val ≠ g) : False := by
  classical
  have hval : T.Valid T.init (π₁ ++ (a :: (σ ++ (b :: π₂)))) := by rw [← hdec]; exact hsol.1
  -- validity decomposition
  obtain ⟨hval1, hval2⟩ :=
    (valid_append T T.init π₁ (a :: (σ ++ (b :: π₂)))).1 hval
  obtain ⟨hamem, hapre, hval3⟩ := hval2
  obtain ⟨hvalσ, hvalb⟩ :=
    (valid_append T (step (run T.init π₁) a) σ (b :: π₂)).1 hval3
  obtain ⟨hbmem, hbpre, hvalπ₂⟩ := hvalb
  -- the value of `v` at the start of any stretch following the write `a`
  have middle : ∀ (σ₁ : List (Action (Fin n))), (∀ d ∈ σ₁, d.eff.var ≠ v) →
      (run T.init (π₁ ++ (a :: σ₁))) v = a.eff.val := by
    intro σ₁ hW
    rw [prefix_run, run_apply_of_no_write (s := step (run T.init π₁) a) (π := σ₁) hW]
    show ((run T.init π₁).set a.eff) v = a.eff.val
    rw [← haW]
    exact State.set_same _ _
  -- (1) nothing in σ reads `v`
  have hσR : ∀ c ∈ σ, c.pre.var ≠ v := by
    intro c hc hcv
    obtain ⟨σ₁, σ₂, hσ⟩ := exists_append_cons_of_mem hc
    have hσ₁W : ∀ d ∈ σ₁, d.eff.var ≠ v := by
      intro d hd
      exact hσW d (by rw [hσ]; exact List.mem_append_left _ hd)
    have hvalc : T.Valid T.init ((π₁ ++ (a :: σ₁)) ++ (c :: (σ₂ ++ (b :: π₂)))) := by
      have hv := hval
      rw [hσ] at hv
      simpa only [List.append_assoc, List.cons_append] using hv
    obtain ⟨hmemc, hsatc⟩ := valid_at hvalc
    have hcval : c.pre.val = g := hg c hmemc hcv
    have hvv : (run T.init (π₁ ++ (a :: σ₁))) v = a.eff.val := middle σ₁ hσ₁W
    have hsat : (run T.init (π₁ ++ (a :: σ₁))) v = c.pre.val := by
      have hs : (run T.init (π₁ ++ (a :: σ₁))) c.pre.var = c.pre.val := hsatc
      rwa [hcv] at hs
    rw [hsat, hcval] at hvv
    exact hne hvv.symm
  -- (2) `b` does not read `v`
  have hbR : b.pre.var ≠ v := by
    intro hbv
    have hvalb' : T.Valid T.init ((π₁ ++ (a :: σ)) ++ (b :: π₂)) := by
      have hv := hval
      simpa only [List.append_assoc, List.cons_append] using hv
    obtain ⟨-, hsatb⟩ := valid_at hvalb'
    have hbval : b.pre.val = g := hg b hbmem hbv
    have hvv : (run T.init (π₁ ++ (a :: σ))) v = a.eff.val := middle σ hσW
    have hsat : (run T.init (π₁ ++ (a :: σ))) v = b.pre.val := by
      have hs : (run T.init (π₁ ++ (a :: σ))) b.pre.var = b.pre.val := hsatb
      rwa [hbv] at hs
    rw [hsat, hbval] at hvv
    exact hne hvv.symm
  -- (3) the shortened plan
  have hagree : AgreeOff v (step (run T.init π₁) a) (run T.init π₁) :=
    agreeOff_symm (agreeOff_self_step v (run T.init π₁) haW)
  have hAgree : AgreeOff v (run (step (run T.init π₁) a) σ) (run (run T.init π₁) σ) :=
    run_agreeOff hagree hσW
  have hvalσ' : T.Valid (run T.init π₁) σ :=
    (valid_congr hagree hσR hσW).mp hvalσ
  have hRun : AgreeOff v (run T.init (π₁ ++ σ)) (run T.init (π₁ ++ (a :: σ))) := by
    rw [run_append, prefix_run]
    exact agreeOff_symm hAgree
  have hover : ∀ (w : Fin n) (X Y : State (Fin n)), AgreeOff v X Y →
      (X.set b.eff) w = (Y.set b.eff) w := by
    intro w X Y hXY
    by_cases hw : w = b.eff.var
    · rw [hw, State.set_same, State.set_same]
    · rw [State.set_other _ _ hw, State.set_other _ _ hw]
      exact hXY w (by rw [← hbW]; exact hw)
  have hstate : step (run T.init (π₁ ++ σ)) b = step (run T.init (π₁ ++ (a :: σ))) b := by
    funext w
    exact hover w (run T.init (π₁ ++ σ)) (run T.init (π₁ ++ (a :: σ))) hRun
  have hbpre' : (run T.init (π₁ ++ (a :: σ))) b.pre.var = b.pre.val := by
    rw [prefix_run]
    exact hbpre
  have hpi₂' : T.Valid (step (run T.init (π₁ ++ (a :: σ))) b) π₂ := by
    rw [prefix_run]
    exact hvalπ₂
  have hvalidb' : T.Valid (run T.init (π₁ ++ σ)) (b :: π₂) := by
    refine ⟨hbmem, ?_, ?_⟩
    · show (run T.init (π₁ ++ σ)) b.pre.var = b.pre.val
      rw [hRun b.pre.var hbR, hbpre']
    · rw [hstate]; exact hpi₂'
  have hvalAll : T.Valid T.init ((π₁ ++ σ) ++ (b :: π₂)) := by
    refine (valid_append T T.init (π₁ ++ σ) (b :: π₂)).2 ⟨?_, ?_⟩
    · exact (valid_append T T.init π₁ σ).2 ⟨hval1, hvalσ'⟩
    · exact hvalidb'
  have e1 : run T.init ((π₁ ++ σ) ++ (b :: π₂))
      = run (step (run T.init (π₁ ++ σ)) b) π₂ := by
    rw [run_append]; rfl
  have e2 : run T.init (π₁ ++ (a :: (σ ++ (b :: π₂))))
      = run (step (run T.init (π₁ ++ (a :: σ))) b) π₂ := by
    rw [run_append T.init π₁ (a :: (σ ++ (b :: π₂)))]
    show run (step (run T.init π₁) a) (σ ++ (b :: π₂))
        = run (step (run T.init (π₁ ++ (a :: σ))) b) π₂
    rw [run_append (step (run T.init π₁) a) σ (b :: π₂)]
    rw [prefix_run T.init π₁ σ a]
    rfl
  have hfinal : run T.init ((π₁ ++ σ) ++ (b :: π₂))
      = run T.init (π₁ ++ (a :: (σ ++ (b :: π₂)))) := by
    rw [e1, e2, hstate]
  have hsol' : T.Solves ((π₁ ++ σ) ++ (b :: π₂)) := by
    refine ⟨hvalAll, ?_⟩
    intro l hl
    rw [hfinal, ← hdec]
    exact hsol.2 l hl
  have hlen : ((π₁ ++ σ) ++ (b :: π₂)).length < π.length := by
    rw [hdec]; simp
  have := hmin _ hsol'
  omega

/-! ### Each variable is written at most twice -/

/-- **In a shortest plan of a guard-determined task every variable is written at most twice.** -/
theorem writes_card_le_two {T : Task (Fin n)} (hgd : PreDetermined T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T)
    (v : Fin n) :
    (π.filter (fun a => a.eff.var = v)).length ≤ 2 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hsol hlen
  have hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → π.length ≤ π'.length := by
    intro π' hπ'
    rw [hlen]
    exact Witness.minLen_le hπ'
  obtain ⟨g, hg⟩ := guard_unique hgd v
  -- three writes of `v`
  obtain ⟨a, b, c, L₂, hf⟩ :
      ∃ (a b c : Action (Fin n)) (L₂ : List (Action (Fin n))),
        π.filter (fun x => x.eff.var = v) = a :: b :: c :: L₂ :=
    exists_three_cons hcon
  -- pull them back into π
  obtain ⟨π₁, ρ, hπ, -, h2f⟩ :=
    filter_eq_append_cons (p := fun x : Action (Fin n) => x.eff.var = v) (L₁ := []) hf
  obtain ⟨σ₁, ρ', hρ, hσ₁, h3f⟩ :=
    filter_eq_append_cons (p := fun x : Action (Fin n) => x.eff.var = v) (L₁ := []) h2f
  obtain ⟨σ₂, π₂, hρ', hσ₂, -⟩ :=
    filter_eq_append_cons (p := fun x : Action (Fin n) => x.eff.var = v) (L₁ := []) h3f
  -- no writes of `v` in σ₁, σ₂
  have hσ₁nil := List.filter_eq_nil_iff.mp hσ₁
  have hσ₁W : ∀ x ∈ σ₁, x.eff.var ≠ v := by
    intro x hx hxv
    exact hσ₁nil x hx (by simpa using hxv)
  have hσ₂nil := List.filter_eq_nil_iff.mp hσ₂
  have hσ₂W : ∀ x ∈ σ₂, x.eff.var ≠ v := by
    intro x hx hxv
    exact hσ₂nil x hx (by simpa using hxv)
  -- a, b, c write `v`
  have haW : a.eff.var = v := by
    have h : a ∈ π.filter (fun x => x.eff.var = v) := by rw [hf]; simp
    simpa using (List.mem_filter.mp h).2
  have hbW : b.eff.var = v := by
    have h : b ∈ π.filter (fun x => x.eff.var = v) := by rw [hf]; simp
    simpa using (List.mem_filter.mp h).2
  have hcW : c.eff.var = v := by
    have h : c ∈ π.filter (fun x => x.eff.var = v) := by rw [hf]; simp
    simpa using (List.mem_filter.mp h).2
  -- the decomposition of `π` at the first three writes of `v`
  have hdec : π = π₁ ++ (a :: (σ₁ ++ (b :: (σ₂ ++ (c :: π₂))))) := by
    rw [hπ, hρ, hρ']
  have hdecA : π = (π₁ ++ (a :: σ₁)) ++ (b :: (σ₂ ++ (c :: π₂))) := by
    rw [hdec]
    simp only [List.append_assoc, List.cons_append]
  -- the first two writes of `v` differ in value
  have hne_ab : a.eff.val ≠ b.eff.val := by
    refine DetEffect.val_ne_of_block (a := a) (b := b) hnoop hdecA (by rw [haW, hbW]) ?_
    intro x hx
    rw [hbW]
    exact hσ₁W x hx
  by_cases ha : a.eff.val = g
  · -- `b` writes the other value: delete it, using `c` as the next write of `v`
    have hbne : b.eff.val ≠ g := by
      rw [ha] at hne_ab
      exact Ne.symm hne_ab
    exact no_block_of_guard (π₁ := π₁ ++ (a :: σ₁)) (σ := σ₂) (π₂ := π₂)
      (a := b) (b := c) (v := v) (g := g) hsol hmin hdecA hbW hcW hσ₂W hg hbne
  · -- delete `a`, using `b` as the next write of `v`
    exact no_block_of_guard (π₁ := π₁) (σ := σ₁) (π₂ := σ₂ ++ (c :: π₂))
      (a := a) (b := b) (v := v) (g := g) hsol hmin hdec haW hbW hσ₁W hg ha

/-! ### The class bound -/

/-- **`minLen T ≤ 2n` for every solvable guard-determined task** (plan form). -/
theorem length_le_two_mul {T : Task (Fin n)} (hgd : PreDetermined T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) :
    π.length ≤ 2 * n := by
  rw [Bounds.plan_length_eq_sum_writes π]
  calc ∑ v : Fin n, (π.filter (fun a => a.eff.var = v)).length
      ≤ ∑ _v : Fin n, 2 :=
        Finset.sum_le_sum (fun v _ => writes_card_le_two hgd hsol hlen v)
    _ = 2 * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

/-- **The class bound.** -/
theorem minLen_le_two_mul (T : Task (Fin n)) (hgd : PreDetermined T) (hT : T.Solvable) :
    Witness.minLen T ≤ 2 * n := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hT
  rw [← hlen]
  exact length_le_two_mul hgd hπ hlen

/-! ### Non-vacuity

A concrete solvable guard-determined task that is *not* effect-determined: two variables,
`init = (v0 ↦ 1, v1 ↦ 0)`, goal `{v0 = 1, v1 = 1}` (`|G| = 2`, so the tree's `|G| ≤ 1` bound
does not cover it), actions `(v0=1) → (v1:=1)` and `(v0=1) → (v1:=0)`.  Every read is a read of
`v0` and demands `1`, so `PreDetermined` holds; `v1` is written with both signs, so
`DetEffect.EffectsDetermined` fails.  Its optimum is `1`, against `2n` from the theorem and
`(2n+1)^{|G|} = 25` from `Bounds.minLen_le_pow_goal_card`. -/

/-- The witness task. -/
def exTask : Task (Fin 2) where
  init := fun v => v = 0
  goal := {(⟨0, true⟩ : Lit (Fin 2)), ⟨1, true⟩}
  acts := {(⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 2)), ⟨⟨0, true⟩, ⟨1, false⟩⟩}

/-- The first action of the witness task. -/
def exA : Action (Fin 2) := ⟨⟨0, true⟩, ⟨1, true⟩⟩

theorem exTask_mem1 : exA ∈ exTask.acts := by
  simp [exTask, exA]

theorem exTask_preDetermined : PreDetermined exTask := by
  intro a ha b hb hab
  simp only [exTask, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]

theorem exTask_not_effectsDetermined : ¬ DetEffect.EffectsDetermined exTask := by
  intro h
  have h2 : (⟨⟨0, true⟩, ⟨1, false⟩⟩ : Action (Fin 2)) ∈ exTask.acts := by
    simp [exTask]
  have h3 := h exA exTask_mem1 _ h2 (by rfl)
  simp [exA] at h3

theorem exTask_solves : exTask.Solves [exA] := by
  decide

theorem exTask_minLen : Witness.minLen exTask = 1 := by
  have hpos : 0 < Witness.minLen exTask := by
    rw [Bellman.minLen_pos_iff exTask]
    refine ⟨⟨_, exTask_solves⟩, ?_⟩
    intro h0
    have hg : (exTask.init).Sat (⟨1, true⟩ : Lit (Fin 2)) := h0.2 _ (by simp [exTask])
    simp [exTask, State.Sat] at hg
  have hle : Witness.minLen exTask ≤ 1 := Witness.minLen_le exTask_solves
  omega

end GuardDet
end Strips11

#print axioms Strips11.GuardDet.minLen_le_two_mul
#print axioms Strips11.GuardDet.writes_card_le_two
#print axioms Strips11.GuardDet.no_block_of_guard
#print axioms Strips11.GuardDet.exTask_preDetermined
#print axioms Strips11.GuardDet.exTask_not_effectsDetermined
#print axioms Strips11.GuardDet.exTask_minLen
