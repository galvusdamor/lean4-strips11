import StripsOneOne.StepLemmas
import Mathlib.Data.Option.Basic
import Mathlib.Order.Interval.Finset.Defs

/-!
# Deleting the history of a token

Tokens are anonymous, so "the history of the token on `y` at time `m`" is described by a chain
`Y : ℕ → Option (Lit n)`: `Y k = some z` means that at time `k` this token is on `z`, and
`Y k = none` that it does not exist yet (or has been absorbed, see below).  Going backwards, the
chain follows the token through the moves that brought it to its current literal.  It stops

* at the split that created it (the split becomes a stutter),
* at the last split in which it was the parent (that split becomes a *move*, so the parent leaves
  and only the child remains), or
* at time `0` (the token is omitted from `P₀`).

`del_back` constructs the chain and shows that deleting the token along it gives a valid
configuration sequence that uses the same actions as the original run at every step.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- A transition that is a stutter or a valid step with the given action (as move or split). -/
def SeqStepA (a : Act n) (C C' : Finset (Lit n)) : Prop :=
  C' = C ∨ ∃ b : Bool, (Step.mk a b).Valid C ∧ C' = (Step.mk a b).next C

lemma seqStep_of_seqStepA {T : Task n} {a : Act n} (ha : a ∈ T.acts) {C C' : Finset (Lit n)}
    (h : SeqStepA a C C') : SeqStep T C C' := by
  rcases h with h | ⟨b, hv, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨a, b⟩, ha, hv, hn⟩

/-- Remove the literal of an optional token. -/
def without (C : Finset (Lit n)) : Option (Lit n) → Finset (Lit n)
  | none => C
  | some z => C.erase z

@[simp] lemma without_none (C : Finset (Lit n)) : without C none = C := rfl
@[simp] lemma without_some (C : Finset (Lit n)) (z : Lit n) : without C (some z) = C.erase z := rfl

lemma without_subset (C : Finset (Lit n)) (o : Option (Lit n)) : without C o ⊆ C := by
  cases o <;> simp [Finset.erase_subset]

/-- The properties of a deletion chain `Y` on the time interval `[0, m]` of the run `ss` from `P`:
it only points to existing tokens, deleting along it gives transitions with the run's actions,
and it follows moves backwards. -/
structure DelChain (P : Finset (Lit n)) (ss : List (Step n)) (m : ℕ) (Y : ℕ → Option (Lit n)) :
    Prop where
  mem : ∀ k ≤ m, ∀ z, Y k = some z → z ∈ conf P ss k
  step : ∀ k (_ : k < m) (hk' : k < ss.length),
    SeqStepA ss[k].act (without (conf P ss k) (Y k)) (without (conf P ss (k + 1)) (Y (k + 1)))
  chain : ∀ k (_ : k < m) (hk' : k < ss.length) z, Y (k + 1) = some z →
    ss[k].act.eff = z → ss[k].split = false → Y k = some ss[k].act.pre

lemma delChain_none {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (hrun : TGRun T P ss Q)
    (m : ℕ) : DelChain P ss m (fun _ => none) where
  mem := by simp
  step := by
    intro k _ hk'
    have hv := (valid_conf hrun k hk').2
    exact Or.inr ⟨ss[k].split, by simpa using hv, by simp [conf_succ P ss k hk']⟩
  chain := by simp

lemma DelChain.extend {P : Finset (Lit n)} {ss : List (Step n)} {m : ℕ} {Y : ℕ → Option (Lit n)}
    (h : DelChain P ss m Y) (v : Option (Lit n)) (hmem : ∀ z, v = some z → z ∈ conf P ss (m + 1))
    (hstep : ∀ hm : m < ss.length,
      SeqStepA ss[m].act (without (conf P ss m) (Y m)) (without (conf P ss (m + 1)) v))
    (hchain : ∀ (hm : m < ss.length) z, v = some z → ss[m].act.eff = z → ss[m].split = false →
      Y m = some ss[m].act.pre) :
    DelChain P ss (m + 1) (Function.update Y (m + 1) v) where
  mem := by
    intro k hk z hz
    by_cases hk' : k = m + 1
    · subst hk'; simp at hz; exact hmem z hz
    · rw [Function.update_of_ne hk'] at hz; exact h.mem k (by omega) z hz
  step := by
    intro k hk hk'
    rw [Function.update_of_ne (by omega : k ≠ m + 1)]
    by_cases hkm : k = m
    · subst hkm; simpa using hstep hk'
    · rw [Function.update_of_ne (by omega : k + 1 ≠ m + 1)]
      exact h.step k (by omega) hk'
  chain := by
    intro k hk hk' z hz he hs
    rw [Function.update_of_ne (by omega : k ≠ m + 1)]
    by_cases hkm : k = m
    · subst hkm; simp at hz; exact hchain hk' z hz he hs
    · rw [Function.update_of_ne (by omega : k + 1 ≠ m + 1)] at hz
      exact h.chain k (by omega) hk' z hz he hs

/-- **Deleting a token's history.**  For a TG run with configurations `conf P ss` and a token on
`y` at time `m`, there is a deletion chain `Y` on `[0, m]` with `Y m = some y`. -/
theorem del_back {T : Task n} {P Q : Finset (Lit n)} {ss : List (Step n)} (hrun : TGRun T P ss Q) :
    ∀ m (_ : m ≤ ss.length), ∀ y ∈ conf P ss m, ∃ Y : ℕ → Option (Lit n),
      Y m = some y ∧ DelChain P ss m Y := by
  intro m
  induction m with
  | zero =>
    intro _ y hy
    refine ⟨Function.update (fun _ => none) 0 (some y), by simp, ?_, ?_, ?_⟩
    · intro k hk z hz
      have : k = 0 := by omega
      subst this; simp at hz; subst hz; exact hy
    · intro k hk; omega
    · intro k hk; omega
  | succ m ih =>
    intro hm y hy
    have hm' : m < ss.length := hm
    have hval : ss[m].Valid (conf P ss m) := (valid_conf hrun m hm').2
    have hnext : conf P ss (m + 1) = ss[m].next (conf P ss m) := conf_succ P ss m hm'
    have heffb : ss[m].act.eff ∉ ss[m].base (conf P ss m) := Step.eff_notMem_base hval
    have hmemy : ∀ z, some y = some z → z ∈ conf P ss (m + 1) := by
      intro z hz; cases hz; exact hy
    by_cases hye : y = ss[m].act.eff
    · cases hsp : ss[m].split with
      | true =>
        -- created by this split: the split becomes a stutter
        refine ⟨Function.update (fun _ => none) (m + 1) (some y), by simp,
          (delChain_none hrun m).extend (some y) hmemy ?_ ?_⟩
        · intro _
          left
          rw [without_none, without_some, hnext, Step.next, hye, Finset.erase_insert heffb]
          simp [Step.base, hsp]
        · intro _ z _ _ hs; simp [hsp] at hs
      | false =>
        -- arrived by a move: follow it back to the precondition
        obtain ⟨Y', hY'm, hY'⟩ := ih (by omega) ss[m].act.pre hval.1
        refine ⟨Function.update Y' (m + 1) (some y), by simp, hY'.extend (some y) hmemy ?_ ?_⟩
        · intro _
          left
          rw [hY'm, without_some, without_some, hnext, Step.next, hye, Finset.erase_insert heffb]
          simp [Step.base, hsp]
        · intro _ _ _ _ _; exact hY'm
    · have hyb : y ∈ ss[m].base (conf P ss m) := by
        rw [hnext, Step.next, Finset.mem_insert] at hy
        exact hy.resolve_left hye
      have hyC : y ∈ conf P ss m := ss[m].base_subset _ hyb
      by_cases hsplit : ss[m].split = true ∧ ss[m].act.pre = y
      · -- the parent of this split: the split becomes a move
        refine ⟨Function.update (fun _ => none) (m + 1) (some y), by simp,
          (delChain_none hrun m).extend (some y) hmemy ?_ ?_⟩
        · intro _
          right
          have hfree := hval.2
          simp only [Step.base, hsplit.1, if_true] at hfree
          refine ⟨false, ⟨by simpa [← hsplit.2] using hval.1, ?_⟩, ?_⟩
          · simpa [Step.base, hsplit.2] using Step.free_erase hfree y
          · rw [without_none, without_some, hnext]
            simp [Step.next, Step.base, hsplit.1, ← hsplit.2,
              Finset.erase_insert_of_ne (Ne.symm (hsplit.2 ▸ hye))]
        · intro _ z hz he _; cases hz; exact absurd he.symm hye
      · -- idle at this step: delete it earlier as well
        have hypre : y ≠ ss[m].act.pre := by
          intro h
          by_cases hs : ss[m].split = true
          · exact hsplit ⟨hs, h.symm⟩
          · simp only [Step.base, hs] at hyb
            exact (Finset.mem_erase.1 hyb).1 h
        obtain ⟨Y', hY'm, hY'⟩ := ih (by omega) y hyC
        refine ⟨Function.update Y' (m + 1) (some y), by simp, hY'.extend (some y) hmemy ?_ ?_⟩
        · intro _
          right
          refine ⟨ss[m].split, ?_, ?_⟩
          · rw [hY'm, without_some]; exact Step.valid_erase hval hypre
          · rw [hY'm, without_some, without_some, hnext]
            exact (Step.next_erase ss[m] (conf P ss m) hye).symm
        · intro _ z hz he _; cases hz; exact absurd he.symm hye

end STRIPS.OneOne
