import StripsOneOne.Repair

/-!
# NoCore: solutions without core windows satisfy LapStar (HANDOFF.md §30–§31)

A *core window* of a run is a pair of consecutive departures `a < g` of one token from one literal
such that no step of the causal past of `g` from `a` on is novel.  If a run has no core window, it
satisfies LapStar directly: the novel step found in `past(g) ∩ [a, g]` lies at or after `a`, so it is
below no step before `a` (`lapStar_of_noCore`).  Hence it suffices that every self-flip-free task
has *some* shortest solution without core windows (`plan_bound_of_noCore`).  The proof plan for that
statement (selection by Φ and a tie-breaker, and the repairs `relocate`, `resource`, `clone_one`)
is in HANDOFF §30.
-/

namespace STRIPS.OneOne

variable {n : ℕ} {r : Bool}

/-- **No core windows**: for consecutive departures `a < g` of one token from one literal, some
step of the causal past of `g` from `a` on is novel. -/
def NoCore (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : Prop :=
  ∀ a g (ha : a < ss.length) (hg : g < ss.length), a < g →
    ss[a].split = false → ss[g].split = false → ss[a].act.pre = ss[g].act.pre →
    tokAt r P₀ ss a ss[a].act.pre = tokAt r P₀ ss g ss[g].act.pre →
    (∀ j (hj : j < ss.length), a < j → j < g → ss[j].split = false →
      ss[j].act.pre = ss[g].act.pre → tokAt r P₀ ss j ss[j].act.pre ≠ tokAt r P₀ ss g ss[g].act.pre) →
    ∃ f, a ≤ f ∧ IsNov r P₀ ss f ∧ CLe ss f g

/-- **A run without core windows satisfies LapStar.** -/
theorem lapStar_of_noCore {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : NoCore r P₀ ss) :
    LapStar r P₀ ss := by
  intro a g ha hg hag hsa hsg hpre htok hcons
  obtain ⟨f, haf, hf, hfg⟩ := h a g ha hg hag hsa hsg hpre htok hcons
  exact ⟨f, hf, hfg, fun j _ hja _ hc => by have := CLe.le hc; omega⟩

/-- **Some core-free shortest solution for every task gives polynomial plans.** -/
theorem plan_bound_of_noCore
    (hS : ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
      ∃ P₀ ss, IsShortest T P₀ ss ∧ NoCore r P₀ ss)
    {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (1 + 2 * (2 * (3 * n) * (2 * (3 * n) + 1))) * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n) :=
  plan_bound_of_lapStar (r := r) (fun m T' π' hnf hπ' => by
    obtain ⟨P₀, ss, h, hn⟩ := hS m T' π' hnf hπ'
    exact ⟨P₀, ss, h, lapStar_of_noCore hn⟩) hπ

end STRIPS.OneOne

/-! ### The selection: minimal token-time, then lexicographically maximal novelty -/

namespace STRIPS.OneOne

variable {n : ℕ} {r : Bool}

open Classical in
/-- The novelty vector of a run as a number: bit `L - 1 - i` is set iff step `i` is novel, so a
larger value means more novelty earlier (lexicographic from the start). -/
noncomputable def psi (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : ℕ :=
  ∑ i ∈ Finset.range ss.length, if IsNov r P₀ ss i then 2 ^ (ss.length - 1 - i) else 0

lemma psi_lt (r : Bool) (P₀ : Finset (Lit n)) (ss : List (Step n)) : psi r P₀ ss < 2 ^ ss.length := by
  classical
  unfold psi
  calc ∑ i ∈ Finset.range ss.length, (if IsNov r P₀ ss i then 2 ^ (ss.length - 1 - i) else 0)
      ≤ ∑ i ∈ Finset.range ss.length, 2 ^ (ss.length - 1 - i) :=
        Finset.sum_le_sum (fun i _ => by split <;> simp)
    _ = ∑ i ∈ Finset.range ss.length, 2 ^ i := by
        apply Finset.sum_nbij' (fun i => ss.length - 1 - i) (fun i => ss.length - 1 - i)
        all_goals intro i hi
        all_goals simp only [Finset.mem_range] at hi ⊢
        all_goals omega
    _ < 2 ^ ss.length := by
        have key : ∀ L, ∑ i ∈ Finset.range L, 2 ^ i + 1 = 2 ^ L := by
          intro L
          induction L with
          | zero => simp
          | succ L ih => rw [Finset.sum_range_succ, pow_succ]; omega
        have := key ss.length; omega

/-- **Core windows can be repaired**: a Φ-minimal solution with a core window admits a shortest
solution with smaller token-time, or with the same token-time and larger novelty vector.  The
intended proof is the case analysis of HANDOFF §30 (re-sourcing, `clone_one`, `relocate`). -/
def CoreRepairable (r : Bool) : Prop :=
  ∀ m (T : Task m) (P₀ : Finset (Lit m)) (ss : List (Step m)),
    (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → PhiMin T P₀ ss → ¬ NoCore r P₀ ss →
    ∃ P' ss', IsShortest T P' ss' ∧
      (phi P' ss' < phi P₀ ss ∨ (phi P' ss' = phi P₀ ss ∧ psi r P₀ ss < psi r P' ss'))

/-- Among Φ-minimal solutions there is one with maximal novelty vector. -/
theorem exists_phiMin_psiMax {T : Task n} {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ P₀ ss, PhiMin T P₀ ss ∧ ∀ P' ss', PhiMin T P' ss' → psi r P' ss' ≤ psi r P₀ ss := by
  classical
  obtain ⟨P₁, ss₁, h₁⟩ := exists_phiMin hπ
  -- all Φ-minimal solutions have the length of ss₁
  have hlen : ∀ P' ss', PhiMin T P' ss' → ss'.length = ss₁.length := fun P' ss' h' =>
    le_antisymm (h'.1.2 _ _ h₁.1.1) (h₁.1.2 _ _ h'.1.1)
  have hex : ∃ v, ∃ P' ss', PhiMin T P' ss' ∧ psi r P' ss' = v := ⟨_, P₁, ss₁, h₁, rfl⟩
  have hbound : ∀ v, (∃ P' ss', PhiMin T P' ss' ∧ psi r P' ss' = v) → v ≤ 2 ^ ss₁.length := by
    rintro v ⟨P', ss', h', rfl⟩
    have := psi_lt r P' ss'; rw [hlen P' ss' h'] at this; omega
  set v := Nat.findGreatest (fun v => ∃ P' ss', PhiMin T P' ss' ∧ psi r P' ss' = v)
    (2 ^ ss₁.length) with hv
  obtain ⟨P₀, ss, h, hψ⟩ : ∃ P' ss', PhiMin T P' ss' ∧ psi r P' ss' = v :=
    Nat.findGreatest_spec (P := fun v => ∃ P' ss', PhiMin T P' ss' ∧ psi r P' ss' = v)
      (hbound _ ⟨P₁, ss₁, h₁, rfl⟩) ⟨P₁, ss₁, h₁, rfl⟩
  refine ⟨P₀, ss, h, fun P' ss' h' => ?_⟩
  rw [hψ]
  exact Nat.le_findGreatest (hbound _ ⟨P', ss', h', rfl⟩) ⟨P', ss', h', rfl⟩

/-- **Repairable core windows give core-free shortest solutions.** -/
theorem exists_noCore_of_repairable (hR : CoreRepairable r) {T : Task n}
    (hnf : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ P₀ ss, IsShortest T P₀ ss ∧ NoCore r P₀ ss := by
  obtain ⟨P₀, ss, h, hmax⟩ := exists_phiMin_psiMax (r := r) hπ
  refine ⟨P₀, ss, h.1, ?_⟩
  by_contra hc
  obtain ⟨P', ss', hs', hbetter⟩ := hR n T P₀ ss hnf h hc
  have hphi := h.2 P' ss' hs'
  rcases hbetter with hlt | ⟨heq, hψ⟩
  · omega
  · have h' : PhiMin T P' ss' := ⟨hs', fun P'' ss'' h'' => heq ▸ h.2 P'' ss'' h''⟩
    have := hmax P' ss' h'
    omega

/-- **STRIPS-1-1 has polynomial plans if core windows are repairable.** -/
theorem plan_bound_of_coreRepairable (hR : CoreRepairable r) {T : Task n} {π : List (Act n)}
    (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤
      (1 + 2 * (2 * (3 * n) * (2 * (3 * n) + 1))) * ((2 * (3 * n) + 1) * (2 * (3 * n)) + 3 * n) :=
  plan_bound_of_noCore (r := r) (fun _ _ _ hnf hπ' => exists_noCore_of_repairable hR hnf hπ') hπ

end STRIPS.OneOne
