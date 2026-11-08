import Strips11.Barrier

set_option maxHeartbeats 2000000

namespace Strips11
namespace BlockEven

open Strips11.Witness
open Strips11.TwoGoalAll
open Strips11.M4B

variable {n m : ℕ}

/-! ### Reading a state at natural positions -/

/-- `xt s v` is the value of `s` at the natural position `v` (`false` off the range). -/
def xt (s : State (Fin n)) (v : ℕ) : Bool := if h : v < n then s ⟨v, h⟩ else false

theorem xt_of_lt {s : State (Fin n)} {v : ℕ} (h : v < n) : xt s v = s ⟨v, h⟩ := by
  simp [xt, h]

theorem xt_pre {s : State (Fin n)} {a : Action (Fin n)} (h : s.Sat a.pre) :
    xt s a.pre.var.val = a.pre.val := by
  rw [xt_of_lt a.pre.var.isLt]
  exact h

theorem xt_step_same (s : State (Fin n)) (a : Action (Fin n)) :
    xt (step s a) a.eff.var.val = a.eff.val := by
  rw [xt_of_lt a.eff.var.isLt]
  have h : (⟨a.eff.var.val, a.eff.var.isLt⟩ : Fin n) = a.eff.var := Fin.ext rfl
  rw [h]
  exact State.set_same s a.eff

theorem xt_step_ne (s : State (Fin n)) (a : Action (Fin n)) {v : ℕ} (h : v ≠ a.eff.var.val) :
    xt (step s a) v = xt s v := by
  by_cases hv : v < n
  · simp only [xt, dif_pos hv]
    have hne : (⟨v, hv⟩ : Fin n) ≠ a.eff.var := fun he => h (by rw [← he])
    show s.set a.eff ⟨v, hv⟩ = s ⟨v, hv⟩
    rw [State.set_other _ _ hne]
  · simp only [xt, dif_neg hv]

/-! ### A run keeps a value that nothing changes -/

theorem xt_run_value {s : State (Fin n)} {γ : List (Action (Fin n))} {v : ℕ} {b : Bool}
    (h : ∀ a ∈ γ, a.eff.var.val = v → a.eff.val = b) (hstart : xt s v = b) :
    xt (run s γ) v = b := by
  induction γ generalizing s with
  | nil => exact hstart
  | cons a t ih =>
      have ht : ∀ x ∈ t, x.eff.var.val = v → x.eff.val = b :=
        fun x hx => h x (List.mem_cons_of_mem a hx)
      have hstep : xt (step s a) v = b := by
        by_cases hvar : a.eff.var.val = v
        · have h1 : xt (step s a) a.eff.var.val = a.eff.val := xt_step_same s a
          rw [hvar] at h1
          rw [h1, h a List.mem_cons_self hvar]
        · rw [xt_step_ne s a (fun he => hvar he.symm)]
          exact hstart
      exact ih ht hstep

theorem xt_run_const {s : State (Fin n)} {γ : List (Action (Fin n))} {v : ℕ}
    (h : ∀ a ∈ γ, a.eff.var.val ≠ v) : xt (run s γ) v = xt s v := by
  cases hb : xt s v
  · exact xt_run_value (fun a ha hvar => absurd hvar (h a ha)) hb
  · exact xt_run_value (fun a ha hvar => absurd hvar (h a ha)) hb

theorem exists_write_of_ne {s : State (Fin n)} {γ : List (Action (Fin n))} {v : ℕ} {b : Bool}
    (hstart : xt s v = b) (hend : xt (run s γ) v ≠ b) :
    ∃ a ∈ γ, a.eff.var.val = v ∧ a.eff.val ≠ b := by
  by_contra hcon
  have hcon' : ∀ a ∈ γ, a.eff.var.val = v → a.eff.val = b := by
    intro a ha hvar
    by_contra hne
    exact hcon ⟨a, ha, hvar, hne⟩
  exact hend (xt_run_value hcon' hstart)

/-- From `false` to `true` at a position, some write sets it to `true`. -/
theorem exists_true_write {s : State (Fin n)} {γ : List (Action (Fin n))} {v : ℕ}
    (hstart : xt s v = false) (hend : xt (run s γ) v = true) :
    ∃ a ∈ γ, a.eff.var.val = v ∧ a.eff.val = true := by
  obtain ⟨a, ha, hvar, hne⟩ := exists_write_of_ne (b := false) hstart (by rw [hend]; exact Bool.noConfusion)
  refine ⟨a, ha, hvar, ?_⟩
  cases hh : a.eff.val with
  | false => exact absurd hh hne
  | true => rfl

/-- From `true` to `false` at a position, some write sets it to `false`. -/
theorem exists_false_write {s : State (Fin n)} {γ : List (Action (Fin n))} {v : ℕ}
    (hstart : xt s v = true) (hend : xt (run s γ) v = false) :
    ∃ a ∈ γ, a.eff.var.val = v ∧ a.eff.val = false := by
  obtain ⟨a, ha, hvar, hne⟩ := exists_write_of_ne (b := true) hstart (by rw [hend]; exact Bool.noConfusion)
  refine ⟨a, ha, hvar, ?_⟩
  cases hh : a.eff.val with
  | false => rfl
  | true => exact absurd hh hne

/-- No write at all keeps the value of a state at that position. -/
theorem xt_step_other (s : State (Fin n)) (a : Action (Fin n)) {v : ℕ} (h : a.eff.var.val ≠ v) :
    xt (step s a) v = xt s v := xt_step_ne s a (fun he => h he.symm)

/-! ### Validity of concatenations -/

theorem valid_append (hn : 2 ≤ n) (s : State (Fin n)) (γ₁ γ₂ : List (Action (Fin n))) :
    (T hn).Valid s (γ₁ ++ γ₂) ↔ (T hn).Valid s γ₁ ∧ (T hn).Valid (run s γ₁) γ₂ := by
  induction γ₁ generalizing s with
  | nil => simp [Task.Valid, run]
  | cons a t ih =>
      rw [List.cons_append]
      simp only [Task.Valid, run]
      rw [ih]
      tauto

/-! ### The six shapes, read off by the effect value -/

/-- The guard of a `1`-write: `seedUp` (position `0`), an `up`-copy from `v-1`, or a
`jumpUp` from `n-v`. -/
theorem one_guard_cases (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ (T hn).acts)
    (hb : a.eff.val = true) :
    (a.pre.val = false ∧ a.pre.var.val = a.eff.var.val ∧ a.eff.var.val = 0) ∨
      (a.pre.val = true ∧ a.pre.var.val + 1 = a.eff.var.val) ∨
      (a.pre.val = true ∧ a.pre.var.val + a.eff.var.val = n ∧ 2 * a.eff.var.val ≤ n - 1) := by
  have hs := shaped2_of_mem_acts hn ha
  rcases hs with ⟨h1, h2, h3, h4⟩ | ⟨_, _, h3, _⟩ | ⟨h2, _, h4⟩ | ⟨_, h3, _⟩ |
    ⟨h2, _, h4, h5⟩ | ⟨_, h3, _, _⟩
  · exact Or.inl ⟨h2, by rw [h1], h4⟩
  · exact absurd hb (by rw [h3]; exact Bool.noConfusion)
  · exact Or.inr (Or.inl ⟨h2, by omega⟩)
  · exact absurd hb (by rw [h3]; exact Bool.noConfusion)
  · exact Or.inr (Or.inr ⟨h2, h4, h5⟩)
  · exact absurd hb (by rw [h3]; exact Bool.noConfusion)

/-- The guard of a `0`-write: `seedDn` (position `n-2`), a `dn`-copy from `v+1`, or a
`jumpDn` from `n-3-v`. -/
theorem zero_guard_cases (hn : 2 ≤ n) {a : Action (Fin n)} (ha : a ∈ (T hn).acts)
    (hb : a.eff.val = false) :
    (a.pre.val = true ∧ a.pre.var.val = a.eff.var.val ∧ a.eff.var.val = n - 2) ∨
      (a.pre.val = false ∧ a.eff.var.val + 1 = a.pre.var.val) ∨
      (a.pre.val = false ∧ a.pre.var.val + a.eff.var.val + 3 = n ∧
        n - 2 ≤ 2 * a.eff.var.val) := by
  have hs := shaped2_of_mem_acts hn ha
  rcases hs with ⟨_, _, h3, _⟩ | ⟨h1, h2, _, h4⟩ | ⟨_, h3, _⟩ | ⟨h2, _, h4⟩ |
    ⟨_, h3, _, _⟩ | ⟨h2, _, h4, h5⟩
  · exact absurd hb (by rw [h3]; exact Bool.noConfusion)
  · exact Or.inl ⟨h2, by rw [h1], h4⟩
  · exact absurd hb (by rw [h3]; exact Bool.noConfusion)
  · exact Or.inr (Or.inl ⟨h2, by omega⟩)
  · exact absurd hb (by rw [h3]; exact Bool.noConfusion)
  · exact Or.inr (Or.inr ⟨h2, h4, h5⟩)

/-! ### The three guards that do the blocking (n = 2m) -/

/-- A `1`-write of `x m` is guarded by `x (m-1) = 1`: `jumpUp m` does not exist when `n = 2m`. -/
theorem one_at_m_guard (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {a : Action (Fin n)} (ha : a ∈ (T hn).acts) (hvar : a.eff.var.val = m)
    (hb : a.eff.val = true) :
    a.pre.val = true ∧ a.pre.var.val = m - 1 := by
  rcases one_guard_cases hn ha hb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · omega
  · exact ⟨h1, by omega⟩
  · omega

/-- A `0`-write of `x (m-2)` is guarded by `x (m-1) = 0`: the `jumpDn` option is excluded by
its side condition. -/
theorem zero_at_m2_guard (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {a : Action (Fin n)} (ha : a ∈ (T hn).acts) (hvar : a.eff.var.val = m - 2)
    (hb : a.eff.val = false) :
    a.pre.val = false ∧ a.pre.var.val = m - 1 := by
  rcases zero_guard_cases hn ha hb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · omega
  · exact ⟨h1, by omega⟩
  · omega

/-- A `0`-write of `x (m-1)` is guarded by `x m = 0` or by `x (m-2) = 0`. -/
theorem zero_at_m1_guard (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {a : Action (Fin n)} (ha : a ∈ (T hn).acts) (hvar : a.eff.var.val = m - 1)
    (hb : a.eff.val = false) :
    (a.pre.val = false ∧ a.pre.var.val = m) ∨ (a.pre.val = false ∧ a.pre.var.val = m - 2) := by
  rcases zero_guard_cases hn ha hb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · omega
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, by omega⟩

/-- A `1`-write of `x (m-1)` is guarded by `x (m-2) = 1` (`up (m-2)`) or by `x (m+1) = 1`
(`jumpUp (m-1)`). -/
theorem one_at_m1_guard (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {a : Action (Fin n)} (ha : a ∈ (T hn).acts) (hvar : a.eff.var.val = m - 1)
    (hb : a.eff.val = true) :
    (a.pre.val = true ∧ a.pre.var.val = m - 2) ∨ (a.pre.val = true ∧ a.pre.var.val = m + 1) := by
  rcases one_guard_cases hn ha hb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · omega
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, by omega⟩


/-! ### Lists: first occurrence and splitting at an element -/

theorem exists_first {α : Type*} (L : List α) (P : α → Prop) :
    (∃ a ∈ L, P a) → ∃ γ₁ a γ₂, L = γ₁ ++ a :: γ₂ ∧ P a ∧ ∀ b ∈ γ₁, ¬P b := by
  induction L with
  | nil => intro h; obtain ⟨a, ha, _⟩ := h; simp at ha
  | cons c t ih =>
      intro h
      by_cases hc : P c
      · exact ⟨[], c, t, rfl, hc, by simp⟩
      · obtain ⟨γ₁, a, γ₂, heq, hpa, hP⟩ := ih (by
          obtain ⟨a, ha, hpa⟩ := h
          rcases List.mem_cons.mp ha with rfl | ha
          · exact absurd hpa hc
          · exact ⟨a, ha, hpa⟩)
        exact ⟨c :: γ₁, a, γ₂, by rw [heq]; rfl, hpa, by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hc
          · exact hP b hb⟩

theorem append_of_mem {α : Type*} {L : List α} {a : α} (h : a ∈ L) :
    ∃ s t, L = s ++ a :: t := by
  induction L with
  | nil => simp at h
  | cons c t ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨[], t, rfl⟩
      · obtain ⟨s, t', he⟩ := ih h
        exact ⟨c :: s, t', by rw [he]; rfl⟩

theorem run_cons_split (s : State (Fin n)) (γ₁ : List (Action (Fin n))) (a : Action (Fin n))
    (γ₂ : List (Action (Fin n))) :
    run s (γ₁ ++ a :: γ₂) = run (step (run s γ₁) a) γ₂ := by
  rw [run_append']; rfl

theorem run_split {s : State (Fin n)} {γ γ₁ γ₂ : List (Action (Fin n))} {a : Action (Fin n)}
    (heq : γ = γ₁ ++ a :: γ₂) : run s γ = run (step (run s γ₁) a) γ₂ := by
  rw [heq, run_cons_split]

/-- Validity decomposed at a member: everything before `a`, `a` itself, everything after. -/
theorem valid_take (hn : 2 ≤ n) {s : State (Fin n)} {γ : List (Action (Fin n))}
    (hv : (T hn).Valid s γ) {γ₁ : List (Action (Fin n))} {a : Action (Fin n)}
    {γ₂ : List (Action (Fin n))} (heq : γ = γ₁ ++ a :: γ₂) :
    (T hn).Valid s γ₁ ∧ a ∈ (T hn).acts ∧ (run s γ₁).Sat a.pre ∧
      (T hn).Valid (step (run s γ₁) a) γ₂ := by
  rw [heq, valid_append] at hv
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2⟩

/-! ### The blocking core -/

/-- **The blocking core.**  Suppose `x (m-1) = 1` and `x (m-2) = 1` at the start of a legal run,
the run contains no `1`-write of `x (m-1)`, and it ends with `x (m-1) = 0` and `x m = 1`.
Then `False`. -/
theorem core (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {s : State (Fin n)} {γ : List (Action (Fin n))}
    (hv : (T hn).Valid s γ)
    (hno : ∀ b ∈ γ, b.eff.var.val = m - 1 → b.eff.val ≠ true)
    (hsA : xt s (m - 1) = true) (hsD : xt s (m - 2) = true)
    (hendA : xt (run s γ) (m - 1) = false) (hendB : xt (run s γ) m = true) :
    False := by
  classical
  -- a 0-write of `x (m-1)` exists; take the first
  obtain ⟨a0, ha0, hvar0, hb0⟩ := exists_false_write hsA hendA
  obtain ⟨γ₁, a, γ₂, heq, ⟨hvarA, hbA⟩, hfirst⟩ :=
    exists_first γ (fun b => b.eff.var.val = m - 1 ∧ b.eff.val = false) ⟨a0, ha0, hvar0, hb0⟩
  obtain ⟨hv₁, hmem, hsat, -⟩ := valid_take hn hv heq
  -- `γ₁` contains no write at all at position `m-1`
  have hnoA₁ : ∀ b ∈ γ₁, b.eff.var.val ≠ m - 1 := by
    intro b hb hbv
    have hbγ : b ∈ γ := by rw [heq]; exact List.mem_append_left _ hb
    have hne := hno b hbγ hbv
    have h1 := hfirst b hb
    cases hbv' : b.eff.val with
    | true => exact hne hbv'
    | false => exact h1 ⟨hbv, hbv'⟩
  have hpre : xt (run s γ₁) a.pre.var.val = a.pre.val := xt_pre hsat
  rcases zero_at_m1_guard hn h2m hm hmem hvarA hbA with ⟨hpv, hpvar⟩ | ⟨hpv, hpvar⟩
  · -- `a` is guarded by `x m = 0`
    have hB₁ : xt (run s γ₁) m = false := by
      rw [← hpvar, ← hpv]; exact hpre
    have hBstep : xt (step (run s γ₁) a) m = false := by
      rw [xt_step_ne _ _ (by omega : m ≠ a.eff.var.val)]
      exact hB₁
    have hBend : xt (run (step (run s γ₁) a) γ₂) m = true := by
      rw [← run_split heq]; exact hendB
    -- a `1`-write of `x m` after `a`
    obtain ⟨c, hc, hcvar, hctrue⟩ := exists_true_write hBstep hBend
    obtain ⟨δ₁, δ₂, heqc⟩ := append_of_mem hc
    have heqc' : γ = (γ₁ ++ a :: δ₁) ++ c :: δ₂ := by
      rw [heq, heqc]
      simp [List.append_assoc]
    obtain ⟨-, hmemc, hsatc, -⟩ := valid_take hn hv heqc'
    have hguard := one_at_m_guard hn h2m hm hmemc hcvar hctrue
    -- but `x (m-1)` is `0` from `a` onwards
    have hstepA : xt (step (run s γ₁) a) (m - 1) = false := by
      have h1 : xt (step (run s γ₁) a) a.eff.var.val = a.eff.val := xt_step_same _ _
      rw [hvarA] at h1
      rw [h1, hbA]
    have hvalδ : ∀ b ∈ δ₁, b.eff.var.val = m - 1 → b.eff.val = false := by
      intro b hb hbv
      have hbγ : b ∈ γ := by
        rw [heqc']
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem a hb))
      have hne := hno b hbγ hbv
      cases hbv' : b.eff.val with
      | false => rfl
      | true => exact absurd hbv' hne
    have hAc : xt (run s (γ₁ ++ a :: δ₁)) (m - 1) = false := by
      rw [run_cons_split]
      exact xt_run_value hvalδ hstepA
    have hcontra : xt (run s (γ₁ ++ a :: δ₁)) c.pre.var.val = c.pre.val := xt_pre hsatc
    rw [hguard.2, hguard.1, hAc] at hcontra
    exact Bool.noConfusion hcontra
  · -- `a` is guarded by `x (m-2) = 0`: a `0`-write of `x (m-2)` must precede it
    have hD₁ : xt (run s γ₁) (m - 2) = false := by
      rw [← hpvar, ← hpv]; exact hpre
    obtain ⟨d0, hd0, hdv0, hdb0⟩ := exists_false_write hsD hD₁
    obtain ⟨ε₁, d, ε₂, heqd, ⟨hdvar, hdb⟩, hdfirst⟩ :=
      exists_first γ₁ (fun b => b.eff.var.val = m - 2 ∧ b.eff.val = false)
        ⟨d0, hd0, hdv0, hdb0⟩
    obtain ⟨-, hmemd, hsatd, -⟩ := valid_take hn hv₁ heqd
    have hnoD₁ : ∀ b ∈ ε₁, b.eff.var.val = m - 2 → b.eff.val = true := by
      intro b hb hbv
      have hne := hdfirst b hb
      cases hbv' : b.eff.val with
      | true => rfl
      | false => exact absurd ⟨hbv, hbv'⟩ hne
    have hDε : xt (run s ε₁) (m - 2) = true := xt_run_value hnoD₁ hsD
    have hAε : xt (run s ε₁) (m - 1) = true := by
      rw [xt_run_const (fun b hb => hnoA₁ b (by rw [heqd]; exact List.mem_append_left _ hb))]
      exact hsA
    have hguard := zero_at_m2_guard hn h2m hm hmemd hdvar hdb
    have hcontra : xt (run s ε₁) d.pre.var.val = d.pre.val := xt_pre hsatd
    rw [hguard.2, hguard.1, hAε] at hcontra
    exact Bool.noConfusion hcontra

/-! ### Last occurrence -/

theorem exists_last {α : Type*} (L : List α) (P : α → Prop) :
    (∃ a ∈ L, P a) → ∃ γ₁ a γ₂, L = γ₁ ++ a :: γ₂ ∧ P a ∧ ∀ b ∈ γ₂, ¬P b := by
  induction L using List.reverseRecOn with
  | nil => intro h; obtain ⟨a, ha, _⟩ := h; simp at ha
  | append_singleton l c ih =>
      intro h
      by_cases hc : P c
      · exact ⟨l, c, [], by simp, hc, by simp⟩
      · obtain ⟨γ₁, a, γ₂, heq, hpa, hP⟩ := ih (by
          obtain ⟨a, ha, hpa⟩ := h
          rcases List.mem_append.mp ha with ha | ha
          · exact ⟨a, ha, hpa⟩
          · rw [List.mem_singleton] at ha
            exact absurd (ha ▸ hpa) hc)
        refine ⟨γ₁, a, γ₂ ++ [c], ?_, hpa, ?_⟩
        · rw [heq]; simp [List.append_assoc]
        · intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hP b hb
          · rw [List.mem_singleton] at hb
            exact hb ▸ hc

/-! ### The blocking lemma for even `n` -/

/-- **Lemma A.**  If every write of position `v` in `γ` sets it to `b`, and some write of `v`
occurs, then the value at `v` at the end is `b`. -/
theorem exists_write_end_value {s : State (Fin n)} {γ : List (Action (Fin n))} {v : ℕ} {b : Bool}
    (h : ∀ a ∈ γ, a.eff.var.val = v → a.eff.val = b) (hex : ∃ a ∈ γ, a.eff.var.val = v) :
    xt (run s γ) v = b := by
  classical
  obtain ⟨γ₁, a, γ₂, heq, hva, hfirst⟩ := exists_first γ (fun c => c.eff.var.val = v) hex
  have hno₁ : ∀ c ∈ γ₁, c.eff.var.val ≠ v := fun c hc => hfirst c hc
  have hstart : xt (step (run s γ₁) a) v = b := by
    rw [← hva, xt_step_same]
    exact h a (by rw [heq]; simp) hva
  rw [run_split heq]
  exact xt_run_value (fun c hc => h c (by rw [heq]; simp [hc])) hstart

/-- **Lemma B.**  If every write of position `v` in `γ` sets it to `b` and the end value is not
`b`, then `γ` does not write `v` at all. -/
theorem no_write_of_end {s : State (Fin n)} {γ : List (Action (Fin n))} {v : ℕ} {b : Bool}
    (h : ∀ a ∈ γ, a.eff.var.val = v → a.eff.val = b) (hend : xt (run s γ) v ≠ b) :
    ∀ a ∈ γ, a.eff.var.val ≠ v := by
  by_contra hc
  have hex : ∃ a ∈ γ, a.eff.var.val = v := by
    by_contra h
    exact hc (fun a ha => by
      by_contra hv
      exact h ⟨a, ha, hv⟩)
  exact hend (exists_write_end_value h hex)

/-- **The blocking lemma (`n = 2m`), decomposition form, ARBITRARY START STATE.**
If `π` is a legal run of the family ending in a state that satisfies the two goal literals, and
`a` is a `1`-write of `x (m-1)` with no later `1`-write of `x (m-1)`, then `a` is `jumpUp (m-1)`:
its guard is `x (m+1) = 1`.  (`up (m-2)`, the only other possibility, is impossible: the `0`-write
of `x (m-1)` that the goal forces needs `x m = 0` or `x (m-2) = 0`, and neither can be repaired
without writing `x (m-1) := 1` again.)

Applicable verbatim to `Tail n` (start `1^n`), where `T n`'s actions and goal are reused. -/
theorem block_even_general (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {s₀ : State (Fin n)} {π : List (Action (Fin n))}
    (hv : (T hn).Valid s₀ π) (hgoal : ∀ l ∈ (T hn).goal, (run s₀ π).Sat l)
    {γ₁ : List (Action (Fin n))} {a : Action (Fin n)} {γ₂ : List (Action (Fin n))}
    (heq : π = γ₁ ++ a :: γ₂)
    (hvar : a.eff.var.val = m - 1) (hb : a.eff.val = true)
    (hno : ∀ b ∈ γ₂, b.eff.var.val = m - 1 → b.eff.val ≠ true) :
    a.pre.val = true ∧ a.pre.var.val = m + 1 := by
  classical
  obtain ⟨hv₁, hmem, hsat, hv₂⟩ := valid_take hn hv heq
  have hinit : xt (run s₀ γ₁) a.pre.var.val = a.pre.val := xt_pre hsat
  have hendA : xt (run (step (run s₀ γ₁) a) γ₂) (m - 1) = false := by
    have hmem' : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [Strips11.TwoGoalAll.T, Strips11.TwoGoalAll.goalF]
    have h := hgoal _ hmem'
    rw [run_split heq] at h
    have hx : xt (run (step (run s₀ γ₁) a) γ₂) (n / 2 - 1) = false := by
      rw [xt_of_lt (by omega)]
      exact h
    have h1 : n / 2 - 1 = m - 1 := by omega
    rw [h1] at hx
    exact hx
  have hendB : xt (run (step (run s₀ γ₁) a) γ₂) m = true := by
    have hmem' : (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [Strips11.TwoGoalAll.T, Strips11.TwoGoalAll.goalF]
    have h := hgoal _ hmem'
    rw [run_split heq] at h
    have hx : xt (run (step (run s₀ γ₁) a) γ₂) (n / 2) = true := by
      rw [xt_of_lt (by omega)]
      exact h
    have h1 : n / 2 = m := by omega
    rw [h1] at hx
    exact hx
  have hsA : xt (step (run s₀ γ₁) a) (m - 1) = true := by
    have h1 : xt (step (run s₀ γ₁) a) a.eff.var.val = a.eff.val := xt_step_same _ _
    rw [hvar] at h1
    rw [h1, hb]
  rcases one_at_m1_guard hn h2m hm hmem hvar hb with ⟨hpv, hpvar⟩ | ⟨hpv, hpvar⟩
  · exfalso
    have hsD : xt (step (run s₀ γ₁) a) (m - 2) = true := by
      rw [xt_step_ne _ _ (by omega : m - 2 ≠ a.eff.var.val)]
      rw [hpvar, hpv] at hinit
      exact hinit
    exact core hn h2m hm hv₂ hno hsA hsD hendA hendB
  · exact ⟨hpv, hpvar⟩

/-- **The blocking lemma (`n = 2m`), decomposition form**, for `T n` itself (start `0^n`). -/
theorem block_even (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {π : List (Action (Fin n))} (hsol : (T hn).Solves π)
    {γ₁ : List (Action (Fin n))} {a : Action (Fin n)} {γ₂ : List (Action (Fin n))}
    (heq : π = γ₁ ++ a :: γ₂)
    (hvar : a.eff.var.val = m - 1) (hb : a.eff.val = true)
    (hno : ∀ b ∈ γ₂, b.eff.var.val = m - 1 → b.eff.val ≠ true) :
    a.pre.val = true ∧ a.pre.var.val = m + 1 :=
  block_even_general hn h2m hm hsol.1 hsol.2 heq hvar hb hno

/-- **The blocking lemma (`n = 2m`), last-write form.**  In every solving plan of `T (2m)` the
last `1`-write of `x (m-1)` is `jumpUp (m-1)`, so it is guarded by `x (m+1) = 1`. -/
theorem last_one_write_even (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {π : List (Action (Fin n))} (hsol : (T hn).Solves π) :
    ∃ γ₁ : List (Action (Fin n)), ∃ a : Action (Fin n), ∃ γ₂ : List (Action (Fin n)),
      π = γ₁ ++ a :: γ₂ ∧ a.eff.var.val = m - 1 ∧
      a.eff.val = true ∧ (∀ b ∈ γ₂, b.eff.var.val = m - 1 → b.eff.val ≠ true) ∧
      a.pre.val = true ∧ a.pre.var.val = m + 1 := by
  classical
  obtain ⟨π₁, π₂, heq1, hone⟩ := exists_all_ones hn hsol
  have hv12 : (T hn).Valid (fun _ => false) (π₁ ++ π₂) := by
    rw [← heq1]; exact hsol.1
  have hv₁ : (T hn).Valid (fun _ => false) π₁ := valid_append_left hn hv12
  have hex : ∃ a ∈ π, a.eff.var.val = m - 1 ∧ a.eff.val = true := by
    have hstart : xt (fun _ => false : State (Fin n)) (m - 1) = false := by
      rw [xt_of_lt (by omega)]
    have hend : xt (run (fun _ => false : State (Fin n)) π₁) (m - 1) = true := by
      rw [xt_of_lt (by omega)]
      exact hone _
    obtain ⟨a, ha, hvar, hb⟩ := exists_true_write hstart hend
    exact ⟨a, by rw [heq1]; exact List.mem_append_left _ ha, hvar, hb⟩
  obtain ⟨γ₁, a, γ₂, heq, ⟨hvar, hb⟩, hlast⟩ :=
    exists_last π (fun b => b.eff.var.val = m - 1 ∧ b.eff.val = true) hex
  refine ⟨γ₁, a, γ₂, heq, hvar, hb, ?_, ?_⟩
  · intro b hb' hv' htrue
    exact hlast b hb' ⟨hv', htrue⟩
  · exact block_even hn h2m hm hsol heq hvar hb
      (fun b hb' hv' htrue => hlast b hb' ⟨hv', htrue⟩)

#print axioms Strips11.BlockEven.last_one_write_even
#print axioms Strips11.BlockEven.block_even

/-- **The time-ordering corollary (`n = 2m`).**  In every solving plan the last `0`-write of
`x (m-1)` happens strictly after the last write of `x m`: after it, position `m` is never written.
Consequently that last `0`-write is `jumpDn (m-1)`, guarded by `x (m-2) = 0` -- `dn m` would need
`x m = 0` with no later write of `m`, contradicting the goal.  The goal pair
`(x (m-1) = 0, x m = 1)` therefore cannot be reached by writing `m` at the end: writing
`x m := 1` needs `x (m-1) = 1`. -/
theorem last_zero_m1_after_writes_m (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {π : List (Action (Fin n))} (hsol : (T hn).Solves π) :
    ∃ γ₁ : List (Action (Fin n)), ∃ a : Action (Fin n), ∃ γ₂ : List (Action (Fin n)),
      π = γ₁ ++ a :: γ₂ ∧ a.eff.var.val = m - 1 ∧ a.eff.val = false ∧
      (∀ b ∈ γ₂, b.eff.var.val = m - 1 → b.eff.val ≠ false) ∧
      (∀ b ∈ γ₂, b.eff.var.val ≠ m) ∧
      a.pre.val = false ∧ a.pre.var.val = m - 2 := by
  classical
  have hv : (T hn).Valid (fun _ => false) π := hsol.1
  have hgoalA : xt (run (fun _ => false : State (Fin n)) π) (m - 1) = false := by
    have hmem' : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [Strips11.TwoGoalAll.T, Strips11.TwoGoalAll.goalF]
    have h := hsol.2 _ hmem'
    have hx : xt (run (fun _ => false : State (Fin n)) π) (n / 2 - 1) = false := by
      rw [xt_of_lt (by omega)]; exact h
    have h1 : n / 2 - 1 = m - 1 := by omega
    rw [h1] at hx; exact hx
  have hgoalB : xt (run (fun _ => false : State (Fin n)) π) m = true := by
    have hmem' : (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [Strips11.TwoGoalAll.T, Strips11.TwoGoalAll.goalF]
    have h := hsol.2 _ hmem'
    have hx : xt (run (fun _ => false : State (Fin n)) π) (n / 2) = true := by
      rw [xt_of_lt (by omega)]; exact h
    have h1 : n / 2 = m := by omega
    rw [h1] at hx; exact hx
  -- the last write of position `m`
  have hex : ∃ a ∈ π, a.eff.var.val = m := by
    have hstart : xt (fun _ => false : State (Fin n)) m = false := by
      rw [xt_of_lt (by omega)]
    obtain ⟨a, ha, hvar, -⟩ := exists_true_write hstart hgoalB
    exact ⟨a, ha, hvar⟩
  obtain ⟨δ₁, c, δ₂, heq, hcvar, hlast⟩ :=
    exists_last π (fun b => b.eff.var.val = m) hex
  obtain ⟨hv₁, hmem, hsat, hv₂⟩ := valid_take hn hv heq
  have hno₂ : ∀ b ∈ δ₂, b.eff.var.val ≠ m := fun b hb => hlast b hb
  -- the last write of `m` sets it to `1`, because the goal says `x m = 1`
  have hcval : c.eff.val = true := by
    have h1 : xt (run (fun _ => false : State (Fin n)) π) m = c.eff.val := by
      rw [run_split heq, xt_run_const hno₂, ← hcvar]
      exact xt_step_same _ _
    rw [← h1]; exact hgoalB
  have hcguard := one_at_m_guard hn h2m hm hmem hcvar hcval
  -- so at that moment `x (m-1) = 1`, and the goal needs `0`: a `0`-write follows
  have hstart' : xt (step (run (fun _ => false : State (Fin n)) δ₁) c) (m - 1) = true := by
    rw [xt_step_ne _ _ (by omega : m - 1 ≠ c.eff.var.val)]
    have h := xt_pre hsat
    rw [hcguard.2, hcguard.1] at h
    exact h
  have hend' : xt (run (step (run (fun _ => false : State (Fin n)) δ₁) c) δ₂) (m - 1) = false := by
    rw [← run_split heq]; exact hgoalA
  obtain ⟨e, he, hevar, heval⟩ := exists_false_write hstart' hend'
  -- the last `0`-write of `x (m-1)` in `δ₂`
  obtain ⟨ζ₁, x, ζ₂, heqζ, ⟨hxvar, hxval⟩, hxlast⟩ :=
    exists_last δ₂ (fun b => b.eff.var.val = m - 1 ∧ b.eff.val = false) ⟨e, he, hevar, heval⟩
  have heqx : π = (δ₁ ++ c :: ζ₁) ++ x :: ζ₂ := by
    rw [heq, heqζ]
    simp [List.append_assoc]
  -- a `dn m` guard is impossible: `m` is never written again, so `x m` would end at `0`
  have hguardx : x.pre.val = false ∧ x.pre.var.val = m - 2 := by
    obtain ⟨-, hmemx, hsatx, hvx⟩ := valid_take hn hv heqx
    rcases zero_at_m1_guard hn h2m hm hmemx hxvar hxval with ⟨hpv, hpvar⟩ | ⟨hpv, hpvar⟩
    · exfalso
      have hzero : xt (step (run (fun _ => false : State (Fin n)) (δ₁ ++ c :: ζ₁)) x) m = false := by
        rw [xt_step_ne _ _ (by omega : m ≠ x.eff.var.val)]
        have h := xt_pre hsatx
        rw [hpvar, hpv] at h
        exact h
      have hend : xt (run (step (run (fun _ => false : State (Fin n)) (δ₁ ++ c :: ζ₁)) x) ζ₂) m
          = false := by
        rw [xt_run_const (fun b hb => hno₂ b (by
          rw [heqζ]; exact List.mem_append_right _ (List.mem_cons_of_mem x hb)))]
        exact hzero
      rw [← run_split heqx] at hend
      rw [hend] at hgoalB
      exact Bool.noConfusion hgoalB
    · exact ⟨hpv, hpvar⟩
  refine ⟨δ₁ ++ c :: ζ₁, x, ζ₂, heqx, hxvar, hxval, ?_, ?_, hguardx⟩
  · intro b hb hv' hbval
    exact hxlast b hb ⟨hv', hbval⟩
  · intro b hb
    exact hno₂ b (by rw [heqζ]; exact List.mem_append_right _ (List.mem_cons_of_mem x hb))

#print axioms Strips11.BlockEven.last_zero_m1_after_writes_m

/-- **The time-ordering lemma (`n = 2m`), ARBITRARY START STATE.**  Let `π` be a legal run of the
family ending in a state that satisfies the two goal literals, and let `a` be the LAST `0`-write of
`x (m-1)`.  Then `a` is `jumpDn (m-1)`: its guard is `x (m-2) = 0`, not `x m = 0`.

Applicable verbatim to `Tail n` (start `1^n`).  This is the dependency that `M2Half`'s distinctness
count cannot see: the last `0`-write of `x (m-1)` is tied to position `m-2`, while the last write of
`x m` is tied to `x (m-1) = 1`, so the `0`-write must come after every write of `m`. -/
theorem last_zero_m1_guard_general (hn : 2 ≤ n) (h2m : n = 2 * m) (hm : 2 ≤ m)
    {s₀ : State (Fin n)} {π : List (Action (Fin n))}
    (hv : (T hn).Valid s₀ π) (hgoal : ∀ l ∈ (T hn).goal, (run s₀ π).Sat l)
    {γ₁ : List (Action (Fin n))} {a : Action (Fin n)} {γ₂ : List (Action (Fin n))}
    (heq : π = γ₁ ++ a :: γ₂) (hvar : a.eff.var.val = m - 1) (hval : a.eff.val = false)
    (hlast : ∀ b ∈ γ₂, b.eff.var.val = m - 1 → b.eff.val ≠ false) :
    a.pre.val = false ∧ a.pre.var.val = m - 2 := by
  classical
  obtain ⟨hv₁, hmem, hsat, hv₂⟩ := valid_take hn hv heq
  have hendA : xt (run s₀ π) (m - 1) = false := by
    have hmem' : (⟨⟨n / 2 - 1, by omega⟩, false⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [Strips11.TwoGoalAll.T, Strips11.TwoGoalAll.goalF]
    have h := hgoal _ hmem'
    have hx : xt (run s₀ π) (n / 2 - 1) = false := by
      rw [xt_of_lt (by omega)]; exact h
    have h1 : n / 2 - 1 = m - 1 := by omega
    rw [h1] at hx; exact hx
  have hendB : xt (run s₀ π) m = true := by
    have hmem' : (⟨⟨n / 2, by omega⟩, true⟩ : Lit (Fin n)) ∈ (T hn).goal := by
      simp [Strips11.TwoGoalAll.T, Strips11.TwoGoalAll.goalF]
    have h := hgoal _ hmem'
    have hx : xt (run s₀ π) (n / 2) = true := by
      rw [xt_of_lt (by omega)]; exact h
    have h1 : n / 2 = m := by omega
    rw [h1] at hx; exact hx
  rcases zero_at_m1_guard hn h2m hm hmem hvar hval with ⟨hpv, hpvar⟩ | ⟨hpv, hpvar⟩
  · -- `a` is `dn m`: then `m` is never written again, and `x m` would end at `0`
    exfalso
    have hs : xt (step (run s₀ γ₁) a) m = false := by
      rw [xt_step_ne _ _ (by omega : m ≠ a.eff.var.val)]
      have h := xt_pre hsat
      rw [hpvar, hpv] at h
      exact h
    have hend' : xt (run (step (run s₀ γ₁) a) γ₂) m = true := by
      rw [← run_split heq]; exact hendB
    have hendA' : xt (run (step (run s₀ γ₁) a) γ₂) (m - 1) = false := by
      rw [← run_split heq]; exact hendA
    -- `γ₂` has no `0`-write of `x (m-1)` (last) and the value ends at `false`, so no write at all
    have htrue : ∀ b ∈ γ₂, b.eff.var.val = m - 1 → b.eff.val = true := by
      intro b hb hv'
      have hne := hlast b hb hv'
      cases hbv : b.eff.val with
      | true => rfl
      | false => exact absurd hbv hne
    have hnw : ∀ b ∈ γ₂, b.eff.var.val ≠ m - 1 :=
      no_write_of_end htrue (by rw [hendA']; exact Bool.noConfusion)
    have hsA : xt (step (run s₀ γ₁) a) (m - 1) = false := by
      have h1 : xt (step (run s₀ γ₁) a) a.eff.var.val = a.eff.val := xt_step_same _ _
      rw [hvar] at h1
      rw [h1, hval]
    -- but `x m` must become `1`, and the only `1`-write of `m` is guarded by `x (m-1) = 1`
    obtain ⟨c, hc, hcvar, hctrue⟩ := exists_true_write hs hend'
    obtain ⟨χ₁, χ₂, heqc⟩ := append_of_mem hc
    obtain ⟨-, hmemc, hsatc, -⟩ := valid_take hn hv₂ heqc
    have hguard := one_at_m_guard hn h2m hm hmemc hcvar hctrue
    have hcontra : xt (run (step (run s₀ γ₁) a) χ₁) c.pre.var.val = c.pre.val := xt_pre hsatc
    rw [hguard.2, hguard.1] at hcontra
    have hzero : xt (run (step (run s₀ γ₁) a) χ₁) (m - 1) = false := by
      rw [xt_run_const (fun b hb => hnw b (by rw [heqc]; exact List.mem_append_left _ hb))]
      exact hsA
    rw [hzero] at hcontra
    exact Bool.noConfusion hcontra
  · exact ⟨hpv, hpvar⟩

#print axioms Strips11.BlockEven.block_even_general
#print axioms Strips11.BlockEven.last_zero_m1_guard_general
#print axioms Strips11.BlockEven.exists_write_end_value
#print axioms Strips11.BlockEven.no_write_of_end

end BlockEven
end Strips11
