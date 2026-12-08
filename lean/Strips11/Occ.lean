/-
  THE ACTION-MULTIPLICITY COORDINATE (swarm smw52u8uw, member m2; addendum 156).

  An action of an `n`-variable task is a pair of literals, so there are at most `4n^2` of them
  (`card_action`).  With `occ a pi` = the number of occurrences of `a` in `pi` and
  `occMax pi = max_a occ a pi`:

      sum_occ_eq_length     :  sum_a occ a pi = pi.length
      length_le_four_mul    :  pi.length <= 4 n^2 * occMax pi
      polyPlans_iff_polyOcc :  PolyPlans <-> PolyOcc

  So the witness question is EXACTLY "can one action be forced to occur more than polynomially
  often in a shortest plan" -- a thirteenth equivalent form (forward is `occMax <= length`,
  backward is `length <= 4 n^2 * occMax`), NOT a weaker statement.

      polyPlans_of_occBound      :  OccBound C -> PolyPlans,   explicitly  minLen <= 4 C n^3
      polyPlans_of_repeatCeiling :  RepeatCeiling -> PolyPlans, explicitly  minLen <= 4 n^2 (2n+1)

  **The resetting lemma** is the useful new lemma, and it is stated at POSITION level:
  `occ_le_one_add_litCount_of_minLen` : for a shortest solving plan, every occurrence of `a`
  after the first is preceded by a step whose effect is `a.eff.twin` (i.e. `a.eff.var` written to
  the other value).  `2n+1` is exactly what this gives if POSITIONS could be replaced by DISTINCT
  ACTIONS (at most `2n` actions share a fixed effect literal), and that step is the whole
  question.  Measured (m2, exact BFS): the gap `#witness positions - #distinct witness actions`
  is 1..4 on Path6/Path7/Cert8b/Record52/SCC8 and quadT, but 5, 11, 17, 23 on the engine at
  n = 10, 13, 17, 21 (`~1.5n`); at n = 21 one action is the resetter 16 times.  So the missing
  lemma is "no action resetters another action's occurrence more than O(1) times" -- pump
  exclusion -- and the engine's extremal `occMax` is `(3n-11)/2` (n odd) / `(3n-14)/2` (n even),
  i.e. `1.5n` against the `2n+1` ceiling.  Random instances have `occMax = 1`: repetition is an
  engineered phenomenon, not a generic one.

  Axioms: propext, Classical.choice, Quot.sound.
-/

import Strips11.Residual

namespace Strips11

namespace Witness

/-! ### The number of actions of an `n`-variable task -/

variable {n : ℕ}

/-- Actions are pairs of literals. -/
def actionEquiv (n : ℕ) : Action (Fin n) ≃ Lit (Fin n) × Lit (Fin n) where
  toFun a := (a.pre, a.eff)
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl

instance instFintypeAction (n : ℕ) : Fintype (Action (Fin n)) :=
  Fintype.ofEquiv (Lit (Fin n) × Lit (Fin n)) (actionEquiv n).symm

theorem card_lit (n : ℕ) : Fintype.card (Lit (Fin n)) = 2 * n := by
  have e : Lit (Fin n) ≃ Fin n × Bool :=
    { toFun := fun l => (l.var, l.val)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun l => by cases l; rfl
      right_inv := fun p => by cases p; rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem card_action (n : ℕ) : Fintype.card (Action (Fin n)) = 4 * n ^ 2 := by
  rw [Fintype.card_congr (actionEquiv n), Fintype.card_prod, card_lit]
  ring

/-! ### Multiplicity of an action in a plan -/

/-- How many times the action `a` occurs in the plan `π`. -/
def occ (a : Action (Fin n)) (π : List (Action (Fin n))) : ℕ :=
  (π.filter (fun b => b = a)).length

theorem occ_cons (a b : Action (Fin n)) (π : List (Action (Fin n))) :
    occ a (b :: π) = occ a π + if b = a then 1 else 0 := by
  unfold occ
  rw [List.filter_cons]
  by_cases h : b = a
  · simp [h]
  · simp [h]

@[simp] theorem occ_nil (a : Action (Fin n)) : occ a ([] : List (Action (Fin n))) = 0 := rfl

theorem occ_le_length (a : Action (Fin n)) (π : List (Action (Fin n))) : occ a π ≤ π.length := by
  unfold occ
  exact List.length_filter_le _ _

/-- The largest multiplicity of a single action in `π`. -/
def occMax (π : List (Action (Fin n))) : ℕ :=
  (Finset.univ : Finset (Action (Fin n))).sup (fun a => occ a π)

theorem occ_le_occMax (a : Action (Fin n)) (π : List (Action (Fin n))) :
    occ a π ≤ occMax π :=
  Finset.le_sup (f := fun a => occ a π) (Finset.mem_univ a)

theorem occMax_le_length (π : List (Action (Fin n))) : occMax π ≤ π.length :=
  Finset.sup_le (fun a _ => occ_le_length a π)

/-- **The multiplicities sum to the length.** -/
theorem sum_occ_eq_length (π : List (Action (Fin n))) :
    ∑ a : Action (Fin n), occ a π = π.length := by
  induction π with
  | nil => simp [occ]
  | cons b t ih =>
      have hcongr : (∑ a : Action (Fin n), occ a (b :: t))
          = ∑ a : Action (Fin n), (occ a t + if b = a then 1 else 0) :=
        Finset.sum_congr rfl (fun a _ => occ_cons a b t)
      rw [hcongr, Finset.sum_add_distrib, ih,
        Finset.sum_ite_eq Finset.univ b (fun _ => 1)]
      simp

/-- **Length is at most the number of action types times the maximal multiplicity.** -/
theorem length_le_card_mul_occMax (π : List (Action (Fin n))) :
    π.length ≤ Fintype.card (Action (Fin n)) * occMax π := by
  rw [← sum_occ_eq_length π]
  calc ∑ a : Action (Fin n), occ a π
      ≤ ∑ _a : Action (Fin n), occMax π := Finset.sum_le_sum (fun a _ => occ_le_occMax a π)
    _ = Fintype.card (Action (Fin n)) * occMax π := by simp

/-- **The counting bound**: `|π| <= 4 n^2 * occMax π`. -/
theorem length_le_four_mul (π : List (Action (Fin n))) :
    π.length ≤ 4 * n ^ 2 * occMax π := by
  rw [← card_action n]
  exact length_le_card_mul_occMax π

theorem minLen_le_four_mul {T : Task (Fin n)} {π : List (Action (Fin n))}
    (h : T.Solves π) : minLen T ≤ 4 * n ^ 2 * occMax π :=
  le_trans (minLen_le h) (length_le_four_mul π)

/-! ### The currency -/

/-- **Multiplicity-bounded plans.**  Some polynomial bounds, for every solvable task, the
maximal multiplicity of a single action in some solving plan. -/
def PolyOcc : Prop :=
  ∃ p : ℕ → ℕ, IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ occMax π ≤ p n

/-- **A linear multiplicity bound** (the counterpart of `Rounds.QuadWrites`). -/
def OccBound (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ occMax π ≤ C * n

theorem isPoly_quad_mul {f : ℕ → ℕ} (hf : IsPoly f) :
    IsPoly (fun m => 4 * m ^ 2 * f m) := by
  obtain ⟨C, k, hC⟩ := hf
  refine ⟨4 * C, k + 2, fun m => ?_⟩
  have h1 : f m ≤ C * (m + 1) ^ k := hC m
  have h2 : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ m) 2
  have h0 : 4 * m ^ 2 ≤ 4 * (m + 1) ^ 2 := Nat.mul_le_mul_left 4 h2
  calc 4 * m ^ 2 * f m ≤ 4 * (m + 1) ^ 2 * (C * (m + 1) ^ k) :=
        Nat.mul_le_mul h0 h1
    _ = 4 * C * (m + 1) ^ (k + 2) := by rw [Nat.pow_add]; ring

theorem isPoly_quad_lin : IsPoly (fun m => 4 * m ^ 2 * (2 * m + 1)) := by
  refine ⟨12, 3, fun m => ?_⟩
  have h : ((4 * m ^ 2 * (2 * m + 1) : ℕ) : ℤ) ≤ ((12 * (m + 1) ^ 3 : ℕ) : ℤ) := by
    push_cast
    nlinarith [Nat.zero_le m]
  exact_mod_cast h

theorem isPoly_quad_cubic (C : ℕ) : IsPoly (fun m => 4 * m ^ 2 * (C * m)) := by
  refine ⟨4 * C, 3, fun m => ?_⟩
  have h : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m) 3
  calc 4 * m ^ 2 * (C * m) = 4 * C * m ^ 3 := by ring
    _ ≤ 4 * C * (m + 1) ^ 3 := Nat.mul_le_mul_left _ h

/-- **A polynomial multiplicity bound gives polynomial plans.** -/
theorem polyPlans_of_polyOcc (h : PolyOcc) : PolyPlans := by
  obtain ⟨p, hp, hb⟩ := h
  refine ⟨fun n => 4 * n ^ 2 * p n, isPoly_quad_mul hp, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hocc⟩ := hb n T hT
  exact ⟨π, hπ, le_trans (length_le_four_mul π) (Nat.mul_le_mul_left _ hocc)⟩

/-- Conversely a polynomial plan length bounds the multiplicity. -/
theorem polyOcc_of_polyPlans (h : PolyPlans) : PolyOcc := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun n T hT => by
    obtain ⟨π, hπ, hlen⟩ := hb n T hT
    exact ⟨π, hπ, le_trans (occMax_le_length π) hlen⟩⟩

/-- **The currency is exact**: bounded action multiplicity `<=>` short plans. -/
theorem polyPlans_iff_polyOcc : PolyPlans ↔ PolyOcc :=
  ⟨polyOcc_of_polyPlans, polyPlans_of_polyOcc⟩

theorem inNP_of_polyOcc (h : PolyOcc) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_polyOcc h)

/-- **A linear multiplicity bound settles the question**: `minLen <= 4C n^3`. -/
theorem polyPlans_of_occBound (C : ℕ) (h : OccBound C) : PolyPlans := by
  refine ⟨fun n => 4 * n ^ 2 * (C * n), isPoly_quad_cubic C, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hocc⟩ := h n T hT
  exact ⟨π, hπ, le_trans (length_le_four_mul π) (Nat.mul_le_mul_left _ hocc)⟩

theorem inNP_of_occBound (C : ℕ) (h : OccBound C) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_occBound C h)

/-! ### The sharp hypothesis: the repeat ceiling `2n+1` -/

/-- **The repeat ceiling.**  Every solvable task has a solving plan in which no action is used
more than `2n+1` times.  `2n+1` is what the resetting argument would give (at most `2n` actions
share a fixed effect literal); the argument fails only where the resetting step is the same
action again -- the pump.  Every measured instance satisfies it; whether it is a theorem is
open, and by `polyPlans_of_repeatCeiling` it is enough. -/
def RepeatCeiling : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ occMax π ≤ 2 * n + 1

/-- **The repeat ceiling implies `PolyPlans`, with the explicit bound `4n^2(2n+1)`.** -/
theorem polyPlans_of_repeatCeiling (h : RepeatCeiling) : PolyPlans := by
  refine ⟨fun n => 4 * n ^ 2 * (2 * n + 1), isPoly_quad_lin, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hocc⟩ := h n T hT
  exact ⟨π, hπ, le_trans (length_le_four_mul π) (Nat.mul_le_mul_left _ hocc)⟩

theorem inNP_of_repeatCeiling (h : RepeatCeiling) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_repeatCeiling h)


/-! ### The resetting lemma: `occ a <= 1 + #(positions with the twin effect)`

Each occurrence of `a` after the first is preceded by a step that writes `a.eff.var` to the
other value -- i.e. by a step whose effect literal is `a.eff.twin`.  Stated over *positions*
this is a theorem; the step from positions to *actions* (which would give `occ <= 2n+1`) is
exactly where a pump can make the same action serve repeatedly. -/

variable {n : ℕ}

/-- The number of steps of `π` whose effect literal is `l`. -/
def litCount (l : Lit (Fin n)) (π : List (Action (Fin n))) : ℕ :=
  (π.filter (fun a => a.eff = l)).length

theorem litCount_cons (l : Lit (Fin n)) (x : Action (Fin n)) (π : List (Action (Fin n))) :
    litCount l (x :: π) = litCount l π + if x.eff = l then 1 else 0 := by
  unfold litCount
  rw [List.filter_cons]
  by_cases h : x.eff = l
  · simp [h]
  · simp [h]

theorem occ_append (a : Action (Fin n)) (p q : List (Action (Fin n))) :
    occ a (p ++ q) = occ a p + occ a q := by
  induction p with
  | nil => simp [occ]
  | cons b t ih => simp only [List.cons_append, occ_cons, ih]; omega

theorem litCount_append (l : Lit (Fin n)) (p q : List (Action (Fin n))) :
    litCount l (p ++ q) = litCount l p + litCount l q := by
  induction p with
  | nil => simp [litCount]
  | cons b t ih => simp only [List.cons_append, litCount_cons, ih]; omega

theorem occ_single (a x : Action (Fin n)) : occ a [x] = if x = a then 1 else 0 := by
  have h : occ a [x] = occ a [] + if x = a then 1 else 0 := occ_cons a x []
  rw [h, occ_nil]
  simp

theorem litCount_single (l : Lit (Fin n)) (x : Action (Fin n)) :
    litCount l [x] = if x.eff = l then 1 else 0 := by
  have h : litCount l [x] = litCount l [] + if x.eff = l then 1 else 0 := litCount_cons l x []
  rw [h]
  simp [litCount]

theorem run_append (s : State (Fin n)) (p q : List (Action (Fin n))) :
    run s (p ++ q) = run (run s p) q := by
  induction p generalizing s with
  | nil => simp [run]
  | cons b t ih => simp only [List.cons_append, run, ih]

theorem run_single (s : State (Fin n)) (x : Action (Fin n)) : run s [x] = step s x := rfl

/-- Every step of the plan is applicable at the running state and changes the state. -/
def Stepwise (s : State (Fin n)) : List (Action (Fin n)) → Prop
  | [] => True
  | a :: t => s.Sat a.pre ∧ ¬ s.Sat a.eff ∧ Stepwise (step s a) t

theorem stepwise_get (s : State (Fin n)) (π : List (Action (Fin n))) (hw : Stepwise s π) :
    ∀ (i : ℕ) (h : i < π.length),
      (run s (π.take i)).Sat (π[i]).pre ∧ ¬ (run s (π.take i)).Sat (π[i]).eff := by
  induction π generalizing s with
  | nil => intro i h; exact absurd h (by simp)
  | cons x t ih =>
      intro i h
      match i with
      | 0 => exact ⟨hw.1, hw.2.1⟩
      | j + 1 =>
          have hj : j < t.length := by simpa using h
          have h0 : (x :: t)[j + 1] = t[j] := List.getElem_cons_succ x t j h
          have h1 : (x :: t).take (j + 1) = x :: t.take j := List.take_succ_cons
          rw [h0, h1]
          exact ih (step s x) hw.2.2 j (by simpa using h)

/-- **The resetting bound.**  In a plan every step of which is applicable and effective,
an action occurs at most `1 + #(steps whose effect literal is its twin)` times. -/
theorem occ_le_one_add_litCount (s : State (Fin n)) (π : List (Action (Fin n)))
    (hw : Stepwise s π) (a : Action (Fin n)) :
    occ a π ≤ 1 + litCount a.eff.twin π := by
  have aux : ∀ (i : ℕ), i ≤ π.length →
      occ a (π.take i) ≤ 1 + litCount a.eff.twin (π.take i) ∧
      (occ a (π.take i) = 1 + litCount a.eff.twin (π.take i) → (run s (π.take i)).Sat a.eff) := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨?_, ?_⟩
        · simp [occ, litCount]
        · intro h; simp [occ, litCount] at h
    | succ i ih =>
        intro hi
        have hi' : i < π.length := by omega
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        obtain ⟨hpre, heff⟩ := stepwise_get s π hw i hi'
        have htake : π.take (i + 1) = π.take i ++ [π[i]] :=
          (List.take_append_getElem hi').symm
        rw [htake, occ_append, occ_single, litCount_append, litCount_single, run_append,
          run_single]
        by_cases hxa : π[i] = a
        · -- the new step is `a` itself: its effect is not the twin effect, and it is effective
          have heffne : π[i].eff ≠ a.eff.twin := by
            intro h
            rw [hxa] at h
            exact Lit.twin_ne a.eff h.symm
          rw [if_pos hxa, if_neg heffne]
          have hO : occ a (π.take i) ≤ litCount a.eff.twin (π.take i) := by
            rcases Nat.lt_or_ge (occ a (π.take i)) (1 + litCount a.eff.twin (π.take i)) with h1 | h1
            · omega
            · have ht : occ a (π.take i) = 1 + litCount a.eff.twin (π.take i) := by omega
              rw [hxa] at heff
              exact absurd (ih2 ht) heff
          refine ⟨by omega, ?_⟩
          intro _
          have hs : (step (run s (π.take i)) π[i]).Sat a.eff := by
            rw [hxa]
            exact State.sat_set _ _
          exact hs
        · by_cases hxt : π[i].eff = a.eff.twin
          · -- a resetting step: it increases the allowance
            rw [if_neg hxa, if_pos hxt]
            refine ⟨by omega, ?_⟩
            intro hcon
            omega
          · -- a step writing neither `a.eff` nor its twin: it cannot destroy `a.eff`
            rw [if_neg hxa, if_neg hxt]
            refine ⟨by omega, ?_⟩
            intro hcon
            have htight : occ a (π.take i) = 1 + litCount a.eff.twin (π.take i) := by omega
            have hsat := ih2 htight
            show ((run s (π.take i)).set π[i].eff) a.eff.var = a.eff.val
            by_cases hv : π[i].eff.var = a.eff.var
            · have hval : π[i].eff.val = a.eff.val := by
                by_contra hc
                apply hxt
                cases h1 : π[i].eff with
                | mk xv xb =>
                  cases h2 : a.eff with
                  | mk av ab =>
                    simp only [h1, h2] at hv hc ⊢
                    subst hv
                    cases xb <;> cases ab <;> simp_all [Lit.twin]
              rw [← hv, State.set_same, hval]
            · rw [State.set_other _ _ (fun hh => hv hh.symm)]
              exact hsat
  simpa using (aux π.length (le_refl _)).1



/-! ### Shortest plans are stepwise (no no-op steps) -/

theorem valid_get {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π) : ∀ (i : ℕ) (hi : i < π.length), (run s (π.take i)).Sat (π[i]).pre := by
  induction π generalizing s with
  | nil => intro i hi; exact absurd hi (by simp)
  | cons x t ih =>
      intro i hi
      match i with
      | 0 => exact h.2.1
      | j + 1 =>
          have hj : j < t.length := by simpa using hi
          have h0 : (x :: t)[j + 1] = t[j] := List.getElem_cons_succ x t j hi
          have h1 : (x :: t).take (j + 1) = x :: t.take j := List.take_succ_cons
          rw [h0, h1]
          exact ih h.2.2 j hj

theorem valid_of_noop {T : Task (Fin n)} {s : State (Fin n)} {p q : List (Action (Fin n))}
    {x : Action (Fin n)} (h : T.Valid s (p ++ x :: q)) (hx : step (run s p) x = run s p) :
    T.Valid s (p ++ q) := by
  induction p generalizing s with
  | nil =>
      have h0 : run s ([] : List (Action (Fin n))) = s := rfl
      rw [h0] at hx
      rw [← hx]
      exact h.2.2
  | cons b p' ih => exact ⟨h.1, h.2.1, ih h.2.2 hx⟩

theorem run_of_noop {s : State (Fin n)} {p q : List (Action (Fin n))} {x : Action (Fin n)}
    (hx : step (run s p) x = run s p) :
    run s (p ++ x :: q) = run s (p ++ q) := by
  rw [run_append, run_append]
  show run (step (run s p) x) q = run (run s p) q
  rw [hx]

theorem effective_of_minLen {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) (i : ℕ) (hi : i < π.length) :
    ¬ (run T.init (π.take i)).Sat (π[i]).eff := by
  intro hnoop
  have hdecomp : π = π.take i ++ π[i] :: π.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i π]
    rw [List.drop_eq_getElem_cons hi]
  have hpos : step (run T.init (π.take i)) π[i] = run T.init (π.take i) :=
    State.set_eq_self hnoop
  have hvalid : T.Valid T.init (π.take i ++ π.drop (i + 1)) := by
    have hv := hπ.1
    rw [hdecomp] at hv
    exact valid_of_noop hv hpos
  have hrun : run T.init (π.take i ++ π.drop (i + 1)) = run T.init π := by
    conv_rhs => rw [hdecomp]
    exact (run_of_noop (s := T.init) (p := π.take i) (q := π.drop (i + 1)) (x := π[i]) hpos).symm
  have hgoal : ∀ l ∈ T.goal, (run T.init (π.take i ++ π.drop (i + 1))).Sat l := by
    intro l hl
    rw [hrun]
    exact hπ.2 l hl
  have hsolve : T.Solves (π.take i ++ π.drop (i + 1)) := ⟨hvalid, hgoal⟩
  have h1 : minLen T ≤ (π.take i ++ π.drop (i + 1)).length := minLen_le hsolve
  have h2 : (π.take i ++ π.drop (i + 1)).length < π.length := by
    rw [List.length_append, List.length_take, List.length_drop]
    omega
  omega

theorem stepwise_of_valid {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (h : T.Valid s π)
    (heff : ∀ (i : ℕ) (hi : i < π.length), ¬ (run s (π.take i)).Sat (π[i]).eff) :
    Stepwise s π := by
  induction π generalizing s with
  | nil => trivial
  | cons x t ih =>
      refine ⟨h.2.1, heff 0 (by simp), ?_⟩
      exact ih h.2.2 (fun j hj => by
        have := heff (j + 1) (by simp; omega)
        rwa [List.take_succ_cons, List.getElem_cons_succ, run] at this)

/-- **A shortest solving plan is stepwise.** -/
theorem stepwise_of_minLen {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) : Stepwise T.init π :=
  stepwise_of_valid hπ.1 (fun i hi => effective_of_minLen hπ hlen i hi)

/-- **The resetting bound for a shortest plan.** -/
theorem occ_le_one_add_litCount_of_minLen {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = minLen T) (a : Action (Fin n)) :
    occ a π ≤ 1 + litCount a.eff.twin π :=
  occ_le_one_add_litCount T.init π (stepwise_of_minLen hπ hlen) a

end Witness

end Strips11

#print axioms Strips11.Witness.sum_occ_eq_length
#print axioms Strips11.Witness.occ_le_one_add_litCount
#print axioms Strips11.Witness.stepwise_of_minLen
#print axioms Strips11.Witness.occ_le_one_add_litCount_of_minLen
#print axioms Strips11.Witness.length_le_four_mul
#print axioms Strips11.Witness.polyPlans_iff_polyOcc
#print axioms Strips11.Witness.inNP_of_polyOcc
#print axioms Strips11.Witness.polyPlans_of_occBound
#print axioms Strips11.Witness.inNP_of_occBound
#print axioms Strips11.Witness.polyPlans_of_repeatCeiling
#print axioms Strips11.Witness.inNP_of_repeatCeiling
