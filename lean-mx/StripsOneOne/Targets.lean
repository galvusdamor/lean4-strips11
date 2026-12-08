import StripsOneOne.ChoiceBound
import StripsOneOne.MXCycle

/-!
# The target statements (PLAN.md WP0)

**Final target** (`SmallSolutions`): some polynomial bounds the length of a shortest plan of every
solvable STRIPS-1-1 task.

**Token-game target** (`CountBound V`): every solvable self-flip-free task on `m` variables has a
shortest TG solution in which every literal is entered (by a move or a split) at most `V m` times.
* `length_eq_sum_litEnt`: the length of a TG sequence is the sum of its literal entry counts, so
  `CountBound V` bounds shortest solutions by `2m · V m` (`length_le_of_litEnt`).
* `choiceBound_of_countBound`: it implies the choice-change form `ChoiceBound` of the open
  hypothesis (`choiceChanges ss ≤ ss.length`).
* `plan_bound_of_countBound` and **`smallSolutions_of_countBound`**: a polynomial `V` gives
  polynomial plans for all tasks (self-flips removed by `Task.sf`).

**MX target** (`MX.PolyBound q`): cheapest MX runs from conflict-free configurations have at most
`q m k` moves.  With start sets (`MX.IsShortestFrom`, shortest over all starts in `∏ A_t`, the
form that Theorem C′ produces) the same bound holds (`MX.PolyBound.from`).  This is milestone M7 of
the plan: together with Theorem C′ it gives polynomial plans for private-track STRIPS-1-1.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- The number of steps of `ss` that enter the literal `l` (moves and splits). -/
def litEnt (ss : List (Step n)) (l : Lit n) : ℕ := ss.countP (fun st => st.act.eff = l)

/-- Every step enters exactly one literal. -/
theorem length_eq_sum_litEnt (ss : List (Step n)) : ss.length = ∑ l : Lit n, litEnt ss l := by
  induction ss with
  | nil => simp [litEnt]
  | cons st ss ih =>
    simp only [litEnt, List.countP_cons, List.length_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ← ih]
    simp

lemma card_lit : Fintype.card (Lit n) = 2 * n := by
  simp [Lit, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Bounded literal entries bound the length. -/
theorem length_le_of_litEnt {ss : List (Step n)} {V : ℕ} (h : ∀ l, litEnt ss l ≤ V) :
    ss.length ≤ 2 * n * V := by
  rw [length_eq_sum_litEnt]
  calc ∑ l : Lit n, litEnt ss l ≤ ∑ _l : Lit n, V := Finset.sum_le_sum (fun l _ => h l)
    _ = 2 * n * V := by rw [Finset.sum_const, Finset.card_univ, card_lit, smul_eq_mul]

/-- A choice change is a step. -/
theorem choiceChanges_le_length (ss : List (Step n)) : choiceChanges ss ≤ ss.length := by
  unfold choiceChanges
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- **The token-game target**: every solvable self-flip-free task on `m` variables has a shortest
solution in which every literal is entered at most `V m` times. -/
def CountBound (V : ℕ → ℕ) : Prop :=
  ∀ m (T : Task m) (π : List (Act m)), (∀ a ∈ T.acts, a.pre.var ≠ a.eff.var) → T.IsPlan π →
    ∃ P₀ ss, IsShortest T P₀ ss ∧ ∀ l, litEnt ss l ≤ V m

/-- The count form implies the choice-change form of the open hypothesis. -/
theorem choiceBound_of_countBound {V : ℕ → ℕ} (hV : CountBound V) :
    ChoiceBound (fun m => 2 * m * V m) := by
  intro m T π hf hπ
  obtain ⟨P₀, ss, h, hl⟩ := hV m T π hf hπ
  exact ⟨P₀, ss, h, le_trans (choiceChanges_le_length ss) (length_le_of_litEnt hl)⟩

/-- **Plans from literal counts.** -/
theorem plan_bound_of_countBound {V : ℕ → ℕ} (hV : CountBound V) {T : Task n}
    {π : List (Act n)} (hπ : T.IsPlan π) :
    ∃ π', T.IsPlan π' ∧ π'.length ≤ 2 * (3 * n) * V (3 * n) := by
  obtain ⟨π₁, h₁⟩ := hπ.sf
  obtain ⟨P₀, ss, h, hl⟩ := hV _ _ π₁ T.sf_noflip h₁
  obtain ⟨π', hπ', hlen'⟩ := (plan_of_tgSolution h.1).of_sf
  simp only [List.length_map] at hlen'
  exact ⟨π', hπ', le_trans hlen' (length_le_of_litEnt hl)⟩

/-- **The final target**: shortest plans of solvable STRIPS-1-1 tasks have polynomial length. -/
def SmallSolutions : Prop :=
  ∃ c, ∀ n (T : Task n) (π : List (Act n)), T.IsPlan π →
    ∃ π', T.IsPlan π' ∧ π'.length ≤ (n + 2) ^ c

/-- **Final assembly**: a polynomial bound on literal entries gives polynomial plans. -/
theorem smallSolutions_of_countBound (c : ℕ) (hV : CountBound (fun m => (m + 2) ^ c)) :
    SmallSolutions := by
  refine ⟨2 * c + 3, fun n T π hπ => ?_⟩
  obtain ⟨π', hπ', hlen⟩ := plan_bound_of_countBound hV hπ
  refine ⟨π', hπ', le_trans hlen ?_⟩
  have h1 : 2 * (3 * n) ≤ (n + 2) ^ 3 := by nlinarith [sq_nonneg n]
  have h2 : (3 * n + 2) ^ c ≤ ((n + 2) ^ 2) ^ c :=
    Nat.pow_le_pow_left (by nlinarith) c
  calc 2 * (3 * n) * (3 * n + 2) ^ c ≤ (n + 2) ^ 3 * ((n + 2) ^ 2) ^ c :=
        Nat.mul_le_mul h1 h2
    _ = (n + 2) ^ (2 * c + 3) := by rw [← pow_mul, ← pow_add]; ring_nf

end STRIPS.OneOne

namespace MX

variable {k m : ℕ}

/-- **The MX target**: cheapest runs from conflict-free configurations have at most `q m k`
moves. -/
def PolyBound (q : ℕ → ℕ → ℕ) : Prop :=
  ∀ k m (I : Inst k m), I.SymmTwin → ∀ (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (L : ℕ), IsShortest I conf o L → Valid I (conf 0) → (∀ j, I.owner (conf 0 j) = j) →
    nMoves o L ≤ q m k

/-- A run that is cheapest among all runs from starts in `∏ A j` to its end. -/
def IsShortestFrom (I : Inst k m) (A : Fin k → Set (Fin m)) (conf : ℕ → Conf k m)
    (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) : Prop :=
  IsRun I conf o L ∧ (∀ j, conf 0 j ∈ A j) ∧
    ∀ c₀ N, (∀ j, c₀ j ∈ A j) → Reach I c₀ (conf L) N → nMoves o L ≤ N

/-- Cheapest over a start set implies cheapest from its own start. -/
theorem IsShortestFrom.isShortest {I : Inst k m} {A : Fin k → Set (Fin m)} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortestFrom I A conf o L) :
    IsShortest I conf o L :=
  ⟨h.1, fun N hN => h.2.2 _ N h.2.1 hN⟩

/-- Fixed-start bounds give start-set bounds. -/
theorem PolyBound.from {q : ℕ → ℕ → ℕ} (hq : PolyBound q) {I : Inst k m} (hI : I.SymmTwin)
    {A : Fin k → Set (Fin m)} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsShortestFrom I A conf o L) (hv : Valid I (conf 0))
    (h0 : ∀ j, I.owner (conf 0 j) = j) : nMoves o L ≤ q m k :=
  hq k m I hI conf o L h.isShortest hv h0

end MX
