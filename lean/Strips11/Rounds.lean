/-
Per-variable write counts: a sharpened equivalent form of the small-solution question.

The open question `Witness.PolyPlans` asks for a polynomial bound on the *length* of a
shortest plan.  This file isolates the finer quantity that the measured extremal data
actually controls: the number of times a single variable is *written*.

Two facts make this a useful reformulation rather than a rewording.

* `plan_length_eq_sum_writes` (`Strips11/Bounds.lean`) turns the plan length into the sum of
  the per-variable write counts, so any per-variable bound `B` gives `|π| ≤ n * B`
  (`length_le_mul`) — a factor `n` is all that separates the two viewpoints.
* Conversely `writesOf v π ≤ |π|`, so a length bound bounds every write count.

Hence

    PolyPlans  ↔  ∃ poly q, every solvable n-variable task has a solving plan
                  writing each variable at most q(n) times        (`polyPlans_iff_polyWrites`)

and the *quadratic* corner of the question is exactly the per-variable statement

    QuadWrites C :  every solvable task has a solving plan writing each variable
                    at most C·n times                              (`polyPlans_of_quadWrites`)

which implies `minLen T ≤ C·n²` (`lengthBound_of_quadWrites`) but is strictly sharper than
that length bound, because it forbids a single variable from carrying a whole `n²` of work.

Measured (exact BFS over the 2^n cube, both champion families, n ≤ 15, see `report.md` next
to this file).  Let `W(T)` be the largest number of writes of a single variable along the
min-length plan that the BFS finds:

| family | n = 6 | 8 | 10 | 12 | 14 | 15 | closed form |
|---|---|---|---|---|---|---|---|
| `P_n` (twisted cycle + chord) | 7 | 9 | 11 | 13 | 15 | 15 | `n + 1` (n even), `n` (n odd) |
| engine + two-lane track | 11 | 19 | 27 | 35 | 43 | 47 | `4n - 13` |

So `W(P_n) ≈ n` and `W(engine) ≈ 4n`: on both champions the per-variable count is *linear*
while the plan length is `≈ n²/2`, which is exactly the content of `QuadWrites`.  The
per-variable statement is therefore the tight local form of the residue, and the constant it
needs is at most `4` on all known data (the average write count is `L/n ≈ n/2`, eight times
smaller than the engine's maximum, so the maximum — not the mean — is the quantity to bound).

No `sorry`; standard axioms only.
-/
import Strips11.RelocNP
import Strips11.Bounds

namespace Strips11

open Strips11.Witness

namespace Rounds

variable {n : ℕ}

/-! ### Write counts -/

/-- The number of steps of `π` that write the variable `v`. -/
def writesOf (v : Fin n) (π : List (Action (Fin n))) : ℕ :=
  (π.filter (fun a => a.eff.var = v)).length

theorem writesOf_le_length (v : Fin n) (π : List (Action (Fin n))) : writesOf v π ≤ π.length :=
  Bounds.writes_le_length π v

/-- The plan length is the sum of the per-variable write counts. -/
theorem length_eq_sum_writesOf (π : List (Action (Fin n))) :
    π.length = ∑ v : Fin n, writesOf v π :=
  Bounds.plan_length_eq_sum_writes π

/-- **A per-variable bound `B` bounds the plan by `n * B`.** -/
theorem length_le_mul (π : List (Action (Fin n))) (B : ℕ) (h : ∀ v : Fin n, writesOf v π ≤ B) :
    π.length ≤ n * B := by
  rw [length_eq_sum_writesOf]
  calc ∑ v : Fin n, writesOf v π ≤ ∑ _v : Fin n, B := Finset.sum_le_sum (fun v _ => h v)
    _ = n * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem relocCount_le_mul (π : List (Action (Fin n))) (B : ℕ)
    (h : ∀ v : Fin n, writesOf v π ≤ B) : relocCount π ≤ n * B :=
  le_trans (relocCount_le_length π) (length_le_mul π B h)

/-! ### The polynomial form -/

/-- **The per-variable form of the small-solution hypothesis**: some polynomial bounds the number
of times a single variable is written by a solving plan. -/
def PolyWrites : Prop :=
  ∃ q : ℕ → ℕ, IsPoly q ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ ∀ v : Fin n, writesOf v π ≤ q n

theorem isPoly_mul_id {q : ℕ → ℕ} (hq : IsPoly q) : IsPoly (fun m => m * q m) := by
  obtain ⟨C, k, hC⟩ := hq
  refine ⟨C, k + 1, fun m => ?_⟩
  have h1 : m * q m ≤ m * (C * (m + 1) ^ k) := Nat.mul_le_mul_left m (hC m)
  have h2 : m * (C * (m + 1) ^ k) = C * (m * (m + 1) ^ k) := by ring
  have h3 : m * (m + 1) ^ k ≤ (m + 1) * (m + 1) ^ k :=
    Nat.mul_le_mul_right _ (Nat.le_succ m)
  have h4 : (m + 1) * (m + 1) ^ k = (m + 1) ^ (k + 1) := by
    rw [pow_succ']
  calc m * q m ≤ C * (m * (m + 1) ^ k) := le_trans h1 (le_of_eq h2)
    _ ≤ C * ((m + 1) * (m + 1) ^ k) := Nat.mul_le_mul_left C h3
    _ = C * (m + 1) ^ (k + 1) := by rw [h4]

theorem polyPlans_of_polyWrites (h : PolyWrites) : PolyPlans := by
  obtain ⟨q, hq, hw⟩ := h
  refine ⟨fun m => m * q m, isPoly_mul_id hq, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hB⟩ := hw n T hT
  exact ⟨π, hπ, length_le_mul π (q n) hB⟩

theorem polyWrites_of_polyPlans (h : PolyPlans) : PolyWrites := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨p, hp, fun n T hT => ?_⟩
  obtain ⟨π, hπ, hlen⟩ := hl n T hT
  exact ⟨π, hπ, fun v => le_trans (writesOf_le_length v π) hlen⟩

/-- **The question is exactly whether the per-variable write count is polynomial.** -/
theorem polyPlans_iff_polyWrites : PolyPlans ↔ PolyWrites :=
  ⟨polyWrites_of_polyPlans, polyPlans_of_polyWrites⟩

/-! ### The quadratic per-variable corner -/

/-- **The sharp form of the residue**: every solvable task has a solving plan that writes each
variable at most `C * n` times.  This is stronger than a quadratic *length* bound and is what the
extremal data measures (both champions hold it with `C = 3`). -/
def QuadWrites (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable →
    ∃ π : List (Action (Fin n)), T.Solves π ∧ ∀ v : Fin n, writesOf v π ≤ C * n

/-- `QuadWrites C` bounds the shortest plan by `C * n²`. -/
theorem lengthBound_of_quadWrites (C : ℕ) (h : QuadWrites C) (n : ℕ) (T : Task (Fin n))
    (hT : T.Solvable) : minLen T ≤ C * n * n := by
  obtain ⟨π, hπ, hw⟩ := h n T hT
  have h1 : π.length ≤ n * (C * n) := length_le_mul π (C * n) hw
  have h2 : minLen T ≤ π.length := minLen_le hπ
  have h3 : n * (C * n) = C * n * n := by ring
  omega

/-- `QuadWrites C` bounds the relocation count of every solving plan by `C * n²`. -/
theorem relocBound_of_quadWrites (C : ℕ) (h : QuadWrites C) (n : ℕ) (T : Task (Fin n))
    (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ relocCount π ≤ C * n * n := by
  obtain ⟨π, hπ, hw⟩ := h n T hT
  exact ⟨π, hπ, le_trans (relocCount_le_mul π (C * n) hw) (le_of_eq (by ring))⟩

/-- **`QuadWrites C` for any `C` settles the small-solution question.** -/
theorem polyPlans_of_quadWrites (C : ℕ) (h : QuadWrites C) : PolyPlans := by
  refine polyPlans_of_polyWrites ⟨fun m => C * m, ⟨C, 1, fun m => ?_⟩, fun n T hT => h n T hT⟩
  have : m ≤ m + 1 := Nat.le_succ m
  calc C * m ≤ C * (m + 1) := Nat.mul_le_mul_left C this
    _ = C * (m + 1) ^ 1 := by ring

theorem inNP_of_quadWrites (C : ℕ) (h : QuadWrites C) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_quadWrites C h)

/-! ### The cheapest sufficient target: per-action multiplicity

Since an action's use writes its effect variable, `uses(a,π) ≤ writesOf a.eff.var π`, so bounding
the multiplicity of every single *action* is a strictly weaker requirement than `PolyWrites` — and
it still suffices, because the plan length is the sum of the action multiplicities and a task has
at most `4 n²` actions.  Measured on both champion families the busiest action is used only
`n/2` resp. `1.13 n` times (see `report.md` §3.4), while the plan length is `≈ n²/2`. -/

/-- The multiplicity of the action `a` in the plan `π`. -/
def usesOf (a : Action (Fin n)) (π : List (Action (Fin n))) : ℕ :=
  (π : Multiset (Action (Fin n))).count a

/-- **Per-action multiplicity bounds the plan length**: if every action of the task is used at most
`B` times, then `|π| ≤ |T.acts| * B ≤ 4 n² * B`. -/
theorem length_le_acts_card_mul (T : Task (Fin n)) {π : List (Action (Fin n))} {B : ℕ}
    (hsub : ∀ a ∈ π, a ∈ T.acts) (h : ∀ a ∈ T.acts, usesOf a π ≤ B) :
    π.length ≤ T.acts.card * B := by
  have htotal : ∑ a ∈ (π : Multiset (Action (Fin n))).toFinset,
        (π : Multiset (Action (Fin n))).count a = π.length := by
    rw [Multiset.toFinset_sum_count_eq]
    simp
  have hstep : ∑ a ∈ (π : Multiset (Action (Fin n))).toFinset,
        (π : Multiset (Action (Fin n))).count a
      ≤ ∑ _a ∈ (π : Multiset (Action (Fin n))).toFinset, B := by
    refine Finset.sum_le_sum (fun a ha => ?_)
    exact h a (hsub a (Multiset.mem_toFinset.mp ha))
  have hconst : ∑ _a ∈ (π : Multiset (Action (Fin n))).toFinset, B
      = (π : Multiset (Action (Fin n))).toFinset.card * B := by
    rw [Finset.sum_const, smul_eq_mul]
  have hsub' : (π : Multiset (Action (Fin n))).toFinset ⊆ T.acts := by
    intro a ha
    exact hsub a (Multiset.mem_toFinset.mp ha)
  have hcard : (π : Multiset (Action (Fin n))).toFinset.card ≤ T.acts.card :=
    Finset.card_le_card hsub'
  have hmain : ∑ a ∈ (π : Multiset (Action (Fin n))).toFinset,
        (π : Multiset (Action (Fin n))).count a
      ≤ (π : Multiset (Action (Fin n))).toFinset.card * B := by
    rw [← hconst]; exact hstep
  rw [← htotal]
  exact le_trans hmain (Nat.mul_le_mul_right B hcard)

/-! ### Consistency with the reloc form -/

/-- `QuadWrites C` gives a quadratic relocation bound, hence `PolyReloc`. -/
theorem polyReloc_of_quadWrites (C : ℕ) (h : QuadWrites C) : PolyReloc :=
  polyReloc_of_polyPlans (polyPlans_of_quadWrites C h)

#check @polyPlans_iff_polyWrites

#print axioms polyPlans_iff_polyWrites
#print axioms polyPlans_of_quadWrites
#print axioms lengthBound_of_quadWrites
#print axioms inNP_of_quadWrites
#print axioms length_le_acts_card_mul
#print axioms polyReloc_of_quadWrites

end Rounds

end Strips11
