/-
GENERALISED FIRST/LAST PROPERTY  ==>  PolyPlans.

For a plan `π` and a step `j`, `wrank π j` is the smaller of the numbers of writes of the variable
`wvar π j` strictly before and strictly after `j`; rank `0` means the first or the last write of its
variable.  `FL π c` says: between any two consecutive gaps `(a,b)`, `(b,d)` of writes of a variable
`x` there is a step of rank `< c` writing another variable.

* `wcnt_le_of_FL` -- `FL π c ⟹ wcnt π x ≤ 4·c·n + 2` for every variable `x` (no shortness needed):
  the windows `(w_{2i}, w_{2i+2})` are disjoint, each holds a step of rank `< c`, and there are at
  most `2c` such steps per variable.
* `length_le_of_FL` -- hence `π.length ≤ n·(4·c·n + 2)`.
* `polyPlans_of_firstLast` -- if every solvable `NoSelf` task (`n ≥ 2`) has a shortest plan with
  `FL π c`, then `PolyPlans` (`minLen ≤ n·(4cn+2)` via `M6SelfFree.classMax_selfFree`).
-/
import Strips11.Justify
import Strips11.M2Delta
import Strips11.M6SelfFree
import Strips11.ClassMax

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Justify

namespace FirstLast

variable {n : ℕ}

/-- Number of writes of `wvar π j` strictly before `j`. -/
noncomputable def wbelow (π : List (Action (Fin n))) (j : Fin π.length) : ℕ :=
  (Finset.univ.filter (fun k : Fin π.length => k < j ∧ wvar π k = wvar π j)).card

/-- Number of writes of `wvar π j` strictly after `j`. -/
noncomputable def wabove (π : List (Action (Fin n))) (j : Fin π.length) : ℕ :=
  (Finset.univ.filter (fun k : Fin π.length => j < k ∧ wvar π k = wvar π j)).card

/-- The rank of a step: `0` iff it is the first or last write of its variable. -/
noncomputable def wrank (π : List (Action (Fin n))) (j : Fin π.length) : ℕ :=
  min (wbelow π j) (wabove π j)

/-- The generalised first/last property. -/
def FL (π : List (Action (Fin n))) (c : ℕ) : Prop :=
  ∀ (x : Fin n) (a b d : Fin π.length),
    wvar π a = x → wvar π b = x → wvar π d = x → a < b → b < d →
    (∀ k, a < k → k < b → wvar π k ≠ x) → (∀ k, b < k → k < d → wvar π k ≠ x) →
    ∃ t : Fin π.length, a < t ∧ t < d ∧ wvar π t ≠ x ∧ wrank π t < c

theorem wbelow_lt (π : List (Action (Fin n))) {t t' : Fin π.length} (h : t < t')
    (hv : wvar π t = wvar π t') : wbelow π t < wbelow π t' := by
  unfold wbelow
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨t, ?_, ?_⟩
    · simp [h, hv]
    · simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_trans hk.1 h, hk.2.trans hv⟩

theorem wabove_lt (π : List (Action (Fin n))) {t t' : Fin π.length} (h : t < t')
    (hv : wvar π t = wvar π t') : wabove π t' < wabove π t := by
  unfold wabove
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨t', ?_, ?_⟩
    · simp [h, hv]
    · simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_trans h hk.1, hk.2.trans hv.symm⟩

/-- At most `2c` steps of rank `< c` write a given variable. -/
theorem card_lowrank (π : List (Action (Fin n))) (c : ℕ) (y : Fin n) :
    (Finset.univ.filter (fun t : Fin π.length => wvar π t = y ∧ wrank π t < c)).card ≤ 2 * c := by
  set A := Finset.univ.filter (fun t : Fin π.length => wvar π t = y ∧ wbelow π t < c) with hA
  set B := Finset.univ.filter (fun t : Fin π.length => wvar π t = y ∧ wabove π t < c) with hB
  have hAc : A.card ≤ c := by
    have := Finset.card_le_card_of_injOn (fun t => wbelow π t) (s := A) (t := Finset.range c)
      (by intro t ht; simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at ht; simp [ht.2])
      (by
        intro t ht t' ht' he
        simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · have := wbelow_lt π hl (ht.1.trans ht'.1.symm); simp only at he; omega
        · have := wbelow_lt π hl (ht'.1.trans ht.1.symm); simp only at he; omega)
    simpa using this
  have hBc : B.card ≤ c := by
    have := Finset.card_le_card_of_injOn (fun t => wabove π t) (s := B) (t := Finset.range c)
      (by intro t ht; simp only [hB, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at ht; simp [ht.2])
      (by
        intro t ht t' ht' he
        simp only [hB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · have := wabove_lt π hl (ht.1.trans ht'.1.symm); simp only at he; omega
        · have := wabove_lt π hl (ht'.1.trans ht.1.symm); simp only at he; omega)
    simpa using this
  have hsub : (Finset.univ.filter (fun t : Fin π.length => wvar π t = y ∧ wrank π t < c)) ⊆ A ∪ B := by
    intro t ht
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
    simp only [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hb : wbelow π t < c
    · exact Or.inl ⟨h1, hb⟩
    · refine Or.inr ⟨h1, ?_⟩
      simp only [wrank, Nat.min_def] at h2
      split_ifs at h2 <;> omega
  calc _ ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ ≤ 2 * c := by omega

/-- At most `2cn` steps have rank `< c`. -/
theorem card_rank_lt (π : List (Action (Fin n))) (c : ℕ) :
    (Finset.univ.filter (fun t : Fin π.length => wrank π t < c)).card ≤ n * (2 * c) := by
  have hsub : (Finset.univ.filter (fun t : Fin π.length => wrank π t < c)) ⊆
      Finset.univ.biUnion (fun y : Fin n =>
        Finset.univ.filter (fun t : Fin π.length => wvar π t = y ∧ wrank π t < c)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨wvar π t, rfl, ht⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ y : Fin n, (Finset.univ.filter
          (fun t : Fin π.length => wvar π t = y ∧ wrank π t < c)).card := Finset.card_biUnion_le
    _ ≤ ∑ _y : Fin n, 2 * c := Finset.sum_le_sum (fun y _ => card_lowrank π c y)
    _ = n * (2 * c) := by simp

/-! ### Counting writes -/

theorem countP_eq_card_fin (p : Action (Fin n) → Prop) [DecidablePred p] :
    ∀ l : List (Action (Fin n)),
      l.countP (fun a => decide (p a)) =
        (Finset.univ.filter (fun i : Fin l.length => p l[i.1])).card := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Finset.card_filter]
    erw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    rw [Finset.card_filter] at ih
    rw [List.countP_cons, ih]
    by_cases hp : p a <;> simp [hp] <;> omega

theorem wcnt_eq_card (π : List (Action (Fin n))) (x : Fin n) :
    M2Delta.wcnt π x = (Finset.univ.filter (fun i : Fin π.length => wvar π i = x)).card := by
  unfold M2Delta.wcnt
  rw [← List.countP_eq_length_filter]
  have := countP_eq_card_fin (fun a : Action (Fin n) => a.eff.var = x) π
  simp only [wvar]
  convert this using 3
  exact Finset.filter_congr_decidable _ _ _

theorem length_eq_sum_wcnt (π : List (Action (Fin n))) :
    π.length = ∑ x : Fin n, M2Delta.wcnt π x := by
  simp_rw [wcnt_eq_card]
  calc π.length = (Finset.univ : Finset (Fin π.length)).card := by simp
    _ = _ := Finset.card_eq_sum_card_fiberwise (f := wvar π) (t := Finset.univ) (by simp)

/-! ### The main counting argument -/

/-- **`FL ⟹` few writes per variable.**  No shortness is needed. -/
theorem wcnt_le_of_FL {π : List (Action (Fin n))} {c : ℕ} (h : FL π c) (x : Fin n) :
    M2Delta.wcnt π x ≤ 4 * c * n + 2 := by
  rw [wcnt_eq_card]
  set W := Finset.univ.filter (fun i : Fin π.length => wvar π i = x) with hW
  set m := W.card with hm
  by_cases hm3 : m < 3
  · omega
  have hm3 : 3 ≤ m := by omega
  let e : Fin m ↪o Fin π.length := W.orderEmbOfFin rfl
  have hmem : ∀ i, wvar π (e i) = x := by
    intro i
    have : e i ∈ W := Finset.orderEmbOfFin_mem W rfl i
    simpa [hW] using this
  have hnone : ∀ (i : ℕ) (hi : i + 1 < m) (z : Fin π.length),
      e ⟨i, by omega⟩ < z → z < e ⟨i + 1, hi⟩ → wvar π z ≠ x := by
    intro i hi z h1 h2 hz
    have hzW : z ∈ (W : Set (Fin π.length)) := by simp [hW, hz]
    rw [← Finset.range_orderEmbOfFin W rfl] at hzW
    obtain ⟨j, hj⟩ := hzW
    have hj' : e j = z := hj
    rw [← hj'] at h1 h2
    have a1 := e.lt_iff_lt.mp h1
    have a2 := e.lt_iff_lt.mp h2
    simp only [Fin.lt_def] at a1 a2
    omega
  have : Nonempty (Fin π.length) := ⟨e ⟨0, by omega⟩⟩
  have hex : ∀ i : ℕ, ∃ t : Fin π.length, ∀ hi : 2 * i + 2 < m,
      e ⟨2 * i, by omega⟩ < t ∧ t < e ⟨2 * i + 2, hi⟩ ∧ wvar π t ≠ x ∧ wrank π t < c := by
    intro i
    by_cases hi : 2 * i + 2 < m
    · obtain ⟨t, ht⟩ := h x (e ⟨2 * i, by omega⟩) (e ⟨2 * i + 1, by omega⟩)
        (e ⟨2 * i + 2, hi⟩) (hmem _) (hmem _) (hmem _)
        (e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))) (e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega)))
        (fun k h1 h2 => hnone (2 * i) (by omega) k h1 h2)
        (fun k h1 h2 => hnone (2 * i + 1) (by omega) k h1 h2)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨Classical.arbitrary _, fun h' => absurd h' hi⟩
  choose tt htt using hex
  set k := (m - 1) / 2 with hk
  have hlt : ∀ i i', i < i' → i' < k → tt i < tt i' := by
    intro i i' hii hi'
    have hi1 : 2 * i + 2 < m := by omega
    have hi2 : 2 * i' + 2 < m := by omega
    obtain ⟨a1, a2, _, _⟩ := htt i hi1
    obtain ⟨b1, b2, _, _⟩ := htt i' hi2
    have : e ⟨2 * i + 2, hi1⟩ ≤ e ⟨2 * i', by omega⟩ :=
      e.le_iff_le.mpr (by simp [Fin.le_def]; omega)
    exact lt_of_lt_of_le a2 (this.trans b1.le) |>.trans_le' le_rfl |> fun h => by
      exact lt_of_lt_of_le a2 this |>.trans b1
  have hinj := Finset.card_le_card_of_injOn tt (s := Finset.range k)
    (t := Finset.univ.filter (fun t : Fin π.length => wrank π t < c))
    (by
      intro i hi
      have hi' : i < k := by simpa using hi
      have := (htt i (by omega)).2.2.2
      simp [this])
    (by
      intro i hi i' hi' he
      have h1 : i < k := by simpa using hi
      have h2 : i' < k := by simpa using hi'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · have := hlt i i' hl h2; rw [he] at this; exact lt_irrefl _ this
      · have := hlt i' i hl h1; rw [he] at this; exact lt_irrefl _ this)
  have h1 := card_rank_lt π c
  rw [Finset.card_range] at hinj
  have : m ≤ 2 * k + 2 := by omega
  have h3 : n * (2 * c) = 2 * c * n := by ring
  nlinarith

/-- `FL π c` bounds the length of any plan by `n·(4cn+2)`. -/
theorem length_le_of_FL {π : List (Action (Fin n))} {c : ℕ} (h : FL π c) :
    π.length ≤ n * (4 * c * n + 2) := by
  rw [length_eq_sum_wcnt]
  calc ∑ x : Fin n, M2Delta.wcnt π x ≤ ∑ _x : Fin n, (4 * c * n + 2) :=
        Finset.sum_le_sum (fun x _ => wcnt_le_of_FL h x)
    _ = n * (4 * c * n + 2) := by simp

/-- **First/last property on some shortest plan gives `PolyPlans`.** -/
theorem polyPlans_of_firstLast (c : ℕ)
    (hyp : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
      ∃ π, T.Solves π ∧ π.length = minLen T ∧ FL π c) : PolyPlans := by
  refine ⟨fun n => n * (4 * c * n + 2) + 2, ⟨4 * c + 3, 2, fun m => ?_⟩, fun n T hT => ?_⟩
  · show m * (4 * c * m + 2) + 2 ≤ (4 * c + 3) * (m + 1) ^ 2
    nlinarith [Nat.zero_le (c * m), Nat.zero_le m, Nat.zero_le c, Nat.zero_le (c * m * m)]
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    by_cases hn : 2 ≤ n
    · have key : ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
          minLen T ≤ n * (4 * c * n + 2) := by
        intro T' hNS hT'
        obtain ⟨π', _, hlen', hfl⟩ := hyp n hn T' hNS hT'
        rw [← hlen']
        exact length_le_of_FL hfl
      have hmin : minLen T ≤ n * (4 * c * n + 2) :=
        (M6SelfFree.classMax_selfFree hn (n * (4 * c * n + 2))).mpr key T hT
      show π.length ≤ n * (4 * c * n + 2) + 2
      omega
    · have hb := ClassMax.minLen_le_two_pow_sub_one T hT
      have hn1 : n ≤ 1 := by omega
      have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
      show π.length ≤ n * (4 * c * n + 2) + 2
      have : n * (4 * c * n + 2) + 2 ≥ 2 := by omega
      omega

end FirstLast

end Strips11
