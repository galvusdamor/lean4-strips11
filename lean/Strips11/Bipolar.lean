/-
  ONLY THE BIPOLAR VARIABLES COST PLAN LENGTH (swarm smw3zfbu4, member m4).

  A variable is UNIPOLAR when every action writing it writes the same value (`Bip.Unipolar`); the rest
  are BIPOLAR (the task can write them both ways, i.e. it has a negative-effect option on them).
  Machine-checked:

      minLen_succ_le_of_sets :  minLen T + 1 <= (|U| + 1) * 2^|B|      (U = the unipolar variables)
      so with u = #unipolar, k = n - u:   minLen T <= (u+1) * 2^k <= (n+1) * 2^k,
      k = 0  =>  minLen <= n  (this is `DetEffect`'s class),  and  2^k <= n  =>  minLen <= n(n+1).

  Proof: a shortest plan has distinct prefix states; a stretch writing only the `k` bipolar variables
  has at most `2^k` states, and a unipolar variable is written at most once (two consecutive writes of
  one variable alternate in value, `DetEffect.val_ne_of_block`); split at the first unipolar write and
  induct.

  So `minLen` is polynomial whenever `k = O(log n)`: **a counterexample to PolyPlans needs omega(log n)
  -- in a family, a constant fraction of -- variables writable BOTH ways.**  Sharp at `k = 0` (the chain
  task has `k = 0`, `minLen = n`).  The extremal instances all have `k = n-1` or `n` (`Path6` 5,
  `Record52` 7, engine `n`), so this cuts the problem down; it does not cover it.
-/
import Strips11.Bounds
import Strips11.Reloc
import Strips11.RelocNP
import Strips11.DetEffect
import Strips11.ChainFamily

namespace Strips11
namespace Bip

variable {n : ℕ}

/-! ### Stretches that write only inside a set `B` -/

/-- A variable that is never written keeps its value, along any prefix. -/
theorem run_take_apply_of_no_write {s : State (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hW : ∀ a ∈ π, a.eff.var ≠ v) (k : ℕ) : (run s (π.take k)) v = s v :=
  run_apply_of_no_write (fun a ha => hW a (List.mem_of_mem_take ha))

/-- **Stretch bound.**  A plan that writes only variables of `B`, and whose prefix states are
pairwise distinct, has at most `2 ^ |B|` prefix states, i.e. `|π| + 1 ≤ 2 ^ |B|`. -/
theorem stretch_bound {B : Finset (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hW : ∀ a ∈ π, a.eff.var ∈ B)
    (hinj : Function.Injective (fun k : Fin (π.length + 1) => run s (π.take (k : ℕ)))) :
    π.length + 1 ≤ 2 ^ B.card := by
  have hno : ∀ (v : Fin n), v ∉ B → ∀ k : ℕ, (run s (π.take k)) v = s v := by
    intro v hv k
    exact run_take_apply_of_no_write
      (fun (a : Action (Fin n)) (ha : a ∈ π) (hc : a.eff.var = v) => hv (by rw [← hc]; exact hW a ha)) k
  let g : Fin (π.length + 1) → (B → Bool) := fun k v => run s (π.take (k : ℕ)) v.1
  have hg : Function.Injective g := by
    intro k₁ k₂ heq
    refine hinj ?_
    funext v
    by_cases hv : v ∈ B
    · exact congrFun heq ⟨v, hv⟩
    · show run s (π.take ((k₁ : ℕ))) v = run s (π.take ((k₂ : ℕ))) v
      rw [hno v hv (k₁ : ℕ), hno v hv (k₂ : ℕ)]
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  exact hcard

/-! ### Two writes of one variable force two entries of the filter -/

/-- **Two occurrences.**  If two steps of a plan write the variable `v`, then the `v`-filter of
the plan has at least two entries.  (The two steps need not be different *actions*.) -/
theorem two_le_filter_of_block {π : List (Action (Fin n))} {v : Fin n}
    {π₁ σ π₂ : List (Action (Fin n))} {a b : Action (Fin n)}
    (hdec : π = π₁ ++ a :: σ ++ b :: π₂) (ha : a.eff.var = v) (hb : b.eff.var = v) :
    2 ≤ (π.filter (fun c => c.eff.var = v)).length := by
  have hpa : decide (a.eff.var = v) = true := by simp [ha]
  have hpb : decide (b.eff.var = v) = true := by simp [hb]
  rw [hdec, ← List.countP_eq_length_filter]
  rw [List.countP_append, List.countP_cons, List.countP_append, List.countP_cons, hpa, hpb]
  simp only [if_true]
  omega

/-! ### Counting the writes that land in a set `U` -/

/-- **The `U`-writes number at most `|U|`** when every variable of `U` is written at most once. -/
theorem filtered_le_card :
    ∀ (U : Finset (Fin n)) (π : List (Action (Fin n))),
      (∀ v ∈ U, (π.filter (fun a => a.eff.var = v)).length ≤ 1) →
      (π.filter (fun a => a.eff.var ∈ U)).length ≤ U.card := by
  intro U π
  revert U
  induction π with
  | nil => intro U _; simp
  | cons x t ih =>
    intro U h
    by_cases hx : x.eff.var ∈ U
    · -- the tail writes `x`'s variable nowhere
      have hnot : ∀ c ∈ t, c.eff.var ≠ x.eff.var := by
        intro c hc hcv
        obtain ⟨t₁, t₂, ht⟩ := List.append_of_mem hc
        have h2 := two_le_filter_of_block (π := x :: t) (v := x.eff.var) (π₁ := [])
          (σ := t₁) (π₂ := t₂) (a := x) (b := c) (by rw [ht]; rfl) rfl hcv
        have h1 := h x.eff.var hx
        omega
      have h' : ∀ v ∈ U.erase x.eff.var, (t.filter (fun a => a.eff.var = v)).length ≤ 1 := by
        intro v hv
        have hle := h v (Finset.mem_of_mem_erase hv)
        rw [List.filter_cons] at hle
        by_cases hp : decide (x.eff.var = v) = true
        · rw [if_pos hp] at hle
          simp only [List.length_cons] at hle
          omega
        · rw [if_neg hp] at hle
          exact hle
      have hcardpos : 0 < U.card := Finset.card_pos.mpr ⟨x.eff.var, hx⟩
      have hrec := ih (U.erase x.eff.var) h'
      rw [Finset.card_erase_of_mem hx] at hrec
      have hsplit : ((x :: t).filter (fun a => a.eff.var ∈ U)).length
          = (t.filter (fun a => a.eff.var ∈ U)).length + 1 := by
        rw [List.filter_cons, if_pos (by simpa using hx)]
        simp
      have hcongr : t.filter (fun a => a.eff.var ∈ U)
          = t.filter (fun a => a.eff.var ∈ U.erase x.eff.var) := by
        refine List.filter_congr ?_
        intro a ha
        by_cases hh : a.eff.var ∈ U
        · have hne : a.eff.var ≠ x.eff.var := hnot a ha
          simp [hh, Finset.mem_erase, hne]
        · simp [hh]
      rw [hsplit, hcongr]
      omega
    · have h' : ∀ v ∈ U, (t.filter (fun a => a.eff.var = v)).length ≤ 1 := by
        intro v hv
        have hle := h v hv
        have hne : x.eff.var ≠ v := fun hh => hx (hh ▸ hv)
        rw [List.filter_cons, if_neg (by simpa using hne)] at hle
        exact hle
      have hrec := ih U h'
      have hsplit : ((x :: t).filter (fun a => a.eff.var ∈ U)).length
          = (t.filter (fun a => a.eff.var ∈ U)).length := by
        rw [List.filter_cons, if_neg (by simpa using hx)]
      rw [hsplit]
      exact hrec

/-! ### Shortest plans never repeat a state -/

/-- The prefix-state map of a shortest plan is injective. -/
theorem distinct_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hπ : T.Solves π) (hlen : π.length = Witness.minLen T) :
    Function.Injective (fun k : Fin (π.length + 1) => run T.init (π.take (k : ℕ))) := by
  intro k₁ k₂ heq
  have h1 : (k₁ : ℕ) ≤ π.length := by have := k₁.2; omega
  have h2 : (k₂ : ℕ) ≤ π.length := by have := k₂.2; omega
  rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with h | h | h
  · obtain ⟨σ, hσ, hσlen⟩ := Bounds.exists_shorter_of_run_eq T hπ h h2 heq
    have := Witness.minLen_le hσ
    omega
  · exact Fin.ext h
  · obtain ⟨σ, hσ, hσlen⟩ := Bounds.exists_shorter_of_run_eq T hπ h h1 heq.symm
    have := Witness.minLen_le hσ
    omega

/-! ### The counting lemma -/

/-- The injectivity of the prefix-state map, in `ℕ`-indexed form. -/
theorem inj_nat_of_inj_fin {s : State (Fin n)} {π : List (Action (Fin n))}
    (hinj : Function.Injective (fun k : Fin (π.length + 1) => run s (π.take (k : ℕ)))) :
    ∀ (a b : ℕ), a ≤ π.length → b ≤ π.length →
      run s (π.take a) = run s (π.take b) → a = b := by
  intro a b ha hb h
  have h' : (fun k : Fin (π.length + 1) => run s (π.take (k : ℕ))) ⟨a, by omega⟩
      = (fun k : Fin (π.length + 1) => run s (π.take (k : ℕ))) ⟨b, by omega⟩ := h
  have hfin := hinj h'
  simpa using congrArg (fun k : Fin (π.length + 1) => (k : ℕ)) hfin

/-- **Counting lemma.**  Let `U`, `B` be sets of variables, and let `π` be a plan whose every step
writes into `U ∪ B`, with pairwise distinct prefix states.  If `π` has at most `j` steps writing
into `U`, then `|π| + 1 ≤ (j + 1) * 2 ^ |B|`.

The proof splits at the first `U`-write: the prefix writes only `B` (`stretch_bound`), and the
suffix has one `U`-write fewer (induction on `j`). -/
theorem count_aux (U B : Finset (Fin n)) :
    ∀ (j : ℕ) (s : State (Fin n)) (π : List (Action (Fin n))),
      (∀ a ∈ π, a.eff.var ∈ U ∪ B) →
      (π.filter (fun a => a.eff.var ∈ U)).length ≤ j →
      Function.Injective (fun k : Fin (π.length + 1) => run s (π.take (k : ℕ))) →
      π.length + 1 ≤ (j + 1) * 2 ^ B.card := by
  intro j
  induction j with
  | zero =>
    intro s π h0 hj hinj
    have hempty : π.filter (fun a => a.eff.var ∈ U) = [] := by
      rw [← List.length_eq_zero_iff]; omega
    have hnot : ∀ a ∈ π, a.eff.var ∉ U := by
      intro a ha
      have hh := (List.filter_eq_nil_iff.mp hempty) a ha
      simpa using hh
    have hWB : ∀ a ∈ π, a.eff.var ∈ B := by
      intro a ha
      rcases Finset.mem_union.mp (h0 a ha) with h | h
      · exact absurd h (hnot a ha)
      · exact h
    have hbound := stretch_bound hWB hinj
    calc π.length + 1 ≤ 2 ^ B.card := hbound
      _ = (0 + 1) * 2 ^ B.card := by ring
  | succ j ih =>
    intro s π h0 hj hinj
    by_cases hempty : π.filter (fun a => a.eff.var ∈ U) = []
    · have hnot : ∀ a ∈ π, a.eff.var ∉ U := by
        intro a ha
        have hh := (List.filter_eq_nil_iff.mp hempty) a ha
        simpa using hh
      have hWB : ∀ a ∈ π, a.eff.var ∈ B := by
        intro a ha
        rcases Finset.mem_union.mp (h0 a ha) with h | h
        · exact absurd h (hnot a ha)
        · exact h
      have hbound := stretch_bound hWB hinj
      have hA : 0 < 2 ^ B.card := Nat.two_pow_pos B.card
      nlinarith [hbound, hA]
    · -- split at the first `U`-write
      obtain ⟨c, rest, hf⟩ : ∃ c rest, π.filter (fun a => a.eff.var ∈ U) = c :: rest := by
        cases hfl : π.filter (fun a => a.eff.var ∈ U) with
        | nil => exact absurd hfl hempty
        | cons c rest => exact ⟨c, rest, rfl⟩
      obtain ⟨π₁, π₂, hπ, hf1, hf2⟩ :=
        filter_eq_append_cons (π := π) (p := (fun a => a.eff.var ∈ U)) (L₁ := []) (b := c)
          (L₂ := rest) (by simp [hf])
      have hlen_le : π₁.length ≤ π.length := by rw [hπ]; simp
      have hlπ : π.length = π₁.length + (π₂.length + 1) := by rw [hπ]; simp
      have hcU : c.eff.var ∈ U := by
        have hmem : c ∈ π.filter (fun a => a.eff.var ∈ U) := by rw [hf]; simp
        simpa using (List.mem_filter.mp hmem).2
      have hclean : ∀ a ∈ π₁, a.eff.var ∉ U := by
        intro a ha
        have hh := (List.filter_eq_nil_iff.mp hf1) a ha
        simpa using hh
      -- the prefix writes only `B`
      have hWB : ∀ a ∈ π₁, a.eff.var ∈ B := by
        intro a ha
        rcases Finset.mem_union.mp (h0 a (by rw [hπ]; exact List.mem_append_left _ ha)) with h | h
        · exact absurd h (hclean a ha)
        · exact h
      -- prefix states are distinct
      have htake : ∀ k : ℕ, k ≤ π₁.length → π.take k = π₁.take k := by
        intro k hk
        rw [hπ, List.take_append, show k - π₁.length = 0 by omega]
        exact List.append_nil _
      have hinj₁ : Function.Injective
          (fun k : Fin (π₁.length + 1) => run s (π₁.take (k : ℕ))) := by
        intro k₁ k₂ heq
        have heq' : run s (π.take (k₁ : ℕ)) = run s (π.take (k₂ : ℕ)) := by
          rw [htake (k₁ : ℕ) (by have := k₁.2; omega),
            htake (k₂ : ℕ) (by have := k₂.2; omega)]
          exact heq
        have hfin := inj_nat_of_inj_fin hinj (k₁ : ℕ) (k₂ : ℕ)
          (by have := k₁.2; omega) (by have := k₂.2; omega) heq'
        exact Fin.ext hfin
      have h1 := stretch_bound hWB hinj₁
      -- the suffix has one `U`-write fewer
      have hcnt : (π₂.filter (fun a => a.eff.var ∈ U)).length ≤ j := by
        have hlen2 : (π.filter (fun a => a.eff.var ∈ U)).length
            = (π₂.filter (fun a => a.eff.var ∈ U)).length + 1 := by
          rw [hπ, List.filter_append, hf1, List.filter_cons]
          rw [if_pos (by simpa using hcU)]
          simp
        omega
      -- the suffix states are distinct, shifted
      have hshift : ∀ k : ℕ, k ≤ π₂.length →
          run (run s (π₁ ++ [c])) (π₂.take k) = run s (π.take (π₁.length + 1 + k)) := by
        intro k hk
        have htakeid : π.take (π₁.length + 1 + k) = π₁ ++ c :: π₂.take k := by
          rw [hπ, List.take_append, List.take_of_length_le (l := π₁) (by omega)]
          rw [show π₁.length + 1 + k - π₁.length = k + 1 by omega, List.take_succ_cons]
        rw [htakeid, run_append, run_append]
        rfl
      have hinj₂ : Function.Injective
          (fun k : Fin (π₂.length + 1) => run (run s (π₁ ++ [c])) (π₂.take (k : ℕ))) := by
        intro k₁ k₂ heq
        have heq' : run s (π.take (π₁.length + 1 + (k₁ : ℕ)))
            = run s (π.take (π₁.length + 1 + (k₂ : ℕ))) := by
          rw [← hshift (k₁ : ℕ) (by have := k₁.2; omega),
            ← hshift (k₂ : ℕ) (by have := k₂.2; omega)]
          exact heq
        have hfin := inj_nat_of_inj_fin hinj (π₁.length + 1 + (k₁ : ℕ))
          (π₁.length + 1 + (k₂ : ℕ)) (by have := k₁.2; omega) (by have := k₂.2; omega) heq'
        exact Fin.ext (by omega)
      have h2 := ih (run s (π₁ ++ [c])) π₂
        (fun a ha => h0 a (by rw [hπ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
        hcnt hinj₂
      -- assemble
      set A := 2 ^ B.card with hA
      have hlen : π.length = π₁.length + (π₂.length + 1) := by
        rw [hπ]; simp
      have hgoal : (j + 1 + 1) * A = (j + 1) * A + A := by ring
      omega

/-! ### Unipolar and bipolar variables -/

/-- A variable is *unipolar* in a task when every action that writes it writes the same value. -/
def Unipolar (T : Task (Fin n)) (v : Fin n) : Prop :=
  ∀ a ∈ T.acts, ∀ b ∈ T.acts, a.eff.var = v → b.eff.var = v → a.eff.val = b.eff.val

/-- A unipolar variable is written at most once by a shortest plan. -/
theorem writes_le_one_of_unipolar {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (hunip : Unipolar T v) (hval : T.Valid T.init π) (hnoop : NoOpFree T.init π) :
    (π.filter (fun a => a.eff.var = v)).length ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨L₁, a, b, L₂, hf⟩ := DetEffect.exists_two_cons (α := Action (Fin n))
    (l := π.filter (fun a => a.eff.var = v)) (by omega)
  obtain ⟨π₁, ρ, hπ, _h1f, h2f⟩ := filter_eq_append_cons (p := fun a => a.eff.var = v) hf
  obtain ⟨σ, π₂, hρ, h3f, _h4f⟩ :=
    filter_eq_append_cons (p := fun a => a.eff.var = v) (L₁ := []) h2f
  have hσnil := List.filter_eq_nil_iff.mp h3f
  have hσW : ∀ c ∈ σ, c.eff.var ≠ v := by
    intro c hc hcv
    exact hσnil c hc (by simpa using hcv)
  have hdec : π = (π₁ ++ a :: σ) ++ b :: π₂ := by
    rw [hπ, hρ]
    exact (List.append_assoc π₁ (a :: σ) (b :: π₂)).symm
  have haπ : a ∈ π := by rw [hπ]; simp
  have hbπ : b ∈ π := by rw [hπ, hρ]; simp
  have haW : a.eff.var = v := by
    have h1 : a ∈ π.filter (fun a => a.eff.var = v) := by rw [hf]; simp
    simpa using (List.mem_filter.mp h1).2
  have hbW : b.eff.var = v := by
    have h1 : b ∈ π.filter (fun a => a.eff.var = v) := by rw [hf]; simp
    simpa using (List.mem_filter.mp h1).2
  have hσW' : ∀ c ∈ σ, c.eff.var ≠ b.eff.var := by
    intro c hc hcb
    rw [hbW] at hcb
    exact hσW c hc hcb
  have hne := DetEffect.val_ne_of_block hnoop hdec (by rw [haW, hbW]) hσW'
  exact hne (hunip a (Witness.valid_imp_mem_acts hval a haπ) b
    (Witness.valid_imp_mem_acts hval b hbπ) haW hbW)

/-- **Only the bipolar variables cost plan length** (set form).  If every variable is in `U ∪ B` and
every variable of `U` is unipolar, then a shortest plan has length `+ 1 ≤ (|U| + 1) * 2 ^ |B|`. -/
theorem minLen_succ_le_of_sets (T : Task (Fin n)) (hT : T.Solvable)
    {U B : Finset (Fin n)} (hcov : ∀ v, v ∈ U ∪ B) (hU : ∀ v ∈ U, Unipolar T v) :
    Witness.minLen T + 1 ≤ (U.card + 1) * 2 ^ B.card := by
  obtain ⟨π, hπ, hlen⟩ := Witness.minLen_spec hT
  have hinj := distinct_of_shortest hπ hlen
  have hnoop := DetEffect.noOpFree_of_shortest hπ hlen
  have h0 : ∀ a ∈ π, a.eff.var ∈ U ∪ B := fun a _ => hcov a.eff.var
  have h1 : ∀ v ∈ U, (π.filter (fun a => a.eff.var = v)).length ≤ 1 :=
    fun v hv => writes_le_one_of_unipolar (hU v hv) hπ.1 hnoop
  have hj : (π.filter (fun a => a.eff.var ∈ U)).length ≤ U.card := filtered_le_card U π h1
  have hb := count_aux U B U.card T.init π h0 hj hinj
  rw [← hlen]
  exact hb

/-! ### The two canonical sets -/

/-- The unipolar variables of the task. -/
noncomputable def unipolarSet (T : Task (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun v => Unipolar T v)

/-- The bipolar variables: those the task can write both ways. -/
noncomputable def bipolarSet (T : Task (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun v => ¬ Unipolar T v)

theorem mem_unipolarSet_iff {T : Task (Fin n)} {v : Fin n} :
    v ∈ unipolarSet T ↔ Unipolar T v := by
  classical simp [unipolarSet]

theorem mem_bipolarSet_iff {T : Task (Fin n)} {v : Fin n} :
    v ∈ bipolarSet T ↔ ¬ Unipolar T v := by
  classical simp [bipolarSet]

theorem mem_unipolar_union (T : Task (Fin n)) (v : Fin n) :
    v ∈ unipolarSet T ∪ bipolarSet T := by
  rw [Finset.mem_union]
  by_cases h : Unipolar T v
  · exact Or.inl ((mem_unipolarSet_iff).2 h)
  · exact Or.inr ((mem_bipolarSet_iff).2 h)

theorem card_unipolar_add_bipolar (T : Task (Fin n)) :
    (unipolarSet T).card + (bipolarSet T).card = n := by
  classical
  have hdisj : Disjoint (unipolarSet T) (bipolarSet T) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact ((mem_bipolarSet_iff).1 hv') ((mem_unipolarSet_iff).1 hv)
  have hunion : unipolarSet T ∪ bipolarSet T = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr (fun v => ?_)
    exact mem_unipolar_union T v
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion] at this
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- **Main theorem: only the bipolar variables cost plan length.**

For every solvable `n`-variable STRIPS-1-1 task `T`,

    minLen T + 1 ≤ (u + 1) * 2 ^ k,

where `u` is the number of variables every action writes only one way and `k = n - u` is the number
of variables the task can write BOTH ways. -/
theorem minLen_succ_le (T : Task (Fin n)) (hT : T.Solvable) :
    Witness.minLen T + 1 ≤ ((unipolarSet T).card + 1) * 2 ^ (bipolarSet T).card :=
  minLen_succ_le_of_sets T hT (fun v => mem_unipolar_union T v)
    (fun v hv => (mem_unipolarSet_iff).1 hv)

/-- `minLen T ≤ (n + 1) * 2 ^ k` with `k` the number of bipolar variables. -/
theorem minLen_le_pow_bipolar (T : Task (Fin n)) (hT : T.Solvable) :
    Witness.minLen T ≤ (n + 1) * 2 ^ (bipolarSet T).card := by
  have hmain := minLen_succ_le T hT
  have hcard := card_unipolar_add_bipolar T
  have hle : (unipolarSet T).card ≤ n := by omega
  have hmono : ((unipolarSet T).card + 1) * 2 ^ (bipolarSet T).card
      ≤ (n + 1) * 2 ^ (bipolarSet T).card :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The `k = 0` case**: a task with no bipolar variable has a plan of length at most `n`. -/
theorem minLen_le_of_no_bipolar (T : Task (Fin n)) (hT : T.Solvable)
    (h : bipolarSet T = ∅) : Witness.minLen T ≤ n := by
  have hmain := minLen_succ_le T hT
  rw [h] at hmain
  simp only [Finset.card_empty, pow_zero, mul_one] at hmain
  have hcard := card_unipolar_add_bipolar T
  rw [h] at hcard
  simp only [Finset.card_empty] at hcard
  omega

/-- **Few bipolar variables give a quadratic plan**: if `2 ^ k ≤ n` then `minLen T ≤ n * (n + 1)`. -/
theorem minLen_le_quadratic_of_few_bipolar (T : Task (Fin n)) (hT : T.Solvable)
    (h : 2 ^ (bipolarSet T).card ≤ n) : Witness.minLen T ≤ n * (n + 1) := by
  have hmain := minLen_le_pow_bipolar T hT
  calc Witness.minLen T ≤ (n + 1) * 2 ^ (bipolarSet T).card := hmain
    _ ≤ (n + 1) * n := Nat.mul_le_mul_left _ h
    _ = n * (n + 1) := by ring


/-! ### Sharpness at `k = 0` -/

/-- Every variable of the chain task is unipolar (all its effects write `false`). -/
theorem chainTask_unipolar (m : ℕ) (v : Fin (m + 1)) : Unipolar (Witness.chainTask m) v := by
  intro a ha b hb _ _
  simp only [Witness.chainTask, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  simp [Witness.chainAct]

theorem bipolarSet_chainTask (m : ℕ) : bipolarSet (Witness.chainTask m) = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  rw [mem_bipolarSet_iff]
  exact fun hv => hv (chainTask_unipolar m v)

/-- **The bound is attained at `k = 0`**: the chain task on `n = m+1` variables has
`bipolarSet = ∅` and `minLen = n`, so `minLen ≤ u` (`u = n`) is exact there. -/
theorem bound_sharp_at_zero (m : ℕ) :
    bipolarSet (Witness.chainTask m) = ∅ ∧ Witness.minLen (Witness.chainTask m) = m + 1 :=
  ⟨bipolarSet_chainTask m, Witness.chainTask_minLen m⟩

/-! ### Audit -/


#print axioms Bip.minLen_succ_le
#print axioms Bip.minLen_le_pow_bipolar
#print axioms Bip.minLen_le_of_no_bipolar
#print axioms Bip.minLen_le_quadratic_of_few_bipolar
#print axioms Bip.count_aux
#print axioms Bip.stretch_bound
#print axioms Bip.filtered_le_card
#print axioms Bip.two_le_filter_of_block
#print axioms Bip.writes_le_one_of_unipolar
#print axioms Bip.distinct_of_shortest
#print axioms Bip.minLen_succ_le_of_sets
#print axioms Bip.bound_sharp_at_zero

end Bip
end Strips11
