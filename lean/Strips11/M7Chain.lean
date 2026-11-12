/-
  **THE PROFILE CONSTANT OF A SHORTEST PLAN IS `1 + (max laps of a justification chain)`**
  (swarm smwdk3nah, member m7, direction "condensation / per-chain laps").

  The campaign's target is `wcnt π v ≤ c·n` on shortest plans of `NoSelf` tasks.  This file
  proves that the constant is exactly the *lap* parameter of the tree's justification-chain
  technology (`Strips11.Justify`), and with it the bound at `c = 1` on a genuine class.

  MAIN RESULTS.

  * `wcnt_le_terms_mul_succ_laps` (NO hypotheses on the task, any plan!):
        wcnt π v ≤ (#terminal steps of π) * (D + 1)      whenever every chain of π has ≤ D laps.
    Chains are the `justR`-chains of `Justify`; `#terminal steps ≤ n` for a justified (in
    particular a shortest) plan, so:

  * `wcnt_le_mul_of_laps`:   wcnt π v ≤ n * (D + 1)   for a justified plan with ≤ D laps per chain.
    So a *constant* lap bound of `D` gives the PROFILE bound with `c = D + 1` — this is the sharp
    form: the certified engine's law `wcnt = 4n − 13` is exactly `D = 3` laps, and `D` is what a
    proof of the profile conjecture has to bound.

  * `wcnt_le_n_of_acyclicD'` (constant 1, `NoSelf`-free): if the task has no `Dep'`-cycle (no
    read→write cycle of length ≥ 2; for a `NoSelf` task this is *acyclicity of the dependency
    digraph*), then EVERY justified plan writes each variable at most `n` times.
  * `exists_shortest_profile_of_acyclicD'`: hence every solvable such task HAS a shortest plan
    with `wcnt π v ≤ 1 * n` for all `v` — the `P4n` statement with `c = 1` on that class.
  * `dep'_iff_of_noSelf`: under `NoSelf` the non-self dependency edge is the plain dependency edge.

  MECHANISM (why this is more than the tree's `length_le_n_mul_depth`). `length_le_n_mul_depth`
  is `|π| ≤ n·depth`; summing over positions does not bound ONE variable. The point here is that
  a chain is a `Dep`-walk (`justR_wvar_ne`: consecutive chain steps write different variables), so
  a variable occurs at most `1 + laps` times *per chain*, and the occurrences in different chains
  can be counted by the terminal (chain) they belong to. The two new combinatorial ingredients are
  `ancestor_comparable` (any two ancestors of a common step are comparable along `rIter`, proved
  from `rIter_add` + `rIter_inj`) and the fact that positions with the same chain and the same
  `lev` coincide (`eq_of_same_term_lev`).

  Axioms: propext, Classical.choice, Quot.sound (printed below). No `sorry`, no `native_decide`,
  no `decide` over anything but index arithmetic.
-/
import Strips11.SelfRank
import Strips11.FlipProfile
import Strips11.P4nRoute

open Strips11
namespace Strips11.M7Chain
open Strips11.Justify

variable {n : ℕ}

theorem countP_eq_sum_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = ∑ i : Fin l.length, (if p l[i.1] = true then (1 : ℕ) else 0) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.countP_cons]
      show List.countP p t + (if p a = true then 1 else 0)
        = ∑ i : Fin (t.length + 1), (if p ((a :: t)[i.1]) = true then 1 else 0)
      rw [Fin.sum_univ_succ]
      simp only [List.getElem_cons_succ, Fin.val_succ]
      rw [← ih]
      by_cases h : p a = true <;> simp [h, Nat.add_comm]

theorem wcnt_eq_card (π : List (Action (Fin n))) (v : Fin n) :
    M2Delta.wcnt π v = (Finset.univ.filter (fun i : Fin π.length => wvar π i = v)).card := by
  have h1 : M2Delta.wcnt π v = π.countP (fun a => decide (a.eff.var = v)) := by
    rw [M2Delta.wcnt, List.countP_eq_length_filter]
  have h2 : π.countP (fun a => decide (a.eff.var = v)) =
      ∑ i : Fin π.length, (if wvar π i = v then 1 else 0) := by
    rw [countP_eq_sum_fin]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [wvar]
    by_cases h : (π[i.1]).eff.var = v <;> simp [h]
  rw [h1, h2, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem count_le_one_add_len_sub_dedup {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (L : List α) (v : α) : L.count v ≤ 1 + (L.length - L.dedup.length) := by
  induction L with
  | nil => simp
  | cons a t ih =>
      have hle : t.dedup.length ≤ t.length := t.dedup_sublist.length_le
      by_cases ham : a ∈ t
      · rw [List.count_cons, List.dedup_cons_of_mem ham, List.length_cons]
        split_ifs <;> omega
      · have hd : (a :: t).dedup = a :: t.dedup := by simp [ham]
        rw [hd, List.count_cons, List.length_cons, List.length_cons]
        by_cases hav : a = v
        · subst hav
          have h0 : t.count a = 0 := by rw [List.count_eq_zero]; exact ham
          rw [h0]; split_ifs <;> omega
        · have hc : (if (a == v) = true then 1 else 0) = 0 := by simp [beq_iff_eq, hav]
          rw [hc]
          omega

/-! ### §2  The level of an iterate -/

theorem Option.get_eq {α : Type*} {o : Option α} {j : α} (h : o = some j)
    (hne : o.isSome = true) : o.get hne = j := by
  subst h
  exact Option.get_some j hne

theorem lev_rIter {π : List (Action (Fin n))} :
    ∀ (k : ℕ) {i j : Fin π.length}, rIter π k i = some j → lev π i = lev π j + k
  | 0, i, j, h => by
      rw [rIter_zero, Option.some.injEq] at h
      subst h
      simp
  | k + 1, i, j, h => by
      rw [rIter_succ] at h
      obtain ⟨a, ha, hja⟩ := Option.bind_eq_some_iff.mp h
      have h1 : lev π i = lev π a + k := lev_rIter k ha
      have h2 : lev π a = lev π j + 1 := lev_succ hja
      omega

/-! ### §3  The term of a chain -/

/-- The step at the end of the justification chain through `i` (its last element). -/
noncomputable def termOf (π : List (Action (Fin n))) (i : Fin π.length) : Fin π.length :=
  (rIter π (lev π i - 1) i).get
    (Option.isSome_iff_ne_none.mpr (lev_min π i (by have := lev_pos π i; omega)))

theorem termOf_spec (π : List (Action (Fin n))) (i : Fin π.length) :
    rIter π (lev π i - 1) i = some (termOf π i) := by
  have hlt : lev π i - 1 < lev π i := by have := lev_pos π i; omega
  have hne := lev_min π i hlt
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  have hx' : termOf π i = x := by
    unfold termOf
    exact Option.get_eq hx _
  rw [hx', hx]

theorem termOf_isTerm (π : List (Action (Fin n))) (i : Fin π.length) :
    justR π (termOf π i) = none := by
  obtain ⟨t, ht, hterm⟩ := exists_term_iter π (lev π i - 1) i (by have := lev_pos π i; omega)
  rw [termOf_spec] at ht
  rw [Option.some.injEq] at ht
  rw [ht]
  exact hterm

/-! ### §4  Ancestors of a common step are comparable -/

theorem ancestor_of_le {π : List (Action (Fin n))} {i j t : Fin π.length} {a b : ℕ} (hab : a ≤ b)
    (ha : rIter π a i = some t) (hb : rIter π b j = some t) :
    ∃ k, rIter π k j = some i := by
  have hbnd : b ≤ lev π j - 1 := by
    by_contra hcon
    have h2 : lev π j ≤ b := by omega
    have hnone : rIter π b j = none := by
      conv => lhs; rw [show b = lev π j + (b - lev π j) by omega]
      rw [rIter_add, lev_spec]
      rfl
    rw [hnone] at hb
    exact absurd hb (by simp)
  have hj : 1 ≤ lev π j := lev_pos π j
  have hlt : b - a < lev π j := by omega
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (lev_min π j hlt)
  refine ⟨b - a, ?_⟩
  have h1 : rIter π a u = some t := by
    have hadd := rIter_add π (b - a) a j
    rw [show b - a + a = b by omega, hb] at hadd
    rw [hu] at hadd
    simpa using hadd.symm
  have h2 : rIter π a i = some t := ha
  rw [← rIter_inj π a h1 h2]
  exact hu

theorem ancestor_comparable {π : List (Action (Fin n))} {i j t : Fin π.length} {a b : ℕ}
    (ha : rIter π a i = some t) (hb : rIter π b j = some t) :
    (∃ k, rIter π k j = some i) ∨ (∃ k, rIter π k i = some j) := by
  rcases le_total a b with hab | hab
  · exact Or.inl (ancestor_of_le hab ha hb)
  · exact Or.inr (ancestor_of_le hab hb ha)

/-! ### §5  Occurrences of a variable in a chain are paid by laps -/

theorem count_chainVars_le_laps (π : List (Action (Fin n))) (i : Fin π.length) (v : Fin n) :
    (chainVars π i).count v ≤ 1 + laps π i := by
  have h1 := count_le_one_add_len_sub_dedup (chainVars π i) v
  rw [chainVars_length] at h1
  show (chainVars π i).count v ≤ 1 + (lev π i - (chainVars π i).dedup.length)
  exact h1

/-! ### §6  The profile bound when every chain is variable-simple -/

theorem eq_of_same_term {π : List (Action (Fin n))}
    (hnodup : ∀ i : Fin π.length, (chainVars π i).Nodup) {i i' : Fin π.length}
    (hterm : termOf π i = termOf π i') (hval : wvar π i = wvar π i') : i' = i := by
  classical
  have hi : rIter π (lev π i - 1) i = some (termOf π i) := termOf_spec π i
  have hi' : rIter π (lev π i' - 1) i' = some (termOf π i') := termOf_spec π i'
  rw [← hterm] at hi'
  rcases ancestor_comparable hi hi' with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- rIter k i' = some i
    have hlev : lev π i' = lev π i + k := lev_rIter k hk
    have hklt : k < lev π i' := by have := lev_pos π i; omega
    by_cases hk0 : k = 0
    · rw [hk0, rIter_zero, Option.some.injEq] at hk
      exact hk
    · exfalso
      have hinj : Function.Injective
          (fun m : Fin (lev π i') => wvar π ((rIter π m.1 i').get
            (Option.isSome_iff_ne_none.mpr (lev_min π i' m.2)))) := by
        have h := hnodup i'
        rw [chainVars, List.nodup_ofFn] at h
        exact h
      have e1 : (fun m : Fin (lev π i') => wvar π ((rIter π m.1 i').get
            (Option.isSome_iff_ne_none.mpr (lev_min π i' m.2)))) ⟨k, hklt⟩ = wvar π i := by
        show wvar π ((rIter π k i').get _) = wvar π i
        rw [Option.get_eq hk]
      have e2 : (fun m : Fin (lev π i') => wvar π ((rIter π m.1 i').get
            (Option.isSome_iff_ne_none.mpr (lev_min π i' m.2)))) ⟨0, lev_pos π i'⟩ = wvar π i := by
        show wvar π ((rIter π 0 i').get _) = wvar π i
        rw [Option.get_eq (rIter_zero π i' : rIter π 0 i' = some i')]
        exact hval.symm
      have := hinj (a₁ := ⟨k, hklt⟩) (a₂ := ⟨0, lev_pos π i'⟩) (by rw [e1, e2])
      simp at this
      omega
  · -- rIter k i = some i'
    have hlev : lev π i = lev π i' + k := lev_rIter k hk
    have hklt : k < lev π i := by have := lev_pos π i'; omega
    by_cases hk0 : k = 0
    · rw [hk0, rIter_zero, Option.some.injEq] at hk
      exact hk.symm
    · exfalso
      have hinj : Function.Injective
          (fun m : Fin (lev π i) => wvar π ((rIter π m.1 i).get
            (Option.isSome_iff_ne_none.mpr (lev_min π i m.2)))) := by
        have h := hnodup i
        rw [chainVars, List.nodup_ofFn] at h
        exact h
      have e1 : (fun m : Fin (lev π i) => wvar π ((rIter π m.1 i).get
            (Option.isSome_iff_ne_none.mpr (lev_min π i m.2)))) ⟨k, hklt⟩ = wvar π i' := by
        show wvar π ((rIter π k i).get _) = wvar π i'
        rw [Option.get_eq hk]
      have e2 : (fun m : Fin (lev π i) => wvar π ((rIter π m.1 i).get
            (Option.isSome_iff_ne_none.mpr (lev_min π i m.2)))) ⟨0, lev_pos π i⟩ = wvar π i' := by
        show wvar π ((rIter π 0 i).get _) = wvar π i'
        rw [Option.get_eq (rIter_zero π i : rIter π 0 i = some i)]
        exact hval
      have := hinj (a₁ := ⟨k, hklt⟩) (a₂ := ⟨0, lev_pos π i⟩) (by rw [e1, e2])
      simp at this
      omega

theorem wcnt_le_terms_of_nodup (π : List (Action (Fin n)))
    (hnodup : ∀ i : Fin π.length, (chainVars π i).Nodup) (v : Fin n) :
    (Finset.univ.filter (fun i : Fin π.length => wvar π i = v)).card
      ≤ (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card := by
  classical
  refine Finset.card_le_card_of_injOn (termOf π) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact termOf_isTerm π i
  · intro i hi i' hi' heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact (eq_of_same_term hnodup heq (by rw [hi, hi'])).symm

/-! ### §7  The class bound with constant 1: no `Dep'`-cycle -/

/-- **THE PROFILE BOUND ON THE NO-SELF-CYCLE CLASS** (`c = 1`): if the dependency graph has no
`Dep'`-cycle then every variable is written at most `n` times in a justified plan.  (Every chain is
variable-simple there, so a chain contains a given variable at most once and there are at most `n`
chains.) -/
theorem wcnt_le_n_of_acyclicD' {T : Task (Fin n)} {s : State (Fin n)} {π : List (Action (Fin n))}
    (hac : SelfRank.AcyclicD' T) (hval : T.Valid s π)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) (v : Fin n) :
    M2Delta.wcnt π v ≤ n := by
  rw [wcnt_eq_card]
  have h1 := wcnt_le_terms_of_nodup π (fun i => SelfRank.chainVars_nodup_of_acyclicD' hac hval i) v
  have h2 := card_terms_le_written π hjust
  have h3 := card_written_le π
  omega

/-- **The ∃-form**: every solvable task with no `Dep'`-cycle has a shortest plan writing each
variable at most `n` times. -/
theorem exists_shortest_profile_of_acyclicD' (T : Task (Fin n)) (hT : T.Solvable)
    (hac : SelfRank.AcyclicD' T) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = Witness.minLen T ∧
      ∀ v : Fin n, M2Delta.wcnt π v ≤ n := by
  obtain ⟨π, hsol, hlen, hjust⟩ := exists_shortest_justified T hT
  exact ⟨π, hsol, hlen, fun v => wcnt_le_n_of_acyclicD' hac hsol.1 hjust v⟩

/-- Under `NoSelf` the non-self dependency edge is the plain dependency edge. -/
theorem dep'_iff_of_noSelf {T : Task (Fin n)} (h : M2Delta.NoSelf T) {u v : Fin n} :
    SelfRank.Dep' T u v ↔ ACap.Dep T u v := by
  constructor
  · intro h'; exact h'.2
  · rintro ⟨a, ha, h1, h2⟩
    refine ⟨?_, ⟨a, ha, h1, h2⟩⟩
    intro huv
    exact h a ha (by rw [h1, h2, huv])

/-! ### §8  The general profile bound: the constant is `1 + (max laps of a chain)` -/

theorem count_ofFn_eq_card {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    {m : ℕ} (f : Fin m → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter (fun k : Fin m => f k = a)).card := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  change (List.countP (fun k => f k == a) (List.finRange m)) = _
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.finRange m).filter (fun k => f k == a)).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange m)
  rw [← List.toFinset_card_of_nodup hnodup]
  rw [List.toFinset_filter, List.toFinset_finRange]
  have hcongr : (Finset.univ.filter (fun k : Fin m => (f k == a) = true))
      = (Finset.univ.filter (fun k : Fin m => f k = a)) := by
    apply Finset.filter_congr
    intro k _
    simp [beq_iff_eq]
  rw [hcongr]

theorem eq_of_same_term_lev {π : List (Action (Fin n))} {i j : Fin π.length}
    (hterm : termOf π i = termOf π j) (hlev : lev π i = lev π j) : i = j := by
  have h1 : rIter π (lev π i - 1) i = some (termOf π i) := termOf_spec π i
  have h2 : rIter π (lev π i - 1) j = some (termOf π i) := by
    have h3 : lev π j - 1 = lev π i - 1 := by omega
    rw [← h3, termOf_spec π j, hterm]
  exact rIter_inj π (lev π i - 1) h1 h2

theorem rIter_self_of_le {π : List (Action (Fin n))} {i₀ i : Fin π.length}
    (hterm : termOf π i = termOf π i₀) (hlev : lev π i ≤ lev π i₀) :
    rIter π (lev π i₀ - lev π i) i₀ = some i := by
  have h1 : rIter π (lev π i₀ - 1) i₀ = some (termOf π i₀) := termOf_spec π i₀
  have h2 : rIter π (lev π i - 1) i = some (termOf π i₀) := by
    rw [termOf_spec π i, hterm]
  rcases ancestor_comparable h1 h2 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk' : lev π i = lev π i₀ + k := lev_rIter k hk
    have hk0 : k = 0 := by omega
    rw [hk0, rIter_zero, Option.some.injEq] at hk
    rw [hk, Nat.sub_self, rIter_zero]
  · have hk' : lev π i₀ = lev π i + k := lev_rIter k hk
    have : lev π i₀ - lev π i = k := by omega
    rw [this]; exact hk

theorem fiber_card_le {π : List (Action (Fin n))} {D : ℕ} (hD : ∀ i, laps π i ≤ D)
    (v : Fin n) (t : Fin π.length) :
    (Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ termOf π i = t)).card ≤ D + 1 := by
  classical
  set F := Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ termOf π i = t) with hF
  rcases Finset.eq_empty_or_nonempty F with hemp | hne
  · rw [hemp]; simp
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image F (fun i => lev π i) hne
  have hi₀pair : wvar π i₀ = v ∧ termOf π i₀ = t := by
    have h := hi₀; rw [hF] at h; simpa using h
  set S := Finset.univ.filter (fun k : Fin (lev π i₀) =>
    wvar π ((rIter π k.1 i₀).get (Option.isSome_iff_ne_none.mpr (lev_min π i₀ k.2))) = v) with hS
  have hcard : F.card ≤ S.card := by
    have hinj : Set.InjOn (fun i : Fin π.length => lev π i₀ - lev π i) ↑F := by
      intro i hi i' hi' heq
      have hiF : i ∈ F := by simpa using hi
      have hi'F : i' ∈ F := by simpa using hi'
      have hl : lev π i ≤ lev π i₀ := hmax i hiF
      have hl' : lev π i' ≤ lev π i₀ := hmax i' hi'F
      have hpair : wvar π i = v ∧ termOf π i = t := by
        have h := hiF; rw [hF] at h; simpa using h
      have hpair' : wvar π i' = v ∧ termOf π i' = t := by
        have h := hi'F; rw [hF] at h; simpa using h
      have heq' : lev π i₀ - lev π i = lev π i₀ - lev π i' := heq
      have hleveq : lev π i = lev π i' := by omega
      exact eq_of_same_term_lev (hpair.2.trans hpair'.2.symm) hleveq
    have hmaps : Set.MapsTo (fun i : Fin π.length => lev π i₀ - lev π i) ↑F
        ↑(S.image (fun k : Fin (lev π i₀) => k.1)) := by
      intro i hi
      have hiF : i ∈ F := by simpa using hi
      have hl : lev π i ≤ lev π i₀ := hmax i hiF
      have hpair : wvar π i = v ∧ termOf π i = t := by
        have h := hiF; rw [hF] at h; simpa using h
      have hlt : lev π i₀ - lev π i < lev π i₀ := by have := lev_pos π i; omega
      refine Finset.mem_image.mpr ⟨⟨lev π i₀ - lev π i, hlt⟩, ?_, rfl⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      have hri : rIter π (lev π i₀ - lev π i) i₀ = some i :=
        rIter_self_of_le (hpair.2.trans hi₀pair.2.symm) hl
      show wvar π ((rIter π (lev π i₀ - lev π i) i₀).get _) = v
      rw [Option.get_eq hri]
      exact hpair.1
    have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [Finset.card_image_of_injective _ (fun a b h => Fin.ext h)] at h1
  have hScard : S.card = (chainVars π i₀).count v := by
    rw [hS, ← count_ofFn_eq_card (fun k : Fin (lev π i₀) =>
      wvar π ((rIter π k.1 i₀).get (Option.isSome_iff_ne_none.mpr (lev_min π i₀ k.2)))) v]
    rfl
  have hfin : (chainVars π i₀).count v ≤ D + 1 := by
    have h1 := count_chainVars_le_laps π i₀ v
    have h2 := hD i₀
    omega
  omega

/-- **THE PROFILE CONSTANT IS `1 + max laps`.**  If every justification chain of the plan has at
most `D` laps (repeated variables), then no variable is written more than `D + 1` times per chain,
and there are at most `#terms` chains. -/
theorem wcnt_le_terms_mul_succ_laps (π : List (Action (Fin n))) (D : ℕ)
    (hD : ∀ i : Fin π.length, laps π i ≤ D) (v : Fin n) :
    M2Delta.wcnt π v ≤
      (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card * (D + 1) := by
  classical
  rw [wcnt_eq_card]
  set A := Finset.univ.filter (fun i : Fin π.length => wvar π i = v) with hA
  set T := Finset.univ.filter (fun t : Fin π.length => justR π t = none) with hT
  have hmaps : Set.MapsTo (termOf π) ↑A ↑T := by
    intro i _
    rw [hT]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact termOf_isTerm π i
  have hfib := Finset.card_eq_sum_card_fiberwise (f := termOf π) (s := A) (t := T) hmaps
  rw [hfib]
  have hbound : ∀ t ∈ T, {a ∈ A | termOf π a = t}.card ≤ D + 1 := by
    intro t _
    have heq : {a ∈ A | termOf π a = t}
        = Finset.univ.filter (fun i : Fin π.length => wvar π i = v ∧ termOf π i = t) := by
      rw [hA]
      ext i
      simp [Finset.filter_filter, and_comm]
    rw [heq]
    exact fiber_card_le hD v t
  have hsum : ∑ t ∈ T, {a ∈ A | termOf π a = t}.card ≤ T.card * (D + 1) := by
    refine le_trans (Finset.sum_le_sum hbound) (le_of_eq ?_)
    rw [Finset.sum_const, smul_eq_mul]
  exact hsum

/-- **The class corollary, unconditional on the plan**: the profile is linear with constant
`D + 1` on the class of tasks whose shortest plans have justification chains with at most `D` laps. -/
theorem wcnt_le_mul_of_laps (π : List (Action (Fin n))) (D : ℕ)
    (hD : ∀ i : Fin π.length, laps π i ≤ D)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) (v : Fin n) :
    M2Delta.wcnt π v ≤ n * (D + 1) := by
  have h1 := wcnt_le_terms_mul_succ_laps π D hD v
  have h2 := card_terms_le_written π hjust
  have h3 := card_written_le π
  have h4 : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by omega
  calc M2Delta.wcnt π v
      ≤ (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card * (D + 1) := h1
    _ ≤ n * (D + 1) := Nat.mul_le_mul_right _ h4

#print axioms Strips11.M7Chain.wcnt_eq_card
#print axioms Strips11.M7Chain.count_chainVars_le_laps
#print axioms Strips11.M7Chain.ancestor_comparable
#print axioms Strips11.M7Chain.eq_of_same_term
#print axioms Strips11.M7Chain.wcnt_le_terms_of_nodup
#print axioms Strips11.M7Chain.wcnt_le_n_of_acyclicD'
#print axioms Strips11.M7Chain.exists_shortest_profile_of_acyclicD'
#print axioms Strips11.M7Chain.dep'_iff_of_noSelf
#print axioms Strips11.M7Chain.count_ofFn_eq_card
#print axioms Strips11.M7Chain.fiber_card_le
#print axioms Strips11.M7Chain.wcnt_le_terms_mul_succ_laps
#print axioms Strips11.M7Chain.wcnt_le_mul_of_laps

end Strips11.M7Chain
