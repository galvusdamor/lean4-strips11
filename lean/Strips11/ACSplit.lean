/-
THE A/C SPLIT OF A PLAN (swarm smw52u8uw, member m3).

The read→write dependency digraph `Edge π v w` of a plan `π` has an edge `v → w` when some step of
`π` reads `v` and writes `w`.  A variable is *cyclic* (`Cyc π v`) when it lies on a cycle of that
digraph; `Acyc π v` is the complement.  The plan's length splits

    π.length = L_A + L_C,      L_S = #{steps writing a variable of `S`}

(`wcount_compl`).  This file contains

§1  the digraph, the two halves and the length identity (plan-based, plus the task-based variant
    `TEdge` used by HANDOFF addendum 150);
§2  **the justification chains are walks in this digraph** (`justR_edge`), which is what makes the
    A/C split interact with the depth currency: a variable that occurs twice on a chain is cyclic
    (`cyc_of_rIter_eq`), so a chain that stays inside `A` has no laps at all (`laps_eq_zero_of_acyc`)
    and its length is at most `n_A` (`lev_le_nA`);
§3  **the functional acyclic cap** (`cap_functional`): if the read→write map restricted to `A` is a
    single-valued map `s` that stays inside `A` and is ranked (`ρ (s v) < ρ v`), then every
    justified plan writes variables of `A` at most `n_A (n_A + 1) / 2` times.  This is m7's
    "mechanism cap";
§4  **the cap is FALSE without the functional hypothesis** — both readings, machine-checked: a
    5-variable task (`witness_task`, task-based digraph) and a 6-variable task (`witness_task6`,
    plan-based digraph) whose shortest plan writes a variable of `A` twice while `n_A = 1`.
    The mechanism is that the repeat is paid by a read of a variable of `C`, so the honest general
    form of the cap is `L_A ≤ n_A(n_A+1)/2 + (C-paid repeats)`.
-/
import Strips11.Justify

namespace Strips11
namespace ACSplit

open Strips11.Justify

variable {n : ℕ}

/-! ### §1  The read→write digraph of a plan, and the A/C split -/

/-- The read→write edge of a plan: some step reads `v` and writes `w`. -/
@[reducible] def Edge (π : List (Action (Fin n))) (v w : Fin n) : Prop :=
  ∃ i : Fin π.length, (π[i.1]'i.2).pre.var = v ∧ (π[i.1]'i.2).eff.var = w

/-- The read→write edge of a *task*: some action reads `v` and writes `w` (addendum 150's reading). -/
@[reducible] def TEdge (T : Task (Fin n)) (v w : Fin n) : Prop :=
  ∃ a ∈ T.acts, a.pre.var = v ∧ a.eff.var = w

/-- Reachability along the plan's read→write edges. -/
def Reach (π : List (Action (Fin n))) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (Edge π)

/-- A variable lies on a cycle of the plan's read→write digraph. -/
def Cyc (π : List (Action (Fin n))) (v : Fin n) : Prop :=
  ∃ w, Edge π v w ∧ Reach π w v

/-- The acyclic variables of the plan. -/
def Acyc (π : List (Action (Fin n))) (v : Fin n) : Prop := ¬ Cyc π v

/-- A variable lies on a cycle of the task's read→write digraph. -/
def TCyc (T : Task (Fin n)) (v : Fin n) : Prop :=
  ∃ w, TEdge T v w ∧ Relation.ReflTransGen (TEdge T) w v

/-- The number of steps of `π` that write a variable of the set `S`. -/
def wcount (π : List (Action (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin π.length => wvar π i ∈ S)).card

/-- **The A/C split of the length.**  The steps of a plan split by whether the variable they write is
acyclic or cyclic. -/
theorem wcount_compl (π : List (Action (Fin n))) (A : Finset (Fin n)) :
    wcount π A + wcount π (Finset.univ \ A) = π.length := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin π.length))) (p := fun i => wvar π i ∈ A)
  have h' : (Finset.univ.filter (fun i : Fin π.length => ¬ (wvar π i ∈ A)))
      = (Finset.univ.filter (fun i : Fin π.length => wvar π i ∈ (Finset.univ \ A : Finset (Fin n)))) := by
    apply Finset.filter_congr
    intro i _
    simp
  rw [h'] at h
  simpa [wcount] using h

/-- Steps of a closed set of variables: reachability stays inside a forward-closed set. -/
theorem mem_of_reach_closed {π : List (Action (Fin n))} {S : Finset (Fin n)}
    (hS : ∀ a ∈ S, ∀ b, Edge π a b → b ∈ S) {a b : Fin n} (h : Reach π a b) (ha : a ∈ S) :
    b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hS _ ih _ hbc

/-! ### §2  Justification chains are walks in the digraph -/

/-- **A justification step is a digraph edge.** -/
theorem justR_edge {π : List (Action (Fin n))} {i j : Fin π.length} (h : justR π i = some j) :
    Edge π (wvar π i) (wvar π j) := by
  obtain ⟨-, -, hpre⟩ := justR_spec h
  refine ⟨j, ?_, rfl⟩
  rw [preAt_getElem j.2] at hpre
  exact Option.some.inj hpre

/-- Consecutive steps of a chain are joined by a read→write edge. -/
theorem rIter_edge {π : List (Action (Fin n))} (i : Fin π.length) :
    ∀ (k : ℕ) {a b : Fin π.length}, rIter π k i = some a → rIter π (k + 1) i = some b →
      Edge π (wvar π a) (wvar π b) := by
  intro k a b ha hb
  rw [rIter_succ] at hb
  obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.mp hb
  rw [ha] at hc
  have hac : a = c := Option.some.inj hc
  subst hac
  exact justR_edge hcb

/-- Iterates never come back from `none`. -/
theorem rIter_some_of_le {π : List (Action (Fin n))} {i : Fin π.length} :
    ∀ {k l : ℕ} {b : Fin π.length}, k ≤ l → rIter π l i = some b → ∃ a, rIter π k i = some a := by
  intro k l b hkl hl
  induction l generalizing b with
  | zero =>
      have hk : k = 0 := Nat.le_zero.mp hkl
      subst hk
      exact ⟨b, hl⟩
  | succ l ih =>
      by_cases hk : k = l + 1
      · subst hk; exact ⟨b, hl⟩
      · have hkl' : k ≤ l := by omega
        rw [rIter_succ] at hl
        obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hl
        exact ih hkl' hc

/-- **The variable sequence of a chain is a walk in the read→write digraph.** -/
theorem rIter_reach {π : List (Action (Fin n))} (i : Fin π.length) :
    ∀ {k l : ℕ} {a b : Fin π.length}, k ≤ l → rIter π k i = some a → rIter π l i = some b →
      Reach π (wvar π a) (wvar π b) := by
  intro k l a b hkl ha hl
  induction l generalizing a b with
  | zero =>
      have hk : k = 0 := Nat.le_zero.mp hkl
      subst hk
      rw [ha] at hl
      have : a = b := Option.some.inj hl
      subst this
      exact Relation.ReflTransGen.refl
  | succ l ih =>
      by_cases hk : k = l + 1
      · subst hk
        rw [ha] at hl
        have : a = b := Option.some.inj hl
        subst this
        exact Relation.ReflTransGen.refl
      · have hkl' : k ≤ l := by omega
        rw [rIter_succ] at hl
        obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.mp hl
        exact Relation.ReflTransGen.tail (ih hkl' ha hc) (justR_edge hcb)

/-- **A variable that occurs twice on a justification chain is cyclic.** -/
theorem cyc_of_rIter_eq {π : List (Action (Fin n))} (i : Fin π.length)
    {k l : ℕ} (hkl : k < l) {a b : Fin π.length}
    (ha : rIter π k i = some a) (hb : rIter π l i = some b) (hv : wvar π a = wvar π b) :
    Cyc π (wvar π a) := by
  obtain ⟨c, hc⟩ := rIter_some_of_le (Nat.succ_le_of_lt hkl) hb
  refine ⟨wvar π c, rIter_edge i k ha hc, ?_⟩
  have h2 := rIter_reach i (Nat.succ_le_of_lt hkl) hc hb
  rwa [← hv] at h2

/-- The entry `k` of the chain through `i`. -/
noncomputable def chainAt (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    Fin π.length :=
  (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))

theorem chainAt_var_eq (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    rIter π k.1 i = some (chainAt π i k) :=
  (Option.some_get _).symm

/-- `chainVars` in the form of the entry map. -/
theorem chainVars_eq (π : List (Action (Fin n))) (i : Fin π.length) :
    chainVars π i = List.ofFn (fun k : Fin (lev π i) => wvar π (chainAt π i k)) := rfl

/-- Two positions of a chain whose variables agree force a cyclic variable. -/
theorem cyc_of_chainAt_eq {π : List (Action (Fin n))} (i : Fin π.length) {k l : Fin (lev π i)}
    (hkl : k.1 < l.1) (hv : wvar π (chainAt π i k) = wvar π (chainAt π i l)) :
    Cyc π (wvar π (chainAt π i k)) :=
  cyc_of_rIter_eq i hkl (chainAt_var_eq π i k) (chainAt_var_eq π i l) hv

/-- **A chain all of whose variables are acyclic has pairwise distinct variables.** -/
theorem chainVars_nodup_of_acyc (π : List (Action (Fin n))) (i : Fin π.length)
    (h : ∀ k : Fin (lev π i), Acyc π (wvar π (chainAt π i k))) :
    (chainVars π i).Nodup := by
  rw [chainVars_eq]
  rw [List.nodup_ofFn]
  intro k l hkl
  by_contra hne
  have hv : k.1 ≠ l.1 := fun hh => hne (Fin.ext hh)
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · exact h k (cyc_of_chainAt_eq i hlt hkl)
  · exact h l (cyc_of_chainAt_eq i hlt hkl.symm)

/-- **A chain that stays inside the acyclic set has no laps.** -/
theorem laps_eq_zero_of_acyc (π : List (Action (Fin n))) (i : Fin π.length)
    (h : ∀ k : Fin (lev π i), Acyc π (wvar π (chainAt π i k))) :
    laps π i = 0 := by
  have hnodup := chainVars_nodup_of_acyc π i h
  have hlen : lev π i = (chainVars π i).dedup.length := by
    rw [List.dedup_eq_self.mpr hnodup, chainVars_length]
  unfold Justify.laps
  omega

/-- **A chain that stays inside a set of acyclic variables is at most `n_A` long.** -/
theorem lev_le_nA (π : List (Action (Fin n))) (i : Fin π.length) (A : Finset (Fin n))
    (hacyc : ∀ v ∈ A, Acyc π v)
    (h : ∀ k : Fin (lev π i), wvar π (chainAt π i k) ∈ A) :
    lev π i ≤ A.card := by
  have hnodup := chainVars_nodup_of_acyc π i (fun k => hacyc _ (h k))
  have hsub : (chainVars π i).toFinset ⊆ A := by
    intro v hv
    simp only [List.mem_toFinset, chainVars_eq, List.mem_ofFn] at hv
    obtain ⟨k, hk⟩ := hv
    rw [← hk]
    exact h k
  calc lev π i = (chainVars π i).length := (chainVars_length π i).symm
    _ = (chainVars π i).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ A.card := Finset.card_le_card hsub

/-! ### §3  The functional acyclic cap (m7's mechanism cap)

If the read→write map of the plan, restricted to a set `A`, is a *single-valued* map `s` that stays
inside `A` and is ranked (`ρ (s v) < ρ v`), then the writes to `A` are capped triangularly.

The proof is a per-variable charge.  A variable `v ∈ A` written again must be *read* before its next
write (pair deletion), and every read of `v` writes the unique image `s v`; hence

    W(v) ≤ 1 + W(s v),

which iterated along the (acyclic) orbit of `v` gives `W(v) ≤ 1 + |orbit v|`.  Writing `S` for the
set of pairs `(v, j)` with `j` a proper orbit step of `v`, we have

    L_A = ∑_v W(v) ≤ |A| + #S,

and `#S` is at most the number of unordered pairs of `A`, because `v` reaches `w` and `w` reaches `v`
cannot both happen in an acyclic digraph. -/

/-- The `k`-th iterate of a partial map. -/
def si (s : Fin n → Option (Fin n)) : ℕ → Fin n → Option (Fin n)
  | 0 => fun v => some v
  | (k + 1) => fun v => (si s k v).bind s

theorem si_zero (s : Fin n → Option (Fin n)) : si s 0 = fun v => some v := rfl

theorem si_succ (s : Fin n → Option (Fin n)) (k : ℕ) (v : Fin n) :
    si s (k + 1) v = (si s k v).bind s := rfl

/-- `si` pushes a bind through: the `(j+1)`-st iterate of `v` is the `j`-th iterate of `s v`. -/
theorem si_succ_eq_bind (s : Fin n → Option (Fin n)) :
    ∀ (j : ℕ) (v : Fin n), si s (j + 1) v = (s v).bind (si s j) := by
  intro j
  induction j with
  | zero =>
      intro v
      show (s v) = (s v).bind (fun v => some v)
      simp
  | succ j ih =>
      intro v
      rw [si_succ, ih, Option.bind_assoc]
      rfl

/-- The iterates stay inside `A`. -/
theorem si_mem {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v) :
    ∀ (k : ℕ) {v w : Fin n}, v ∈ A → si s k v = some w → w ∈ A := by
  intro k
  induction k with
  | zero =>
      intro v w hvA h
      rw [si_zero] at h
      simp only [Option.some.injEq] at h
      subst h
      exact hvA
  | succ k ih =>
      intro v w hvA h
      rw [si_succ] at h
      obtain ⟨u, hu, huw⟩ := Option.bind_eq_some_iff.mp h
      exact (hcl u (ih hvA hu) w huw).1

/-- The rank strictly decreases along the iterates. -/
theorem si_rank {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v) :
    ∀ (k : ℕ) {v w : Fin n}, v ∈ A → si s k v = some w → ρ w + k ≤ ρ v := by
  intro k
  induction k with
  | zero =>
      intro v w hvA h
      rw [si_zero] at h
      simp only [Option.some.injEq] at h
      subst h
      simp
  | succ k ih =>
      intro v w hvA h
      rw [si_succ] at h
      obtain ⟨u, hu, huw⟩ := Option.bind_eq_some_iff.mp h
      have huA : u ∈ A := si_mem hcl k hvA hu
      obtain ⟨-, hurank⟩ := hcl u huA w huw
      have h1 := ih hvA hu
      omega

/-- The number of proper iterates of `v` under `s` (the size of its orbit). -/
def orb (s : Fin n → Option (Fin n)) (ρ : Fin n → ℕ) (v : Fin n) : ℕ :=
  ((Finset.range (ρ v)).filter (fun j => (si s (j + 1) v).isSome)).card

theorem orb_of_none {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {v : Fin n} (hv : s v = none) :
    orb s ρ v = 0 := by
  have h : ∀ j ∈ Finset.range (ρ v), ¬ (si s (j + 1) v).isSome = true := by
    intro j _
    rw [si_succ_eq_bind, hv]
    simp
  rw [orb, Finset.filter_false_of_mem h, Finset.card_empty]

theorem range_succ_eq_insert (k : ℕ) :
    Finset.range (k + 1) = insert 0 ((Finset.range k).image (fun j => j + 1)) := by
  ext j
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr ⟨j - 1, by omega, by omega⟩
  · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega

theorem zero_not_mem_image_succ (S : Finset ℕ) : 0 ∉ S.image (fun j => j + 1) := by
  simp only [Finset.mem_image]
  rintro ⟨a, -, ha⟩
  omega

/-- **The orbit recurrence.** -/
theorem orb_of_some {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v)
    {v w : Fin n} (hvA : v ∈ A) (hv : s v = some w) :
    orb s ρ v = orb s ρ w + 1 := by
  obtain ⟨hwA, hlt⟩ := hcl v hvA w hv
  have h1 : ∀ j, si s (j + 1) v = si s j w := by
    intro j
    rw [si_succ_eq_bind, hv]
    rfl
  -- the entries counted by `orb v` are the iterates of `w`, and the range may be `ρ w + 1`
  have hA : (Finset.range (ρ v)).filter (fun j => (si s (j + 1) v).isSome = true)
      = (Finset.range (ρ w + 1)).filter (fun j => (si s j w).isSome = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, his⟩
      rw [h1 j] at his
      refine ⟨?_, his⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp his
      have hrank : ρ x + j ≤ ρ w := si_rank hcl j hwA hx
      omega
    · rintro ⟨hj, his⟩
      rw [h1 j]
      exact ⟨by omega, his⟩
  -- split off the iterate `j = 0`
  have hB : (Finset.range (ρ w + 1)).filter (fun j => (si s j w).isSome = true)
      = insert 0 (((Finset.range (ρ w)).filter (fun j => (si s (j + 1) w).isSome = true)).image
          (fun j => j + 1)) := by
    rw [range_succ_eq_insert, Finset.filter_insert]
    simp only [si_zero, Option.isSome_some, if_true]
    rw [Finset.filter_image]
  rw [orb, hA, hB, Finset.card_insert_of_notMem (zero_not_mem_image_succ _) ,
    Finset.card_image_of_injective _ (fun a b h => Nat.succ.inj h), orb]

/-- `si` splits sums. -/
theorem si_add (s : Fin n → Option (Fin n)) (a b : ℕ) :
    ∀ v : Fin n, si s (a + b) v = (si s a v).bind (si s b) := by
  induction b with
  | zero =>
      intro v
      rw [Nat.add_zero, si_zero]
      cases si s a v <;> rfl
  | succ b ih =>
      intro v
      rw [Nat.add_succ, si_succ, ih, Option.bind_assoc]
      rfl

/-- The steps of the plan that write `v`. -/
def wsteps (π : List (Action (Fin n))) (v : Fin n) : Finset (Fin π.length) :=
  Finset.univ.filter (fun i => wvar π i = v)

theorem mem_wsteps {π : List (Action (Fin n))} {v : Fin n} {i : Fin π.length} :
    i ∈ wsteps π v ↔ wvar π i = v := by
  simp [wsteps]

/-- A variable is written at most once after its last write, so at most one write of `v` has no
successor. -/
theorem card_last_le_one (π : List (Action (Fin n))) (v : Fin n) :
    ((wsteps π v).filter (fun i => ¬ nxt π i < π.length)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi i' hi'
  simp only [Finset.mem_filter, mem_wsteps] at hi hi'
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hi1', hi2'⟩ := hi'
  by_contra hne
  have hv : i.1 ≠ i'.1 := fun h => hne (Fin.ext h)
  have hlt' : i'.1 < π.length := i'.2
  have hlt : i.1 < π.length := i.2
  have hnl : nxt π i ≤ π.length := nxt_le π i
  have hnl' : nxt π i' ≤ π.length := nxt_le π i'
  rcases lt_or_gt_of_ne hv with hcase | hcase
  · have heff : effAt π i'.1 = effAt π i.1 := by
      rw [effAt_getElem i'.2, effAt_getElem i.2]
      show some (wvar π i') = some (wvar π i)
      rw [hi1', hi1]
    have := nxt_le_of_eff π i hcase heff
    omega
  · have heff : effAt π i.1 = effAt π i'.1 := by
      rw [effAt_getElem i'.2, effAt_getElem i.2]
      show some (wvar π i) = some (wvar π i')
      rw [hi1', hi1]
    have := nxt_le_of_eff π i' hcase heff
    omega

/-- **The charge.**  Every write of `v ∈ A` that is followed by another write of `v` is followed by a
step reading `v`, which writes the unique image `s v`. -/
theorem card_repeats_le (π : List (Action (Fin n))) (A : Finset (Fin n))
    (s : Fin n → Option (Fin n))
    (hfun : ∀ i : Fin π.length, (π[i.1]'i.2).pre.var ∈ A →
      s ((π[i.1]'i.2).pre.var) = some ((π[i.1]'i.2).eff.var))
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    {v w : Fin n} (hvA : v ∈ A) (hv : s v = some w) :
    ((wsteps π v).filter (fun i => nxt π i < π.length)).card ≤ (wsteps π w).card := by
  classical
  have key : ∀ i ∈ (wsteps π v).filter (fun i => nxt π i < π.length),
      (justR π i).getD i ∈ wsteps π w := by
    intro i hi
    simp only [Finset.mem_filter, mem_wsteps] at hi
    obtain ⟨hiv, hinx⟩ := hi
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hjust i hinx)
    have hget : (justR π i).getD i = j := by rw [hj]; rfl
    rw [mem_wsteps, hget]
    obtain ⟨-, -, hpre⟩ := justR_spec hj
    rw [preAt_getElem j.2] at hpre
    have hprev : (π[j.1]'j.2).pre.var = v := by
      rw [Option.some.inj hpre, hiv]
    have hfunj := hfun j (by rw [hprev]; exact hvA)
    rw [hprev, hv] at hfunj
    exact Option.some.inj hfunj.symm
  have hinj : ∀ i ∈ (wsteps π v).filter (fun i => nxt π i < π.length),
      ∀ i' ∈ (wsteps π v).filter (fun i => nxt π i < π.length),
      (justR π i).getD i = (justR π i').getD i' → i = i' := by
    intro i hi i' hi' heq
    have hi1 : nxt π i < π.length := (Finset.mem_filter.mp hi).2
    have hi1' : nxt π i' < π.length := (Finset.mem_filter.mp hi').2
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hjust i hi1)
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.mp (hjust i' hi1')
    have hg : (justR π i).getD i = j := by rw [hj]; rfl
    have hg' : (justR π i').getD i' = j' := by rw [hj']; rfl
    rw [hg, hg'] at heq
    subst heq
    exact justR_inj hj hj'
  exact Finset.card_le_card_of_injOn _ (fun i hi => key i hi) hinj

/-- The per-variable recursion `W(v) ≤ 1 + W(s v)`, with the two cases of `s v` displayed. -/
theorem writes_le_succ (π : List (Action (Fin n))) (A : Finset (Fin n))
    (s : Fin n → Option (Fin n))
    (hfun : ∀ i : Fin π.length, (π[i.1]'i.2).pre.var ∈ A →
      s ((π[i.1]'i.2).pre.var) = some ((π[i.1]'i.2).eff.var))
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    {v w : Fin n} (hvA : v ∈ A) (hv : s v = some w) :
    (wsteps π v).card ≤ 1 + (wsteps π w).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := wsteps π v) (p := fun i => nxt π i < π.length)
  have h1 := card_repeats_le π A s hfun hjust hvA hv
  have h2 := card_last_le_one π v
  omega

/-- A variable that is never read is written at most once. -/
theorem writes_le_one (π : List (Action (Fin n))) (A : Finset (Fin n))
    (s : Fin n → Option (Fin n))
    (hfun : ∀ i : Fin π.length, (π[i.1]'i.2).pre.var ∈ A →
      s ((π[i.1]'i.2).pre.var) = some ((π[i.1]'i.2).eff.var))
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none)
    {v : Fin n} (hvA : v ∈ A) (hv : s v = none) :
    (wsteps π v).card ≤ 1 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := wsteps π v) (p := fun i => nxt π i < π.length)
  have h2 := card_last_le_one π v
  have hrep : ((wsteps π v).filter (fun i => nxt π i < π.length)).card = 0 := by
    by_contra hc
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
    simp only [Finset.mem_filter, mem_wsteps] at hi
    obtain ⟨hiv, hinx⟩ := hi
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hjust i hinx)
    obtain ⟨-, -, hpre⟩ := justR_spec hj
    rw [preAt_getElem j.2] at hpre
    have hprev : (π[j.1]'j.2).pre.var = v := by
      rw [Option.some.inj hpre, hiv]
    have hfunj := hfun j (by rw [hprev]; exact hvA)
    rw [hprev, hv] at hfunj
    exact absurd hfunj (by simp)
  omega

/-- **The per-variable cap.**  `W(v) ≤ 1 + |orbit v|`. -/
theorem writes_le_orb (π : List (Action (Fin n))) (A : Finset (Fin n))
    (s : Fin n → Option (Fin n)) (ρ : Fin n → ℕ)
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v)
    (hfun : ∀ i : Fin π.length, (π[i.1]'i.2).pre.var ∈ A →
      s ((π[i.1]'i.2).pre.var) = some ((π[i.1]'i.2).eff.var))
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    ∀ (m : ℕ) {v : Fin n}, v ∈ A → ρ v ≤ m → (wsteps π v).card ≤ 1 + orb s ρ v := by
  intro m
  induction m with
  | zero =>
      intro v hvA hm
      rcases h : s v with - | w
      · rw [orb_of_none (ρ := ρ) h]
        have := writes_le_one π A s hfun hjust hvA h
        omega
      · have hlt := (hcl v hvA w h).2
        omega
  | succ m ih =>
      intro v hvA hm
      rcases h : s v with - | w
      · rw [orb_of_none (ρ := ρ) h]
        have := writes_le_one π A s hfun hjust hvA h
        omega
      · have hwA : w ∈ A := (hcl v hvA w h).1
        have hlt := (hcl v hvA w h).2
        have h1 := writes_le_succ π A s hfun hjust hvA h
        have h2 := ih hwA (by omega)
        have h3 := orb_of_some (ρ := ρ) hcl hvA h
        rw [h3]
        omega

/-! #### Counting the orbit pairs -/

/-- `v` reaches `w` by at least one `s`-step. -/
def Anc (s : Fin n → Option (Fin n)) (v w : Fin n) : Prop := ∃ j, 1 ≤ j ∧ si s j v = some w

/-- The orbit-pair set: `(v, j)` for `j` a proper orbit step of `v`. -/
def orbPairs (s : Fin n → Option (Fin n)) (ρ : Fin n → ℕ) (A : Finset (Fin n)) :
    Finset ((v : Fin n) × ℕ) :=
  A.sigma (fun v => (Finset.range (ρ v)).filter (fun j => (si s (j + 1) v).isSome = true))

theorem card_orbPairs (s : Fin n → Option (Fin n)) (ρ : Fin n → ℕ) (A : Finset (Fin n)) :
    (orbPairs s ρ A).card = ∑ v ∈ A, orb s ρ v := by
  rw [orbPairs, Finset.card_sigma]
  simp [orb]

/-- The pair produced by an orbit step. -/
noncomputable def pairMap (s : Fin n → Option (Fin n)) (x : (v : Fin n) × ℕ) : Fin n × Fin n :=
  (x.1, (si s (x.2 + 1) x.1).getD x.1)

theorem fst_orbPairs {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) : x.1 ∈ A :=
  (Finset.mem_sigma.mp hx).1

theorem snd_orbPairs {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) :
    (si s (x.2 + 1) x.1).isSome = true :=
  (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2

/-- The second component of `pairMap x` is the value of the orbit step. -/
theorem pairMap_spec {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) :
    si s (x.2 + 1) x.1 = some (pairMap s x).2 := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (snd_orbPairs hx)
  have : pairMap s x = (x.1, w) := by
    show (x.1, (si s (x.2 + 1) x.1).getD x.1) = (x.1, w)
    rw [hw]
    rfl
  rw [this, hw]

theorem anc_of_mem_orbPairs {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) : Anc s x.1 (pairMap s x).2 :=
  ⟨x.2 + 1, by omega, pairMap_spec hx⟩

theorem pairMap_snd_mem {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v)
    {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) : (pairMap s x).2 ∈ A :=
  si_mem hcl (x.2 + 1) (fst_orbPairs hx) (pairMap_spec hx)

theorem pairMap_neq {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v)
    {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) : (pairMap s x).2 ≠ x.1 := by
  intro hcon
  have hrank := si_rank hcl (x.2 + 1) (fst_orbPairs hx) (pairMap_spec hx)
  rw [hcon] at hrank
  omega

/-- An orbit step cannot return to its starting point. -/
theorem si_step_ne {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v)
    {w : Fin n} (hwA : w ∈ A) {m : ℕ} (hm : 1 ≤ m) (h : si s m w = some w) : False := by
  have hrank := si_rank hcl m hwA h
  omega

/-- Two orbit steps out of `v` that reach the same point are the same step. -/
theorem si_unique_step {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v)
    {v w : Fin n} (hvA : v ∈ A) {j j' : ℕ}
    (hj : si s j v = some w) (hj' : si s j' v = some w) : j = j' := by
  by_contra hne
  have hwA : w ∈ A := si_mem hcl j hvA hj
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have key : si s (j' - j) w = some w := by
      have hsub : si s j' v = (si s j v).bind (si s (j' - j)) := by
        conv_lhs => rw [show j' = j + (j' - j) by omega]
        rw [si_add]
      rw [hsub, hj] at hj'
      exact hj'
    exact si_step_ne hcl hwA (by omega) key
  · have key : si s (j - j') w = some w := by
      have hsub : si s j v = (si s j' v).bind (si s (j - j')) := by
        conv_lhs => rw [show j = j' + (j - j') by omega]
        rw [si_add]
      rw [hsub, hj'] at hj
      exact hj
    exact si_step_ne hcl hwA (by omega) key

/-- **The orbit-pair map is injective on the orbit pairs.** -/
theorem pairMap_injOn {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v) :
    Set.InjOn (pairMap s) ↑(orbPairs s ρ A) := by
  intro x hx y hy hxy
  have hfst : x.1 = y.1 := congrArg Prod.fst hxy
  have hsnd : (pairMap s x).2 = (pairMap s y).2 := congrArg Prod.snd hxy
  have hspec_x := pairMap_spec hx
  have hspec_y := pairMap_spec hy
  rw [← hfst] at hspec_y
  rw [← hsnd] at hspec_y
  have hjj : x.2 + 1 = y.2 + 1 :=
    si_unique_step hcl (fst_orbPairs hx) hspec_x hspec_y
  have h2 : x.2 = y.2 := by omega
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at hfst h2
  rw [hfst, h2]

theorem pairMap_mem_offDiag {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v)
    {x : (v : Fin n) × ℕ} (hx : x ∈ orbPairs s ρ A) : pairMap s x ∈ A.offDiag := by
  rw [Finset.mem_offDiag]
  exact ⟨fst_orbPairs hx, pairMap_snd_mem hcl hx, fun h => pairMap_neq hcl hx h.symm⟩

/-- **Antisymmetry**: the orbit relation cannot hold in both directions. -/
theorem anc_antisymm {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ} {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v)
    {v w : Fin n} (hvA : v ∈ A) (h1 : Anc s v w) (h2 : Anc s w v) : False := by
  obtain ⟨j, hj1, hj⟩ := h1
  obtain ⟨j', hj1', hj'⟩ := h2
  have hcomp : si s (j + j') v = some v := by
    rw [si_add]
    show (si s j v).bind (si s j') = some v
    rw [hj]
    exact hj'
  have hrank := si_rank hcl (j + j') hvA hcomp
  omega

/-- **The orbit pairs are at most half of the off-diagonal pairs.** -/
theorem two_mul_card_orbPairs_le {s : Fin n → Option (Fin n)} {ρ : Fin n → ℕ}
    {A : Finset (Fin n)}
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v) :
    2 * (orbPairs s ρ A).card ≤ A.offDiag.card := by
  classical
  set P := orbPairs s ρ A with hP
  set img := P.image (pairMap s) with himg
  have hcard_img : img.card = P.card := Finset.card_image_of_injOn (pairMap_injOn hcl)
  have hswap_inj : Function.Injective (fun p : Fin n × Fin n => (p.2, p.1)) := by
    intro a b h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hcard_swap : (img.image (fun p : Fin n × Fin n => (p.2, p.1))).card = img.card :=
    Finset.card_image_of_injective _ hswap_inj
  have hsub1 : img ⊆ A.offDiag := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact pairMap_mem_offDiag hcl hx
  have hsub2 : img.image (fun p : Fin n × Fin n => (p.2, p.1)) ⊆ A.offDiag := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp (hsub1 hq)
    exact Finset.mem_offDiag.mpr ⟨h2, h1, fun h => h3 h.symm⟩
  have hdisj : Disjoint img (img.image (fun p : Fin n × Fin n => (p.2, p.1))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp'
    obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hq
    have hax : Anc s x.1 (pairMap s x).2 := anc_of_mem_orbPairs hx
    have hay : Anc s (pairMap s y).1 (pairMap s y).2 := anc_of_mem_orbPairs hy
    have hp1 : p.1 = x.1 := congrArg Prod.fst hxp.symm
    have hp2 : p.2 = (pairMap s x).2 := congrArg Prod.snd hxp.symm
    have hq1 : q.1 = (pairMap s y).1 := congrArg Prod.fst hyq.symm
    have hq2 : q.2 = (pairMap s y).2 := congrArg Prod.snd hyq.symm
    have hqp1 : q.2 = p.1 := congrArg Prod.fst hqp
    have hqp2 : q.1 = p.2 := congrArg Prod.snd hqp
    rw [← hq2, hqp1, hp1] at hay
    rw [← hq1, hqp2, hp2] at hay
    exact anc_antisymm hcl (fst_orbPairs hx) hax hay
  have hunion : (img ∪ img.image (fun p : Fin n × Fin n => (p.2, p.1))).card
      = img.card + (img.image (fun p : Fin n × Fin n => (p.2, p.1))).card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (img ∪ img.image (fun p : Fin n × Fin n => (p.2, p.1))).card ≤ A.offDiag.card :=
    Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  calc 2 * P.card = img.card + (img.image (fun p : Fin n × Fin n => (p.2, p.1))).card := by
        rw [hcard_img, hcard_swap]; omega
    _ = (img ∪ img.image (fun p : Fin n × Fin n => (p.2, p.1))).card := hunion.symm
    _ ≤ A.offDiag.card := hle

/-! #### The cap -/

theorem wcount_eq_sum_wsteps (π : List (Action (Fin n))) (A : Finset (Fin n)) :
    wcount π A = ∑ v ∈ A, (wsteps π v).card := by
  have hmap : Set.MapsTo (fun i : Fin π.length => wvar π i)
      ↑(Finset.univ.filter (fun i : Fin π.length => wvar π i ∈ A)) ↑A := by
    intro i hi
    simpa using hi
  have h := Finset.card_eq_sum_card_fiberwise hmap
  rw [wcount, h]
  apply Finset.sum_congr rfl
  intro v hv
  congr 1
  ext i
  simp only [Finset.mem_filter, mem_wsteps, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, h2⟩; exact h2
  · intro h2; exact ⟨by rw [h2]; exact hv, h2⟩

/-- **m7's mechanism cap.**  If the read→write map of the plan restricted to `A` is functional,
stays inside `A` and is ranked by `ρ`, and the plan is justified (every write followed by another
write of the same variable has a read witness in between), then the plan writes variables of `A` at
most `n_A (n_A + 1) / 2` times. -/
theorem cap_functional (π : List (Action (Fin n))) (A : Finset (Fin n))
    (s : Fin n → Option (Fin n)) (ρ : Fin n → ℕ)
    (hcl : ∀ v ∈ A, ∀ w, s v = some w → w ∈ A ∧ ρ w < ρ v)
    (hfun : ∀ i : Fin π.length, (π[i.1]'i.2).pre.var ∈ A →
      s ((π[i.1]'i.2).pre.var) = some ((π[i.1]'i.2).eff.var))
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    wcount π A ≤ A.card * (A.card + 1) / 2 := by
  have hW : ∀ v ∈ A, (wsteps π v).card ≤ 1 + orb s ρ v := by
    intro v hv
    exact writes_le_orb π A s ρ hcl hfun hjust (ρ v) hv le_rfl
  have hsum : wcount π A ≤ A.card + ∑ v ∈ A, orb s ρ v := by
    rw [wcount_eq_sum_wsteps]
    calc ∑ v ∈ A, (wsteps π v).card ≤ ∑ v ∈ A, (1 + orb s ρ v) := Finset.sum_le_sum hW
      _ = A.card + ∑ v ∈ A, orb s ρ v := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hcardsq : A.card ≤ A.card * A.card := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · simp [h]
    · nlinarith
  have hpair' : 2 * (∑ v ∈ A, orb s ρ v) + A.card ≤ A.card * A.card := by
    have h := two_mul_card_orbPairs_le hcl
    rw [Finset.offDiag_card, card_orbPairs] at h
    omega
  have hkey : A.card * A.card + A.card = A.card * (A.card + 1) := by ring
  have h2 : 2 * wcount π A ≤ A.card * (A.card + 1) := by
    have h1 := Nat.mul_le_mul_left 2 hsum
    have h1' : 2 * wcount π A ≤ 2 * A.card + 2 * (∑ v ∈ A, orb s ρ v) := by
      have he : 2 * (A.card + ∑ v ∈ A, orb s ρ v)
          = 2 * A.card + 2 * (∑ v ∈ A, orb s ρ v) := by ring
      omega
    omega
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  omega

end ACSplit
end Strips11

namespace Strips11
namespace ACSplit

open Strips11.Justify

/-! ### §4  The cap is FALSE without the functional hypothesis -/

/-- Executable plan checker (the tree's `Valid` is not reducible enough for `decide`). -/
@[reducible] def validB {n : ℕ} (T : Task (Fin n)) : State (Fin n) → List (Action (Fin n)) → Bool
  | _, [] => true
  | s, a :: t => (decide (a ∈ T.acts) && decide (s.Sat a.pre)) && validB T (step s a) t

/-- Executable goal check. -/
@[reducible] def goalB {n : ℕ} (T : Task (Fin n)) (s : State (Fin n)) : Bool :=
  decide (∀ l ∈ T.goal, s.Sat l)

/-- Executable solvability check. -/
@[reducible] def solvesB {n : ℕ} (T : Task (Fin n)) (π : List (Action (Fin n))) : Bool :=
  validB T T.init π && goalB T (run T.init π)

theorem validB_iff {n : ℕ} (T : Task (Fin n)) :
    ∀ (s : State (Fin n)) (π : List (Action (Fin n))), validB T s π = true ↔ T.Valid s π
  | _, [] => by simp [validB, Task.Valid]
  | s, a :: t => by
      have ih := validB_iff T (step s a) t
      simp only [validB, Bool.and_eq_true, decide_eq_true_eq, Task.Valid]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, ih.mp h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, ih.mpr h3⟩

theorem solvesB_iff {n : ℕ} (T : Task (Fin n)) (π : List (Action (Fin n))) :
    solvesB T π = true ↔ T.Solves π := by
  rw [solvesB, Bool.and_eq_true, validB_iff, goalB, decide_eq_true_eq, Task.Solves]

theorem not_solvesB {n : ℕ} (T : Task (Fin n)) (π : List (Action (Fin n)))
    (h : solvesB T π = false) : ¬ T.Solves π := by
  intro hc
  rw [← solvesB_iff] at hc
  rw [h] at hc
  exact Bool.false_ne_true hc

/-- A cycle of the task digraph from two edges. -/
theorem tcyc_of_two {T : Task (Fin n)} {a b : Fin n} (h1 : TEdge T a b) (h2 : TEdge T b a) :
    TCyc T a :=
  ⟨b, h1, Relation.ReflTransGen.single h2⟩

/-- Reachability stays inside a forward-closed set (task digraph, action form). -/
theorem mem_of_treach_closed {T : Task (Fin n)} {S : Finset (Fin n)}
    (hS : ∀ a ∈ T.acts, a.pre.var ∈ S → a.eff.var ∈ S) {a b : Fin n}
    (h : Relation.ReflTransGen (TEdge T) a b) (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih =>
      obtain ⟨act, hact, hpre, heff⟩ := hbc
      rw [← heff]
      exact hS act hact (by rw [hpre]; exact ih)

namespace Witness5

open Strips11.Witness

/-- One acyclic variable `0`, two cyclic blocks `{1,2}` and `{3,4}`, and the alternation
"set `0` false (reading `3`), set `1` false (reading `0`), set `0` true (reading `3`)". -/
@[reducible] def a1 : Action (Fin 5) := ⟨⟨3, true⟩, ⟨0, false⟩⟩
@[reducible] def a2 : Action (Fin 5) := ⟨⟨0, false⟩, ⟨1, false⟩⟩
@[reducible] def a3 : Action (Fin 5) := ⟨⟨3, true⟩, ⟨0, true⟩⟩
@[reducible] def a4 : Action (Fin 5) := ⟨⟨1, true⟩, ⟨2, true⟩⟩
@[reducible] def a5 : Action (Fin 5) := ⟨⟨2, true⟩, ⟨1, true⟩⟩
@[reducible] def a6 : Action (Fin 5) := ⟨⟨3, true⟩, ⟨4, true⟩⟩
@[reducible] def a7 : Action (Fin 5) := ⟨⟨4, true⟩, ⟨3, true⟩⟩

@[reducible] def T : Task (Fin 5) where
  init := fun _ => true
  goal := {⟨0, true⟩, ⟨1, false⟩}
  acts := {a1, a2, a3, a4, a5, a6, a7}

/-- The 3-step plan. -/
@[reducible] def plan : List (Action (Fin 5)) := [a1, a2, a3]

/-- The single variable that is acyclic in the *task* digraph. -/
@[reducible] def A1 : Finset (Fin 5) := {0}

theorem plan_solvesB : solvesB T plan = true := by decide

theorem T_solves : T.Solves plan := solvesB_iff T plan |>.mp plan_solvesB

theorem T_no_short :
    solvesB T [] = false ∧ (∀ a ∈ T.acts, solvesB T [a] = false) ∧
      (∀ a ∈ T.acts, ∀ b ∈ T.acts, solvesB T [a, b] = false) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem T_minLen_ge : ∀ (π : List (Action (Fin 5))), π.length ≤ 2 → ¬ T.Solves π := by
  intro π h hsol
  match π with
  | [] => exact not_solvesB T [] T_no_short.1 hsol
  | [a] => exact not_solvesB T [a] (T_no_short.2.1 a hsol.1.1) hsol
  | [a, b] => exact not_solvesB T [a, b] (T_no_short.2.2 a hsol.1.1 b hsol.1.2.2.1) hsol
  | a :: b :: c :: rest =>
      simp only [List.length_cons] at h
      omega

/-- **The witness task has minimum plan length three.** -/
theorem T_minLen : minLen T = 3 := by
  have hle : minLen T ≤ 3 := minLen_le T_solves
  have hge : 3 ≤ minLen T := by
    obtain ⟨π, hπ, hlen⟩ := minLen_spec ⟨plan, T_solves⟩
    by_contra hcon
    exact T_minLen_ge π (by omega) hπ
  omega

theorem T_cyc1 : TCyc T 1 :=
  tcyc_of_two ⟨a4, by decide, rfl, rfl⟩ ⟨a5, by decide, rfl, rfl⟩

theorem T_cyc2 : TCyc T 2 :=
  tcyc_of_two ⟨a5, by decide, rfl, rfl⟩ ⟨a4, by decide, rfl, rfl⟩

theorem T_cyc3 : TCyc T 3 :=
  tcyc_of_two ⟨a6, by decide, rfl, rfl⟩ ⟨a7, by decide, rfl, rfl⟩

theorem T_cyc4 : TCyc T 4 :=
  tcyc_of_two ⟨a7, by decide, rfl, rfl⟩ ⟨a6, by decide, rfl, rfl⟩

theorem T_edge_out0 : ∀ a ∈ T.acts, a.pre.var = 0 → a.eff.var = 1 := by decide

theorem T_edge_closed12 : ∀ a ∈ T.acts, a.pre.var ∈ ({1, 2} : Finset (Fin 5)) →
    a.eff.var ∈ ({1, 2} : Finset (Fin 5)) := by decide

/-- **Variable `0` is the only acyclic variable of the task digraph.** -/
theorem T_acyc0 : ¬ TCyc T 0 := by
  rintro ⟨w, h0w, hw0⟩
  obtain ⟨act, hact, hpre, heff⟩ := h0w
  have hw1 : w = 1 := by
    rw [← heff]
    exact T_edge_out0 act hact hpre
  subst hw1
  exact absurd (mem_of_treach_closed T_edge_closed12 hw0 (by decide)) (by decide)

theorem A1_spec : ∀ v : Fin 5, v ∈ A1 ↔ ¬ TCyc T v := by
  intro v
  fin_cases v <;> simp [A1, T_acyc0, T_cyc1, T_cyc2, T_cyc3, T_cyc4]

theorem plan_wcount : wcount plan A1 = 2 := by decide

theorem A1_card : A1.card * (A1.card + 1) / 2 = 1 := by decide

/-- **THE CAP IS FALSE (task-based reading).**  Addendum 150's claim `L_A ≤ n_A(n_A+1)/2` fails: a
*shortest* plan of a 5-variable task writes the acyclic half twice while `n_A = 1`. -/
theorem cap_taskBased_false :
    ∃ π : List (Action (Fin 5)), T.Solves π ∧ π.length = minLen T ∧
      A1.card * (A1.card + 1) / 2 < wcount π A1 :=
  ⟨plan, T_solves, by rw [T_minLen]; decide, by rw [A1_card, plan_wcount]; decide⟩

end Witness5

/-! ### §4b  The same in the plan-based reading -/

namespace Witness6

open Strips11.Witness

@[reducible] def b0 : Action (Fin 6) := ⟨⟨4, true⟩, ⟨0, false⟩⟩
@[reducible] def b1 : Action (Fin 6) := ⟨⟨5, false⟩, ⟨3, true⟩⟩
@[reducible] def b2 : Action (Fin 6) := ⟨⟨0, false⟩, ⟨5, true⟩⟩
@[reducible] def b3 : Action (Fin 6) := ⟨⟨5, true⟩, ⟨4, false⟩⟩
@[reducible] def b4 : Action (Fin 6) := ⟨⟨4, false⟩, ⟨5, false⟩⟩
@[reducible] def b5 : Action (Fin 6) := ⟨⟨1, false⟩, ⟨2, false⟩⟩
@[reducible] def b6 : Action (Fin 6) := ⟨⟨2, false⟩, ⟨1, true⟩⟩
@[reducible] def b7 : Action (Fin 6) := ⟨⟨3, true⟩, ⟨2, true⟩⟩
@[reducible] def b8 : Action (Fin 6) := ⟨⟨0, false⟩, ⟨3, false⟩⟩
@[reducible] def b9 : Action (Fin 6) := ⟨⟨3, true⟩, ⟨0, false⟩⟩
@[reducible] def b10 : Action (Fin 6) := ⟨⟨3, true⟩, ⟨3, true⟩⟩
@[reducible] def b11 : Action (Fin 6) := ⟨⟨4, false⟩, ⟨4, true⟩⟩
@[reducible] def b12 : Action (Fin 6) := ⟨⟨5, true⟩, ⟨5, false⟩⟩
@[reducible] def b13 : Action (Fin 6) := ⟨⟨2, true⟩, ⟨2, true⟩⟩
@[reducible] def b14 : Action (Fin 6) := ⟨⟨5, true⟩, ⟨0, true⟩⟩
@[reducible] def b15 : Action (Fin 6) := ⟨⟨4, false⟩, ⟨4, false⟩⟩
@[reducible] def b16 : Action (Fin 6) := ⟨⟨1, false⟩, ⟨5, false⟩⟩
@[reducible] def b17 : Action (Fin 6) := ⟨⟨0, true⟩, ⟨1, false⟩⟩
@[reducible] def b18 : Action (Fin 6) := ⟨⟨2, true⟩, ⟨5, false⟩⟩

/-- The 28-action task of the 6-variable witness. -/
@[reducible] def T : Task (Fin 6) where
  init := fun v => match v with
    | ⟨0, _⟩ => true | ⟨1, _⟩ => false | ⟨2, _⟩ => true
    | ⟨3, _⟩ => false | ⟨4, _⟩ => true | ⟨5, _⟩ => false
  goal := {⟨2, true⟩, ⟨0, false⟩, ⟨4, false⟩, ⟨5, false⟩, ⟨1, true⟩, ⟨3, false⟩}
  acts := {b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    ⟨⟨4, true⟩, ⟨3, true⟩⟩, ⟨⟨1, true⟩, ⟨0, true⟩⟩, ⟨⟨1, false⟩, ⟨2, false⟩⟩,
    ⟨⟨2, false⟩, ⟨1, true⟩⟩, ⟨⟨3, true⟩, ⟨0, false⟩⟩, ⟨⟨5, true⟩, ⟨0, true⟩⟩,
    ⟨⟨0, true⟩, ⟨1, false⟩⟩, ⟨⟨2, true⟩, ⟨5, false⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩}

/-- The 9-step plan. -/
@[reducible] def plan : List (Action (Fin 6)) := [b0, b1, b2, b3, b4, b5, b6, b7, b8]

/-- The single variable that is acyclic in the plan's own read→write digraph. -/
@[reducible] def A1 : Finset (Fin 6) := {3}

theorem plan_solvesB : solvesB T plan = true := by decide

theorem T_solves : T.Solves plan := solvesB_iff T plan |>.mp plan_solvesB

theorem edge_1_2 : Edge plan 1 2 := by decide
theorem edge_2_1 : Edge plan 2 1 := by decide
theorem edge_4_5 : Edge plan 4 5 := by decide
theorem edge_5_4 : Edge plan 5 4 := by decide
theorem edge_0_5 : Edge plan 0 5 := by decide
theorem edge_4_0 : Edge plan 4 0 := by decide
theorem edge_3_2 : Edge plan 3 2 := by decide

theorem closed_12 : ∀ a ∈ ({1, 2} : Finset (Fin 6)), ∀ b, Edge plan a b →
    b ∈ ({1, 2} : Finset (Fin 6)) := by decide
theorem closed_123 : ∀ a ∈ ({1, 2, 3} : Finset (Fin 6)), ∀ b, Edge plan a b →
    b ∈ ({1, 2, 3} : Finset (Fin 6)) := by decide

/-- The five variables other than `3` lie on cycles of the plan's own digraph. -/
theorem plan_cyc_1 : Cyc plan 1 := ⟨2, edge_1_2, Relation.ReflTransGen.single edge_2_1⟩
theorem plan_cyc_2 : Cyc plan 2 := ⟨1, edge_2_1, Relation.ReflTransGen.single edge_1_2⟩
theorem plan_cyc_4 : Cyc plan 4 := ⟨5, edge_4_5, Relation.ReflTransGen.single edge_5_4⟩
theorem plan_cyc_5 : Cyc plan 5 := ⟨4, edge_5_4, Relation.ReflTransGen.single edge_4_5⟩
theorem plan_cyc_0 : Cyc plan 0 :=
  ⟨5, edge_0_5, Relation.ReflTransGen.tail (Relation.ReflTransGen.single edge_5_4) edge_4_0⟩

/-- **`3` is acyclic in the plan's own digraph** — the other five are on cycles. -/
theorem plan_acyc_3 : ¬ Cyc plan 3 := by
  rintro ⟨w, h3w, hw3⟩
  have hw : w ∈ ({1, 2, 3} : Finset (Fin 6)) := closed_123 3 (by decide) w h3w
  fin_cases w
  · exact absurd hw (by decide)
  · exact absurd (mem_of_reach_closed closed_12 hw3 (by decide)) (by decide)
  · exact absurd (mem_of_reach_closed closed_12 hw3 (by decide)) (by decide)
  · revert h3w; decide
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)

/-- The pair-deletion witnesses of the three repeated writes (steps 7, 3 and 6 read the variables
written again at steps 8, 4 and 7). -/
theorem plan_f1 : Edge plan 3 2 ∧ (plan.get ⟨7, by decide⟩).pre.var = 3 ∧
    (plan.get ⟨3, by decide⟩).pre.var = 5 ∧ (plan.get ⟨6, by decide⟩).pre.var = 2 := by
  refine ⟨edge_3_2, ?_, ?_, ?_⟩ <;> decide

theorem plan_wcount : wcount plan A1 = 2 := by decide

theorem A1_card : A1.card * (A1.card + 1) / 2 = 1 := by decide

/-- **THE CAP IS FALSE (plan-based reading).**  A 9-step plan writes the acyclic half twice while
`n_A = 1`; the other five variables lie on cycles of the plan's own digraph. -/
theorem cap_planBased_false :
    ∃ π : List (Action (Fin 6)), T.Solves π ∧ (¬ Cyc π 3) ∧
      (∀ v : Fin 6, v ≠ 3 → Cyc π v) ∧
      A1.card * (A1.card + 1) / 2 < wcount π A1 :=
  ⟨plan, T_solves, plan_acyc_3,
    by
      intro v hv
      fin_cases v
      · exact plan_cyc_0
      · exact plan_cyc_1
      · exact plan_cyc_2
      · exact absurd rfl hv
      · exact plan_cyc_4
      · exact plan_cyc_5,
    by rw [A1_card, plan_wcount]; decide⟩

end Witness6

/-! ### The audit -/

#print axioms Strips11.ACSplit.wcount_compl
#print axioms Strips11.ACSplit.cyc_of_rIter_eq
#print axioms Strips11.ACSplit.laps_eq_zero_of_acyc
#print axioms Strips11.ACSplit.lev_le_nA
#print axioms Strips11.ACSplit.cap_functional
#print axioms Strips11.ACSplit.solvesB_iff
#print axioms Strips11.ACSplit.Witness5.T_minLen
#print axioms Strips11.ACSplit.Witness5.cap_taskBased_false
#print axioms Strips11.ACSplit.Witness6.cap_planBased_false

#check @Strips11.ACSplit.cap_functional
#check @Strips11.ACSplit.wcount_compl
#check @Strips11.ACSplit.lev_le_nA
#check @Strips11.ACSplit.laps_eq_zero_of_acyc

end ACSplit
end Strips11
