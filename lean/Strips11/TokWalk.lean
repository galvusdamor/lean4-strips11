/-
TOKEN WALKS: the LAST-reader chains and the bridge  `linear token walks => PolyPlans`.

`Justify.lean` follows the FIRST reader of a write (`justR`); those chains run into spawned tokens
and can be quadratically long.  The token-game token instead continues at the LAST reader of its
literal.  This module formalises that chain and its bridge to `PolyPlans`.

* `justL π i` -- the last step `j` with `i < j < nxt π i` reading the variable written at `i`
  (the occurrence of that variable written at `i` lasts until `nxt π i`); `none` if unread.
* `justL_inj` -- injective on its image (a step reads exactly one occurrence), `justL_spec`.
* `tlev π i` -- the length of the chain `i, justL i, justL (justL i), ...` (a token walk).
* `isHead`, `heads π` -- steps that are not `justL i` for any `i` (chain heads).
* `sum_tlev_heads` -- the chains partition the steps:  `|π| = Σ_{h ∈ heads} tlev π h`.
* `length_le_heads_mul` -- `|π| ≤ #heads · D` if every walk has at most `D` steps.
* `card_heads_eq_card_tails` -- `#heads = #{i | justL i = none}` (chains are paths: heads and
  tails are equinumerous), hence
* `heads_card_le` -- `#heads ≤ n` in a plan without dead writes.  (This is better than the
  expected `2n`: the potential argument is not needed, since heads biject with tails.)
* `noDeadWrite_of_shortest` -- a shortest plan of a `NoSelf` task has no dead write: a write that
  is overwritten later is read in between (deleting an unread overwritten write keeps the plan
  valid; this uses `NoSelf` because the overwriting step may not read the variable it writes).
* `polyPlans_of_tokWalk` -- `(∀ n ≥ 2, ∀ NoSelf T, ∀ shortest π, ∀ i, tlev π i ≤ c·n) ⟹ PolyPlans`
  (`minLen ≤ c n²`, via `M6SelfFree.classMax_selfFree`).
-/
import Strips11.Justify
import Strips11.M6SelfFree
import Strips11.ClassMax

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Justify

namespace TokWalk

variable {n : ℕ}

/-! ### The last reader of an occurrence -/

/-- The predicate "`k` reads the occurrence of its variable written at `i`". -/
def IsReader (π : List (Action (Fin n))) (i : Fin π.length) (k : ℕ) : Prop :=
  i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i)

/-- **The last reader.**  For a step `i`, `justL π i` is the LAST step that reads the variable
written at `i` before its next write (`none` if no step reads it).  Compare `justR`, the first. -/
noncomputable def justL (π : List (Action (Fin n))) (i : Fin π.length) : Option (Fin π.length) :=
  if h : ∃ k, IsReader π i k then
    some ⟨Nat.findGreatest (IsReader π i) π.length, by
      obtain ⟨k, hk⟩ := h
      have hk' : k ≤ π.length := by have := nxt_le π i; have := hk.2.1; omega
      have h1 := (Nat.findGreatest_spec hk' hk).2.1
      have h2 := nxt_le π i
      omega⟩
  else none

theorem justL_eq_none_iff (π : List (Action (Fin n))) (i : Fin π.length) :
    justL π i = none ↔ ¬ ∃ k, IsReader π i k := by
  unfold justL
  by_cases h : ∃ k, IsReader π i k
  · rw [dif_pos h]; simp [h]
  · rw [dif_neg h]; simp [h]

theorem justL_eq_none_iff_justR (π : List (Action (Fin n))) (i : Fin π.length) :
    justL π i = none ↔ justR π i = none := by
  rw [justL_eq_none_iff]
  constructor
  · intro h
    by_contra hne
    have : (justR π i).isSome := Option.isSome_iff_ne_none.mpr hne
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp this
    exact h ⟨j.1, justR_spec hj⟩
  · intro h ⟨k, hk⟩
    have := justR_isSome (π := π) (i := i) ⟨k, hk⟩
    rw [h] at this
    exact absurd this (by simp)

theorem justL_spec {π : List (Action (Fin n))} {i j : Fin π.length}
    (h : justL π i = some j) :
    i.1 < j.1 ∧ j.1 < nxt π i ∧ preAt π j.1 = some (wvar π i) ∧
      ∀ k, j.1 < k → k < nxt π i → preAt π k ≠ some (wvar π i) := by
  unfold justL at h
  split_ifs at h with hh
  rw [Option.some.injEq] at h
  subst h
  obtain ⟨k, hk⟩ := hh
  have hk' : k ≤ π.length := by have := nxt_le π i; have := hk.2.1; omega
  have hs := Nat.findGreatest_spec hk' hk
  refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
  intro k' h1 h2 h3
  have hk'' : k' ≤ π.length := by have := nxt_le π i; omega
  have h1' : Nat.findGreatest (IsReader π i) π.length < k' := h1
  have hnot := Nat.findGreatest_is_greatest h1' hk''
  have hs1 : i.1 < Nat.findGreatest (IsReader π i) π.length := hs.1
  exact hnot ⟨by omega, h2, h3⟩

/-- **`justL` is injective on its image**: a step is the last reader of at most one write, namely
of the write of the variable that it reads. -/
theorem justL_inj {π : List (Action (Fin n))} {i i' j : Fin π.length}
    (h : justL π i = some j) (h' : justL π i' = some j) : i = i' := by
  obtain ⟨h1, h2, h3, _⟩ := justL_spec h
  obtain ⟨h1', h2', h3', _⟩ := justL_spec h'
  have hv : effAt π i.1 = effAt π i'.1 := by
    rw [effAt_getElem i.2, effAt_getElem i'.2]
    rw [h3] at h3'
    exact congrArg some (Option.some.inj h3')
  rcases lt_trichotomy i.1 i'.1 with hlt | heq | hgt
  · have := nxt_le_of_eff π i hlt hv.symm
    omega
  · exact Fin.ext heq
  · have := nxt_le_of_eff π i' hgt hv
    omega

/-! ### The last-reader chains

`justL` is an injective map that moves strictly to the right, so its orbits are finite paths.
`tIter π k i` is the `k`-th element of the chain through `i`, and `tlev π i` is the length of the
chain that starts at `i`. -/

/-- The `k`-th iterate of the justification map. -/
noncomputable def tIter (π : List (Action (Fin n))) : ℕ → Fin π.length → Option (Fin π.length)
  | 0, i => some i
  | k + 1, i => (tIter π k i).bind (justL π)

theorem tIter_zero (π : List (Action (Fin n))) (i : Fin π.length) :
    tIter π 0 i = some i := rfl

theorem tIter_succ (π : List (Action (Fin n))) (k : ℕ) (i : Fin π.length) :
    tIter π (k + 1) i = (tIter π k i).bind (justL π) := rfl

theorem tIter_one (π : List (Action (Fin n))) (i : Fin π.length) :
    tIter π 1 i = justL π i := by
  rw [tIter_succ, tIter_zero]
  rfl

theorem tIter_add (π : List (Action (Fin n))) (a : ℕ) :
    ∀ (b : ℕ) (i : Fin π.length),
      tIter π (a + b) i = (tIter π a i).bind (tIter π b) := by
  intro b
  induction b with
  | zero =>
      intro i
      have h0 : tIter π 0 = (some : Fin π.length → Option (Fin π.length)) := by
        funext j; rfl
      rw [Nat.add_zero, h0]
      cases tIter π a i with
      | none => rfl
      | some x => rfl
  | succ b ih =>
      intro i
      calc tIter π (a + (b + 1)) i = tIter π (a + b + 1) i := by rw [Nat.add_succ]
        _ = (tIter π (a + b) i).bind (justL π) := tIter_succ π (a + b) i
        _ = ((tIter π a i).bind (tIter π b)).bind (justL π) := by rw [ih]
        _ = (tIter π a i).bind (fun x => (tIter π b x).bind (justL π)) :=
            Option.bind_assoc _ _ _
        _ = (tIter π a i).bind (tIter π (b + 1)) := by
            congr 1

theorem tIter_add_one (π : List (Action (Fin n))) (k : ℕ) (i : Fin π.length) :
    tIter π (k + 1) i = tIter π (1 + k) i := by rw [Nat.add_comm]

/-- The iterates move strictly to the right. -/
theorem tIter_le (π : List (Action (Fin n))) :
    ∀ (k : ℕ) {i j : Fin π.length}, tIter π k i = some j → i.1 + k ≤ j.1 := by
  intro k
  induction k with
  | zero =>
      intro i j h
      rw [tIter_zero, Option.some.injEq] at h
      subst h
      omega
  | succ k ih =>
      intro i j h
      rw [tIter_succ] at h
      obtain ⟨a, ha, hja⟩ := Option.bind_eq_some_iff.mp h
      have h1 := ih ha
      have h2 := (justL_spec hja).1
      omega

theorem exists_tIter_none (π : List (Action (Fin n))) (i : Fin π.length) :
    ∃ k, tIter π k i = none := by
  refine ⟨π.length + 1, ?_⟩
  cases h : tIter π (π.length + 1) i with
  | none => rfl
  | some j => exact absurd (tIter_le (π := π) (π.length + 1) h) (by omega)

/-- **The level of a step**: the length of the last-reader chain that starts at it. -/
noncomputable def tlev (π : List (Action (Fin n))) (i : Fin π.length) : ℕ :=
  Nat.find (exists_tIter_none π i)

theorem tlev_spec (π : List (Action (Fin n))) (i : Fin π.length) :
    tIter π (tlev π i) i = none := Nat.find_spec (exists_tIter_none π i)

theorem tlev_min (π : List (Action (Fin n))) (i : Fin π.length) {k : ℕ}
    (h : k < tlev π i) : tIter π k i ≠ none := Nat.find_min (exists_tIter_none π i) h

theorem tlev_pos (π : List (Action (Fin n))) (i : Fin π.length) : 1 ≤ tlev π i := by
  cases h : tlev π i with
  | zero =>
      have hspec := tlev_spec π i
      rw [h, tIter_zero] at hspec
      exact absurd hspec (by simp)
  | succ k => omega

/-- **The recursion that defines the chain**: the level of a step is one more than the level of its
justification witness. -/
theorem tlev_succ {π : List (Action (Fin n))} {i j : Fin π.length}
    (h : justL π i = some j) : tlev π i = tlev π j + 1 := by
  have hshift : ∀ n : ℕ, tIter π (n + 1) i = tIter π n j := by
    intro n
    rw [Nat.add_comm, tIter_add, tIter_one, h]
    rfl
  have hH : tIter π (tlev π j + 1) i = none := by
    rw [hshift]; exact tlev_spec π j
  rw [tlev, Nat.find_eq_iff (exists_tIter_none π i)]
  refine ⟨hH, ?_⟩
  intro n hn hcon
  match n with
  | 0 => rw [tIter_zero] at hcon; exact absurd hcon (by simp)
  | m + 1 =>
      rw [hshift] at hcon
      exact tlev_min π j (by omega) hcon

/-- **The chain starting at a step of level `k + 1` ends at a step with no witness.** -/
theorem exists_term_iter (π : List (Action (Fin n))) :
    ∀ (k : ℕ) (i : Fin π.length), tlev π i = k + 1 →
      ∃ t : Fin π.length, tIter π k i = some t ∧ justL π t = none := by
  intro k i hk
  have hk' : k < tlev π i := by omega
  cases hc : tIter π k i with
  | none => exact absurd hc (tlev_min π i hk')
  | some t =>
      refine ⟨t, rfl, ?_⟩
      have h1 : tIter π (k + 1) i = justL π t := by
        rw [tIter_succ, hc]; rfl
      have h2 : tIter π (k + 1) i = none := by
        rw [show k + 1 = tlev π i by omega]; exact tlev_spec π i
      rw [h1] at h2
      exact h2

/-- The iterates of the justification map are injective. -/
theorem tIter_inj (π : List (Action (Fin n))) :
    ∀ (k : ℕ) {i i' t : Fin π.length},
      tIter π k i = some t → tIter π k i' = some t → i = i' := by
  intro k
  induction k with
  | zero =>
      intro i i' t h1 h2
      rw [tIter_zero, Option.some.injEq] at h1 h2
      rw [h1, h2]
  | succ k ih =>
      intro i i' t h1 h2
      rw [tIter_succ] at h1 h2
      obtain ⟨a, ha, hja⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨b, hb, hjb⟩ := Option.bind_eq_some_iff.mp h2
      have hab : a = b := justL_inj hja hjb
      subst hab
      exact ih ha hb


theorem tlev_le_succ_none {π : List (Action (Fin n))} {i : Fin π.length} {k : ℕ}
    (h : tlev π i ≤ k) : tIter π k i = none := by
  have h1 := tIter_add π (tlev π i) (k - tlev π i) i
  rw [Nat.add_sub_cancel' h, tlev_spec] at h1
  exact h1

theorem lt_tlev_of_tIter {π : List (Action (Fin n))} {i x : Fin π.length} {k : ℕ}
    (h : tIter π k i = some x) : k < tlev π i := by
  by_contra hc
  have := tlev_le_succ_none (not_lt.mp hc)
  rw [this] at h
  exact absurd h (by simp)

/-! ### Heads and the partition of the steps into chains -/

/-- A **head**: a step that is not the last reader of any write. -/
def isHead (π : List (Action (Fin n))) (j : Fin π.length) : Prop :=
  ∀ i : Fin π.length, justL π i ≠ some j

/-- The chain heads of the plan. -/
noncomputable def heads (π : List (Action (Fin n))) : Finset (Fin π.length) :=
  Finset.univ.filter (isHead π)

theorem mem_heads {π : List (Action (Fin n))} {j : Fin π.length} :
    j ∈ heads π ↔ isHead π j := by simp [heads]

/-- Two chain iterates that meet agree up to the head: if `tIter k h = tIter k' h'` with
`k ≤ k'` and `h` a head, then `k = k'` and `h = h'`. -/
theorem tIter_head_unique {π : List (Action (Fin n))} {h h' x : Fin π.length} {k k' : ℕ}
    (hh : isHead π h) (e1 : tIter π k h = some x) (e2 : tIter π k' h' = some x) (hk : k ≤ k') :
    k = k' ∧ h = h' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e2' : tIter π (d + k) h' = some x := by rw [Nat.add_comm]; exact e2
  rw [tIter_add] at e2'
  obtain ⟨y, hy, hyx⟩ := Option.bind_eq_some_iff.mp e2'
  have hhy : h = y := tIter_inj π k e1 hyx
  subst hhy
  cases d with
  | zero =>
      rw [tIter_zero, Option.some.injEq] at hy
      exact ⟨rfl, hy.symm⟩
  | succ e =>
      rw [tIter_succ] at hy
      obtain ⟨z, _, hz⟩ := Option.bind_eq_some_iff.mp hy
      exact absurd hz (hh z)

/-- **THE CHAINS PARTITION THE STEPS**: `|π| = Σ_{heads} tlev`. -/
theorem sum_tlev_heads (π : List (Action (Fin n))) :
    ∑ h ∈ heads π, tlev π h = π.length := by
  let S : Finset (Σ _ : Fin π.length, ℕ) := (heads π).sigma (fun h => Finset.range (tlev π h))
  have hS : S.card = ∑ h ∈ heads π, tlev π h := by
    simp [S, Finset.card_sigma]
  rw [← hS]
  let f : (Σ _ : Fin π.length, ℕ) → Fin π.length := fun a => (tIter π a.2 a.1).getD a.1
  have hf : ∀ a ∈ S, tIter π a.2 a.1 = some (f a) := by
    intro a ha
    have hk : a.2 < tlev π a.1 := by
      simp only [S, Finset.mem_sigma, Finset.mem_range] at ha; exact ha.2
    have := tlev_min π a.1 hk
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp this
    simp [f, hx]
  have hcard : S.card = (Finset.univ : Finset (Fin π.length)).card := by
    refine Finset.card_bij (fun a _ => f a) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha a' ha' heq
      have e1 := hf a ha
      have e2 := hf a' ha'
      rw [heq] at e1
      have hha : isHead π a.1 := mem_heads.mp (Finset.mem_sigma.mp ha).1
      have hha' : isHead π a'.1 := mem_heads.mp (Finset.mem_sigma.mp ha').1
      rcases le_total a.2 a'.2 with hle | hle
      · obtain ⟨hk, hh⟩ := tIter_head_unique hha e1 e2 hle
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := a'
        simp only at hk hh
        subst hk; subst hh; rfl
      · obtain ⟨hk, hh⟩ := tIter_head_unique hha' e2 e1 hle
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := a'
        simp only at hk hh
        subst hk; subst hh; rfl
    · intro x _
      induction' hx : x.1 using Nat.strong_induction_on with m ih generalizing x
      by_cases hhd : isHead π x
      · have hpos := tlev_pos π x
        refine ⟨⟨x, 0⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_sigma, Finset.mem_range]
          exact ⟨mem_heads.mpr hhd, hpos⟩
        · simp [f, tIter_zero]
      · unfold isHead at hhd
        push_neg at hhd
        obtain ⟨i, hi⟩ := hhd
        have hlt : i.1 < x.1 := (justL_spec hi).1
        obtain ⟨⟨h, k⟩, hmem, hfa⟩ := ih i.1 (by omega) i (Finset.mem_univ _) rfl
        have e1 := hf ⟨h, k⟩ hmem
        simp only at e1
        rw [hfa] at e1
        have e2 : tIter π (k + 1) h = some x := by
          rw [tIter_succ, e1]; exact hi
        have hk1 : k + 1 < tlev π h := lt_tlev_of_tIter e2
        refine ⟨⟨h, k + 1⟩, ?_, ?_⟩
        · have hh : h ∈ heads π := (Finset.mem_sigma.mp hmem).1
          simp only [S, Finset.mem_sigma, Finset.mem_range]
          exact ⟨hh, hk1⟩
        · simp [f, e2]
  simpa using hcard

/-- **Chains times heads**: if every token walk has at most `D` steps, `|π| ≤ #heads · D`. -/
theorem length_le_heads_mul (π : List (Action (Fin n))) (D : ℕ) (hD : ∀ i, tlev π i ≤ D) :
    π.length ≤ (heads π).card * D := by
  refine le_of_eq_of_le (sum_tlev_heads π).symm ?_
  calc ∑ h ∈ heads π, tlev π h ≤ ∑ _h ∈ heads π, D := Finset.sum_le_sum (fun h _ => hD h)
    _ = (heads π).card * D := by rw [Finset.sum_const, smul_eq_mul]

/-! ### Counting the heads -/

/-- **Heads and tails are equinumerous**: `justL` is an injective partial map of a finite set
into itself, so `#heads = #{i | justL i = none}`. -/
theorem card_heads_eq_card_tails (π : List (Action (Fin n))) :
    (heads π).card = (Finset.univ.filter (fun t : Fin π.length => justL π t = none)).card := by
  have hbij : (Finset.univ.filter (fun i : Fin π.length => ¬ justL π i = none)).card =
      (Finset.univ.filter (fun j : Fin π.length => ¬ isHead π j)).card := by
    refine Finset.card_bij (fun i _ => (justL π i).getD i) ?_ ?_ ?_
    · intro i hi
      have hi' : justL π i ≠ none := by simpa using hi
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj, Option.getD_some]
      intro hh
      exact hh i hj
    · intro i hi i' hi' heq
      have hi1 : justL π i ≠ none := by simpa using hi
      have hi2 : justL π i' ≠ none := by simpa using hi'
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hi1
      obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.mp hi2
      simp only [hj, hj', Option.getD_some] at heq
      subst heq
      exact justL_inj hj hj'
    · intro j hj
      have hj' : ¬ isHead π j := by simpa using hj
      unfold isHead at hj'
      push_neg at hj'
      obtain ⟨i, hi⟩ := hj'
      refine ⟨i, ?_, ?_⟩
      · simp [hi]
      · simp [hi]
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin π.length))) (fun i => justL π i = none)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin π.length))) (fun j => isHead π j)
  have h3 : (heads π) = Finset.univ.filter (fun j : Fin π.length => isHead π j) := rfl
  rw [h3]
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

/-- **No dead writes**: every write that is followed by another write of its variable is read in
between (`justL ≠ none`). -/
def NoDeadWrite (π : List (Action (Fin n))) : Prop :=
  ∀ i : Fin π.length, nxt π i < π.length → justL π i ≠ none

/-- **THE HEAD BOUND.**  A plan without dead writes has at most `n` chain heads (here `n` is the
number of variables; every token walk starts at one of at most `n` heads). -/
theorem heads_card_le (π : List (Action (Fin n))) (hπ : NoDeadWrite π) :
    (heads π).card ≤ n := by
  rw [card_heads_eq_card_tails]
  have hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none := by
    intro i hi h
    exact hπ i hi ((justL_eq_none_iff_justR π i).mpr h)
  have := card_terms_le π hjust
  have heq : (Finset.univ.filter (fun t : Fin π.length => justL π t = none)) =
      (Finset.univ.filter (fun t : Fin π.length => justR π t = none)) := by
    ext t; simp [justL_eq_none_iff_justR]
  rw [heq]; exact this

/-- **Token-walk length bound**: `|π| ≤ n · D` if no dead writes and all token walks are `≤ D`. -/
theorem length_le_n_mul_of_tlev (π : List (Action (Fin n))) (hπ : NoDeadWrite π) (D : ℕ)
    (hD : ∀ i, tlev π i ≤ D) : π.length ≤ n * D :=
  le_trans (length_le_heads_mul π D hD) (Nat.mul_le_mul_right _ (heads_card_le π hπ))

/-! ### Shortest plans of `NoSelf` tasks have no dead write -/

/-- Two states agreeing off `v` agree off `v` after any step not writing `v`. -/
theorem step_congr_off' {X Y : State (Fin n)} {v : Fin n} (h : ∀ u, u ≠ v → X u = Y u)
    {z : Action (Fin n)} (hz : z.eff.var ≠ v) : ∀ u, u ≠ v → step X z u = step Y z u := by
  intro u hu
  by_cases hzu : u = z.eff.var
  · subst hzu
    have h1 : step X z z.eff.var = z.eff.val := State.set_same X z.eff
    have h2 : step Y z z.eff.var = z.eff.val := State.set_same Y z.eff
    rw [h1, h2]
  · have h1 : step X z u = X u := by simpa [step] using State.set_other X z.eff (v := u) (Ne.symm hzu |>.symm)
    have h2 : step Y z u = Y u := by simpa [step] using State.set_other Y z.eff (v := u) (Ne.symm hzu |>.symm)
    rw [h1, h2]; exact h u hu

theorem run_congr_off' {X Y : State (Fin n)} {v : Fin n} (h : ∀ u, u ≠ v → X u = Y u)
    (β : List (Action (Fin n))) (hβ : ∀ z ∈ β, z.eff.var ≠ v) :
    ∀ u, u ≠ v → run X β u = run Y β u := by
  induction β generalizing X Y with
  | nil => intro u hu; exact h u hu
  | cons z t ih =>
      have hz : z.eff.var ≠ v := hβ z (by simp)
      have hβt : ∀ w ∈ t, w.eff.var ≠ v := fun w hw => hβ w (by simp [hw])
      exact ih (step_congr_off' h hz) hβt

theorem valid_of_agree_off' {T : Task (Fin n)} {X Y : State (Fin n)} {v : Fin n}
    (hXY : ∀ u, u ≠ v → X u = Y u) (β : List (Action (Fin n)))
    (hβr : ∀ z ∈ β, z.pre.var ≠ v) (hβw : ∀ z ∈ β, z.eff.var ≠ v)
    (h : T.Valid X β) : T.Valid Y β := by
  induction β generalizing X Y with
  | nil => exact trivial
  | cons z t ih =>
      obtain ⟨hmem, hsat, hrest⟩ := h
      have hzr : z.pre.var ≠ v := hβr z (by simp)
      have hzw : z.eff.var ≠ v := hβw z (by simp)
      have hβr' : ∀ w ∈ t, w.pre.var ≠ v := fun w hw => hβr w (by simp [hw])
      have hβw' : ∀ w ∈ t, w.eff.var ≠ v := fun w hw => hβw w (by simp [hw])
      have hsatY : Y.Sat z.pre := by
        show Y z.pre.var = z.pre.val
        rw [← hXY z.pre.var hzr]
        exact hsat
      exact ⟨hmem, hsatY, ih (X := step X z) (Y := step Y z)
        (step_congr_off' hXY hzw) hβr' hβw' hrest⟩

/-- **DELETION OF AN UNREAD OVERWRITTEN WRITE.**  If `a` and `b` write `v`, no step of `β` reads or
writes `v`, and `b` does not read `v` (`NoSelf`), then dropping `a` from `α ++ a :: (β ++ b :: γ)`
keeps a solving plan: the states agree off `v` until `b`, which resets `v`. -/
theorem solves_drop_overwritten_write {T : Task (Fin n)} (hNS : M2Delta.NoSelf T)
    {α β γ : List (Action (Fin n))} {a b : Action (Fin n)} {v : Fin n}
    (hsolv : T.Solves (α ++ a :: (β ++ b :: γ))) (hav : a.eff.var = v) (hbv : b.eff.var = v)
    (hβr : ∀ z ∈ β, z.pre.var ≠ v) (hβw : ∀ z ∈ β, z.eff.var ≠ v) :
    T.Solves (α ++ (β ++ b :: γ)) := by
  obtain ⟨hval, hgoal⟩ := hsolv
  rw [Bounds.valid_append] at hval
  obtain ⟨hvalα, hmem, hsat, hvalr⟩ := hval
  set s := run T.init α with hs
  have hagree : ∀ u, u ≠ v → step s a u = s u := by
    intro u hu
    have : u ≠ a.eff.var := by rw [hav]; exact hu
    simpa [step] using State.set_other s a.eff (v := u) (Ne.symm this |>.symm)
  rw [Bounds.valid_append] at hvalr
  obtain ⟨hvalβ, hvalb⟩ := hvalr
  have hvalβ' : T.Valid s β :=
    valid_of_agree_off' (X := step s a) (Y := s) hagree β hβr hβw hvalβ
  have hagree2 : ∀ u, u ≠ v → run (step s a) β u = run s β u :=
    run_congr_off' hagree β hβw
  obtain ⟨hbmem, hbsat, hvalγ⟩ := hvalb
  have hbne : b.pre.var ≠ v := by
    have := hNS b hbmem
    rw [hbv] at this; exact this
  have hbsat' : (run s β).Sat b.pre := by
    show run s β b.pre.var = b.pre.val
    rw [← hagree2 b.pre.var hbne]
    exact hbsat
  have hstate : step (run s β) b = step (run (step s a) β) b := by
    funext u
    by_cases huv : u = v
    · subst huv
      have h1 : step (run s β) b b.eff.var = b.eff.val := State.set_same _ b.eff
      have h2 : step (run (step s a) β) b b.eff.var = b.eff.val := State.set_same _ b.eff
      rw [hbv] at h1 h2
      rw [h1, h2]
    · have hne : u ≠ b.eff.var := by rw [hbv]; exact huv
      have h1 : step (run s β) b u = run s β u := by
        simpa [step] using State.set_other (run s β) b.eff (v := u) (Ne.symm hne |>.symm)
      have h2 : step (run (step s a) β) b u = run (step s a) β u := by
        simpa [step] using State.set_other (run (step s a) β) b.eff (v := u) (Ne.symm hne |>.symm)
      rw [h1, h2]; exact (hagree2 u huv).symm
  refine ⟨?_, ?_⟩
  · rw [Bounds.valid_append]
    refine ⟨hvalα, ?_⟩
    rw [Bounds.valid_append]
    refine ⟨hvalβ', hbmem, hbsat', ?_⟩
    rw [hstate]; exact hvalγ
  · have e1 : run T.init (α ++ (β ++ b :: γ)) = run (step (run s β) b) γ := by
      rw [Bounds.run_append, Bounds.run_append]; rfl
    have e2 : run T.init (α ++ a :: (β ++ b :: γ)) = run (step (run (step s a) β) b) γ := by
      rw [Bounds.run_append]
      show run (step s a) (β ++ b :: γ) = _
      rw [Bounds.run_append]; rfl
    have hrun : run T.init (α ++ (β ++ b :: γ)) = run T.init (α ++ a :: (β ++ b :: γ)) := by
      rw [e1, e2, hstate]
    rw [hrun]; exact hgoal

/-- **NO DEAD WRITES IN SHORTEST PLANS** (`NoSelf` tasks): in a shortest plan, a write followed
by another write of the same variable has a reader in between. -/
theorem noDeadWrite_of_shortest {T : Task (Fin n)} (hNS : M2Delta.NoSelf T)
    {π : List (Action (Fin n))} (hsol : T.Solves π) (hlen : π.length = minLen T) :
    NoDeadWrite π := by
  intro i hn hnone
  have hnr : ¬ ∃ k, IsReader π i k := (justL_eq_none_iff π i).mp hnone
  have hi : i.1 < π.length := i.2
  have hgt : i.1 < nxt π i := nxt_gt π i
  have hdec := eq_take_getElem_take_getElem_drop (π := π) hi hn hgt
  have hσW : ∀ c ∈ (π.drop (i.1 + 1)).take (nxt π i - (i.1 + 1)),
      c.eff.var ≠ (wvar π i) := by
    intro c hc hcv
    obtain ⟨k, h1, h2, h3⟩ := exists_index_of_mem_take_drop (j := nxt π i) hc
    have : effAt π k = some (wvar π i) := by
      show Option.map (fun a => a.eff.var) (π[k]?) = some (wvar π i)
      rw [h3]
      simp [hcv]
    exact nxt_min π i h1 h2 this
  have hσR : ∀ c ∈ (π.drop (i.1 + 1)).take (nxt π i - (i.1 + 1)),
      c.pre.var ≠ (wvar π i) := by
    intro c hc hcv
    obtain ⟨k, h1, h2, h3⟩ := exists_index_of_mem_take_drop (j := nxt π i) hc
    have : preAt π k = some (wvar π i) := by
      show Option.map (fun a => a.pre.var) (π[k]?) = some (wvar π i)
      rw [h3]
      simp [hcv]
    exact hnr ⟨k, h1, h2, this⟩
  have hbW : (π[nxt π i]'hn).eff.var = (wvar π i) := by
    have h1 := nxt_spec π i hn
    rw [effAt_getElem hn] at h1
    exact Option.some.inj h1
  have hdec' : π = π.take i.1 ++ (π[i.1]'hi) ::
      (((π.drop (i.1 + 1)).take (nxt π i - (i.1 + 1))) ++ (π[nxt π i]'hn) ::
        π.drop (nxt π i + 1)) := by
    have := hdec
    simp only [List.cons_append, List.append_assoc] at this ⊢
    exact this
  have hsolv : T.Solves (π.take i.1 ++ (π[i.1]'hi) ::
      (((π.drop (i.1 + 1)).take (nxt π i - (i.1 + 1))) ++ (π[nxt π i]'hn) ::
        π.drop (nxt π i + 1))) := by
    rw [← hdec']; exact hsol
  have hsol' := solves_drop_overwritten_write hNS hsolv rfl hbW hσR hσW
  have hle := minLen_le hsol'
  have hlen' : (π.take i.1 ++ (((π.drop (i.1 + 1)).take (nxt π i - (i.1 + 1))) ++
      (π[nxt π i]'hn) :: π.drop (nxt π i + 1))).length < π.length := by
    have := congrArg List.length hdec'
    simp only [List.length_append, List.length_cons] at this ⊢
    omega
  omega

/-! ### The bridge -/

/-- **LINEAR TOKEN WALKS GIVE `PolyPlans`.**  If, for some `c`, every shortest plan of every `NoSelf`
task (`n ≥ 2`) has all its last-reader chains of at most `c·n` steps, then `minLen ≤ c·n²` for
all tasks, hence `PolyPlans`. -/
theorem polyPlans_of_tokWalk (c : ℕ)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T →
      ∀ π : List (Action (Fin n)), T.Solves π → π.length = minLen T →
      ∀ i : Fin π.length, tlev π i ≤ c * n) :
    PolyPlans := by
  refine ⟨fun n => c * n * n + 2, ⟨c + 2, 2, fun m => ?_⟩, fun n T hT => ?_⟩
  · show c * m * m + 2 ≤ (c + 2) * (m + 1) ^ 2
    nlinarith [Nat.zero_le (c * m), Nat.zero_le m, Nat.zero_le c]
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    by_cases hn : 2 ≤ n
    · have key : ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
          minLen T ≤ n * (c * n) := by
        intro T' hNS hT'
        obtain ⟨π', hπ', hlen'⟩ := minLen_spec hT'
        rw [← hlen']
        exact length_le_n_mul_of_tlev π' (noDeadWrite_of_shortest hNS hπ' hlen') (c * n)
          (h n hn T' hNS π' hπ' hlen')
      have hmin : minLen T ≤ n * (c * n) :=
        (M6SelfFree.classMax_selfFree hn (n * (c * n))).mpr key T hT
      show π.length ≤ c * n * n + 2
      calc π.length = minLen T := hlen
        _ ≤ n * (c * n) := hmin
        _ = c * n * n := by ring
        _ ≤ c * n * n + 2 := Nat.le_add_right _ _
    · have hb := ClassMax.minLen_le_two_pow_sub_one T hT
      have hn1 : n ≤ 1 := by omega
      have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
      show π.length ≤ c * n * n + 2
      omega

/-- **Polynomial version.**  Token walks bounded by any polynomial `q n` on some shortest plan of
every solvable `NoSelf` task give `PolyPlans` (`minLen ≤ n · q n`).  The linear form
`polyPlans_of_tokWalk` has a false hypothesis: two-goal tasks with `minLen = n(n+1)/2` (`TwoGoalAll`,
`TwoGoal10`) have at most two tokens, so some walk is quadratic. -/
theorem polyPlans_of_tokWalk_poly (q : ℕ → ℕ) (hq : IsPoly q)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable →
      ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
        ∀ i : Fin π.length, tlev π i ≤ q n) :
    PolyPlans := by
  obtain ⟨A, k, hA⟩ := hq
  refine ⟨fun n => n * q n + 2, ⟨A + 2, k + 1, fun m => ?_⟩, fun n T hT => ?_⟩
  · show m * q m + 2 ≤ (A + 2) * (m + 1) ^ (k + 1)
    have hm : q m ≤ A * (m + 1) ^ k := hA m
    have hk : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have e : (m + 1) ^ (k + 1) = (m + 1) ^ k * (m + 1) := by ring
    have h1 : m * q m ≤ (m + 1) * (A * (m + 1) ^ k) := Nat.mul_le_mul (by omega) hm
    have h2 : 2 ≤ 2 * (m + 1) ^ (k + 1) := by rw [e]; nlinarith
    calc m * q m + 2 ≤ A * (m + 1) ^ (k + 1) + 2 * (m + 1) ^ (k + 1) := by
          have : (m + 1) * (A * (m + 1) ^ k) = A * (m + 1) ^ (k + 1) := by rw [e]; ring
          omega
      _ = (A + 2) * (m + 1) ^ (k + 1) := by ring
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    by_cases hn : 2 ≤ n
    · have key : ∀ T : Task (Fin n), M2Delta.NoSelf T → T.Solvable → minLen T ≤ n * q n := by
        intro T' hNS hT'
        obtain ⟨π', hπ', hlen', hb⟩ := h n hn T' hNS hT'
        rw [← hlen']
        exact length_le_n_mul_of_tlev π' (noDeadWrite_of_shortest hNS hπ' hlen') (q n) hb
      have hmin : minLen T ≤ n * q n := (M6SelfFree.classMax_selfFree hn (n * q n)).mpr key T hT
      show π.length ≤ n * q n + 2
      omega
    · have hb := ClassMax.minLen_le_two_pow_sub_one T hT
      have hn1 : n ≤ 1 := by omega
      have h2 : 2 ^ n ≤ 2 := Nat.pow_le_pow_right (by omega) hn1
      show π.length ≤ n * q n + 2
      omega

end TokWalk

end Strips11
