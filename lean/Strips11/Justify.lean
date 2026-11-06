/-
JUSTIFICATION PATHS: the depth reduction for STRIPS-1-1.

This file machine-checks the reduction

    (bounded justification depth)  =>  PolyPlans

i.e. item (F2) of HANDOFF addendum 133.  The content, for a *shortest* plan `π` of a task:

* every step of `π` writes exactly one variable, so `π` has an index type `Fin π.length`;
* let `nxt i` be the first index `> i` writing the variable that step `i` writes (`π.length` if
  there is none).  **Pair deletion** (`no_irrelevant_block`, from `Strips11/Reloc.lean`, in its
  index form here) says: in a shortest plan, between `i` and `nxt i` some step reads the variable
  written at `i`.  Hence the *justification map*

      r i  =  the FIRST index k with  i < k < nxt i  and  π k reads the variable that step i writes

  is defined for every step that has a next write;
* `r` is injective and `r i > i`; the steps therefore split into `r`-chains, which are finite
  paths.  The chains are indexed by the steps that have no successor, and those inject into the
  set of variables written.  Hence

      #chains <= #(variables written) <= n,
      π.length = sum over chains of (chain length) <= n * (depth of π),

  where the depth is the longest chain;
* consequently a polynomial bound on the justification depth of shortest plans implies
  `Witness.PolyPlans` and hence `InNP` of plan existence for STRIPS-1-1.
-/
import Strips11.Reloc
import Strips11.Rounds

namespace Strips11

open Classical
open Strips11.Witness

namespace Justify

variable {n : ℕ}

/-! ### Purely list-theoretic preparation -/

/-- Splitting a list at two indices in the middle. -/
theorem eq_take_getElem_take_getElem_drop {α : Type*} {π : List α} {i j : ℕ}
    (hi : i < π.length) (hj : j < π.length) (hij : i < j) :
    π = π.take i ++ π[i] :: (π.drop (i + 1)).take (j - (i + 1)) ++ π[j] :: π.drop (j + 1) := by
  have hA : π = π.take i ++ π[i] :: π.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]
    exact (List.take_append_drop i π).symm
  have hlen : j - (i + 1) < (π.drop (i + 1)).length := by
    rw [List.length_drop]; omega
  have hB : π.drop (i + 1) =
      (π.drop (i + 1)).take (j - (i + 1)) ++ π[j] :: π.drop (j + 1) := by
    have h1 : (π.drop (i + 1))[j - (i + 1)]'hlen = π[j]'hj := by
      rw [List.getElem_drop]; congr 1; omega
    have h2 : (π.drop (i + 1)).drop (j - (i + 1)) =
        (π.drop (i + 1))[j - (i + 1)]'hlen ::
          (π.drop (i + 1)).drop (j - (i + 1) + 1) :=
      List.drop_eq_getElem_cons hlen
    have h3 : (π.drop (i + 1)).drop (j - (i + 1) + 1) = π.drop (j + 1) := by
      rw [List.drop_drop]; congr 1; omega
    calc π.drop (i + 1)
        = (π.drop (i + 1)).take (j - (i + 1)) ++ (π.drop (i + 1)).drop (j - (i + 1)) :=
          (List.take_append_drop _ _).symm
      _ = (π.drop (i + 1)).take (j - (i + 1)) ++
            ((π.drop (i + 1))[j - (i + 1)]'hlen ::
              (π.drop (i + 1)).drop (j - (i + 1) + 1)) :=
          congrArg (fun x => (π.drop (i + 1)).take (j - (i + 1)) ++ x) h2
      _ = (π.drop (i + 1)).take (j - (i + 1)) ++ (π[j]'hj :: π.drop (j + 1)) := by
          rw [h1, h3]
  calc π = π.take i ++ π[i] :: π.drop (i + 1) := hA
    _ = π.take i ++ π[i] ::
          ((π.drop (i + 1)).take (j - (i + 1)) ++ π[j] :: π.drop (j + 1)) :=
        congrArg (fun x => π.take i ++ π[i] :: x) hB
    _ = π.take i ++ π[i] :: (π.drop (i + 1)).take (j - (i + 1)) ++ π[j] :: π.drop (j + 1) := by
        simp only [List.cons_append, List.append_assoc]

/-- An element of the middle chunk sits at an index strictly between the two cut points. -/
theorem exists_index_of_mem_take_drop {α : Type*} {π : List α} {i j : ℕ} {c : α}
    (hc : c ∈ (π.drop (i + 1)).take (j - (i + 1))) :
    ∃ k, i < k ∧ k < j ∧ π[k]? = some c := by
  obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.mp hc
  have hm' : m < (π.drop (i + 1)).length := by
    rw [List.length_take] at hm; omega
  have hlen : i + 1 + m < π.length := by
    rw [List.length_drop] at hm'
    omega
  have hlt : i + 1 + m < j := by
    rw [List.length_take, List.length_drop] at hm; omega
  refine ⟨i + 1 + m, by omega, hlt, ?_⟩
  rw [List.getElem?_eq_getElem hlen, ← hme,
    List.getElem_take (h := hm), List.getElem_drop (h := hm')]

/-! ### The next write of a variable -/

/-- The variable written by the step at index `j` (none if `j` is past the end). -/
def effAt (π : List (Action (Fin n))) (j : ℕ) : Option (Fin n) := (π[j]?).map (fun a => a.eff.var)

/-- The variable read by the step at index `j` (none if `j` is past the end). -/
def preAt (π : List (Action (Fin n))) (j : ℕ) : Option (Fin n) := (π[j]?).map (fun a => a.pre.var)

theorem effAt_getElem {π : List (Action (Fin n))} {j : ℕ} (h : j < π.length) :
    effAt π j = some (π[j]'h).eff.var := by
  simp [effAt, List.getElem?_eq_getElem h]

theorem preAt_getElem {π : List (Action (Fin n))} {j : ℕ} (h : j < π.length) :
    preAt π j = some (π[j]'h).pre.var := by
  simp [preAt, List.getElem?_eq_getElem h]

/-- The variable written by the step at `i` (junk-free form of `effAt`). -/
def wvar (π : List (Action (Fin n))) (i : Fin π.length) : Fin n := (π[i.1]'i.2).eff.var

/-- The variable read by the step at `i` (junk-free form of `preAt`). -/
def rvar (π : List (Action (Fin n))) (i : Fin π.length) : Fin n := (π[i.1]'i.2).pre.var

theorem lt_length_of_effAt {π : List (Action (Fin n))} {j : ℕ} {v : Fin n}
    (h : effAt π j = some v) : j < π.length := by
  unfold effAt at h
  obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp h
  exact (List.getElem?_eq_some_iff.mp ha).choose

theorem lt_length_of_preAt {π : List (Action (Fin n))} {j : ℕ} {v : Fin n}
    (h : preAt π j = some v) : j < π.length := by
  unfold preAt at h
  obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp h
  exact (List.getElem?_eq_some_iff.mp ha).choose

/-- The index of the next step after `i` that writes the same variable as the step at `i`;
`π.length` if there is no such step. -/
noncomputable def nxt (π : List (Action (Fin n))) (i : Fin π.length) : ℕ :=
  if h : ∃ j, i.1 < j ∧ effAt π j = some (wvar π i) then Nat.find h else π.length

theorem nxt_le (π : List (Action (Fin n))) (i : Fin π.length) : nxt π i ≤ π.length := by
  unfold nxt
  split_ifs with h
  · exact le_of_lt (lt_length_of_effAt (Nat.find_spec h).2)
  · exact le_rfl

theorem nxt_lt_iff (π : List (Action (Fin n))) (i : Fin π.length) :
    nxt π i < π.length ↔ ∃ j, i.1 < j ∧ effAt π j = some (wvar π i) := by
  by_cases h : ∃ j, i.1 < j ∧ effAt π j = some (wvar π i)
  · rw [nxt, dif_pos h]
    exact ⟨fun _ => h, fun _ => lt_length_of_effAt (Nat.find_spec h).2⟩
  · rw [nxt, dif_neg h]
    exact ⟨fun hc => absurd hc (lt_irrefl _), fun hh => absurd hh h⟩

theorem nxt_spec (π : List (Action (Fin n))) (i : Fin π.length) (h : nxt π i < π.length) :
    effAt π (nxt π i) = some (wvar π i) := by
  have h' : ∃ j, i.1 < j ∧ effAt π j = some (wvar π i) := (nxt_lt_iff π i).mp h
  rw [nxt, dif_pos h']
  exact (Nat.find_spec h').2

theorem nxt_min (π : List (Action (Fin n))) (i : Fin π.length) {k : ℕ}
    (h1 : i.1 < k) (h2 : k < nxt π i) : effAt π k ≠ some (wvar π i) := by
  intro hcon
  have hex : ∃ j, i.1 < j ∧ effAt π j = some (wvar π i) := ⟨k, h1, hcon⟩
  have hle := Nat.find_min' hex ⟨h1, hcon⟩
  rw [nxt, dif_pos hex] at h2
  omega

theorem nxt_le_of (π : List (Action (Fin n))) (i : Fin π.length) {j : ℕ}
    (h1 : i.1 < j) (h2 : effAt π j = some (wvar π i)) : nxt π i ≤ j := by
  have hex : ∃ j, i.1 < j ∧ effAt π j = some (wvar π i) := ⟨j, h1, h2⟩
  rw [nxt, dif_pos hex]
  exact Nat.find_min' _ ⟨h1, h2⟩

/-- Choice-free form of `nxt_le_of`, with the written variable left as an `Option`. -/
theorem nxt_le_of_eff (π : List (Action (Fin n))) (i : Fin π.length) {j : ℕ}
    (h1 : i.1 < j) (h2 : effAt π j = effAt π i.1) : nxt π i ≤ j := by
  refine nxt_le_of π i h1 ?_
  rw [h2]
  exact effAt_getElem i.2
/-- The next write of the variable written at `i` is after `i`. -/
theorem nxt_gt (π : List (Action (Fin n))) (i : Fin π.length) : i.1 < nxt π i := by
  by_cases h : ∃ j, i.1 < j ∧ effAt π j = some (wvar π i)
  · rw [nxt, dif_pos h]
    exact (Nat.find_spec h).1
  · rw [nxt, dif_neg h]
    exact i.2

/-! ### Pair deletion in index form (F1) -/

/-- **F1, index form.**  In a plan that is shortest among the plans with at most `R` relocations
and that is free of no-op steps, two consecutive writes of a variable `v` have a step between them
that **reads** `v`.  This is `no_irrelevant_block` with the block written out by indices. -/
theorem exists_read_between {T : Task (Fin n)} {R : ℕ} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hR : relocCount π ≤ R)
    (hmin : ∀ π' : List (Action (Fin n)), T.Solves π' → relocCount π' ≤ R →
      π.length ≤ π'.length)
    (hnoop : NoOpFree T.init π) {i : Fin π.length} (hn : nxt π i < π.length) :
    ∃ k : Fin π.length, i.1 < k.1 ∧ k.1 < nxt π i ∧ preAt π k.1 = some (wvar π i) := by
  by_contra hcon
  have hcon' : ∀ k : Fin π.length, i.1 < k.1 → k.1 < nxt π i →
      preAt π k.1 ≠ some (wvar π i) :=
    fun k h1 h2 h3 => hcon ⟨k, h1, h2, h3⟩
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
    have hk : k < π.length := (List.getElem?_eq_some_iff.mp h3).choose
    have : preAt π k = some (wvar π i) := by
      show Option.map (fun a => a.pre.var) (π[k]?) = some (wvar π i)
      rw [h3]
      simp [hcv]
    exact hcon' ⟨k, hk⟩ h1 h2 this
  have hbW : (π[nxt π i]'hn).eff.var = (wvar π i) := by
    have h1 := nxt_spec π i hn
    rw [effAt_getElem hn] at h1
    exact Option.some.inj h1
  exact no_irrelevant_block hsol hR hmin hnoop hdec rfl hbW hσW hσR

/-! ### The justification map -/

/-- **The justification map.**  For a step `i` whose variable is written again, `justR π i` is the
first later step that reads the variable written at `i` before the next write of that variable
(F1 guarantees that such a step exists in a shortest plan; the definition falls back to `none`). -/
noncomputable def justR (π : List (Action (Fin n))) (i : Fin π.length) : Option (Fin π.length) :=
  if h : ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i) then
    some ⟨Nat.find h, by
      have h1 := (Nat.find_spec h).2.1
      have h2 := nxt_le π i
      omega⟩
  else none

theorem justR_spec {π : List (Action (Fin n))} {i j : Fin π.length}
    (h : justR π i = some j) :
    i.1 < j.1 ∧ j.1 < nxt π i ∧ preAt π j.1 = some (wvar π i) := by
  unfold justR at h
  split_ifs at h with hh
  rw [Option.some.injEq] at h
  subst h
  exact Nat.find_spec hh

theorem justR_isSome {π : List (Action (Fin n))} {i : Fin π.length}
    (h : ∃ k, i.1 < k ∧ k < nxt π i ∧ preAt π k = some (wvar π i)) :
    (justR π i).isSome := by
  rw [justR, dif_pos h]
  rfl

/-- **The justification map is injective**: a step `c` is the witness of at most one write, namely
of the write of the variable that `c` reads. -/
theorem justR_inj {π : List (Action (Fin n))} {i i' j : Fin π.length}
    (h : justR π i = some j) (h' : justR π i' = some j) : i = i' := by
  obtain ⟨h1, h2, h3⟩ := justR_spec h
  obtain ⟨h1', h2', h3'⟩ := justR_spec h'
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

/-! ### The justification chains

`justR` is an injective map that moves strictly to the right, so its orbits are finite paths.
`rIter π k i` is the `k`-th element of the chain through `i`, and `lev π i` is the length of the
chain that starts at `i`. -/

/-- The `k`-th iterate of the justification map. -/
noncomputable def rIter (π : List (Action (Fin n))) : ℕ → Fin π.length → Option (Fin π.length)
  | 0, i => some i
  | k + 1, i => (rIter π k i).bind (justR π)

theorem rIter_zero (π : List (Action (Fin n))) (i : Fin π.length) :
    rIter π 0 i = some i := rfl

theorem rIter_succ (π : List (Action (Fin n))) (k : ℕ) (i : Fin π.length) :
    rIter π (k + 1) i = (rIter π k i).bind (justR π) := rfl

theorem rIter_one (π : List (Action (Fin n))) (i : Fin π.length) :
    rIter π 1 i = justR π i := by
  rw [rIter_succ, rIter_zero]
  rfl

theorem rIter_add (π : List (Action (Fin n))) (a : ℕ) :
    ∀ (b : ℕ) (i : Fin π.length),
      rIter π (a + b) i = (rIter π a i).bind (rIter π b) := by
  intro b
  induction b with
  | zero =>
      intro i
      have h0 : rIter π 0 = (some : Fin π.length → Option (Fin π.length)) := by
        funext j; rfl
      rw [Nat.add_zero, h0]
      cases rIter π a i with
      | none => rfl
      | some x => rfl
  | succ b ih =>
      intro i
      calc rIter π (a + (b + 1)) i = rIter π (a + b + 1) i := by rw [Nat.add_succ]
        _ = (rIter π (a + b) i).bind (justR π) := rIter_succ π (a + b) i
        _ = ((rIter π a i).bind (rIter π b)).bind (justR π) := by rw [ih]
        _ = (rIter π a i).bind (fun x => (rIter π b x).bind (justR π)) :=
            Option.bind_assoc _ _ _
        _ = (rIter π a i).bind (rIter π (b + 1)) := by
            congr 1

theorem rIter_add_one (π : List (Action (Fin n))) (k : ℕ) (i : Fin π.length) :
    rIter π (k + 1) i = rIter π (1 + k) i := by rw [Nat.add_comm]

/-- The iterates move strictly to the right. -/
theorem rIter_le (π : List (Action (Fin n))) :
    ∀ (k : ℕ) {i j : Fin π.length}, rIter π k i = some j → i.1 + k ≤ j.1 := by
  intro k
  induction k with
  | zero =>
      intro i j h
      rw [rIter_zero, Option.some.injEq] at h
      subst h
      omega
  | succ k ih =>
      intro i j h
      rw [rIter_succ] at h
      obtain ⟨a, ha, hja⟩ := Option.bind_eq_some_iff.mp h
      have h1 := ih ha
      have h2 := (justR_spec hja).1
      omega

theorem exists_rIter_none (π : List (Action (Fin n))) (i : Fin π.length) :
    ∃ k, rIter π k i = none := by
  refine ⟨π.length + 1, ?_⟩
  cases h : rIter π (π.length + 1) i with
  | none => rfl
  | some j => exact absurd (rIter_le (π := π) (π.length + 1) h) (by omega)

/-- **The level of a step**: the length of the justification chain that starts at it. -/
noncomputable def lev (π : List (Action (Fin n))) (i : Fin π.length) : ℕ :=
  Nat.find (exists_rIter_none π i)

theorem lev_spec (π : List (Action (Fin n))) (i : Fin π.length) :
    rIter π (lev π i) i = none := Nat.find_spec (exists_rIter_none π i)

theorem lev_min (π : List (Action (Fin n))) (i : Fin π.length) {k : ℕ}
    (h : k < lev π i) : rIter π k i ≠ none := Nat.find_min (exists_rIter_none π i) h

theorem lev_pos (π : List (Action (Fin n))) (i : Fin π.length) : 1 ≤ lev π i := by
  cases h : lev π i with
  | zero =>
      have hspec := lev_spec π i
      rw [h, rIter_zero] at hspec
      exact absurd hspec (by simp)
  | succ k => omega

/-- **The recursion that defines the chain**: the level of a step is one more than the level of its
justification witness. -/
theorem lev_succ {π : List (Action (Fin n))} {i j : Fin π.length}
    (h : justR π i = some j) : lev π i = lev π j + 1 := by
  have hshift : ∀ n : ℕ, rIter π (n + 1) i = rIter π n j := by
    intro n
    rw [Nat.add_comm, rIter_add, rIter_one, h]
    rfl
  have hH : rIter π (lev π j + 1) i = none := by
    rw [hshift]; exact lev_spec π j
  rw [lev, Nat.find_eq_iff (exists_rIter_none π i)]
  refine ⟨hH, ?_⟩
  intro n hn hcon
  match n with
  | 0 => rw [rIter_zero] at hcon; exact absurd hcon (by simp)
  | m + 1 =>
      rw [hshift] at hcon
      exact lev_min π j (by omega) hcon

/-- **The chain starting at a step of level `k + 1` ends at a step with no witness.** -/
theorem exists_term_iter (π : List (Action (Fin n))) :
    ∀ (k : ℕ) (i : Fin π.length), lev π i = k + 1 →
      ∃ t : Fin π.length, rIter π k i = some t ∧ justR π t = none := by
  intro k i hk
  have hk' : k < lev π i := by omega
  cases hc : rIter π k i with
  | none => exact absurd hc (lev_min π i hk')
  | some t =>
      refine ⟨t, rfl, ?_⟩
      have h1 : rIter π (k + 1) i = justR π t := by
        rw [rIter_succ, hc]; rfl
      have h2 : rIter π (k + 1) i = none := by
        rw [show k + 1 = lev π i by omega]; exact lev_spec π i
      rw [h1] at h2
      exact h2

/-- The iterates of the justification map are injective. -/
theorem rIter_inj (π : List (Action (Fin n))) :
    ∀ (k : ℕ) {i i' t : Fin π.length},
      rIter π k i = some t → rIter π k i' = some t → i = i' := by
  intro k
  induction k with
  | zero =>
      intro i i' t h1 h2
      rw [rIter_zero, Option.some.injEq] at h1 h2
      rw [h1, h2]
  | succ k ih =>
      intro i i' t h1 h2
      rw [rIter_succ] at h1 h2
      obtain ⟨a, ha, hja⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨b, hb, hjb⟩ := Option.bind_eq_some_iff.mp h2
      have hab : a = b := justR_inj hja hjb
      subst hab
      exact ih ha hb

/-! ### Counting the chains -/

/-- **Chains of a fixed length inject into the terminal steps**: the step reached after `k` steps
of the chain determines the chain, because `rIter` is injective. -/
theorem card_level_le_terms (π : List (Action (Fin n))) (k : ℕ) :
    (Finset.univ.filter (fun i : Fin π.length => lev π i = k + 1)).card ≤
      (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun i : Fin π.length =>
      if h : lev π i = k + 1 then (exists_term_iter π k i h).choose else i) ?_ ?_
  · intro i hi
    have hi' : lev π i = k + 1 := by simpa using hi
    show (if h : lev π i = k + 1 then (exists_term_iter π k i h).choose else i) ∈
      Finset.univ.filter (fun t : Fin π.length => justR π t = none)
    rw [dif_pos hi']
    simpa using (exists_term_iter π k i hi').choose_spec.2
  · intro i hi i' hi' heq
    have h1 : lev π i = k + 1 := by simpa using hi
    have h2 : lev π i' = k + 1 := by simpa using hi'
    have e1 : (if h : lev π i = k + 1 then (exists_term_iter π k i h).choose else i)
        = (exists_term_iter π k i h1).choose := dif_pos h1
    have e2 : (if h : lev π i' = k + 1 then (exists_term_iter π k i' h).choose else i')
        = (exists_term_iter π k i' h2).choose := dif_pos h2
    beta_reduce at heq
    rw [e1, e2] at heq
    have s1 := (exists_term_iter π k i h1).choose_spec.1
    have s2 := (exists_term_iter π k i' h2).choose_spec.1
    rw [heq] at s1
    exact rIter_inj π k s1 s2

/-- **The plan splits by level.** -/
theorem card_eq_sum_lev (π : List (Action (Fin n))) (D : ℕ) (hD : ∀ i, lev π i ≤ D) :
    π.length = ∑ k ∈ Finset.Icc 1 D,
      (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card := by
  have hmaps : Set.MapsTo (lev π) (↑(Finset.univ : Finset (Fin π.length)))
      ↑(Finset.Icc 1 D) := by
    intro i _
    exact Finset.mem_Icc.mpr ⟨lev_pos π i, hD i⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := lev π) hmaps
  simpa using h

/-- **Terminal steps inject into written variables**, hence there are at most `n` of them. -/
theorem card_terms_le (π : List (Action (Fin n)))
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ n := by
  have key : ∀ t : Fin π.length, justR π t = none → nxt π t = π.length := by
    intro t ht
    by_contra hne
    have hlt : nxt π t < π.length := by have := nxt_le π t; omega
    exact hjust t hlt ht
  have hmain : (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card
      ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn (fun t : Fin π.length => wvar π t) ?_ ?_
    · intro t _; exact Finset.mem_univ _
    · intro t ht t' ht' heq
      have hnt : nxt π t = π.length := key t (by simpa using ht)
      have hnt' : nxt π t' = π.length := key t' (by simpa using ht')
      have heff : effAt π t.1 = effAt π t'.1 := by
        rw [effAt_getElem t.2, effAt_getElem t'.2]
        exact congrArg some heq
      rcases lt_trichotomy t.1 t'.1 with hlt | heq' | hgt
      · have hle := nxt_le_of_eff π t hlt heff.symm
        omega
      · exact Fin.ext heq'
      · have hle := nxt_le_of_eff π t' hgt heff
        omega
  simpa using hmain

/-- **The variables written by the plan.** -/
def written (π : List (Action (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun v => 0 < (π.filter (fun a => a.eff.var = v)).length)

theorem card_written_le (π : List (Action (Fin n))) : (written π).card ≤ n := by
  have h : (written π).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (by
    intro v _; exact Finset.mem_univ v)
  simpa using h

/-- **Terminal steps inject into the set of written variables** (the exact form: a terminal is the
last write of its own variable). -/
theorem card_terms_le_written (π : List (Action (Fin n)))
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card ≤ (written π).card := by
  have key : ∀ t : Fin π.length, justR π t = none → nxt π t = π.length := by
    intro t ht
    by_contra hne
    have hlt : nxt π t < π.length := by have := nxt_le π t; omega
    exact hjust t hlt ht
  refine Finset.card_le_card_of_injOn (fun t : Fin π.length => wvar π t) ?_ ?_
  · intro t _
    show wvar π t ∈ written π
    have hmem : (π[t.1]'t.2) ∈ π.filter (fun a => a.eff.var = wvar π t) :=
      List.mem_filter.mpr ⟨List.getElem_mem t.2, by simp [wvar]⟩
    simp only [written, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : π.filter (fun a => a.eff.var = wvar π t) ≠ [] := by
      intro h
      rw [h] at hmem
      simp at hmem
    exact List.length_pos_iff.mpr hne
  · intro t ht t' ht' heq
    have hnt : nxt π t = π.length := key t (by simpa using ht)
    have hnt' : nxt π t' = π.length := key t' (by simpa using ht')
    have heff : effAt π t.1 = effAt π t'.1 := by
      rw [effAt_getElem t.2, effAt_getElem t'.2]
      exact congrArg some heq
    rcases lt_trichotomy t.1 t'.1 with hlt | heq' | hgt
    · have hle := nxt_le_of_eff π t hlt heff.symm
      omega
    · exact Fin.ext heq'
    · have hle := nxt_le_of_eff π t' hgt heff
      omega

/-- **Sanity check on the level**: a chain uses indices that strictly increase, so its length is
bounded by the number of steps from its first step to the end. -/
theorem lev_le_length (π : List (Action (Fin n))) (i : Fin π.length) :
    lev π i ≤ π.length - i.1 := by
  have hk : lev π i = (lev π i - 1) + 1 := by have := lev_pos π i; omega
  obtain ⟨t, ht, _⟩ := exists_term_iter π (lev π i - 1) i hk
  have h1 := rIter_le (π := π) (lev π i - 1) ht
  omega

/-- The justification depth of a plan: the length of its longest justification chain. -/
noncomputable def depth (π : List (Action (Fin n))) : ℕ := Finset.univ.sup (lev π)

theorem lev_le_depth (π : List (Action (Fin n))) (i : Fin π.length) : lev π i ≤ depth π :=
  Finset.le_sup (Finset.mem_univ i)

/-- The depth of a plan is at most its length. -/
theorem depth_le_length (π : List (Action (Fin n))) : depth π ≤ π.length := by
  refine Finset.sup_le (fun i _ => ?_)
  have h := lev_le_length π i
  omega

/-- A nonempty plan has depth at least one. -/
theorem one_le_depth (π : List (Action (Fin n))) (h : 0 < π.length) : 1 ≤ depth π :=
  le_trans (lev_pos π ⟨0, h⟩) (lev_le_depth π _)

/-- **THE DEPTH BOUND.**  In a plan in which every write that is followed by another write of the
same variable has a justification witness, the length is at most `n` times the justification
depth.  Together with `exists_shortest_justified` this reduces `PolyPlans` to a bound on the
depth. -/
theorem length_le_n_mul_depth (π : List (Action (Fin n)))
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    π.length ≤ n * depth π := by
  have hD : ∀ i, lev π i ≤ depth π := lev_le_depth π
  rw [card_eq_sum_lev π (depth π) hD]
  have hstep : ∀ k ∈ Finset.Icc 1 (depth π),
      (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card ≤
        (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']
    exact card_level_le_terms π (k - 1)
  calc ∑ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card
      ≤ ∑ _k ∈ Finset.Icc 1 (depth π),
          (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card :=
        Finset.sum_le_sum hstep
    _ = depth π * (Finset.univ.filter (fun t : Fin π.length => justR π t = none)).card := by
        rw [Finset.sum_const, smul_eq_mul]
        congr 1
        rw [Nat.card_Icc]
        omega
    _ ≤ depth π * n := Nat.mul_le_mul_left _ (card_terms_le π hjust)
    _ = n * depth π := Nat.mul_comm _ _

/-- **THE SHARP DEPTH BOUND (F2).**  The plan length is at most the number of *variables written*
times the justification depth -- the form that makes `#chains <= #(variables written)` explicit. -/
theorem length_le_written_mul_depth (π : List (Action (Fin n)))
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    π.length ≤ (written π).card * depth π := by
  have hD : ∀ i, lev π i ≤ depth π := lev_le_depth π
  rw [card_eq_sum_lev π (depth π) hD]
  have hstep : ∀ k ∈ Finset.Icc 1 (depth π),
      (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card ≤ (written π).card := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']
    exact le_trans (card_level_le_terms π (k - 1)) (card_terms_le_written π hjust)
  calc ∑ k ∈ Finset.Icc 1 (depth π),
        (Finset.univ.filter (fun i : Fin π.length => lev π i = k)).card
      ≤ ∑ _k ∈ Finset.Icc 1 (depth π), (written π).card := Finset.sum_le_sum hstep
    _ = depth π * (written π).card := by
        rw [Finset.sum_const, smul_eq_mul]
        congr 1
        rw [Nat.card_Icc]
        omega
    _ = (written π).card * depth π := Nat.mul_comm _ _

/-! ### From depth to plan length -/

/-- **Every solvable task has a shortest plan with a justification witness for every write that is
followed by another write of the same variable.** -/
theorem exists_shortest_justified (T : Task (Fin n)) (hT : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
      ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none := by
  obtain ⟨π₀, hπ₀, _hlen₀⟩ := minLen_spec hT
  obtain ⟨π, hsol, hR, hmin, hnoop⟩ :=
    exists_min_noOpFree T (relocCount π₀) ⟨π₀, hπ₀, le_rfl⟩
  have hlen : π.length = minLen T := by
    have h1 : minLen T ≤ π.length := minLen_le hsol
    have h2 : π.length ≤ π₀.length := hmin π₀ hπ₀ le_rfl
    omega
  refine ⟨π, hsol, hlen, fun i hn hj => ?_⟩
  obtain ⟨k, h1, h2, h3⟩ := exists_read_between hsol hR hmin hnoop hn
  have hex : ∃ m, i.1 < m ∧ m < nxt π i ∧ preAt π m = some (wvar π i) :=
    ⟨k.1, h1, h2, h3⟩
  have hsome : (justR π i).isSome := justR_isSome hex
  rw [hj] at hsome
  exact absurd hsome (by simp)

theorem exists_justified_depth (T : Task (Fin n)) (h : T.Solvable) :
    ∃ d, ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
      (∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) ∧ depth π = d := by
  obtain ⟨π, h1, h2, h3⟩ := exists_shortest_justified T h
  exact ⟨depth π, π, h1, h2, h3, rfl⟩

/-- **The justification depth of a task**: the least depth of a shortest plan in which every write
has a witness.  (`0` for an unsolvable task, where the notion is vacuous.) -/
noncomputable def justDepth (T : Task (Fin n)) : ℕ :=
  if h : T.Solvable then Nat.find (exists_justified_depth T h) else 0

theorem justDepth_spec (T : Task (Fin n)) (h : T.Solvable) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧ π.length = minLen T ∧
      (∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) ∧ depth π = justDepth T := by
  have hspec := Nat.find_spec (exists_justified_depth T h)
  rw [justDepth, dif_pos h]
  exact hspec

/-- **The shortest plan is at most `n` times the justification depth of the task.** -/
theorem minLen_le_n_mul_justDepth (T : Task (Fin n)) (hT : T.Solvable) :
    minLen T ≤ n * justDepth T := by
  obtain ⟨π, _hsol, hlen, hjust, hdep⟩ := justDepth_spec T hT
  have h1 := length_le_n_mul_depth π hjust
  rw [hdep] at h1
  omega

/-- **The depth hypothesis, linear form**: every solvable `n`-variable task has a shortest plan
with witness for every write and justification depth at most `C * (n + 1)`. -/
def DepthBound (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → justDepth T ≤ C * (n + 1)

/-- **The depth hypothesis, polynomial form.** -/
def PolyDepth : Prop :=
  ∃ q : ℕ → ℕ, IsPoly q ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → justDepth T ≤ q n

theorem polyDepth_of_depthBound (C : ℕ) (h : DepthBound C) : PolyDepth :=
  ⟨fun m => C * (m + 1), ⟨C, 1, fun m => by rw [pow_one]⟩, fun n T hT => h n T hT⟩

/-- **Bounded justification depth gives a polynomial plan length** (hence `PolyPlans`). -/
theorem polyPlans_of_polyDepth (h : PolyDepth) : PolyPlans := by
  obtain ⟨q, hq, hd⟩ := h
  obtain ⟨C, k, hC⟩ := hq
  refine ⟨fun m => (m + 1) * (C * (m + 1) ^ k),
    ⟨C, k + 1, fun m => ?_⟩, fun n T hT => ?_⟩
  · show (m + 1) * (C * (m + 1) ^ k) ≤ C * (m + 1) ^ (k + 1)
    rw [pow_succ']
    exact le_of_eq (by ring)
  · obtain ⟨π, hsol, hlen, _hjust, _hdep⟩ := justDepth_spec T hT
    refine ⟨π, hsol, ?_⟩
    calc π.length = minLen T := hlen
      _ ≤ n * justDepth T := minLen_le_n_mul_justDepth T hT
      _ ≤ n * q n := Nat.mul_le_mul_left _ (hd n T hT)
      _ ≤ (n + 1) * (C * (n + 1) ^ k) := by
          have h4 : q n ≤ C * (n + 1) ^ k := hC n
          calc n * q n ≤ n * (C * (n + 1) ^ k) := Nat.mul_le_mul_left _ h4
            _ ≤ (n + 1) * (C * (n + 1) ^ k) := Nat.mul_le_mul_right _ (Nat.le_succ n)

/-- **Bounded justification depth settles the small-solution question.** -/
theorem polyPlans_of_depthBound (C : ℕ) (h : DepthBound C) : PolyPlans :=
  polyPlans_of_polyDepth (polyDepth_of_depthBound C h)

/-- **STRIPS-1-1 is in NP if the justification depth is linear.** -/
theorem inNP_of_depthBound (C : ℕ) (h : DepthBound C) :
    InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  inNP_of_polyPlans (polyPlans_of_depthBound C h)

/-! ### The audit -/

#check @length_le_n_mul_depth
#check @minLen_le_n_mul_justDepth
#check @DepthBound
#check @PolyDepth
#check @polyPlans_of_depthBound
#check @inNP_of_depthBound

#print axioms exists_read_between
#print axioms justR_inj
#print axioms exists_shortest_justified
#print axioms card_level_le_terms
#print axioms card_terms_le
#print axioms length_le_n_mul_depth
#print axioms length_le_written_mul_depth
#print axioms card_terms_le_written
#print axioms lev_le_length
#print axioms depth_le_length
#check @length_le_written_mul_depth
#print axioms minLen_le_n_mul_justDepth
#print axioms polyPlans_of_depthBound
#print axioms inNP_of_depthBound

/-! ### Consecutive steps of a chain write different variables -/

/-- Adjacent steps of a justification chain write **different** variables: the witness of `i` lies
strictly before the next write of the variable written at `i`. -/
theorem justR_wvar_ne {π : List (Action (Fin n))} {i j : Fin π.length}
    (h : justR π i = some j) : wvar π j ≠ wvar π i := by
  intro heq
  obtain ⟨h1, h2, _⟩ := justR_spec h
  have h3 : effAt π j.1 = some (wvar π i) := by
    rw [effAt_getElem j.2]
    exact congrArg some heq
  exact nxt_min π i h1 h2 h3

/-! ### Laps

Along a chain, variable occupations add up: the chain length is the number of **distinct**
variables on it plus the number of **laps** (repeats).  Since at most `n` variables are available,
`depth <= n + (max laps)`: the whole content of a linear depth bound is a bound on the laps. -/

/-- The variables of the steps of the justification chain through `i`, in order. -/
noncomputable def chainVars (π : List (Action (Fin n))) (i : Fin π.length) : List (Fin n) :=
  List.ofFn (fun k : Fin (lev π i) =>
    wvar π ((rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))))

theorem chainVars_length (π : List (Action (Fin n))) (i : Fin π.length) :
    (chainVars π i).length = lev π i := by
  unfold chainVars
  rw [List.length_ofFn]

theorem dedup_chainVars_le (π : List (Action (Fin n))) (i : Fin π.length) :
    (chainVars π i).dedup.length ≤ n := by
  have hnodup : (chainVars π i).dedup.Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup hnodup]
  have h1 : (chainVars π i).dedup.toFinset.card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (fun v _ => Finset.mem_univ v)
  simpa using h1

/-- **The laps of the chain through `i`**: its length minus the number of distinct variables on it. -/
noncomputable def laps (π : List (Action (Fin n))) (i : Fin π.length) : ℕ :=
  lev π i - (chainVars π i).dedup.length

/-- **The chain length decomposes into occurrences and laps.** -/
theorem lev_eq_distinct_add_laps (π : List (Action (Fin n))) (i : Fin π.length) :
    lev π i = (chainVars π i).dedup.length + laps π i := by
  have h1 : (chainVars π i).dedup.length ≤ (chainVars π i).length :=
    (List.dedup_sublist _).length_le
  rw [chainVars_length] at h1
  unfold laps
  omega

/-- **A chain is at most `n` plus its laps.** -/
theorem lev_le_n_add_laps (π : List (Action (Fin n))) (i : Fin π.length) :
    lev π i ≤ n + laps π i := by
  have h1 := lev_eq_distinct_add_laps π i
  have h2 := dedup_chainVars_le π i
  omega

/-- **TARGET A IS A LAP BOUND.**  If every justification chain of `π` has at most `D` laps, then
the depth is at most `n + D`, so `π.length <= n * (n + D)`. -/
theorem depth_le_n_add (π : List (Action (Fin n))) (D : ℕ) (hD : ∀ i, laps π i ≤ D) :
    depth π ≤ n + D := by
  refine Finset.sup_le (fun i _ => ?_)
  have h1 := lev_le_n_add_laps π i
  have h2 := hD i
  omega

/-- The least justified depth of a task is at most the depth of any justified shortest plan. -/
theorem justDepth_le_depth {T : Task (Fin n)} (hT : T.Solvable) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T)
    (hjust : ∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) :
    justDepth T ≤ depth π := by
  rw [justDepth, dif_pos hT]
  exact Nat.find_min' (exists_justified_depth T hT) ⟨π, hsol, hlen, hjust, rfl⟩

/-- **The linear depth bound as a lap bound.** -/
theorem polyPlans_of_lapBound (C : ℕ)
    (h : ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → ∃ π : List (Action (Fin n)),
      ∃ D : ℕ, T.Solves π ∧ π.length = minLen T ∧
        (∀ i : Fin π.length, nxt π i < π.length → justR π i ≠ none) ∧
        (∀ i : Fin π.length, laps π i ≤ D) ∧ D ≤ C * (n + 1)) :
    PolyPlans := by
  have hpd : PolyDepth := by
    refine ⟨fun m => m + C * (m + 1), ?_, ?_⟩
    · refine ⟨1 + C, 1, fun m => ?_⟩
      rw [pow_one]
      calc m + C * (m + 1) ≤ (m + 1) + C * (m + 1) :=
            Nat.add_le_add_right (Nat.le_succ m) _
        _ = (1 + C) * (m + 1) := by ring
    · intro n T hT
      obtain ⟨π, D, hsol, hlen, hjust, hlap, hDC⟩ := h n T hT
      have h0 : justDepth T ≤ depth π := justDepth_le_depth hT hsol hlen hjust
      have h1 : depth π ≤ n + D := depth_le_n_add π D hlap
      have h2 : D ≤ C * (n + 1) := hDC
      show justDepth T ≤ n + C * (n + 1)
      omega
  exact polyPlans_of_polyDepth hpd

/-! ### The audit -/

#check @length_le_n_mul_depth
#check @length_le_written_mul_depth
#check @minLen_le_n_mul_justDepth
#check @DepthBound
#check @PolyDepth
#check @depth_le_n_add
#check @polyPlans_of_depthBound
#check @inNP_of_depthBound

#print axioms exists_read_between
#print axioms justR_inj
#print axioms justR_wvar_ne
#print axioms exists_shortest_justified
#print axioms card_level_le_terms
#print axioms card_terms_le
#print axioms card_terms_le_written
#print axioms lev_le_length
#print axioms depth_le_length
#print axioms length_le_n_mul_depth
#print axioms length_le_written_mul_depth
#print axioms minLen_le_n_mul_justDepth
#print axioms lev_eq_distinct_add_laps
#print axioms depth_le_n_add
#print axioms justDepth_le_depth
#print axioms polyPlans_of_lapBound
#print axioms polyPlans_of_depthBound
#print axioms inNP_of_depthBound

end Justify

end Strips11
