/-
  **`TOGGLE-1` IS A THEOREM, AND WITH IT `minLen <= n(n+1)/2` FOR EVERY ALL-BIJECTIVE CLOSED TRACK.**

  The last unproved step of the `ClosedTrack` licence trichotomy was `TOGGLE-1`: in every shortest
  toggle play some site is used at most once.  This file proves it, by `delFirst` (delete the first
  occurrence of every site):

  * `kcount_delFirst`: every used site loses exactly one occurrence.
  * `length_delFirst`: the length drops by exactly the number of distinct sites.
  * `togRun_delFirst`: the endpoint is flipped exactly on the used sites.
  * `togValid_delFirst`: `delFirst` preserves legality.  The combinatorial content is
    `prv_mem_take`: in a legal play, a repeated site has its PREDECESSOR earlier in the play.
    (Chip picture: a chip at `a` can only arrive from `prv a`; after a move at `a` the site is
    empty, so a second move needs a move at `prv a` in between.)
  * `tog_all_two_short`: if every site is used at least twice then `delFirst` twice is legal,
    strictly shorter, and returns to the SAME endpoint.  Hence `tog_exists_kcount_le_one`.

  The class bound is `minLen_le_of_bij`: for a solvable `ClosedTrack` with a bijective licence
  (`Chip.BijLicence`) and `2 <= n`, `minLen T <= n(n+1)/2` — via `run_eq_togRun` (the plan IS the
  toggle run of its site list) and `M7Sharp.minLen_le_sharp_of_exists_one`.  The hypothesis `2 <= n`
  is removable and the `n <= 1` cases are proved in `M4Audit.Boundary.minLen_le_of_bij_all`, which
  states the bound for EVERY `n`; cite that one for the unconditional form.

  Scope, stated so it cannot drift: this is the ALL-BIJECTIVE case of one named subclass
  (`M8Ring.ClosedTrack`).  A `ClosedTrack` bound is NOT a `PolyPlans` bound, and `n(n+1)/2` is
  `n²/2 + O(n)`, i.e. the same order as every extremal family.  It says nothing about `PolyPlans`.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.Chip
import Strips11.SharpChain

set_option maxHeartbeats 1000000

namespace Strips11
namespace M4Del

open Strips11.M4Chip
open Strips11.M8Ring

variable {n : ℕ}

/-! ### Basic `kcount` facts -/

theorem kcount_cons (b a : Fin n) (t : List (Fin n)) :
    kcount (b :: t) a = (if b = a then 1 else 0) + kcount t a := by
  simp only [kcount, List.filter_cons]
  by_cases h : b = a
  · rw [if_pos (by simp [h]), if_pos h]
    simp [Nat.add_comm]
  · rw [if_neg (by simp [h]), if_neg h]
    simp

theorem kcount_nil (a : Fin n) : kcount ([] : List (Fin n)) a = 0 := rfl

theorem kcount_append (L₁ L₂ : List (Fin n)) (a : Fin n) :
    kcount (L₁ ++ L₂) a = kcount L₁ a + kcount L₂ a := by
  simp only [kcount, List.filter_append, List.length_append]

theorem kcount_eq_zero_iff {L : List (Fin n)} {a : Fin n} : kcount L a = 0 ↔ a ∉ L := by
  induction L with
  | nil => simp [kcount_nil]
  | cons b t ih =>
    rw [kcount_cons, Nat.add_eq_zero_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ (h | h)
      · rw [← h, if_pos rfl] at h1
        exact absurd h1 (by decide)
      · exact h2 h
    · intro h
      refine ⟨?_, fun ht => h (Or.inr ht)⟩
      rw [if_neg]
      intro hba; exact h (Or.inl hba.symm)

theorem kcount_pos_iff {L : List (Fin n)} {a : Fin n} : 0 < kcount L a ↔ a ∈ L := by
  constructor
  · intro h
    by_contra hc
    have h0 : kcount L a = 0 := kcount_eq_zero_iff.mpr hc
    omega
  · intro h
    by_contra hc
    have h0 : kcount L a = 0 := by omega
    exact (kcount_eq_zero_iff.mp h0) h

/-! ### Chip-level frames, persistence, and the counting lemma -/

/-- A chip step at `u` does not change the occupancy of `a` when `u ∉ {a, prv a}`. -/
theorem chipStep_frame (c : Fin n → Bool) {u a : Fin n} (h1 : a ≠ u) (h2 : prv a ≠ u) :
    chipStep c u a = c a := by
  rw [chipStep_apply]
  have h3 : a ≠ nxt u := by
    intro h
    exact h2 (by rw [h, prv_nxt])
  rw [if_neg h3, if_neg h1]

/-- **Persistence**: if neither `a` nor its predecessor is ever moved, the occupancy of `a` is
unchanged. -/
theorem chipRun_frame (c : Fin n → Bool) (L : List (Fin n)) (a : Fin n)
    (ha : a ∉ L) (hp : prv a ∉ L) : chipRun c L a = c a := by
  induction L generalizing c with
  | nil => rfl
  | cons u t ih =>
    have ha' : a ∉ t := fun h => ha (List.mem_cons_of_mem u h)
    have hp' : prv a ∉ t := fun h => hp (List.mem_cons_of_mem u h)
    have hau : a ≠ u := fun h => ha (List.mem_cons.mpr (Or.inl h))
    have hpu : prv a ≠ u := fun h => hp (List.mem_cons.mpr (Or.inl h))
    show chipRun (chipStep c u) t a = c a
    rw [ih (chipStep c u) ha' hp', chipStep_frame c hau hpu]

/-- A chip step at `a` leaves `a` empty (the chip leaves). -/
theorem chipStep_self (c : Fin n → Bool) (hn : 2 ≤ n) (a : Fin n) :
    chipStep c a a = false := by
  rw [chipStep_apply, if_neg (Ne.symm (nxt_ne_self hn a)), if_pos rfl]

/-- **An empty site stays empty** unless its predecessor moves. -/
theorem chipRun_not_mem_of_false (c : Fin n → Bool) (hn : 2 ≤ n) (L : List (Fin n)) (a : Fin n)
    (hL : ChipValid c L) (hc : c a = false) (hp : prv a ∉ L) : a ∉ L := by
  induction L generalizing c with
  | nil => exact List.not_mem_nil
  | cons b t ih =>
    have hb : c b = true := hL.1
    have ht : ChipValid (chipStep c b) t := hL.2
    have hp' : prv a ∉ t := fun h => hp (List.mem_cons_of_mem b h)
    have hpa : prv a ≠ b := fun h => hp (List.mem_cons.mpr (Or.inl h))
    by_cases hba : b = a
    · exact absurd (hba ▸ hb) (by rw [hc]; exact fun h => Bool.noConfusion h)
    · have hc' : chipStep c b a = false := by
        rw [chipStep_frame c (fun h : a = b => hba h.symm) hpa]; exact hc
      have hnot : a ∉ t := ih (chipStep c b) ht hc' hp'
      intro h
      rw [List.mem_cons] at h
      rcases h with h | h
      · exact hba h.symm
      · exact hnot h

/-- **The counting lemma**: a site whose predecessor never moves is moved at most once. -/
theorem chip_kcount_le_one (c : Fin n → Bool) (hn : 2 ≤ n) (L : List (Fin n)) (a : Fin n)
    (hL : ChipValid c L) (hp : prv a ∉ L) : kcount L a ≤ 1 := by
  induction L generalizing c with
  | nil => rw [kcount_nil]; exact Nat.zero_le 1
  | cons b t ih =>
    have ht : ChipValid (chipStep c b) t := hL.2
    have hp' : prv a ∉ t := fun h => hp (List.mem_cons_of_mem b h)
    rw [kcount_cons]
    by_cases hba : b = a
    · have hnot : a ∉ t :=
        chipRun_not_mem_of_false (chipStep c b) hn t a ht (by rw [hba]; exact chipStep_self c hn a) hp'
      have h0 : kcount t a = 0 := kcount_eq_zero_iff.mpr hnot
      rw [h0, if_pos hba]
    · rw [if_neg hba, Nat.zero_add]
      exact ih (chipStep c b) ht hp'

/-- The same at the toggle level: **a site whose predecessor is never toggled is toggled at most
once**. -/
theorem tog_kcount_le_one (hn : 2 ≤ n) (eps p : Fin n → Bool) (L : List (Fin n)) (a : Fin n)
    (hL : TogValid eps p L) (hp : prv a ∉ L) : kcount L a ≤ 1 :=
  chip_kcount_le_one (defect eps p) hn L a
    ((chip_valid_iff_toggle hn eps p L).2 hL) hp

/-! ### Legality at a position, and the "repeated site has a predecessor before it" lemma -/

/-- Legality at every position, stated with prefixes: the move at `i` is legal in the state
reached after the prefix `L.take i`. -/
theorem togValid_get (eps p : Fin n → Bool) (L : List (Fin n)) (hL : TogValid eps p L) :
    ∀ (i : ℕ) (hi : i < L.length),
      defect eps (togRun p (L.take i)) (L[i]'hi) = true := by
  induction L generalizing p with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons b t ih =>
    intro i hi
    match i with
    | 0 => exact hL.1
    | i + 1 =>
      have hi' : i < t.length := by simpa using hi
      have h := ih (togStep p b) hL.2 i hi'
      rw [List.take_succ_cons]
      show defect eps (togRun (togStep p b) (List.take i t)) (t[i]'hi') = true
      exact h

/-- Splitting a list at the FIRST occurrence of an element. -/
theorem exists_split_first {α : Type*} [DecidableEq α] (L : List α) (a : α) (h : a ∈ L) :
    ∃ u m : List α, L = u ++ a :: m ∧ a ∉ u := by
  induction L with
  | nil => exact absurd h (List.not_mem_nil)
  | cons b t ih =>
    by_cases hb : b = a
    · exact ⟨[], t, by rw [hb]; rfl, List.not_mem_nil⟩
    · have h' : a ∈ t := by
        rw [List.mem_cons] at h
        exact h.resolve_left (fun hh => hb hh.symm)
      obtain ⟨u, m, hsplit, hu⟩ := ih h'
      refine ⟨b :: u, m, by rw [hsplit, List.cons_append], ?_⟩
      intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with hmem | hmem
      · exact hb hmem.symm
      · exact hu hmem

/-- **A repeated site has its predecessor earlier**: in a legal play, if the site `a` occurs at
position `i` and has already occurred before `i`, then `prv a` occurs before `i` as well. -/
theorem prv_mem_take (hn : 2 ≤ n) {eps p : Fin n → Bool} {L : List (Fin n)}
    (hL : TogValid eps p L) {i : ℕ} (hi : i < L.length)
    (hrep : L[i]'hi ∈ L.take i) : prv (L[i]'hi) ∈ L.take i := by
  set a := L[i]'hi with ha
  by_contra hcon
  -- the prefix is legal
  have hpre : TogValid eps p (L.take i) := by
    have h := hL
    rw [← List.take_append_drop i L] at h
    exact togValid_of_append eps p h
  -- legality at `i`
  have hleg : defect eps (togRun p (L.take i)) a = true := by
    have h := togValid_get eps p L hL i hi
    rwa [ha]
  -- the prefix contains `a` at most once, so exactly once
  have hle : kcount (L.take i) a ≤ 1 := tog_kcount_le_one hn eps p (L.take i) a hpre hcon
  have hpos : 0 < kcount (L.take i) a := kcount_pos_iff.mpr hrep
  have hone : kcount (L.take i) a = 1 := by omega
  -- split the prefix at that single occurrence
  obtain ⟨u, m, hsplit, hu⟩ := exists_split_first (L.take i) a hrep
  have hku : kcount u a = 0 := kcount_eq_zero_iff.mpr hu
  have hm : a ∉ m := by
    rw [← kcount_eq_zero_iff]
    have h2 : kcount (L.take i) a = kcount (a :: m) a := by
      rw [hsplit, kcount_append, hku, Nat.zero_add]
    rw [kcount_cons, if_pos rfl] at h2
    omega
  have hpm : prv a ∉ m := by
    intro hmem
    exact hcon (hsplit ▸ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem a hmem))))
  -- chip computation: after the single occurrence of `a`, `a` is empty for good
  have hfalse : chipRun (defect eps p) (L.take i) a = false := by
    rw [hsplit, chipRun_append]
    show chipRun (chipStep (chipRun (defect eps p) u) a) m a = false
    rw [chipRun_frame _ m a hm hpm]
    exact chipStep_self (chipRun (defect eps p) u) hn a
  rw [chipRun_defect hn eps p (L.take i) hpre, hleg] at hfalse
  exact Bool.noConfusion hfalse

/-! ### `delFirst`: delete the first occurrence of every site -/

/-- Delete the first occurrence of every site, left to right, with `S` the set of sites already
seen. -/
def delAux {α : Type*} [DecidableEq α] (S : Finset α) : List α → List α
  | [] => []
  | a :: t => if a ∈ S then a :: delAux (insert a S) t else delAux (insert a S) t

/-- **Delete the first occurrence of every site.** -/
def delFirst {α : Type*} [DecidableEq α] (L : List α) : List α := delAux ∅ L

theorem delAux_nil {α : Type*} [DecidableEq α] (S : Finset α) : delAux S ([] : List α) = [] := rfl

theorem delAux_singleton {α : Type*} [DecidableEq α] (S : Finset α) (a : α) :
    delAux S [a] = if a ∈ S then [a] else [] := rfl

theorem delAux_cons {α : Type*} [DecidableEq α] (S : Finset α) (a : α) (t : List α) :
    delAux S (a :: t) =
      if a ∈ S then a :: delAux (insert a S) t else delAux (insert a S) t := rfl

theorem delAux_append {α : Type*} [DecidableEq α] (S : Finset α) (L₁ L₂ : List α) :
    delAux S (L₁ ++ L₂) = delAux S L₁ ++ delAux (S ∪ L₁.toFinset) L₂ := by
  induction L₁ generalizing S with
  | nil => simp [delAux]
  | cons a t ih =>
    have hset : insert a S ∪ t.toFinset = S ∪ (a :: t).toFinset := by
      rw [List.toFinset_cons, Finset.insert_union, Finset.union_insert]
    rw [List.cons_append]
    by_cases h : a ∈ S
    · simp only [delAux, if_pos h, ih (insert a S), hset, List.cons_append]
    · simp only [delAux, if_neg h, ih (insert a S), hset]

theorem delFirst_append_singleton {α : Type*} [DecidableEq α] (L : List α) (a : α) :
    delFirst (L ++ [a]) = delFirst L ++ (if a ∈ L then [a] else []) := by
  rw [delFirst, delAux_append, Finset.empty_union]
  congr 1
  rw [delAux_singleton]
  by_cases h : a ∈ L.toFinset
  · rw [if_pos h, if_pos (by simpa using h)]
  · rw [if_neg h, if_neg (by simpa using h)]

theorem kcount_singleton (b a : Fin n) : kcount [b] a = if b = a then 1 else 0 := by
  rw [kcount_cons, kcount_nil, Nat.add_zero]

/-- The arithmetic core of the count law, in a clean context so `omega` sees it. -/
theorem count_arith {K : ℕ} {E B Q : Prop} [Decidable E] [Decidable B] [Decidable Q]
    (hQ : Q → (B ↔ E)) (hK : E → 1 ≤ K) (h0 : ¬E → K = 0) :
    (if E then K - 1 else 0) + (if B then (if Q then 1 else 0) else 0)
      = if E ∨ Q then (K + (if Q then 1 else 0)) - 1 else 0 := by
  by_cases hE : E <;> by_cases hB : B <;> by_cases hq : Q <;> simp_all

/-- The count law of `delFirst`: every used site loses exactly one occurrence. -/
theorem kcount_delFirst (L : List (Fin n)) (a : Fin n) :
    kcount (delFirst L) a = if a ∈ L then kcount L a - 1 else 0 := by
  induction L using List.reverseRecOn with
  | nil => rw [delFirst, delAux_nil, kcount_nil]; simp
  | append_singleton L b ih =>
    have hcount : kcount (L ++ [b]) a = kcount L a + (if b = a then 1 else 0) := by
      rw [kcount_append, kcount_cons, kcount_nil, Nat.add_zero]
    have hinner : kcount (if b ∈ L then [b] else []) a
        = if b ∈ L then (if b = a then 1 else 0) else 0 := by
      by_cases hb : b ∈ L
      · rw [if_pos hb, if_pos hb, kcount_singleton]
      · rw [if_neg hb, if_neg hb, kcount_nil]
    have hmem : a ∈ L ++ [b] ↔ a ∈ L ∨ b = a := by
      rw [List.mem_append, List.mem_singleton, eq_comm]
    rw [delFirst_append_singleton, kcount_append, hcount, ih, hinner]
    simp only [hmem]
    exact count_arith (fun hq => by rw [hq]) (fun h => kcount_pos_iff.mpr h)
      (fun h => kcount_eq_zero_iff.mpr h)

/-- The length law of `delFirst`. -/
theorem length_delFirst (L : List (Fin n)) :
    (delFirst L).length + L.toFinset.card = L.length := by
  induction L using List.reverseRecOn with
  | nil => rw [delFirst, delAux_nil]; simp
  | append_singleton L b ih =>
    have hset : (L ++ [b]).toFinset = insert b L.toFinset := by
      simp [List.toFinset_append]
    have hlen : (L ++ [b]).length = L.length + 1 := by simp
    rw [delFirst_append_singleton, List.length_append, hlen, hset]
    by_cases hb : b ∈ L
    · have hb' : b ∈ L.toFinset := by simpa using hb
      rw [if_pos hb, Finset.card_insert_of_mem hb']
      simp
      omega
    · have hb' : b ∉ L.toFinset := by simpa using hb
      rw [if_neg hb, Finset.card_insert_of_notMem hb']
      simp
      omega

/-- Parity helpers. -/
theorem mod_two_add_one_of_odd {k : ℕ} (h : k % 2 = 1) : (1 + k) % 2 = 0 := by
  rw [Nat.add_mod, h]

theorem mod_two_add_one_of_even {k : ℕ} (h : k % 2 = 0) : (1 + k) % 2 = 1 := by
  rw [Nat.add_mod, h]

theorem mod_two_add_one_of_ne {k : ℕ} (h : k % 2 ≠ 1) : (1 + k) % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · exact mod_two_add_one_of_even h0
  · exact absurd h1 h

theorem mod_two_sub_one_of_odd {k : ℕ} (h : 1 ≤ k) (hk : k % 2 = 1) : (k - 1) % 2 = 0 := by
  omega

theorem mod_two_sub_one_of_ne {k : ℕ} (h : 1 ≤ k) (hk : k % 2 ≠ 1) : (k - 1) % 2 = 1 := by
  omega

/-- The parity law: the toggle run flips exactly the sites moved an odd number of times. -/
theorem togRun_count (p : Fin n → Bool) (L : List (Fin n)) (v : Fin n) :
    togRun p L v = if kcount L v % 2 = 1 then !(p v) else p v := by
  induction L generalizing p with
  | nil => rw [togRun_nil, kcount_nil, if_neg (by decide)]
  | cons b t ih =>
    rw [togRun_cons, ih (togStep p b), kcount_cons]
    by_cases hvb : b = v
    · subst hvb
      have hstep : (togStep p b) b = !(p b) := by
        show (if b = b then !(p b) else p b) = !(p b)
        rw [if_pos rfl]
      rw [hstep, if_pos rfl]
      by_cases hk : kcount t b % 2 = 1
      · rw [if_pos hk, if_neg (by rw [mod_two_add_one_of_odd hk]; decide)]
        cases p b <;> rfl
      · rw [if_neg hk, if_pos (mod_two_add_one_of_ne hk)]
    · have hstep : (togStep p b) v = p v := by
        show (if v = b then !(p b) else p v) = p v
        rw [if_neg (fun h : v = b => hvb h.symm)]
      rw [hstep, if_neg hvb, Nat.zero_add]

/-- **The endpoint law of `delFirst`**: the endpoint is flipped exactly on the used sites. -/
theorem togRun_delFirst (p : Fin n → Bool) (L : List (Fin n)) (v : Fin n) :
    togRun p (delFirst L) v = if v ∈ L then !(togRun p L v) else togRun p L v := by
  rw [togRun_count, togRun_count, kcount_delFirst]
  by_cases h : v ∈ L
  · have hpos : 1 ≤ kcount L v := kcount_pos_iff.mpr h
    rw [if_pos h, if_pos h]
    by_cases hk : kcount L v % 2 = 1
    · rw [if_neg (by rw [mod_two_sub_one_of_odd hpos hk]; decide), if_pos hk]
      cases p v <;> rfl
    · rw [if_pos (mod_two_sub_one_of_ne hpos hk), if_neg hk]
  · have h0 : kcount L v = 0 := kcount_eq_zero_iff.mpr h
    rw [if_neg h, if_neg h, h0, if_neg (by decide)]


/-! ### The gauge computation, and legality of `delFirst` -/

theorem gauge_eq_xor (s : Fin n → Bool) (M : List (Fin n)) :
    (fun v => if v ∈ M then !(s v) else s v) = fun v => s v ^^ decide (v ∈ M) := by
  funext v
  by_cases h : v ∈ M
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

theorem defect_gauge (eps s : Fin n → Bool) (M : List (Fin n)) (a : Fin n) :
    defect eps (fun v => s v ^^ decide (v ∈ M)) a
      = defect eps s a ^^ decide (a ∈ M) ^^ decide (prv a ∈ M) := by
  unfold defect
  by_cases h4 : a ∈ M <;> by_cases h5 : prv a ∈ M <;>
    simp [h4, h5, Bool.xor_false, Bool.xor_true, Bool.not_not]

theorem togRun_delFirst_fun (p : Fin n → Bool) (L : List (Fin n)) :
    togRun p (delFirst L)
      = fun v => if v ∈ L then !(togRun p L v) else togRun p L v :=
  funext (fun v => togRun_delFirst p L v)

/-- **`delFirst` preserves legality.** -/
theorem togValid_delFirst (hn : 2 ≤ n) (eps p : Fin n → Bool) (L : List (Fin n))
    (hL : TogValid eps p L) : TogValid eps p (delFirst L) := by
  have key : ∀ i ≤ L.length, TogValid eps p (delFirst (L.take i)) := by
    intro i
    induction i with
    | zero => intro _; rw [List.take_zero, delFirst, delAux_nil]; exact trivial
    | succ k ih =>
      intro hk
      have hk' : k ≤ L.length := by omega
      have hklt : k < L.length := by omega
      have htake : L.take (k + 1) = L.take k ++ [L[k]'hklt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hklt]
        rfl
      rw [htake, delFirst_append_singleton]
      refine (togValid_append eps p (delFirst (L.take k)) _).mpr ⟨ih hk', ?_⟩
      by_cases hmem : L[k]'hklt ∈ L.take k
      · rw [if_pos hmem]
        refine ⟨?_, trivial⟩
        rw [togRun_delFirst_fun, gauge_eq_xor]
        have hleg : defect eps (togRun p (L.take k)) (L[k]'hklt) = true :=
          togValid_get eps p L hL k hklt
        have hprv : prv (L[k]'hklt) ∈ L.take k := prv_mem_take hn hL hklt hmem
        have hleg' := hleg
        unfold defect at hleg'
        have hdm : decide (L[k]'hklt ∈ L.take k) = true := by simp [hmem]
        have hdp : decide (prv (L[k]'hklt) ∈ L.take k) = true := by simp [hprv]
        unfold defect
        simp only [hdm, hdp]
        cases hA : togRun p (L.take k) (L[k]'hklt) <;>
          cases hB : togRun p (L.take k) (prv (L[k]'hklt)) <;>
          cases hE : eps (prv (L[k]'hklt)) <;> simp_all
      · rw [if_neg hmem]; exact trivial
  rw [← List.take_of_length_le (le_refl L.length)]
  exact key L.length (le_refl _)

/-- The double deletion returns to the same endpoint when every site is used twice. -/
theorem togRun_delFirst_two (p : Fin n → Bool) (L : List (Fin n))
    (hall : ∀ v, 2 ≤ kcount L v) : togRun p (delFirst (delFirst L)) = togRun p L := by
  funext v
  have h1 : v ∈ L := by
    rw [← kcount_pos_iff]; have := hall v; omega
  have h2 : v ∈ delFirst L := by
    rw [← kcount_pos_iff, kcount_delFirst, if_pos h1]
    have := hall v; omega
  rw [togRun_delFirst, if_pos h2, togRun_delFirst, if_pos h1]
  cases togRun p L v <;> rfl

/-- **TOGGLE-1, in shortenable form**: if every site is used at least twice, the play is not
shortest. -/
theorem tog_all_two_short (hn : 2 ≤ n) (eps p : Fin n → Bool) (L : List (Fin n))
    (hL : TogValid eps p L) (hall : ∀ v, 2 ≤ kcount L v) :
    ∃ M, TogValid eps p M ∧ togRun p M = togRun p L ∧ M.length < L.length := by
  have hn0 : 0 < n := by omega
  refine ⟨delFirst (delFirst L), ?_, togRun_delFirst_two p L hall, ?_⟩
  · exact togValid_delFirst hn eps p _ (togValid_delFirst hn eps p L hL)
  · have h1 : (delFirst L).length + L.toFinset.card = L.length := length_delFirst L
    have h2 : (delFirst (delFirst L)).length + (delFirst L).toFinset.card = (delFirst L).length :=
      length_delFirst (delFirst L)
    have hcard1 : L.toFinset.card = n := by
      have huniv : L.toFinset = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro v
        rw [List.mem_toFinset, ← kcount_pos_iff]
        have := hall v; omega
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (delFirst L).toFinset.card = n := by
      have huniv : (delFirst L).toFinset = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro v
        rw [List.mem_toFinset, ← kcount_pos_iff, kcount_delFirst]
        have h1 : v ∈ L := by rw [← kcount_pos_iff]; have := hall v; omega
        rw [if_pos h1]
        have := hall v; omega
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    rw [hcard2] at h2
    rw [hcard1] at h1
    omega

/-- **TOGGLE-1**: in every shortest toggle play, some site is used at most once. -/
theorem tog_exists_kcount_le_one (hn : 2 ≤ n) (eps p : Fin n → Bool) (L : List (Fin n))
    (hL : TogValid eps p L)
    (hmin : ∀ M, TogValid eps p M → togRun p M = togRun p L → L.length ≤ M.length) :
    ∃ v, kcount L v ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨M, hM, hend, hlen⟩ := tog_all_two_short hn eps p L hL hc
  exact absurd (hmin M hM hend) (by omega)


/-! ### The consumer: `minLen ≤ n(n+1)/2` for every all-bijective closed track -/

/-- A no-op-free valid plan of a bijectively-licensed closed track IS the toggle run of its site
list. -/
theorem run_eq_togRun {eps : Fin n → Bool} {T : Task (Fin n)} (hB : BijLicence eps T) (hn : 2 ≤ n)
    {p : State (Fin n)} {π : List (Action (Fin n))} (hvalid : T.Valid p π) (hnoop : NoOpFree p π) :
    run p π = togRun p (π.map (fun a => a.eff.var)) := by
  induction π generalizing p with
  | nil => rfl
  | cons a t ih =>
    have hvalid0 := hvalid
    obtain ⟨ha, hpre, hrest⟩ := hvalid
    have hdef : defect eps p a.eff.var = true := (bij_plan_chip hB hn hvalid0 hnoop).1.1
    have hstep : step p a = togStep p a.eff.var := step_eq_togStep hB ha hpre hdef
    show run (step p a) t = togRun (togStep p a.eff.var) (t.map (fun a => a.eff.var))
    rw [← hstep]
    exact ih hrest (noOpFree_tail hnoop)

/-- **THE CLASS BOUND: every solvable closed track with a bijective licence has
`minLen ≤ n(n+1)/2`.**  This is `TOGGLE-1` at work: a shortest plan's site list is a shortest
toggle play, so some position is written at most once, and `SharpChain` converts that to the
bound.  No hypothesis beyond `ClosedTrack`, `BijLicence` and solvability. -/
theorem minLen_le_of_bij {T : Task (Fin n)} {eps : Fin n → Bool}
    (hn : 2 ≤ n) (hT : ClosedTrack T) (hB : BijLicence eps T) (hsol : T.Solvable) :
    Witness.minLen T ≤ n * (n + 1) / 2 := by
  obtain ⟨π, hsolπ, hlen, hchip, hcnt⟩ := bij_shortest_plan_chip hB hn hsol
  have hnoop : NoOpFree T.init π := DetEffect.noOpFree_of_shortest hsolπ hlen
  have hrun : run T.init π = togRun T.init (π.map (fun a => a.eff.var)) :=
    run_eq_togRun hB hn hsolπ.1 hnoop
  refine M7Sharp.minLen_le_sharp_of_exists_one hn hT ⟨π, hsolπ, hlen, ?_⟩
  by_contra hc
  push Not at hc
  set L := π.map (fun a => a.eff.var) with hL
  have hc' : ∀ v : Fin n, 2 ≤ kcount L v := by
    intro v
    rw [hcnt v]
    have := hc v
    omega
  have hTog : TogValid eps T.init L := (chip_valid_iff_toggle hn eps T.init L).1 hchip
  obtain ⟨M, hMTog, hend, hMlen⟩ := tog_all_two_short hn eps T.init L hTog hc'
  have hMchip : ChipValid (defect eps T.init) M := (chip_valid_iff_toggle hn eps T.init M).2 hMTog
  obtain ⟨π', hvalid', hmap', hrun'⟩ := (chip_seq_two_way hB hn T.init).1 M hMchip
  have hLlen : L.length = π.length := by rw [hL, List.length_map]
  have hlen' : π'.length = M.length := by rw [← hmap', List.length_map]
  have hrun'' : run T.init π' = run T.init π := by rw [hrun', hend, hrun]
  have hsolv' : T.Solves π' :=
    ⟨hvalid', fun l hl => by rw [hrun'']; exact hsolπ.2 l hl⟩
  have hmin := Witness.minLen_le hsolv'
  omega


/-! ### Axiom audit -/

#print axioms Strips11.M4Del.tog_exists_kcount_le_one
#print axioms Strips11.M4Del.tog_all_two_short
#print axioms Strips11.M4Del.minLen_le_of_bij

end M4Del
end Strips11
