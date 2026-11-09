import Mathlib

/-!
# CHIP-CYCLE: the chip game on a cycle, and the dynamics half of the proof

The chip game on a cycle of `n` sites: a move takes the chip at `v` to `nxt v`; if that site is
occupied, both chips vanish.  `kc l v` is the number of moves out of `v` in the play `l`.

## What is machine-checked in this file

No `sorry`, no `native_decide`; the three theorems at the bottom are audited with `#print axioms`
and depend on exactly `propext, Classical.choice, Quot.sound`.

* `Phi_telescope` -- the potential telescoping identity: for any `f : Fin n → ℤ` the change of
  `Phi f` over a legal play is the sum of the per-move changes, a landing move at `v` changing it
  by `f (nxt v) - f v` and an annihilating move by `- f v - f (nxt v)`.
* `card_ann` -- chip conservation: `#(run C l) + 2 * (#annihilating moves) = #C`.
* `key_identity` -- **the pointwise identity**, the heart of the proof.  For a legal play from
  `A` to `B`, any site `w`, and the site `z` with `nxt z = 0`:

      kc l w = kc l z + Apre A w - Apre B w - 2 * annT A l w

  i.e. `k_w = k_z + (A_pre - E_pre)(w)` where `E` is the endpoint multiset of the play (a
  surviving chip contributes its final site, each annihilation contributes its death site twice,
  so `E_pre w = Apre B w + 2 * annT A l w`).  In words: **the whole `k`-vector is the fixed
  function `A_pre - E_pre` plus one constant.**

## What is NOT in this file

The matching upper bound `minLen ≤ Psi`, `Psi = sum_w ((A_pre - E_pre) w - min_w (A_pre - E_pre))`:
cut the cycle at a minimiser of `A_pre - E_pre` and run the chips right to left along the
resulting line.  It is proved by hand in `proof.md` section 5 and checked exhaustively by
`linecheck.py` for every admissible `(A,E)` with `N ≤ 7`.  Granting it, the two halves combine as
in `proof.md` section 6: if every site is used at least `c >= 1` times then the length is at least
`c * n + minLen`, so no minimum-length play has every site used.

## Scope caveat

A bound for `ClosedTrack` is not a bound for `PolyPlans`: `PolyPlans` reduces to an arbitrary
single strongly connected digraph, which is untouched by this file.
-/

namespace Strips11.ChipCycle

open Finset

variable {n : ℕ}

/-- The clockwise successor of a site. -/
def nxt (v : Fin n) : Fin n :=
  if h : v.val + 1 < n then ⟨v.val + 1, h⟩ else ⟨0, by have := v.isLt; omega⟩

@[simp] lemma nxt_val (v : Fin n) : (nxt v).val = (v.val + 1) % n := by
  unfold nxt
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
  · have h2 : v.val + 1 = n := by have := v.isLt; omega
    rw [h2, Nat.mod_self]

lemma nxt_ne (hn : 1 < n) (v : Fin n) : nxt v ≠ v := by
  intro h
  have h1 := nxt_val v
  rw [h] at h1
  have hv := v.isLt
  rcases Nat.lt_or_ge (v.val + 1) n with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h1; omega
  · have h3 : v.val + 1 = n := by omega
    rw [h3, Nat.mod_self] at h1; omega

lemma nxt_val_of_lt {a : Fin n} (h : a.val + 1 < n) : (nxt a).val = a.val + 1 := by
  rw [nxt_val, Nat.mod_eq_of_lt h]

lemma nxt_val_of_last {a : Fin n} (h : a.val + 1 = n) : (nxt a).val = 0 := by
  rw [nxt_val, h, Nat.mod_self]

/-- The configuration after moving the chip at `v`. -/
def step (C : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  if nxt v ∈ C then (C.erase v).erase (nxt v) else insert (nxt v) (C.erase v)

/-- Legality of a list of moves from a configuration. -/
def Legal : Finset (Fin n) → List (Fin n) → Prop
  | _, [] => True
  | C, v :: t => v ∈ C ∧ Legal (step C v) t

/-- The configuration reached by a list of moves from `C`. -/
def run : Finset (Fin n) → List (Fin n) → Finset (Fin n)
  | C, [] => C
  | C, v :: t => run (step C v) t

/-- The moves of a play paired with the configuration they are made from. -/
def st : Finset (Fin n) → List (Fin n) → List (Finset (Fin n) × Fin n)
  | _, [] => []
  | C, v :: t => (C, v) :: st (step C v) t

/-- The additive potential of a configuration. -/
def Phi (f : Fin n → ℤ) (C : Finset (Fin n)) : ℤ := C.sum f

lemma Phi_erase (f : Fin n → ℤ) (C : Finset (Fin n)) {a : Fin n} (ha : a ∈ C) :
    Phi f (C.erase a) = Phi f C - f a := by
  have h := Finset.add_sum_erase C f ha
  unfold Phi
  linarith

/-- The change of `Phi f` produced by a move from `C` at `v`. -/
def dPhi (f : Fin n → ℤ) (C : Finset (Fin n)) (v : Fin n) : ℤ :=
  if nxt v ∈ C then -(f v) - f (nxt v) else f (nxt v) - f v

lemma Phi_step (hn : 1 < n) (f : Fin n → ℤ) (C : Finset (Fin n)) {v : Fin n} (hv : v ∈ C) :
    Phi f (step C v) = Phi f C + dPhi f C v := by
  have hne : nxt v ≠ v := nxt_ne hn v
  by_cases ht : nxt v ∈ C
  · have hm : nxt v ∈ C.erase v := by simp [Finset.mem_erase, hne, ht]
    have h1 : Phi f (step C v) = Phi f ((C.erase v).erase (nxt v)) := by
      unfold step; rw [if_pos ht]
    rw [h1, Phi_erase f (C.erase v) hm, Phi_erase f C hv]
    unfold dPhi; rw [if_pos ht]; ring
  · have h1 : Phi f (step C v) = Phi f (insert (nxt v) (C.erase v)) := by
      unfold step; rw [if_neg ht]
    have h2 : Phi f (insert (nxt v) (C.erase v)) = f (nxt v) + Phi f (C.erase v) := by
      unfold Phi
      rw [Finset.sum_insert (by simp [Finset.mem_erase, hne, ht])]
    rw [h1, h2, Phi_erase f C hv]
    unfold dPhi; rw [if_neg ht]; ring

lemma map_sum_add (l : List (Finset (Fin n) × Fin n)) (g₁ g₂ : Finset (Fin n) × Fin n → ℤ) :
    (l.map (fun p => g₁ p + g₂ p)).sum = (l.map g₁).sum + (l.map g₂).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; ring

/-- The telescoping identity: the change of a potential is the sum of the per-move changes. -/
theorem Phi_telescope (hn : 1 < n) (f : Fin n → ℤ) (C : Finset (Fin n)) (l : List (Fin n))
    (hl : Legal C l) :
    Phi f (run C l) - Phi f C = ((st C l).map (fun p => dPhi f p.1 p.2)).sum := by
  induction l generalizing C with
  | nil => simp [run, st, Phi]
  | cons v t ih =>
    obtain ⟨hv, hleg⟩ := hl
    have h1 : run C (v :: t) = run (step C v) t := rfl
    have h2 : st C (v :: t) = (C, v) :: st (step C v) t := rfl
    rw [h1, h2, List.map_cons, List.sum_cons]
    have h3 : dPhi f (C, v).1 (C, v).2 = dPhi f C v := rfl
    rw [h3, ← ih (step C v) hleg, Phi_step hn f C hv]
    ring

lemma st_nil (C : Finset (Fin n)) : st C ([] : List (Fin n)) = [] := rfl

lemma map_congr_pt {α β : Type*} (l : List α) {f g : α → β} (h : ∀ a, f a = g a) :
    l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons x t ih => rw [List.map_cons, List.map_cons, h x, ih]

lemma map_sum_mul_left (l : List (Finset (Fin n) × Fin n)) (c : ℤ)
    (g : Finset (Fin n) × Fin n → ℤ) :
    (l.map (fun p => c * g p)).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x t ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; ring_nf

/-- Indicator of the initial segment of sites up to `w`. -/
def Ind (w : Fin n) : Fin n → ℤ := fun x => if x.val ≤ w.val then (1:ℤ) else 0

/-- The number of sites of `A` up to `w`. -/
def Apre (A : Finset (Fin n)) (w : Fin n) : ℤ := A.sum (Ind w)

/-- The number of moves of a play out of `v`. -/
def kc (l : List (Fin n)) (v : Fin n) : ℤ := (l.count v : ℤ)

/-- The total number of annihilating moves. -/
def annAll (C : Finset (Fin n)) (l : List (Fin n)) : ℤ :=
  ((st C l).map (fun p => if nxt p.2 ∈ p.1 then (1:ℤ) else 0)).sum

/-- The sum, over the annihilating moves, of the indicator of the target's initial segment. -/
def annT (C : Finset (Fin n)) (l : List (Fin n)) (w : Fin n) : ℤ :=
  ((st C l).map (fun p => if nxt p.2 ∈ p.1 then Ind w (nxt p.2) else 0)).sum

lemma sum_map_ite_mul (l : List (Fin n)) (a : Fin n) (c : ℤ) :
    (l.map (fun x => if x.val = a.val then c else 0)).sum = c * (l.count a : ℤ) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : x = a
    · subst h
      rw [if_pos rfl, if_pos (by simp)]
      push_cast; ring_nf
    · rw [if_neg (by intro hh; exact h (Fin.ext hh)), if_neg (by rw [beq_iff_eq]; exact h)]
      ring

lemma st_snd_sub (C : Finset (Fin n)) (l : List (Fin n)) (g₁ g₂ : Fin n → ℤ) :
    ((st C l).map (fun p => g₁ p.2 - g₂ p.2)).sum = (l.map (fun v => g₁ v - g₂ v)).sum := by
  induction l generalizing C with
  | nil => rw [st_nil]; simp
  | cons v t ih =>
    have h : st C (v :: t) = (C, v) :: st (step C v) t := rfl
    rw [h, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]

lemma dPhi_Ind (C : Finset (Fin n)) (w v : Fin n) :
    dPhi (Ind w) C v
      = (Ind w (nxt v) - Ind w v) + (if nxt v ∈ C then (-2) * Ind w (nxt v) else 0) := by
  unfold dPhi
  split_ifs <;> ring_nf

/-- The per-move difference of the prefix indicator. -/
lemma Ind_diff {z w v : Fin n} (hz : z.val + 1 = n) (hw : w.val + 1 < n) :
    Ind w (nxt v) - Ind w v
      = (if v.val = w.val then (-1:ℤ) else 0) + (if v.val = z.val then 1 else 0) := by
  unfold Ind
  rw [nxt_val]
  rcases Nat.lt_or_ge (v.val + 1) n with hv | hv
  · rw [Nat.mod_eq_of_lt hv]; split_ifs <;> omega
  · have hvz : v.val + 1 = n := by omega
    rw [hvz, Nat.mod_self]; split_ifs <;> omega

lemma ind_last {z x : Fin n} (hz : z.val + 1 = n) : Ind z x = 1 := by
  unfold Ind; rw [if_pos (by have := x.isLt; omega)]

lemma annT_step {z : Fin n} (hz : z.val + 1 = n) (p : Finset (Fin n) × Fin n) :
    (if nxt p.2 ∈ p.1 then Ind z (nxt p.2) else 0)
      = (if nxt p.2 ∈ p.1 then (1:ℤ) else 0) := by
  by_cases h : nxt p.2 ∈ p.1 <;> simp [h, ind_last hz]

lemma annT_last {C : Finset (Fin n)} {l : List (Fin n)} {z : Fin n} (hz : z.val + 1 = n) :
    annT C l z = annAll C l := by
  unfold annT annAll
  rw [map_congr_pt _ (annT_step hz)]

lemma card_step (hn : 1 < n) {C : Finset (Fin n)} {v : Fin n} (hv : v ∈ C) :
    ((step C v).card : ℤ) + (if nxt v ∈ C then (2:ℤ) else 0) = (C.card : ℤ) := by
  have hne : nxt v ≠ v := nxt_ne hn v
  by_cases ht : nxt v ∈ C
  · have hm : nxt v ∈ C.erase v := by simp [Finset.mem_erase, hne, ht]
    have h1 : step C v = (C.erase v).erase (nxt v) := by unfold step; rw [if_pos ht]
    have e1 := Finset.card_erase_of_mem hm
    have e2 := Finset.card_erase_of_mem hv
    have e3 : 0 < (C.erase v).card := Finset.card_pos.mpr ⟨nxt v, hm⟩
    rw [h1, if_pos ht, e1, e2]
    omega
  · have h1 : step C v = insert (nxt v) (C.erase v) := by unfold step; rw [if_neg ht]
    have e1 := Finset.card_insert_of_notMem (s := C.erase v) (a := nxt v)
      (by simp [Finset.mem_erase, hne, ht])
    have e2 := Finset.card_erase_of_mem hv
    have e3 : 0 < C.card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [h1, if_neg ht, e1, e2]
    omega

lemma card_ann (hn : 1 < n) (C : Finset (Fin n)) (l : List (Fin n)) (hl : Legal C l) :
    ((run C l).card : ℤ) + 2 * annAll C l = (C.card : ℤ) := by
  induction l generalizing C with
  | nil => simp [run, annAll, st_nil]
  | cons v t ih =>
    obtain ⟨hv, hleg⟩ := hl
    have h1 : ((run (step C v) t).card : ℤ) + 2 * annAll (step C v) t
        = ((step C v).card : ℤ) := ih (step C v) hleg
    have h2 := card_step (n := n) hn hv
    have h3 : run C (v :: t) = run (step C v) t := rfl
    have h4 : annAll C (v :: t)
        = (if nxt v ∈ C then (1:ℤ) else 0) + annAll (step C v) t := by
      unfold annAll
      rw [show st C (v :: t) = (C, v) :: st (step C v) t from rfl, List.map_cons, List.sum_cons]
    rw [h3, h4]
    by_cases hh : nxt v ∈ C
    · rw [if_pos hh] at h2 ⊢; linarith
    · rw [if_neg hh] at h2 ⊢; linarith

/-- ## The pointwise identity -/
theorem key_identity (hn : 1 < n) {A B : Finset (Fin n)} {l : List (Fin n)}
    (hl : Legal A l) (hB : run A l = B) {z : Fin n} (hz : z.val + 1 = n) (w : Fin n) :
    kc l w = kc l z + Apre A w - Apre B w - 2 * annT A l w := by
  by_cases hw : w.val + 1 < n
  · have htel := Phi_telescope hn (Ind w) A l hl
    have hA : Phi (Ind w) A = Apre A w := rfl
    have hB' : Phi (Ind w) B = Apre B w := rfl
    rw [hA, hB, hB'] at htel
    rw [map_congr_pt (st A l) (fun (p : Finset (Fin n) × Fin n) => dPhi_Ind p.1 w p.2)] at htel
    rw [List.sum_map_add] at htel
    have h1 : ((st A l).map (fun p => Ind w (nxt p.2) - Ind w p.2)).sum
        = (l.map (fun v => Ind w (nxt v) - Ind w v)).sum :=
      st_snd_sub A l (fun v => Ind w (nxt v)) (Ind w)
    have h2 : ((st A l).map (fun p => if nxt p.2 ∈ p.1 then (-2) * Ind w (nxt p.2) else 0)).sum
        = (-2) * annT A l w := by
      have e : ((st A l).map (fun p => if nxt p.2 ∈ p.1 then (-2) * Ind w (nxt p.2) else 0))
          = ((st A l).map (fun p => (-2) * (if nxt p.2 ∈ p.1 then Ind w (nxt p.2) else 0))) :=
        map_congr_pt (st A l) (fun p => by by_cases h : nxt p.2 ∈ p.1 <;> simp [h])
      rw [e, map_sum_mul_left]
      rfl
    have h3 : (l.map (fun v => Ind w (nxt v) - Ind w v)).sum
        = (-1) * (l.count w : ℤ) + (l.count z : ℤ) := by
      rw [map_congr_pt _ (fun v => Ind_diff hz hw)]
      rw [List.sum_map_add, sum_map_ite_mul l w (-1), sum_map_ite_mul l z 1]
      ring_nf
    rw [h1, h2, h3] at htel
    unfold kc
    push_cast
    linarith
  · have hwz : w.val = z.val := by omega
    have hwz' : w = z := Fin.ext hwz
    rw [hwz']
    have hAZ : Apre A z = (A.card : ℤ) := by
      unfold Apre Ind
      rw [Finset.sum_congr rfl (fun x _ => by rw [if_pos (by have := x.isLt; omega)])]
      simp
    have hBZ : Apre B z = (B.card : ℤ) := by
      unfold Apre Ind
      rw [Finset.sum_congr rfl (fun x _ => by rw [if_pos (by have := x.isLt; omega)])]
      simp
    have hcard := card_ann (n := n) hn A l hl
    rw [hB, ← annT_last hz] at hcard
    rw [hAZ, hBZ]
    linarith

end Strips11.ChipCycle

#print axioms Strips11.ChipCycle.Phi_telescope
#print axioms Strips11.ChipCycle.key_identity
#print axioms Strips11.ChipCycle.card_ann
