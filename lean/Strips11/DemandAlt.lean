/-
THE BINARY DEMAND IDENTITY (one direction): writes of `x` are bounded by the alternations of the reads.

For a `NoSelf` task and a shortest plan `π`, every variable `x` satisfies

    `wcnt π x ≤ alt (rdSeq π x) + 2`,

where `rdSeq π x` is the list of values read from `x` (in plan order) and `alt` counts adjacent
positions of a Boolean list with different values.

Proof.  In a plan without idle steps, consecutive writes of `x` write opposite values and every read of
`x` sees the current value; `noDeadWrite_of_shortest` puts a reader between a write and the next write.
So after the first write the reads of `x` run through the values of the writes.  The bound is proved by
induction along the plan, tracking the current value `s x` of `x`:
`wcnt π x ≤ alt (s x :: rdSeq π x) + 1`.

Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.TokWalk
import Strips11.M2Delta
import Strips11.Bounds

namespace Strips11

open Classical
open Strips11.Witness
open Strips11.Justify
open Strips11.TokWalk

namespace DemandAlt

variable {n : ℕ}

/-! ### Alternations of a Boolean list -/

/-- The number of adjacent positions of `l` carrying different values. -/
def alt : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = b then 0 else 1) + alt (b :: t)

theorem alt_cons_cons (a b : Bool) (t : List Bool) :
    alt (a :: b :: t) = (if a = b then 0 else 1) + alt (b :: t) := rfl

theorem alt_cons_le (a : Bool) (l : List Bool) : alt (a :: l) ≤ alt l + 1 := by
  cases l with
  | nil => simp [alt]
  | cons b t => rw [alt_cons_cons]; split_ifs <;> omega

theorem alt_le_cons (a : Bool) (l : List Bool) : alt l ≤ alt (a :: l) := by
  cases l with
  | nil => simp [alt]
  | cons b t => rw [alt_cons_cons]; omega

theorem alt_cons_le_ins (a b : Bool) (l : List Bool) : alt (a :: l) ≤ alt (a :: b :: l) := by
  cases l with
  | nil => simp only [alt]; omega
  | cons c t =>
      rw [alt_cons_cons a b (c :: t), alt_cons_cons a c t, alt_cons_cons b c t]
      cases a <;> cases b <;> cases c <;> simp <;> omega

/-- **`alt` is monotone under sublists.** -/
theorem alt_sublist {l₁ l₂ : List Bool} (h : l₁.Sublist l₂) :
    alt l₁ ≤ alt l₂ ∧ ∀ a, alt (a :: l₁) ≤ alt (a :: l₂) := by
  induction h with
  | slnil => simp [alt]
  | @cons l₁ l₂ b _ ih =>
      refine ⟨ih.1.trans (alt_le_cons b l₂), fun a => ?_⟩
      exact (ih.2 a).trans (alt_cons_le_ins a b l₂)
  | @cons_cons l₁ l₂ b _ ih =>
      refine ⟨ih.2 b, fun a => ?_⟩
      rw [alt_cons_cons, alt_cons_cons]
      have := ih.2 b
      omega


/-! ### Reads and the dead-write condition -/

/-- The values read from `x`, in plan order. -/
def rdSeq (π : List (Action (Fin n))) (x : Fin n) : List Bool :=
  (π.filter (fun a => decide (a.pre.var = x))).map (fun a => a.pre.val)

theorem rdSeq_cons (a : Action (Fin n)) (π : List (Action (Fin n))) (x : Fin n) :
    rdSeq (a :: π) x = if a.pre.var = x then a.pre.val :: rdSeq π x else rdSeq π x := by
  unfold rdSeq
  by_cases h : a.pre.var = x <;> simp [List.filter_cons, h]

/-- Structural dead-write condition for `x`: between two consecutive writes of `x` there is a reader. -/
def DW (x : Fin n) (π : List (Action (Fin n))) : Prop :=
  ∀ (A : List (Action (Fin n))) (w : Action (Fin n)) (B : List (Action (Fin n)))
    (w2 : Action (Fin n)) (D : List (Action (Fin n))),
    π = A ++ w :: (B ++ w2 :: D) → w.eff.var = x → w2.eff.var = x →
    (∀ b ∈ B, b.eff.var ≠ x) → ∃ b ∈ B, b.pre.var = x

theorem DW.tail {x : Fin n} {a : Action (Fin n)} {π : List (Action (Fin n))}
    (h : DW x (a :: π)) : DW x π := by
  intro A w B w2 D hπ hw hw2 hB
  exact h (a :: A) w B w2 D (by simp [hπ]) hw hw2 hB

/-- Split a list with a write of `x` at its first write. -/
theorem split_first_write (x : Fin n) :
    ∀ π : List (Action (Fin n)), (∃ a ∈ π, a.eff.var = x) →
      ∃ B w D, π = B ++ w :: D ∧ w.eff.var = x ∧ ∀ b ∈ B, b.eff.var ≠ x := by
  intro π
  induction π with
  | nil => rintro ⟨a, ha, _⟩; simp at ha
  | cons a t ih =>
      intro h
      by_cases ha : a.eff.var = x
      · exact ⟨[], a, t, by simp, ha, by simp⟩
      · have : ∃ b ∈ t, b.eff.var = x := by
          obtain ⟨b, hb, hbx⟩ := h
          rcases List.mem_cons.mp hb with rfl | hb
          · exact absurd hbx ha
          · exact ⟨b, hb, hbx⟩
        obtain ⟨B, w, D, hπ, hw, hB⟩ := ih this
        refine ⟨a :: B, w, D, by simp [hπ], hw, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hB b hb

/-- Before the first write, the first read of `x` sees the current value. -/
theorem head_rdSeq (T : Task (Fin n)) (x : Fin n) :
    ∀ (B : List (Action (Fin n))) (s : State (Fin n)) (R : List (Action (Fin n))),
      T.Valid s (B ++ R) → (∀ b ∈ B, b.eff.var ≠ x) → (∃ b ∈ B, b.pre.var = x) →
      (rdSeq (B ++ R) x).head? = some (s x) := by
  intro B
  induction B with
  | nil => intro s R _ _ h; obtain ⟨b, hb, _⟩ := h; simp at hb
  | cons b B ih =>
      intro s R hv hB hr
      obtain ⟨_, hsat, hv'⟩ := hv
      have hb : b.eff.var ≠ x := hB b (by simp)
      by_cases hbx : b.pre.var = x
      · have : s x = b.pre.val := by rw [← hbx]; exact hsat
        simp [rdSeq_cons, hbx, this]
      · have hr' : ∃ c ∈ B, c.pre.var = x := by
          obtain ⟨c, hc, hcx⟩ := hr
          rcases List.mem_cons.mp hc with rfl | hc
          · exact absurd hcx hbx
          · exact ⟨c, hc, hcx⟩
        have := ih (step s b) R hv' (fun c hc => hB c (by simp [hc])) hr'
        have hs : step s b x = s x := State.set_other s b.eff (Ne.symm hb)
        rw [List.cons_append, rdSeq_cons, if_neg hbx]
        rw [hs] at this
        exact this

/-! ### The induction along the plan -/

theorem wcnt_cons (a : Action (Fin n)) (π : List (Action (Fin n))) (x : Fin n) :
    M2Delta.wcnt (a :: π) x = (if a.eff.var = x then 1 else 0) + M2Delta.wcnt π x := by
  unfold M2Delta.wcnt
  by_cases h : a.eff.var = x <;> simp [List.filter_cons, h] <;> omega

theorem wcnt_le_alt_aux {T : Task (Fin n)} (hNS : M2Delta.NoSelf T) (x : Fin n) :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      T.Valid s π → M2Delta.NoIdle s π → DW x π →
      M2Delta.wcnt π x ≤ alt (s x :: rdSeq π x) + 1 := by
  intro π
  induction π with
  | nil => intro s _ _ _; simp [M2Delta.wcnt]
  | cons a π ih =>
      intro s hv hni hdw
      obtain ⟨ha, hsat, hv'⟩ := hv
      obtain ⟨hne, hni'⟩ := hni
      have hih := ih (step s a) hv' hni' hdw.tail
      rw [wcnt_cons, rdSeq_cons]
      by_cases hw : a.eff.var = x
      · -- a writes x
        have hpre : ¬ a.pre.var = x := by
          have := hNS a ha; rw [hw] at this; exact this
        rw [if_pos hw, if_neg hpre]
        have hsx : step s a x = a.eff.val := by
          rw [← hw]; exact State.set_same s a.eff
        have hdiff : s x ≠ a.eff.val := by
          intro hc
          apply hne
          apply State.set_eq_self
          show s a.eff.var = a.eff.val
          rw [hw]; exact hc
        by_cases hex : ∃ c ∈ π, c.eff.var = x
        · obtain ⟨B, w2, D, hπ, hw2, hB⟩ := split_first_write x π hex
          obtain ⟨b, hbB, hbr⟩ := hdw [] a B w2 D (by simp [hπ]) hw hw2 hB
          have hhd0 := head_rdSeq T x B (step s a) (w2 :: D) (hπ ▸ hv') hB ⟨b, hbB, hbr⟩
          rw [hsx] at hhd0
          have hhd : (rdSeq π x).head? = some a.eff.val := by rw [hπ]; exact hhd0
          obtain ⟨t, ht⟩ : ∃ t, rdSeq π x = a.eff.val :: t := by
            cases h : rdSeq π x with
            | nil => rw [h] at hhd; simp at hhd
            | cons d t => rw [h] at hhd; simp at hhd; exact ⟨t, by rw [hhd]⟩
          rw [hsx, ht] at hih
          rw [ht]
          have e1 : alt (s x :: a.eff.val :: t) = 1 + alt (a.eff.val :: t) := by
            rw [alt_cons_cons, if_neg hdiff]
          have e2 : alt (a.eff.val :: a.eff.val :: t) = alt (a.eff.val :: t) := by
            rw [alt_cons_cons]; simp
          omega
        · have h0 : M2Delta.wcnt π x = 0 := by
            apply M2Delta.wcnt_eq_zero_of_no_write
            intro c hc hcx; exact hex ⟨c, hc, hcx⟩
          omega
      · rw [if_neg hw]
        have hs : step s a x = s x := State.set_other s a.eff (Ne.symm hw)
        rw [hs] at hih
        by_cases hr : a.pre.var = x
        · have hv : s x = a.pre.val := by rw [← hr]; exact hsat
          rw [if_pos hr]
          have : alt (s x :: a.pre.val :: rdSeq π x) = alt (s x :: rdSeq π x) := by
            rw [alt_cons_cons, ← hv]; simp
          omega
        · rw [if_neg hr]; omega

/-! ### From shortest plans -/

theorem noIdle_of_noop :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)),
      (∀ (i : ℕ) (hi : i < π.length), step (run s (π.take i)) π[i] ≠ run s (π.take i)) →
      M2Delta.NoIdle s π := by
  intro π
  induction π with
  | nil => intro s _; trivial
  | cons a t ih =>
      intro s h
      refine ⟨by have := h 0 (by simp); simpa [run] using this, ih (step s a) ?_⟩
      intro i hi
      have := h (i + 1) (by simpa using hi)
      simpa [run] using this

theorem dw_of_shortest {T : Task (Fin n)} (hNS : M2Delta.NoSelf T) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) (x : Fin n) : DW x π := by
  intro A w B w2 D hπ hw hw2 hB
  have hndw := noDeadWrite_of_shortest hNS hsol hlen
  have hlenπ : π.length = A.length + 1 + B.length + 1 + D.length := by
    rw [hπ]; simp only [List.length_append, List.length_cons]; omega
  have hi : A.length < π.length := by omega
  let i : Fin π.length := ⟨A.length, hi⟩
  have hget : ∀ m, (π[A.length + 1 + m]? : Option (Action (Fin n))) =
      (B ++ w2 :: D)[m]? := by
    intro m
    rw [hπ, List.getElem?_append_right (by omega)]
    have : A.length + 1 + m - A.length = m + 1 := by omega
    rw [this]
    rfl
  have hwi : wvar π i = x := by
    have : π[A.length]? = some w := by rw [hπ]; simp
    have h2 : π[A.length]'hi = w := by
      have := List.getElem?_eq_getElem hi (l := π)
      rw [this] at *; simp_all
    show (π[A.length]'hi).eff.var = x
    rw [h2]; exact hw
  have hnxt : nxt π i ≤ A.length + 1 + B.length := by
    apply nxt_le_of π i (by show A.length < _; omega)
    rw [hwi]
    have := hget B.length
    have h3 : (B ++ w2 :: D)[B.length]? = some w2 := by simp
    rw [h3] at this
    simp [effAt, this, hw2]
  have hlt : nxt π i < π.length := by omega
  have hjl := hndw i hlt
  have hex := (not_iff_not.mpr (justL_eq_none_iff π i)).mp hjl
  push Not at hex
  obtain ⟨k, hk1, hk2, hk3⟩ := hex
  obtain ⟨m, rfl⟩ : ∃ m, k = A.length + 1 + m := ⟨k - A.length - 1, by
    have : A.length < k := hk1
    omega⟩
  have hm : m < B.length := by omega
  have := hget m
  rw [List.getElem?_append_left hm] at this
  have hmem : B[m] ∈ B := List.getElem_mem hm
  refine ⟨B[m], hmem, ?_⟩
  have h4 : preAt π (A.length + 1 + m) = some B[m].pre.var := by
    simp [preAt, this, List.getElem?_eq_getElem hm]
  rw [h4, hwi] at hk3
  exact Option.some.inj hk3

/-- **THE BINARY DEMAND INEQUALITY.**  In a shortest plan of a `NoSelf` task, the number of writes of
`x` is at most two more than the number of value alternations in the sequence of reads of `x`. -/
theorem wcnt_le_alt_reads {T : Task (Fin n)} (hNS : M2Delta.NoSelf T) {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = minLen T) (x : Fin n) :
    M2Delta.wcnt π x ≤ alt (rdSeq π x) + 2 := by
  have hni := noIdle_of_noop π T.init (Bounds.shortest_plan_no_noop T hsol hlen)
  have := wcnt_le_alt_aux hNS x π T.init hsol.1 hni (dw_of_shortest hNS hsol hlen x)
  have h2 := alt_cons_le (T.init x) (rdSeq π x)
  omega

#print axioms wcnt_le_alt_reads

end DemandAlt

end Strips11
