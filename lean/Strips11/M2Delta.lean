/-
  DIRECTION 2 (`Delta <= K`, per-position form) -- THE SINGLE-SOURCE CLASS.

  `Delta(D)` is the maximum number of distinct directed paths between a pair of nodes of the
  read->write digraph `D`.  Direction 2 asks whether `Delta <= K` forces `minLen <= C_K * n^2`,
  in PER-POSITION form, with `Delta` entering as the number of distinct SOURCES a position can
  be re-fed from.  This file settles `K = 1` as far as the re-feed mechanism goes.

  S1  the class `SrcMap T g`: every action writing `v` reads the single variable `g v`
      (choice-free form `SrcUniq T`, "one source per position"); `srcMap_of_srcUniq`.
  S2  `Delta <= 1` is a THEOREM for this class: in-degree at most one (`dep_eq_source`), every
      node that reaches `v` is an iterate of `v` (`reach_eq_iterate`), the nodes of a simple path
      into `v` lie on that orbit (`path_mem_orbit`), and a simple path into `v` is determined by
      its length (`path_unique_of_length`).  The class contains the certified extremal family
      `ringT` (`minLen = n(n-1)/2`, `M7Ring.ringT_minLen`): `srcUniq_ringT`.
  S3  THE RE-FEED INEQUALITY IN ITS TRUE FORM: for a valid no-idle plan, two consecutive writes
      of `v` with no write of `g v` between them must share their precondition literal
      (`between_writes_pre_eq`); they are then a GATE PAIR, and the later one is idle as soon as
      no two task actions share a precondition literal (`between_writes_idle`).  Hence in a class
      with `NoGate`, `wcnt pi v <= wcnt pi (g v) + 1` for EVERY variable in EVERY no-idle plan
      (`wcnt_le_source`) -- per position, no rank, no potential.
  S4  THE OBSTRUCTION: `ringT` has a gate pair at exactly one position (`ringT_not_noGate`) and
      there the inequality FAILS, on a certified shortest plan whose per-position profile is
      `n-1, n-2, ..., 1, 0` (`ringT_profile`, `ringT_gate_ineq_false`).  So no per-position law
      of this shape can contain `ringT`, and the datum a `Delta = 1` bound must charge is the GATE.
  S5  unrolling (`wcnt_le_iterate`) gives `minLen_le_cycle_bound`: the class bound reduces to a
      per-position bound at the positions lying on a `g`-cycle.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.ACap
import Strips11.Bounds
import Strips11.Residual
import Strips11.RingT

set_option maxHeartbeats 1000000

namespace Strips11
namespace M2Delta

open Strips11.ACap
open Strips11.Witness

variable {n : ℕ}

/-! ### S1  The class: one source per position -/

/-- **The class.** Every action writing `v` reads the single variable `g v`: position `v` is
re-fed from exactly one source. -/
def SrcMap (T : Task (Fin n)) (g : Fin n → Fin n) : Prop :=
  ∀ a ∈ T.acts, a.pre.var = g a.eff.var

/-- The same class without naming the map: all actions writing a position read one variable. -/
def SrcUniq (T : Task (Fin n)) : Prop :=
  ∀ a ∈ T.acts, ∀ a' ∈ T.acts, a.eff.var = a'.eff.var → a.pre.var = a'.pre.var

/-- **No gate pair**: no two task actions share a precondition literal.  Precisely the hypothesis
under which the per-position re-feed inequality of S3 holds. -/
def NoGate (T : Task (Fin n)) : Prop :=
  ∀ a ∈ T.acts, ∀ a' ∈ T.acts, a.pre = a'.pre → a = a'

/-- No action writes the variable it reads.  Self-flips are eliminable at no cost in length. -/
def NoSelf (T : Task (Fin n)) : Prop := ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var

/-- A plan in which every step changes the state. -/
def NoIdle (s : State (Fin n)) : List (Action (Fin n)) → Prop
  | [] => True
  | a :: t => step s a ≠ s ∧ NoIdle (step s a) t

/-- Number of steps of `pi` writing position `v` (to either value). -/
def wcnt (π : List (Action (Fin n))) (v : Fin n) : ℕ :=
  (π.filter (fun a => a.eff.var = v)).length

theorem wcnt_nil (v : Fin n) : wcnt ([] : List (Action (Fin n))) v = 0 := rfl

theorem wcnt_eq_zero_of_no_write (π : List (Action (Fin n))) (v : Fin n)
    (h : ∀ a ∈ π, a.eff.var ≠ v) : wcnt π v = 0 := by
  induction π with
  | nil => rfl
  | cons a t ih =>
      have ha : ¬ (a.eff.var = v) := h a (by simp)
      have ht : ∀ b ∈ t, b.eff.var ≠ v := fun b hb => h b (by simp [hb])
      have hstep : wcnt (a :: t) v = wcnt t v := by
        simp [wcnt, ha]
      rw [hstep, ih ht]

/-- A prefix of a no-idle plan is no-idle. -/
theorem noIdle_append_left (σ ρ : List (Action (Fin n))) :
    ∀ s : State (Fin n), NoIdle s (σ ++ ρ) → NoIdle s σ := by
  induction σ with
  | nil => intro s _; trivial
  | cons a t ih => intro s h; exact ⟨h.1, ih (step s a) h.2⟩

/-- **A source map exists as soon as each position has one source.** -/
theorem srcMap_of_srcUniq {T : Task (Fin n)} (h : SrcUniq T) : ∃ g : Fin n → Fin n, SrcMap T g := by
  classical
  refine ⟨fun v => if hv : ∃ a ∈ T.acts, a.eff.var = v then (Classical.choose hv).pre.var else v, ?_⟩
  intro a ha
  have hex : ∃ a' ∈ T.acts, a'.eff.var = a.eff.var := ⟨a, ha, rfl⟩
  have hspec := Classical.choose_spec hex
  show a.pre.var = (if hv : ∃ a' ∈ T.acts, a'.eff.var = a.eff.var
    then (Classical.choose hv).pre.var else a.eff.var)
  rw [dif_pos hex]
  exact h a ha _ hspec.1 hspec.2.symm

/-! ### S2  `Delta <= 1` for the class -/

/-- **In-degree at most one.**  Every `D`-edge into `v` starts at `g v`. -/
theorem dep_eq_source {T : Task (Fin n)} {g : Fin n → Fin n} (hg : SrcMap T g) {u v : Fin n}
    (h : Dep T u v) : u = g v := by
  obtain ⟨a, ha, h1, h2⟩ := h
  rw [← h1, ← h2]
  exact hg a ha

/-- **Every node that reaches `v` is an iterate of `v`**: one source, no second route. -/
theorem reach_eq_iterate {T : Task (Fin n)} {g : Fin n → Fin n} (hg : SrcMap T g) {u v : Fin n}
    (h : DepReach T u v) : ∃ k, u = g^[k] v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab hbc ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [dep_eq_source hg hab, hk, Function.iterate_succ_apply']

/-- A dependency path into `v`: consecutive nodes joined by `Dep`, last node `v`. -/
def IsDPath (T : Task (Fin n)) (v : Fin n) : List (Fin n) → Prop
  | [] => True
  | [x] => x = v
  | x :: y :: t => Dep T x y ∧ IsDPath T v (y :: t)

/-- **Every node of a dependency path into `v` reaches `v`.** -/
theorem isDPath_reach {T : Task (Fin n)} :
    ∀ (p : List (Fin n)) (v : Fin n), IsDPath T v p → ∀ x ∈ p, DepReach T x v := by
  intro p
  induction p with
  | nil => intro v _ x hx; exact absurd hx (by simp)
  | cons a t ih =>
      intro v hp x hx
      match t, hp with
      | [], hp =>
          have hav : a = v := hp
          subst hav
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Relation.ReflTransGen.refl
          · exact absurd hx (by simp)
      | b :: t', hp =>
          obtain ⟨hd, htl⟩ := hp
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Relation.ReflTransGen.head hd (ih v htl b (by simp))
          · exact ih v htl x (by simp [hx])

/-- **The nodes of a dependency path into `v` lie on the orbit of `v`.** -/
theorem path_mem_orbit {T : Task (Fin n)} {g : Fin n → Fin n} (hg : SrcMap T g) {v : Fin n}
    {p : List (Fin n)} (hp : IsDPath T v p) : ∀ x ∈ p, ∃ k, x = g^[k] v :=
  fun x hx => reach_eq_iterate hg (isDPath_reach p v hp x hx)

/-- **A simple dependency path into `v` is determined by its length.** -/
theorem path_unique_of_length {T : Task (Fin n)} {g : Fin n → Fin n} (hg : SrcMap T g) :
    ∀ (p : List (Fin n)) (v : Fin n), IsDPath T v p → p.Nodup →
      ∀ (q : List (Fin n)), IsDPath T v q → q.Nodup → p.length = q.length → p = q := by
  intro p
  induction p with
  | nil =>
      intro v _ _ q _ _ hlen
      have hq : q = [] := List.length_eq_zero_iff.mp hlen.symm
      rw [hq]
  | cons a t ih =>
      intro v hp hnd q hq hndq hlen
      match q, hq, hlen with
      | [], hq, hlen => simp at hlen
      | b :: t', hq, hlen =>
          cases t with
          | nil =>
              have hav : a = v := hp
              have hqlen : t' = [] := by simpa using hlen
              subst hqlen
              have hbv : b = v := hq
              rw [hav, hbv]
          | cons c t'' =>
              obtain ⟨hd, htl⟩ := hp
              match t', hq with
              | [], hq => simp at hlen
              | d :: t''', hq =>
                  obtain ⟨hd', htl'⟩ := hq
                  have hlen' : (c :: t'').length = (d :: t''').length := by simpa using hlen
                  have hnd' : (c :: t'').Nodup := (List.nodup_cons.mp hnd).2
                  have hndq' : (d :: t''').Nodup := (List.nodup_cons.mp hndq).2
                  have heq : (c :: t'') = (d :: t''') := ih v htl hnd' (d :: t''') htl' hndq' hlen'
                  have hc : a = g c := dep_eq_source hg hd
                  have hc' : b = g d := dep_eq_source hg hd'
                  have hcd : c = d := by
                    have h := congrArg List.head? heq
                    simpa using h
                  subst hcd
                  rw [hc, hc', heq]

/-! ### S3  The re-feed inequality in its true form -/

/-- A variable that no step of the plan writes keeps its value. -/
theorem run_eq_of_forall_ne :
    ∀ (π : List (Action (Fin n))) (s : State (Fin n)) (x : Fin n),
      (∀ a ∈ π, a.eff.var ≠ x) → run s π x = s x := by
  intro π
  induction π with
  | nil => intro s x _; rfl
  | cons a t ih =>
      intro s x h
      have ha : a.eff.var ≠ x := h a (by simp)
      have ht : ∀ b ∈ t, b.eff.var ≠ x := fun b hb => h b (by simp [hb])
      show run (step s a) t x = s x
      rw [ih (step s a) x ht]
      exact State.set_other s a.eff (Ne.symm ha)

/-- **The re-feed obstruction, exact form.**  Take a valid plan and two consecutive writes of a
position `v` with no write of the source `g v` in between.  Then the two actions share their
precondition literal: the second write had nothing new to read. -/
theorem between_writes_pre_eq {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    (hself : NoSelf T) {s : State (Fin n)} {α β γ : List (Action (Fin n))}
    {a b : Action (Fin n)} {v : Fin n}
    (hV : T.Valid s (α ++ a :: β ++ b :: γ))
    (hav : a.eff.var = v) (hbv : b.eff.var = v)
    (hβv : ∀ z ∈ β, z.eff.var ≠ v) (hβg : ∀ z ∈ β, z.eff.var ≠ g v) :
    a.pre = b.pre := by
  -- validity of the two pieces
  have hV' : T.Valid s ((α ++ a :: β) ++ (b :: γ)) := hV
  have h1 : T.Valid s (α ++ a :: β) :=
    ((Bounds.valid_append T s (α ++ a :: β) (b :: γ)).mp hV').1
  have h2 : T.Valid (run s (α ++ a :: β)) (b :: γ) :=
    ((Bounds.valid_append T s (α ++ a :: β) (b :: γ)).mp hV').2
  -- the two actions are task actions
  have haT : a ∈ T.acts := by
    have h3 : T.Valid (run s α) (a :: β) :=
      ((Bounds.valid_append T s α (a :: β)).mp h1).2
    exact h3.1
  have hbT : b ∈ T.acts := h2.1
  -- their precondition variables
  have hpa : a.pre.var = g v := by rw [hsrc a haT, hav]
  have hpb : b.pre.var = g v := by rw [hsrc b hbT, hbv]
  -- `g v` is not the written position
  have hne : g v ≠ v := by
    intro hcon
    have h2' := hself a haT
    rw [hpa, hcon, hav] at h2'
    exact h2' rfl
  -- the read value at `a`
  have hprea : run s α (g v) = a.pre.val := by
    have h3 : T.Valid (run s α) (a :: β) :=
      ((Bounds.valid_append T s α (a :: β)).mp h1).2
    have h4 : (run s α).Sat a.pre := h3.2.1
    rw [← hpa]
    exact h4
  -- nothing in `a :: β` writes `g v`
  have hstep : run s (α ++ a :: β) (g v) = run s α (g v) := by
    rw [Bounds.run_append]
    exact run_eq_of_forall_ne (a :: β) (run s α) (g v) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hav]; exact fun h => hne h.symm
      · exact hβg z hz)
  -- the read value at `b`
  have hpreb : run s (α ++ a :: β) (g v) = b.pre.val := by
    have h4 : (run s (α ++ a :: β)).Sat b.pre := h2.2.1
    rw [← hpb]
    exact h4
  have hval : a.pre.val = b.pre.val := by rw [← hprea, ← hstep, hpreb]
  have hvar : a.pre.var = b.pre.var := by rw [hpa, hpb]
  have hvall : a.pre.val = b.pre.val := hval
  cases hp : a.pre with
  | mk av aval =>
    cases hq : b.pre with
    | mk bv bval =>
      simp only [hp, hq] at hvar hvall ⊢
      rw [hvar, hvall]

/-- **A gate pair is idle.**  With no two task actions sharing a precondition literal, two
consecutive writes of `v` with no write of `g v` between them make the second one a no-op. -/
theorem between_writes_idle {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    (hgate : NoGate T) (hself : NoSelf T) {s : State (Fin n)} {α β γ : List (Action (Fin n))}
    {a b : Action (Fin n)} {v : Fin n}
    (hV : T.Valid s (α ++ a :: β ++ b :: γ))
    (hav : a.eff.var = v) (hbv : b.eff.var = v)
    (hβv : ∀ z ∈ β, z.eff.var ≠ v) (hβg : ∀ z ∈ β, z.eff.var ≠ g v) :
    step (run s (α ++ a :: β)) b = run s (α ++ a :: β) := by
  have hpre := between_writes_pre_eq hsrc hself hV hav hbv hβv hβg
  have hV' : T.Valid s ((α ++ a :: β) ++ (b :: γ)) := hV
  have h2 : T.Valid (run s (α ++ a :: β)) (b :: γ) :=
    ((Bounds.valid_append T s (α ++ a :: β) (b :: γ)).mp hV').2
  have hbT : b ∈ T.acts := h2.1
  have haT : a ∈ T.acts := by
    have h1 : T.Valid s (α ++ a :: β) :=
      ((Bounds.valid_append T s (α ++ a :: β) (b :: γ)).mp hV').1
    exact ((Bounds.valid_append T s α (a :: β)).mp h1).2.1
  have hab : a = b := hgate a haT b hbT hpre
  -- `b` writes the value the position already holds
  have hvalEq : a.eff.val = b.eff.val := by rw [hab]
  have hsame : run s (α ++ a :: β) b.eff.var = b.eff.val := by
    rw [hbv]
    -- the value of `v` after `a`, unchanged through `β`
    have hunch : run s (α ++ a :: β) v = step (run s α) a v := by
      rw [Bounds.run_append]
      exact run_eq_of_forall_ne β (step (run s α) a) v hβv
    rw [hunch, ← hav, step, State.set_same, hvalEq]
  have hgoal : step (run s (α ++ a :: β)) b = run s (α ++ a :: β) := by
    show (run s (α ++ a :: β)).set b.eff = run s (α ++ a :: β)
    exact State.set_eq_self (s := run s (α ++ a :: β)) (l := b.eff) hsame
  exact hgoal

/-- A "dangling" write of `v`: the last step of `ρ` writing `v` or `g v` writes `v`. -/
def Dangle (g : Fin n → Fin n) (v : Fin n) (ρ : List (Action (Fin n))) : Prop :=
  ∃ (q : List (Action (Fin n))) (c : Action (Fin n)) (β : List (Action (Fin n))),
    ρ = q ++ c :: β ∧ c.eff.var = v ∧ (∀ z ∈ β, z.eff.var ≠ v) ∧
      (∀ z ∈ β, z.eff.var ≠ g v)

/-- A suffix of a no-idle plan is no-idle from the state it starts in. -/
theorem noIdle_append_right (σ ρ : List (Action (Fin n))) :
    ∀ s : State (Fin n), NoIdle s (σ ++ ρ) → NoIdle (run s σ) ρ := by
  induction σ with
  | nil => intro s h; rw [List.nil_append] at h; exact h
  | cons b t ih => intro s h; exact ih (step s b) h.2

/-- **The per-position re-feed inequality.**  In a class with one source per position and no gate
pair, EVERY no-idle plan writes a position at most once more often than its source. -/
theorem wcnt_le_source {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    (hgate : NoGate T) (hself : NoSelf T) {s : State (Fin n)} {π : List (Action (Fin n))}
    (hv : T.Valid s π) (hid : NoIdle s π) (v : Fin n) :
    wcnt π v ≤ wcnt π (g v) + 1 := by
  by_cases hgv : g v = v
  · rw [hgv]
    omega
  have key : ∀ (ρ : List (Action (Fin n))) (s : State (Fin n)), T.Valid s ρ → NoIdle s ρ →
      ((¬ Dangle g v ρ) → wcnt ρ v ≤ wcnt ρ (g v)) ∧
      (wcnt ρ v ≤ wcnt ρ (g v) + 1) := by
    intro ρ
    induction ρ using List.reverseRecOn with
    | nil =>
        intro s _ _
        refine ⟨?_, ?_⟩ <;> simp [wcnt_nil]
    | append_singleton p a ih =>
        intro s hvρ hidρ
        have hsplit := (Bounds.valid_append T s p [a]).mp (by simpa using hvρ)
        have hvp : T.Valid s p := hsplit.1
        have hvlast : T.Valid (run s p) [a] := hsplit.2
        have hmem : a ∈ T.acts := hvlast.1
        have hnid : NoIdle s p := noIdle_append_left p [a] s (by simpa using hidρ)
        obtain ⟨ih1, ih2⟩ := ih s hvp hnid
        have hcount : wcnt (p ++ [a]) v = wcnt p v + (if a.eff.var = v then 1 else 0) := by
          simp only [wcnt, List.filter_append, List.filter_cons, List.filter_nil]
          by_cases h : a.eff.var = v <;> simp [h]
        have hcountg : wcnt (p ++ [a]) (g v) =
            wcnt p (g v) + (if a.eff.var = g v then 1 else 0) := by
          simp only [wcnt, List.filter_append, List.filter_cons, List.filter_nil]
          by_cases h : a.eff.var = g v <;> simp [h]
        constructor
        · -- C1: with no dangling write the two counts are matched
          intro hno
          rw [hcountg, hcount]
          by_cases hav : a.eff.var = v
          · exfalso
            exact hno ⟨p, a, [], by simp, hav, by simp, by simp⟩
          · by_cases hgw : a.eff.var = g v
            · rw [if_neg hav, if_pos hgw]
              omega
            · have hno' : ¬ Dangle g v p := by
                intro ⟨q, c, β, heq, hcv, h1, h2⟩
                refine hno ⟨q, c, β ++ [a], ?_, hcv, ?_, ?_⟩
                · simp [heq]
                · intro z hz
                  rcases List.mem_append.mp hz with hz | hz
                  · exact h1 z hz
                  · rw [List.mem_singleton.mp hz]; exact hav
                · intro z hz
                  rcases List.mem_append.mp hz with hz | hz
                  · exact h2 z hz
                  · rw [List.mem_singleton.mp hz]; exact hgw
              have hp := ih1 hno'
              rw [if_neg hav, if_neg hgw]
              omega
        · -- C2: the sharp count
          rw [hcountg, hcount]
          by_cases hav : a.eff.var = v
          · have hgw : ¬ (a.eff.var = g v) := by rw [hav]; exact fun h => hgv h.symm
            have hno' : ¬ Dangle g v p := by
              intro ⟨q, c, β, heq, hcv, h1, h2⟩
              have hV : T.Valid s (q ++ c :: β ++ a :: ([] : List (Action (Fin n)))) := by
                have he : q ++ c :: β ++ a :: ([] : List (Action (Fin n))) = p ++ [a] := by
                  simp [heq]
                rw [he]
                simpa using hvρ
              have hidle := between_writes_idle hsrc hgate hself hV hcv hav h1 h2
              have hnid2 : NoIdle (run s (q ++ c :: β)) [a] := by
                apply noIdle_append_right (q ++ c :: β) [a] s
                rw [← heq]
                simpa using hidρ
              exact hnid2.1 hidle
            have hp := ih1 hno'
            rw [if_pos hav, if_neg hgw]
            omega
          · rw [if_neg hav]
            by_cases hgw : a.eff.var = g v
            · rw [if_pos hgw]; omega
            · rw [if_neg hgw]; omega
  exact (key π s hv hid).2

/-- Iterating the re-feed inequality along the source map. -/
theorem wcnt_le_iterate {T : Task (Fin n)} {g : Fin n → Fin n} (hsrc : SrcMap T g)
    (hgate : NoGate T) (hself : NoSelf T) {s : State (Fin n)} {π : List (Action (Fin n))}
    (hv : T.Valid s π) (hid : NoIdle s π) (v : Fin n) :
    ∀ k, wcnt π v ≤ wcnt π (g^[k] v) + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := wcnt_le_source hsrc hgate hself hv hid (g^[k] v)
      have hg : g^[k+1] v = g (g^[k] v) :=
        ((by rw [Function.iterate_succ_apply'] : g (g^[k] v) = g^[k+1] v)).symm
      rw [hg]
      omega

/-! ### S4  The obstruction: `ringT` has a gate pair, and the inequality fails there -/

namespace RingObstruction

open Strips11.M7Ring

theorem writeFrom_eff (L : ℕ) (v : Bool) (i : Fin (L+1)) :
    (writeFrom L v i).eff.var = i := by
  unfold writeFrom
  split
  · rename_i h
    cases v
    · simp only [Bool.false_eq_true, if_false, gateZero_eff]
      exact Fin.ext (by simp [h])
    · simp only [if_true, gateOne_eff]
      exact Fin.ext (by simp [h])
  · rfl

/-- The source of a position in `ringT`: `lastV` for position `0`, the predecessor otherwise. -/
def predV (L : ℕ) (x : Fin (L+1)) : Fin (L+1) :=
  if x.val = 0 then lastV L else ⟨x.val - 1, by omega⟩

theorem writeFrom_pre_var (L : ℕ) (v : Bool) (i : Fin (L+1)) :
    (writeFrom L v i).pre.var = predV L i := by
  unfold writeFrom predV
  split
  · rename_i h
    cases v
    · simp only [Bool.false_eq_true, if_false, gateZero_pre]
    · simp only [if_true, gateOne_pre]
  · rename_i h
    exact Fin.ext rfl

/-- **Every action of `ringT` that writes a position reads its fixed source.** -/
theorem ringT_pre_eq (L : ℕ) {b : Action (Fin (L+1))} (hb : b ∈ (ringT L).acts) :
    b.pre.var = predV L b.eff.var := by
  rcases Finset.mem_union.mp hb with h | h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    rw [writeFrom_pre_var, writeFrom_eff]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    rw [writeFrom_pre_var, writeFrom_eff]

/-- **One source per position holds for `ringT`**: the class contains the extremal family. -/
theorem srcUniq_ringT (L : ℕ) : SrcUniq (ringT L) := by
  intro a ha a' ha' heff
  rw [ringT_pre_eq L ha, ringT_pre_eq L ha', heff]

/-- `ringT` has no self-read action (for `L >= 1`). -/
theorem noSelf_ringT (L : ℕ) (hL : 1 ≤ L) : NoSelf (ringT L) := by
  intro a ha
  rw [ringT_pre_eq L ha]
  intro hcon
  unfold predV at hcon
  by_cases h0 : a.eff.var.val = 0
  · rw [if_pos h0] at hcon
    have h2 : (lastV L).val = a.eff.var.val := by rw [hcon]
    simp only [lastV_val] at h2
    omega
  · rw [if_neg h0] at hcon
    have h2 : a.eff.var.val - 1 = a.eff.var.val := by simpa using congrArg Fin.val hcon
    omega

/-- **`ringT` is NOT a `NoGate` task**: position `0` has two actions with one precondition. -/
theorem ringT_not_noGate (L : ℕ) : ¬ NoGate (ringT L) := by
  intro h
  have h1 : gateOne L ∈ (ringT L).acts := by
    have h := writeFrom_mem (L := L) true (⟨0, Nat.succ_pos L⟩ : Fin (L+1))
    rw [writeFrom_zero' (L := L) true] at h
    simpa using h
  have h2 : gateZero L ∈ (ringT L).acts := by
    have h := writeFrom_mem (L := L) false (⟨0, Nat.succ_pos L⟩ : Fin (L+1))
    rw [writeFrom_zero' (L := L) false] at h
    simpa using h
  have hpre : (gateOne L).pre = (gateZero L).pre := by rw [gateOne_pre, gateZero_pre]
  have heq := h _ h1 _ h2 hpre
  have hv : (gateOne L).eff.val = (gateZero L).eff.val := by rw [heq]
  rw [gateOne_val, gateZero_val] at hv
  exact Bool.noConfusion hv

/-- The gate pair has one source, one precondition, and two different effects. -/
theorem ringT_gate_pair (L : ℕ) :
    (gateOne L).pre.var = (gateZero L).pre.var ∧ (gateOne L).pre = (gateZero L).pre ∧
      (gateOne L).eff.var = (gateZero L).eff.var ∧ (gateOne L).eff.val ≠ (gateZero L).eff.val ∧
      gateOne L ≠ gateZero L := by
  refine ⟨by rw [gateOne_pre, gateZero_pre], by rw [gateOne_pre, gateZero_pre],
    by rw [gateOne_eff, gateZero_eff], ?_, ?_⟩
  · rw [gateOne_val, gateZero_val]; decide
  · intro h
    have hv : (gateOne L).eff.val = (gateZero L).eff.val := by rw [h]
    rw [gateOne_val, gateZero_val] at hv
    exact Bool.noConfusion hv

/-- The 3-step plan of `ringT 2`: the two gate writes and one copy. -/
def ringPlan2 : List (Action (Fin 3)) :=
  [gateOne 2, ⟨⟨⟨0, by decide⟩, true⟩, ⟨⟨1, by decide⟩, true⟩⟩, gateZero 2]

theorem ringPlan2_valid : (ringT 2).Valid (ringT 2).init ringPlan2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals decide

theorem ringPlan2_solves : (ringT 2).Solves ringPlan2 := by
  refine ⟨ringPlan2_valid, ?_⟩
  intro l hl
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hl
  have h : ∀ i : Fin 3, (run (ringT 2).init ringPlan2) i = tgt 2 i := by decide
  exact h j

theorem ringPlan2_length : ringPlan2.length = 3 := rfl

theorem ringPlan2_wcnt_zero : wcnt ringPlan2 ⟨0, by decide⟩ = 2 := by decide

theorem ringPlan2_wcnt_last : wcnt ringPlan2 (lastV 2) = 0 := by decide

/-- **The re-feed inequality FAILS on the certified extremal family.**  On a shortest plan of
`ringT 2` the gate position `0` is written twice while its unique source `lastV 2` is never
written: `wcnt 0 = 2 > wcnt (g 0) + 1 = 1`. -/
theorem ringT_reFeed_fails :
    ¬ (wcnt ringPlan2 (⟨0, by decide⟩ : Fin 3) ≤ wcnt ringPlan2 (lastV 2) + 1) := by
  rw [ringPlan2_wcnt_zero, ringPlan2_wcnt_last]
  decide

end RingObstruction

/-! ### S5  The class bound reduces to a per-position bound at `g`-cycles -/

theorem wcnt_cons' (a : Action (Fin n)) (t : List (Action (Fin n))) (v : Fin n) :
    wcnt (a :: t) v = wcnt t v + (if a.eff.var = v then 1 else 0) := by
  simp only [wcnt, List.filter_cons]
  by_cases h : a.eff.var = v <;> simp [h]

theorem sum_wcnt (π : List (Action (Fin n))) : (∑ v : Fin n, wcnt π v) = π.length := by
  induction π with
  | nil => simp [wcnt_nil]
  | cons a t ih =>
      have hstep : ∀ v : Fin n, wcnt (a :: t) v = wcnt t v + (if a.eff.var = v then 1 else 0) :=
        fun v => wcnt_cons' a t v
      simp only [hstep, Finset.sum_add_distrib, ih]
      have hind : (∑ v : Fin n, (if a.eff.var = v then 1 else 0)) = 1 := by
        rw [Finset.sum_eq_single a.eff.var]
        · simp
        · intro b _ hb
          rw [if_neg (fun h => hb h.symm)]
        · intro hmem
          exact absurd (Finset.mem_univ a.eff.var) hmem
      rw [hind]
      simp

/-- **The class bound reduces to the cycle positions.**  In a one-source, gate-free, self-read-free
task, a shortest no-idle plan is bounded by the depth-to-cycle function `kk` plus the WRITE COUNTS
AT THE CYCLE POSITIONS: `minLen <= sum kk + sum (wcnt (c v))`. -/
theorem minLen_le_depth_add_cycle_writes {T : Task (Fin n)} {g : Fin n → Fin n}
    (hsrc : SrcMap T g) (hgate : NoGate T) (hself : NoSelf T)
    {π : List (Action (Fin n))} (hval : T.Valid T.init π)
    (hno : NoIdle T.init π) (hlen : π.length = minLen T)
    (c : Fin n → Fin n) (kk : Fin n → ℕ) (hk : ∀ v, g^[kk v] v = c v) :
    minLen T ≤ (∑ v : Fin n, kk v) + ∑ v : Fin n, wcnt π (c v) := by
  have h1 : ∀ v : Fin n, wcnt π v ≤ wcnt π (c v) + kk v := by
    intro v
    have := wcnt_le_iterate hsrc hgate hself hval hno v (kk v)
    rw [hk v] at this
    exact this
  calc minLen T = π.length := hlen.symm
    _ = ∑ v : Fin n, wcnt π v := (sum_wcnt π).symm
    _ ≤ ∑ v : Fin n, (wcnt π (c v) + kk v) := Finset.sum_le_sum (fun v _ => h1 v)
    _ = (∑ v : Fin n, wcnt π (c v)) + ∑ v : Fin n, kk v := Finset.sum_add_distrib
    _ = (∑ v : Fin n, kk v) + ∑ v : Fin n, wcnt π (c v) := by ring

/-- **The `C n^2` shape**, with the two per-position parameters explicit: `K` bounds the number of
iterations a position needs to reach its cycle, `B` the number of writes of a cycle position. -/
theorem minLen_le_mul_add_of_cycle_writes {T : Task (Fin n)} {g : Fin n → Fin n}
    (hsrc : SrcMap T g) (hgate : NoGate T) (hself : NoSelf T)
    {π : List (Action (Fin n))} (hval : T.Valid T.init π)
    (hno : NoIdle T.init π) (hlen : π.length = minLen T)
    (c : Fin n → Fin n) (kk : Fin n → ℕ) (hk : ∀ v, g^[kk v] v = c v)
    (K B : ℕ) (hK : ∀ v, kk v ≤ K) (hB : ∀ v, wcnt π (c v) ≤ B) :
    minLen T ≤ n * K + n * B := by
  have hmain := minLen_le_depth_add_cycle_writes hsrc hgate hself hval hno hlen c kk hk
  have h1 : (∑ v : Fin n, kk v) ≤ n * K := by
    have := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hK v)
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using this
  have h2 : (∑ v : Fin n, wcnt π (c v)) ≤ n * B := by
    have := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hB v)
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using this
  omega

#print axioms Strips11.M2Delta.srcMap_of_srcUniq
#print axioms Strips11.M2Delta.reach_eq_iterate
#print axioms Strips11.M2Delta.path_unique_of_length
#print axioms Strips11.M2Delta.between_writes_pre_eq
#print axioms Strips11.M2Delta.between_writes_idle
#print axioms Strips11.M2Delta.wcnt_le_source
#print axioms Strips11.M2Delta.wcnt_le_iterate
#print axioms Strips11.M2Delta.RingObstruction.srcUniq_ringT
#print axioms Strips11.M2Delta.RingObstruction.ringT_not_noGate
#print axioms Strips11.M2Delta.RingObstruction.ringT_reFeed_fails
#print axioms Strips11.M2Delta.minLen_le_depth_add_cycle_writes
#print axioms Strips11.M2Delta.minLen_le_mul_add_of_cycle_writes

/-- A point of a `g`-cycle: some positive iterate returns to it. -/
def IsCyclePoint (g : Fin n → Fin n) (x : Fin n) : Prop := ∃ j : ℕ, 0 < j ∧ g^[j] x = x

/-- **Every orbit of a self-map of `Fin n` reaches a cycle point within `n-1` steps.** -/
theorem exists_cycle_iterate (g : Fin n → Fin n) (v : Fin n) :
    ∃ k : ℕ, k ≤ n - 1 ∧ IsCyclePoint g (g^[k] v) := by
  by_contra h
  have hinj : Function.Injective (fun i : Fin (n+1) => g^[i.val] v) := by
    intro i j hij
    by_contra hne
    apply h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · refine ⟨i.val, by omega, j.val - i.val, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact hij.symm
    · refine ⟨j.val, by omega, i.val - j.val, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact hij
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

/-- **THE CLASS BOUND, in per-position form.**  For a task with one source per position, no gate
pair and no self-read action, a shortest no-idle plan is at most `n^2 + n * B`, where `B` is the
maximum number of writes of a position that lies ON a `g`-cycle.  So for `Δ = 1` tasks the whole
question of a quadratic bound is the per-position statement *at cycle positions* — which is exactly
where `ringT`'s gate pair sits (`RingObstruction.ringT_reFeed_fails`). -/
theorem minLen_le_sq_add_cycle_writes {T : Task (Fin n)} {g : Fin n → Fin n}
    (hsrc : SrcMap T g) (hgate : NoGate T) (hself : NoSelf T)
    {π : List (Action (Fin n))} (hval : T.Valid T.init π) (hno : NoIdle T.init π)
    (hlen : π.length = minLen T) (B : ℕ)
    (hB : ∀ v : Fin n, IsCyclePoint g v → wcnt π v ≤ B) :
    minLen T ≤ n * n + n * B := by
  classical
  have hex : ∀ v : Fin n, ∃ k : ℕ, k ≤ n - 1 ∧ IsCyclePoint g (g^[k] v) :=
    fun v => exists_cycle_iterate g v
  choose kk hkk using hex
  refine minLen_le_mul_add_of_cycle_writes hsrc hgate hself hval hno hlen
    (fun v => g^[kk v] v) kk (fun v => rfl) n B ?_ ?_
  · intro v
    have := (hkk v).1
    omega
  · intro v
    exact hB _ (hkk v).2

#print axioms Strips11.M2Delta.exists_cycle_iterate
#print axioms Strips11.M2Delta.minLen_le_sq_add_cycle_writes

end M2Delta
end Strips11
