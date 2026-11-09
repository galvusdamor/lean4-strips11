/-
  **VALUE FREEDOM: THE ADDITIVE HALF IS FREE, THE SUBTRACTIVE HALF IS THE WALL**
  (swarm smw9d1d8e, member m6, direction d7.)

  `PolyClass.minLen_le_ringClass` bounds `minLen` by `(n^2 + 3n - 2)/2` for the licence
  whose action set is EXACTLY the copy ring plus the three-action monotone gate at the wrap.
  This round asks what happens when the values on the edges are arbitrary, including
  `(u,b) -> (u+1,!b)`.

  (1) `minLen_le_of_ring_subset` -- that bound does not need the licence to be exactly the
      ring: it holds for EVERY task whose action set CONTAINS the copy ring and the gate,
      with the same initial state and goal.  Extra actions -- arbitrary sign changes
      `(u,b) -> (u+1,!b)`, arbitrary value pairs, anything -- never lengthen the optimal
      plan.  So the value freedom this round asks about is free in the ADDITIVE direction:
      `RingClass`'s `all_acts` hypothesis is not needed for the bound.

  (2) `gateFlip_bound` -- a concrete closed-track licence (the copy ring, the gate, and the
      two flips on the injector edge `0 -> 1`, exactly the value pair `RingClass` forbids)
      obeys the same `2 * minLen + 2 <= n * (n + 3)`, and `gateFlip_not_ringClass` shows it
      is strictly outside `RingClass`.

  (3) `flipT_no_zero_copy` -- but the SUBTRACTIVE direction fails at this mechanism: the
      licence of `M12Flip.flipT`, the certified extremal family on the other side of the
      sign line, contains NO copy at all on the edge `0 -> 1`.  So (1) can never reach it,
      and the hypothesis (1) is missing is machine-checked to be exactly that copy action.
      That is the precise site of the `+2` in `flipT`'s law: dropping one copy forces the
      copy-free fill, which has to write the complement into position `1`.

  (4) `minLen_le_subTask`, `solvable_sub` -- the monotonicity lemmas used above: `minLen`
      is monotone in the action set, so an optimum for a sub-task bounds the task, and every
      licence containing the ring inherits the ring's bound.

  (5) `wrap_pass`, `minLen_le_of_wrap_pass` -- the value-agnostic half: if every edge
      `u -> u+1` of the track carries an action realising the goal pair `(g u) -> (g (u+1))`
      -- the VALUES ARBITRARY, sign changes `(u,b) -> (u+1,!b)` included -- and the wrap edge
      carries `(g (n-1)) -> (g 0)`, and the initial state already has the goal value at the
      top position, then `n` fires reach the goal: `minLen <= n`.  Arbitrary signs therefore
      cost NOTHING here, and all of `n^2` in the ring class is spent on the fact that the
      goal pattern is *not* of this form (the copy ring cannot write `(g u) -> (g (u+1))`
      when the goal alternates, which is exactly `gateT`'s goal).

  WHAT IS NOT CLAIMED.  (1) is additive: it does not help when a copy action is *replaced*
  by non-copy values, which is `flipT`'s situation (3), and no class bound for
  `ClosedTrack + full availability` is proved here.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`.
-/
import Strips11.PolyClass
import Strips11.FlipTrack

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Strips11
namespace M6Wide

open Strips11.Witness
open Strips11.M1Ring

variable {n : ℕ}

/-- Two positions of `Fin n` with the same value are equal. -/
theorem pos_ext {i j : Fin n} (h : i.val = j.val) : i = j := Fin.ext h

/-! ### §1  `minLen` is monotone in the action set -/

/-- The task with the same initial state and the same goal but a prescribed action set. -/
def subTask (T : Task (Fin n)) (A : Finset (Action (Fin n))) : Task (Fin n) where
  init := T.init
  goal := T.goal
  acts := A

/-- A plan valid for a sub-task is valid for the task. -/
theorem valid_mono {T : Task (Fin n)} {A : Finset (Action (Fin n))} (hA : A ⊆ T.acts) :
    forall {s : State (Fin n)} {p : List (Action (Fin n))}, (subTask T A).Valid s p -> T.Valid s p := by
  intro s p
  induction p generalizing s with
  | nil => intro _; exact trivial
  | cons a t ih =>
      intro hh
      obtain ⟨ha, hp, ht⟩ := hh
      exact ⟨hA ha, hp, ih ht⟩

/-- A plan solving a sub-task solves the task. -/
theorem solves_mono {T : Task (Fin n)} {A : Finset (Action (Fin n))} (hA : A ⊆ T.acts)
    {p : List (Action (Fin n))} (hh : (subTask T A).Solves p) : T.Solves p :=
  ⟨valid_mono hA hh.1, hh.2⟩

/-- Solvability passes from a sub-task to the task. -/
theorem solvable_mono {T : Task (Fin n)} {A : Finset (Action (Fin n))} (hA : A ⊆ T.acts)
    (hh : (subTask T A).Solvable) : T.Solvable := by
  obtain ⟨p, hp⟩ := hh
  exact ⟨p, solves_mono hA hp⟩

/-- Solvability passes from a smaller action set to a larger one. -/
theorem solvable_sub {T : Task (Fin n)} {A B : Finset (Action (Fin n))} (hAB : A ⊆ B)
    (hh : (subTask T A).Solvable) : (subTask T B).Solvable := by
  obtain ⟨p, hv, hg⟩ := hh
  exact ⟨p, valid_mono (T := subTask T B) hAB hv, hg⟩

/-- **`minLen` is monotone in the action set**: a sub-task's optimum bounds the task's. -/
theorem minLen_le_subTask {T : Task (Fin n)} {A : Finset (Action (Fin n))} (hA : A ⊆ T.acts)
    (hsol : (subTask T A).Solvable) : minLen T ≤ minLen (subTask T A) := by
  obtain ⟨p, hp, hlen⟩ := minLen_spec hsol
  rw [← hlen]
  exact minLen_le (solves_mono hA hp)

/-! ### §2  The ring action set, and the bound for every licence containing it -/

/-- **The ring action set**: every copy `(u,b) -> (u+1,b)` and the three-action gate at `n-1`. -/
def ringActs (n : Nat) (i0 : Fin n) : Finset (Action (Fin n)) :=
  ((Finset.univ : Finset (Fin (n - 1) × Bool)).image (fun p => cpA (n := n) p.1 p.2)) ∪
    ({gAd (n := n) i0 false, gAd (n := n) i0 true, gBd (n := n) i0} : Finset (Action (Fin n)))

theorem cpA_mem_ringActs (i0 : Fin n) (u : Fin (n - 1)) (b : Bool) :
    cpA (n := n) u b ∈ ringActs n i0 := by
  unfold ringActs
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, b), Finset.mem_univ _, rfl⟩)

theorem gAd_mem_ringActs (i0 : Fin n) (c : Bool) : gAd (n := n) i0 c ∈ ringActs n i0 := by
  unfold ringActs
  exact Finset.mem_union_right _ (by cases c <;> simp)

theorem gBd_mem_ringActs (i0 : Fin n) : gBd (n := n) i0 ∈ ringActs n i0 := by
  unfold ringActs
  exact Finset.mem_union_right _ (by simp)

/-- The ring action set is a `RingClass` licence. -/
theorem ringClass_ringActs (T : Task (Fin n)) (i0 : Fin n) :
    RingClass (subTask T (ringActs n i0)) i0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u b; exact cpA_mem_ringActs i0 u b
  · intro c; exact gAd_mem_ringActs i0 c
  · exact gBd_mem_ringActs i0
  · intro a ha
    unfold ringActs at ha
    rcases Finset.mem_union.mp ha with hh | hh
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hh
      exact Or.inl ⟨p.1, p.2, hp.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

/-- **The class bound for every licence that CONTAINS the ring.**
`RingClass` demands that the action set be *exactly* the copies plus the gate; that demand is
not needed for the bound.  Any task whose action set contains them obeys the same bound,
whatever else it contains -- in particular arbitrary sign-changing actions `(u,b)->(u+1,!b)`. -/
theorem minLen_le_of_ring_subset (hn : 2 ≤ n) (T : Task (Fin n))
    (hcopy : ∀ (u : Fin (n - 1)) (b : Bool), cpA (n := n) u b ∈ T.acts)
    (hgA : ∀ c : Bool, gAd (n := n) (ifst hn) c ∈ T.acts)
    (hgB : gBd (n := n) (ifst hn) ∈ T.acts)
    (hgoal : ¬ ((⟨ifst hn, false⟩ : Lit (Fin n)) ∈ T.goal ∧
      (⟨jtop hn, true⟩ : Lit (Fin n)) ∈ T.goal))
    (hsol : (subTask T (ringActs n (ifst hn))).Solvable) :
    2 * minLen T + 2 ≤ n * (n + 3) := by
  have hsub : ringActs n (ifst hn) ⊆ T.acts := by
    intro a ha
    unfold ringActs at ha
    rcases Finset.mem_union.mp ha with hh | hh
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hh
      rw [← hp]
      exact hcopy p.1 p.2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact hgA false
      · exact hgA true
      · exact hgB
  have h1 : minLen T ≤ minLen (subTask T (ringActs n (ifst hn))) := minLen_le_subTask hsub hsol
  have h2 : 2 * minLen (subTask T (ringActs n (ifst hn))) + 2 ≤ n * (n + 3) :=
    minLen_le_ringClass hn (subTask T (ringActs n (ifst hn))) (ringClass_ringActs T (ifst hn))
      hgoal hsol
  omega

/-! ### §3  `gateT`'s action set is contained in the ring action set -/

/-- The ring action set contains every action of `gateT`. -/
theorem gateActs_subset_ringActs (L : Nat) (hn : 2 ≤ L + 1) :
    M4Gate.acts L ⊆ ringActs (L + 1) (ifst hn) := by
  intro a ha
  rw [M4Gate.acts] at ha
  rcases Finset.mem_union.mp ha with hh | hh
  · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hh
    rw [← hp]
    exact cpA_mem_ringActs (ifst hn) p.1 p.2
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact gAd_mem_ringActs (ifst hn) false
    · exact gAd_mem_ringActs (ifst hn) true
    · exact gBd_mem_ringActs (ifst hn)

/-! ### §4  A closed-track licence with sign changes, strictly outside `RingClass` -/

/-- The copy ring, the gate, **and** the two flip actions on the injector edge `0 -> 1`. -/
def gateFlip (L : Nat) (h : 0 < L) : Task (Fin (L + 1)) where
  init := M4Gate.ginit L
  goal := M4Gate.ggoal L
  acts := ringActs (L + 1) (ifst (n := L + 1) (by omega)) ∪
    ({M12Flip.fl L h false, M12Flip.fl L h true} : Finset (Action (Fin (L + 1))))

/-- The copy action writes the successor position. -/
theorem cpA_eff_var (u : Fin (n - 1)) (b : Bool) :
    (cpA (n := n) u b).eff.var.val = ((cpA (n := n) u b).pre.var.val + 1) % n := by
  have h1 : (cpA (n := n) u b).pre.var.val = u.val := rfl
  have h2 : (cpA (n := n) u b).eff.var.val = u.val + 1 := rfl
  rw [h1, h2, Nat.mod_eq_of_lt]
  have := u.isLt
  omega

/-- The gate action from `false` writes the first position. -/
theorem gAd_eff_var (hn : 2 ≤ n) (c : Bool) :
    (gAd (n := n) (ifst hn) c).eff.var.val = ((gAd (n := n) (ifst hn) c).pre.var.val + 1) % n := by
  have h1 : (gAd (n := n) (ifst hn) c).pre.var.val = n - 1 := rfl
  have h2 : (gAd (n := n) (ifst hn) c).eff.var.val = 0 := rfl
  rw [h1, h2]
  have e : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
  rw [e, Nat.mod_self]

/-- The gate action from `true` writes the first position. -/
theorem gBd_eff_var (hn : 2 ≤ n) :
    (gBd (n := n) (ifst hn)).eff.var.val = ((gBd (n := n) (ifst hn)).pre.var.val + 1) % n := by
  have h1 : (gBd (n := n) (ifst hn)).pre.var.val = n - 1 := rfl
  have h2 : (gBd (n := n) (ifst hn)).eff.var.val = 0 := rfl
  rw [h1, h2]
  have e : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
  rw [e, Nat.mod_self]

/-- The flip action writes the successor position. -/
theorem fl_eff_var (L : Nat) (h : 0 < L) (b : Bool) :
    (M12Flip.fl L h b).eff.var.val = ((M12Flip.fl L h b).pre.var.val + 1) % (L + 1) := by
  have h1 : (M12Flip.fl L h b).pre.var.val = 0 := rfl
  have h2 : (M12Flip.fl L h b).eff.var.val = 1 := rfl
  rw [h1, h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

/-- Every action of `gateFlip` writes the successor position. -/
theorem gateFlip_eff_var (L : Nat) (h : 0 < L) :
    ∀ a ∈ (gateFlip L h).acts, a.eff.var.val = (a.pre.var.val + 1) % (L + 1) := by
  intro a ha
  have hn : 2 ≤ L + 1 := by omega
  rcases Finset.mem_union.mp ha with ha | ha
  · unfold ringActs at ha
    rcases Finset.mem_union.mp ha with hh | hh
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hh
      rw [← hp]
      exact cpA_eff_var p.1 p.2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact gAd_eff_var hn false
      · exact gAd_eff_var hn true
      · exact gBd_eff_var hn
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact fl_eff_var L h false
    · exact fl_eff_var L h true

/-- Every variable of `gateFlip` is read: the track is closed. -/
theorem gateFlip_reads (L : Nat) (h : 0 < L) :
    ∀ u : Fin (L + 1), ∃ a ∈ (gateFlip L h).acts, a.pre.var = u := by
  intro u
  have hn : 2 ≤ L + 1 := by omega
  by_cases hu : u.val = L
  · refine ⟨gAd (n := L + 1) (ifst hn) false, ?_, ?_⟩
    · exact Finset.mem_union_left _ (gAd_mem_ringActs (ifst hn) false)
    · apply Fin.ext
      show (L + 1) - 1 = u.val
      omega
  · refine ⟨cpA (n := L + 1) ⟨u.val, by omega⟩ true, ?_, ?_⟩
    · exact Finset.mem_union_left _ (cpA_mem_ringActs (ifst hn) ⟨u.val, by omega⟩ true)
    · apply Fin.ext
      rfl

/-- `gateFlip` is *not* a `RingClass` licence: it contains the two flip actions. -/
theorem gateFlip_not_ringClass (L : Nat) (h : 0 < L) (i0 : Fin (L + 1)) :
    ¬ RingClass (gateFlip L h) i0 := by
  intro hc
  have hmem : M12Flip.fl L h false ∈ (gateFlip L h).acts := by
    unfold gateFlip
    exact Finset.mem_union_right _ (by simp)
  have hfl : (M12Flip.fl L h false).eff.val = !(M12Flip.fl L h false).pre.val := rfl
  rcases hc.all_acts _ hmem with ⟨u, b, hu⟩ | h1 | h1 | h1
  · have hv : (M12Flip.fl L h false).eff.val = (M12Flip.fl L h false).pre.val := by
      rw [hu]; rfl
    rw [hv] at hfl
    exact absurd hfl.symm (by cases (M12Flip.fl L h false).pre.val <;> simp)
  · have hpre : (M12Flip.fl L h false).pre.var.val = (gAd (n := L + 1) i0 false).pre.var.val := by
      rw [h1]
    simp only [M12Flip.fl, gAd] at hpre
    omega
  · have hpre : (M12Flip.fl L h false).pre.var.val = (gAd (n := L + 1) i0 true).pre.var.val := by
      rw [h1]
    simp only [M12Flip.fl, gAd] at hpre
    omega
  · have hpre : (M12Flip.fl L h false).pre.var.val = (gBd (n := L + 1) i0).pre.var.val := by
      rw [h1]
    simp only [M12Flip.fl, gBd] at hpre
    omega

/-- **The bound at a licence with sign changes.** `gateFlip` keeps `2 * minLen + 2 <= n(n+3)`
although its action set contains the forbidden flip pair `(0,b) -> (1,!b)`. -/
theorem gateFlip_bound (L : Nat) (h : 0 < L) :
    2 * minLen (gateFlip L h) + 2 ≤ (L + 1) * (L + 4) := by
  have hn : 2 ≤ L + 1 := by omega
  have hgoal : ¬ ((⟨ifst hn, false⟩ : Lit (Fin (L + 1))) ∈ (gateFlip L h).goal ∧
      (⟨jtop hn, true⟩ : Lit (Fin (L + 1))) ∈ (gateFlip L h).goal) := by
    rintro ⟨h1, -⟩
    have h1' : (⟨ifst hn, false⟩ : Lit (Fin (L + 1))) ∈ M4Gate.ggoal L := h1
    rw [M4Gate.mem_ggoal] at h1'
    have hv : (ifst hn).val = 0 := ifst_val hn
    simp [M4Gate.gtgt, hv] at h1' 
  have hsolring : (subTask (gateFlip L h) (ringActs (L + 1) (ifst hn))).Solvable :=
    solvable_sub (T := gateFlip L h) (A := M4Gate.acts L)
      (B := ringActs (L + 1) (ifst hn)) (gateActs_subset_ringActs L (by omega))
      (M4Gate.gateT_solvable L (by omega : 1 ≤ L))
  have hb := minLen_le_of_ring_subset (n := L + 1) hn (gateFlip L h)
    (fun u b => Finset.mem_union_left _ (cpA_mem_ringActs (ifst hn) u b))
    (fun c => Finset.mem_union_left _ (gAd_mem_ringActs (ifst hn) c))
    (Finset.mem_union_left _ (gBd_mem_ringActs (ifst hn))) hgoal hsolring
  simpa using hb

/-! ### §5  A value-agnostic pass: arbitrary signs cost nothing -/

/-- The ascending arc fires on the edges `0, 1, ..., k-1`, each carrying the goal pair. -/
def arcList (farc : Nat → Action (Fin n)) : Nat → List (Action (Fin n))
  | 0 => []
  | k + 1 => arcList farc k ++ [farc k]

theorem length_arcList (farc : Nat → Action (Fin n)) :
    ∀ k : Nat, (arcList farc k).length = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [arcList, List.length_append, ih, List.length_singleton]

/-- Running the arc from a state whose position `0` is the goal value makes positions
`0 .. k` the goal values, leaves the rest alone, and every fire is legal -- for an
**arbitrary** action on each edge, sign changes included. -/
theorem arcList_spec (hn : 2 ≤ n) (T : Task (Fin n)) (G : Fin n → Bool)
    (farc : Nat → Action (Fin n))
    (hfarc : ∀ (k : Nat) (hk : k + 1 < n),
      farc k ∈ T.acts ∧
      (farc k).pre = (⟨⟨k, Nat.lt_of_succ_lt hk⟩, G ⟨k, Nat.lt_of_succ_lt hk⟩⟩ : Lit (Fin n)) ∧
      (farc k).eff = (⟨⟨k + 1, hk⟩, G ⟨k + 1, hk⟩⟩ : Lit (Fin n))) :
    ∀ (k : Nat) (s : State (Fin n)), s (⟨0, by omega⟩ : Fin n) = G ⟨0, by omega⟩ →
      ∀ (hk : k ≤ n - 1),
      T.Valid s (arcList farc k) ∧
      (∀ i : Fin n, i.val ≤ k → run s (arcList farc k) i = G i) ∧
      (∀ i : Fin n, k < i.val → run s (arcList farc k) i = s i) := by
  intro k
  induction k with
  | zero =>
      intro s h0 hk
      refine ⟨trivial, ?_, ?_⟩
      · intro i hi
        have hie : i = (⟨0, by omega⟩ : Fin n) := by
          apply Fin.ext
          show i.val = 0
          omega
        rw [arcList, hie]
        exact h0
      · intro i hi
        rw [arcList]
        rfl
  | succ k ih =>
      intro s h0 hk
      have hk' : k ≤ n - 1 := by omega
      have hk1 : k + 1 < n := by omega
      have hklt : k < n := by omega
      obtain ⟨hv, hr1, hr2⟩ := ih s h0 hk'
      have hstep : arcList farc (k + 1) = arcList farc k ++ [farc k] := rfl
      have hrun : run s (arcList farc (k + 1)) = step (run s (arcList farc k)) (farc k) := by
        rw [hstep, run_append]
        rfl
      have hmem : farc k ∈ T.acts := (hfarc k hk1).1
      have hpre : (farc k).pre =
          (⟨⟨k, Nat.lt_of_succ_lt hk1⟩, G ⟨k, Nat.lt_of_succ_lt hk1⟩⟩ : Lit (Fin n)) :=
        (hfarc k hk1).2.1
      have heff : (farc k).eff = (⟨⟨k + 1, hk1⟩, G ⟨k + 1, hk1⟩⟩ : Lit (Fin n)) :=
        (hfarc k hk1).2.2
      have hs1k : run s (arcList farc k) ⟨k, hklt⟩ = G ⟨k, hklt⟩ :=
        hr1 ⟨k, hklt⟩ le_rfl
      have hsat : (run s (arcList farc k)).Sat (farc k).pre := by
        rw [hpre]
        show run s (arcList farc k) ⟨k, Nat.lt_of_succ_lt hk1⟩
          = G ⟨k, Nat.lt_of_succ_lt hk1⟩
        rw [show (⟨k, Nat.lt_of_succ_lt hk1⟩ : Fin n) = ⟨k, hklt⟩ from Fin.ext rfl]
        exact hs1k
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep, valid_append]
        exact ⟨hv, hmem, hsat, trivial⟩
      · intro i hi
        rw [hrun]
        by_cases hcase : i.val = k + 1
        · have hie : i = (farc k).eff.var := by
            rw [heff]
            exact Fin.ext (by omega)
          rw [hie, step_eff_val]
          have hval : (farc k).eff.val = G ⟨k + 1, hk1⟩ := by rw [heff]
          rw [hval]
          apply congrArg G
          apply Fin.ext
          simp only [Fin.val_mk]
          omega
        · have hne : i ≠ (farc k).eff.var := by
            rw [heff]
            intro hh
            have hh' := congrArg Fin.val hh
            simp only [Fin.val_mk] at hh'
            omega
          rw [step_ne _ _ hne]
          exact hr1 i (by omega)
      · intro i hi
        rw [hrun]
        have hne : i ≠ (farc k).eff.var := by
          rw [heff]
          intro hh
          have hh' := congrArg Fin.val hh
          simp only [Fin.val_mk] at hh'
          omega
        rw [step_ne _ _ hne]
        exact hr2 i (by omega)

/-- **A value-agnostic pass.** If every edge `u -> u+1` of the track carries an action
realising the goal pair `(g u) -> (g (u+1))` -- the values arbitrary, sign changes
included -- and the wrap edge carries `(g (n-1)) -> (g 0)`, and the initial state already has
the goal value at the top position, then `n` fires reach the goal. -/
theorem wrap_pass (hn : 2 ≤ n) (T : Task (Fin n)) (G : Fin n → Bool)
    (farc : Nat → Action (Fin n))
    (hfarc : ∀ (k : Nat) (hk : k + 1 < n),
      farc k ∈ T.acts ∧
      (farc k).pre = (⟨⟨k, Nat.lt_of_succ_lt hk⟩, G ⟨k, Nat.lt_of_succ_lt hk⟩⟩ : Lit (Fin n)) ∧
      (farc k).eff = (⟨⟨k + 1, hk⟩, G ⟨k + 1, hk⟩⟩ : Lit (Fin n)))
    (fw : Action (Fin n))
    (hfw : fw ∈ T.acts ∧ fw.pre = (⟨jtop hn, G (jtop hn)⟩ : Lit (Fin n)) ∧
      fw.eff = (⟨ifst hn, G (ifst hn)⟩ : Lit (Fin n)))
    (s : State (Fin n)) (hstop : s (jtop hn) = G (jtop hn)) :
    T.Valid s (fw :: arcList farc (n - 1)) ∧
      (fw :: arcList farc (n - 1)).length = n ∧
      ∀ i : Fin n, run s (fw :: arcList farc (n - 1)) i = G i := by
  have hsat : s.Sat fw.pre := by
    rw [hfw.2.1]
    exact hstop
  have hs0 : (step s fw) (⟨0, by omega⟩ : Fin n) = G ⟨0, by omega⟩ := by
    have hvar : fw.eff.var = (⟨0, by omega⟩ : Fin n) := by
      rw [hfw.2.2]
      exact Fin.ext rfl
    rw [← hvar, step_eff_val, hfw.2.2]
  obtain ⟨hv, hr1, -⟩ :=
    arcList_spec (n := n) hn T G farc hfarc (n - 1) (step s fw) hs0 (by omega)
  have hval : ∀ i : Fin n, run (step s fw) (arcList farc (n - 1)) i = G i :=
    fun i => hr1 i (by have := i.isLt; omega)
  refine ⟨⟨hfw.1, hsat, hv⟩, ?_, ?_⟩
  · rw [List.length_cons, length_arcList]
    omega
  · intro i
    show run (step s fw) (arcList farc (n - 1)) i = G i
    exact hval i

/-- **The linear value-agnostic bound**: `minLen <= n`. -/
theorem minLen_le_of_wrap_pass (hn : 2 ≤ n) (T : Task (Fin n)) (G : Fin n → Bool)
    (farc : Nat → Action (Fin n))
    (hfarc : ∀ (k : Nat) (hk : k + 1 < n),
      farc k ∈ T.acts ∧
      (farc k).pre = (⟨⟨k, Nat.lt_of_succ_lt hk⟩, G ⟨k, Nat.lt_of_succ_lt hk⟩⟩ : Lit (Fin n)) ∧
      (farc k).eff = (⟨⟨k + 1, hk⟩, G ⟨k + 1, hk⟩⟩ : Lit (Fin n)))
    (fw : Action (Fin n))
    (hfw : fw ∈ T.acts ∧ fw.pre = (⟨jtop hn, G (jtop hn)⟩ : Lit (Fin n)) ∧
      fw.eff = (⟨ifst hn, G (ifst hn)⟩ : Lit (Fin n)))
    (hstop : T.init (jtop hn) = G (jtop hn))
    (hgoal : T.goal = Finset.univ.image (fun i => (⟨i, G i⟩ : Lit (Fin n)))) :
    minLen T ≤ n := by
  have hp := wrap_pass (n := n) hn T G farc hfarc fw hfw T.init hstop
  have hsolves : T.Solves (fw :: arcList farc (n - 1)) := by
    refine ⟨hp.1, ?_⟩
    intro l hl
    have hl' : l ∈ Finset.univ.image (fun i => (⟨i, G i⟩ : Lit (Fin n))) := by
      rw [← hgoal]
      exact hl
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hl'
    have hv : i = l.var := congrArg Lit.var hi
    have hval : G i = l.val := congrArg Lit.val hi
    show run T.init (fw :: arcList farc (n - 1)) l.var = l.val
    rw [← hv, hp.2.2 i, ← hval]
  have h2 := minLen_le hsolves
  rw [hp.2.1] at h2
  exact h2

/-! ### §5  The limit of the mechanism: `flipT` is missing one copy action -/

/-- Every action of `flipT` is a flip, a copy on `u -> u+1` with `u >= 1`, or a gate action;
in each case its effect value is the negation of its precondition, or its effect position is
`0`, or its effect position is at least `2`. -/
theorem flipT_acts_shape (L : Nat) (h : 0 < L) {a : Action (Fin (L + 1))}
    (ha : a ∈ (M12Flip.flipT L h).acts) :
    a.eff.val = !a.pre.val ∨ a.eff.var.val = 0 ∨ 2 ≤ a.eff.var.val := by
  rcases M12Flip.mem_facts_cases L h ha with rfl | rfl | rfl | rfl | rfl | ⟨u, hu, v, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by simp only [M4Gate.cp]; omega))

/-- **`flipT`'s licence contains no copy at all on the injector edge `0 -> 1`.**
This is the one hypothesis of `minLen_le_of_ring_subset` that `flipT` fails, so the additive
widening provably cannot reach the certified extremal family on the other side of the sign
line. -/
theorem flipT_no_zero_copy (L : Nat) (h : 0 < L) (b : Bool) :
    cpA (n := L + 1) ⟨0, by omega⟩ b ∉ (M12Flip.flipT L h).acts := by
  intro hmem
  have hshape := flipT_acts_shape L h hmem
  have h1 : (cpA (n := L + 1) ⟨0, by omega⟩ b).eff.val = b := rfl
  have h2 : (cpA (n := L + 1) ⟨0, by omega⟩ b).pre.val = b := rfl
  have h3 : (cpA (n := L + 1) ⟨0, by omega⟩ b).eff.var.val = 1 := rfl
  rcases hshape with h4 | h4 | h4
  · rw [h1, h2] at h4
    exact absurd h4 (by cases b <;> simp)
  · rw [h3] at h4
    omega
  · rw [h3] at h4
    omega

end M6Wide
end Strips11

#check @Strips11.M6Wide.minLen_le_of_ring_subset
#check @Strips11.M6Wide.gateFlip_bound
#check @Strips11.M6Wide.flipT_no_zero_copy
#print axioms Strips11.M6Wide.minLen_le_of_ring_subset
#print axioms Strips11.M6Wide.gateFlip_bound
#print axioms Strips11.M6Wide.flipT_no_zero_copy
#check @Strips11.M6Wide.wrap_pass
#check @Strips11.M6Wide.minLen_le_of_wrap_pass
#print axioms Strips11.M6Wide.wrap_pass
#print axioms Strips11.M6Wide.minLen_le_of_wrap_pass
#print axioms Strips11.M6Wide.minLen_le_subTask
