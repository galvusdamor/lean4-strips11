/-
  **`gateT` IS EXACTLY SOLVED FOR ALL n** — a single-class, rankless family ABOVE `n^2/2`
  (swarm smw7y7bn2, member m5; addendum 187).

      gateT_minLen_exact :  4 <= L  ->  2 * minLen (gateT L) = L*L + 5*L + (if L % 2 = 0 then 2 else 0)

  i.e.  minLen (gateT L) = L(L+3)/2 + L + [L even] = n(n+3)/2 - 2 + [n odd],  n = L+1.
  Also gateT_minLen_odd / gateT_minLen_even, gateT_ceiling_gap, and
  gateT_closed_track_attains : at every odd n >= 5 the family attains n(n+3)/2 - 1.

  WHY THIS MATTERS: `gateT` is a closed track -- ONE `D`-class on all n variables, NO rank
  certificate, `{id,neg}`-alignment inapplicable, chain bounds capped at `tri(n-1)` -- and it sits
  ABOVE `n^2/2`.  `M11Ring` gave a lower bound with no upper, `GateTrack` an upper with no lower,
  `GateLower` bracketed it to within `O(n)`; this closes it.  With `M7Ring` (`n(n-1)/2` exact) the
  single-class behaviour is now pinned at BOTH ends of the range: `n^2/2 - n/2` and
  `n^2/2 + 1.5n - O(1)`.

  THE ONE MISSING TERM, and the lesson: `GateLower` bounded the gate count only by `wc 0 >= 1`, whereas
  the truth is `wc 0 >= L + [L even]`, from `M7.cascade_aux` applied to the pair (x0, x1) --
  `wc 1 + dj(final) <= wc 0 + 1` -- with `Bounds.shortest_plan_no_noop` for effectiveness and the chain
  giving `wc 1 >= L+1`.  The earlier bound was correct and its proof reusable; what was missing was that
  `wc 0` is governed by the SAME cascade as `wc 1`, not merely by `goal_0 != init_0`.

  CONSEQUENCES TO QUOTE CORRECTLY.  `gateT_ceiling_gap` means `GateTrack`'s ceiling `n(n+3)/2` is NOT
  tight (it is 2 or 4 above twice the truth), so quote it as a consequence of this law, not as the best
  known bound.  And these statements are about `gateT`; `M8Ring.ClosedTrack` (certified 14, 19, 27, 34,
  44 at n = 4..8) is a DIFFERENT family, conflated with `gateT` in two earlier briefs -- name the family
  in every statement.

  The hypothesis `4 <= L` is essential: minLen is 1, 2, 4 at L = 1, 2, 3.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  CLOSING THE CLOSED TRACK'S GAP: THE EXACT LAW FOR `gateT`  (swarm smw7y7bn2, member m5, direction 1)

      gateT_minLen_exact :  4 <= L  ->  2 * minLen (gateT L) = L*L + 5*L + (if L % 2 = 0 then 2 else 0)
      gateT_minLen_odd   :  4 <= L  ->  L % 2 = 1  ->  2 * minLen (gateT L) = L*L + 5*L
      gateT_minLen_even  :  4 <= L  ->  L % 2 = 0  ->  2 * minLen (gateT L) = L*L + 5*L + 2
      gateT_ceiling_gap  :  4 <= L  ->  2 * minLen (gateT L) + 4 = (L+1)(L+4) + 2[L even]

  With `n = L+1` variables that is `minLen = L(L+3)/2 + L + [L even] = n(n+3)/2 - 2 + [n odd]`.
  `GateLower.gateT_minLen_bracket` bracketed the value between `n(n+1)/2` and `n(n+3)/2`; the bracket
  is now EMPTY: this file is the exact law, at every `L >= 4`, on a family that is one `D`-class,
  rankless (`M4Gate.gateT_not_ranked`) and closed (`M8Ring.ClosedTrack`).

  PROVENANCE OF THE NUMBERS.  The law `L(L+3)/2 + L + [L even]` was recorded in the tree as a
  COMPUTATION from an independent BFS at `L = 4..12`.  It is not used as a hypothesis anywhere here;
  the file proves it.  Cross-check (computation, not part of the proof): the BFS in `bfs_gate.py`
  next to this file, transcribed from `GateTrack.lean` rather than from this proof, gives
  `L = 4..13 -> 19, 25, 34, 42, 53, 63, 76, 88, 103, 117`, which agrees with the recorded `L = 4..12`
  and with the theorem; it also shows the hypothesis `4 <= L` cannot be dropped (`1, 2, 4` at
  `L = 1, 2, 3`), matching `GateLower`'s caveat.

  THE NEW INGREDIENT, and why the earlier bound was short.  `GateLower` summed

      |pi| = wc 0 + sum_{j=1..L} wc j,    wc j >= wc L + (L-j) >= 2 + (L-j),    wc 0 >= 1,

  and the only weak term is `wc 0`, the number of GATE firings.  Against that bound the truth is
  short by exactly `L - 1 + [L even]` (not "about n/2": at `L = 4` the bracket's lower end is 15 and
  the truth 19; at `L = 5`, 21 against 25).  This file proves `wc 0 >= L + [L even]`:

      wc 1 + dj (run init pi) 0 1  <=  wc 0 + dj init 0 1 = wc 0 + 1,        (wc01_aux)

  which is `M7.cascade_aux`'s invariant applied to the pair `(x0, x1)` -- the pair the copy-pair
  cascade had never been asked about, because `x1` does copy `x0` while `x0` is written by the gate,
  which copies nothing.  `dj s x y = [s x != s y]`; the final state's gap is
  `dj goal 0 1 = [true != alt L] = [L even]`, and the chain gives `wc 1 >= L+1`; hence
  `wc 0 >= L + [L even]`, and the sum closes.  The two parity cases are the parity of `alt L`, i.e.
  of the goal at `x 1`; `alt_parity` proves `alt L = (L odd)`.

  The matching UPPER bound at odd `L` is the `GateTrack` plan with its final `gcopy` dropped: that
  action writes `x 0 := true`, a NO-OP at odd `L` because the counter's last round already left
  `x 0 = alt L = true`.  (`Bounds.shortest_plan_no_noop` is the reason no shortest plan contains a
  no-op, and it is also what makes `wc01_aux` bite: the `dj` invariant's `hcopy` case needs the step
  to be effective.)

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.GateLower

set_option maxHeartbeats 2000000

namespace Strips11
namespace M5Gate

open Strips11.Witness
open Strips11.M7
open Strips11.M4Gate
open Strips11.M4GateLow

variable (L : ℕ)

/-- The variable `1`, carried with the hypothesis `1 <= L` it needs. -/
def f1 (h : 1 ≤ L) : Fin (L + 1) := fk L 1 h

@[simp] theorem f1_val (h : 1 ≤ L) : (f1 L h).val = 1 := rfl

/-- `0` and `1` are different variables. -/
theorem f0_ne_f1 (h : 1 ≤ L) : f0 L ≠ f1 L h := by
  intro hh
  have h2 : (f0 L).val = (f1 L h).val := congrArg Fin.val hh
  rw [f0_val, f1_val] at h2
  omega

/-! ### The actions writing `x_1` are copies of `x_0` -/

/-- The only actions writing `x_1` are the copies `(0,v) -> (1,v)`, so each is a copy of `x_0`. -/
theorem copy01 (hL : 1 ≤ L) (a : Action (Fin (L + 1))) (ha : a ∈ acts L)
    (he : a.eff.var = f1 L hL) :
    a.pre = (⟨f0 L, a.eff.val⟩ : Lit (Fin (L + 1))) := by
  unfold acts at ha
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨⟨u, v⟩, -, rfl⟩ := Finset.mem_image.mp h
    have huv : (u : ℕ) + 1 = 1 := by
      have h1 := congrArg Fin.val he
      simpa [cp, f1] using h1
    have hu : (u : ℕ) = 0 := by omega
    show (⟨⟨(u : ℕ), by omega⟩, v⟩ : Lit (Fin (L + 1))) = ⟨f0 L, v⟩
    rw [show f0 L = (⟨(u : ℕ), by omega⟩ : Fin (L + 1)) from Fin.ext (by simp [f0_val]; omega)]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;>
      · exfalso
        have h1 := congrArg Fin.val he
        simp [gw, gcopy] at h1

/-! ### The invariant on the pair `(x_0, x_1)` -/

/-- **The `(x_0, x_1)` cascade.**  In any valid run of `gateT L` in which no step is a no-op,

    wc 1 + [the final values of `x_0` and `x_1` differ] <= wc 0 + 1.

The pair is the one the copy-pair cascade never sees: `x_1` copies `x_0`, but `x_0` is written by
the gate, which copies `x_L`.  Hypothesis `hcopy` is `copy01`, and `dj init 0 1 = 1`. -/
theorem wc01_aux (hL : 1 ≤ L) {π : List (Action (Fin (L + 1)))}
    (hval : (gateT L).Valid (ginit L) π)
    (heff : ∀ (i : ℕ) (hi : i < π.length),
      step (run (ginit L) (π.take i)) π[i] ≠ run (ginit L) (π.take i)) :
    wc (f1 L hL) π + dj (run (ginit L) π) (f0 L) (f1 L hL) ≤ wc (f0 L) π + 1 := by
  have h := cascade_aux (x := f0 L) (y := f1 L hL) (f0_ne_f1 L hL)
    (T := gateT L) (fun a ha he => copy01 L hL a ha he) (ginit L) π hval heff
  have hinit : dj (ginit L) (f0 L) (f1 L hL) = 1 := by
    refine dj_of_ne _ (fun hh => ?_)
    have h0 : ginit L (f0 L) = false := ginit_zero L
    have h1 : ginit L (f1 L hL) = true := ginit_pos L (by simp [f1])
    rw [h0, h1] at hh
    exact absurd hh (by simp)
  rwa [hinit] at h

/-! ### The copy chain: `wc j >= 2 + (L - j)` -/

/-- The copy-pair cascade along the chain `L <- L-1 <- ... <- 2`, in the form the sum needs. -/
theorem wc_chain (hL : 4 ≤ L) {π : List (Action (Fin (L + 1)))}
    (hπ : (gateT L).Solves π) (hlen : π.length = minLen (gateT L)) :
    ∀ (k : ℕ) (hk2 : 2 ≤ k) (hkL : k ≤ L),
      wc (fk L k hkL) π + 1 ≤ wc (fk L (k - 1) (by omega)) π := by
  intro k hk2 hkL
  have hxy : fk L (k - 1) (by omega) ≠ fk L k hkL := by
    intro hh
    have hv := congrArg Fin.val hh
    simp only [fk_val] at hv
    omega
  refine cascade (x := fk L (k - 1) (by omega)) (y := fk L k hkL)
    (bx := gtgt L (fk L (k - 1) (by omega))) (byv := gtgt L (fk L k hkL))
    hxy ?_ ?_ ?_ ?_ ?_ hπ hlen
  · intro a ha heff
    have ha' : a ∈ acts L := ha
    unfold acts at ha'
    rcases Finset.mem_union.mp ha' with h | h
    · obtain ⟨⟨u, b⟩, -, rfl⟩ := Finset.mem_image.mp h
      have huv : u.val + 1 = k := by
        have h1 : (cp L u.val u.isLt b).eff.var = fk L k hkL := heff
        have hv := congrArg Fin.val h1
        have hv2 : (cp L u.val u.isLt b).eff.var.val = u.val + 1 := rfl
        have hv3 : (fk L k hkL).val = k := fk_val L k hkL
        omega
      have hpre : (cp L u.val u.isLt b).pre = (⟨⟨u.val, by omega⟩, b⟩ : Lit (Fin (L + 1))) := rfl
      rw [hpre]
      have heffv : (cp L u.val u.isLt b).eff.val = b := rfl
      rw [heffv]
      congr 1
      have hfk : (fk L (k - 1) (by omega)).val = k - 1 := fk_val L (k - 1) _
      apply Fin.ext
      rw [hfk]
      show u.val = k - 1
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      have hk : (fk L k hkL).val = k := fk_val L k hkL
      rcases h with rfl | rfl | rfl
      · exfalso
        have h0 : (gw L false).eff.var.val = 0 := rfl
        have h1 := congrArg Fin.val heff
        omega
      · exfalso
        have h0 : (gw L true).eff.var.val = 0 := rfl
        have h1 := congrArg Fin.val heff
        omega
      · exfalso
        have h0 : (gcopy L).eff.var.val = 0 := rfl
        have h1 := congrArg Fin.val heff
        omega
  · have h1 : ginit L (fk L (k - 1) (by omega)) = true := ginit_pos L (by simp [fk_val]; omega)
    have h2 : ginit L (fk L k hkL) = true := ginit_pos L (by simp [fk_val]; omega)
    change ginit L (fk L (k - 1) (by omega)) = ginit L (fk L k hkL)
    rw [h1, h2]
  · exact (mem_ggoal L (fk L (k - 1) (by omega)) (gtgt L (fk L (k - 1) (by omega)))).mpr rfl
  · exact (mem_ggoal L (fk L k hkL) (gtgt L (fk L k hkL))).mpr rfl
  · have hs : gtgt L (fk L k hkL) = !(gtgt L (fk L (k - 1) (by omega))) := by
      have h := gtgt_succ L (p := k - 1) (by omega) (by omega)
      have he : fk L (k - 1 + 1) (by omega) = fk L k hkL := by
        apply Fin.ext
        rw [fk_val, fk_val]
        omega
      rwa [he] at h
    intro hc
    rw [hs] at hc
    cases hb : gtgt L (fk L (k - 1) (by omega))
    · rw [hb] at hc
      exact absurd hc.symm (by simp)
    · rw [hb] at hc
      exact absurd hc.symm (by simp)

/-- Descending the chain: `wc (L-d) >= wc L + d`. -/
theorem wc_chain_desc (hL : 4 ≤ L) {π : List (Action (Fin (L + 1)))}
    (hπ : (gateT L).Solves π) (hlen : π.length = minLen (gateT L)) :
    ∀ d : ℕ, d + 1 ≤ L → wc (fL L) π + d ≤ wc (fk L (L - d) (by omega)) π := by
  intro d
  induction d with
  | zero =>
      intro _
      have he : fk L (L - 0) (by omega) = fL L := by
        apply Fin.ext
        rw [fk_val, fL_val]
        omega
      rw [he]
      omega
  | succ d ih =>
      intro hdL
      have h1 := ih (by omega)
      have h2 := wc_chain L hL hπ hlen (L - d) (by omega) (by omega)
      have he : fk L (L - (d + 1)) (by omega) = fk L (L - d - 1) (by omega) := by
        apply Fin.ext
        rw [fk_val, fk_val]
        omega
      rw [he]
      omega

/-- `wc 1 >= L + 1`: the chain plus the bottom `wc L >= 2`. -/
theorem wc_f1_ge (hL : 4 ≤ L) {π : List (Action (Fin (L + 1)))}
    (hπ : (gateT L).Solves π) (hlen : π.length = minLen (gateT L)) :
    L + 1 ≤ wc (f1 L (by omega)) π := by
  have hd := wc_chain_desc L hL hπ hlen (L - 1) (by omega)
  have hwcL := wc_last_ge_two L hL hπ
  have he : fk L (L - (L - 1)) (by omega) = f1 L (by omega) := by
    apply Fin.ext
    rw [fk_val, f1_val]
    omega
  rw [he] at hd
  omega

/-- **The gate is fired at least `L + [L even]` times.**  This is the term `GateLower` bounded by
`1`; it is what the closed track's gap consisted of. -/
theorem wc_f0_ge (hL : 4 ≤ L) {π : List (Action (Fin (L + 1)))}
    (hπ : (gateT L).Solves π) (hlen : π.length = minLen (gateT L)) :
    L + (if alt L = false then 1 else 0) ≤ wc (f0 L) π := by
  have h1L : 1 ≤ L := by omega
  have heff := Strips11.Bounds.shortest_plan_no_noop (gateT L) hπ hlen
  have h01 := wc01_aux L h1L hπ.1 heff
  have hF1 := wc_f1_ge L hL hπ hlen
  have hg0 : run (ginit L) π (f0 L) = true := by
    have hgl : (⟨f0 L, true⟩ : Lit (Fin (L + 1))) ∈ (gateT L).goal :=
      (mem_ggoal L (f0 L) true).mpr rfl
    exact hπ.2 _ hgl
  have hg1 : run (ginit L) π (f1 L h1L) = alt L := by
    have hgl : (⟨f1 L h1L, alt L⟩ : Lit (Fin (L + 1))) ∈ (gateT L).goal :=
      (mem_ggoal L (f1 L h1L) (alt L)).mpr (by
        show gtgt L (fk L 1 h1L) = alt L
        rw [gtgt_of_ne L 1 h1L (by omega)]
        congr 1
        omega)
    exact hπ.2 _ hgl
  have hflag : dj (run (ginit L) π) (f0 L) (f1 L h1L) =
      (if alt L = false then 1 else 0) := by
    by_cases ha : alt L = false
    · rw [if_pos ha]
      exact dj_of_ne _ (by rw [hg0, hg1, ha]; simp)
    · rw [if_neg ha]
      have htrue : alt L = true := by cases h : alt L <;> simp_all
      exact dj_of_eq _ (by rw [hg0, hg1, htrue])
  rw [hflag] at h01
  have heq : f1 L h1L = f1 L (by omega : 1 ≤ L) := rfl
  rw [heq] at h01
  omega

/-- **The arithmetic of the sum.**  `|pi| = sum_v wc v`, the chain gives `wc j >= 2 + (L-j)`, and
the gate count `wc 0 >= L + [L even]`, so `2|pi| >= L*L + 5*L + 2[L even]`. -/
theorem gateT_lower_core (hL : 4 ≤ L) :
    L * L + 5 * L + 2 * (if alt L = false then 1 else 0) ≤ 2 * minLen (gateT L) := by
  obtain ⟨pi, hpi, hlen⟩ := minLen_spec (gateT_solvable L (by omega))
  have hwc0 := wc_f0_ge L hL hpi hlen
  have hwcL := wc_last_ge_two L hL hpi
  have hd := wc_chain_desc L hL hpi hlen
  have hsplit : (∑ v : Fin (L + 1), wc v pi) =
      wc (0 : Fin (L + 1)) pi + ∑ j : Fin L, wc (Fin.succ j) pi := Fin.sum_univ_succ _
  have hb2 : (∑ j : Fin L, (wc (fL L) pi + (L - 1 - (j : ℕ)))) ≤
      ∑ j : Fin L, wc (Fin.succ j) pi := by
    apply Finset.sum_le_sum
    intro j _
    have hjv : (j : ℕ) < L := j.isLt
    have h := hd (L - 1 - (j : ℕ)) (by omega)
    have he : fk L (L - (L - 1 - (j : ℕ))) (by omega) = Fin.succ j := by
      apply Fin.ext
      rw [fk_val, Fin.val_succ]
      omega
    rwa [he] at h
  have hsum2 : (∑ j : Fin L, (wc (fL L) pi + (L - 1 - (j : ℕ)))) =
      L * wc (fL L) pi + ∑ j : Fin L, (L - 1 - (j : ℕ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hS : 2 * (∑ j : Fin L, (L - 1 - (j : ℕ))) = L * (L - 1) := two_mul_sum_fin L
  have hwc0' : L + (if alt L = false then 1 else 0) ≤ wc (0 : Fin (L + 1)) pi := hwc0
  have hsum := M7Ring.sum_wc (n := L + 1) pi
  have htot : (L + (if alt L = false then 1 else 0)) +
      (L * wc (fL L) pi + ∑ j : Fin L, (L - 1 - (j : ℕ))) ≤ pi.length := by
    rw [hsum2] at hb2
    rw [← hsum, hsplit]
    omega
  have hmul : 2 * L ≤ L * wc (fL L) pi := by
    have := Nat.mul_le_mul_left L hwcL
    omega
  have hbb : L * (L - 1) + 5 * L = L * L + 4 * L := by
    have h := mul_pred_add L
    omega
  have hlen2 : pi.length = minLen (gateT L) := hlen
  have hexp : 2 * ((L + (if alt L = false then 1 else 0)) +
      (L * wc (fL L) pi + ∑ j : Fin L, (L - 1 - (j : ℕ))))
      = 2 * (L + (if alt L = false then 1 else 0)) + 2 * (L * wc (fL L) pi)
        + 2 * (∑ j : Fin L, (L - 1 - (j : ℕ))) := by ring
  omega

/-! ### The parity of `alt L` -/

/-- `alt L` is the parity of `L`: `alt L = (L odd)`. -/
theorem alt_parity : ∀ L : ℕ, alt L = decide (L % 2 = 1)
  | 0 => rfl
  | 1 => rfl
  | L + 2 => by
      have h : alt (L + 2) = alt L := alt_two L
      have hm : (L + 2) % 2 = L % 2 := by omega
      rw [h, alt_parity L, hm]

/-! ### The upper bound at odd `L`: `GateTrack`'s plan without its final gate -/

/-- The counter rounds followed by the descending pass.  Its last action is a copy into `x_L`, so
`x_0` ends at `alt L`; dropping `GateTrack`'s final `gcopy` is legitimate exactly when `alt L = true`. -/
def planOdd (hL : 1 ≤ L) : List (Action (Fin (L + 1))) :=
  planm L L (le_refl L) ++ desc L L (le_refl L)

theorem planOdd_valid (hL : 1 ≤ L) : (gateT L).Valid (ginit L) (planOdd L hL) := by
  have hrun := planm_run_last L hL
  have hdesc : ∀ i : Fin (L + 1), i.val ≤ L → inv L (L - 1) i = alt (L - i.val) :=
    fun i _ => inv_last L hL i
  obtain ⟨hdv, -⟩ := desc_run L L (le_refl L) (inv L (L - 1)) hdesc
  rw [planOdd, Strips11.Bounds.valid_append, hrun.2]
  exact ⟨hrun.1, hdv⟩

theorem planOdd_run (hL : 1 ≤ L) (i : Fin (L + 1)) :
    run (ginit L) (planOdd L hL) i = if i.val = 0 then alt L else gtgt L i := by
  have hrun := planm_run_last L hL
  have hdesc : ∀ i : Fin (L + 1), i.val ≤ L → inv L (L - 1) i = alt (L - i.val) :=
    fun i _ => inv_last L hL i
  obtain ⟨-, hdr⟩ := desc_run L L (le_refl L) (inv L (L - 1)) hdesc
  have hmid : run (ginit L) (planOdd L hL) = run (inv L (L - 1)) (desc L L (le_refl L)) := by
    rw [planOdd, Strips11.Bounds.run_append, hrun.2]
  rw [hmid, hdr i]
  by_cases hi : i.val = 0
  · rw [if_pos hi, if_pos hi]
    have hz : inv L (L - 1) i = alt ((L - 1) + 1) := by
      have h := inv_zero_at L (L - 1)
      rwa [show (⟨0, by omega⟩ : Fin (L + 1)) = i from Fin.ext (by simp [hi])] at h
    rw [hz]
    congr 1
    omega
  · have hgt : gtgt L i = alt (L - i.val + 1) := by
      have h := gtgt_of_ne L i.val (by omega) hi
      rwa [show fk L i.val (by omega) = i from Fin.ext rfl] at h
    have hLt : i.val ≤ L := by omega
    rw [if_neg hi, if_neg hi, if_pos hLt, hgt]

theorem planOdd_solves (hL : 1 ≤ L) (halt : alt L = true) : (gateT L).Solves (planOdd L hL) := by
  refine ⟨planOdd_valid L hL, ?_⟩
  intro l hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hl
  show run (ginit L) (planOdd L hL) i = gtgt L i
  rw [planOdd_run L hL i]
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    unfold gtgt
    rw [if_pos hi, halt]
  · rw [if_neg hi]

/-- The exact length of the counter rounds, doubled: `2|planm m| + m(m-1) = 2m(L+1)`. -/
theorem planm_two_len : ∀ (m : ℕ) (hm : m ≤ L),
    2 * (planm L m hm).length + m * (m - 1) = 2 * (m * (L + 1))
  | 0, _ => by simp [planm]
  | m + 1, hm => by
      have h1 : planm L (m + 1) hm
          = planm L m (by omega) ++ rnd L (alt m) (L - m) (by omega) := rfl
      have ih := planm_two_len m (by omega)
      have hr : (rnd L (alt m) (L - m) (by omega)).length = (L - m) + 1 :=
        rnd_len L (alt m) (L - m) (by omega)
      have hmul : (m + 1) * (L + 1) = m * (L + 1) + (L + 1) := Nat.succ_mul _ _
      have hmm : (m + 1) * m = m * (m - 1) + 2 * m := by
        cases m with
        | zero => simp
        | succ k =>
            have hk : k + 1 - 1 = k := by omega
            rw [hk]
            ring
      have hexp : 2 * ((planm L m (by omega)).length + ((L - m) + 1))
          = 2 * (planm L m (by omega)).length + 2 * ((L - m) + 1) := by ring
      have hs : m + 1 - 1 = m := by omega
      rw [hs, h1, List.length_append, hr, hexp]
      omega

/-- `2 * |planm L L| = L*L + 3*L`. -/
theorem planm_two_len_L (hL : 1 ≤ L) :
    2 * (planm L L (le_refl L)).length = L * L + 3 * L := by
  have h := planm_two_len L L (le_refl L)
  have hC : L * (L + 1) = L * L + L := Nat.mul_succ L L
  have hexp : 2 * (L * L + L) = 2 * (L * L) + 2 * L := by ring
  have hb := mul_pred_add L
  rw [hC, hexp] at h
  omega

theorem desc_len_L : (desc L L (le_refl L)).length = L := desc_len L L (le_refl L)

/-- `2 * |planOdd| = L*L + 5*L`. -/
theorem planOdd_two_len (hL : 1 ≤ L) : 2 * (planOdd L hL).length = L * L + 5 * L := by
  have hp := planm_two_len_L L hL
  have hd := desc_len_L L
  have hl : (planOdd L hL).length = (planm L L (le_refl L)).length + L := by
    rw [planOdd, List.length_append, hd]
  rw [hl]
  omega

/-- `2 * |plan| = L*L + 5*L + 2` for `GateTrack`'s plan (which adds the final gate). -/
theorem plan_two_len (hL : 1 ≤ L) : 2 * (plan L hL).length = L * L + 5 * L + 2 := by
  have hp := planm_two_len_L L hL
  have hd := desc_len_L L
  have hl : (plan L hL).length = (planm L L (le_refl L)).length + L + 1 := by
    rw [plan, List.length_append, List.length_append, hd]
    simp
  rw [hl]
  omega

/-! ### The exact law -/

/-- **The exact law at even `L`.** -/
theorem gateT_minLen_even (hL : 4 ≤ L) (hev : L % 2 = 0) :
    2 * minLen (gateT L) = L * L + 5 * L + 2 := by
  have halt : alt L = false := by
    rw [alt_parity L, hev]
    rfl
  have hlow := gateT_lower_core L hL
  rw [if_pos halt] at hlow
  have hup : minLen (gateT L) ≤ (plan L (by omega : 1 ≤ L)).length :=
    minLen_le (plan_solves L (by omega))
  have hlen := plan_two_len L (by omega : 1 ≤ L)
  omega

/-- **The exact law at odd `L`.** -/
theorem gateT_minLen_odd (hL : 4 ≤ L) (hodd : L % 2 = 1) :
    2 * minLen (gateT L) = L * L + 5 * L := by
  have halt : alt L = true := by
    rw [alt_parity L, hodd]
    rfl
  have hlow := gateT_lower_core L hL
  rw [if_neg (by rw [halt]; simp)] at hlow
  have hup : minLen (gateT L) ≤ (planOdd L (by omega : 1 ≤ L)).length :=
    minLen_le (planOdd_solves L (by omega) halt)
  have hlen := planOdd_two_len L (by omega : 1 ≤ L)
  omega

/-- **THE EXACT LAW.**  `2 * minLen (gateT L) = L*L + 5*L + 2[L even]`, i.e. with `n = L+1`
variables `minLen = L(L+3)/2 + L + [L even]`.  `GateLower.gateT_minLen_bracket` bracketed this
between `n(n+1)/2` and `n(n+3)/2`; the two sides now meet. -/
theorem gateT_minLen_exact (hL : 4 ≤ L) :
    2 * minLen (gateT L) = L * L + 5 * L + (if L % 2 = 0 then 2 else 0) := by
  rcases Nat.mod_two_eq_zero_or_one L with hev | hod
  · rw [if_pos hev]
    exact gateT_minLen_even L hL hev
  · rw [if_neg (by omega)]
    exact gateT_minLen_odd L hL hod

/-- The same law in the shape of the recorded computation: `minLen = L(L+3)/2 + L + [L even]`,
stated without division as `2 * minLen = L*(L+3) + 2*L + 2[L even]`. -/
theorem gateT_minLen_exact' (hL : 4 ≤ L) :
    2 * minLen (gateT L) = L * (L + 3) + 2 * L + (if L % 2 = 0 then 2 else 0) := by
  have h := gateT_minLen_exact L hL
  have e : L * (L + 3) + 2 * L = L * L + 5 * L := by ring
  rw [e]
  exact h

/-- **The gap to `GateTrack`'s ceiling, exactly.**  `M4Gate.gateT_minLen_le` proved
`2 * minLen <= (L+1)(L+4)`; the truth is that twice the optimum is `4` below the ceiling at even `L`
and `2` below it at odd `L`. -/
theorem gateT_ceiling_gap (hL : 4 ≤ L) :
    2 * minLen (gateT L) + 4 = (L + 1) * (L + 4) + (if L % 2 = 0 then 2 else 0) := by
  have h := gateT_minLen_exact L hL
  have e : (L + 1) * (L + 4) = L * L + 5 * L + 4 := by ring
  rw [e]
  omega

/-- **The closed-track extremal is attained at every odd `n = L+1 >= 5`**: `gateT` is a closed track,
one `D`-class, without a rank certificate, and `2 * minLen = n(n+3) - 2`, i.e. `minLen = n(n+3)/2 - 1`.
What was recorded as a BFS value at `n = 5, 7, 9` (`19, 34, 53`) is now a theorem at every odd `n`.
The claim that it is the MAXIMUM of the whole closed-track class is *not* made here: that would need
the class ceiling at every closed track, which is `GateTrack`'s bound only for `gateT` itself. -/
theorem gateT_closed_track_attains (hL : 4 ≤ L) (hev : L % 2 = 0) :
    M8Ring.ClosedTrack (gateT L) ∧ SCCRed.OneClass (gateT L) ∧
      (¬ ∃ rho, Strips11.ACap.Ranked (gateT L) rho) ∧ (gateT L).Solvable ∧
        2 * minLen (gateT L) + 2 = (L + 1) * (L + 4) := by
  have hrec := gateT_record L (by omega)
  have h := gateT_minLen_even L hL hev
  have e : (L + 1) * (L + 4) = L * L + 5 * L + 4 := by ring
  refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
  rw [e]
  omega

end M5Gate
end Strips11

/-! ### Audit -/

#check @Strips11.M5Gate.gateT_minLen_exact
#check @Strips11.M5Gate.gateT_minLen_even
#check @Strips11.M5Gate.gateT_minLen_odd
#check @Strips11.M5Gate.wc_f0_ge
#check @Strips11.M5Gate.gateT_lower_core
#check @Strips11.M5Gate.planOdd_solves

#print axioms Strips11.M5Gate.gateT_minLen_exact
#print axioms Strips11.M5Gate.gateT_minLen_even
#print axioms Strips11.M5Gate.gateT_minLen_odd
#print axioms Strips11.M5Gate.wc_f0_ge
#print axioms Strips11.M5Gate.gateT_lower_core
#print axioms Strips11.M5Gate.planOdd_solves
#print axioms Strips11.M5Gate.planm_two_len
#print axioms Strips11.M5Gate.alt_parity
#print axioms Strips11.M5Gate.gateT_ceiling_gap
#print axioms Strips11.M5Gate.gateT_closed_track_attains
#check @Strips11.M5Gate.gateT_ceiling_gap
#check @Strips11.M5Gate.gateT_closed_track_attains
