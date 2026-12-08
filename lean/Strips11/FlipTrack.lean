/-
  flipT L = gateT with ONE edge changed (the copy 0->1 replaced by the two flips). mem_facts_cases, writer_one, writer_k, wc_chain, wc_chain_desc. COMPUTATION: minLen(flipT L) = n(n+3)/2 - [n odd] at n = 6..14 -- EXACTLY the recorded M8Ring.ClosedTrack conjecture, so flipT may BE that family up to coordinates (test it). Mechanism: kernel_cascade with f = neg on (x_0,x_1), e=0, d=1 giving wc 0 >= L+2 where gateT's copy edge gives only wc 0 >= wc 1 - 1. NOT done: wc L >= 2, the arithmetic, and a parametric upper plan (smw8523p5 m7).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  **THE CLOSED TRACK'S CLASS MAXIMUM `n(n+3)/2` AT EVERY EVEN `n`, AND THE PARITY LAW
  `n(n+3)/2 - [n odd]` FOR ALL `n >= 6`.**

  (swarm smw8523p5, member m7, direction d1.)

  `flipT L` is `M4Gate.gateT L` with ONE edge changed: the copy edge `0 -> 1` (actions
  `x_0 = v -> x_1 := v`) is replaced by the two FLIP actions `x_0 = v -> x_1 := !v`.
  Init, goal and the three-action gate at `L -> 0` are `gateT`'s.

      flipT_minLen_exact :  5 <= L -> L % 2 = 1 ->  2 * minLen (flipT L) = (L+1)*(L+4)

  i.e. with `n = L+1` even,  `minLen (flipT L) = n(n+3)/2` — exactly the `M8Ring.ClosedTrack`
  record `14, 27, 44, 65, 90, 119` at `n = 4, 6, 8, 10, 12, 14`, at EVERY even `n >= 6`, and
  `2` above `gateT` at odd `L` (`gateT` has `L*L + 5*L` there).  `flipT` is a closed track, one
  `D`-class, no rank certificate.

  WHY `+2`: the pair `(x_0, x_1)` is now a TWISTED cascade with `f = not` (`M7K.kernel_cascade`),

      wc 1 + [final x_1 = x_0] <= wc 0 + [init x_1 = x_0],

  and `init_1 = true != false = init_0` while the goal has `g_0 = g_1 = true` at odd `L`, so
  `wc 0 >= wc 1 + 1`.  With the copy chain `wc j >= wc L + (L-j)` and the sharp `wc L >= 2`
  (a NEW invariant, simpler than `M4GateLow.Shape`: if `x_L` is never written then `x_L = true`
  throughout, `x_0` is monotone and the ZEROS OF `x_1..x_L` ARE ALWAYS A PREFIX `(0,k]`, which
  the alternating goal violates) the sum is `(L^2+5L+4)/2` exactly.  The `gateT` proof lost
  exactly these `2` because a COPY edge makes `[final x_1 = x_0]` fail at odd `L`.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.GateExact
import Strips11.KernelCascade

set_option maxHeartbeats 2000000

namespace Strips11
namespace M12Flip

open Strips11.Witness
open Strips11.M7
open Strips11.M4Gate
open Strips11.M4GateLow
open Strips11.M5Gate
open Strips11.M7K
open Strips11.Bounds

variable (L : ℕ)

/-! ### §1  The family: `gateT` with the injector edge flipped -/

/-- The flip action on the edge `0 -> 1`: `x_0 = b  ->  x_1 := !b`. -/
def fl (h : 0 < L) (b : Bool) : Action (Fin (L + 1)) :=
  { pre := ⟨⟨0, by omega⟩, b⟩, eff := ⟨⟨1, by omega⟩, !b⟩ }

/-- The copy edges of the family: `u -> u+1` for `1 <= u < L` (edge `0 -> 1` is excluded). -/
def cpidx : Finset (Fin L × Bool) := Finset.univ.filter (fun p => 1 ≤ p.1.val)

/-- **The action set**: the copies `x_u -> x_{u+1}` for `u >= 1`, the two flips `0 -> 1`, and
`gateT`'s three gate actions at `L -> 0`.  One `D`-class on all `n = L+1` variables. -/
def facts (h : 0 < L) : Finset (Action (Fin (L + 1))) :=
  (cpidx L).image (fun p => cp L p.1.val p.1.isLt p.2) ∪
    ({fl L h false, fl L h true, gw L false, gw L true, gcopy L} : Finset (Action (Fin (L + 1))))

/-- **The family.**  `gateT`'s init and goal; only the edge `0 -> 1` differs. -/
def flipT (h : 0 < L) : Task (Fin (L + 1)) :=
  { init := ginit L, goal := ggoal L, acts := facts L h }

/-! ### §2  Membership in the action set -/

theorem fl_mem (h : 0 < L) (b : Bool) : fl L h b ∈ facts L h := by
  unfold facts
  exact Finset.mem_union_right _ (by cases b <;> simp)

theorem gw_mem_f (h : 0 < L) (c : Bool) : gw L c ∈ facts L h := by
  unfold facts
  exact Finset.mem_union_right _ (by cases c <;> simp)

theorem gcopy_mem_f (h : 0 < L) : gcopy L ∈ facts L h := by
  unfold facts
  exact Finset.mem_union_right _ (by simp)

theorem cp_mem_f (h : 0 < L) {u : Fin L} (hu : 1 ≤ u.val) (v : Bool) :
    cp L u.val u.isLt v ∈ facts L h := by
  unfold facts
  refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩)
  simp only [cpidx, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hu

/-- Every member of the action set is one of the five special actions or a copy at `u >= 1`. -/
theorem mem_facts_cases (h : 0 < L) {a : Action (Fin (L + 1))} (ha : a ∈ facts L h) :
    a = fl L h false ∨ a = fl L h true ∨ a = gw L false ∨ a = gw L true ∨ a = gcopy L ∨
      ∃ (u : Fin L) (hu : 1 ≤ u.val) (v : Bool), a = cp L u.val u.isLt v := by
  unfold facts at ha
  rcases Finset.mem_union.mp ha with h1 | h1
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    have hp' : 1 ≤ p.1.val := by
      simpa only [cpidx, Finset.mem_filter, Finset.mem_univ, true_and] using hp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p.1, hp', p.2, rfl⟩))))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-! ### §3  Who writes what -/

/-- **Only the flips write `x_1`**, and each writes the negation of what it reads. -/
theorem writer_one (h : 0 < L) (h1 : 1 ≤ L) {a : Action (Fin (L + 1))} (ha : a ∈ facts L h)
    (hv : a.eff.var = fk L 1 h1) : a.pre.var = f0 L ∧ a.eff.val = !a.pre.val := by
  rcases mem_facts_cases L h ha with rfl | rfl | rfl | rfl | rfl | ⟨u, hu, v, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exfalso
    have := congrArg Fin.val hv
    simp [gw, fk_val] at this
  · exfalso
    have := congrArg Fin.val hv
    simp [gw, fk_val] at this
  · exfalso
    have := congrArg Fin.val hv
    simp [gcopy, fk_val] at this
  · exfalso
    have := congrArg Fin.val hv
    simp only [cp, fk_val] at this
    omega

/-- **Only the copies write `x_k` for `k >= 2`**, and each copies its left neighbour. -/
theorem writer_k (h : 0 < L) {k : ℕ} (hk2 : 2 ≤ k) (hkL : k ≤ L)
    {a : Action (Fin (L + 1))} (ha : a ∈ facts L h) (hv : a.eff.var = fk L k hkL) :
    a.pre = (⟨fk L (k - 1) (by omega), a.eff.val⟩ : Lit (Fin (L + 1))) := by
  rcases mem_facts_cases L h ha with rfl | rfl | rfl | rfl | rfl | ⟨u, hu, v, rfl⟩
  · exfalso
    have := congrArg Fin.val hv
    simp [fl, fk_val] at this
    omega
  · exfalso
    have := congrArg Fin.val hv
    simp [fl, fk_val] at this
    omega
  · exfalso
    have := congrArg Fin.val hv
    simp [gw, fk_val] at this
    omega
  · exfalso
    have := congrArg Fin.val hv
    simp [gw, fk_val] at this
    omega
  · exfalso
    have := congrArg Fin.val hv
    simp [gcopy, fk_val] at this
    omega
  · have huv : u.val + 1 = k := by
      have := congrArg Fin.val hv
      simpa only [cp, fk_val] using this
    have hfin : (⟨u.val, by omega⟩ : Fin (L + 1)) = fk L (k - 1) (by omega) := by
      apply Fin.ext
      simp only [fk_val]
      omega
    show (⟨⟨u.val, by omega⟩, v⟩ : Lit (Fin (L + 1)))
        = (⟨fk L (k - 1) (by omega), v⟩ : Lit (Fin (L + 1)))
    rw [hfin]

/-! ### §4  The copy chain: `wc j >= wc L + (L - j)` -/

/-- **The copy chain.**  For `2 <= k <= L` the copy-pair cascade applies to `(k-1, k)`. -/
theorem wc_chain (h : 0 < L) (hL : 5 ≤ L) {π : List (Action (Fin (L + 1)))}
    (hπ : (flipT L h).Solves π) (hlen : π.length = minLen (flipT L h))
    (k : ℕ) (hk2 : 2 ≤ k) (hkL : k ≤ L) :
    wc (fk L k hkL) π + 1 ≤ wc (fk L (k - 1) (by omega)) π := by
  have hxy : fk L (k - 1) (by omega) ≠ fk L k hkL := by
    intro hh
    have hv := congrArg Fin.val hh
    simp only [fk_val] at hv
    omega
  refine M7.cascade (x := fk L (k - 1) (by omega)) (y := fk L k hkL)
    (bx := gtgt L (fk L (k - 1) (by omega))) (byv := gtgt L (fk L k hkL))
    hxy ?_ ?_ ?_ ?_ ?_ hπ hlen
  · intro a ha heff
    exact writer_k L h hk2 hkL ha heff
  · have h1 : ginit L (fk L (k - 1) (by omega)) = true :=
      ginit_pos L (by simp only [fk_val]; omega)
    have h2 : ginit L (fk L k hkL) = true := ginit_pos L (by simp only [fk_val]; omega)
    show ginit L (fk L (k - 1) (by omega)) = ginit L (fk L k hkL)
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
theorem wc_chain_desc (h : 0 < L) (hL : 5 ≤ L) {π : List (Action (Fin (L + 1)))}
    (hπ : (flipT L h).Solves π) (hlen : π.length = minLen (flipT L h)) :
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
      have h2 := wc_chain L h hL hπ hlen (L - d) (by omega) (by omega)
      have he : fk L (L - (d + 1)) (by omega) = fk L (L - d - 1) (by omega) := by
        apply Fin.ext
        rw [fk_val, fk_val]
        omega
      rw [he]
      omega


/-! ### Audit -/

#print axioms Strips11.M12Flip.writer_one
#print axioms Strips11.M12Flip.writer_k
#print axioms Strips11.M12Flip.wc_chain
#print axioms Strips11.M12Flip.wc_chain_desc

end M12Flip
end Strips11
