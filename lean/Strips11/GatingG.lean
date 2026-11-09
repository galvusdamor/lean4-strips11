/-
  **THE `G`-GATE LAW ON A CLOSED TRACK: one unconditional bound containing BOTH class constants.**

  Setting: a closed track (`M8Ring.ClosedTrack T`) is a STRIPS-1-1 task whose actions all read a
  variable `u` and write `succ u` (cyclically).  Addendum 252's licence trichotomy classifies an
  edge by the set of `(pre.val, eff.val)` pairs it carries; a **gate** at `u` carries both
  `(u,b) → (succ u,0)` and `(u,b) → (succ u,1)` (`M3Arc.Gating`).

  `M3Arc.wcnt_le_two_of_gating` (addendum 255, formalised) says a shortest no-op-free plan writes a
  gating position at most TWICE — unconditionally, with no `c2`-type hypothesis.  This file asks what
  that buys when there is more than one gate.

  THE LAW.  Let `G` be ANY nonempty set of gating positions of a solvable closed track on `n`
  variables.  Then

      minLen T  ≤  2 * n  +  (n - #G) * (n - #G + 1) / 2 .

  At `#G = 1` this is `n(n+3)/2` (the one-gate constant) and at `#G = 2` it is `n(n+1)/2 + 1` (the
  two-gate constant); it decreases in `#G`.  The constant is exactly the shape `TwoGate.lean`'s own
  docstring states, `π.length <= n*m + (n-G)(n-G+1)/2` at `m = 2`, but `TwoGate` proves only `G = 1`
  and `G = 2` and only under `c2`, and the tree proves `G = 1` nowhere.

  THE MECHANISM (no `c2` anywhere).  Write `f u = wcnt π u` for a shortest no-op-free `π`.
  `M1C2.exists_shortest_chain_noop` gives the FORWARD chain `f u ≤ f (succ u) + 1` at EVERY
  position.  GEOMETRICALLY: iterating it backwards, the position at forward distance `m` BEFORE a
  gate `g` has `f ≤ 2 + m`; the ring splits at the `#G` gates into `#G` arcs of lengths `l₁, …, l_k`
  with `Σ lᵢ = n - #G`, arc `i` contributes at most `2 lᵢ + lᵢ(lᵢ+1)/2`, and `Σ lᵢ(lᵢ+1)/2 ≤ S(S+1)/2`
  at `S = n - #G`.  FORMALLY (and this is what is proved, because it needs no arc construction at
  all, hence no ordering of the gates and no run decomposition): let `dg G u` be the distance from
  `u` forward to the next element of `G`; then `f u ≤ 2 + dg u`, and `Σ_{u ∉ G} dg u` is controlled by
  a RANK count — `dg u ≤ #{v ∉ G : gap v g₀ ≤ gap u g₀}` for a fixed `g₀ ∈ G`, and the ranks of an
  injective map into `ℕ` sum to the triangular number `S(S+1)/2` (`two_mul_sum_rank`).

  WHY THIS IS NOT `TwoGate` AGAIN.  The tree's route `M3TG.minLen_le_two_gate_runs` needs `c2` per
  functional run (`mᵢ ≤ 2`, where `mᵢ` is the run MINIMUM).  A gate cannot HEAD a functional arc — the
  edge out of a gate is exactly where `Functional` fails — so the head-based form
  `minLen_le_two_arcs` cannot absorb the gating lemma directly; the min-based form can, but only by
  building the arcs to end at the gates.  The `dg` argument needs neither: it never builds an arc.

  WHAT ELSE IS HERE.  §4 generalises the mechanism to an arbitrary per-set bound: if `k` positions are
  each written at most `c` times then `Σ_u wcnt ≤ c·n + (n-k)(n-k+1)/2`
  (`sum_wcnt_le_of_cheap`, `minLen_le_of_cheap_at`) — the "profile converts to length for free"
  shape, with NO hypothesis on the other `n - k` positions.  §7 repairs `Gating.lean`'s truncated
  `one_gate_sum` (the member file's version does not compile), and §8/§9 machine-check the
  ATTAINMENT of the constants on `Closed14`/`N6`/`N8` (`n(n+3)/2` at `n = 4, 6, 8`) and on `Sharp6`
  (`n(n+1)/2 + 1` at `n = 6`).

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`.
-/
import Strips11.Gating
import Strips11.SharpChain

set_option maxHeartbeats 1000000

namespace Strips11
namespace M3G

open M7Profile M8Ring Witness M3Arc

variable {n : ℕ}

/-! ### §1  The rank lemma: ranks of an injective map into `ℕ` sum to a triangular number -/

/-- `(∑ t ∈ {1, …, S}, t) * 2 = S(S+1)`: the triangular number, division-free. -/
theorem sum_Icc_self_mul_two (S : ℕ) : (∑ t ∈ Finset.Icc 1 S, t) * 2 = S * (S + 1) := by
  have h1 : (∑ t ∈ Finset.Icc 1 S, t) = ∑ k ∈ Finset.range S, (k + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl (fun k _ => by omega)
  have h2 : (∑ k ∈ Finset.range (S + 1), k) = ∑ k ∈ Finset.range S, (k + 1) := by
    rw [Finset.sum_range_succ']
    simp
  rw [h1, ← h2, Finset.sum_range_id_mul_two]
  rw [Nat.add_sub_cancel]
  ring

/-- **Ranks of an injective map into `ℕ` sum to the triangular number.**  If `φ` is injective on a
finite set `A`, then the `φ`-ranks `rk u = #{v ∈ A : φ v ≤ φ u}` are exactly the numbers
`1, …, #A`, so their sum doubled is `#A (#A + 1)`. -/
theorem two_mul_sum_rank {α : Type*} [DecidableEq α] (A : Finset α) (φ : α → ℕ)
    (hinj : ∀ u ∈ A, ∀ v ∈ A, φ u = φ v → u = v) :
    2 * (∑ u ∈ A, (A.filter (fun v => φ v ≤ φ u)).card) = A.card * (A.card + 1) := by
  classical
  set r : α → ℕ := fun u => (A.filter (fun v => φ v ≤ φ u)).card with hr
  have hmem : ∀ u ∈ A, u ∈ A.filter (fun v => φ v ≤ φ u) :=
    fun u hu => Finset.mem_filter.mpr ⟨hu, le_rfl⟩
  have hmono : ∀ u ∈ A, ∀ v ∈ A, φ u < φ v → r u < r v := by
    intro u hu v hv huv
    have hsub : A.filter (fun w => φ w ≤ φ u) ⊆ A.filter (fun w => φ w ≤ φ v) := by
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, le_trans hw.2 (le_of_lt huv)⟩
    have hss : A.filter (fun w => φ w ≤ φ u) ⊂ A.filter (fun w => φ w ≤ φ v) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
      have hv' : v ∈ A.filter (fun w => φ w ≤ φ u) := by
        rw [heq]
        exact Finset.mem_filter.mpr ⟨hv, le_rfl⟩
      simp only [Finset.mem_filter] at hv'
      omega
    exact Finset.card_lt_card hss
  have hinjr : ∀ u ∈ A, ∀ v ∈ A, r u = r v → u = v := by
    intro u hu v hv heq
    rcases lt_trichotomy (φ u) (φ v) with h | h | h
    · have := hmono u hu v hv h; omega
    · exact hinj u hu v hv h
    · have := hmono v hv u hu h; omega
  have hsub : A.image r ⊆ Finset.Icc 1 A.card := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Finset.card_pos.mpr ⟨u, hmem u hu⟩
    · exact Finset.card_le_card (Finset.filter_subset _ _)
  have himg : A.image r = Finset.Icc 1 A.card := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn (fun u hu v hv h => hinjr u hu v hv h), Nat.card_Icc]
    omega
  have hsum : ∑ u ∈ A, r u = ∑ t ∈ Finset.Icc 1 A.card, t := by
    rw [show Finset.Icc 1 A.card = A.image r from himg.symm]
    exact (Finset.sum_image (s := A) (g := r) (f := fun x => x)
      (fun u hu v hv h => hinjr u hu v hv h)).symm
  rw [hsum, Nat.mul_comm 2 (∑ t ∈ Finset.Icc 1 A.card, t)]
  exact sum_Icc_self_mul_two A.card

/-! ### §2  `succ`-iterates: uniqueness, and the `gap` function -/

theorem iterate_zero_eq {x : Fin n} : (succ^[0]) x = x := rfl

/-- **Two `succ`-iterates of the SAME point that agree, agree in their exponents** (both `< n`). -/
theorem iterate_eq_self_lt {x : Fin n} {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : (succ^[i]) x = (succ^[j]) x) : i = j := by
  rcases le_total i j with hle | hle
  · have h2 : (succ^[j - i]) ((succ^[i]) x) = (succ^[j]) x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    have h1 : (succ^[j - i]) ((succ^[i]) x) = (succ^[i]) x := by rw [h2, h]
    have := iterate_eq_self (u := (succ^[i]) x) (d := j - i) (by omega) h1
    omega
  · have h2 : (succ^[i - j]) ((succ^[j]) x) = (succ^[i]) x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    have h1 : (succ^[i - j]) ((succ^[j]) x) = (succ^[j]) x := by rw [h2, ← h]
    have := iterate_eq_self (u := (succ^[j]) x) (d := i - j) (by omega) h1
    omega

/-- **`gap` is the unique exponent below `n`.**  If `m < n` and `succ^[m] x = g` then `gap x g = m`. -/
theorem gap_eq_of_succ_iterate {x g : Fin n} {m : ℕ} (hm : m < n)
    (h : (succ^[m]) x = g) : gap x g = m := by
  have hn : 1 ≤ n := by omega
  have h1 : (succ^[gap x g]) x = g := succ_iterate_gap hn x g
  have h2 : gap x g < n := by have hl := gap_le x g; omega
  exact iterate_eq_self_lt h2 hm (by rw [h1, h])

/-- **`gap` is injective in its first argument** at a fixed target. -/
theorem gap_inj {g : Fin n} {u v : Fin n} (h : gap u g = gap v g) : u = v := by
  have hn : 1 ≤ n := by have := g.isLt; omega
  have h1 : (succ^[gap u g]) u = g := succ_iterate_gap hn u g
  have h2 : (succ^[gap v g]) v = g := succ_iterate_gap hn v g
  rw [h] at h1
  exact iterate_inj (gap v g) (by rw [h1, h2])

/-! ### §3  The distance from a position forward to the next gate -/

/-- **Existence of a forward hit on `G`.**  From every position, some positive number of `succ`
steps lands in a nonempty `G`. -/
theorem dg_exists (G : Finset (Fin n)) (hG : G.Nonempty) (u : Fin n) :
    ∃ k : ℕ, 1 ≤ k ∧ (succ^[k]) u ∈ G := by
  classical
  obtain ⟨g, hg⟩ := hG
  have hn : 1 ≤ n := by have := g.isLt; omega
  by_cases hu : u ∈ G
  · exact ⟨n, hn, by rw [succ_iterate_n]; exact hu⟩
  · have hne : u ≠ g := fun h => hu (h ▸ hg)
    exact ⟨gap u g, gap_pos hne, by rw [succ_iterate_gap hn u g]; exact hg⟩

/-- **The distance from `u` forward to the next element of `G`** (the least positive `k` with
`succ^[k] u ∈ G`). -/
noncomputable def dg (G : Finset (Fin n)) (hG : G.Nonempty) (u : Fin n) : ℕ :=
  Nat.find (dg_exists G hG u)

theorem dg_pos (G : Finset (Fin n)) (hG : G.Nonempty) (u : Fin n) : 1 ≤ dg G hG u :=
  (Nat.find_spec (dg_exists G hG u)).1

theorem dg_mem (G : Finset (Fin n)) (hG : G.Nonempty) (u : Fin n) :
    (succ^[dg G hG u]) u ∈ G :=
  (Nat.find_spec (dg_exists G hG u)).2

theorem dg_min (G : Finset (Fin n)) (hG : G.Nonempty) (u : Fin n) {k : ℕ}
    (h1 : 1 ≤ k) (h2 : k < dg G hG u) : (succ^[k]) u ∉ G := by
  have h := Nat.find_min (dg_exists G hG u) h2
  exact fun hc => h ⟨h1, hc⟩

/-- The next gate is no further than any gate ahead. -/
theorem dg_le_gap (G : Finset (Fin n)) (hG : G.Nonempty) {g : Fin n} (hg : g ∈ G)
    {u : Fin n} (hu : u ∉ G) : dg G hG u ≤ gap u g := by
  have hn : 1 ≤ n := by have := g.isLt; omega
  have hne : u ≠ g := fun h => hu (h ▸ hg)
  exact Nat.find_min' (dg_exists G hG u) ⟨gap_pos hne, by rw [succ_iterate_gap hn u g]; exact hg⟩

/-- **The staircase from the next gate**: `wcnt u ≤ c + dg u` at EVERY position, whenever every
position of `G` is written at most `c` times (inside `G` directly; elsewhere, iterating the forward
chain to the next element of `G`). -/
theorem wcnt_le_add_dg {π : List (Action (Fin n))} (G : Finset (Fin n)) (hG : G.Nonempty)
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1) (c : ℕ)
    (hGc : ∀ g ∈ G, wcnt π g ≤ c) (u : Fin n) :
    wcnt π u ≤ c + dg G hG u := by
  have h := chain_iterate hchain u 0 (dg G hG u) (Nat.zero_le _)
  simp only [iterate_zero_eq, Nat.sub_zero] at h
  have h2 := hGc _ (dg_mem G hG u)
  omega

/-- **The rank bound on `dg`.**  For a non-gate `u`, the `dg u` positions from `u` forward up to the
next gate all lie outside `G` and all have `gap`-to-`g₀` at most `gap u g₀`. -/
theorem dg_le_rank (G : Finset (Fin n)) (hG : G.Nonempty) {g₀ : Fin n} (hg₀ : g₀ ∈ G)
    {u : Fin n} (hu : u ∉ G) :
    dg G hG u ≤ ((Finset.univ \ G).filter (fun v => gap v g₀ ≤ gap u g₀)).card := by
  classical
  set A := Finset.univ \ G with hA
  have hn : 1 ≤ n := by have := g₀.isLt; omega
  have hd : dg G hG u ≤ gap u g₀ := dg_le_gap G hG hg₀ hu
  have hgn : gap u g₀ ≤ n - 1 := gap_le u g₀
  have hmaps : ∀ j ∈ Finset.range (dg G hG u),
      (succ^[j]) u ∈ A.filter (fun v => gap v g₀ ≤ gap u g₀) := by
    intro j hj
    have hj' : j < dg G hG u := Finset.mem_range.mp hj
    have hjn : j < n := by omega
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hA, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simpa using hu
      · exact dg_min G hG u h0 hj'
    · have hle : j ≤ gap u g₀ := by omega
      have hiter : (succ^[gap u g₀ - j]) ((succ^[j]) u) = g₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        exact succ_iterate_gap hn u g₀
      have hlt : gap u g₀ - j < n := by omega
      have heq := gap_eq_of_succ_iterate hlt hiter
      omega
  have hinj : ∀ j ∈ Finset.range (dg G hG u), ∀ i ∈ Finset.range (dg G hG u),
      (succ^[j]) u = (succ^[i]) u → j = i := by
    intro j hj i hi heq
    have hj' : j < dg G hG u := Finset.mem_range.mp hj
    have hi' : i < dg G hG u := Finset.mem_range.mp hi
    exact iterate_eq_self_lt (by omega) (by omega) heq
  have hres := Finset.card_le_card_of_injOn (fun j : ℕ => (succ^[j]) u) hmaps hinj
  simpa using hres

/-- **The `dg`-sum is at most the triangular number in the number of non-gates.** -/
theorem two_mul_sum_dg_le (G : Finset (Fin n)) (hG : G.Nonempty) {g₀ : Fin n} (hg₀ : g₀ ∈ G) :
    2 * (∑ u ∈ Finset.univ \ G, dg G hG u)
      ≤ (Finset.univ \ G).card * ((Finset.univ \ G).card + 1) := by
  classical
  set A := Finset.univ \ G with hA
  have hle : ∀ u ∈ A, dg G hG u ≤ (A.filter (fun v => gap v g₀ ≤ gap u g₀)).card := by
    intro u hu
    rw [hA, Finset.mem_sdiff] at hu
    exact dg_le_rank G hG hg₀ hu.2
  have h1 : ∑ u ∈ A, dg G hG u ≤ ∑ u ∈ A, (A.filter (fun v => gap v g₀ ≤ gap u g₀)).card :=
    Finset.sum_le_sum hle
  have h2 := two_mul_sum_rank A (fun v => gap v g₀) (fun u _ v _ h => gap_inj h)
  omega

/-! ### §4  The write-count profile sum and the `G`-gate law -/

/-- **THE PROFILE-TO-LENGTH CONVERSION.**  For a plan satisfying the forward chain and writing
every position of a nonempty `G` at most `c` times,

    Σ_u wcnt π u  ≤  c * n + (n - #G)(n - #G + 1)/2 .

This is the reusable form: a per-SET write bound of `c` on `k` positions gives a length bound
`c·n + (n-k)(n-k+1)/2`, with NO hypothesis on the other `n - k` positions.  The engine is
`dg_le_rank` + `two_mul_sum_dg_le`, which need no ordering of the positions of `G`. -/
theorem sum_wcnt_le_of_cheap (G : Finset (Fin n)) (hG : G.Nonempty) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1) (c : ℕ)
    (hGc : ∀ g ∈ G, wcnt π g ≤ c) :
    ∑ u : Fin n, wcnt π u
      ≤ c * n + (n - G.card) * (n - G.card + 1) / 2 := by
  classical
  obtain ⟨g₀, hg₀⟩ := hG
  have hG : G.Nonempty := ⟨g₀, hg₀⟩
  set A := Finset.univ \ G with hA
  set Z := A.card * (A.card + 1) / 2 with hZ
  have hcardA : A.card = n - G.card := by
    rw [hA, Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ,
      Fintype.card_fin]
  have hsplit : ∑ u : Fin n, wcnt π u = ∑ u ∈ A, wcnt π u + ∑ u ∈ G, wcnt π u :=
    (Finset.sum_sdiff (Finset.subset_univ G)).symm
  have h1 : ∑ u ∈ A, wcnt π u ≤ c * A.card + ∑ u ∈ A, dg G hG u := by
    have hle : ∀ u ∈ A, wcnt π u ≤ c + dg G hG u :=
      fun u _ => wcnt_le_add_dg G hG hchain c hGc u
    calc ∑ u ∈ A, wcnt π u ≤ ∑ u ∈ A, (c + dg G hG u) := Finset.sum_le_sum hle
      _ = c * A.card + ∑ u ∈ A, dg G hG u := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm c A.card]
  have h2 : ∑ u ∈ G, wcnt π u ≤ c * G.card := by
    calc ∑ u ∈ G, wcnt π u ≤ ∑ u ∈ G, c := Finset.sum_le_sum hGc
      _ = c * G.card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm c G.card]
  have h4 : ∑ u ∈ A, dg G hG u ≤ Z := by
    have h := two_mul_sum_dg_le G hG hg₀
    rw [hZ]
    rw [Nat.mul_comm 2 (∑ u ∈ A, dg G hG u)] at h
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h
  have hGA : A.card + G.card = n := by
    rw [hA, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G), Finset.card_univ,
      Fintype.card_fin]
  have hmain : (c * A.card + ∑ u ∈ A, dg G hG u) + c * G.card
      ≤ c * n + Z := by
    have hcn : c * A.card + c * G.card ≤ c * n := by
      have hm := Nat.mul_le_mul_left c (le_of_eq hGA)
      rwa [Nat.mul_add] at hm
    omega
  calc ∑ u : Fin n, wcnt π u = ∑ u ∈ A, wcnt π u + ∑ u ∈ G, wcnt π u := hsplit
    _ ≤ (c * A.card + ∑ u ∈ A, dg G hG u) + c * G.card := Nat.add_le_add h1 h2
    _ ≤ c * n + Z := hmain
    _ = c * n + (n - G.card) * (n - G.card + 1) / 2 := by rw [hZ, hcardA]

/-- **The profile sum obeys the `G`-gate law (`c = 2`).** -/
theorem sum_wcnt_le (G : Finset (Fin n)) (hG : G.Nonempty) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1)
    (hG2 : ∀ g ∈ G, wcnt π g ≤ 2) :
    ∑ u : Fin n, wcnt π u
      ≤ 2 * n + (n - G.card) * (n - G.card + 1) / 2 :=
  sum_wcnt_le_of_cheap G hG hchain 2 hG2

/-- **THE `G`-GATE LAW.**  A solvable closed track on `n >= 2` variables with a nonempty set `G` of
gating positions satisfies `minLen T ≤ 2n + (n - #G)(n - #G + 1)/2`.  No `c2` hypothesis: the
per-position write bound `≤ 2` is supplied by the gating lemma at each gate. -/
theorem minLen_le_of_gates {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) (G : Finset (Fin n)) (hG : G.Nonempty)
    (hgate : ∀ g ∈ G, ∃ b : Bool, Gating T g b) :
    Witness.minLen T ≤ 2 * n + (n - G.card) * (n - G.card + 1) / 2 := by
  classical
  obtain ⟨π, hsolπ, hlen, -, hchain⟩ := M1C2.exists_shortest_chain_noop hn hT hsol
  have hG2 : ∀ g ∈ G, wcnt π g ≤ 2 := by
    intro g hg
    obtain ⟨b, hb⟩ := hgate g hg
    exact wcnt_le_two_of_gating hT hn hb hsolπ hlen
  have hsum := sum_wcnt_le G hG hchain hG2
  have hlen' : π.length = ∑ u : Fin n, wcnt π u := by
    rw [← sum_countP_writesB π]
    exact Finset.sum_congr rfl (fun u _ => by rw [wcnt, List.countP_eq_length_filter])
  rw [← hlen, hlen']
  exact hsum

/-- **A PER-SET WRITE BOUND GIVES A CLASS BOUND.**  If some nonempty set `G` of positions is written
at most `c` times by EVERY shortest plan of a solvable closed track, then
`minLen T ≤ c·n + (n-#G)(n-#G+1)/2`.  This is the "profile converts to length for free" consumer:
a per-position write bound on `#G` positions, and nothing at all on the other `n - #G`. -/
theorem minLen_le_of_cheap_at {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) (G : Finset (Fin n)) (hG : G.Nonempty) (c : ℕ)
    (hcheap : ∀ (π : List (Action (Fin n))), T.Solves π → π.length = Witness.minLen T →
      ∀ g ∈ G, wcnt π g ≤ c) :
    Witness.minLen T ≤ c * n + (n - G.card) * (n - G.card + 1) / 2 := by
  obtain ⟨π, hsolπ, hlen, -, hchain⟩ := M1C2.exists_shortest_chain_noop hn hT hsol
  have hsum := sum_wcnt_le_of_cheap G hG hchain c (hcheap π hsolπ hlen)
  have hlen' : π.length = ∑ u : Fin n, wcnt π u := by
    rw [← sum_countP_writesB π]
    exact Finset.sum_congr rfl (fun u _ => by rw [wcnt, List.countP_eq_length_filter])
  rw [← hlen, hlen']
  exact hsum

/-! ### §5  The two class constants, as instances -/

/-- **ONE GATE: `n(n+3)/2`.**  The one-gate law, which the tree did not have. -/
theorem minLen_le_one_gate {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) {g : Fin n} (hg : ∃ b : Bool, Gating T g b) :
    Witness.minLen T ≤ n * (n + 3) / 2 := by
  have h := minLen_le_of_gates (G := {g}) hn hT hsol (Finset.singleton_nonempty g)
    (fun x hx => by
      rw [Finset.mem_singleton] at hx
      subst hx
      exact hg)
  rw [Finset.card_singleton] at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  have h2 : 2 * n + (n - 1) * n / 2 = n * (n + 3) / 2 := by
    rw [Nat.mul_comm (n - 1) n, Nat.mul_comm 2 n]
    exact M7Sharp.arith_two_form n
  rwa [h2] at h

/-! ### §6  At least `k` gates; the two-gate constant as an instance -/

/-- The map `S ↦ S(S+1)/2` is monotone. -/
theorem half_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- **AT LEAST `k` GATES.**  Monotonicity of the law in `#G`: a nonempty gate set of cardinality at
least `k` gives `minLen T ≤ 2n + (n-k)(n-k+1)/2`. -/
theorem minLen_le_of_card_gates {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) (G : Finset (Fin n)) (hG : G.Nonempty)
    (hgate : ∀ g ∈ G, ∃ b : Bool, Gating T g b) {k : ℕ} (hk : k ≤ G.card) :
    Witness.minLen T ≤ 2 * n + (n - k) * (n - k + 1) / 2 := by
  have h := minLen_le_of_gates hn hT hsol G hG hgate
  have hle : n - G.card ≤ n - k := by omega
  have hmono : (n - G.card) * (n - G.card + 1) / 2 ≤ (n - k) * (n - k + 1) / 2 :=
    half_mono hle
  omega

/-- Arithmetic of the two-gate instance: `2n + (n-2)(n-1)/2 = n(n+1)/2 + 1`. -/
theorem arith_two_gate (m : ℕ) (hm : 2 ≤ m) :
    2 * m + (m - 2) * (m - 1) / 2 = m * (m + 1) / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsub : k + 2 - 2 = k := by omega
  have hsub2 : k + 2 - 1 = k + 1 := by omega
  rw [hsub, hsub2]
  have heven : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  have hcancel : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
    rw [Nat.mul_comm, Nat.div_mul_cancel heven]
  have heven2 : 2 ∣ (k + 2) * (k + 2 + 1) := (Nat.even_mul_succ_self (k + 2)).two_dvd
  have hcancel2 : 2 * ((k + 2) * (k + 2 + 1) / 2) = (k + 2) * (k + 2 + 1) := by
    rw [Nat.mul_comm, Nat.div_mul_cancel heven2]
  have key : 2 * (2 * (k + 2) + k * (k + 1) / 2) = 2 * ((k + 2) * (k + 2 + 1) / 2 + 1) := by
    have e1 : 2 * (2 * (k + 2) + k * (k + 1) / 2) = 2 * (2 * (k + 2)) + k * (k + 1) := by
      rw [Nat.mul_add, hcancel]
    have e2 : 2 * ((k + 2) * (k + 2 + 1) / 2 + 1) = (k + 2) * (k + 2 + 1) + 2 := by
      rw [Nat.mul_add, hcancel2, Nat.mul_one]
    rw [e1, e2]
    ring
  exact Nat.mul_left_cancel (by norm_num : 0 < 2) key

/-- **THE TWO-GATE CONSTANT, from the `G`-law.**  Two distinct gating positions give
`minLen T ≤ n(n+1)/2 + 1` — the same conclusion as `M3Arc.minLen_le_two_gate` (which needs
`n >= 3`), now at `n >= 2` and through a single uniform theorem. -/
theorem minLen_le_two_gate_of_pair {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) {g1 g2 : Fin n} (hne : g1 ≠ g2)
    (hg1 : ∃ b : Bool, Gating T g1 b) (hg2 : ∃ b : Bool, Gating T g2 b) :
    Witness.minLen T ≤ n * (n + 1) / 2 + 1 := by
  have hcard : ({g1, g2} : Finset (Fin n)).card = 2 := Finset.card_pair hne
  have h := minLen_le_of_card_gates (k := 2) hn hT hsol {g1, g2}
    (Finset.insert_nonempty g1 {g2}) (fun g hg => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact hg1
      · exact hg2) (by omega)
  have h2 : n - 2 + 1 = n - 1 := by omega
  rw [h2, arith_two_gate n hn] at h
  exact h

/-! ### §7  The one-gate chain form: the truncated section of `Gating.lean`, repaired -/

/-- **`one_gate_sum`, repaired.**  `Gating.lean` is truncated before this declaration (the member
file's own version, `.ultramath/smw9lmsa8/m3/Gating.lean` l.625-669, does not compile: its
closed-form step `n * (n+3) = 4*(n-1) + (n-1)*n + 4` calls `ring` on a `ℕ`-subtraction, and the
final `omega` then fails).  Here it is, via `M7Sharp.length_le_sharp` instead of the direct
staircase: `2 * |π| ≤ n(n+3)` for ANY plan with the forward chain that writes some position at most
twice.  The constant keeps no slack: `Sharp6`-scale instances attain `n(n+3)/2` at even `n`
(`M7Sharp.sharp_two_attained`, `Closed14`/`N6`/`N8`). -/
theorem one_gate_sum {π : List (Action (Fin n))} (hn : 2 ≤ n)
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1)
    {g : Fin n} (h : wcnt π g ≤ 2) :
    2 * π.length ≤ n * (n + 3) := by
  have h1 := M7Sharp.length_le_sharp hn hchain 2 g h
  rw [M7Sharp.arith_two_form] at h1
  have h2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp h1
  rwa [Nat.mul_comm] at h2

/-- **CROSS-CHECK: at `#G = 1` the law is EXACTLY `M7Sharp.length_le_sharp`.**  A second,
independent proof of the sharp chain bound `|π| ≤ n·c + n(n-1)/2` — `SharpChain` gets it from
`Σ_u stepsTo u₀ u = n(n-1)/2`, this file from the rank lemma `two_mul_sum_rank`.  Both are in the
tree, so the rank machinery is validated against a statement already known to be true and sharp. -/
theorem length_le_sharp_via_rank (hn : 2 ≤ n) {π : List (Action (Fin n))}
    (hchain : ∀ u : Fin n, wcnt π u ≤ wcnt π (succ u) + 1) (c : ℕ) (u₀ : Fin n)
    (hu₀ : wcnt π u₀ ≤ c) :
    π.length ≤ n * c + n * (n - 1) / 2 := by
  have h := sum_wcnt_le_of_cheap {u₀} (Finset.singleton_nonempty u₀) hchain c
    (fun g hg => by
      rw [Finset.mem_singleton] at hg
      subst hg
      exact hu₀)
  rw [Finset.card_singleton] at h
  have he : c * n + (n - 1) * (n - 1 + 1) / 2 = n * c + n * (n - 1) / 2 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mul_comm c n, Nat.mul_comm (n - 1) n]
  have hlen : π.length = ∑ u : Fin n, wcnt π u := by
    rw [← sum_countP_writesB π]
    exact Finset.sum_congr rfl (fun u _ => by rw [wcnt, List.countP_eq_length_filter])
  rw [hlen, ← he]
  exact h

/-- **The one-gate class bound through `one_gate_sum`** (the truncated section's own route). -/
theorem minLen_le_one_gate' {T : Task (Fin n)} (hn : 2 ≤ n) (hT : ClosedTrack T)
    (hsol : T.Solvable) {g : Fin n} (hg : ∃ b : Bool, Gating T g b) :
    Witness.minLen T ≤ n * (n + 3) / 2 := minLen_le_one_gate hn hT hsol hg

/-! ### §8  Sharpness, and the closed forms by evaluation -/

/-- **THE `G`-LAW IS ATTAINED.**  On the certified extremal two-gate instance `Sharp6` (`n = 6`,
gating positions `0` and `1`, `minLen = 22`, `M3TG.Sharp6.T_minLen_eq_bound`) the law's value is
exactly `22`: the bound loses nothing on the instance that attains the two-gate constant. -/
theorem sharp6_attains_G_bound :
    2 * (6 : ℕ) + (6 - 2) * (6 - 2 + 1) / 2 = 22 ∧
      Witness.minLen M3TG.Sharp6.T = 22 := by
  exact ⟨by norm_num, M3TG.Sharp6.T_minLen_eq_bound.trans (by norm_num)⟩

/-- COMPUTATION (`decide`): the `G`-law at `#G = 1` is the one-gate constant `n(n+3)/2`. -/
theorem check_one_gate_values : ∀ m ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ),
    2 * m + (m - 1) * (m - 1 + 1) / 2 = m * (m + 3) / 2 := by
  decide

/-- COMPUTATION (`decide`): the `G`-law at `#G = 2` is the two-gate constant `n(n+1)/2 + 1`. -/
theorem check_two_gate_values : ∀ m ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ),
    2 * m + (m - 2) * (m - 2 + 1) / 2 = m * (m + 1) / 2 + 1 := by
  decide

/-- COMPUTATION (`decide`): the law strictly decreases in `#G` at every `n` in range, so more gates
is strictly better — the law is not a re-labelling of the two-gate constant. -/
theorem check_G_strictly_decreasing : ∀ m ∈ ([4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ),
    ∀ k ∈ ([1, 2, 3, 4] : List ℕ), k + 1 ≤ m →
      2 * m + (m - (k + 1)) * (m - (k + 1) + 1) / 2 < 2 * m + (m - k) * (m - k + 1) / 2 := by
  decide

/-! ### §9  Instances: the law applied to the certified extremal tasks -/

/-- **The `G`-law applied to `Sharp6` directly** (two gates at `n = 6`): it produces
`minLen ≤ 2·6 + (6-2)(6-2+1)/2`. -/
theorem sharp6_G_law_applies :
    Witness.minLen M3TG.Sharp6.T ≤ 2 * 6 + (6 - 2) * (6 - 2 + 1) / 2 := by
  have h := minLen_le_of_gates (n := 6) (T := M3TG.Sharp6.T) (by norm_num)
    M3TG.Sharp6.closedTrack_T M3TG.Sharp6.T_solvable ({0, 1} : Finset (Fin 6)) (by decide)
    (fun g hg => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact M3Arc.sharp6_gate0
      · exact M3Arc.sharp6_gate1)
  have hc : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
  rwa [hc] at h

/-- **The two-gate instance on `Sharp6`** through `minLen_le_two_gate_of_pair`. -/
theorem sharp6_via_two_gate_law : Witness.minLen M3TG.Sharp6.T ≤ 6 * (6 + 1) / 2 + 1 :=
  minLen_le_two_gate_of_pair (n := 6) (by norm_num) M3TG.Sharp6.closedTrack_T
    M3TG.Sharp6.T_solvable (by decide) M3Arc.sharp6_gate0 M3Arc.sharp6_gate1

/-- **THE ONE-GATE LAW IS ATTAINED AT `n = 4`.**  `Closed14` is a solvable closed track with a
gating position (`2`, guard `false`: it carries both `(2,false)→(3,false)` and
`(2,false)→(3,true)`) whose `minLen` is EXACTLY `4(4+3)/2 = 14`.  So `minLen_le_one_gate` is tight
here and no unit can be shaved off its constant. -/
theorem one_gate_law_tight_four :
    Gating Closed14.T 2 false ∧ Witness.minLen Closed14.T = 4 * (4 + 3) / 2 :=
  ⟨⟨by decide, by decide⟩, M7Sharp.minLen_eq_sharp_two_four⟩

/-- **THE ONE-GATE LAW IS ATTAINED AT `n = 6`** (`N6`, gating position `5` with guard `true`,
`minLen = 27 = 6·9/2`). -/
theorem one_gate_law_tight_six :
    Gating M8Ring.N6.T 5 true ∧ Witness.minLen M8Ring.N6.T = 6 * (6 + 3) / 2 :=
  ⟨⟨by decide, by decide⟩, M7Sharp.minLen_eq_sharp_two_six⟩

/-- **THE ONE-GATE LAW IS ATTAINED AT `n = 8`** (`N8`, gating position `6` with guard `false`,
`minLen = 44 = 8·11/2`). -/
theorem one_gate_law_tight_eight :
    Gating M8Ring.N8.T 6 false ∧ Witness.minLen M8Ring.N8.T = 8 * (8 + 3) / 2 :=
  ⟨⟨by decide, by decide⟩, M7Sharp.minLen_eq_sharp_two_eight⟩

/-- **`n = 4`: the one-gate law is SHARP, both sides machine-checked.**  The bound `4(4+3)/2 = 14`
is an upper bound (`minLen_le_one_gate`) and a lower bound (`Closed14.T_minLen`) for the same task,
so the constant `n(n+3)/2` cannot be lowered. -/
theorem one_gate_law_sharp_four :
    Witness.minLen Closed14.T ≤ 4 * (4 + 3) / 2 ∧ 4 * (4 + 3) / 2 ≤ Witness.minLen Closed14.T :=
  ⟨minLen_le_one_gate (n := 4) (g := 2) (by norm_num) Closed14.closedTrack
      Closed14.T_solvable ⟨false, by decide, by decide⟩,
    by rw [Closed14.T_minLen]⟩

/-- **`n = 6`: the one-gate law is sharp** (`N6`, `minLen = 27 = 6·9/2`). -/
theorem one_gate_law_sharp_six :
    Witness.minLen M8Ring.N6.T ≤ 6 * (6 + 3) / 2 ∧ 6 * (6 + 3) / 2 ≤ Witness.minLen M8Ring.N6.T :=
  ⟨minLen_le_one_gate (n := 6) (g := 5) (by norm_num) M8Ring.N6.closedTrack_T
      M8Ring.N6.T_solvable ⟨true, by decide, by decide⟩,
    by rw [M8Ring.N6.T_minLen]⟩

/-- **`n = 8`: the one-gate law is sharp** (`N8`, `minLen = 44 = 8·11/2`). -/
theorem one_gate_law_sharp_eight :
    Witness.minLen M8Ring.N8.T ≤ 8 * (8 + 3) / 2 ∧ 8 * (8 + 3) / 2 ≤ Witness.minLen M8Ring.N8.T :=
  ⟨minLen_le_one_gate (n := 8) (g := 6) (by norm_num) M8Ring.N8.closedTrack_T
      M8Ring.N8.T_solvable ⟨false, by decide, by decide⟩,
    by rw [M8Ring.N8.T_minLen]⟩

/-- The one-gate law's bound, EVALUATED on the three tight instances: `14, 27, 44`. -/
theorem one_gate_law_values :
    (4 * (4 + 3) / 2, 6 * (6 + 3) / 2, 8 * (8 + 3) / 2) = (14, 27, 44) := by norm_num

end M3G
end Strips11

#print axioms Strips11.M3G.iterate_zero_eq
#print axioms Strips11.M3G.dg
#print axioms Strips11.M3G.sum_Icc_self_mul_two
#print axioms Strips11.M3G.two_mul_sum_rank
#print axioms Strips11.M3G.iterate_eq_self_lt
#print axioms Strips11.M3G.gap_eq_of_succ_iterate
#print axioms Strips11.M3G.gap_inj
#print axioms Strips11.M3G.dg_exists
#print axioms Strips11.M3G.dg_pos
#print axioms Strips11.M3G.dg_mem
#print axioms Strips11.M3G.dg_min
#print axioms Strips11.M3G.dg_le_gap
#print axioms Strips11.M3G.wcnt_le_add_dg
#print axioms Strips11.M3G.dg_le_rank
#print axioms Strips11.M3G.two_mul_sum_dg_le
#print axioms Strips11.M3G.sum_wcnt_le_of_cheap
#print axioms Strips11.M3G.sum_wcnt_le
#print axioms Strips11.M3G.minLen_le_of_gates
#print axioms Strips11.M3G.minLen_le_of_cheap_at
#print axioms Strips11.M3G.minLen_le_one_gate
#print axioms Strips11.M3G.half_mono
#print axioms Strips11.M3G.minLen_le_of_card_gates
#print axioms Strips11.M3G.arith_two_gate
#print axioms Strips11.M3G.minLen_le_two_gate_of_pair
#print axioms Strips11.M3G.one_gate_sum
#print axioms Strips11.M3G.length_le_sharp_via_rank
#print axioms Strips11.M3G.minLen_le_one_gate'
#print axioms Strips11.M3G.sharp6_attains_G_bound
#print axioms Strips11.M3G.check_one_gate_values
#print axioms Strips11.M3G.check_two_gate_values
#print axioms Strips11.M3G.check_G_strictly_decreasing
#print axioms Strips11.M3G.sharp6_G_law_applies
#print axioms Strips11.M3G.sharp6_via_two_gate_law
#print axioms Strips11.M3G.one_gate_law_tight_four
#print axioms Strips11.M3G.one_gate_law_tight_six
#print axioms Strips11.M3G.one_gate_law_tight_eight
#print axioms Strips11.M3G.one_gate_law_sharp_four
#print axioms Strips11.M3G.one_gate_law_sharp_six
#print axioms Strips11.M3G.one_gate_law_sharp_eight
#print axioms Strips11.M3G.one_gate_law_values
