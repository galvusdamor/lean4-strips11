import StripsOneOne.MXFlowerStretch
import StripsOneOne.MXRoundDelete
import Mathlib.Data.Int.Interval

/-!
# The two-lobe minimal core is polynomial (HANDOFF.md §47)

`Core` (from `MXFlowerStretch.lean`) is the minimal core of §46: two two-lobe flowers `X ~ Y` with
twinned hubs, every other token a cycle token of a set `C` joined within `δ`, each lobe twinned
into `C`.  We prove that a cheapest run has at most `m · (8δ + 3N + 26)` moves, where
`N = m² (4δ + 11)² (8δ + 21)` (`Core.poly`).  No fold liveness is needed.

**Round deletion** (`round_delete`, `MXRoundDelete.lean`).  Take two cuts `t₁ < t₂`, right after
departures of `X`, with the same *key*: the positions of `X` and `Y`, the lobe-start differences
`d_X`, `d_Y`, and the difference of the numbers of departures of `X` and `Y`.  Then on `[t₁, t₂)`
each flower starts each of its lobes exactly `r ≥ 1` times.  Park the flowers from `t₁` to `t₂`
and every cycle token from `t₁` to its `r`-th return.
* *Cover for the flowers* (`Core.flower_cover`): a flower on the same lobe state at both cuts
  enters every lobe state exactly `r` times and its hub at least `r` times (`lobe_eq`, the exact
  form of `lobe_flow`).
* *Stay for the flowers* (`Core.flower_stay`): since the parked state is entered exactly `r` times,
  the flower does not leave it after its `r`-th return.
* *Cover for cycle tokens*: `cyc_cover`.  If some cycle token returns fewer than `r` times after
  `t₁`, `Core.one_bound` bounds the rest of the run instead.

**Keys** take few values: `|d_b| ≤ 2δ + 5` (`lobe_block`), and the departure difference is at most
`4δ + 10` (`Core.heads_close`, by rigidity).  Among the first `N + 1` departures of `X` two share
a key; before them the run is short by `Core.hub_bound`, after them by round deletion.
-/

namespace MX

variable {k m : ℕ}

namespace FlowerFold

variable {I : Inst k m} (D : FlowerFold I)

section Exact

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Exact lobe flow.**  If the flower sits on the same state at both ends of a window, every
position of a lobe is entered exactly as often as the lobe head. -/
lemma lobe_eq (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L) (b a : Bool)
    (hsame : conf T (D.tk b) = conf B (D.tk b)) {i : ℕ} (hi : 1 ≤ i) {e : ℕ → ℕ}
    (he : ∀ j < i + 1, e j < D.len b ∧ D.st (D.nextP^[j] (D.cp b a)) = D.nxt^[e j] (D.hub b))
    (hinj : ∀ i₁ i₂, i₁ < i + 1 → i₂ < i + 1 → e i₁ = e i₂ → i₁ = i₂) :
    D.cnt conf o T B (D.nextP (D.cp b a)) = D.cnt conf o T B (D.nextP^[i] (D.cp b a)) := by
  classical
  have he0 : e 0 = 0 := by
    have h1 := (he 0 (by omega)).2
    rw [Function.iterate_zero, id, D.st_cp] at h1
    exact D.iter_inj b (he 0 (by omega)).1 (by have := D.pos_lt b; omega) (by rw [← h1]; rfl)
  have hnh : ∀ j, 1 ≤ j → j ≤ i → ¬ D.Hub (D.nextP^[j] (D.cp b a)) := by
    intro j h1 h2 ⟨b', hb'⟩
    have hej : e j ≠ 0 := fun e' => by
      have := hinj j 0 (by omega) (by omega) (by rw [e', he0]); omega
    rw [(he j (by omega)).2] at hb'
    exact D.iter_ne_hub b b' (by omega) (he j (by omega)).1 hb'
  let M : Conf k m → ℕ → ℕ := fun c j =>
    D.mark false c (fun _ => False) (D.cp b a) (.inl (D.nextP^[j] (D.cp b a)))
  have tele : ∀ n, 1 ≤ n → n ≤ i →
      D.cnt conf o T B (D.nextP (D.cp b a)) + ∑ j ∈ Finset.range n, M (conf T) j =
        D.cnt conf o T B (D.nextP^[n] (D.cp b a)) + ∑ j ∈ Finset.range n, M (conf B) j := by
    intro n h1 h2
    induction n, h1 using Nat.le_induction with
    | base =>
      simp only [M, Finset.sum_range_one, Function.iterate_zero, id, D.mark_inl_hub,
        Function.iterate_one]
    | succ n hn ih =>
      have ih := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Function.iterate_succ_apply']
      obtain ⟨s, hs1, hs⟩ := D.exists_inl_of_not_hub (hnh n hn (by omega))
      have fl := nEnt_flow h (I.owner s) s hTB hBL
      rw [← D.cnt_inl h hown hBL hs, ← D.cnt_next h hown hBL hs] at fl
      simp only [M] at ih ⊢
      rw [hs1, D.mark_inl_nonhub _ _ _ _ hs, D.mark_inl_nonhub _ _ _ _ hs]
      rw [hs1] at ih
      omega
  have hM : ∀ j, M (conf T) j = M (conf B) j := by
    intro j
    simp only [M, mark, D.own_iter_nextP, D.st_cp, D.own_hub, hsame]
  have := tele i hi le_rfl
  have hsum : ∑ j ∈ Finset.range i, M (conf T) j = ∑ j ∈ Finset.range i, M (conf B) j :=
    Finset.sum_congr rfl (fun j _ => hM j)
  omega

/-- Every state of a lobe is entered exactly as often as its head, on a window at whose ends the
flower sits on the same state. -/
lemma lobe_state_eq (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L) (b : Bool)
    (hsame : conf T (D.tk b) = conf B (D.tk b)) {j : ℕ} (h0 : 0 < j) (hj : j < D.len b) :
    nEnt o (D.tk b) (D.nxt^[j] (D.hub b)) T B =
      nEnt o (D.tk b) (D.head b (decide (D.pos b < j))) T B := by
  obtain ⟨i, hi, hp, e, he, hinj⟩ := D.lobe_param b (decide (D.pos b < j)) h0 hj rfl
  have f := D.lobe_eq h hown hTB hBL b _ hsame hi he hinj
  rw [hp, D.cnt_inl h hown hBL (fun b' => D.iter_ne_hub b b' h0 hj), D.own_iter, D.own_hub,
    D.nextP_cp_head, D.cnt_inl h hown hBL (D.head_ne_hub _ _), D.own_head] at f
  exact f.symm

/-- Off the hub at both ends of a window, a lobe head is entered at most as often as the hub. -/
lemma head_le_hub (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z)
    {T B : ℕ} (hTB : T ≤ B) (hBL : B ≤ L) (b a : Bool) (hT : conf T (D.tk b) ≠ D.hub b)
    (hB : conf B (D.tk b) ≠ D.hub b) :
    nEnt o (D.tk b) (D.head b a) T B ≤ nEnt o (D.tk b) (D.hub b) T B := by
  have h1 := D.head_le_exit h hown (T := T) hBL b a
  have h2 := nEnt_flow h (D.tk b) (D.hub b) hTB hBL
  simp only [hT, hB, ite_false, add_zero] at h2
  omega

/-- A departure to a lobe head leaves the hub. -/
lemma dep_from (h : IsRun I conf o L) (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {t : ℕ}
    (ht : t < L) {b a : Bool} (ho : o t = some (D.tk b, D.head b a)) :
    conf t (D.tk b) = D.hub b := by
  obtain ⟨i, h1, h2⟩ := D.move_pos h hown ht ho
  have e1 : D.nextP i = .inl (D.head b a) := D.eq_inl_of_st (D.head_ne_hub b a) h2
  have e2 : i = D.cp b a := D.nextP.injective (by rw [e1, D.nextP_cp_head])
  rw [← h1, e2, D.st_cp]

end Exact

section Core

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} {δ : ℕ}

/-- **Cover for a flower.**  Let the flower sit on the same non-hub state at `t₁ ≤ t₂` and start
each lobe exactly `r` times in between.  Then it enters each lobe state exactly `r` times and every
state at least `r` times. -/
lemma Core.flower_cover (hc : D.Core conf o L C nxtC δ) {t₁ t₂ r : ℕ} (h12 : t₁ ≤ t₂)
    (h2L : t₂ ≤ L) (b : Bool) (hsame : conf t₁ (D.tk b) = conf t₂ (D.tk b))
    (hoff1 : conf t₁ (D.tk b) ≠ D.hub b) (hoff2 : conf t₂ (D.tk b) ≠ D.hub b)
    (hr : ∀ a, nEnt o (D.tk b) (D.head b a) t₁ t₂ = r) :
    (∀ s, I.owner s = D.tk b → s ≠ D.hub b → nEnt o (D.tk b) s t₁ t₂ = r) ∧
      ∀ s, I.owner s = D.tk b → r ≤ nEnt o (D.tk b) s t₁ t₂ := by
  have hown' := Core.own' D hc
  have hlobe : ∀ s, I.owner s = D.tk b → s ≠ D.hub b → nEnt o (D.tk b) s t₁ t₂ = r := by
    intro s hs hne
    obtain ⟨j, hj, rfl⟩ := hc.cyc b s hs
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact absurd rfl hne
    · rw [D.lobe_state_eq hc.short.1 hown' h12 h2L b hsame h0 hj, hr]
  refine ⟨hlobe, fun s hs => ?_⟩
  by_cases hne : s = D.hub b
  · subst hne
    have := D.head_le_hub hc.short.1 hown' h12 h2L b false hoff1 hoff2
    rw [hr] at this
    exact this
  · rw [hlobe s hs hne]

/-- **Stay for a flower.**  Under the hypotheses of `Core.flower_cover`, once the flower has
re-entered its time-`t₁` state `r` times it stays there up to `t₂`. -/
lemma Core.flower_stay (hc : D.Core conf o L C nxtC δ) {t₁ t₂ r : ℕ} (h12 : t₁ ≤ t₂)
    (h2L : t₂ ≤ L) (b : Bool) (hsame : conf t₁ (D.tk b) = conf t₂ (D.tk b))
    (hoff1 : conf t₁ (D.tk b) ≠ D.hub b) (hoff2 : conf t₂ (D.tk b) ≠ D.hub b)
    (hr : ∀ a, nEnt o (D.tk b) (D.head b a) t₁ t₂ = r) :
    ∀ t, t₁ ≤ t → t < t₂ → r ≤ nEnt o (D.tk b) (conf t₁ (D.tk b)) t₁ t →
      conf t (D.tk b) = conf t₁ (D.tk b) := by
  intro t h1 h2 hn
  by_contra hne
  have hexact := (Core.flower_cover D hc h12 h2L b hsame hoff1 hoff2 hr).1 _ (hc.own t₁ _) hoff1
  obtain ⟨u, hu1, hu2, hou⟩ := exists_entry hc.short.1 (z := D.tk b) (s := conf t₁ (D.tk b))
    (a := t) (b := t₂) h2L hne hsame.symm h2.le
  have hsplit := nEnt_split o (D.tk b) (conf t₁ (D.tk b)) (a := t₁) (b := t) (c := t₂) h1 h2.le
  have hpos : 1 ≤ nEnt o (D.tk b) (conf t₁ (D.tk b)) t t₂ := by
    have : u ∈ entSet o (D.tk b) (conf t₁ (D.tk b)) t t₂ := by
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hu1, hu2⟩, hou⟩
    exact Finset.card_pos.2 ⟨u, this⟩
  omega

/-- **Lobe starts are balanced** on every window: `|d_b| ≤ 2δ + 5`. -/
lemma Core.heads_bal (hc : D.Core conf o L C nxtC δ) (b a : Bool) {T B : ℕ} (hTB : T ≤ B)
    (hBL : B ≤ L) :
    nEnt o (D.tk b) (D.head b a) T B ≤ nEnt o (D.tk b) (D.head b (!a)) T B + (2 * δ + 5) := by
  obtain ⟨j₁, h01, hj1, ha1, s₁', ht1, h1C⟩ := hc.lobeC b a
  obtain ⟨j₂, h02, hj2, ha2, s₂', ht2, h2C⟩ := hc.lobeC b (!a)
  exact D.lobe_block hc.short hc.own hc.S hc.conn b a (hc.outC b) h01 hj1 ha1 h02 hj2 ha2 ht1 h1C
    ht2 h2C hTB hBL

/-- **The two flowers start each lobe equally often** up to `2δ + 5`, on every window. -/
lemma Core.heads_close (hc : D.Core conf o L C nxtC δ) (b a : Bool) {T B : ℕ} (hTB : T ≤ B)
    (hBL : B ≤ L) :
    nEnt o (D.tk b) (D.head b a) T B ≤ nEnt o (D.tk (!b)) (D.head (!b) a) T B + (2 * δ + 5) := by
  have hown' := Core.own' D hc
  obtain ⟨j₁, h01, hj1, ha1, s₁', ht1, h1C⟩ := hc.lobeC b a
  obtain ⟨j₂, h02, hj2, ha2, s₂', ht2, h2C⟩ := hc.lobeC (!b) a
  have f1 := (D.lobe_state_head hc.short.1 hown' hTB hBL b h01 hj1).1
  have f2 := (D.lobe_state_head hc.short.1 hown' hTB hBL (!b) h02 hj2).2
  rw [ha1] at f1
  rw [ha2] at f2
  have r := nEnt_rigid_win D.symm hc.short hc.own hc.S hc.conn (O₁ := D.tk b) (hc.outC b)
    (by rw [D.own_iter, D.own_hub]) (hc.outC (!b)) ht1 h1C ht2 h2C (a := T) hBL
  omega

/-- The departures of `X` on `[0, t)`. -/
noncomputable def deps (o : ℕ → Option (Fin k × Fin m)) (b : Bool) (t : ℕ) : ℕ :=
  nEnt o (D.tk b) (D.head b false) 0 t + nEnt o (D.tk b) (D.head b true) 0 t

/-- The key of a cut: the flowers' positions, their lobe-start differences, and the difference of
their departure counts. -/
noncomputable def key (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) :
    Fin m × Fin m × ℤ × ℤ × ℤ :=
  (conf t (D.tk false), conf t (D.tk true),
    (nEnt o (D.tk false) (D.head false false) 0 t : ℤ) - nEnt o (D.tk false) (D.head false true) 0 t,
    (nEnt o (D.tk true) (D.head true false) 0 t : ℤ) - nEnt o (D.tk true) (D.head true true) 0 t,
    (D.deps o false t : ℤ) - D.deps o true t)

/-- The range of the keys. -/
noncomputable def keySet (δ : ℕ) : Finset (Fin m × Fin m × ℤ × ℤ × ℤ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.Icc (-(2 * δ + 5 : ℤ)) (2 * δ + 5) ×ˢ
    Finset.Icc (-(2 * δ + 5 : ℤ)) (2 * δ + 5) ×ˢ Finset.Icc (-(4 * δ + 10 : ℤ)) (4 * δ + 10)

lemma card_keySet (δ : ℕ) :
    (keySet (m := m) δ).card = m * m * (4 * δ + 11) * (4 * δ + 11) * (8 * δ + 21) := by
  simp only [keySet, Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have e1 : ((2 * δ + 5 : ℤ) + 1 - -(2 * δ + 5 : ℤ)).toNat = 4 * δ + 11 := by omega
  have e2 : ((4 * δ + 10 : ℤ) + 1 - -(4 * δ + 10 : ℤ)).toNat = 8 * δ + 21 := by omega
  rw [e1, e2]
  ring

lemma Core.key_mem (hc : D.Core conf o L C nxtC δ) {t : ℕ} (ht : t ≤ L) :
    D.key conf o t ∈ keySet (m := m) δ := by
  have b1 := Core.heads_bal D hc false false (Nat.zero_le t) ht
  have b2 := Core.heads_bal D hc false true (Nat.zero_le t) ht
  have b3 := Core.heads_bal D hc true false (Nat.zero_le t) ht
  have b4 := Core.heads_bal D hc true true (Nat.zero_le t) ht
  have c1 := Core.heads_close D hc false false (Nat.zero_le t) ht
  have c2 := Core.heads_close D hc false true (Nat.zero_le t) ht
  have c3 := Core.heads_close D hc true false (Nat.zero_le t) ht
  have c4 := Core.heads_close D hc true true (Nat.zero_le t) ht
  simp only [Bool.not_false, Bool.not_true] at b1 b2 b3 b4 c1 c2 c3 c4
  simp only [key, keySet, deps, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by push_cast; omega, by push_cast; omega⟩

/-- **The two-lobe minimal core is polynomial.**  A cheapest run of the core has at most
`m · (8δ + 3N + 26)` moves, `N = m² (4δ + 11)² (8δ + 21)`. -/
theorem Core.poly (hc : D.Core conf o L C nxtC δ)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')) :
    nMoves o L ≤
      m * (8 * δ + 3 * (m * m * (4 * δ + 11) * (4 * δ + 11) * (8 * δ + 21)) + 26) := by
  classical
  have hown' := Core.own' D hc
  set N := m * m * (4 * δ + 11) * (4 * δ + 11) * (8 * δ + 21) with hN
  -- hub entries are bounded by departures
  have hhubX : ∀ T, T ≤ L → nEnt o (D.tk false) (D.hub false) 0 T ≤ D.deps o false T + 1 :=
    fun T hT => D.hub_le_heads hc.short.1 (Nat.zero_le T) hT false
  have hhubY : ∀ T, T ≤ L → nEnt o (D.tk true) (D.hub true) 0 T ≤ D.deps o false T + 2 := by
    intro T hT
    have := D.hub_alternation hc.short true 0 T hT
    simp only [Bool.not_true] at this
    have := hhubX T hT
    omega
  have hnm0 : nMoves o 0 = 0 := by simp [nMoves]
  -- few departures: the whole run is short
  by_cases hfew : D.deps o false L ≤ N
  · have := Core.hub_bound D hc (N + 2) (Nat.zero_le L) le_rfl (fun b => by
      cases b
      · have := hhubX L le_rfl; omega
      · have := hhubY L le_rfl; omega)
    have : m * (2 * δ + (N + 2) + 4) ≤ m * (8 * δ + 3 * N + 26) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  push Not at hfew
  -- `T`: the first time with `N + 1` departures of `X`
  have hP : ∃ T, N + 1 ≤ D.deps o false T := ⟨L, hfew⟩
  set T := Nat.find hP with hTdef
  have hTspec : N + 1 ≤ D.deps o false T := Nat.find_spec hP
  have hTL : T ≤ L := Nat.find_min' hP hfew
  have hdstep : ∀ t, D.deps o false (t + 1) ≤ D.deps o false t + 1 := by
    intro t
    unfold deps
    rw [nEnt_succ o _ _ (Nat.zero_le t), nEnt_succ o _ _ (Nat.zero_le t)]
    by_cases h1 : o t = some (D.tk false, D.head false false)
    · have h2 : ¬ o t = some (D.tk false, D.head false true) := by
        rw [h1]; intro e
        exact D.head_tf false (Prod.ext_iff.1 (Option.some_inj.1 e)).2.symm
      simp [h1, Ne.symm (D.head_tf false)]
      omega
    · split_ifs <;> omega
  have hT0 : 0 < T := by
    by_contra h0
    have : T = 0 := by omega
    rw [this] at hTspec
    simp [deps, nEnt, entSet] at hTspec
  have hTeq : D.deps o false T = N + 1 := by
    have hlt : D.deps o false (T - 1) < N + 1 := by
      have := Nat.find_min hP (show T - 1 < T by omega)
      omega
    have := hdstep (T - 1)
    rw [show T - 1 + 1 = T by omega] at this
    omega
  -- the prefix up to `T` is short
  have hpre : nMoves o T ≤ m * (2 * δ + N + 7) := by
    have := Core.hub_bound D hc (N + 3) (Nat.zero_le T) hTL (fun b => by
      cases b
      · have := hhubX T hTL; omega
      · have := hhubY T hTL; omega)
    have e : m * (2 * δ + (N + 3) + 4) = m * (2 * δ + N + 7) := by ring
    omega
  -- the departures of `X` before `T`
  set S := entSet o (D.tk false) (D.head false false) 0 T ∪
    entSet o (D.tk false) (D.head false true) 0 T with hS
  have hScard : S.card = N + 1 := by
    rw [hS, Finset.card_union_of_disjoint]
    · exact hTeq
    · rw [Finset.disjoint_left]
      intro τ h1 h2
      simp only [entSet, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      exact D.head_tf false (Prod.ext_iff.1 (Option.some_inj.1 h2.2)).2.symm
  have hSmem : ∀ τ ∈ S, τ < T ∧ ∃ a, o τ = some (D.tk false, D.head false a) := by
    intro τ hτ
    rcases Finset.mem_union.1 hτ with h | h <;>
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at h
    · exact ⟨h.1.2, false, h.2⟩
    · exact ⟨h.1.2, true, h.2⟩
  -- two departures with the same key
  obtain ⟨τa, hτa, τb, hτb, hne, hkey⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := keySet (m := m) δ) (f := fun τ => D.key conf o (τ + 1))
    (by rw [hScard, card_keySet]; omega)
    (fun τ hτ => Core.key_mem D hc (by have := (hSmem τ hτ).1; omega))
  -- order them
  obtain ⟨τ₁, τ₂, h12, hτ₁, hτ₂, hk⟩ : ∃ τ₁ τ₂, τ₁ < τ₂ ∧ τ₁ ∈ S ∧ τ₂ ∈ S ∧
      D.key conf o (τ₁ + 1) = D.key conf o (τ₂ + 1) := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨τa, τb, h, hτa, hτb, hkey⟩
    · exact ⟨τb, τa, h, hτb, hτa, hkey.symm⟩
  obtain ⟨hτ₁T, a₁, ho₁⟩ := hSmem τ₁ hτ₁
  obtain ⟨hτ₂T, a₂, ho₂⟩ := hSmem τ₂ hτ₂
  set t₁ := τ₁ + 1 with ht₁
  set t₂ := τ₂ + 1 with ht₂
  have ht₂L : t₂ ≤ L := by omega
  -- unpack the key
  simp only [key, deps, Prod.mk.injEq] at hk
  obtain ⟨hX, hY, hdX, hdY, hdep⟩ := hk
  have sp : ∀ (b a : Bool), nEnt o (D.tk b) (D.head b a) 0 t₂ =
      nEnt o (D.tk b) (D.head b a) 0 t₁ + nEnt o (D.tk b) (D.head b a) t₁ t₂ :=
    fun b a => nEnt_split o _ _ (Nat.zero_le _) (by omega)
  have sXF := sp false false
  have sXT := sp false true
  have sYF := sp true false
  have sYT := sp true true
  set r := nEnt o (D.tk false) (D.head false false) t₁ t₂ with hrdef
  have hrX : ∀ a, nEnt o (D.tk false) (D.head false a) t₁ t₂ = r := by
    intro a; cases a
    · rfl
    · omega
  have hrY : ∀ a, nEnt o (D.tk true) (D.head true a) t₁ t₂ = r := by
    intro a; cases a <;> push_cast at hdX hdY hdep <;> omega
  -- `r ≥ 1`: the departure at `τ₂`
  have hr1 : 1 ≤ r := by
    have hmem : τ₂ ∈ entSet o (D.tk false) (D.head false a₂) t₁ t₂ := by
      simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, ho₂⟩
    have := Finset.card_pos.2 ⟨τ₂, hmem⟩
    have := hrX a₂
    unfold nEnt at this
    omega
  have hrN : r ≤ N + 1 := by
    have m1 := nEnt_mono o (D.tk false) (D.head false false) (a := 0) (show t₂ ≤ T by omega)
    have m2 := nEnt_mono o (D.tk false) (D.head false true) (a := 0) (show t₂ ≤ T by omega)
    have m3 := hTeq
    unfold deps at m3
    omega
  -- both flowers are off their hubs at the cuts
  have hoffX : ∀ τ a, τ < L → o τ = some (D.tk false, D.head false a) →
      conf (τ + 1) (D.tk false) ≠ D.hub false ∧ conf (τ + 1) (D.tk true) ≠ D.hub true := by
    intro τ a hτ ho
    have hm := hc.short.1 τ hτ
    rw [ho] at hm
    have hX0 := D.dep_from hc.short.1 hown' hτ ho
    refine ⟨by rw [hm.2, Function.update_self]; exact D.head_ne_hub false a false, ?_⟩
    rw [hm.2, Function.update_of_ne D.tk_ne.symm]
    intro hY0
    exact hval τ (D.tk false) (D.tk true) D.tk_ne (by rw [hX0, hY0, D.twin_hub']; rfl)
  obtain ⟨hX1, hY1⟩ := hoffX τ₁ a₁ (by omega) ho₁
  obtain ⟨hX2, hY2⟩ := hoffX τ₂ a₂ (by omega) ho₂
  have hsame : ∀ b, conf t₁ (D.tk b) = conf t₂ (D.tk b) := by
    intro b; cases b
    · exact hX
    · exact hY
  have hoff1 : ∀ b, conf t₁ (D.tk b) ≠ D.hub b := by intro b; cases b <;> assumption
  have hoff2 : ∀ b, conf t₂ (D.tk b) ≠ D.hub b := by intro b; cases b <;> assumption
  have hrb : ∀ b a, nEnt o (D.tk b) (D.head b a) t₁ t₂ = r := by
    intro b; cases b
    · exact hrX
    · exact hrY
  -- a cycle token that returns fewer than `r` times bounds the rest of the run
  by_cases hshort : ∃ z, (∀ b, z ≠ D.tk b) ∧ nEnt o z (conf t₁ z) t₁ L < r
  · obtain ⟨z, -, hz⟩ := hshort
    have := Core.one_bound D hc (T := t₁) (B := L) (by omega) le_rfl (s := conf t₁ z) (K := r)
      (by rw [hc.own t₁ z]; omega)
    have h1 := nMoves_mono o (show t₁ ≤ T by omega)
    have h2 : m * (6 * δ + 2 * r + 17) ≤ m * (6 * δ + 2 * N + 19) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : m * (2 * δ + N + 7) + m * (6 * δ + 2 * N + 19) = m * (8 * δ + 3 * N + 26) := by
      ring
    omega
  push Not at hshort
  -- otherwise round deletion applies
  exfalso
  have hRex : ∀ z, ∃ Rz, Rz ≤ L ∧ conf Rz z = conf t₁ z ∧ r ≤ nEnt o z (conf t₁ z) t₁ Rz ∧
      (∀ t, t₁ ≤ t → t < Rz → r ≤ nEnt o z (conf t₁ z) t₁ t → conf t z = conf t₁ z) ∧
      (∀ s t, Rz ≤ t → t < L → o t = some (z, s) → r ≤ nEnt o z s t₁ Rz) := by
    intro z
    by_cases hz : ∃ b, z = D.tk b
    · obtain ⟨b, rfl⟩ := hz
      have hcov := Core.flower_cover D hc (by omega) ht₂L b (hsame b) (hoff1 b) (hoff2 b) (hrb b)
      refine ⟨t₂, ht₂L, (hsame b).symm, hcov.2 _ (hc.own t₁ _),
        Core.flower_stay D hc (by omega) ht₂L b (hsame b) (hoff1 b) (hoff2 b) (hrb b),
        fun s t _ htL hot => ?_⟩
      have hm := hc.short.1 t htL
      rw [hot] at hm
      exact hcov.2 s hm.1.2.1
    · push Not at hz
      have hzC := hc.inC z (fun b e => hz b e)
      obtain ⟨Rz, -, hRzL, hRzr, hRzc, hRzmin⟩ := exists_rth_entry hc.short.1 (z := z)
        (p := conf t₁ z) (a := t₁) hr1 le_rfl (hshort z (fun b e => hz b e))
      refine ⟨Rz, hRzL, hRzc, hRzr, fun t _ ht hn => absurd hn (by have := hRzmin t ht; omega),
        fun s t _ htL hot => ?_⟩
      have hm := hc.short.1 t htL
      rw [hot] at hm
      by_cases hs : s = conf t₁ z
      · rw [hs]; exact hRzr
      · exact cyc_cover hc.short.1 hc.own (hc.S z hzC) hm.1.2.1 r t₁ Rz hRzL hs hRzr
  choose R hRL hRc hRret hRstay hRcov using hRex
  obtain ⟨τ, hτ⟩ := Finset.card_pos.1 (lt_of_lt_of_le hr1 (hRret (D.tk false)))
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hτ
  exact round_delete D.symm hc.short hc.own R (fun z => ⟨hRL z, hRc z⟩) hRstay hRcov hτ.1.1
    hτ.1.2 hτ.2

end Core

end FlowerFold

end MX
