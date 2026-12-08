import StripsOneOne.MarkedGraph
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Marked graphs: circuits, count dominance and realizable count vectors

We continue the theory of marked graphs from `StripsOneOne.MarkedGraph` (the net `Net τ π`, the
enabling relation `Enabled`, the firing rule `fire` and firing sequences `Fires M σ M'`).

* A *circuit* of length `n + 1` is a map `c : Fin (n + 1) → π` with
  `outT (c i) = inT (c (i + 1))` (indices modulo `n + 1`); places may repeat.  Its token count is
  `tok M c = ∑ i, M (c i)`.
* `tok_fire`, `tok_fires`: firing preserves the token count of every circuit.
* `count_eq_zero_of_tok_eq_zero`: a token-free circuit never fires any of its transitions.
* `state_eq`: the state equation `M p + #σ(out p) = M₀ p + #σ(in p)`.
* `count_dominance`, `count_dominance_take`, `count_le_of_tokenFree`: along a path of places
  `q 0, …, q n`, the last transition fires at most `∑ M₀ (q i)` times more than the first one, in
  every prefix of a firing sequence (*count dominance*).
* `realizable` (**main theorem**): a count vector `x : τ → ℕ` is the Parikh vector of a firing
  sequence from `M₀` as soon as (a) the marking `M₀ + x ∘ inT − x ∘ outT` is nonnegative and
  (b) every circuit all of whose transitions occur in `x` carries a token at `M₀`.
  `realizable_iff`: both conditions are also necessary.
-/

namespace MarkedGraph

namespace Net

variable {τ π : Type*} [DecidableEq τ] (G : Net τ π)

/-! ### Circuits and their token counts -/

/-- A *circuit* of length `n + 1`: places `c 0, …, c n` such that the output transition of each
place is the input transition of the next one, indices taken modulo `n + 1` (addition in
`Fin (n + 1)` wraps around).  Places may repeat.  The *transitions* of the circuit are the
`outT (c i)`. -/
def IsCircuit {n : ℕ} (c : Fin (n + 1) → π) : Prop := ∀ i, G.outT (c i) = G.inT (c (i + 1))

/-- The number of tokens on a circuit (places counted with multiplicity). -/
def tok (M : π → ℕ) {n : ℕ} (c : Fin (n + 1) → π) : ℕ := ∑ i, M (c i)

/-- Firing an enabled transition, place by place. -/
lemma fire_add {M : π → ℕ} {t : τ} (hen : G.Enabled M t) (p : π) :
    G.fire M t p + (if G.outT p = t then 1 else 0) = M p + (if G.inT p = t then 1 else 0) := by
  simp only [fire]
  by_cases ho : G.outT p = t
  · have := hen p ho
    split_ifs <;> omega
  · split_ifs <;> omega

/-- **Circuits are invariant.**  Firing an enabled transition preserves the token count of every
circuit: on a circuit, a transition is the output of as many places as it is the input of. -/
theorem tok_fire {n : ℕ} {c : Fin (n + 1) → π} (hc : G.IsCircuit c) {M : π → ℕ} {t : τ}
    (hen : G.Enabled M t) : tok (G.fire M t) c = tok M c := by
  have hshift : ∑ i, (if G.outT (c i) = t then 1 else 0) =
      ∑ i, (if G.inT (c i) = t then 1 else 0) := by
    simp only [show ∀ i, G.outT (c i) = G.inT (c (i + 1)) from hc]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1)))
      (fun j => if G.inT (c j) = t then 1 else 0)
  have key : ∑ i, (G.fire M t (c i) + (if G.outT (c i) = t then 1 else 0)) =
      ∑ i, (M (c i) + (if G.inT (c i) = t then 1 else 0)) :=
    Finset.sum_congr rfl (fun i _ => G.fire_add hen (c i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hshift] at key
  unfold tok
  omega

/-- The token count of a circuit is invariant along a whole firing sequence. -/
theorem tok_fires {n : ℕ} {c : Fin (n + 1) → π} (hc : G.IsCircuit c) {M M' : π → ℕ}
    {σ : List τ} (h : G.Fires M σ M') : tok M' c = tok M c := by
  induction h with
  | nil M => rfl
  | cons hen _ ih => rw [ih, G.tok_fire hc hen]

/-- **Token-free circuits are dead.**  If a circuit carries no token, none of its transitions
ever fires. -/
theorem count_eq_zero_of_tok_eq_zero {n : ℕ} {c : Fin (n + 1) → π} (hc : G.IsCircuit c)
    {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M') (h0 : tok M c = 0) (i : Fin (n + 1)) :
    σ.count (G.outT (c i)) = 0 := by
  induction h with
  | nil M => simp
  | @cons M t σ M' hen _ ih =>
    have hz : M (c i) = 0 := by
      unfold tok at h0
      exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ _)
    have ht : t ≠ G.outT (c i) := by
      intro hti
      have := hen (c i) hti.symm
      omega
    rw [List.count_cons, ih (by rw [G.tok_fire hc hen]; exact h0)]
    simp [ht]

/-! ### The state equation and count dominance -/

/-- **State equation.**  For a firing sequence `σ` from `M₀` to `M`, every place `p` satisfies
`M p + #σ(out p) = M₀ p + #σ(in p)`. -/
theorem state_eq {M₀ M : π → ℕ} {σ : List τ} (h : G.Fires M₀ σ M) (p : π) :
    M p + σ.count (G.outT p) = M₀ p + σ.count (G.inT p) :=
  G.count_out_add h p

/-- Every prefix of a firing sequence is a firing sequence. -/
theorem fires_take {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M') (k : ℕ) :
    ∃ M'', G.Fires M (σ.take k) M'' := by
  induction h generalizing k with
  | nil M => exact ⟨M, by rw [List.take_nil]; exact .nil M⟩
  | @cons M t σ M' hen _ ih =>
    cases k with
    | zero => exact ⟨M, by rw [List.take_zero]; exact .nil M⟩
    | succ k =>
      obtain ⟨M'', h''⟩ := ih k
      exact ⟨M'', by rw [List.take_succ_cons]; exact .cons hen h''⟩

/-- **Count dominance.**  Along a path of places `q 0, …, q n` (`outT (q i) = inT (q (i + 1))`),
in a firing sequence from `M₀` the last transition `outT (q n)` fires at most as often as the
first transition `inT (q 0)` plus the number of tokens initially on the path. -/
theorem count_dominance {M₀ M : π → ℕ} {σ : List τ} (h : G.Fires M₀ σ M) (q : ℕ → π) (n : ℕ)
    (hq : ∀ i < n, G.outT (q i) = G.inT (q (i + 1))) :
    σ.count (G.outT (q n)) ≤ σ.count (G.inT (q 0)) + ∑ i ∈ Finset.range (n + 1), M₀ (q i) := by
  induction n with
  | zero =>
    have := G.count_out_add h (q 0)
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  | succ n ih =>
    have h1 := ih (fun i hi => hq i (by omega))
    have h2 := G.count_out_add h (q (n + 1))
    rw [← hq n (by omega)] at h2
    rw [Finset.sum_range_succ]
    omega

/-- **Count dominance at all times.**  The bound of `count_dominance` holds for every prefix
`σ.take k` of the firing sequence. -/
theorem count_dominance_take {M₀ M : π → ℕ} {σ : List τ} (h : G.Fires M₀ σ M) (q : ℕ → π)
    (n : ℕ) (hq : ∀ i < n, G.outT (q i) = G.inT (q (i + 1))) (k : ℕ) :
    (σ.take k).count (G.outT (q n)) ≤
      (σ.take k).count (G.inT (q 0)) + ∑ i ∈ Finset.range (n + 1), M₀ (q i) := by
  obtain ⟨M', h'⟩ := G.fires_take h k
  exact G.count_dominance h' q n hq

/-- **Token-free paths.**  Along a token-free path of places, at every time the last transition
has fired at most as often as the first one. -/
theorem count_le_of_tokenFree {M₀ M : π → ℕ} {σ : List τ} (h : G.Fires M₀ σ M) (q : ℕ → π)
    (n : ℕ) (hq : ∀ i < n, G.outT (q i) = G.inT (q (i + 1))) (h0 : ∀ i ≤ n, M₀ (q i) = 0)
    (k : ℕ) : (σ.take k).count (G.outT (q n)) ≤ (σ.take k).count (G.inT (q 0)) := by
  have := G.count_dominance_take h q n hq k
  rwa [Finset.sum_eq_zero (fun i hi => h0 i (by rw [Finset.mem_range] at hi; omega)),
    add_zero] at this

/-! ### Realizable count vectors -/

omit [DecidableEq τ] in
/-- If (a) and (b) hold and `x` is nonzero, some transition in the support of `x` is enabled.
Otherwise every transition of the support has a token-free input place whose input transition is
again in the support; iterating this choice and using pigeonhole gives a token-free circuit
inside the support. -/
theorem exists_enabled [Fintype τ] {M₀ : π → ℕ} {x : τ → ℕ}
    (ha : ∀ p, x (G.outT p) ≤ M₀ p + x (G.inT p))
    (hb : ∀ (n : ℕ) (c : Fin (n + 1) → π), G.IsCircuit c → (∀ i, 1 ≤ x (G.outT (c i))) →
      1 ≤ tok M₀ c)
    {t₀ : τ} (ht₀ : 1 ≤ x t₀) : ∃ t, 1 ≤ x t ∧ G.Enabled M₀ t := by
  by_contra hcon
  push Not at hcon
  have hpick : ∀ s : {t // 1 ≤ x t}, ∃ p, G.outT p = s.1 ∧ M₀ p = 0 := by
    intro s
    have := hcon s.1 s.2
    unfold Enabled at this
    push Not at this
    obtain ⟨p, hp, hp0⟩ := this
    exact ⟨p, hp, by omega⟩
  choose pick hpo hpz using hpick
  have hpin : ∀ s, 1 ≤ x (G.inT (pick s)) := by
    intro s
    have := ha (pick s)
    rw [hpo s, hpz s] at this
    have := s.2
    omega
  obtain ⟨f, hf⟩ : ∃ f : {t // 1 ≤ x t} → {t // 1 ≤ x t}, ∀ s, (f s).1 = G.inT (pick s) :=
    ⟨fun s => ⟨G.inT (pick s), hpin s⟩, fun _ => rfl⟩
  -- pigeonhole: some point of the support is periodic under `f`
  obtain ⟨a, b, hab, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] ⟨t₀, ht₀⟩)
  have heq' : f^[a] ⟨t₀, ht₀⟩ = f^[b] ⟨t₀, ht₀⟩ := heq
  obtain ⟨u, m, hm, hper⟩ : ∃ u, ∃ m, 0 < m ∧ Function.IsPeriodicPt f m u := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨f^[a] ⟨t₀, ht₀⟩, b - a, by omega, ?_⟩
      show f^[b - a] (f^[a] _) = f^[a] _
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact heq'.symm
    · refine ⟨f^[b] ⟨t₀, ht₀⟩, a - b, by omega, ?_⟩
      show f^[a - b] (f^[b] _) = f^[b] _
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact heq'
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  -- the chosen places along the period form a circuit, traversed backwards
  set cb : Fin (n + 1) → π := fun k => pick (f^[k.val] u) with hcb_def
  have hcb : ∀ k : Fin (n + 1), G.inT (cb k) = G.outT (cb (k + 1)) := by
    intro k
    simp only [hcb_def, hpo]
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hper.iterate_mod_apply,
      Function.iterate_succ_apply', hf]
  have hc : G.IsCircuit (fun k => cb (-k)) := by
    intro k
    have hk : -(k + 1) + 1 = -k := by abel
    show G.outT (cb (-k)) = G.inT (cb (-(k + 1)))
    rw [hcb (-(k + 1)), hk]
  have h1 := hb n (fun k => cb (-k)) hc (fun i => by
    simp only [hcb_def, hpo]
    exact (f^[(-i).val] u).2)
  have h2 : tok M₀ (fun k => cb (-k)) = 0 := by
    unfold tok
    exact Finset.sum_eq_zero (fun i _ => hpz _)
  omega

/-- **Realizability of count vectors in marked graphs.**  Let `x : τ → ℕ` be a count vector such
that (a) the marking `M₀ + x ∘ inT − x ∘ outT` is nonnegative, and (b) every circuit all of whose
transitions occur in `x` carries a token at `M₀`.  Then some firing sequence from `M₀` fires
every transition `t` exactly `x t` times. -/
theorem realizable [Fintype τ] (M₀ : π → ℕ) (x : τ → ℕ)
    (ha : ∀ p, x (G.outT p) ≤ M₀ p + x (G.inT p))
    (hb : ∀ (n : ℕ) (c : Fin (n + 1) → π), G.IsCircuit c → (∀ i, 1 ≤ x (G.outT (c i))) →
      1 ≤ tok M₀ c) :
    ∃ σ M, G.Fires M₀ σ M ∧ ∀ t, σ.count t = x t := by
  suffices H : ∀ s (M₀ : π → ℕ) (x : τ → ℕ), ∑ t, x t = s →
      (∀ p, x (G.outT p) ≤ M₀ p + x (G.inT p)) →
      (∀ (n : ℕ) (c : Fin (n + 1) → π), G.IsCircuit c → (∀ i, 1 ≤ x (G.outT (c i))) →
        1 ≤ tok M₀ c) →
      ∃ σ M, G.Fires M₀ σ M ∧ ∀ t, σ.count t = x t from H _ M₀ x rfl ha hb
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro M₀ x hs ha hb
  by_cases hx : ∀ t, x t = 0
  · exact ⟨[], M₀, .nil M₀, fun t => by simp [hx t]⟩
  push Not at hx
  obtain ⟨t₀, ht₀⟩ := hx
  obtain ⟨t, hxt, hen⟩ := G.exists_enabled ha hb (t₀ := t₀) (by omega)
  -- fire `t` and decrease `x t`
  set x₁ := Function.update x t (x t - 1) with hx₁_def
  have hx₁ : ∀ s, x₁ s + (if s = t then 1 else 0) = x s := by
    intro s
    by_cases hst : s = t
    · subst hst
      simp only [hx₁_def, Function.update_self, ite_true]
      omega
    · simp [hx₁_def, hst]
  have hsum : ∑ s, x₁ s + 1 = ∑ s, x s := by
    rw [← Finset.sum_congr rfl (fun s _ => hx₁ s), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have ha₁ : ∀ p, x₁ (G.outT p) ≤ G.fire M₀ t p + x₁ (G.inT p) := by
    intro p
    have h1 := hx₁ (G.outT p)
    have h2 := hx₁ (G.inT p)
    have h3 := ha p
    have h4 := hen p
    simp only [fire]
    by_cases ho : G.outT p = t
    · have := h4 ho
      split_ifs at h1 h2 ⊢ <;> omega
    · split_ifs at h1 h2 ⊢ <;> omega
  have hb₁ : ∀ (n : ℕ) (c : Fin (n + 1) → π), G.IsCircuit c → (∀ i, 1 ≤ x₁ (G.outT (c i))) →
      1 ≤ tok (G.fire M₀ t) c := by
    intro n c hc hcx
    rw [G.tok_fire hc hen]
    exact hb n c hc (fun i => by
      have := hcx i
      have := hx₁ (G.outT (c i))
      omega)
  obtain ⟨σ, M, hσ, hcnt⟩ := ih (∑ s, x₁ s) (by omega) (G.fire M₀ t) x₁ rfl ha₁ hb₁
  refine ⟨t :: σ, M, .cons hen hσ, fun s => ?_⟩
  rw [List.count_cons, hcnt s, ← hx₁ s]
  by_cases hst : s = t
  · simp [hst]
  · simp [hst, Ne.symm hst]

/-- **Characterisation of realizable count vectors.**  A count vector `x` is the Parikh vector of
a firing sequence from `M₀` if and only if (a) `M₀ + x ∘ inT − x ∘ outT ≥ 0` and (b) every
circuit whose transitions all occur in `x` carries a token at `M₀`. -/
theorem realizable_iff [Fintype τ] (M₀ : π → ℕ) (x : τ → ℕ) :
    (∃ σ M, G.Fires M₀ σ M ∧ ∀ t, σ.count t = x t) ↔
      (∀ p, x (G.outT p) ≤ M₀ p + x (G.inT p)) ∧
      (∀ (n : ℕ) (c : Fin (n + 1) → π), G.IsCircuit c → (∀ i, 1 ≤ x (G.outT (c i))) →
        1 ≤ tok M₀ c) := by
  constructor
  · rintro ⟨σ, M, h, hcnt⟩
    refine ⟨fun p => ?_, fun n c hc hcx => ?_⟩
    · have := G.state_eq h p
      rw [hcnt, hcnt] at this
      omega
    · by_contra h0
      have h0' : tok M₀ c = 0 := by omega
      have := G.count_eq_zero_of_tok_eq_zero hc h h0' 0
      rw [hcnt] at this
      have := hcx 0
      omega
  · rintro ⟨ha, hb⟩
    exact G.realizable M₀ x ha hb

end Net

end MarkedGraph
