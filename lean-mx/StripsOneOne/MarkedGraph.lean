import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Marked graphs: deleting one round, and the length bound

A *marked graph* is a Petri net in which every place has exactly one input and one output
transition.  This file proves the combinatorial core of Theorems E, I and K of the project notes:

* `fires_delFirst`: if every transition of a *closed* set `K` (every place touching `K` has both
  its transitions in `K`) occurs in a firing sequence, deleting the first occurrence of each
  transition of `K` gives a firing sequence to the same marking.
* `exists_not_mem_of_shortest`: hence in a shortest firing sequence some transition of every
  nonempty closed set never fires.
* `count_out_add`: the state equation per place.
-/

namespace MarkedGraph

/-- A marked graph: every place has one input and one output transition. -/
structure Net (τ π : Type*) where
  /-- The transition that puts a token into the place. -/
  inT : π → τ
  /-- The transition that takes a token from the place. -/
  outT : π → τ

namespace Net

variable {τ π : Type*} [DecidableEq τ] (G : Net τ π)

/-- A transition is enabled if each of its input places holds a token. -/
def Enabled (M : π → ℕ) (t : τ) : Prop := ∀ p, G.outT p = t → 1 ≤ M p

/-- Firing a transition. -/
def fire (M : π → ℕ) (t : τ) : π → ℕ :=
  fun p => M p - (if G.outT p = t then 1 else 0) + (if G.inT p = t then 1 else 0)

/-- `Fires M σ M'`: the sequence `σ` can be fired from `M` and leads to `M'`. -/
inductive Fires : (π → ℕ) → List τ → (π → ℕ) → Prop
  | nil (M) : Fires M [] M
  | cons {M t σ M'} : G.Enabled M t → Fires (G.fire M t) σ M' → Fires M (t :: σ) M'

/-- A set of transitions is closed if every place touching it has both transitions in it. -/
def Closed (K : Finset τ) : Prop := ∀ p, (G.inT p ∈ K ↔ G.outT p ∈ K)

/-- Delete the first occurrence of every transition of `K`. -/
def delFirst : Finset τ → List τ → List τ
  | _, [] => []
  | K, t :: σ => if t ∈ K then delFirst (K.erase t) σ else t :: delFirst K σ

lemma length_delFirst : ∀ (K : Finset τ) (σ : List τ), (∀ t ∈ K, t ∈ σ) →
    (delFirst K σ).length + K.card = σ.length
  | K, [], h => by
    have : K = ∅ := Finset.eq_empty_of_forall_notMem (fun t ht => by simpa using h t ht)
    simp [delFirst, this]
  | K, t :: σ, h => by
    by_cases ht : t ∈ K
    · simp only [delFirst, ht, ite_true, List.length_cons]
      have := length_delFirst (K.erase t) σ (fun t' ht' => by
        have hm := h t' (Finset.mem_of_mem_erase ht')
        rcases List.mem_cons.1 hm with rfl | hm
        · exact absurd rfl (Finset.ne_of_mem_erase ht')
        · exact hm)
      rw [Finset.card_erase_of_mem ht] at this
      have hpos : 0 < K.card := Finset.card_pos.2 ⟨t, ht⟩
      omega
    · simp only [delFirst, ht, ite_false, List.length_cons]
      have := length_delFirst K σ (fun t' ht' => by
        rcases List.mem_cons.1 (h t' ht') with rfl | hm
        · exact absurd ht' ht
        · exact hm)
      omega

/-- The invariant of `fires_delFirst`: `D` are the transitions whose first occurrence has already
been deleted, `K` those still to be deleted; the modified marking `N` differs from the original
marking `M` by the deleted firings. -/
theorem fires_delFirst_aux :
    ∀ (σ : List τ) (M M' : π → ℕ), G.Fires M σ M' →
    ∀ (K D : Finset τ) (N : π → ℕ), (∀ t ∈ K, t ∈ σ) → Disjoint D K → G.Closed (D ∪ K) →
      (∀ p, N p + (if G.inT p ∈ D then 1 else 0) = M p + (if G.outT p ∈ D then 1 else 0)) →
      (∀ p, G.inT p ∈ D → G.outT p ∉ D → 1 ≤ M p) →
      ∃ N', G.Fires N (delFirst K σ) N' ∧
        ∀ p, N' p + (if G.inT p ∈ D ∪ K then 1 else 0) = M' p + (if G.outT p ∈ D ∪ K then 1 else 0)
  | [], M, M', h, K, D, N, hK, _, _, hrel, _ => by
    cases h
    have : K = ∅ := Finset.eq_empty_of_forall_notMem (fun t ht => by simpa using hK t ht)
    subst this
    exact ⟨N, .nil N, by simpa using hrel⟩
  | t :: σ, M, M', h, K, D, N, hK, hdisj, hclosed, hrel, hpos => by
    cases h with
    | cons hen hrest =>
    by_cases htK : t ∈ K
    · -- first occurrence of `t`: delete it, move `t` from `K` to `D`
      have hK' : ∀ t' ∈ K.erase t, t' ∈ σ := by
        intro t' ht'
        rcases List.mem_cons.1 (hK t' (Finset.mem_of_mem_erase ht')) with rfl | hm
        · exact absurd rfl (Finset.ne_of_mem_erase ht')
        · exact hm
      have hDK : insert t D ∪ K.erase t = D ∪ K := by
        ext x; by_cases hx : x = t <;> simp [hx, htK]
      have htD : t ∉ D := fun h => Finset.disjoint_left.1 hdisj h htK
      obtain ⟨N', hN', hrel'⟩ := fires_delFirst_aux σ (G.fire M t) M' hrest (K.erase t) (insert t D) N
        hK' (by
          rw [Finset.disjoint_left]; intro x hx hx'
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.notMem_erase x K hx'
          · exact Finset.disjoint_left.1 hdisj hx (Finset.mem_of_mem_erase hx'))
        (by rw [hDK]; exact hclosed)
        (by
          intro p
          have h1 := hrel p
          have h2 := hen p
          simp only [fire, Finset.mem_insert]
          by_cases ho : G.outT p = t
          · have hm := h2 ho
            split_ifs at h1 ⊢ <;> simp_all <;> omega
          · split_ifs at h1 ⊢ <;> simp_all <;> omega)
        (by
          intro p hi ho
          simp only [Finset.mem_insert, not_or] at hi ho
          simp only [fire, ho.1, ite_false, Nat.sub_zero]
          rcases hi with hi | hi
          · simp [hi]
          · have := hpos p hi ho.2; omega)
      refine ⟨N', ?_, by rwa [hDK] at hrel'⟩
      simpa [delFirst, htK] using hN'
    · -- a kept occurrence: fire it in both markings
      have hK' : ∀ t' ∈ K, t' ∈ σ := by
        intro t' ht'
        rcases List.mem_cons.1 (hK t' ht') with rfl | hm
        · exact absurd ht' htK
        · exact hm
      have hen' : G.Enabled N t := by
        intro p hp
        have h1 := hrel p
        have h2 := hen p hp
        by_cases ho : G.outT p ∈ D
        · by_cases hi : G.inT p ∈ D
          · simp only [hi, ho, ite_true] at h1; omega
          · simp only [hi, ho, ite_true, ite_false] at h1; omega
        · have hi : G.inT p ∉ D := by
            intro hi
            have := (hclosed p).1 (Finset.mem_union_left _ hi)
            rcases Finset.mem_union.1 this with h' | h'
            · exact ho h'
            · exact htK (hp ▸ h')
          simp only [hi, ho, ite_false] at h1; omega
      obtain ⟨N', hN', hrel'⟩ := fires_delFirst_aux σ (G.fire M t) M' hrest K D (G.fire N t)
        hK' hdisj hclosed
        (by
          intro p
          have h1 := hrel p
          have h2 := hen p
          have h3 := hen' p
          simp only [fire]
          by_cases ho : G.outT p = t
          · have hm := h2 ho
            have hn := h3 ho
            split_ifs at h1 ⊢ <;> omega
          · split_ifs at h1 ⊢ <;> omega)
        (by
          intro p hi ho
          have h1 := hpos p hi ho
          have hot : G.outT p ≠ t := by
            intro h'
            have := (hclosed p).1 (Finset.mem_union_left _ hi)
            rcases Finset.mem_union.1 this with h'' | h''
            · exact ho h''
            · exact htK (h' ▸ h'')
          simp only [fire, hot, ite_false, Nat.sub_zero]; omega)
      exact ⟨N', by simpa [delFirst, htK] using Fires.cons hen' hN', hrel'⟩

/-- **Deleting one round.**  If every transition of a closed set `K` occurs in a firing sequence,
deleting the first occurrence of each of them gives a firing sequence to the same marking. -/
theorem fires_delFirst {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M') {K : Finset τ}
    (hK : ∀ t ∈ K, t ∈ σ) (hclosed : G.Closed K) : G.Fires M (delFirst K σ) M' := by
  obtain ⟨N', hN', hrel⟩ := fires_delFirst_aux G σ M M' h K ∅ M hK (by simp) (by simpa using hclosed)
    (by simp) (by simp)
  have : N' = M' := by
    funext p
    have h1 := hrel p
    have h2 := hclosed p
    simp only [Finset.empty_union] at h1
    by_cases hi : G.inT p ∈ K
    · simp [hi, h2.1 hi] at h1; omega
    · simp [hi, mt h2.2 hi] at h1; omega
  rwa [this] at hN'

/-- In a shortest firing sequence, some transition of every nonempty closed set never fires. -/
theorem exists_not_mem_of_shortest {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M')
    (hmin : ∀ σ', G.Fires M σ' M' → σ.length ≤ σ'.length) {K : Finset τ} (hne : K.Nonempty)
    (hclosed : G.Closed K) : ∃ t ∈ K, t ∉ σ := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have h1 := hmin _ (G.fires_delFirst h hcon hclosed)
  have h2 := length_delFirst K σ hcon
  have h3 := Finset.card_pos.2 hne
  omega

/-- The state equation of one place. -/
theorem count_out_add {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M') (p : π) :
    M' p + σ.count (G.outT p) = M p + σ.count (G.inT p) := by
  induction h with
  | nil M => simp
  | @cons M t σ M' hen _ ih =>
    have h2 := hen p
    simp only [fire] at ih
    simp only [List.count_cons, beq_iff_eq, @eq_comm _ t]
    by_cases ho : G.outT p = t
    · have hm := h2 ho
      split_ifs at ih ⊢ <;> omega
    · split_ifs at ih ⊢ <;> omega

/-! ### The length bound -/

/-- Two transitions are joined by a place. -/
def Joined (t t' : τ) : Prop := ∃ p, (G.inT p = t ∧ G.outT p = t') ∨ (G.inT p = t' ∧ G.outT p = t)

/-- The undirected graph of transitions joined by places. -/
def graph : SimpleGraph τ := SimpleGraph.fromRel G.Joined

open Classical in
/-- The connected component of a transition, as a finite set. -/
noncomputable def comp [Fintype τ] (t : τ) : Finset τ := Finset.univ.filter (G.graph.Reachable t)

lemma closed_comp [Fintype τ] (t : τ) : G.Closed (G.comp t) := by
  intro p
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases he : G.inT p = G.outT p
  · rw [he]
  · have hadj : G.graph.Adj (G.inT p) (G.outT p) := ⟨he, Or.inl ⟨p, Or.inl ⟨rfl, rfl⟩⟩⟩
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

/-- Along a walk, counts grow by at most one per edge if they do so across every place. -/
lemma count_le_walk {c : τ → ℕ} (hc : ∀ p, c (G.outT p) ≤ c (G.inT p) + 1 ∧
    c (G.inT p) ≤ c (G.outT p) + 1) :
    ∀ {u v : τ} (w : G.graph.Walk u v), c v ≤ c u + w.length
  | _, _, .nil => by simp
  | u, v, .cons hadj w => by
    have ih := count_le_walk hc w
    rw [SimpleGraph.Walk.length_cons]
    have hadj' := hadj
    simp only [graph, SimpleGraph.fromRel_adj] at hadj'
    obtain ⟨_, hj⟩ := hadj'
    rcases hj with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := (hc p).1; rw [h1, h2] at this; omega
    · have := (hc p).2; rw [h1, h2] at this; omega
    · have := (hc p).2; rw [h1, h2] at this; omega
    · have := (hc p).1; rw [h1, h2] at this; omega

/-- **Length bound for marked graphs.**  A shortest firing sequence between markings with at most
one token per place fires every transition fewer than `|T|` times, so it has fewer than `|T|²`
steps. -/
theorem length_le_of_shortest [Fintype τ] {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M')
    (hmin : ∀ σ', G.Fires M σ' M' → σ.length ≤ σ'.length)
    (hM : ∀ p, M p ≤ 1) (hM' : ∀ p, M' p ≤ 1) :
    ∀ t, σ.count t < Fintype.card τ := by
  classical
  intro t
  have hc : ∀ p, σ.count (G.outT p) ≤ σ.count (G.inT p) + 1 ∧
      σ.count (G.inT p) ≤ σ.count (G.outT p) + 1 := by
    intro p
    have := G.count_out_add h p
    have := hM p; have := hM' p
    constructor <;> omega
  obtain ⟨t₀, ht₀, ht₀σ⟩ := G.exists_not_mem_of_shortest h hmin ⟨t, by simp [comp]⟩ (G.closed_comp t)
  have hreach : G.graph.Reachable t₀ t := by
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at ht₀
    exact ht₀.symm
  obtain ⟨w⟩ := hreach
  have hpath := (w.toPath).2
  have hlen := hpath.length_lt
  have := G.count_le_walk (c := fun t => σ.count t) hc (w.toPath : G.graph.Walk t₀ t)
  rw [List.count_eq_zero_of_not_mem ht₀σ] at this
  omega

/-- The total length bound: `|σ| < |T|²` for a shortest firing sequence between safe markings. -/
theorem length_lt_sq [Fintype τ] {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M')
    (hmin : ∀ σ', G.Fires M σ' M' → σ.length ≤ σ'.length)
    (hM : ∀ p, M p ≤ 1) (hM' : ∀ p, M' p ≤ 1) (hne : Nonempty τ) :
    σ.length < Fintype.card τ * Fintype.card τ := by
  classical
  have hsum : ∀ σ : List τ, σ.length = ∑ t, σ.count t := by
    intro σ
    induction σ with
    | nil => simp
    | cons a σ ih =>
      simp only [List.length_cons, List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ← ih,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum σ]
  calc ∑ t, σ.count t < ∑ _t : τ, Fintype.card τ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (fun t _ => G.length_le_of_shortest h hmin hM hM' t)
    _ = Fintype.card τ * Fintype.card τ := by simp

/-- **Length bound, round form.**  Only the "no deletable round" property of `σ` is needed: if no
nonempty closed set of transitions fires completely in `σ` (for instance because deleting a round
would shorten some other kind of run), and every place starts and ends with at most one token,
then every transition fires fewer than `|T|` times. -/
theorem count_lt_of_no_round [Fintype τ] {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M')
    (hround : ∀ K : Finset τ, K.Nonempty → G.Closed K → ∃ t ∈ K, t ∉ σ)
    (hM : ∀ p, M p ≤ 1) (hM' : ∀ p, M' p ≤ 1) :
    ∀ t, σ.count t < Fintype.card τ := by
  classical
  intro t
  have hc : ∀ p, σ.count (G.outT p) ≤ σ.count (G.inT p) + 1 ∧
      σ.count (G.inT p) ≤ σ.count (G.outT p) + 1 := by
    intro p
    have := G.count_out_add h p
    have := hM p; have := hM' p
    constructor <;> omega
  obtain ⟨t₀, ht₀, ht₀σ⟩ := hround _ ⟨t, by simp [comp]⟩ (G.closed_comp t)
  have hreach : G.graph.Reachable t₀ t := by
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at ht₀
    exact ht₀.symm
  obtain ⟨w⟩ := hreach
  have hlen := (w.toPath).2.length_lt
  have := G.count_le_walk (c := fun t => σ.count t) hc (w.toPath : G.graph.Walk t₀ t)
  rw [List.count_eq_zero_of_not_mem ht₀σ] at this
  omega

lemma mem_of_mem_delFirst : ∀ (K : Finset τ) (σ : List τ) (t : τ), t ∈ delFirst K σ → t ∈ σ
  | _, [], _, h => by simp [delFirst] at h
  | K, a :: σ, t, h => by
    unfold delFirst at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_delFirst _ σ t h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_delFirst _ σ t h)

lemma length_eq_sum_count [Fintype τ] (σ : List τ) : σ.length = ∑ t, σ.count t := by
  induction σ with
  | nil => simp
  | cons a σ ih =>
    simp only [List.length_cons, List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ← ih,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Appending one firing. -/
theorem Fires.snoc {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M') {t : τ} (hen : G.Enabled M' t) :
    G.Fires M (σ ++ [t]) (G.fire M' t) := by
  induction h with
  | nil M => exact .cons hen (.nil _)
  | cons h1 _ ih => exact .cons h1 (ih hen)

/-! ### Place invariants and lifting -/

/-- A *place invariant*: a finite set of places such that every transition takes as many tokens
from it as it puts into it.  The token count of the set is then constant. -/
theorem sum_invariant {M M' : π → ℕ} {σ : List τ} (h : G.Fires M σ M') (S : Finset π)
    (hS : ∀ t, (S.filter (fun p => G.outT p = t)).card = (S.filter (fun p => G.inT p = t)).card) :
    ∑ p ∈ S, M' p = ∑ p ∈ S, M p := by
  induction h with
  | nil M => rfl
  | @cons M t σ M' hen _ ih =>
    rw [ih]
    -- firing `t` removes `#out` tokens and adds `#in` tokens
    have key : ∑ p ∈ S, (G.fire M t p + (if G.outT p = t then 1 else 0)) =
        ∑ p ∈ S, (M p + (if G.inT p = t then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [fire]
      by_cases ho : G.outT p = t
      · have := hen p ho
        split_ifs <;> omega
      · split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter,
      ← Finset.card_filter] at key
    have := hS t
    omega

/-- **Lifting.**  If every enabled firing from a marking satisfying `Inv` keeps `Inv` and is
mirrored by a relation `R` on images `cfg M`, then a firing sequence gives an `R`-chain of images
(indexed by time). -/
theorem lift {β : Type*} (Inv : (π → ℕ) → Prop) (cfg : (π → ℕ) → β) (R : β → β → Prop)
    (allowed : τ → Prop)
    (hstep : ∀ M t, Inv M → G.Enabled M t → allowed t → Inv (G.fire M t) ∧ R (cfg M) (cfg (G.fire M t))) :
    ∀ {M M' : π → ℕ} {σ : List τ}, G.Fires M σ M' → Inv M → (∀ t ∈ σ, allowed t) →
      ∃ D : ℕ → β, D 0 = cfg M ∧ D σ.length = cfg M' ∧ ∀ k < σ.length, R (D k) (D (k + 1)) := by
  intro M M' σ h
  induction h with
  | nil M => intro _ _; exact ⟨fun _ => cfg M, rfl, rfl, fun k hk => by simp at hk⟩
  | @cons M t σ M' hen _ ih =>
    intro hinv hall
    obtain ⟨hinv', hR⟩ := hstep M t hinv hen (hall t (by simp))
    obtain ⟨D, hD0, hDl, hDR⟩ := ih hinv' (fun t' ht' => hall t' (by simp [ht']))
    refine ⟨fun k => if k = 0 then cfg M else D (k - 1), by simp, by simp [hDl], ?_⟩
    intro k hk
    cases k with
    | zero => simpa [hD0] using hR
    | succ k =>
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact hDR k (by simpa using hk)

end Net

end MarkedGraph
