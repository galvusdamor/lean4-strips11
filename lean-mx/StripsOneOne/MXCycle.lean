import StripsOneOne.MXDom
import StripsOneOne.MXTop
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Theorem E: cycle tokens make few revolutions (HANDOFF.md §19, §32; PLAN WP1)

A *cycle token* follows a successor function, and every state of it lies on every return to any
other of its states (`Inst.CycleTok`).

* **Pure anchor lemma** (`anchor_cycles`): in a cheapest run, let `S` be a nonempty set of cycle
  tokens such that the twins of their states at time `T₀` are owned by tokens of `S`.  Then some
  token of `S` never re-enters its time-`T₀` state.  This is `anchor_of_closed` with `X` one token
  of `S`, whose visible states are all its states (a cycle token passes them all before it returns).
* `cycle_set_bound`: with the Lipschitz step (`nEnt_le_of_within`), every token of `S` at distance
  `≤ D` from every other enters each of its states at most `2D + 1` times after `T₀`.
* The twin graph (`twinGraph`) and its components (`comp`): a component is twin-closed
  (`comp_closed`), and any two of its tokens are joined inside it by at most `k − 1` twin
  adjacencies (`comp_within`).
* **Theorem E** (`theoremE`): if every token is a cycle token, a cheapest run from a conflict-free
  configuration has at most `m · (2k − 1)` moves.
* **`dom_bound_cycles`**: `dom_bound` in which the top map only has to decrease outside a set `Top`
  of tokens whose components consist of cycle tokens.  So closed cycle components are tops for
  free; the remaining cores are the cycles of the top map through branching tokens.
-/

namespace MX

variable {k m : ℕ}

/-- `z` is a cycle token: it follows `nxt`, and each of its states lies on every return to any
other of its states. -/
def Inst.CycleTok (I : Inst k m) (z : Fin k) (nxt : Fin m → Fin m) : Prop :=
  I.Follows z nxt ∧ ∀ s s', I.owner s = z → I.owner s' = z → s ≠ s' → OnEveryReturn nxt s' s

/-- The states of a token. -/
def ownStates (I : Inst k m) (z : Fin k) : Set (Fin m) := {s | I.owner s = z}

/-- A set of tokens is twin-closed: the twin of a state of a token of `S` is owned in `S`. -/
def TwinClosed (I : Inst k m) (S : Finset (Fin k)) : Prop :=
  ∀ s s', I.owner s ∈ S → I.twin s = some s' → I.owner s' ∈ S

/-- Freezing the configuration after time `L` keeps a cheapest run cheapest. -/
lemma isShortest_trunc {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) : IsShortest I (fun t => conf (min t L)) o L := by
  refine ⟨fun t ht => ?_, fun N hN => ?_⟩
  · have e1 : min t L = t := min_eq_left (by omega)
    have e2 : min (t + 1) L = t + 1 := min_eq_left (by omega)
    have := h.1 t ht
    simp only [e1, e2]
    exact this
  · simp only [Nat.zero_min, min_self] at hN
    exact h.2 N hN

/-! ### The anchor -/

/-- **Pure anchor lemma.**  In a cheapest run, a nonempty set `S` of cycle tokens whose time-`T₀`
states have their twins owned in `S` contains a token that never re-enters its time-`T₀` state. -/
theorem anchor_cycles {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (S : Finset (Fin k)) (hSne : S.Nonempty) (nxt : Fin k → Fin m → Fin m)
    (hS : ∀ z ∈ S, I.CycleTok z (nxt z)) {T₀ : ℕ}
    (hclosed : ∀ z ∈ S, ∀ s', I.twin (conf T₀ z) = some s' → I.owner s' ∈ S) :
    ∃ a ∈ S, ∀ t, T₀ ≤ t → t < L → o t ≠ some (a, conf T₀ a) := by
  classical
  obtain ⟨x, hx⟩ := hSne
  by_cases hex : ∃ t, T₀ ≤ t ∧ t < L ∧ o t = some (x, conf T₀ x)
  · set t₂ := Nat.find hex
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    have hfirst : ∀ t, T₀ ≤ t → t < t₂ → o t ≠ some (x, conf T₀ x) :=
      fun t ht htlt hot => Nat.find_min hex htlt ⟨ht, by omega, hot⟩
    set Pv : Set (Fin m) := {v | ∃ t, T₀ ≤ t ∧ t < t₂ ∧ o t = some (x, v)}
    obtain ⟨a, haB, hanc⟩ := anchor_of_closed hI h hown hval (X := x) (p := conf T₀ x) rfl h1 h2
      h3 hfirst (S.erase x) (Finset.notMem_erase x S) nxt (ownStates I)
      (fun z hz => (hS z (Finset.mem_of_mem_erase hz)).1) (fun z _ t => hown t z)
      (fun z hz s hs s' hs' hne => (hS z (Finset.mem_of_mem_erase hz)).2 s s' hs hs' hne) Pv
      (fun v hv => hv)
      (fun s' hs' => Finset.mem_erase.2 ⟨by
          have := hnoself _ _ hs'; rw [hown] at this; exact this,
        hclosed x hx s' hs'⟩)
      (by
        intro z hz s' hs'
        have hzx : z ≠ x := Finset.ne_of_mem_erase hz
        by_cases ho : I.owner s' = x
        · right
          refine ⟨ho, ?_⟩
          have hne : s' ≠ conf T₀ x := by
            intro he; apply hval T₀ z x hzx; rw [← he]; exact hs'
          exact cycle_from h.1 (hS x hx).1 (hown · x) hne
            ((hS x hx).2 s' (conf T₀ x) ho (hown T₀ x) hne) h1 h2 rfl h3
        · left
          exact Finset.mem_erase.2 ⟨ho, hclosed z (Finset.mem_of_mem_erase hz) s' hs'⟩)
    exact ⟨a, Finset.mem_of_mem_erase haB, hanc⟩
  · exact ⟨x, hx, fun t h1 h2 hot => hex ⟨t, h1, h2, hot⟩⟩

/-- **Anchor plus Lipschitz.**  In the setting of `anchor_cycles`, if any two tokens of `S` are
joined inside `S` by at most `D` twin adjacencies, every token of `S` enters each of its states at
most `2D + 1` times after `T₀`. -/
theorem cycle_set_bound {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (S : Finset (Fin k)) (nxt : Fin k → Fin m → Fin m)
    (hS : ∀ z ∈ S, I.CycleTok z (nxt z)) {T₀ : ℕ}
    (hclosed : ∀ z ∈ S, ∀ s', I.twin (conf T₀ z) = some s' → I.owner s' ∈ S) {D : ℕ}
    (hconn : ∀ a ∈ S, ∀ z ∈ S, ∃ d ≤ D, Within I (ownStates I) S a z d) :
    ∀ z ∈ S, ∀ s, I.owner s = z → nEnt o z s T₀ L ≤ 2 * D + 1 := by
  intro z hz s hs
  obtain ⟨a, haS, hanc⟩ := anchor_cycles hI hnoself h hown hval S ⟨z, hz⟩ nxt hS hclosed
  obtain ⟨d, hdD, hw⟩ := hconn a haS z hz
  have := nEnt_le_of_within hI h hown (B := S) (nxt := nxt) (St := ownStates I)
    (fun z hz => (hS z hz).1) (fun z _ t => hown t z)
    (fun z hz s hs s' hs' hne => (hS z hz).2 s s' hs hs' hne) haS hanc z d hw s hs
  omega

/-- The same bound for a twin-closed set, from a conflict-free start, over the whole run. -/
theorem cycle_closed_bound {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (h0 : ∀ j, I.owner (conf 0 j) = j) (hv : Valid I (conf 0))
    (S : Finset (Fin k)) (nxt : Fin k → Fin m → Fin m)
    (hS : ∀ z ∈ S, I.CycleTok z (nxt z)) (hcl : TwinClosed I S) {D : ℕ}
    (hconn : ∀ a ∈ S, ∀ z ∈ S, ∃ d ≤ D, Within I (ownStates I) S a z d) :
    ∀ z ∈ S, ∀ s, I.owner s = z → nEnt o z s 0 L ≤ 2 * D + 1 := by
  have ht := isShortest_trunc h
  have hown : ∀ t z, I.owner (conf (min t L) z) = z :=
    fun t z => owner_conf h.1 h0 (min t L) (min_le_right _ _) z
  have hval : ∀ t z z', z ≠ z' → I.twin (conf (min t L) z) ≠ some (conf (min t L) z') :=
    fun t z z' hzz => valid_run hI h.1 hv (min t L) (min_le_right _ _) z z' hzz
  exact cycle_set_bound hI hnoself ht hown hval S nxt hS (T₀ := 0)
    (fun z hz s' hs' => hcl _ s' (by rw [hown]; exact hz) hs') hconn

/-! ### Components of the twin graph -/

/-- The twin graph: tokens are adjacent if a twin pair joins them. -/
def twinGraph (I : Inst k m) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel (TwinAdj I (ownStates I))

open Classical in
/-- The component of `X` in the twin graph. -/
noncomputable def comp (I : Inst k m) (X : Fin k) : Finset (Fin k) :=
  Finset.univ.filter ((twinGraph I).Reachable X)

lemma mem_comp {I : Inst k m} {X z : Fin k} : z ∈ comp I X ↔ (twinGraph I).Reachable X z := by
  classical
  simp [comp]

lemma self_mem_comp (I : Inst k m) (X : Fin k) : X ∈ comp I X :=
  mem_comp.2 (SimpleGraph.Reachable.refl X)

/-- Adjacency in the twin graph is twin adjacency. -/
lemma twinAdj_of_adj {I : Inst k m} (hI : I.SymmTwin) {u v : Fin k}
    (huv : (twinGraph I).Adj u v) : TwinAdj I (ownStates I) u v := by
  rcases (SimpleGraph.fromRel_adj _ u v).1 huv with ⟨_, h | h⟩
  · exact h
  · obtain ⟨s, hs, s', hs', htw, ho, ho', hne⟩ := h
    exact ⟨s', hs', s, hs, hI _ _ htw, ho', ho, Ne.symm hne⟩

/-- Components are twin-closed. -/
theorem comp_closed {I : Inst k m} (hI : I.SymmTwin) (X : Fin k) : TwinClosed I (comp I X) := by
  intro s s' hs htw
  by_cases he : I.owner s' = I.owner s
  · rw [he]; exact hs
  · have hadj : (twinGraph I).Adj (I.owner s) (I.owner s') :=
      (SimpleGraph.fromRel_adj _ _ _).2
        ⟨Ne.symm he, Or.inl ⟨s, rfl, s', rfl, hI _ _ htw, rfl, rfl, Ne.symm he⟩⟩
    exact mem_comp.2 ((mem_comp.1 hs).trans hadj.reachable)

/-- Prepending a twin adjacency. -/
lemma within_cons {I : Inst k m} {St : Fin k → Set (Fin m)} {B : Finset (Fin k)} {u v : Fin k}
    (huv : TwinAdj I St u v) (hv : v ∈ B) :
    ∀ {w d}, Within I St B v w d → Within I St B u w (d + 1) := by
  intro w d hw
  induction hw with
  | base => exact Within.step Within.base hv huv
  | step _ hz hadj ih => exact Within.step ih hz hadj

/-- A walk inside a set closed under adjacency gives a chain of twin adjacencies. -/
lemma within_of_walk {I : Inst k m} (hI : I.SymmTwin) {B : Finset (Fin k)}
    (hB : ∀ u v, u ∈ B → (twinGraph I).Adj u v → v ∈ B) :
    ∀ {u w : Fin k} (p : (twinGraph I).Walk u w), u ∈ B → Within I (ownStates I) B u w p.length
  | _, _, .nil, _ => Within.base
  | _, _, .cons huv p, hu => by
    rw [SimpleGraph.Walk.length_cons]
    exact within_cons (twinAdj_of_adj hI huv) (hB _ _ hu huv)
      (within_of_walk hI hB p (hB _ _ hu huv))

/-- Any two tokens of a component are joined inside it by fewer than `k` twin adjacencies. -/
theorem comp_within {I : Inst k m} (hI : I.SymmTwin) (X : Fin k) :
    ∀ a ∈ comp I X, ∀ z ∈ comp I X, ∃ d ≤ k - 1, Within I (ownStates I) (comp I X) a z d := by
  intro a ha z hz
  have hB : ∀ u v, u ∈ comp I X → (twinGraph I).Adj u v → v ∈ comp I X :=
    fun u v hu huv => mem_comp.2 ((mem_comp.1 hu).trans huv.reachable)
  have hr : (twinGraph I).Reachable a z := (mem_comp.1 ha).symm.trans (mem_comp.1 hz)
  refine hr.elim_path (fun q => ⟨q.1.length, ?_, within_of_walk hI hB q.1 ha⟩)
  have := q.2.length_lt
  simp only [Fintype.card_fin] at this
  omega

/-! ### Theorem E and the top map modulo cycle components -/

/-- Every token of a component of cycle tokens enters each of its states at most `2k − 1` times. -/
theorem comp_bound {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (h0 : ∀ j, I.owner (conf 0 j) = j) (hv : Valid I (conf 0)) (nxt : Fin k → Fin m → Fin m)
    {X : Fin k} (hS : ∀ z ∈ comp I X, I.CycleTok z (nxt z)) {s : Fin m}
    (hs : I.owner s ∈ comp I X) : nEnt o (I.owner s) s 0 L ≤ 2 * k - 1 := by
  have := cycle_closed_bound hI hnoself h h0 hv (comp I X) nxt hS (comp_closed hI X)
    (comp_within hI X) (I.owner s) hs s rfl
  have := (I.owner s).isLt
  omega

/-- **Theorem E.**  If every token is a cycle token, a cheapest run from a conflict-free
configuration has at most `m · (2k − 1)` moves. -/
theorem theoremE {I : Inst k m} (hI : I.SymmTwin)
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (h0 : ∀ j, I.owner (conf 0 j) = j) (hv : Valid I (conf 0)) (nxt : Fin k → Fin m → Fin m)
    (hcyc : ∀ z, I.CycleTok z (nxt z)) : nMoves o L ≤ m * (2 * k - 1) := by
  rw [nMoves_eq_sum_nEnt h.1]
  calc ∑ s, nEnt o (I.owner s) s 0 L ≤ ∑ _s : Fin m, (2 * k - 1) :=
        Finset.sum_le_sum (fun s _ => comp_bound hI hnoself h h0 hv nxt (X := I.owner s)
          (fun z _ => hcyc z) (self_mem_comp I _))
    _ = m * (2 * k - 1) := by simp

/-- **Dominating states modulo cycle components.**  As `dom_bound`, but the rank only has to
decrease along the top map outside a set `Top` of tokens whose twin-graph components consist of
cycle tokens.  A cheapest run then has at most `m · (2k + 2R + 2)` moves. -/
theorem dom_bound_cycles {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (h0 : ∀ j, I.owner (conf 0 j) = j) (hv : Valid I (conf 0))
    (hnoself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s)
    (d : Fin k → Fin m) (hdown : ∀ X, I.owner (d X) = X) (ρ : Fin k → Fin m → ℕ)
    (hcyc : ∀ X, OnAllCycles I X (d X) (ρ X)) (nxt : Fin k → Fin m → Fin m)
    (Top : Finset (Fin k)) (hTop : ∀ X ∈ Top, ∀ z ∈ comp I X, I.CycleTok z (nxt z))
    (r : Fin k → ℕ) (hr : ∀ X ∉ Top, ∀ s, I.twin (d X) = some s → r (I.owner s) < r X) (R : ℕ)
    (hR : ∀ X, r X ≤ R) :
    nMoves o L ≤ m * (2 * k + 2 * R + 2) := by
  have hb := dom_bound hI h h0 hnoself d hdown ρ hcyc Top (2 * k - 1)
    (fun X hX => by
      have := comp_bound hI hnoself h h0 hv nxt (X := X) (hTop X hX) (s := d X)
        (by rw [hdown]; exact self_mem_comp I X)
      rwa [hdown] at this) r hr R hR
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simpa using hb
  · have := (I.owner ⟨0, hm⟩).isLt
    refine le_trans hb (Nat.mul_le_mul_left _ ?_)
    omega

end MX
