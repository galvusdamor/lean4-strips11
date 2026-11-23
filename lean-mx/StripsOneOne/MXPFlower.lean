import StripsOneOne.MXFlowerFold
import StripsOneOne.MXLobeCount
import StripsOneOne.MXRoundDelete
import StripsOneOne.MXTwoChoice

/-!
# Two flowers with any number of lobes (HANDOFF.md §47)

`MXFlowerFold.lean` / `MXFlowerStretch.lean` treat the minimal core with two **two-lobe**
flowers.  Here the flowers may have **any number of lobes**, and we prove the ingredients of the
abstract two-choice bound (`MXTwoChoice.lean`).

**Setting** (`PFlower`).  Two flowers `X = tk false`, `Y = tk true` with hubs `hub b`, in
successor form along a permutation `nxt` of the states.  The positions `0, 1, …, len b - 1` of
the `nxt`-orbit of `hub b` carry distinct states (`per_min`; position `0` is the hub).  A finite
set `ends b` of positions in `(0, len b)`, containing `len b - 1`, marks the **lobe ends**.
* A lobe end has arcs only to the hub.
* The hub has arcs only to the **lobe heads**: position `1` and the positions `e + 1` for lobe ends
  `e < len b - 1`.
* Every other state `s` of the flower has arcs only to `nxt s`.
(`edge_only`; only this "at most these arcs" direction is needed.)  So the lobes are the maximal
segments `(e, e']` of positions between consecutive elements of `{0} ∪ ends b`, and flower `b` has
`p_b = |ends b|` lobes.  Two positions lie in one lobe iff they are on the same side of every lobe
end (`SameLobe`).  The two hubs are twinned to each other; twins are symmetric and never inside one
token.

**Core hypotheses** (`PCore`, generalising `FlowerFold.Core`).  A cheapest run, with valid
configurations; flower states lie on their hub orbits; a set `C` of cycle tokens joined within `δ`
contains every non-flower token and no flower; **every lobe has a state twinned into `C`**.

**Results** (`Rig s :≡ s` is not a hub).
1. **Lobe flow** (`path_flow`, `lobe_flow`, `sameLobe_flow`): on every window, two states of one
   lobe are entered equally often up to one.  Direct proof: flow conservation (`nEnt_flow`) along
   a path whose inner states have a single arc and a single predecessor.
   **Rigidity** (`PCore.rig`): on every window `[a, c)` with `c ≤ L`, any two non-hub states are
   entered equally often up to `κ = 2δ + 5`.
2. **Closure** (`rig_twin`): only a hub is twinned to a hub.
3. **Cuts** (`Cut`, `PCore.cut`): the departures of `X` from its hub; at a cut both flowers are on
   non-hub states.
4. **Prefix bound** (`PCore.prefix_bound`): if at most `n` cuts lie in `[0, T]`, then
   `nMoves o T ≤ m · (n + 2δ + 7)`.
5. **Tail bound** (`PCore.tail_bound`): if some state is entered at most `K` times on `[T, L)`,
   then `nMoves o L ≤ nMoves o T + m · (m · (K + 2δ + 6) + 1)`.
6. **`PCore.poly`**: by the abstract two-choice bound (`two_choice_bound_of`), a cheapest run
   in the `p`-lobe core makes at most `m · (m⁴ · (4δ + 11)³ + 2δ + 8) + m · (m · (4δ + 11) + 1)`
   moves, independently of the numbers of lobes.
-/

namespace MX

variable {k m : ℕ}

/-! ### Flow along a path -/

section Run

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- If every arc of `z` into `u` comes from `v`, then `z` enters `u` at most as often as it
leaves `v`. -/
lemma nEnt_le_nExit (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {z : Fin k}
    {u v : Fin m} (hin : ∀ s, I.owner s = z → I.edge s u → s = v) {a b : ℕ} (hbL : b ≤ L) :
    nEnt o z u a b ≤ nExit conf o z v a b := by
  classical
  unfold nEnt entSet nExit
  apply Finset.card_le_card
  intro r
  simp only [Finset.mem_filter, Finset.mem_Ico]
  rintro ⟨hr, hor⟩
  have hs := h r (by omega)
  rw [hor] at hs
  exact ⟨hr, hin _ (hown r z) hs.1.1, u, hor⟩

/-- If the only arc of `z` out of `v` goes to `u` and the only arc into `u` comes from `v`, then
`z` enters `u` exactly as often as it leaves `v`. -/
lemma nEnt_eq_nExit (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {z : Fin k}
    {u v : Fin m} (hout : ∀ s', I.owner s' = z → I.edge v s' → s' = u)
    (hin : ∀ s, I.owner s = z → I.edge s u → s = v) {a b : ℕ} (hbL : b ≤ L) :
    nEnt o z u a b = nExit conf o z v a b := by
  classical
  refine le_antisymm (nEnt_le_nExit h hown hin hbL) ?_
  unfold nEnt entSet nExit
  apply Finset.card_le_card
  intro r
  simp only [Finset.mem_filter, Finset.mem_Ico]
  rintro ⟨hr, hc, s', hor⟩
  have hs := h r (by omega)
  rw [hor] at hs
  have e := hout s' hs.1.2.1 (by rw [← hc]; exact hs.1.1)
  rw [e] at hor
  exact ⟨hr, hor⟩

open Classical in
/-- **Flow along a path.**  Let `v 0, …, v n` be distinct states such that `z` enters each
`v (i + 1)` exactly as often as it leaves `v i`.  Then the entries into `v n` and `v 0` differ
only by the presence of `z` on the path at the two ends of the window. -/
lemma path_flow (h : IsRun I conf o L) (z : Fin k) (v : ℕ → Fin m) {a b : ℕ} (hab : a ≤ b)
    (hbL : b ≤ L) : ∀ n, (∀ i j, i ≤ n → j ≤ n → v i = v j → i = j) →
    (∀ i < n, nEnt o z (v (i + 1)) a b = nExit conf o z (v i) a b) →
    nEnt o z (v n) a b + (if ∃ i < n, conf b z = v i then 1 else 0) =
      nEnt o z (v 0) a b + (if ∃ i < n, conf a z = v i then 1 else 0) := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro hinj hstep
    have ih := ih (fun i j hi hj => hinj i j (by omega) (by omega))
      (fun i hi => hstep i (by omega))
    have hs := hstep n (by omega)
    have fl := nEnt_flow h z (v n) hab hbL
    have key : ∀ t, (if ∃ i < n + 1, conf t z = v i then 1 else 0) =
        (if ∃ i < n, conf t z = v i then 1 else 0) + (if conf t z = v n then 1 else 0) := by
      intro t
      by_cases h1 : ∃ i < n, conf t z = v i
      · obtain ⟨i, hi, e⟩ := h1
        have hne : conf t z ≠ v n := fun e' => by
          have := hinj i n (by omega) (by omega) (e.symm.trans e')
          omega
        have h2 : ∃ i < n + 1, conf t z = v i := ⟨i, by omega, e⟩
        have h3 : ∃ i < n, conf t z = v i := ⟨i, hi, e⟩
        simp only [h2, h3, hne, ite_true, ite_false]
      · by_cases h2 : conf t z = v n
        · have h3 : ∃ i < n + 1, conf t z = v i := ⟨n, by omega, h2⟩
          simp only [eq_false h1, eq_true h2, eq_true h3, ite_true, ite_false]
        · have h3 : ¬ ∃ i < n + 1, conf t z = v i := by
            rintro ⟨i, hi, e⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
            · exact h1 ⟨i, hi, e⟩
            · exact h2 e
          simp only [h1, h2, h3, ite_false]
    rw [key b, key a]
    omega

end Run

/-! ### The setting -/

/-- **Two flowers with any number of lobes**, in successor form.  Flower `b` (`X` for `false`,
`Y` for `true`) has hub `hub b`; the positions `j < len b` of its `nxt`-orbit carry distinct
states.  The lobe ends are the positions in `ends b ⊆ (0, len b)`, which contains `len b - 1`.  A
lobe end has arcs only to the hub, the hub only to the lobe heads (position `1` and the successors
of the lobe ends before `len b - 1`), and every other flower state `s` only to `nxt s`.  The hubs
are twinned to each other; twins are symmetric and never inside one token. -/
structure PFlower (I : Inst k m) where
  /-- The two flowers: `tk false = X`, `tk true = Y`. -/
  tk : Bool → Fin k
  /-- Their hubs. -/
  hub : Bool → Fin m
  /-- The successor permutation of the states. -/
  nxt : Equiv.Perm (Fin m)
  /-- The length of the hub's orbit. -/
  len : Bool → ℕ
  /-- The positions of the lobe ends. -/
  ends : Bool → Finset ℕ
  tk_ne : tk false ≠ tk true
  own_hub : ∀ b, I.owner (hub b) = tk b
  own_nxt : ∀ s, I.owner (nxt s) = I.owner s
  per_min : ∀ b j, 0 < j → j < len b → nxt^[j] (hub b) ≠ hub b
  ends_pos : ∀ b j, j ∈ ends b → 0 < j
  ends_lt : ∀ b j, j ∈ ends b → j < len b
  last_mem : ∀ b, len b - 1 ∈ ends b
  edge_only : ∀ b s s', I.owner s = tk b → I.owner s' = tk b → I.edge s s' →
    (s ≠ hub b ∧ (∀ j ∈ ends b, s ≠ nxt^[j] (hub b)) ∧ s' = nxt s) ∨
    (∃ j ∈ ends b, s = nxt^[j] (hub b) ∧ s' = hub b) ∨
    (s = hub b ∧ (s' = nxt (hub b) ∨ ∃ j ∈ ends b, j + 1 < len b ∧ s' = nxt^[j + 1] (hub b)))
  twin_hub : I.twin (hub false) = some (hub true)
  symm : I.SymmTwin
  noself : ∀ s s', I.twin s = some s' → I.owner s' ≠ I.owner s

namespace PFlower

variable {I : Inst k m} (D : PFlower I)

/-! ### States and positions -/

lemma tk_inj {b b' : Bool} (h : D.tk b = D.tk b') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd h D.tk_ne
  · exact absurd h.symm D.tk_ne
  · rfl

lemma tk_ne' (b : Bool) : D.tk b ≠ D.tk (!b) := fun e => by
  have := D.tk_inj e
  cases b <;> simp at this

lemma own_iter (s : Fin m) (j : ℕ) : I.owner (D.nxt^[j] s) = I.owner s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', D.own_nxt, ih]

lemma own_pos (b : Bool) (j : ℕ) : I.owner (D.nxt^[j] (D.hub b)) = D.tk b := by
  rw [D.own_iter, D.own_hub]

lemma two_le_len (b : Bool) : 2 ≤ D.len b := by
  have h1 := D.ends_pos b _ (D.last_mem b)
  have h2 := D.ends_lt b _ (D.last_mem b)
  omega

lemma iter_inj (b : Bool) {i j : ℕ} (hi : i < D.len b) (hj : j < D.len b)
    (h : D.nxt^[i] (D.hub b) = D.nxt^[j] (D.hub b)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : D.nxt^[i] (D.nxt^[j - i] (D.hub b)) = D.nxt^[i] (D.hub b) := by
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, h]
    exact D.per_min b (j - i) (by omega) (by omega)
      ((Function.Injective.iterate D.nxt.injective i) this)
  · have : D.nxt^[j] (D.nxt^[i - j] (D.hub b)) = D.nxt^[j] (D.hub b) := by
      rw [← Function.iterate_add_apply, show j + (i - j) = i by omega, h]
    exact D.per_min b (i - j) (by omega) (by omega)
      ((Function.Injective.iterate D.nxt.injective j) this)

lemma iter_ne_hub (b b' : Bool) {j : ℕ} (h0 : 0 < j) (hj : j < D.len b) :
    D.nxt^[j] (D.hub b) ≠ D.hub b' := by
  intro h
  have hb : b = b' := D.tk_inj (by rw [← D.own_hub b, ← D.own_hub b', ← h, own_iter])
  subst hb
  exact D.per_min b j h0 hj h

lemma one_ne_hub (b b' : Bool) : D.nxt (D.hub b) ≠ D.hub b' :=
  D.iter_ne_hub b b' (j := 1) one_pos (by have := D.two_le_len b; omega)

lemma twin_hub' (b : Bool) : I.twin (D.hub b) = some (D.hub (!b)) := by
  cases b
  · exact D.twin_hub
  · exact D.symm _ _ D.twin_hub

lemma twin_hub'' (b : Bool) : I.twin (D.hub (!b)) = some (D.hub b) :=
  D.symm _ _ (D.twin_hub' b)

/-! ### Arcs -/

/-- The hub's arcs lead to non-hub states. -/
lemma hub_out (b : Bool) {s' : Fin m} (hs' : I.owner s' = D.tk b)
    (he : I.edge (D.hub b) s') : ∀ b', s' ≠ D.hub b' := by
  rcases D.edge_only b _ _ (D.own_hub b) hs' he with
    ⟨h1, -, -⟩ | ⟨j, hj, h1, -⟩ | ⟨-, h1 | ⟨j, hj, hj1, h1⟩⟩
  · exact absurd rfl h1
  · exact absurd h1.symm (D.iter_ne_hub b b (D.ends_pos b j hj) (D.ends_lt b j hj))
  · rw [h1]; exact D.one_ne_hub b
  · rw [h1]; exact fun b' => D.iter_ne_hub b b' (by omega) hj1

/-- The first lobe head is entered only from the hub. -/
lemma head_in (b : Bool) {s : Fin m} (hs : I.owner s = D.tk b)
    (he : I.edge s (D.nxt (D.hub b))) : s = D.hub b := by
  rcases D.edge_only b _ _ hs (by rw [D.own_nxt, D.own_hub]) he with
    ⟨h1, -, h2⟩ | ⟨j, hj, -, h2⟩ | ⟨h1, -⟩
  · exact absurd (D.nxt.injective h2).symm h1
  · exact absurd h2 (D.one_ne_hub b b)
  · exact h1

/-- Inside a lobe, the only arc out of position `i` leads to position `i + 1`. -/
lemma step_out (b : Bool) {i : ℕ} (h0 : 0 < i) (hi : i < D.len b) (hne : i ∉ D.ends b)
    {s' : Fin m} (hs' : I.owner s' = D.tk b) (he : I.edge (D.nxt^[i] (D.hub b)) s') :
    s' = D.nxt^[i + 1] (D.hub b) := by
  rcases D.edge_only b _ _ (D.own_pos b i) hs' he with ⟨-, -, h2⟩ | ⟨j, hj, h1, -⟩ | ⟨h1, -⟩
  · rw [h2, Function.iterate_succ_apply']
  · have := D.iter_inj b hi (D.ends_lt b j hj) h1
    subst this
    exact absurd hj hne
  · exact absurd h1 (D.iter_ne_hub b b h0 hi)

/-- Inside a lobe, the only arc into position `i + 1` comes from position `i`. -/
lemma step_in (b : Bool) {i : ℕ} (h0 : 0 < i) (hi : i + 1 < D.len b) (hne : i ∉ D.ends b)
    {s : Fin m} (hs : I.owner s = D.tk b) (he : I.edge s (D.nxt^[i + 1] (D.hub b))) :
    s = D.nxt^[i] (D.hub b) := by
  rcases D.edge_only b _ _ hs (D.own_pos b _) he with
    ⟨-, -, h2⟩ | ⟨j, hj, -, h2⟩ | ⟨-, h2 | ⟨j, hj, hj1, h2⟩⟩
  · rw [Function.iterate_succ_apply'] at h2
    exact (D.nxt.injective h2).symm
  · exact absurd h2 (D.iter_ne_hub b b (by omega) hi)
  · have := D.iter_inj b (i := i + 1) (j := 1) hi (by have := D.two_le_len b; omega) h2
    omega
  · have := D.iter_inj b hi hj1 h2
    have e : i = j := by omega
    subst e
    exact absurd hj hne

/-! ### Lobe flow -/

/-- Two positions lie in one lobe: they are on the same side of every lobe end. -/
def SameLobe (b : Bool) (j j' : ℕ) : Prop := ∀ e ∈ D.ends b, (j ≤ e ↔ j' ≤ e)

section Flow

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Lobe flow.**  If no lobe end lies in `[j, j')`, the states at positions `j ≤ j'` are entered
equally often up to one, on every window. -/
lemma lobe_flow (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) (b : Bool)
    {j j' : ℕ} (h0 : 0 < j) (hjj : j ≤ j') (hj' : j' < D.len b)
    (hno : ∀ e ∈ D.ends b, j ≤ e → j' ≤ e) {a c : ℕ} (hcL : c ≤ L) :
    nEnt o (D.tk b) (D.nxt^[j'] (D.hub b)) a c ≤
        nEnt o (D.tk b) (D.nxt^[j] (D.hub b)) a c + 1 ∧
      nEnt o (D.tk b) (D.nxt^[j] (D.hub b)) a c ≤
        nEnt o (D.tk b) (D.nxt^[j'] (D.hub b)) a c + 1 := by
  rcases le_or_gt a c with hac | hca
  · have key := path_flow h (D.tk b) (fun i => D.nxt^[j + i] (D.hub b)) hac hcL (j' - j)
      (fun i i' hi hi' e => by have := D.iter_inj b (by omega) (by omega) e; omega)
      (fun i hi => by
        have hnot : j + i ∉ D.ends b := fun hm => by have := hno _ hm (by omega); omega
        show nEnt o (D.tk b) (D.nxt^[j + (i + 1)] (D.hub b)) a c =
          nExit conf o (D.tk b) (D.nxt^[j + i] (D.hub b)) a c
        rw [show j + (i + 1) = j + i + 1 by omega]
        exact nEnt_eq_nExit h hown
          (fun s' hs' he => D.step_out b (by omega) (by omega) hnot hs' he)
          (fun s hs he => D.step_in b (by omega) (by omega) hnot hs he) hcL)
    simp only [Nat.add_zero, show j + (j' - j) = j' by omega] at key
    constructor <;> split_ifs at key <;> omega
  · rw [nEnt_le_self o _ _ hca.le, nEnt_le_self o _ _ hca.le]
    omega

/-- Two states of one lobe are entered equally often up to one, on every window. -/
lemma sameLobe_flow (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) (b : Bool)
    {j j' : ℕ} (h0 : 0 < j) (h0' : 0 < j') (hj : j < D.len b) (hj' : j' < D.len b)
    (hs : D.SameLobe b j j') {a c : ℕ} (hcL : c ≤ L) :
    nEnt o (D.tk b) (D.nxt^[j] (D.hub b)) a c ≤
        nEnt o (D.tk b) (D.nxt^[j'] (D.hub b)) a c + 1 ∧
      nEnt o (D.tk b) (D.nxt^[j'] (D.hub b)) a c ≤
        nEnt o (D.tk b) (D.nxt^[j] (D.hub b)) a c + 1 := by
  rcases le_total j j' with hle | hle
  · exact (D.lobe_flow h hown b h0 hle hj' (fun e he h1 => (hs e he).1 h1) hcL).symm
  · exact D.lobe_flow h hown b h0' hle hj (fun e he h1 => (hs e he).2 h1) hcL

end Flow

/-! ### Rigid states and cuts -/

/-- The rigid states: all states except the two hubs. -/
def Rig (s : Fin m) : Prop := ∀ b, s ≠ D.hub b

instance : DecidablePred D.Rig := fun s => by unfold Rig; infer_instance

lemma rig_head (b : Bool) : D.Rig (D.nxt (D.hub b)) := fun b' => D.one_ne_hub b b'

lemma not_rig {s : Fin m} (hs : ¬ D.Rig s) : ∃ b, s = D.hub b := by
  simp only [Rig, not_forall, not_not] at hs
  exact hs

/-- **Closure**: only a hub is twinned to a hub. -/
lemma rig_twin {s s' : Fin m} (h : I.twin s = some s') (hs' : D.Rig s') : D.Rig s := by
  intro b hb
  subst hb
  rw [D.twin_hub' b] at h
  exact hs' (!b) (Option.some_inj.1 h).symm

/-- A state owned by neither flower is rigid. -/
lemma rig_of_owner {s : Fin m} (hX : I.owner s ≠ D.tk false) (hY : I.owner s ≠ D.tk true) :
    D.Rig s := by
  intro b hb
  subst hb
  cases b
  · exact hX (D.own_hub false)
  · exact hY (D.own_hub true)

/-- The **cuts**: the departures of `X` from its hub. -/
def Cut (conf : ℕ → Conf k m) (L t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ L ∧ conf (t - 1) (D.tk false) = D.hub false ∧ conf t (D.tk false) ≠ D.hub false

instance (conf : ℕ → Conf k m) (L : ℕ) : DecidablePred (D.Cut conf L) := fun t => by
  unfold Cut; infer_instance

section Exits

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Every departure from a hub enters a rigid state. -/
lemma nExit_hub_le (h : IsRun I conf o L) (b : Bool) {a c : ℕ} (hcL : c ≤ L) :
    nExit conf o (D.tk b) (D.hub b) a c ≤
      ∑ s ∈ Finset.univ.filter D.Rig, nEnt o (I.owner s) s a c := by
  classical
  unfold nExit
  calc _ ≤ ((Finset.univ.filter D.Rig).biUnion (fun s => entSet o (I.owner s) s a c)).card := by
        apply Finset.card_le_card
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_Ico] at hr
        obtain ⟨hr1, hc, s', ho⟩ := hr
        have hs := h r (by omega)
        rw [ho] at hs
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, entSet,
          Finset.mem_Ico]
        exact ⟨s', D.hub_out b hs.1.2.1 (by rw [← hc]; exact hs.1.1), hr1,
          by rw [hs.1.2.1]; exact ho⟩
    _ ≤ _ := Finset.card_biUnion_le

/-- The departures of `X` from its hub before `T` are cuts in `[0, T]`. -/
lemma nExit_le_cut (h : IsRun I conf o L) {T : ℕ} (hT : T ≤ L) :
    nExit conf o (D.tk false) (D.hub false) 0 T ≤
      ((Finset.range (T + 1)).filter (D.Cut conf L)).card := by
  classical
  unfold nExit
  apply Finset.card_le_card_of_injOn (· + 1)
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr
    obtain ⟨hr1, hc, s', ho⟩ := hr
    have hs := h r (by omega)
    rw [ho] at hs
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    show r + 1 < T + 1 ∧ (1 ≤ r + 1 ∧ r + 1 ≤ L ∧ conf (r + 1 - 1) (D.tk false) = D.hub false ∧
      conf (r + 1) (D.tk false) ≠ D.hub false)
    refine ⟨by omega, by omega, by omega, by simpa using hc, ?_⟩
    rw [conf_entry h (by omega) ho]
    exact D.hub_out false hs.1.2.1 (by rw [← hc]; exact hs.1.1) false
  · intro r₁ _ r₂ _ e
    simpa using e

end Exits

/-! ### The core -/

/-- The hypotheses of the **`p`-lobe minimal core** on a cheapest run: valid configurations, flower
states on their hub orbits, a set `C` of cycle tokens joined within `δ` containing every token
except the flowers, and a state twinned into `C` in every lobe. -/
structure PCore (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (C : Finset (Fin k)) (nxtC : Fin k → Fin m → Fin m) (δ : ℕ) : Prop where
  short : IsShortest I conf o L
  own : ∀ t z, I.owner (conf t z) = z
  val : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z')
  cyc : ∀ b s, I.owner s = D.tk b → ∃ j < D.len b, s = D.nxt^[j] (D.hub b)
  S : ∀ z ∈ C, I.CycleTok z (nxtC z)
  conn : ∀ c ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C c z d
  inC : ∀ z, (∀ b, z ≠ D.tk b) → z ∈ C
  outC : ∀ b, D.tk b ∉ C
  lobeC : ∀ b j, 0 < j → j < D.len b → ∃ j', 0 < j' ∧ j' < D.len b ∧ D.SameLobe b j j' ∧
    ∃ s', I.twin (D.nxt^[j'] (D.hub b)) = some s' ∧ I.owner s' ∈ C

section Core

variable {D} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {C : Finset (Fin k)} {nxtC : Fin k → Fin m → Fin m} {δ : ℕ}

/-- A rigid state is a lobe state of a flower or a state of `C`. -/
lemma PCore.rig_cases (hc : D.PCore conf o L C nxtC δ) {s : Fin m} (hs : D.Rig s) :
    (∃ b j, 0 < j ∧ j < D.len b ∧ s = D.nxt^[j] (D.hub b)) ∨ I.owner s ∈ C := by
  by_cases hf : ∃ b, I.owner s = D.tk b
  · obtain ⟨b, hb⟩ := hf
    obtain ⟨j, hj, rfl⟩ := hc.cyc b s hb
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact absurd rfl (hs b)
    · exact Or.inl ⟨b, j, hj0, hj, rfl⟩
  · push Not at hf
    exact Or.inr (hc.inC _ hf)

/-- Every rigid state is entered as often as some state of `C`, up to two. -/
lemma PCore.anchor (hc : D.PCore conf o L C nxtC δ) {s : Fin m} (hs : D.Rig s) {a c : ℕ}
    (hcL : c ≤ L) :
    ∃ s', I.owner s' ∈ C ∧ nEnt o (I.owner s) s a c ≤ nEnt o (I.owner s') s' a c + 2 ∧
      nEnt o (I.owner s') s' a c ≤ nEnt o (I.owner s) s a c + 2 := by
  rcases hc.rig_cases hs with ⟨b, j, h0, hj, rfl⟩ | hC
  · obtain ⟨j', h0', hj', hsl, s', hs', hsC⟩ := hc.lobeC b j h0 hj
    have f := D.sameLobe_flow hc.short.1 hc.own b h0 h0' hj hj' hsl hcL (a := a)
    have hne : I.owner s' ≠ D.tk b := fun e => hc.outC b (e ▸ hsC)
    have t1 := nEnt_twin_le D.symm hc.short hs' rfl hne a c hcL
    have t2 := nEnt_twin_le D.symm hc.short (D.symm _ _ hs') (D.own_pos b j') hne.symm a c hcL
    refine ⟨s', hsC, ?_, ?_⟩ <;> rw [D.own_pos] <;> omega
  · exact ⟨s, hC, by omega, by omega⟩

/-- States of `C` are entered equally often up to `2δ + 1` (`nEnt_within_win`). -/
lemma PCore.C_le (hc : D.PCore conf o L C nxtC δ) {s₁ s₂ : Fin m} (h1 : I.owner s₁ ∈ C)
    (h2 : I.owner s₂ ∈ C) {a c : ℕ} (hcL : c ≤ L) :
    nEnt o (I.owner s₁) s₁ a c ≤ nEnt o (I.owner s₂) s₂ a c + (2 * δ + 1) := by
  obtain ⟨d, hd, hw⟩ := hc.conn _ h2 _ h1
  have := nEnt_within_win D.symm hc.short hc.own hc.S (a := a) hcL h2 (s' := s₂) rfl _ d hw s₁
    rfl
  omega

/-- **Rigidity on windows**: any two non-hub states are entered equally often up to
`κ = 2δ + 5`, on every window `[a, c)` with `c ≤ L`. -/
theorem PCore.rig (hc : D.PCore conf o L C nxtC δ) {s s' : Fin m} (hs : D.Rig s)
    (hs' : D.Rig s') {a c : ℕ} (hcL : c ≤ L) :
    nEnt o (I.owner s) s a c ≤ nEnt o (I.owner s') s' a c + (2 * δ + 5) := by
  obtain ⟨c₁, h1, e1, -⟩ := hc.anchor hs hcL (a := a)
  obtain ⟨c₂, h2, -, e2⟩ := hc.anchor hs' hcL (a := a)
  have := hc.C_le h1 h2 hcL (a := a)
  omega

/-- **Cuts**: at a departure `t` of `X` from its hub, `X` moved at `t - 1` and both flowers are on
rigid states at `t` (`Y` is off its hub by validity at `t - 1`). -/
theorem PCore.cut (hc : D.PCore conf o L C nxtC δ) {t : ℕ} (ht : D.Cut conf L t) :
    1 ≤ t ∧ t ≤ L ∧ (∃ s, o (t - 1) = some (D.tk false, s)) ∧
      D.Rig (conf t (D.tk false)) ∧ D.Rig (conf t (D.tk true)) := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  have ht1 : t - 1 + 1 = t := by omega
  have hmv : o (t - 1) = some (D.tk false, conf t (D.tk false)) := by
    have := move_of_ne hc.short.1 (t := t - 1) (by omega) (z := D.tk false)
      (by rw [ht1, h3]; exact h4)
    rwa [ht1] at this
  have hY : conf t (D.tk true) = conf (t - 1) (D.tk true) := by
    have := run_other hc.short.1 (t := t - 1) (by omega) (j := D.tk true) (fun s e => by
      rw [hmv] at e
      exact D.tk_ne (Prod.ext_iff.1 (Option.some_inj.1 e)).1)
    rwa [ht1] at this
  refine ⟨h1, h2, ⟨_, hmv⟩, ?_, ?_⟩
  · intro b
    cases b
    · exact h4
    · intro e
      have := congrArg I.owner e
      rw [hc.own, D.own_hub] at this
      exact D.tk_ne this
  · intro b
    cases b
    · intro e
      have := congrArg I.owner e
      rw [hc.own, D.own_hub] at this
      exact D.tk_ne this.symm
    · rw [hY]
      intro e
      exact hc.val (t - 1) (D.tk false) (D.tk true) D.tk_ne (by rw [h3, e]; exact D.twin_hub)

/-- **Prefix bound**: with at most `n` cuts in `[0, T]`, the first `T` steps contain at most
`m · (n + 2δ + 7)` moves.  Few departures of `X` give few entries of `X` into its hub and its first
lobe head, hence (twins) few hub entries of `Y` and (rigidity) few entries everywhere. -/
theorem PCore.prefix_bound (hc : D.PCore conf o L C nxtC δ) {T n : ℕ} (hT : T ≤ L)
    (hn : ((Finset.range (T + 1)).filter (D.Cut conf L)).card ≤ n) :
    nMoves o T ≤ m * (n + 2 * δ + 7) := by
  have hE := (D.nExit_le_cut hc.short.1 hT).trans hn
  have hhead : nEnt o (D.tk false) (D.nxt (D.hub false)) 0 T ≤ n :=
    (nEnt_le_nExit hc.short.1 hc.own (fun s hs he => D.head_in false hs he) hT).trans hE
  have fl := nEnt_flow hc.short.1 (D.tk false) (D.hub false) (Nat.zero_le T) hT
  have hX : nEnt o (D.tk false) (D.hub false) 0 T ≤ n + 1 := by split_ifs at fl <;> omega
  have hY : nEnt o (D.tk true) (D.hub true) 0 T ≤ n + 2 := by
    have := nEnt_twin_le D.symm hc.short (D.symm _ _ D.twin_hub) (D.own_hub false) D.tk_ne 0 T hT
    omega
  have hall : ∀ s, nEnt o (I.owner s) s 0 T ≤ n + 2 * δ + 7 := by
    intro s
    by_cases hs : D.Rig s
    · have := hc.rig hs (D.rig_head false) hT (a := 0)
      rw [D.own_nxt, D.own_hub] at this
      omega
    · obtain ⟨b, rfl⟩ := D.not_rig hs
      rw [D.own_hub]
      cases b <;> omega
  rw [nMoves_eq_sum_nEnt (L := T) (fun t ht => hc.short.1 t (by omega))]
  have := Finset.sum_le_card_nsmul Finset.univ (fun s => nEnt o (I.owner s) s 0 T)
    (n + 2 * δ + 7) (fun s _ => hall s)
  simpa using this

/-- **Tail bound**: if some state is entered at most `K` times on `[T, L)`, the rest of the run
has at most `m · (m · (K + 2δ + 6) + 1)` moves.  A rare rigid state bounds all rigid states by
rigidity, and the hubs by their departures; a rare hub bounds its first lobe head, hence all rigid
states, and the other hub by the twin alternation. -/
theorem PCore.tail_bound (hc : D.PCore conf o L C nxtC δ) (K : ℕ) {T : ℕ} {s : Fin m}
    (hT : T ≤ L) (hs : nEnt o (I.owner s) s T L ≤ K) :
    nMoves o L ≤ nMoves o T + m * (m * (K + 2 * δ + 6) + 1) := by
  have hm : 0 < m := s.pos
  have hall : ∀ s', nEnt o (I.owner s') s' T L ≤ m * (K + 2 * δ + 6) + 1 := by
    by_cases hrs : D.Rig s
    · have hR : ∀ s', D.Rig s' → nEnt o (I.owner s') s' T L ≤ K + (2 * δ + 5) := fun s' hs' => by
        have := hc.rig hs' hrs le_rfl (a := T)
        omega
      have hsum : ∑ s' ∈ Finset.univ.filter D.Rig, nEnt o (I.owner s') s' T L ≤
          m * (K + (2 * δ + 5)) := by
        have := Finset.sum_le_card_nsmul (Finset.univ.filter D.Rig)
          (fun s' => nEnt o (I.owner s') s' T L) _
          (fun s' hs' => hR s' (Finset.mem_filter.1 hs').2)
        have hcard : (Finset.univ.filter D.Rig).card ≤ m := by
          simpa using Finset.card_filter_le Finset.univ D.Rig
        simp only [smul_eq_mul] at this
        exact this.trans (Nat.mul_le_mul_right _ hcard)
      intro s'
      by_cases hs' : D.Rig s'
      · have := hR s' hs'
        have : K + (2 * δ + 5) ≤ m * (K + 2 * δ + 6) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ hm)
        omega
      · obtain ⟨b, rfl⟩ := D.not_rig hs'
        have e1 := D.nExit_hub_le hc.short.1 b le_rfl (a := T)
        have fl := nEnt_flow hc.short.1 (D.tk b) (D.hub b) hT le_rfl
        rw [D.own_hub]
        have : m * (K + (2 * δ + 5)) ≤ m * (K + 2 * δ + 6) := Nat.mul_le_mul_left _ (by omega)
        split_ifs at fl <;> omega
    · obtain ⟨b, rfl⟩ := D.not_rig hrs
      rw [D.own_hub] at hs
      have fl := nEnt_flow hc.short.1 (D.tk b) (D.hub b) hT le_rfl
      have hE : nExit conf o (D.tk b) (D.hub b) T L ≤ K + 1 := by split_ifs at fl <;> omega
      have hhead := (nEnt_le_nExit hc.short.1 hc.own (fun s hs he => D.head_in b hs he) le_rfl
        (a := T)).trans hE
      have hother : nEnt o (D.tk (!b)) (D.hub (!b)) T L ≤ K + 1 := by
        have := nEnt_twin_le D.symm hc.short (D.twin_hub'' b) (D.own_hub b) (D.tk_ne' b) T L le_rfl
        omega
      have hK : K + 1 + (2 * δ + 5) ≤ m * (K + 2 * δ + 6) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ hm)
      intro s'
      by_cases hs' : D.Rig s'
      · have := hc.rig hs' (D.rig_head b) le_rfl (a := T)
        rw [D.own_nxt, D.own_hub] at this
        omega
      · obtain ⟨b', rfl⟩ := D.not_rig hs'
        rw [D.own_hub]
        cases b <;> cases b' <;> simp only [Bool.not_false, Bool.not_true] at hother <;> omega
  rw [nMoves_eq_add_sum hc.short.1 hT]
  have := Finset.sum_le_card_nsmul Finset.univ (fun s => nEnt o (I.owner s) s T L) _
    (fun s _ => hall s)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- **The `p`-lobe minimal core is polynomial** (HANDOFF.md §47): a cheapest run satisfying the
core hypotheses for two flowers with any numbers of lobes makes at most
`m · (m⁴ · (4δ + 11)³ + 2δ + 8) + m · (m · (4δ + 11) + 1)` moves.  This is `two_choice_bound_of`
with `X = tk false`, `Y = tk true`, the non-hub states as rigid states (`κ = 2δ + 5`), the
departures of `X` from its hub as cuts, `B₁ n = m · (n + 2δ + 7)` (`prefix_bound`) and
`B₂ = m · (m · (2κ + 1) + 1)` (`tail_bound` at `K = κ`). -/
theorem PCore.poly (hc : D.PCore conf o L C nxtC δ) :
    nMoves o L ≤ m * (m ^ 4 * (4 * δ + 11) ^ 3 + 2 * δ + 8) + m * (m * (4 * δ + 11) + 1) := by
  have hcyc : ∀ z, z ≠ D.tk false → z ≠ D.tk true → I.CycleTok z (nxtC z) := by
    intro z h1 h2
    refine hc.S z (hc.inC z fun b => ?_)
    cases b
    · exact h1
    · exact h2
  have := two_choice_bound_of D.symm D.noself hc.short hc.own hc.val hcyc D.Rig
    (κ := 2 * δ + 5) (fun s s' hs hs' a c hcL => hc.rig hs hs' hcL)
    (fun s h1 h2 => D.rig_of_owner h1 h2) (fun s s' h hs' => D.rig_twin h hs')
    (D.Cut conf L) (fun t ht => hc.cut ht) (fun n => m * (n + 2 * δ + 7))
    (m * (m * ((2 * δ + 5) + 2 * δ + 6) + 1))
    (fun T n hT hn => hc.prefix_bound hT hn) (fun T s hT hs => hc.tail_bound _ hT hs)
    (N₀ := m ^ 4 * (2 * (2 * δ + 5) + 1) ^ 3) le_rfl
  refine le_of_le_of_eq this ?_
  ring

end Core

end PFlower

end MX
