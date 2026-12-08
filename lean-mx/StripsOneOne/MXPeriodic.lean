import StripsOneOne.MarkedGraphRealize
import StripsOneOne.MXStarCycle
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Periodic MX as a marked graph: fold and realize (HANDOFF.md §45, alignment step 4)

A *periodic pattern* (`PMX`) of an MX instance `I` lists *positions* `i : ι`.  Position `i` is a
visit of token `tok i` to state `st i`; a state may occur at several positions.  Each token cycles
through its positions along the permutation `nextP`, and every step `i ↦ nextP i` is an arc.  A
position is *locked* if the twin of its state occurs at some position.  The permutation `lnext`
orders the occurrences of each lock (`st (lnext i)` is the twin of `st i`), and each lock is one
`lnext`-cycle.  Tokens without positions are *frozen* at `base` and never block a position.

The pattern is a marked graph (`PMX.net`).  Transition `j` moves token `tok j` into position `j`.
The token place `inl i` (`tok i` sits at `i`) runs from `i` to `nextP i`.  The lock place `inr i`
("`i` has been left, the lock may be entered at `lnext i`") runs from `nextP i` to `lnext i`.

* `PMX.Inv`: every participating token has exactly one token on its positions, and every lock
  has exactly one token on its occurrences (token places plus lock places).
* `pmx_step`: firing an enabled transition keeps `Inv` and is an MX move of the configuration
  `cfg M` (mutual exclusion: an occupied twin and the enabling lock place would both count in the
  lock sum).
* `pmx_reach`: a firing sequence is an MX run with one move per firing.
* `pmx_realize`: by `realizable`, a count vector satisfying (a) the nonnegativity of the final
  marking and (b) the circuit condition is realized by an MX run with `∑ x` moves.
* `pmx_shortcut`, `pmx_round`: in a cheapest run, a segment from `cfg M₀` to `cfg M₁` costs at
  most `∑ x`, and at most `∑ x − |ι|` if `x ≥ 1` (subtract one round and realize).
* `pmx_no_round`: hence a cheapest run never contains a stretch that follows the pattern through
  a full round with no more moves than the stretch.
* `pmx_shortcut_splice`, `pmx_round_splice`, `pmx_no_round_splice`: the same for the moves of a
  token set `S` when the other tokens move as well (`qMoves_le_of_splice`).

Application to flowers.  A flower `X` (hub `x`, lobes `λ₁, …, λ_p`) folded with the alternating
pattern is one periodic token whose positions visit `x` `p` times.  The hub lock `x ~ y` with a
flower `Y` of `p` lobes is one lock cycle `x₁ y_{σ1} x₂ y_{σ2} …`.  Cycle tokens are periodic
tokens with one position per state.  The open live-cut lemma is exactly hypothesis (b) of
`pmx_round` at a suitable cut.
-/

namespace MX

variable {k m : ℕ}

/-- A periodic pattern of an MX instance: positions `i : ι` are visits of token `tok i` to state
`st i`; tokens cycle along `nextP`; locks are `lnext`-cycles; tokens without positions are frozen
at `base`. -/
structure PMX (I : Inst k m) (ι : Type*) where
  /-- The token visiting a position. -/
  tok : ι → Fin k
  /-- The state of a position. -/
  st : ι → Fin m
  owner_st : ∀ i, I.owner (st i) = tok i
  /-- The next position of the same token. -/
  nextP : Equiv.Perm ι
  tok_nextP : ∀ i, tok (nextP i) = tok i
  edge_nextP : ∀ i, I.edge (st i) (st (nextP i))
  /-- The next occurrence of the lock of a locked position (identity on unlocked positions). -/
  lnext : Equiv.Perm ι
  twin_lnext : ∀ i j, I.twin (st i) = some (st j) → I.twin (st i) = some (st (lnext i))
  lnext_fix : ∀ i, (∀ j, I.twin (st i) ≠ some (st j)) → lnext i = i
  twin_symm : ∀ i j, I.twin (st i) = some (st j) → I.twin (st j) = some (st i)
  /-- Each lock is one `lnext`-cycle. -/
  lock_orbit : ∀ i j, I.twin (st i) = some (st j) → lnext.SameCycle i j
  /-- The states of the frozen tokens. -/
  base : Conf k m
  /-- Frozen tokens never block a position. -/
  base_free : ∀ z, (∀ i, tok i ≠ z) → ∀ i, I.twin (st i) ≠ some (base z)

namespace PMX

variable {I : Inst k m} {ι : Type*} (P : PMX I ι)

/-- A position is locked if the twin of its state occurs at some position. -/
def Locked (i : ι) : Prop := ∃ j, I.twin (P.st i) = some (P.st j)

/-- The places: token places `inl i` and lock places `inr i` (`i` locked). -/
abbrev Pl : Type _ := ι ⊕ {i // P.Locked i}

/-- The marked graph of the pattern.  Transition `j` moves `tok j` into position `j`. -/
def net : MarkedGraph.Net ι P.Pl where
  inT := Sum.elim id (fun i => P.nextP i.1)
  outT := Sum.elim P.nextP (fun i => P.lnext i.1)

open Classical in
/-- The lock place of `i` (zero if `i` is not locked). -/
noncomputable def lockM (M : P.Pl → ℕ) (i : ι) : ℕ := if h : P.Locked i then M (.inr ⟨i, h⟩) else 0

open Classical in
/-- The configuration of a marking: participating tokens at a marked position, frozen tokens at
`base`. -/
noncomputable def cfg (M : P.Pl → ℕ) : Conf k m := fun z =>
  if h : ∃ i, P.tok i = z ∧ 1 ≤ M (.inl i) then P.st h.choose else P.base z

lemma locked_lnext (i : ι) : P.Locked (P.lnext i) ↔ P.Locked i := by
  constructor
  · intro h
    by_contra hi
    have := P.lnext_fix i (fun j hj => hi ⟨j, hj⟩)
    rw [this] at h
    exact hi h
  · rintro ⟨j, hj⟩
    exact ⟨i, P.twin_symm _ _ (P.twin_lnext i j hj)⟩

lemma lockM_of {M : P.Pl → ℕ} {i : ι} (h : P.Locked i) : P.lockM M i = M (.inr ⟨i, h⟩) := by
  simp [lockM, h]

lemma cfg_frozen {M : P.Pl → ℕ} {z : Fin k} (hz : ∀ i, P.tok i ≠ z) : P.cfg M z = P.base z := by
  unfold cfg
  split_ifs with h
  · exact absurd h.choose_spec.1 (hz _)
  · rfl

/-- Shifting an indicator sum along a permutation that preserves the index set. -/
lemma sum_perm_ite {α : Type*} [DecidableEq α] (s : Finset α) (e : Equiv.Perm α)
    (hs : ∀ i, e i ∈ s ↔ i ∈ s) (t : α) :
    ∑ i ∈ s, (if e i = t then 1 else 0 : ℕ) = ∑ i ∈ s, (if i = t then 1 else 0 : ℕ) := by
  have h1 : ∀ i, (e i = t) ↔ (i = e.symm t) := fun i => (Equiv.eq_symm_apply e).symm
  simp only [h1, Finset.sum_ite_eq']
  have := hs (e.symm t)
  rw [Equiv.apply_symm_apply] at this
  by_cases ht : t ∈ s
  · simp [ht, this.1 ht]
  · simp [ht, mt this.2 ht]

section Fire

variable [DecidableEq ι]

lemma fire_inl {M : P.Pl → ℕ} {t : ι} (hen : P.net.Enabled M t) (i : ι) :
    P.net.fire M t (.inl i) + (if P.nextP i = t then 1 else 0) =
      M (.inl i) + (if i = t then 1 else 0) :=
  P.net.fire_add hen (.inl i)

lemma fire_inr {M : P.Pl → ℕ} {t : ι} (hen : P.net.Enabled M t) {i : ι} (h : P.Locked i) :
    P.net.fire M t (.inr ⟨i, h⟩) + (if P.lnext i = t then 1 else 0) =
      M (.inr ⟨i, h⟩) + (if P.nextP i = t then 1 else 0) :=
  P.net.fire_add hen (.inr ⟨i, h⟩)

end Fire

variable [Fintype ι]

open Classical in
/-- The occurrences of the lock of `j`: the locked positions in the `lnext`-cycle of `j`. -/
noncomputable def lcls (j : ι) : Finset ι :=
  Finset.univ.filter (fun i => P.lnext.SameCycle j i ∧ P.Locked i)

lemma mem_lcls {i j : ι} : i ∈ P.lcls j ↔ P.lnext.SameCycle j i ∧ P.Locked i := by
  simp [lcls]

/-- **The invariant.**  (1) Every participating token has exactly one token on its positions.
(2) Every lock has exactly one token on its occurrences (token places plus lock places). -/
def Inv (M : P.Pl → ℕ) : Prop :=
  (∀ z, (∃ i, P.tok i = z) → ∑ i ∈ Finset.univ.filter (fun i => P.tok i = z), M (.inl i) = 1) ∧
  (∀ j, P.Locked j → ∑ i ∈ P.lcls j, (M (.inl i) + P.lockM M i) = 1)

variable {P}

lemma inl_le_one {M : P.Pl → ℕ} (hinv : P.Inv M) (i : ι) : M (.inl i) ≤ 1 := by
  have h := hinv.1 (P.tok i) ⟨i, rfl⟩
  have := Finset.single_le_sum (f := fun i => M (.inl i)) (fun _ _ => Nat.zero_le _)
    (show i ∈ Finset.univ.filter (fun i' => P.tok i' = P.tok i) by simp)
  omega

lemma marked_unique {M : P.Pl → ℕ} (hinv : P.Inv M) {i i' : ι} (ht : P.tok i' = P.tok i)
    (h1 : 1 ≤ M (.inl i)) (h2 : 1 ≤ M (.inl i')) : i' = i := by
  classical
  by_contra hne
  have h := hinv.1 (P.tok i) ⟨i, rfl⟩
  have hsub : ({i, i'} : Finset ι) ⊆ Finset.univ.filter (fun j => P.tok j = P.tok i) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [ht]
  have := Finset.sum_le_sum_of_subset (f := fun j => M (.inl j)) hsub
  rw [Finset.sum_pair (Ne.symm hne)] at this
  omega

lemma marked_exists {M : P.Pl → ℕ} (hinv : P.Inv M) {z : Fin k} (hz : ∃ i, P.tok i = z) :
    ∃ i, P.tok i = z ∧ 1 ≤ M (.inl i) := by
  have h := hinv.1 z hz
  by_contra hcon
  push Not at hcon
  have : ∑ i ∈ Finset.univ.filter (fun i => P.tok i = z), M (.inl i) = 0 :=
    Finset.sum_eq_zero (fun i hi => by have := hcon i (Finset.mem_filter.1 hi).2; omega)
  omega

lemma cfg_eq {M : P.Pl → ℕ} (hinv : P.Inv M) {i : ι} (h1 : 1 ≤ M (.inl i)) :
    P.cfg M (P.tok i) = P.st i := by
  unfold cfg
  split_ifs with h
  · rw [marked_unique hinv h.choose_spec.1 h1 h.choose_spec.2]
  · exact absurd ⟨i, rfl, h1⟩ h

variable [DecidableEq ι]

lemma tok_sum_fire {M : P.Pl → ℕ} {t : ι} (hen : P.net.Enabled M t) (z : Fin k) :
    ∑ i ∈ Finset.univ.filter (fun i => P.tok i = z), P.net.fire M t (.inl i) =
      ∑ i ∈ Finset.univ.filter (fun i => P.tok i = z), M (.inl i) := by
  have key : ∑ i ∈ Finset.univ.filter (fun i => P.tok i = z),
      (P.net.fire M t (.inl i) + (if P.nextP i = t then 1 else 0)) =
      ∑ i ∈ Finset.univ.filter (fun i => P.tok i = z), (M (.inl i) + (if i = t then 1 else 0)) :=
    Finset.sum_congr rfl (fun i _ => P.fire_inl hen i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_perm_ite _ P.nextP (fun i => by simp [P.tok_nextP])] at key
  omega

lemma lock_sum_fire {M : P.Pl → ℕ} {t : ι} (hen : P.net.Enabled M t) (j : ι) :
    ∑ i ∈ P.lcls j, (P.net.fire M t (.inl i) + P.lockM (P.net.fire M t) i) =
      ∑ i ∈ P.lcls j, (M (.inl i) + P.lockM M i) := by
  have key : ∑ i ∈ P.lcls j, ((P.net.fire M t (.inl i) + P.lockM (P.net.fire M t) i) +
      (if P.lnext i = t then 1 else 0)) =
      ∑ i ∈ P.lcls j, ((M (.inl i) + P.lockM M i) + (if i = t then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hl : P.Locked i := (P.mem_lcls.1 hi).2
    rw [P.lockM_of hl, P.lockM_of hl]
    have h1 := P.fire_inl hen i
    have h2 := P.fire_inr hen hl
    omega
  rw [Finset.sum_add_distrib (f := fun i => P.net.fire M t (.inl i) + P.lockM (P.net.fire M t) i),
    Finset.sum_add_distrib (f := fun i => M (.inl i) + P.lockM M i),
    sum_perm_ite _ P.lnext (fun i => by
      simp [mem_lcls, Equiv.Perm.sameCycle_apply_right, P.locked_lnext])] at key
  omega

/-- Firing keeps the invariant. -/
theorem inv_fire {M : P.Pl → ℕ} {t : ι} (hinv : P.Inv M) (hen : P.net.Enabled M t) :
    P.Inv (P.net.fire M t) :=
  ⟨fun z hz => by rw [tok_sum_fire hen]; exact hinv.1 z hz,
    fun j hj => by rw [lock_sum_fire hen]; exact hinv.2 j hj⟩

/-- **One step.**  Firing an enabled transition `j` keeps the invariant, and it is the MX move of
token `tok j` to state `st j`. -/
theorem pmx_step {M : P.Pl → ℕ} {j : ι} (hinv : P.Inv M) (hen : P.net.Enabled M j) :
    P.Inv (P.net.fire M j) ∧ I.CanMove (P.cfg M) (P.tok j) (P.st j) ∧
      P.cfg (P.net.fire M j) = Function.update (P.cfg M) (P.tok j) (P.st j) := by
  have hinv' := inv_fire hinv hen
  -- the predecessor position
  obtain ⟨p, hpj⟩ : ∃ p, P.nextP p = j := ⟨P.nextP.symm j, by simp⟩
  have htp : P.tok p = P.tok j := by rw [← hpj, P.tok_nextP]
  have hMp : 1 ≤ M (.inl p) := hen (.inl p) hpj
  refine ⟨hinv', ⟨?_, P.owner_st j, ?_⟩, ?_⟩
  · rw [← htp, cfg_eq hinv hMp]
    have := P.edge_nextP p
    rwa [hpj] at this
  · intro z _ htw
    by_cases hpart : ∃ i, P.tok i = z
    · -- mutual exclusion via the lock sum
      obtain ⟨i, rfl, hMi⟩ := marked_exists hinv hpart
      rw [cfg_eq hinv hMi] at htw
      have hj : P.Locked j := ⟨i, htw⟩
      obtain ⟨a, haj⟩ : ∃ a, P.lnext a = j := ⟨P.lnext.symm j, by simp⟩
      have hla : P.Locked a := (P.locked_lnext a).1 (haj ▸ hj)
      have hMa : 1 ≤ M (.inr ⟨a, hla⟩) := hen (.inr ⟨a, hla⟩) haj
      have hiO : i ∈ P.lcls j :=
        P.mem_lcls.2 ⟨P.lock_orbit _ _ htw, ⟨j, P.twin_symm _ _ htw⟩⟩
      have haO : a ∈ P.lcls j := by
        refine P.mem_lcls.2 ⟨?_, hla⟩
        rw [← Equiv.Perm.sameCycle_apply_right, haj]
      have hsum := hinv.2 j hj
      by_cases hia : i = a
      · have := Finset.single_le_sum (f := fun x => M (.inl x) + P.lockM M x)
          (fun _ _ => Nat.zero_le _) haO
        rw [P.lockM_of hla] at this
        rw [hia] at hMi
        omega
      · have hsub : ({i, a} : Finset ι) ⊆ P.lcls j := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset (f := fun x => M (.inl x) + P.lockM M x) hsub
        rw [Finset.sum_pair hia] at this
        rw [P.lockM_of hla] at this
        omega
    · have hfz : ∀ i, P.tok i ≠ z := fun i hi => hpart ⟨i, hi⟩
      rw [P.cfg_frozen hfz] at htw
      exact P.base_free z hfz j htw
  · funext z
    by_cases hz : z = P.tok j
    · subst hz
      rw [Function.update_self]
      apply cfg_eq hinv'
      have h1 := P.fire_inl hen j
      by_cases hn : P.nextP j = j
      · have hpj' : p = j := P.nextP.injective (hpj.trans hn.symm)
        rw [hpj'] at hMp
        simp only [hn, ↓reduceIte] at h1
        omega
      · simp only [hn, ↓reduceIte] at h1
        omega
    · rw [Function.update_of_ne hz]
      by_cases hpart : ∃ i, P.tok i = z
      · obtain ⟨i, rfl, hMi⟩ := marked_exists hinv hpart
        have h1 := P.fire_inl hen i
        have hij : i ≠ j := fun h => hz (by rw [h])
        have hnij : P.nextP i ≠ j := fun h => hz (by rw [← h, P.tok_nextP])
        simp only [hij, hnij, ↓reduceIte, add_zero] at h1
        rw [cfg_eq hinv hMi, cfg_eq hinv' (by omega)]
      · have hfz : ∀ i, P.tok i ≠ z := fun i hi => hpart ⟨i, hi⟩
        rw [P.cfg_frozen hfz, P.cfg_frozen hfz]

/-- The empty run. -/
lemma reach_self (c : Conf k m) : Reach I c c 0 :=
  ⟨fun _ => c, fun _ => none, 0, fun t ht => absurd ht (by omega), rfl, rfl, by simp [nMoves]⟩

/-- A single move. -/
lemma reach_move {c : Conf k m} {i : Fin k} {s : Fin m} (hc : I.CanMove c i s) :
    Reach I c (Function.update c i s) 1 := by
  refine ⟨fun t => if t = 0 then c else Function.update c i s,
    fun t => if t = 0 then some (i, s) else none, 1, ?_, by simp, by simp, ?_⟩
  · intro t ht
    have : t = 0 := by omega
    subst this
    simp only [ite_true, show (0 : ℕ) + 1 ≠ 0 by omega, ite_false]
    exact ⟨hc, trivial⟩
  · unfold nMoves; simp

/-- A firing sequence is an MX run with one move per firing, and it keeps the invariant. -/
theorem reach_inv_of_fires {M₀ M₁ : P.Pl → ℕ} {σ : List ι} (h : P.net.Fires M₀ σ M₁)
    (hinv : P.Inv M₀) : Reach I (P.cfg M₀) (P.cfg M₁) σ.length ∧ P.Inv M₁ := by
  revert hinv
  induction h with
  | nil M => exact fun hinv => ⟨reach_self _, hinv⟩
  | @cons M t σ M' hen _ ih =>
    intro hinv
    obtain ⟨hinv', hmove, hcfg⟩ := pmx_step hinv hen
    obtain ⟨hr, hinv''⟩ := ih hinv'
    refine ⟨?_, hinv''⟩
    rw [hcfg] at hr
    have := reach_trans (reach_move hmove) hr
    rwa [List.length_cons, Nat.add_comm]

/-- **Firing sequences are MX runs.**  A firing sequence `σ` from a marking satisfying the
invariant gives an MX run from `cfg M₀` to `cfg M₁` with `|σ|` moves. -/
theorem pmx_reach {M₀ M₁ : P.Pl → ℕ} {σ : List ι} (h : P.net.Fires M₀ σ M₁)
    (hinv : P.Inv M₀) : Reach I (P.cfg M₀) (P.cfg M₁) σ.length :=
  (reach_inv_of_fires h hinv).1

/-- **Realization.**  A count vector `x` with (a) a nonnegative final marking and (b) a token on
every circuit inside its support is realized by an MX run with `∑ x` moves. -/
theorem pmx_realize {M₀ : P.Pl → ℕ} (hinv : P.Inv M₀) (x : ι → ℕ)
    (ha : ∀ p, x (P.net.outT p) ≤ M₀ p + x (P.net.inT p))
    (hb : ∀ (n : ℕ) (c : Fin (n + 1) → P.Pl), P.net.IsCircuit c →
      (∀ i, 1 ≤ x (P.net.outT (c i))) → 1 ≤ MarkedGraph.Net.tok M₀ c) :
    ∃ M₁ : P.Pl → ℕ, (∀ p, M₁ p + x (P.net.outT p) = M₀ p + x (P.net.inT p)) ∧ P.Inv M₁ ∧
      Reach I (P.cfg M₀) (P.cfg M₁) (∑ t, x t) := by
  obtain ⟨σ, M₁, hf, hcnt⟩ := P.net.realizable M₀ x ha hb
  obtain ⟨hr, hinv₁⟩ := reach_inv_of_fires hf hinv
  refine ⟨M₁, fun p => ?_, hinv₁, ?_⟩
  · have := P.net.state_eq hf p
    rwa [hcnt, hcnt] at this
  · rw [MarkedGraph.Net.length_eq_sum_count σ] at hr
    simpa only [hcnt] using hr

/-- Realization with a prescribed final marking (it is determined by the state equation). -/
theorem reach_of_stateEq {M₀ M₁ : P.Pl → ℕ} (hinv : P.Inv M₀) (x : ι → ℕ)
    (ha : ∀ p, x (P.net.outT p) ≤ M₀ p + x (P.net.inT p))
    (hb : ∀ (n : ℕ) (c : Fin (n + 1) → P.Pl), P.net.IsCircuit c →
      (∀ i, 1 ≤ x (P.net.outT (c i))) → 1 ≤ MarkedGraph.Net.tok M₀ c)
    (hst : ∀ p, M₁ p + x (P.net.outT p) = M₀ p + x (P.net.inT p)) :
    Reach I (P.cfg M₀) (P.cfg M₁) (∑ t, x t) := by
  obtain ⟨M₁', hst', -, hr⟩ := pmx_realize hinv x ha hb
  have : M₁' = M₁ := funext fun p => by have := hst p; have := hst' p; omega
  rwa [this] at hr

/-! ### Cheapest runs -/

section Shortest

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L A B : ℕ}

/-- **Shortcut.**  In a cheapest run, if the pattern's configurations at `M₀` and `M₁` are the run's
configurations at times `A ≤ B`, and `x` satisfies (a), (b) and the state equation from `M₀` to
`M₁`, then the segment `[A, B)` has at most `∑ x` moves. -/
theorem pmx_shortcut (h : IsShortest I conf o L) (hAB : A ≤ B) (hBL : B ≤ L)
    {M₀ M₁ : P.Pl → ℕ} (hinv : P.Inv M₀) (h0 : P.cfg M₀ = conf A) (x : ι → ℕ)
    (ha : ∀ p, x (P.net.outT p) ≤ M₀ p + x (P.net.inT p))
    (hb : ∀ (n : ℕ) (c : Fin (n + 1) → P.Pl), P.net.IsCircuit c →
      (∀ i, 1 ≤ x (P.net.outT (c i))) → 1 ≤ MarkedGraph.Net.tok M₀ c)
    (hst : ∀ p, M₁ p + x (P.net.outT p) = M₀ p + x (P.net.inT p)) (h1 : P.cfg M₁ = conf B) :
    segMoves o A B ≤ ∑ t, x t := by
  have hr := reach_of_stateEq hinv x ha hb hst
  rw [h0, h1] at hr
  exact segMoves_le_of_reach h hAB hBL hr

omit [DecidableEq ι] in
/-- Subtracting one round: if `x ≥ 1` satisfies (a), (b) and the state equation, so does `x − 1`. -/
lemma round_sub {M₀ M₁ : P.Pl → ℕ} (x : ι → ℕ) (hx : ∀ t, 1 ≤ x t)
    (ha : ∀ p, x (P.net.outT p) ≤ M₀ p + x (P.net.inT p))
    (hb : ∀ (n : ℕ) (c : Fin (n + 1) → P.Pl), P.net.IsCircuit c →
      (∀ i, 1 ≤ x (P.net.outT (c i))) → 1 ≤ MarkedGraph.Net.tok M₀ c)
    (hst : ∀ p, M₁ p + x (P.net.outT p) = M₀ p + x (P.net.inT p)) :
    (∀ p, x (P.net.outT p) - 1 ≤ M₀ p + (x (P.net.inT p) - 1)) ∧
    (∀ (n : ℕ) (c : Fin (n + 1) → P.Pl), P.net.IsCircuit c →
      (∀ i, 1 ≤ x (P.net.outT (c i)) - 1) → 1 ≤ MarkedGraph.Net.tok M₀ c) ∧
    (∀ p, M₁ p + (x (P.net.outT p) - 1) = M₀ p + (x (P.net.inT p) - 1)) ∧
    ∑ t, (x t - 1) + Fintype.card ι = ∑ t, x t := by
  refine ⟨fun p => ?_, fun n c hc hcx => hb n c hc (fun i => by have := hcx i; omega),
    fun p => ?_, ?_⟩
  · have := ha p; have := hx (P.net.outT p); have := hx (P.net.inT p); omega
  · have := hst p; have := hx (P.net.outT p); have := hx (P.net.inT p); omega
  · rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => Nat.sub_add_cancel (hx t))

/-- **One round is never needed.**  Under the hypotheses of `pmx_shortcut`, if every transition
occurs in `x`, then the segment `[A, B)` has at most `∑ x − |ι|` moves. -/
theorem pmx_round (h : IsShortest I conf o L) (hAB : A ≤ B) (hBL : B ≤ L)
    {M₀ M₁ : P.Pl → ℕ} (hinv : P.Inv M₀) (h0 : P.cfg M₀ = conf A) (x : ι → ℕ)
    (ha : ∀ p, x (P.net.outT p) ≤ M₀ p + x (P.net.inT p))
    (hb : ∀ (n : ℕ) (c : Fin (n + 1) → P.Pl), P.net.IsCircuit c →
      (∀ i, 1 ≤ x (P.net.outT (c i))) → 1 ≤ MarkedGraph.Net.tok M₀ c)
    (hst : ∀ p, M₁ p + x (P.net.outT p) = M₀ p + x (P.net.inT p)) (h1 : P.cfg M₁ = conf B)
    (hx : ∀ t, 1 ≤ x t) : segMoves o A B + Fintype.card ι ≤ ∑ t, x t := by
  obtain ⟨ha', hb', hst', hsum⟩ := round_sub x hx ha hb hst
  have := pmx_shortcut h hAB hBL hinv h0 (fun t => x t - 1) ha' hb' hst' h1
  omega

/-- **The periodic trace lemma, fold form.**  A cheapest run never follows the pattern through a
full round: there is no firing sequence from `M₀` to `M₁` that fires every transition, matches
the run's configurations at `A ≤ B`, and is no longer than the segment `[A, B)`. -/
theorem pmx_no_round (h : IsShortest I conf o L) (hAB : A ≤ B) (hBL : B ≤ L)
    {M₀ M₁ : P.Pl → ℕ} (hinv : P.Inv M₀) (h0 : P.cfg M₀ = conf A) {σ : List ι}
    (hf : P.net.Fires M₀ σ M₁) (h1 : P.cfg M₁ = conf B) (hlen : σ.length ≤ segMoves o A B)
    (hall : ∀ t, t ∈ σ) (hne : Nonempty ι) : False := by
  obtain ⟨ha, hb⟩ := (P.net.realizable_iff M₀ (fun t => σ.count t)).1 ⟨σ, M₁, hf, fun _ => rfl⟩
  have := pmx_round h hAB hBL hinv h0 (fun t => σ.count t) ha hb (fun p => P.net.state_eq hf p)
    h1 (fun t => List.count_pos_iff.2 (hall t))
  rw [← MarkedGraph.Net.length_eq_sum_count σ] at this
  have := Fintype.card_pos_iff.2 hne
  omega

/-! ### Spliced versions: other tokens may move -/

/-- **Shortcut, spliced.**  As `pmx_shortcut`, for the moves of a token set `S` on `[A, B)` while
the other tokens may move, provided their moves never enter the twin of an `S`-token's time-`B`
state, and `cfg M₁` has `S` at time `B` and the rest at time `A`. -/
theorem pmx_shortcut_splice (h : IsShortest I conf o L) (hAB : A ≤ B) (hBL : B ≤ L)
    (S : Fin k → Prop) [DecidablePred S]
    (hnb : ∀ r, A ≤ r → r < B → ∀ i s, o r = some (i, s) → ¬ S i → ∀ w, S w →
      I.twin s ≠ some (conf B w))
    {M₀ M₁ : P.Pl → ℕ} (hinv : P.Inv M₀) (h0 : P.cfg M₀ = conf A) (x : ι → ℕ)
    (ha : ∀ p, x (P.net.outT p) ≤ M₀ p + x (P.net.inT p))
    (hb : ∀ (n : ℕ) (c : Fin (n + 1) → P.Pl), P.net.IsCircuit c →
      (∀ i, 1 ≤ x (P.net.outT (c i))) → 1 ≤ MarkedGraph.Net.tok M₀ c)
    (hst : ∀ p, M₁ p + x (P.net.outT p) = M₀ p + x (P.net.inT p))
    (h1 : P.cfg M₁ = fun z => if S z then conf B z else conf A z) :
    qMoves o S A B ≤ ∑ t, x t := by
  have hr := reach_of_stateEq hinv x ha hb hst
  rw [h0, h1] at hr
  exact qMoves_le_of_splice h S hAB hBL hnb hr

/-- **One round is never needed, spliced.** -/
theorem pmx_round_splice (h : IsShortest I conf o L) (hAB : A ≤ B) (hBL : B ≤ L)
    (S : Fin k → Prop) [DecidablePred S]
    (hnb : ∀ r, A ≤ r → r < B → ∀ i s, o r = some (i, s) → ¬ S i → ∀ w, S w →
      I.twin s ≠ some (conf B w))
    {M₀ M₁ : P.Pl → ℕ} (hinv : P.Inv M₀) (h0 : P.cfg M₀ = conf A) (x : ι → ℕ)
    (ha : ∀ p, x (P.net.outT p) ≤ M₀ p + x (P.net.inT p))
    (hb : ∀ (n : ℕ) (c : Fin (n + 1) → P.Pl), P.net.IsCircuit c →
      (∀ i, 1 ≤ x (P.net.outT (c i))) → 1 ≤ MarkedGraph.Net.tok M₀ c)
    (hst : ∀ p, M₁ p + x (P.net.outT p) = M₀ p + x (P.net.inT p))
    (h1 : P.cfg M₁ = fun z => if S z then conf B z else conf A z)
    (hx : ∀ t, 1 ≤ x t) : qMoves o S A B + Fintype.card ι ≤ ∑ t, x t := by
  obtain ⟨ha', hb', hst', hsum⟩ := round_sub x hx ha hb hst
  have := pmx_shortcut_splice h hAB hBL S hnb hinv h0 (fun t => x t - 1) ha' hb' hst' h1
  omega

/-- **The periodic trace lemma, fold form, spliced.** -/
theorem pmx_no_round_splice (h : IsShortest I conf o L) (hAB : A ≤ B) (hBL : B ≤ L)
    (S : Fin k → Prop) [DecidablePred S]
    (hnb : ∀ r, A ≤ r → r < B → ∀ i s, o r = some (i, s) → ¬ S i → ∀ w, S w →
      I.twin s ≠ some (conf B w))
    {M₀ M₁ : P.Pl → ℕ} (hinv : P.Inv M₀) (h0 : P.cfg M₀ = conf A) {σ : List ι}
    (hf : P.net.Fires M₀ σ M₁) (h1 : P.cfg M₁ = fun z => if S z then conf B z else conf A z)
    (hlen : σ.length ≤ qMoves o S A B) (hall : ∀ t, t ∈ σ) (hne : Nonempty ι) : False := by
  obtain ⟨ha, hb⟩ := (P.net.realizable_iff M₀ (fun t => σ.count t)).1 ⟨σ, M₁, hf, fun _ => rfl⟩
  have := pmx_round_splice h hAB hBL S hnb hinv h0 (fun t => σ.count t) ha hb
    (fun p => P.net.state_eq hf p) h1 (fun t => List.count_pos_iff.2 (hall t))
  rw [← MarkedGraph.Net.length_eq_sum_count σ] at this
  have := Fintype.card_pos_iff.2 hne
  omega

end Shortest

end PMX

end MX
