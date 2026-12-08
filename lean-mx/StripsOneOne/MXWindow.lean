import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# MX and the window-deletion lemma (HANDOFF.md §20, §32)

MX (HANDOFF §13) is the private-track form of STRIPS-1-1: `k` tokens, each moving on its own
states; some states are *twinned*, and a token may not enter a state whose twin is occupied.

A run is given by its configurations `conf t` (the state of every token at time `t`) and its
steps `o t`: `none` (nothing happens) or `some (i, s)` (token `i` moves to state `s`).  Its cost is
the number of moves (`nMoves`).

**Window-deletion lemma** (`window_delete`): give some tokens `z ∈ K` windows `[T₀ z, R z]` such
that `z` is on the same state at both ends.  Delete all their moves inside their windows; `z` waits
on that state.  If no remaining move during `z`'s window enters the twin of that state, the result
is again a run with the same end points, and it is cheaper as soon as one move was deleted.  So in
a cheapest run every such choice of windows is blocked (`blocked_of_shortest`).

Special case `K = {z}`: the Return lemma (`return_lemma`): between two visits of a token to a state
with moves in between, some move enters the twin of the state.
-/

namespace MX

/-- An MX instance on `k` tokens and `m` states. -/
structure Inst (k m : ℕ) where
  /-- The token that owns a state. -/
  owner : Fin m → Fin k
  /-- The twin of a state, if any. -/
  twin : Fin m → Option (Fin m)
  /-- The arcs of the tokens' digraphs. -/
  edge : Fin m → Fin m → Prop

variable {k m : ℕ}

/-- A configuration: the state of every token. -/
abbrev Conf (k m : ℕ) := Fin k → Fin m

/-- Token `i` may move to `s` in configuration `c`: an arc of `i`'s digraph, and no other token
sits on the twin of `s`. -/
def Inst.CanMove (I : Inst k m) (c : Conf k m) (i : Fin k) (s : Fin m) : Prop :=
  I.edge (c i) s ∧ I.owner s = i ∧ ∀ j, j ≠ i → I.twin s ≠ some (c j)

/-- `IsRun I conf o L`: for `t < L`, step `o t` is a stutter or an allowed move, and it leads from
`conf t` to `conf (t + 1)`. -/
def IsRun (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    Prop :=
  ∀ t < L, match o t with
    | none => conf (t + 1) = conf t
    | some (i, s) => I.CanMove (conf t) i s ∧ conf (t + 1) = Function.update (conf t) i s

open Classical in
/-- The number of moves among the first `L` steps. -/
noncomputable def nMoves (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun t => o t ≠ none)).card

/-- `c₁` is reachable from `c₀` with `N` moves. -/
def Reach (I : Inst k m) (c₀ c₁ : Conf k m) (N : ℕ) : Prop :=
  ∃ conf o L, IsRun I conf o L ∧ conf 0 = c₀ ∧ conf L = c₁ ∧ nMoves o L = N

/-- A cheapest run: no run between the same configurations uses fewer moves. -/
def IsShortest (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) :
    Prop :=
  IsRun I conf o L ∧ ∀ N, Reach I (conf 0) (conf L) N → nMoves o L ≤ N

/-! ### The window-deletion lemma -/

section Window

variable (K : Finset (Fin k)) (T₀ R : Fin k → ℕ) (conf : ℕ → Conf k m)

/-- Token `z` is parked at time `t`. -/
def Parked (z : Fin k) (t : ℕ) : Prop := z ∈ K ∧ T₀ z ≤ t ∧ t ≤ R z

open Classical in
/-- The modified configurations: parked tokens stay on their state at the start of the window. -/
noncomputable def pconf (t : ℕ) : Conf k m :=
  fun z => if Parked K T₀ R z t then conf (T₀ z) z else conf t z

open Classical in
/-- The modified steps: moves of tokens inside their windows become stutters. -/
noncomputable def pstep (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) : Option (Fin k × Fin m) :=
  match o t with
  | none => none
  | some (i, s) => if i ∈ K ∧ T₀ i ≤ t ∧ t < R i then none else some (i, s)

end Window

/-- A move changes only the moving token. -/
lemma run_other {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {j : Fin k}
    (hj : ∀ s, o t ≠ some (j, s)) : conf (t + 1) j = conf t j := by
  have := h t ht
  cases hot : o t with
  | none => rw [hot] at this; rw [this]
  | some st =>
    obtain ⟨i, s⟩ := st
    rw [hot] at this
    have hij : j ≠ i := by
      rintro rfl; exact hj s hot
    rw [this.2, Function.update_of_ne hij]

/-- At a window's end the parked state is the original one. -/
lemma pconf_eq_of_end {K : Finset (Fin k)} {T₀ R : Fin k → ℕ} {conf : ℕ → Conf k m}
    (hwin : ∀ z ∈ K, conf (R z) z = conf (T₀ z) z) {z : Fin k} {t : ℕ}
    (h : ¬ (z ∈ K ∧ T₀ z ≤ t ∧ t < R z)) : pconf K T₀ R conf t z = conf t z := by
  unfold pconf Parked
  split_ifs with hp
  · have ht : t = R z := by
      obtain ⟨hK, h1, h2⟩ := hp
      by_contra hne; exact h ⟨hK, h1, by omega⟩
    rw [ht, hwin z hp.1]
  · rfl

/-- A token that does not move keeps its modified state. -/
lemma pconf_stay {K : Finset (Fin k)} {T₀ R : Fin k → ℕ} {conf : ℕ → Conf k m}
    (hwin : ∀ z ∈ K, conf (R z) z = conf (T₀ z) z) {z : Fin k} {t : ℕ}
    (hz : conf (t + 1) z = conf t z) :
    pconf K T₀ R conf (t + 1) z = pconf K T₀ R conf t z := by
  unfold pconf Parked
  split_ifs with h1 h2 h2
  · rfl
  · have ht : T₀ z = t + 1 := by
      by_contra hne; exact h2 ⟨h1.1, by omega, by omega⟩
    rw [ht, hz]
  · have ht : t = R z := by
      by_contra hne; exact h1 ⟨h2.1, by omega, by omega⟩
    rw [hz, ht, hwin z h2.1]
  · exact hz

/-- **Window-deletion lemma.**  The modified sequence is a run with the same end points, provided
every window ends on its starting state and no remaining move inside a window enters the twin of
the parked state. -/
theorem window_delete {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (K : Finset (Fin k)) (T₀ R : Fin k → ℕ)
    (hwin : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T₀ z) z)
    (hfree : ∀ t < L, ∀ i s, o t = some (i, s) → ¬ (i ∈ K ∧ T₀ i ≤ t ∧ t < R i) →
      ∀ z ∈ K, z ≠ i → T₀ z ≤ t → t < R z → I.twin s ≠ some (conf (T₀ z) z)) :
    IsRun I (pconf K T₀ R conf) (pstep K T₀ R o) L ∧
      pconf K T₀ R conf 0 = conf 0 ∧ pconf K T₀ R conf L = conf L := by
  classical
  have hw : ∀ z ∈ K, conf (R z) z = conf (T₀ z) z := fun z hz => (hwin z hz).2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hmv := h t ht
    unfold pstep
    cases hot : o t with
    | none =>
      rw [hot] at hmv
      funext z
      exact pconf_stay hw (by rw [hmv])
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hmv
      have hoth : ∀ z, z ≠ i → conf (t + 1) z = conf t z := fun z hzi => by
        rw [hmv.2, Function.update_of_ne hzi]
      by_cases hdel : i ∈ K ∧ T₀ i ≤ t ∧ t < R i
      · simp only [hdel, and_self, ite_true]
        funext z
        by_cases hzi : z = i
        · subst hzi
          unfold pconf Parked
          rw [ite_eq_left ⟨hdel.1, by omega, by omega⟩, ite_eq_left ⟨hdel.1, hdel.2.1, by omega⟩]
        · exact pconf_stay hw (hoth z hzi)
      · simp only [hdel, ite_false]
        have hpos : pconf K T₀ R conf t i = conf t i := pconf_eq_of_end hw hdel
        refine ⟨⟨?_, hmv.1.2.1, ?_⟩, ?_⟩
        · rw [hpos]; exact hmv.1.1
        · intro j hji
          by_cases hj : j ∈ K ∧ T₀ j ≤ t ∧ t < R j
          · have : pconf K T₀ R conf t j = conf (T₀ j) j := by
              unfold pconf Parked; rw [ite_eq_left ⟨hj.1, hj.2.1, by omega⟩]
            rw [this]; exact hfree t ht i s hot hdel j hj.1 hji hj.2.1 hj.2.2
          · rw [pconf_eq_of_end hw hj]; exact hmv.1.2.2 j hji
        · funext z
          by_cases hzi : z = i
          · subst hzi
            rw [Function.update_self]
            unfold pconf Parked
            split_ifs with hp
            · have hT : T₀ z = t + 1 := by
                by_contra hne; exact hdel ⟨hp.1, by omega, by omega⟩
              rw [hT, hmv.2, Function.update_self]
            · rw [hmv.2, Function.update_self]
          · rw [Function.update_of_ne hzi]; exact pconf_stay hw (hoth z hzi)
  · funext z
    unfold pconf Parked
    split_ifs with hp
    · have : T₀ z = 0 := by omega
      rw [this]
    · rfl
  · funext z
    exact pconf_eq_of_end hw (fun hz => by have := (hwin z hz.1).1; omega)

/-- Deleting at least one move makes the run cheaper. -/
lemma nMoves_pstep_lt {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (K : Finset (Fin k))
    (T₀ R : Fin k → ℕ) {t : ℕ} (ht : t < L) {i : Fin k} {s : Fin m} (hot : o t = some (i, s))
    (hdel : i ∈ K ∧ T₀ i ≤ t ∧ t < R i) : nMoves (pstep K T₀ R o) L < nMoves o L := by
  classical
  unfold nMoves
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨t, ?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
    refine ⟨hu.1, fun hn => hu.2 ?_⟩
    unfold pstep; rw [hn]
  · simp [ht, hot]
  · simp only [Finset.mem_filter, Finset.mem_range, not_and, not_not]
    intro _; unfold pstep; rw [hot]; simp [hdel]

/-- **In a cheapest run every choice of windows is blocked**: if all windows end on their starting
state and some move lies inside a window, then a remaining move inside some window `[T₀ z, R z)`
enters the twin of `z`'s parked state. -/
theorem blocked_of_shortest {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) (K : Finset (Fin k))
    (T₀ R : Fin k → ℕ) (hwin : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T₀ z) z)
    {t₀ : ℕ} (ht₀ : t₀ < L) {i₀ : Fin k} {s₀ : Fin m} (hot₀ : o t₀ = some (i₀, s₀))
    (hdel₀ : i₀ ∈ K ∧ T₀ i₀ ≤ t₀ ∧ t₀ < R i₀) :
    ∃ t < L, ∃ i s, o t = some (i, s) ∧ ¬ (i ∈ K ∧ T₀ i ≤ t ∧ t < R i) ∧
      ∃ z ∈ K, z ≠ i ∧ T₀ z ≤ t ∧ t < R z ∧ I.twin s = some (conf (T₀ z) z) := by
  by_contra hno
  obtain ⟨hrun, h0, hL⟩ := window_delete h.1 K T₀ R hwin
    (fun t ht i s hot hd z hz hzi h1 h2 htw =>
      hno ⟨t, ht, i, s, hot, hd, z, hz, hzi, h1, h2, htw⟩)
  have := h.2 _ ⟨_, _, L, hrun, h0, hL, rfl⟩
  have := nMoves_pstep_lt (o := o) K T₀ R ht₀ hot₀ hdel₀
  omega

/-- **Return lemma (MX).**  In a cheapest run, if token `z` is on the same state at times `T < R`
and moves in between, some move in `[T, R)` enters the twin of that state. -/
theorem return_lemma {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) {z : Fin k} {T R : ℕ} (hR : R ≤ L)
    (hzR : conf R z = conf T z) {t₀ : ℕ} (h₀ : T ≤ t₀) (h₁ : t₀ < R) {s₀ : Fin m}
    (hot₀ : o t₀ = some (z, s₀)) :
    ∃ t, T ≤ t ∧ t < R ∧ ∃ i s, o t = some (i, s) ∧ I.twin s = some (conf T z) := by
  obtain ⟨t, htL, i, s, hot, _, z', hz', _, h1, h2, htw⟩ :=
    blocked_of_shortest h {z} (fun _ => T) (fun _ => R)
      (fun z' hz' => by rw [Finset.mem_singleton] at hz'; subst hz'; exact ⟨hR, hzR⟩)
      (by omega) hot₀ ⟨Finset.mem_singleton_self z, h₀, h₁⟩
  rw [Finset.mem_singleton] at hz'
  subst hz'
  exact ⟨t, h1, h2, i, s, hot, htw⟩

/-- **Closed configurations do not repeat.**  In a cheapest run, let the tokens of `K` be at the
same states at times `T₀ ≤ T₁`, with some move of a `K` token in between, and let `K` be closed: the
twin of each of these states is owned by a token of `K`.  This is impossible: park all of `K` on
`[T₀, T₁]`. -/
theorem closed_no_repeat {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) (K : Finset (Fin k)) {T₀ T₁ : ℕ} (hT₁ : T₁ ≤ L)
    (hsame : ∀ z ∈ K, conf T₁ z = conf T₀ z)
    (hclosed : ∀ z ∈ K, ∀ s, I.twin s = some (conf T₀ z) → I.owner s ∈ K)
    {t₀ : ℕ} (h₁ : T₀ ≤ t₀) (h₂ : t₀ < T₁) {i₀ : Fin k} {s₀ : Fin m}
    (hot₀ : o t₀ = some (i₀, s₀)) (hi₀ : i₀ ∈ K) : False := by
  obtain ⟨t, htL, i, s, hot, hnd, z, hz, hzi, ha, hb, htw⟩ :=
    blocked_of_shortest h K (fun _ => T₀) (fun _ => T₁) (fun z hz => ⟨hT₁, hsame z hz⟩)
      (by omega) hot₀ ⟨hi₀, h₁, h₂⟩
  have hmv := h.1 t htL
  rw [hot] at hmv
  have hiK : i ∈ K := by rw [← hmv.1.2.1]; exact hclosed z hz s htw
  exact hnd ⟨hiK, ha, hb⟩

end MX
