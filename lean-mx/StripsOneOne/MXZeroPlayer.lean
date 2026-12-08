import StripsOneOne.MXHoleProbe
import StripsOneOne.MXSlideProbe
import StripsOneOne.MXTrace

/-!
# Zero-player hole systems: steps, bounces, epochs (§47, upper-bound path, round 2)

Upper-bound side of the zero-player question raised by the determinism engine
(`MXSlideProbe.lean`): an exponential lower bound for MX is the same as a *zero-player*
(locally deterministic) hole system with an exponentially long first-occurrence time.  In the
quiet single-lock pointer regime every router is a *relay* (its `k`-th move enters adjacency
`i_k` and releases `i_{k-1}`), and every hole is a walker that follows pointers and reverses them.
This file splits a zero-player run into **epochs** (one hole travelling) separated by
**bounces** (two consecutive moves of one router), bounds the epochs, and characterises bounces.

**Formal results.**
* `BackAt`, **`SeqAt`** (zero-player at time `t`: every other legal move is a back-move);
  `seqAt_of_localDet` (HD's `LocalDet` is `SeqAt` on the reference trajectory).
* **`seq_step`** (formal D1): in a zero-player run with the return property, the move after a move
  of `j` is a *bounce* (again `j`) or a *continuation* (into the twin of the state `j` left).
* **`bounce_gap`**: a bounce `σ → a → s` of `y` needs an *intransitive triple*: arcs `σ → a`,
  `a → s` but no arc `σ → s` (else the second move was legal at the first step, i.e. a back-move).
  `no_double_return`; **`cont_of_trans`**: routers whose digraph is transitive on distinct states
  never bounce, so zero-player runs of such instances are a single epoch.
* **`fresh_partner`**: if `y` moves at `t` and again at `t' + 1` from the same state, into `s`
  twinned with a state of `z`, then `z` moved in `[t, t']`: a bounce after a call/return through
  `y` needs a partner on the far side of the excursion (the excursion closes a cycle through `y`).
* **Epochs**: `occE`, `occE_step`, `epochE` (occupied adjacencies at the start plus the
  travelling hole, `card_epochE_le`: `≤ |T| + 1`), **`cont_occ`** (during consecutive
  continuations the occupied adjacencies stay in `epochE`), `quiet_core_E` (`hole_quiet_core` with
  `E` covering only occupied adjacencies and a feedback certificate on `E`), **`epoch_bound`**: an
  epoch of a deletion-free single-lock run has at most `(|T| + 1) · k ^ |F|` moves, `F` a feedback
  set of the epoch graph.
* **Assembly**: `seg_count` (segments between breaks), **`zp_length`**: a zero-player run whose
  continuation windows have `≤ M` moves has `≤ (B + 1) · M` moves, `B` the number of bounces.

**Paper (ro/sec47/paths.md, UB-5, UB-6).**  For `T` = the component of the travelling hole the
epoch graph has `|T| + 1` edges and cyclomatic number two, so `|F| ≤ 2` and a zero-player cheapest
run has at most `(B + 1)(k + 1) k²` moves.  *Island picture*: the pointer graph splits into
unicyclic islands; between bounces the hole ping-pongs between two cycles of its *arena* (other
islands frozen, strictly periodic, so a block comes within one period); a bounce at `y` (control
from `a`, blocked at `p`, parked hole from `z`) re-points `y : p → z`, pulling `z`'s island into the
arena and pushing the part behind `p` out, with the new parked hole `{y, p}` on its boundary.  The
parked holes are slow walkers with the same relay rule, each slow hop catalysed by the fast hole.
The star/3-cycle ladder (HD-3) passes a hole from one level to the next at most once in zero-player
mode.  **Open**: bound the number of bounces, i.e. show that slow levels cannot nest (a potential
on pointer graphs and cycle orientations), or build two nested slow levels.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### The zero-player condition on a run -/

section Seq

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- `(i, s)` is a *back-move* at time `t`: `i` sat on `s` at some time `a ≤ t` and no move in
`[a, t)` entered a state whose twin is `s`. -/
def BackAt (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (t : ℕ)
    (i : Fin k) (s : Fin m) : Prop :=
  ∃ a ≤ t, conf a i = s ∧ ∀ t', a ≤ t' → t' < t → ∀ j x, o t' = some (j, x) → I.twin x ≠ some s

/-- **Zero-player at time `t`**: every legal move at `conf t` other than the one taken is a
back-move.  This is `LocalDet` read on a run (`seqAt_of_localDet`). -/
def SeqAt (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) :
    Prop :=
  ∀ i s, I.CanMove (conf t) i s → o t ≠ some (i, s) → BackAt I conf o t i s

/-- The reference trajectory of the determinism engine is zero-player wherever it is locally
deterministic. -/
theorem seqAt_of_localDet {c₀ : Conf k m} {ref : ℕ → Fin k × Fin m} {j : ℕ}
    (hd : LocalDet I c₀ ref j) : SeqAt I (refConf c₀ ref) (fun t => some (ref t)) j := by
  intro i s hcan hne
  obtain ⟨j', hj', e, hno⟩ := hd i s hcan (fun h => hne (by rw [h]))
  refine ⟨j', hj', e, ?_⟩
  intro t' h1 h2 j x hx
  have hr : ref t' = (j, x) := Option.some.inj hx
  have := hno t' h1 h2
  rw [hr] at this
  exact this

/-- **Sequential step (formal D1).**  In a zero-player run with the return property, the move
after a move of `j` is either again a move of `j` (a *bounce*) or a move into the twin of the
state `j` just left (a *continuation*: the hole released by `j` travels on). -/
theorem seq_step (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {t : ℕ} (htL : t + 1 < L) (hseq : SeqAt I conf o t) {j i : Fin k} {x s : Fin m}
    (hot : o t = some (j, x)) (hot' : o (t + 1) = some (i, s)) :
    i = j ∨ I.twin s = some (conf t j) := by
  have hstep := h (t + 1) htL
  rw [hot'] at hstep
  have hnew := hstep.1
  by_cases hold : I.CanMove (conf t) i s
  · by_cases heq : o t = some (i, s)
    · rw [hot] at heq
      left
      exact ((Prod.mk.inj (Option.some.inj heq)).1).symm
    · obtain ⟨a, hat, ha, hno⟩ := hseq i s hold heq
      by_cases hij : i = j
      · exact Or.inl hij
      exfalso
      refine back_move_false h hret (a := a) (t := t + 1) (by omega) htL ha hot' ?_
      intro t' h1 h2 j' y hy hty
      rcases Nat.lt_or_ge t' t with hlt | hge
      · exact hno t' h1 hlt j' y hy hty
      · have ht' : t' = t := by omega
        subst ht'
        rw [hot] at hy
        obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hy)
        subst e1; subst e2
        have hjx : conf (t' + 1) j = x := conf_succ_mover h (by omega) hot
        exact hnew.2.2 j (Ne.symm hij) (by rw [hI _ _ hty, hjx])
  · exact enable_new h (by omega) hot hnew hold

/-- **Bounces need an intransitive triple.**  If a token `y` moves twice in a row in a
zero-player run with the return property (`σ → a → s`, the second move landing elsewhere than
the first and `a` not free), then `D_y` has no arc `σ → s`: otherwise the move into `s` would
already have been legal at the first step, hence a back-move, and a back-move is never taken. -/
theorem bounce_gap (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {t : ℕ} (htL : t + 1 < L) (hseq : SeqAt I conf o t) {y : Fin k} {a s : Fin m}
    (hot : o t = some (y, a)) (hot' : o (t + 1) = some (y, s)) (hsa : s ≠ a)
    (hfree : ¬ FreeSt I a) : ¬ I.edge (conf t y) s := by
  intro hed
  have hstep := h (t + 1) htL
  rw [hot'] at hstep
  have hcan : I.CanMove (conf t) y s := by
    refine ⟨hed, hstep.1.2.1, ?_⟩
    intro j hj
    have hc := hstep.1.2.2 j hj
    rwa [conf_succ_other h (by omega) (fun s' e => hj (by
      rw [hot] at e; exact ((Prod.mk.inj (Option.some.inj e)).1).symm))] at hc
  have hne : o t ≠ some (y, s) := by
    rw [hot]; intro e; exact hsa ((Prod.mk.inj (Option.some.inj e)).2).symm
  obtain ⟨a₀, ha₀, e₀, hno⟩ := hseq y s hcan hne
  refine back_move_false h hret (a := a₀) (t := t + 1) (by omega) htL e₀ hot' ?_
  intro t' h1 h2 j' z hz htz
  rcases Nat.lt_or_ge t' t with hlt | hge
  · exact hno t' h1 hlt j' z hz htz
  · have ht' : t' = t := by omega
    subst ht'
    rw [hot] at hz
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hz)
    subst e1; subst e2
    -- `twin a = some s` with both states of `y`: `a` would be free
    apply hfree
    intro s' hs'
    rw [htz] at hs'
    rw [← Option.some.inj hs', owner_mover h (by omega) hot']
    exact (owner_mover h (by omega) hot).symm

/-- **Fresh partner.**  Let `y` move at time `t` (from state `σ = conf t y`) and again at time
`t' + 1 > t` from the same state `σ`, now into `s ≠` its target at `t`, where `s` is twinned
with a state `x` of another token `z`.  In a zero-player run with the return property, `z` moved
during `[t, t']`.  (If `z` sat on `x` at time `t`, it must have left; otherwise the move into `s`
was legal at `t`, hence a back-move, and `z`'s entry into `x` in between is what makes it
forward again.)  So a bounce after a call/return through `y` needs a partner on the far side of
the excursion: the excursion and `y` close a cycle. -/
theorem fresh_partner (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {t t' : ℕ} (htt : t ≤ t') (htL : t' + 1 < L) (hseq : SeqAt I conf o t)
    (hown : ∀ j, I.owner (conf t j) = j)
    {y : Fin k} {a s x : Fin m} (hot : o t = some (y, a)) (hsame : conf (t' + 1) y = conf t y)
    (hot' : o (t' + 1) = some (y, s)) (hsa : s ≠ a) (htw : I.twin s = some x)
    (hxy : I.owner x ≠ y) :
    ∃ τ, t ≤ τ ∧ τ ≤ t' ∧ ∃ s', o τ = some (I.owner x, s') := by
  by_contra hno
  push Not at hno
  set z := I.owner x with hz
  have hstep := h (t' + 1) htL
  rw [hot'] at hstep
  have hzc : conf (t' + 1) z = conf t z :=
    conf_const h (by omega) (by omega) (fun τ h1 h2 s' => hno τ h1 (by omega) s')
  by_cases hzx : conf t z = x
  · exact hstep.1.2.2 z hxy (by rw [htw, hzc, hzx])
  · have hcan : I.CanMove (conf t) y s := by
      refine ⟨by rw [← hsame]; exact hstep.1.1, hstep.1.2.1, ?_⟩
      intro j hj e
      rw [htw] at e
      have hjx : conf t j = x := (Option.some.inj e).symm
      have hjz : j = z := by rw [hz, ← hjx, hown j]
      subst hjz
      exact hzx hjx
    have hne : o t ≠ some (y, s) := by
      rw [hot]; intro e; exact hsa ((Prod.mk.inj (Option.some.inj e)).2).symm
    obtain ⟨a₀, ha₀, e₀, hno₀⟩ := hseq y s hcan hne
    refine back_move_false h hret (a := a₀) (t := t' + 1) (by omega) htL e₀ hot' ?_
    intro τ h1 h2 j w hw htw'
    rcases Nat.lt_or_ge τ t with hlt | hge
    · exact hno₀ τ h1 hlt j w hw htw'
    · have hwx : w = x := by
        have e := hI _ _ htw'
        rw [htw] at e
        exact (Option.some.inj e).symm
      subst hwx
      have hjz : j = z := by rw [hz, owner_mover h (by omega) hw]
      subst hjz
      exact hno τ hge (by omega) w hw

/-- In a run with the return property a token never moves twice in a row back to where it was, nor
"moves" onto its own state. -/
lemma no_double_return (h : IsRun I conf o L) (hret : RetProp I conf o L) {t : ℕ}
    (htL : t + 1 < L) {y : Fin k} {a s : Fin m} (hot : o t = some (y, a))
    (hot' : o (t + 1) = some (y, s)) : s ≠ conf t y ∧ s ≠ a := by
  have hc₁ : conf (t + 1) y = a := conf_succ_mover h (by omega) hot
  have hc₂ : conf (t + 1 + 1) y = s := conf_succ_mover h (by omega) hot'
  constructor
  · intro e
    obtain ⟨τ, h1, h2, i, x, hτ, hiy, -⟩ :=
      hret y t (t + 2) (by omega) (by rw [show t + 2 = t + 1 + 1 by omega, hc₂, e]) t le_rfl
        (by omega) a hot
    rcases Nat.lt_or_ge τ (t + 1) with hlt | hge
    · have : τ = t := by omega
      subst this; rw [hot] at hτ
      exact hiy ((Prod.mk.inj (Option.some.inj hτ)).1).symm
    · have : τ = t + 1 := by omega
      subst this; rw [hot'] at hτ
      exact hiy ((Prod.mk.inj (Option.some.inj hτ)).1).symm
  · intro e
    obtain ⟨τ, h1, h2, i, x, hτ, hiy, -⟩ :=
      hret y (t + 1) (t + 1 + 1) (by omega) (by rw [hc₂, hc₁, e]) (t + 1) le_rfl
        (by omega) s hot'
    have : τ = t + 1 := by omega
    subst this; rw [hot'] at hτ
    exact hiy ((Prod.mk.inj (Option.some.inj hτ)).1).symm

/-- **Transitive routers never bounce.**  If the digraph of the mover is transitive on distinct
states, then in a zero-player run with the return property the move after a move of `j` (onto a
non-free state) is a continuation: it enters the twin of the state `j` left.  So a zero-player
run of such an instance is a single epoch (one travelling hole), bounded by `epoch_bound`. -/
theorem cont_of_trans (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {t : ℕ} (htL : t + 1 < L) (hseq : SeqAt I conf o t) {j i : Fin k} {x s : Fin m}
    (hot : o t = some (j, x)) (hot' : o (t + 1) = some (i, s)) (hfree : ¬ FreeSt I x)
    (hown : I.owner (conf t j) = j)
    (htrans : ∀ σ a b, I.owner σ = j → I.edge σ a → I.edge a b → b ≠ σ → I.edge σ b) :
    I.twin s = some (conf t j) := by
  rcases seq_step hI h hret htL hseq hot hot' with hij | hc
  · exfalso
    subst hij
    obtain ⟨hne₁, hne₂⟩ := no_double_return h hret htL hot hot'
    have hst := h t (by omega)
    rw [hot] at hst
    have hst' := h (t + 1) htL
    rw [hot'] at hst'
    have hed₂ : I.edge x s := by
      have := hst'.1.1; rwa [conf_succ_mover h (by omega) hot] at this
    exact bounce_gap h hret htL hseq hot hot' hne₂ hfree (htrans _ _ _ hown hst.1.1 hed₂ hne₁)
  · exact hc

end Seq

/-! ### Epochs: a single travelling hole -/

section Epoch

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
/-- The adjacencies occupied by the tokens of `T` in configuration `c`. -/
noncomputable def occE (I : Inst k m) (c : Conf k m) (T : Finset (Fin k)) :
    Finset (Sym2 (Fin k)) :=
  T.image (fun z => s(z, holeTg I c z))

lemma card_occE_le (I : Inst k m) (c : Conf k m) (T : Finset (Fin k)) :
    (occE I c T).card ≤ T.card := by
  classical
  unfold occE
  exact Finset.card_image_le

/-- One move changes the occupied adjacencies only at the mover: the new set is contained in the
old one plus the adjacency the mover now occupies. -/
lemma occE_step (h : IsRun I conf o L) {t : ℕ} (htL : t < L) {z : Fin k} {s : Fin m}
    (hot : o t = some (z, s)) (T : Finset (Fin k)) :
    occE I (conf (t + 1)) T ⊆ insert (s(z, holeTg I (conf (t + 1)) z)) (occE I (conf t) T) := by
  classical
  intro e he
  unfold occE at he
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
  by_cases hwz : w = z
  · subst hwz; exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    have hc : conf (t + 1) w = conf t w := conf_succ_other h htL (fun s' e => hwz (by
      rw [hot] at e; exact ((Prod.mk.inj (Option.some.inj e)).1).symm))
    have : holeTg I (conf (t + 1)) w = holeTg I (conf t) w := by
      unfold holeTg; rw [hc]
    rw [this]
    unfold occE
    exact Finset.mem_image_of_mem _ hw

/-- The adjacency set of an epoch starting at `p` with mover `z₀`: the occupied adjacencies of
`T` at `p` plus the adjacency `z₀` enters at `p` (the travelling hole). -/
noncomputable def epochE (I : Inst k m) (conf : ℕ → Conf k m) (T : Finset (Fin k)) (p : ℕ)
    (z₀ : Fin k) : Finset (Sym2 (Fin k)) :=
  by classical exact insert (s(z₀, holeTg I (conf (p + 1)) z₀)) (occE I (conf p) T)

lemma card_epochE_le (I : Inst k m) (conf : ℕ → Conf k m) (T : Finset (Fin k)) (p : ℕ)
    (z₀ : Fin k) : (epochE I conf T p z₀).card ≤ T.card + 1 := by
  classical
  unfold epochE
  exact (Finset.card_insert_le _ _).trans (by have := card_occE_le I (conf p) T; omega)

/-- **Epoch invariance.**  Let every step of `[p, q)` be a move of a `T`-token `mv t`, each move
after the first a *continuation* (it enters the twin of the state the previous mover left).  Then
throughout `[p, q]` the occupied adjacencies of `T` stay inside `epochE` (at most `|T| + 1`
adjacencies): the set "occupied adjacencies plus the travelling hole" is invariant. -/
theorem cont_occ (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ} (hqL : q ≤ L)
    (T : Finset (Fin k)) (mv : ℕ → Fin k)
    (hmv : ∀ t, p ≤ t → t < q → ∃ s, o t = some (mv t, s))
    (hT : ∀ t, p ≤ t → t < q → mv t ∈ T)
    (hcont : ∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
      I.twin s = some (conf t (mv t))) :
    ∀ t, p ≤ t → t ≤ q → occE I (conf t) T ⊆ epochE I conf T p (mv p) := by
  classical
  set E := epochE I conf T p (mv p) with hE
  -- the invariant on `[p, q)`
  have inv : ∀ t, p ≤ t → t < q →
      occE I (conf t) T ⊆ E ∧ s(mv t, holeTg I (conf (t + 1)) (mv t)) ∈ E := by
    intro t hpt
    induction t, hpt using Nat.le_induction with
    | base =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [hE]; unfold epochE; exact Finset.subset_insert _ _
      · rw [hE]; unfold epochE; exact Finset.mem_insert_self _ _
    | succ t hpt ih =>
      intro htq
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨s₀, hot₀⟩ := hmv t hpt (by omega)
      obtain ⟨s₁, hot₁⟩ := hmv (t + 1) (by omega) htq
      refine ⟨?_, ?_⟩
      · exact (occE_step h (by omega) hot₀ T).trans (Finset.insert_subset ih2 ih1)
      · have htw : I.twin s₁ = some (conf t (mv t)) := hcont t hpt htq _ _ hot₁
        have hc₁ : conf (t + 1 + 1) (mv (t + 1)) = s₁ := conf_succ_mover h (by omega) hot₁
        have hg₁ : holeTg I (conf (t + 1 + 1)) (mv (t + 1)) = mv t := by
          rw [holeTg_eq (by rw [hc₁]; exact htw), hown t (by omega)]
        have htw' : I.twin (conf t (mv t)) = some s₁ := hI _ _ htw
        have hg₀ : holeTg I (conf t) (mv t) = mv (t + 1) := by
          rw [holeTg_eq htw', owner_mover h (by omega) hot₁]
        rw [hg₁]
        apply ih1
        unfold occE
        rw [Finset.mem_image]
        exact ⟨mv t, hT t hpt (by omega), by rw [hg₀, Sym2.eq_swap]⟩
  intro t hpt htq
  rcases Nat.lt_or_ge t q with hlt | hge
  · exact (inv t hpt hlt).1
  · have htq' : t = q := by omega
    subst htq'
    rcases Nat.eq_or_lt_of_le hpt with e | hlt
    · subst e; rw [hE]; unfold epochE; exact Finset.subset_insert _ _
    · obtain ⟨i1, i2⟩ := inv (t - 1) (by omega) (by omega)
      obtain ⟨s₀, hot₀⟩ := hmv (t - 1) (by omega) (by omega)
      have := occE_step h (by omega) hot₀ T
      rw [show t - 1 + 1 = t by omega] at this i2
      exact this.trans (Finset.insert_subset i2 i1)

/-- **Quiet core with a restricted adjacency set.**  As `hole_quiet_core`, but `E` only has to
contain the adjacencies the `T`-tokens actually occupy during the window, and the feedback
certificate only refers to adjacencies in `E`. -/
theorem quiet_core_E (hS : EarSingleLock I) (hd : DelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {p q : ℕ} (hqL : q ≤ L) (T F : Finset (Fin k)) (E : Finset (Sym2 (Fin k))) (ρ : Fin k → ℕ)
    (hnf : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, ¬ FreeSt I (conf t z))
    (hnp : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, ¬ InPair I (conf t) z)
    (hstat : ∀ t, p ≤ t → t ≤ q → ∀ z, z ∉ T → conf t z = conf p z)
    (hE : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, s(z, holeTg I (conf t) z) ∈ E)
    (hcert : ∀ z ∈ T, z ∉ F → ∀ w₁ ∈ T, w₁ ∉ F → ∀ w₂ ∈ T, w₂ ∉ F → w₁ ≠ z → w₂ ≠ z →
      s(z, w₁) ∈ E → s(z, w₂) ∈ E → ρ w₁ ≤ ρ z → ρ w₂ ≤ ρ z → w₁ = w₂) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ E.card.choose T.card * k ^ F.card := by
  classical
  have hpt : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, ∃ s', I.twin (conf t z) = some s' ∧
      I.owner s' ≠ z ∧ holeTg I (conf t) z = I.owner s' := by
    intro t h1 h2 z hz
    obtain ⟨s', htw, hne⟩ := not_freeSt (hnf t h1 h2 z hz)
    rw [hown t (by omega) z] at hne
    exact ⟨s', htw, hne, holeTg_eq htw⟩
  have hEP : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, EarPts I (conf t) z (holeTg I (conf t) z) := by
    intro t h1 h2 z hz
    obtain ⟨s', htw, -, he⟩ := hpt t h1 h2 z hz
    exact ⟨s', htw, he.symm⟩
  have hnwP : ∀ t, p ≤ t → t ≤ q → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → EarPts I (conf t) a b →
      ¬ EarPts I (conf t) b a := by
    intro t h1 h2 a ha b _ hab ⟨s₁, h₁, e₁⟩ ⟨s₂, h₂, e₂⟩
    exact hnp t h1 h2 a ha ⟨b, Ne.symm hab, mem_bstates.2 ⟨hown t (by omega) a, s₁, h₁, e₁⟩,
      mem_bstates.2 ⟨hown t (by omega) b, s₂, h₂, e₂⟩⟩
  have hnwT : ∀ t, p ≤ t → t ≤ q → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → holeTg I (conf t) a = b →
      holeTg I (conf t) b ≠ a := by
    intro t h1 h2 a ha b hb hab e1 e2
    have p1 := hEP t h1 h2 a ha
    have p2 := hEP t h1 h2 b hb
    rw [e1] at p1; rw [e2] at p2
    exact hnwP t h1 h2 a ha b hb hab p1 p2
  set key : ℕ → Finset (Sym2 (Fin k)) × (Fin k → Fin k) := fun t =>
    (T.image (fun z => s(z, holeTg I (conf t) z)),
      fun z => if z ∈ F then holeTg I (conf t) z else z) with hkey
  set Cod := (E.powersetCard T.card) ×ˢ
    (Fintype.piFinset (fun z : Fin k => if z ∈ F then (Finset.univ : Finset (Fin k)) else {z}))
    with hCod
  have hmem : ∀ t, p ≤ t → t ≤ q → key t ∈ Cod := by
    intro t h1 h2
    refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact hE t h1 h2 z hz
    · exact Finset.card_image_of_injOn (ear_pair_injOn I (conf t) T _ (hEP t h1 h2)
        (hnwP t h1 h2))
    · rw [Fintype.mem_piFinset]
      intro z
      by_cases hz : z ∈ F <;> simp [hkey, hz]
  have hdet : ∀ t₁ t₂, p ≤ t₁ → t₁ ≤ q → p ≤ t₂ → t₂ ≤ q → key t₁ = key t₂ →
      conf t₁ = conf t₂ := by
    intro t₁ t₂ a1 b1 a2 b2 he
    rw [hkey, Prod.mk.injEq] at he
    obtain ⟨himg, hFf⟩ := he
    have hF : ∀ z ∈ F, holeTg I (conf t₁) z = holeTg I (conf t₂) z := by
      intro z hz
      have := congrFun hFf z
      simpa [hz] using this
    have hall := fvs_rigid (adj := fun a b => s(a, b) ∈ E) hcert (hE t₁ a1 b1) (hE t₂ a2 b2)
      himg (hnwT t₁ a1 b1) (hnwT t₂ a2 b2) hF
    funext z
    by_cases hz : z ∈ T
    · obtain ⟨s₁, h₁, -, e₁⟩ := hpt t₁ a1 b1 z hz
      obtain ⟨s₂, h₂, -, e₂⟩ := hpt t₂ a2 b2 z hz
      exact hS _ _ _ _ h₁ h₂ (by rw [hown t₁ (by omega), hown t₂ (by omega)])
        (by rw [← e₁, ← e₂]; exact hall z hz)
    · rw [hstat t₁ a1 b1 z hz, hstat t₂ a2 b2 z hz]
  calc ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ Cod.card := by
        apply Finset.card_le_card_of_injOn (fun t => key (t + 1))
        · intro t ht
          rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at ht
          exact hmem (t + 1) (by omega) (by omega)
        · intro a ha b hb hab
          rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at ha hb
          have hc := hdet (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) hab
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact ear_conf_ne hd (a := a + 1) (b := b + 1) (by omega) (by omega) (t₀ := b)
              (by omega) (by omega) hb.2 hc.symm
          · exact ear_conf_ne hd (a := b + 1) (b := a + 1) (by omega) (by omega) (t₀ := a)
              (by omega) (by omega) ha.2 hc
    _ = E.card.choose T.card * k ^ F.card := by
        rw [hCod, Finset.card_product, Finset.card_powersetCard, card_piFinset_F]

/-- **Epoch bound.**  In a deletion-free single-lock run (e.g. a cheapest run), a window `[p, q)`
of consecutive continuation moves of `T`-tokens (one hole travelling; outsiders idle, no free
states, no walls) has at most `(|T| + 1) · k ^ |F|` moves, where `F` is a feedback set of the
graph spanned by the occupied adjacencies and the travelling hole (`epochE`).  For the component
of the travelling hole this graph has cyclomatic number two, so `|F| ≤ 2`. -/
theorem epoch_bound (hI : I.SymmTwin) (hS : EarSingleLock I) (hd : DelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ} (hqL : q ≤ L)
    (T F : Finset (Fin k)) (ρ : Fin k → ℕ) (mv : ℕ → Fin k)
    (hmv : ∀ t, p ≤ t → t < q → ∃ s, o t = some (mv t, s))
    (hT : ∀ t, p ≤ t → t < q → mv t ∈ T)
    (hcont : ∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
      I.twin s = some (conf t (mv t)))
    (hnf : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, ¬ FreeSt I (conf t z))
    (hnp : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, ¬ InPair I (conf t) z)
    (hstat : ∀ t, p ≤ t → t ≤ q → ∀ z, z ∉ T → conf t z = conf p z)
    (hcert : ∀ z ∈ T, z ∉ F → ∀ w₁ ∈ T, w₁ ∉ F → ∀ w₂ ∈ T, w₂ ∉ F → w₁ ≠ z → w₂ ≠ z →
      s(z, w₁) ∈ epochE I conf T p (mv p) → s(z, w₂) ∈ epochE I conf T p (mv p) →
      ρ w₁ ≤ ρ z → ρ w₂ ≤ ρ z → w₁ = w₂) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ (T.card + 1) * k ^ F.card := by
  classical
  have hocc := cont_occ hI hd.1 hown hqL T mv hmv hT hcont
  have hE : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, s(z, holeTg I (conf t) z) ∈ epochE I conf T p (mv p) :=
    fun t h1 h2 z hz => hocc t h1 h2 (by unfold occE; exact Finset.mem_image_of_mem _ hz)
  refine (quiet_core_E hS hd hown hqL T F _ ρ hnf hnp hstat hE hcert).trans ?_
  exact Nat.mul_le_mul_right _ (choose_le_succ (card_epochE_le I conf T p (mv p)))

end Epoch

/-! ### Assembly: length ≤ (bounces + 1) · epoch bound -/

section Assembly

/-- **Segment counting.**  If every window `[p, q) ⊆ [0, L)` without an internal break has length
`≤ M`, then `L ≤ (#breaks + 1) · M`, counting the breaks `t < L - 1` (a break separates `t` and
`t + 1`). -/
lemma seg_count (brk : ℕ → Prop) [DecidablePred brk] (M L : ℕ)
    (hseg : ∀ p q, p ≤ q → q ≤ L → (∀ t, p ≤ t → t + 1 < q → ¬ brk t) → q - p ≤ M) :
    ∀ n, n ≤ L → n ≤ (((Finset.range (n - 1)).filter brk).card + 1) * M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnL
    set S := (Finset.range (n - 1)).filter brk with hS
    by_cases hne : S.Nonempty
    · set t₀ := S.max' hne with ht₀
      have ht₀S : t₀ ∈ S := Finset.max'_mem S hne
      rw [hS, Finset.mem_filter, Finset.mem_range] at ht₀S
      have htail : n - (t₀ + 1) ≤ M := by
        refine hseg (t₀ + 1) n (by omega) hnL ?_
        intro t h1 h2 hb
        have : t ∈ S := by rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hb⟩
        have := Finset.le_max' S t this
        omega
      have hpre := ih (t₀ + 1) (by omega) (by omega)
      have hcard : S = insert t₀ ((Finset.range t₀).filter brk) := by
        ext t
        rw [Finset.mem_insert, hS, Finset.mem_filter, Finset.mem_filter, Finset.mem_range,
          Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge t t₀ with hlt | hge
          · exact Or.inr ⟨hlt, h2⟩
          · left
            have : t ∈ S := by rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨h1, h2⟩
            have := Finset.le_max' S t this
            omega
        · rintro (e | ⟨h1, h2⟩)
          · subst e; exact ht₀S
          · exact ⟨by omega, h2⟩
      have hc : S.card = ((Finset.range t₀).filter brk).card + 1 := by
        rw [hcard, Finset.card_insert_of_notMem (by simp)]
      rw [show t₀ + 1 - 1 = t₀ by omega] at hpre
      rw [hc]
      have e : (((Finset.range t₀).filter brk).card + 1 + 1) * M =
          (((Finset.range t₀).filter brk).card + 1) * M + M := Nat.succ_mul _ _
      rw [e]
      generalize (((Finset.range t₀).filter brk).card + 1) * M = A at hpre ⊢
      omega
    · have hS0 : S.card = 0 := by
        rw [Finset.card_eq_zero]; exact Finset.not_nonempty_iff_eq_empty.1 hne
      rw [hS0]
      have := hseg 0 n (by omega) hnL (by
        intro t _ h2 hb
        exact hne ⟨t, by rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hb⟩⟩)
      omega

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Zero-player length = bounces × epochs.**  Let a run with the return property be zero-player
at every step, every step a move (of `mv t`).  If every window of consecutive continuations has
at most `M` moves (e.g. `M = (k + 1) · k²` by `epoch_bound`), then the run has at most
`(B + 1) · M` moves, `B` the number of *bounces* (`t` with `mv (t + 1) = mv t`). -/
theorem zp_length (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) (M : ℕ)
    (hep : ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ M) :
    L ≤ (((Finset.range (L - 1)).filter (fun t => mv (t + 1) = mv t)).card + 1) * M := by
  classical
  refine seg_count (fun t => mv (t + 1) = mv t) M L ?_ L le_rfl
  intro p q hpq hqL hnb
  refine hep p q hpq hqL ?_
  intro t h1 h2 i s hot'
  obtain ⟨s₀, hot⟩ := hmv t (by omega)
  have hi : i = mv (t + 1) := by
    obtain ⟨s₁, hot₁⟩ := hmv (t + 1) (by omega)
    rw [hot₁] at hot'
    exact ((Prod.mk.inj (Option.some.inj hot')).1).symm
  rcases seq_step hI h hret (by omega) (hseq t (by omega)) hot hot' with e | hc
  · exact absurd (hi ▸ e) (hnb t h1 h2)
  · exact hc

end Assembly

end ZeroPlayer
end MX
