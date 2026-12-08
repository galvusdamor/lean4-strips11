import StripsOneOne.MXUntouched

/-!
# Zero-player MX is polynomial for all instances: parallel locks and free states (§47, HD round 12)

Hardness side, round 12.  Task: the zero-player (`det_exact`) route to hardness was closed in
`MXUntouched.lean` only for single locks without free states (`zp_dist_poly`).  Test the two
remaining zero-player extensions — (A) parallel locks (several twin pairs between two tokens; *stays*
move between states twinned to the same neighbour) and (B) free states (no twin) — by re-running the
confinement argument.  **Result: confinement survives both, and it yields a direct polynomial count
that needs none of the window machinery.  There is no exponential zero-player family for any MX
instance; `det_exact` cannot give hardness.**

*Why confinement survives.*  `first_fresh`, `no_fresh`, `confined` (MXUntouched) were proved without
`EarSingleLock` and without excluding free states: after the first bounce every router outside the
trio `{v₁, p₀, x₁}` only re-holds states of the first epoch, for every MX instance.  The single-lock
route then counted imports per fresh-free window by token *pairs* (`entA`, `holeTg`), which breaks
with bundles (trio–trio locks are unboundedly many).  Here the count is done once, globally, on
*locks* `{s, twin s}`.

**Formal results** (namespace `MX.Parallel`, no `sorry`, standard axioms).
* *Locks.*  `lk` (the lock of a state), `lk_of`, `lk_twin`, `twin_of_lk_eq`.
* *Lock-level rigidity.*  `lock_step`, **`lock_rigid`**: two wall-free configurations occupying the
  same locks and agreeing on `F` coincide on `T` if every router of `T \ F` has at most one lock to
  an earlier router (potential certificate counting *locks*, so 2-cycles through parallel locks are
  handled).  `eLk`, **`lk_count`** (routers with ≥ 2 earlier locks are at most `|E| + |U| - |T|`),
  `cert_of_le_one`.
* *Walls.*  `wall_last`, **`wall_frozen`** (a router in a wall at `t` has not moved before `t`; any
  locks, free states).  `not_free_of`.
* **`inj_count`** (abstract): an injective run of moves (owners, symmetric twins, return property;
  any locks, free states, walls) with a continuation epoch `[0, B)` and a set `R` of `≤ r` routers
  outside which every router re-holds only states of times `≤ B` has
  `L + 1 ≤ (k + 1)(k + 2)^(r + 2)(m + 1)^(r + 3)`.  Proof: the first-epoch movers `M` live on their
  initial locks plus `h₀` (`≤ |M| + 1` locks); movers outside `R ∪ {mv 0}` are never walled nor on a
  free state (free states are entered in the epoch only at time `0`, never re-entered by RetProp);
  first-move order gives every mover but `mv 0` an earlier lock, so `≤ 2` closing routers; the key
  (movers so far, occupied locks, states on `R ∪ closing ∪ {mv 0}`) is injective.
* **`zp_len`**: injective zero-player runs of ANY MX instance have `L + 1 ≤ zpB k m =
  (k + 1)(k + 2)^5 (m + 1)^6` (`r = 3`: the trio, via `confined`).
* **`zp_dist_general`**: along every zero-player trajectory of any MX instance (parallel locks, free
  states, walls, arbitrary digraphs, any start; symmetric twins, RetProp, owners, every step a move)
  every configuration is reachable within `zpB k m` moves and every cheapest run to it is that short.
  This generalises and sharpens `zp_dist_poly` (`(m + 1)(k + 15)^14 k^28`).
* Certified example `pfI` (2 tokens, two parallel locks, a free state; `decide`): `pf_legal`,
  `pf_localDet`, `pf_end`, `pf_symm`, **`pf_parallel`** (not single-lock), **`pf_free`**, **`pf_stay`**
  (the move at time 1 is a stay), `pf_run`, `pf_own`, `pf_inj`, `pf_ret`, `pf_seq`, **`pf_exact`**
  (cheapest distance exactly 3, `det_exact`), `pf_covered` (all hypotheses of `zp_dist_general`
  hold jointly with parallel locks and a free state).

**Paper (ro/sec47/paths.md, HD-23 … HD-24).**  The Ch_K doubling mechanism needs intra-token choices:
in a zero-player run the bundle routers outside the trio are confined to first-epoch states, and the
trio contributes only a factor `m³`.  Hardness for MX, if any, must come from genuine choices
(non-zero-player cheapest runs, UB-25's (a)–(c)); `inj_count` with `r` unconfined routers is the
tool UB can reuse: confinement with `r` exceptional routers gives `poly^r`.
-/

namespace MX
namespace Parallel

open SlideProbe ZeroPlayer Chain Untouched

variable {k m : ℕ}

/-! ### Locks -/

section Locks

variable {I : Inst k m}

/-- The **lock** of a state: the unordered pair `{s, twin s}` (`{s, s}` for a twin-less state).
With parallel locks two tokens can share several locks; a lock, not a token pair, is the unit of
exclusion. -/
def lk (I : Inst k m) (s : Fin m) : Sym2 (Fin m) :=
  match I.twin s with
  | some x => s(s, x)
  | none => s(s, s)

lemma lk_of {s x : Fin m} (h : I.twin s = some x) : lk I s = s(s, x) := by
  simp [lk, h]

lemma lk_twin (hI : I.SymmTwin) {s x : Fin m} (h : I.twin s = some x) : lk I x = lk I s := by
  rw [lk_of (hI _ _ h), lk_of h, Sym2.eq_swap]

/-- Two states of different tokens with the same lock are twins. -/
lemma twin_of_lk_eq {s s' x x' : Fin m} (hx : I.twin s = some x) (hx' : I.twin s' = some x')
    (hne : I.owner s ≠ I.owner s') (he : lk I s = lk I s') : I.twin s = some s' := by
  rw [lk_of hx, lk_of hx'] at he
  rcases Sym2.eq_iff.1 he with ⟨e1, -⟩ | ⟨-, e2⟩
  · exact absurd (by rw [e1]) hne
  · rw [hx, e2]

end Locks

/-! ### Feedback rigidity at the level of locks -/

section Rigid

variable {I : Inst k m}

/-- One step of the difference set (locks).  If `c` and `c'` occupy the same locks on `T`, `c` has
no wall on `T`, and `c z ≠ c' z`, then the far end `w` of `z`'s lock under `c` lies in `T`, differs
from `z`, and `c w ≠ c' w`. -/
lemma lock_step {T : Finset (Fin k)} {c c' : Fin k → Fin m}
    (hown : ∀ z ∈ T, I.owner (c z) = z) (hown' : ∀ z ∈ T, I.owner (c' z) = z)
    (hnf : ∀ z ∈ T, ¬ FreeSt I (c z)) (hnf' : ∀ z ∈ T, ¬ FreeSt I (c' z))
    (himg : T.image (fun z => lk I (c z)) = T.image (fun z => lk I (c' z)))
    (hnw : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → I.twin (c a) ≠ some (c b))
    {z : Fin k} (hz : z ∈ T) (hne : c z ≠ c' z) :
    ∃ x, I.twin (c z) = some x ∧ I.owner x ∈ T ∧ I.owner x ≠ z ∧
      c (I.owner x) ≠ c' (I.owner x) := by
  classical
  obtain ⟨x, hx, hox⟩ := not_freeSt (hnf z hz)
  rw [hown z hz] at hox
  have hmem : lk I (c z) ∈ T.image (fun z => lk I (c' z)) :=
    himg ▸ Finset.mem_image_of_mem (fun z => lk I (c z)) hz
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 hmem
  obtain ⟨y, hy, -⟩ := not_freeSt (hnf' w hw)
  rw [lk_of hy, lk_of hx] at e
  rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, e2⟩
  · have hwz : w = z := by rw [← hown' w hw, e1, hown z hz]
    subst hwz
    exact absurd e1.symm hne
  · have hxw : I.owner x = w := by rw [← e1, hown' w hw]
    refine ⟨x, hx, hxw ▸ hw, hox, ?_⟩
    rw [hxw]
    intro hcw
    have hzw : z ≠ w := fun e' => hox (by rw [hxw, e'])
    exact hnw z hz w hw hzw (by rw [hx, hcw, e1])

/-- **Lock-level feedback rigidity.**  Let `c`, `c'` be wall-free configurations on `T` (owners
respected, no free states) occupying the same locks, all inside `E`, and agreeing on `F`.  If every
`z ∈ T \ F` has at most one lock of `E` leading to a token of `T` of potential `≤ ρ z`, then `c = c'`
on `T`.  (A token of maximal potential among the differing ones would have two such locks: its lock
under `c` and its lock under `c'`.)  Parallel locks are allowed: the certificate counts locks, not
neighbours. -/
theorem lock_rigid {T F : Finset (Fin k)} {E : Finset (Sym2 (Fin m))} {ρ : Fin k → ℕ}
    {c c' : Fin k → Fin m}
    (hown : ∀ z ∈ T, I.owner (c z) = z) (hown' : ∀ z ∈ T, I.owner (c' z) = z)
    (hnf : ∀ z ∈ T, ¬ FreeSt I (c z)) (hnf' : ∀ z ∈ T, ¬ FreeSt I (c' z))
    (hE : ∀ z ∈ T, lk I (c z) ∈ E) (hE' : ∀ z ∈ T, lk I (c' z) ∈ E)
    (himg : T.image (fun z => lk I (c z)) = T.image (fun z => lk I (c' z)))
    (hnw : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → I.twin (c a) ≠ some (c b))
    (hnw' : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → I.twin (c' a) ≠ some (c' b))
    (hF : ∀ z ∈ F, c z = c' z)
    (hcert : ∀ z ∈ T, z ∉ F → ∀ s₁ s₂ x₁ x₂, I.owner s₁ = z → I.owner s₂ = z →
      I.twin s₁ = some x₁ → I.twin s₂ = some x₂ → I.owner x₁ ∈ T → I.owner x₂ ∈ T →
      I.owner x₁ ≠ z → I.owner x₂ ≠ z → lk I s₁ ∈ E → lk I s₂ ∈ E →
      ρ (I.owner x₁) ≤ ρ z → ρ (I.owner x₂) ≤ ρ z → s₁ = s₂) :
    ∀ z ∈ T, c z = c' z := by
  classical
  by_contra hno
  push Not at hno
  set D := T.filter (fun z => c z ≠ c' z) with hD
  have hDne : D.Nonempty := by
    obtain ⟨z, hz, hne⟩ := hno
    exact ⟨z, Finset.mem_filter.2 ⟨hz, hne⟩⟩
  obtain ⟨z, hzD, hmax⟩ := Finset.exists_max_image D ρ hDne
  rw [hD, Finset.mem_filter] at hzD
  obtain ⟨hzT, hne⟩ := hzD
  have hzF : z ∉ F := fun h' => hne (hF z h')
  obtain ⟨x₁, h1, h1T, h1z, h1D⟩ := lock_step hown hown' hnf hnf' himg hnw hzT hne
  obtain ⟨x₂, h2, h2T, h2z, h2D⟩ := lock_step hown' hown hnf' hnf himg.symm hnw' hzT (Ne.symm hne)
  exact hne (hcert z hzT hzF _ _ _ _ (hown z hzT) (hown' z hzT) h1 h2 h1T h2T h1z h2z
    (hE z hzT) (hE' z hzT) (hmax _ (Finset.mem_filter.2 ⟨h1T, h1D⟩))
    (hmax _ (Finset.mem_filter.2 ⟨h2T, Ne.symm h2D⟩)))

end Rigid

/-! ### Few closing tokens (locks) -/

section Closing

variable {I : Inst k m}

open Classical in
/-- The *earlier locks* of `z`: locks of `E` from a state of `z` to a token of `T` of smaller
potential. -/
noncomputable def eLk (I : Inst k m) (T : Finset (Fin k)) (E : Finset (Sym2 (Fin m)))
    (ρ : Fin k → ℕ) (z : Fin k) : Finset (Sym2 (Fin m)) :=
  E.filter (fun l => ∃ s x, I.owner s = z ∧ I.twin s = some x ∧ I.owner x ∈ T ∧
    ρ (I.owner x) < ρ z ∧ l = s(s, x))

open Classical in
/-- **Few closing tokens (locks).**  If every `z ∈ T` outside `U` has an earlier lock in `E`, then
the tokens with at least two earlier locks number at most `|E| + |U| - |T|`.  (Every lock is an
earlier lock of at most one token: its later end.) -/
theorem lk_count {T U : Finset (Fin k)} {E : Finset (Sym2 (Fin m))} {ρ : Fin k → ℕ}
    (hpar : ∀ z ∈ T, z ∉ U → (eLk I T E ρ z).Nonempty) :
    (T.filter (fun z => 2 ≤ (eLk I T E ρ z).card)).card + T.card ≤ E.card + U.card := by
  classical
  have hdisj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (eLk I T E ρ a) (eLk I T E ρ b) := by
    intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro l ha hb
    obtain ⟨-, s, x, h1, -, -, h4, h5⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, s', x', h1', -, -, h4', h5'⟩ := Finset.mem_filter.1 hb
    rw [h5] at h5'
    rcases Sym2.eq_iff.1 h5' with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact hab (by rw [← h1, ← h1', e1])
    · rw [← e1, h1] at h4'
      rw [e2, h1'] at h4
      omega
  have hsum : ∑ z ∈ T, (eLk I T E ρ z).card ≤ E.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.2 (fun z _ => Finset.filter_subset _ _))
  have hlow : ∑ z ∈ T, ((if z ∉ U then 1 else 0) + (if 2 ≤ (eLk I T E ρ z).card then 1 else 0))
      ≤ ∑ z ∈ T, (eLk I T E ρ z).card := by
    apply Finset.sum_le_sum
    intro z hz
    by_cases h2 : 2 ≤ (eLk I T E ρ z).card <;> by_cases hU : z ∈ U <;> simp only [h2, hU,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    all_goals first
      | omega
      | (have := (hpar z hz hU).card_pos; omega)
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at hlow
  have hTU : T.card ≤ (T.filter (fun z => z ∉ U)).card + U.card := by
    have e := Finset.card_filter_add_card_filter_not (s := T) (fun z => z ∉ U)
    have hsub : T.filter (fun z => ¬ z ∉ U) ⊆ U := by
      intro z hz
      have := (Finset.mem_filter.1 hz).2
      push Not at this
      exact this
    have := Finset.card_le_card hsub
    omega
  simp only [Nat.cast_id] at hlow
  omega

/-- **Certificate from non-closing.**  If `ρ` is injective on `T` and `z ∈ T` has at most one
earlier lock, then any two states of `z` whose locks lie in `E` and lead to tokens of `T` other than
`z` of potential `≤ ρ z` coincide. -/
lemma cert_of_le_one {T : Finset (Fin k)} {E : Finset (Sym2 (Fin m))}
    {ρ : Fin k → ℕ} (hρ : ∀ a ∈ T, ∀ b ∈ T, ρ a = ρ b → a = b) {z : Fin k} (hz : z ∈ T)
    (h1 : (eLk I T E ρ z).card ≤ 1) {s₁ s₂ x₁ x₂ : Fin m} (o1 : I.owner s₁ = z)
    (o2 : I.owner s₂ = z) (t1 : I.twin s₁ = some x₁) (t2 : I.twin s₂ = some x₂)
    (m1 : I.owner x₁ ∈ T) (m2 : I.owner x₂ ∈ T) (n1 : I.owner x₁ ≠ z) (n2 : I.owner x₂ ≠ z)
    (e1 : lk I s₁ ∈ E) (e2 : lk I s₂ ∈ E) (r1 : ρ (I.owner x₁) ≤ ρ z)
    (r2 : ρ (I.owner x₂) ≤ ρ z) : s₁ = s₂ := by
  classical
  have l1 : ρ (I.owner x₁) < ρ z := lt_of_le_of_ne r1 (fun e => n1 (hρ _ m1 _ hz e))
  have l2 : ρ (I.owner x₂) < ρ z := lt_of_le_of_ne r2 (fun e => n2 (hρ _ m2 _ hz e))
  have a1 : s(s₁, x₁) ∈ eLk I T E ρ z :=
    Finset.mem_filter.2 ⟨by rw [← lk_of t1]; exact e1, s₁, x₁, o1, t1, m1, l1, rfl⟩
  have a2 : s(s₂, x₂) ∈ eLk I T E ρ z :=
    Finset.mem_filter.2 ⟨by rw [← lk_of t2]; exact e2, s₂, x₂, o2, t2, m2, l2, rfl⟩
  have he := Finset.card_le_one.1 h1 _ a1 _ a2
  rcases Sym2.eq_iff.1 he with ⟨f1, -⟩ | ⟨f1, -⟩
  · exact f1
  · exact absurd (by rw [← f1, o1]) n2

end Closing

/-! ### Counting configurations after confinement -/

section Count

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Helper for `wall_frozen`: the last mover of a wall pair entered its wall state while the
partner already sat on the twin. -/
lemma wall_last (h : IsRun I conf o L) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {t e : ℕ} (ht : t ≤ L) (he : e < t)
    {y y' : Fin k} (hy : mv e = y) (hy' : y' ≠ y)
    (hno : ∀ d, e < d → d < t → mv d ≠ y ∧ mv d ≠ y')
    (htw : I.twin (conf t y) = some (conf t y')) : False := by
  obtain ⟨s, hs⟩ := hmv e (by omega)
  rw [hy] at hs
  have hst := h e (by omega)
  rw [hs] at hst
  have c1 : conf t y = conf (e + 1) y :=
    conf_const_mv h mv hmv (by omega) ht (fun d d1 d2 => (hno d (by omega) d2).1)
  have c2 : conf t y' = conf (e + 1) y' :=
    conf_const_mv h mv hmv (by omega) ht (fun d d1 d2 => (hno d (by omega) d2).2)
  have c3 : conf (e + 1) y' = conf e y' :=
    conf_succ_other h (by omega) (fun s' e' => hy' (by rw [← mv_of_o hmv (by omega) e', hy]))
  rw [c1, conf_succ_mover h (by omega) hs, c2, c3] at htw
  exact hst.1.2.2 y' hy' htw

/-- **Walls are initial and frozen**: if `u` and `w` sit on twinned states at `t`, then `u` has not
moved before `t` (any locks, free states allowed). -/
lemma wall_frozen (hI : I.SymmTwin) (h : IsRun I conf o L) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {t : ℕ} (ht : t ≤ L) {u w : Fin k}
    (huw : u ≠ w) (hw : I.twin (conf t u) = some (conf t w)) : ∀ τ, τ < t → mv τ ≠ u := by
  classical
  intro τ hτ hm
  obtain ⟨e, -, h2, h3, h4⟩ := exists_last (P := fun x => mv x = u ∨ mv x = w) hτ (Or.inl hm)
  have hno : ∀ d, e < d → d < t → mv d ≠ u ∧ mv d ≠ w := fun d d1 d2 => by
    have := h4 d d1 d2; push Not at this; exact this
  rcases h3 with hy | hy
  · exact wall_last h mv hmv ht h2 hy (Ne.symm huw) hno hw
  · exact wall_last h mv hmv ht h2 hy huw (fun d d1 d2 => (hno d d1 d2).symm) (hI _ _ hw)

lemma not_free_of {s x : Fin m} {u : Fin k} (hs : I.owner s = u) (hx : I.twin s = some x)
    (hxu : I.owner x ≠ u) : ¬ FreeSt I s := fun hf => hxu (by rw [hf x hx, hs])

open Classical in
/-- **Configurations after confinement are few.**  Let a run of moves (owners, symmetric twins,
return property; any locks, free states and walls allowed) be injective, and let `B ≤ L` and a set
`R` of at most `r` routers be such that
* every move at `1 ≤ τ < B` is a *continuation*: a new router enters the twin of the state the
  previous mover left, and
* every router outside `R` holds at every time `t > B` a state it held at some time `≤ B`.
Then `L + 1 ≤ (k + 1)(k + 2)^(r + 2) (m + 1)^(r + 3)` (zero-player: `r = 3`, the trio).

Proof: the movers `M` of `[0, B)` live on `E(M)` = their initial locks and the lock entered at time
`0` (`|E(M)| ≤ |M| + 1`); movers outside `R ∪ {mv 0}` are never walled or on a free state, so at
time `t` the movers so far (`A t`) occupy distinct locks of `E(A t)`, missing at most `r + 2`; with the
potential "first move" every mover but `mv 0` has an earlier lock, so at most `2` routers close
cycles (`lk_count`), and `lock_rigid` shows that `(A t, occupied locks, states on R ∪ closing ∪
{mv 0})` determines `conf t`. -/
theorem inj_count (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {B : ℕ} (hBL : B ≤ L) {r : ℕ} (R : Finset (Fin k)) (hR : R.card ≤ r)
    (hcont : ∀ τ, 1 ≤ τ → τ < B → mv τ ≠ mv (τ - 1) ∧
      I.twin (conf (τ + 1) (mv τ)) = some (conf (τ - 1) (mv (τ - 1))))
    (hconf : ∀ u, u ∉ R → ∀ t, t ≤ L → B < t → ∃ a, a ≤ B ∧ conf a u = conf t u) :
    L + 1 ≤ (k + 1) * (k + 2) ^ (r + 2) * (m + 1) ^ (r + 3) := by
  classical
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · subst hL0
    have : 0 < (k + 1) * (k + 2) ^ (r + 2) * (m + 1) ^ (r + 3) := by positivity
    omega
  set A : ℕ → Finset (Fin k) := fun t => (Finset.range (min t B)).image mv with hA
  set M := (Finset.range B).image mv with hM
  set h0 := lk I (conf 1 (mv 0)) with hh0
  set Eof : Finset (Fin k) → Finset (Sym2 (Fin m)) :=
    fun S => insert h0 (S.image (fun u => lk I (conf 0 u))) with hEof
  set ρ := fv mv 0 B with hρ
  have memA : ∀ t u, u ∈ A t ↔ ∃ τ, τ < t ∧ τ < B ∧ mv τ = u := by
    intro t u
    simp only [hA, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨τ, hτ, e⟩; exact ⟨τ, by omega, by omega, e⟩
    · rintro ⟨τ, h1, h2, e⟩; exact ⟨τ, by omega, e⟩
  have memM : ∀ u, u ∈ M ↔ ∃ τ, τ < B ∧ mv τ = u := by
    intro u; simp only [hM, Finset.mem_image, Finset.mem_range]
  have hAmono : ∀ t t', t ≤ t' → A t ⊆ A t' := by
    intro t t' htt u hu
    obtain ⟨τ, h1, h2, h3⟩ := (memA t u).1 hu
    exact (memA t' u).2 ⟨τ, by omega, h2, h3⟩
  have hAM : ∀ t, A t ⊆ M := by
    intro t u hu
    obtain ⟨τ, -, h2, h3⟩ := (memA t u).1 hu
    exact (memM u).2 ⟨τ, h2, h3⟩
  have hAB : ∀ t, B ≤ t → A t = M := by
    intro t ht; simp only [hA, hM, Nat.min_eq_right ht]
  have hEmono : ∀ S S', S ⊆ S' → Eof S ⊆ Eof S' := by
    intro S S' hS
    exact Finset.insert_subset_insert _ (Finset.image_subset_image hS)
  have hEcard : ∀ S, (Eof S).card ≤ S.card + 1 := fun S =>
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  have hEinit : ∀ S u, u ∈ S → lk I (conf 0 u) ∈ Eof S := fun S u hu =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
  -- (F1) the first epoch
  have hentry : ∀ τ, τ ≤ B → ∀ u, conf τ u = conf 0 u ∨ (u = mv 0 ∧ conf τ u = conf 1 (mv 0)) ∨
      ∃ x, I.twin (conf τ u) = some x ∧ I.owner x ≠ u ∧ lk I (conf τ u) ∈ Eof (A τ) := by
    intro τ
    induction τ using Nat.strong_induction_on with
    | _ τ ih =>
      intro hτB u
      by_cases hm : ∃ d, d < τ ∧ mv d = u
      · obtain ⟨d, hd, hdu⟩ := hm
        obtain ⟨e, -, h2, h3, h4⟩ := exists_last (P := fun x => mv x = u) hd hdu
        have hce : conf τ u = conf (e + 1) u :=
          conf_const_mv h mv hmv (by omega) (by omega) (fun d' d1 d2 => h4 d' (by omega) d2)
        rcases Nat.eq_zero_or_pos e with he0 | he0
        · subst he0
          exact Or.inr (Or.inl ⟨h3.symm, by rw [hce, h3]⟩)
        · obtain ⟨hne, htw⟩ := hcont e he0 (by omega)
          right; right
          set w := mv (e - 1) with hw
          refine ⟨conf (e - 1) w, by rw [hce, ← h3]; exact htw, ?_, ?_⟩
          · rw [hown (e - 1) (by omega)]; rw [← h3]; exact Ne.symm hne
          · rw [hce, ← h3, ← lk_twin hI htw]
            have hwA : w ∈ A τ := (memA τ w).2 ⟨e - 1, by omega, by omega, rfl⟩
            rcases ih (e - 1) (by omega) (by omega) w with c1 | ⟨c2, c3⟩ | ⟨x, -, -, c4⟩
            · rw [c1]; exact hEinit _ _ hwA
            · rw [c3]; exact Finset.mem_insert_self _ _
            · exact hEmono _ _ (hAmono _ _ (by omega)) c4
      · push Not at hm
        exact Or.inl (conf_const_mv h mv hmv (Nat.zero_le τ) (by omega)
          (fun d _ d2 => hm d d2))
  have hEM : ∀ τ, τ ≤ B → ∀ u, u ∈ M → lk I (conf τ u) ∈ Eof M := by
    intro τ hτ u hu
    rcases hentry τ hτ u with c1 | ⟨c2, c3⟩ | ⟨x, -, -, c4⟩
    · rw [c1]; exact hEinit _ _ hu
    · rw [c3]; exact Finset.mem_insert_self _ _
    · exact hEmono _ _ (hAM τ) c4
  -- (F2) routers of `A t` outside `R ∪ {mv 0}`
  have hTst : ∀ t, t ≤ L → ∀ u, u ∈ A t → u ∉ R → u ≠ mv 0 →
      ∃ x, I.twin (conf t u) = some x ∧ I.owner x ≠ u ∧ lk I (conf t u) ∈ Eof (A t) := by
    intro t ht u hu huR hu0
    obtain ⟨a, haB, hca, hAa⟩ : ∃ a, a ≤ B ∧ conf a u = conf t u ∧ A a ⊆ A t := by
      by_cases htB : t ≤ B
      · exact ⟨t, htB, rfl, subset_rfl⟩
      · obtain ⟨a, h1, h2⟩ := hconf u huR t ht (by omega)
        exact ⟨a, h1, h2, by rw [hAB t (by omega)]; exact hAM a⟩
    rcases hentry a haB u with c1 | ⟨c2, -⟩ | ⟨x, c3, c4, c5⟩
    · rw [c1] at hca
      obtain ⟨τ, h1, -, h3⟩ := (memA t u).1 hu
      have hnf0 : ¬ FreeSt I (conf 0 u) := by
        intro hf
        obtain ⟨s₀, hs₀⟩ := hmv τ (by omega)
        rw [h3] at hs₀
        obtain ⟨t', -, t2, i, s, hos, hiu, htw⟩ :=
          hret u 0 t ht hca.symm τ (Nat.zero_le _) h1 s₀ hs₀
        have e1 := hf s (hI _ _ htw)
        rw [owner_mover h (by omega) hos, hown 0 (by omega)] at e1
        exact hiu e1
      obtain ⟨x, hx, hox⟩ := not_freeSt hnf0
      rw [hown 0 (by omega)] at hox
      rw [← hca]
      exact ⟨x, hx, hox, hEinit _ _ hu⟩
    · exact absurd c2 hu0
    · rw [← hca]
      exact ⟨x, c3, c4, hEmono _ _ hAa c5⟩
  -- (F3) no walls at movers
  have hnwall : ∀ t, t ≤ L → ∀ u, u ∈ A t → ∀ w, u ≠ w → I.twin (conf t u) ≠ some (conf t w) := by
    intro t ht u hu w huw hw
    obtain ⟨τ, h1, -, h3⟩ := (memA t u).1 hu
    exact wall_frozen hI h mv hmv ht huw hw τ h1 h3
  -- (F6) the rest is frozen
  have hrest : ∀ t, t ≤ L → ∀ u, u ∉ A t → u ∉ R → conf t u = conf 0 u := by
    intro t ht u hu huR
    by_cases htB : t ≤ B
    · exact conf_const_mv h mv hmv (Nat.zero_le t) ht (fun d _ d2 e =>
        hu ((memA t u).2 ⟨d, d2, by omega, e⟩))
    · obtain ⟨a, h1, h2⟩ := hconf u huR t ht (by omega)
      rw [← h2]
      rw [hAB t (by omega)] at hu
      exact conf_const_mv h mv hmv (Nat.zero_le a) (by omega) (fun d _ d2 e =>
        hu ((memM u).2 ⟨d, by omega, e⟩))
  -- potential
  have hρM : ∀ u, u ∈ M → ρ u < B ∧ mv (ρ u) = u ∧ ∀ τ, τ < B → mv τ = u → ρ u ≤ τ := by
    intro u hu
    obtain ⟨τ, h1, h2⟩ := (memM u).1 hu
    obtain ⟨-, b2, b3⟩ := fv_spec (p := 0) (q := B) (Nat.zero_le τ) h1 h2
    refine ⟨by rw [hρ]; omega, by rw [hρ]; exact b3, fun τ' c1 c2 => ?_⟩
    rw [hρ]; exact (fv_spec (p := 0) (q := B) (Nat.zero_le τ') c1 c2).2.1
  have hρinj : ∀ a ∈ M, ∀ b ∈ M, ρ a = ρ b → a = b := by
    intro a ha b hb e
    rw [← (hρM a ha).2.1, ← (hρM b hb).2.1, e]
  -- (F8) closing routers
  set Fc := M.filter (fun z => 2 ≤ (eLk I M (Eof M) ρ z).card) with hFc
  have hFcard : Fc.card ≤ 2 := by
    have hc := lk_count (I := I) (T := M) (U := {mv 0}) (E := Eof M) (ρ := ρ) (by
      intro z hz hz0
      rw [Finset.mem_singleton] at hz0
      obtain ⟨f1, f2, f3⟩ := hρM z hz
      set f := ρ z with hf
      have hf1 : 1 ≤ f := by
        rcases Nat.eq_zero_or_pos f with e | e
        · exact absurd (by rw [← f2, e]) hz0
        · exact e
      obtain ⟨hne, htw⟩ := hcont f hf1 f1
      rw [f2] at htw
      set w := mv (f - 1) with hw
      have hwM : w ∈ M := (memM w).2 ⟨f - 1, by omega, rfl⟩
      refine ⟨s(conf (f + 1) z, conf (f - 1) w), Finset.mem_filter.2 ⟨?_, conf (f + 1) z,
        conf (f - 1) w, hown (f + 1) (by omega) z, htw, ?_, ?_, rfl⟩⟩
      · rw [← lk_of htw]; exact hEM (f + 1) (by omega) z hz
      · rw [hown (f - 1) (by omega)]; exact hwM
      · rw [hown (f - 1) (by omega)]
        have := (hρM w hwM).2.2 (f - 1) (by omega) rfl
        omega)
    have := hEcard M
    rw [Finset.card_singleton] at hc
    have hc' : Fc.card + M.card ≤ (Eof M).card + 1 := hc
    omega
  set Q := R ∪ Fc ∪ {mv 0} with hQ
  have hQc : Q.card ≤ r + 3 := by
    have c1 : Q.card ≤ (R ∪ Fc).card + ({mv 0} : Finset (Fin k)).card :=
      Finset.card_union_le (R ∪ Fc) {mv 0}
    have c2 := Finset.card_union_le R Fc
    rw [Finset.card_singleton] at c1
    omega
  set Tof : Finset (Fin k) → Finset (Fin k) := fun S => S.filter (fun u => u ∉ R ∧ u ≠ mv 0)
    with hTof
  have memT : ∀ S u, u ∈ Tof S ↔ u ∈ S ∧ u ∉ R ∧ u ≠ mv 0 := by
    intro S u; simp only [hTof, Finset.mem_filter]
  set key : ℕ → Finset (Fin k) × Finset (Sym2 (Fin m)) × (Fin k → Fin m) := fun t =>
    (A t, (Tof (A t)).image (fun z => lk I (conf t z)),
      fun z => if z ∈ Q then conf t z else conf 0 z) with hkey
  set chain := (Finset.range (L + 1)).image A with hchain
  set P := Fintype.piFinset (fun z : Fin k => if z ∈ Q then (Finset.univ : Finset (Fin m))
    else {conf 0 z}) with hP
  set Cod := chain.biUnion (fun S => {S} ×ˢ
    (((Eof S).powerset.filter (fun X => (Eof S).card ≤ X.card + (r + 2))) ×ˢ P)) with hCod
  -- injectivity of locks on `Tof (A t)`
  have hlkinj : ∀ t, t ≤ L → Set.InjOn (fun z => lk I (conf t z)) (Tof (A t) : Set (Fin k)) := by
    intro t ht u hu w hw e
    rw [Finset.mem_coe, memT] at hu hw
    by_contra huw
    obtain ⟨x, hx, -, -⟩ := hTst t ht u hu.1 hu.2.1 hu.2.2
    obtain ⟨y, hy, -, -⟩ := hTst t ht w hw.1 hw.2.1 hw.2.2
    exact hnwall t ht u hu.1 w huw (twin_of_lk_eq hx hy
      (by rw [hown t ht, hown t ht]; exact huw) e)
  have hmem : ∀ t, t ≤ L → key t ∈ Cod := by
    intro t ht
    refine Finset.mem_biUnion.2 ⟨A t, Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)),
      Finset.mem_product.2 ⟨Finset.mem_singleton_self _, Finset.mem_product.2 ⟨?_, ?_⟩⟩⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩
      · intro l hl
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hl
        rw [memT] at hu
        obtain ⟨-, -, -, hl⟩ := hTst t ht u hu.1 hu.2.1 hu.2.2
        exact hl
      · show (Eof (A t)).card ≤ ((Tof (A t)).image (fun z => lk I (conf t z))).card + (r + 2)
        rw [Finset.card_image_of_injOn (hlkinj t ht)]
        have hsub : A t ⊆ Tof (A t) ∪ (R ∪ {mv 0}) := by
          intro u hu
          by_cases h1 : u ∈ R
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
          · by_cases h2 : u = mv 0
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [h2]))
            · exact Finset.mem_union_left _ ((memT _ u).2 ⟨hu, h1, h2⟩)
        have c1 := Finset.card_le_card hsub
        have c2 := Finset.card_union_le (Tof (A t)) (R ∪ {mv 0})
        have c3 := Finset.card_union_le R {mv 0}
        have c4 := hEcard (A t)
        rw [Finset.card_singleton] at c3
        omega
    · rw [hP, Fintype.mem_piFinset]
      intro z
      by_cases hz : z ∈ Q <;> simp [hkey, hz]
  have hdet : ∀ t t', t ≤ L → t' ≤ L → key t = key t' → conf t = conf t' := by
    intro t t' ht ht' he
    simp only [hkey, Prod.mk.injEq] at he
    obtain ⟨hAe, himg, hfun⟩ := he
    have hQe : ∀ z ∈ Q, conf t z = conf t' z := by
      intro z hz
      have := congrFun hfun z
      simpa [hz] using this
    rw [hAe] at himg
    have hT : ∀ z, z ∈ Tof (A t') → z ∈ Tof (A t) := fun z hz => by rw [hAe]; exact hz
    have hrig := lock_rigid (I := I) (T := Tof (A t')) (F := Fc) (E := Eof M) (ρ := ρ)
      (c := conf t) (c' := conf t')
      (fun z _ => hown t ht z) (fun z _ => hown t' ht' z)
      (fun z hz => by
        have hz' := (memT _ z).1 (hT z hz)
        obtain ⟨x, hx, hox, -⟩ := hTst t ht z hz'.1 hz'.2.1 hz'.2.2
        exact not_free_of (hown t ht z) hx hox)
      (fun z hz => by
        have hz' := (memT _ z).1 hz
        obtain ⟨x, hx, hox, -⟩ := hTst t' ht' z hz'.1 hz'.2.1 hz'.2.2
        exact not_free_of (hown t' ht' z) hx hox)
      (fun z hz => by
        have hz' := (memT _ z).1 (hT z hz)
        obtain ⟨-, -, -, hl⟩ := hTst t ht z hz'.1 hz'.2.1 hz'.2.2
        exact hEmono _ _ (hAM t) hl)
      (fun z hz => by
        have hz' := (memT _ z).1 hz
        obtain ⟨-, -, -, hl⟩ := hTst t' ht' z hz'.1 hz'.2.1 hz'.2.2
        exact hEmono _ _ (hAM t') hl)
      himg
      (fun a ha b _ hab => hnwall t ht a ((memT _ a).1 (hT a ha)).1 b hab)
      (fun a ha b _ hab => hnwall t' ht' a ((memT _ a).1 ha).1 b hab)
      (fun z hz => hQe z (by rw [hQ]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
      (by
        intro z hz hzF s₁ s₂ x₁ x₂ o1 o2 t1 t2 m1 m2 n1 n2 e1 e2 r1 r2
        have hzM : z ∈ M := hAM t' ((memT _ z).1 hz).1
        have hle : (eLk I M (Eof M) ρ z).card ≤ 1 := by
          by_contra hc
          exact hzF (Finset.mem_filter.2 ⟨hzM, by omega⟩)
        exact cert_of_le_one hρinj hzM hle o1 o2 t1 t2 (hAM t' ((memT _ _).1 m1).1)
          (hAM t' ((memT _ _).1 m2).1) n1 n2 e1 e2 r1 r2)
    funext z
    by_cases hzQ : z ∈ Q
    · exact hQe z hzQ
    · have hzR : z ∉ R := fun h' => hzQ (by
        rw [hQ]; exact Finset.mem_union_left _ (Finset.mem_union_left _ h'))
      have hz0 : z ≠ mv 0 := fun h' => hzQ (by
        rw [hQ]; exact Finset.mem_union_right _ (by simp [h']))
      by_cases hzA : z ∈ A t'
      · exact hrig z ((memT _ z).2 ⟨hzA, hzR, hz0⟩)
      · rw [hrest t ht z (by rw [hAe]; exact hzA) hzR, hrest t' ht' z hzA hzR]
  -- counting
  have hchain : chain.card ≤ k + 1 := by
    have hinjc : Set.InjOn Finset.card (chain : Set (Finset (Fin k))) := by
      intro S hS S' hS' e
      rw [Finset.mem_coe, hchain, Finset.mem_image] at hS hS'
      obtain ⟨a, -, rfl⟩ := hS
      obtain ⟨b, -, rfl⟩ := hS'
      rcases le_total a b with hab | hab
      · exact Finset.eq_of_subset_of_card_le (hAmono a b hab) (by rw [e])
      · exact (Finset.eq_of_subset_of_card_le (hAmono b a hab) (by rw [e])).symm
    have := Finset.card_le_card_of_injOn Finset.card (t := Finset.range (k + 1)) (fun S _ => by
      rw [Finset.mem_coe, Finset.mem_range]
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      omega) hinjc
    simpa using this
  have hPc : P.card ≤ (m + 1) ^ (r + 3) := by
    rw [hP, Fintype.card_piFinset]
    have : ∀ z : Fin k, ((if z ∈ Q then (Finset.univ : Finset (Fin m)) else {conf 0 z})).card =
        if z ∈ Q then m else 1 := by
      intro z; split_ifs <;> simp
    simp_rw [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    calc m ^ Q.card ≤ (m + 1) ^ Q.card := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + 1) ^ (r + 3) := Nat.pow_le_pow_right (by omega) hQc
  have hCod : Cod.card ≤ (k + 1) * ((k + 2) ^ (r + 2) * (m + 1) ^ (r + 3)) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((k + 2) ^ (r + 2) * (m + 1) ^ (r + 3)) ?_).trans ?_
    · intro S hS
      rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product]
      refine Nat.mul_le_mul ?_ hPc
      refine (card_cofinite_le (Eof S) (r + 2)).trans (Nat.pow_le_pow_left ?_ _)
      have := hEcard S
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      omega
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hchain
  have hcard : (Finset.range (L + 1)).card ≤ Cod.card := by
    refine Finset.card_le_card_of_injOn key (fun t ht => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_range] at ht
      exact hmem t (by omega)
    · intro a ha b hb e
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hc := hdet a b (by omega) (by omega) e
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hinj a b hlt (by omega) hc
      · exact hinj b a hlt (by omega) hc.symm
  rw [Finset.card_range] at hcard
  calc L + 1 ≤ (k + 1) * ((k + 2) ^ (r + 2) * (m + 1) ^ (r + 3)) := hcard.trans hCod
    _ = (k + 1) * (k + 2) ^ (r + 2) * (m + 1) ^ (r + 3) := by ring

end Count

/-! ### Zero-player trajectories of arbitrary MX instances -/

section ZP

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The polynomial `(k + 1)(k + 2)^5 (m + 1)^6`. -/
def zpB (k m : ℕ) : ℕ := (k + 1) * (k + 2) ^ 5 * (m + 1) ^ 6

/-- **Injective zero-player runs are short — any locks, free states, walls.**  A zero-player run
(`SeqAt`, return property, owners, symmetric twins, every step a move) without repeated
configuration has `L + 1 ≤ (k + 1)(k + 2)^5 (m + 1)^6`.  No single-lock and no free-state hypothesis.
Before the first bounce every move is a continuation (`seq_step`); after it, routers outside the
trio only re-hold states of the first epoch (`confined`, which never used single locks or the
absence of free states); `inj_count` does the rest. -/
theorem zp_len (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) : L + 1 ≤ zpB k m := by
  classical
  have hcont_of : ∀ τ, 1 ≤ τ → τ < L → mv τ ≠ mv (τ - 1) →
      I.twin (conf (τ + 1) (mv τ)) = some (conf (τ - 1) (mv (τ - 1))) := by
    intro τ h1 h2 hne
    obtain ⟨x, hx⟩ := hmv (τ - 1) (by omega)
    obtain ⟨s, hs⟩ := hmv τ h2
    have hs' : o (τ - 1 + 1) = some (mv τ, s) := by rw [show τ - 1 + 1 = τ by omega]; exact hs
    rcases seq_step hI h hret (t := τ - 1) (by omega) (hseq (τ - 1) (by omega)) hx hs' with e | e
    · exact absurd e hne
    · rw [conf_succ_mover h h2 hs]; exact e
  by_cases hb : ∃ t, t + 1 < L ∧ mv (t + 1) = mv t
  · set b₀ := Nat.find hb with hb₀
    obtain ⟨hb₀L, hb₀e⟩ := Nat.find_spec hb
    have hmin : ∀ t < b₀, ¬ (t + 1 < L ∧ mv (t + 1) = mv t) := fun t ht => Nat.find_min hb ht
    have hfirst : ∀ t, t + 1 < b₀ + 1 → mv (t + 1) ≠ mv t := fun t ht e =>
      hmin t (by omega) ⟨by omega, e⟩
    have hB : mv (b₀ + 1 - 1) = mv (b₀ + 1) := by rw [Nat.add_sub_cancel]; exact hb₀e.symm
    refine inj_count hI h hret hown mv hmv hinj (B := b₀ + 1) (by omega) (r := 3)
      (Finset.univ.filter (Trio I conf o mv (b₀ + 1))) (trio_card hI mv _) ?_ ?_
    · intro τ h1 h2
      have hne : mv τ ≠ mv (τ - 1) := by
        have := hfirst (τ - 1) (by omega); rwa [show τ - 1 + 1 = τ by omega] at this
      exact ⟨hne, hcont_of τ h1 (by omega) hne⟩
    · intro u hu t ht _
      obtain ⟨a, ha, e⟩ := confined hI h hret hseq hown mv hmv (b := b₀ + 1) (by omega) hB hfirst
        (by simpa using hu) t ht
      exact ⟨a, by omega, e⟩
  · push Not at hb
    refine inj_count hI h hret hown mv hmv hinj (B := L) le_rfl (r := 3) ∅ (by simp) ?_ ?_
    · intro τ h1 h2
      have hne : mv τ ≠ mv (τ - 1) := by
        have := hb (τ - 1) (by omega); rwa [show τ - 1 + 1 = τ by omega] at this
      exact ⟨hne, hcont_of τ h1 h2 hne⟩
    · intro u _ t ht hlt; omega

/-- **Zero-player MX is polynomial (all instances).**  Along every zero-player trajectory of an
arbitrary MX instance — parallel locks, free states, walls, arbitrary token digraphs, any start;
symmetric twins, return property, owners, every step a move — every configuration `conf j` is
reachable from `conf 0` within `(k + 1)(k + 2)^5 (m + 1)^6` moves, and every cheapest run to it is
that short.  Generalises and sharpens `zp_dist_poly` (single locks, no free states,
`(m + 1)(k + 15)^14 k^28`). -/
theorem zp_dist_general (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ zpB k m ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ zpB k m := by
  have hreach := reach_of_inj_bound h hseq mv hmv (zpB k m) fun L' hL' hinj => by
    have := zp_len (L := L') hI (isRun_mono h hL') (fun z a b hb => hret z a b (by omega))
      (fun t ht => hseq t (by omega)) (fun t ht => hown t (by omega)) mv
      (fun t ht => hmv t (by omega)) hinj
    omega
  have hex : ∃ N, N ≤ zpB k m ∧ Reach I (conf 0) (conf j) N := by
    by_cases hjP : j ≤ zpB k m
    · exact ⟨j, hjP, ZeroPlayer.reach_prefix h mv hmv hj⟩
    · obtain ⟨j', hj', e⟩ := hreach j hj
      exact ⟨j', hj', by rw [e]; exact ZeroPlayer.reach_prefix h mv hmv (by omega)⟩
  refine ⟨hex, ?_⟩
  intro conf' o' L' hs h0 hL
  obtain ⟨N, hN, hr⟩ := hex
  exact (hs.2 N (by rw [h0, hL]; exact hr)).trans hN

end ZP

/-! ### A zero-player run with a parallel lock, a stay and a free state (certified by `decide`)

Two tokens `A = 0`, `B = 1` with two parallel locks `{0, 3}`, `{1, 4}` and a free state `2` of `A`
(no twin).  Arcs: `A : 0 → 2 → 1`, `B : 4 → 3`.  Start: `A` on `0`, `B` on `4`.  Run: `A` enters the
free state (releasing lock `{0, 3}` towards `B`), `B` makes a **stay** `4 → 3` (both states twinned
to `A`), `A` leaves the free state into lock `{1, 4}`.  The run is zero-player, injective, has the
return property and respects owners, but violates `EarSingleLock` and holds a free state, so it is
covered by `zp_len` / `zp_dist_general` and by none of the earlier zero-player theorems.  Its end is
dead and its cheapest distance is exactly `3` (`det_exact`). -/

/-- Twin table (`2` is free). -/
def pfTw (s : Fin 5) : Option (Fin 5) := ([some 3, some 4, none, some 0, some 1] : List _).getD s.val none

/-- The instance. -/
abbrev pfI : Inst 2 5 where
  owner := fun s => ([0, 0, 0, 1, 1] : List (Fin 2)).getD s.val 0
  twin := pfTw
  edge := fun a b => (a, b) ∈ ([(0, 2), (2, 1), (4, 3)] : List (Fin 5 × Fin 5))

/-- Start configuration. -/
def pfC₀ : Conf 2 5 := fun i => ([0, 4] : List (Fin 5)).getD i.val 0

/-- Reference moves. -/
def pfRef : ℕ → Fin 2 × Fin 5
  | 0 => (0, 2) | 1 => (1, 3) | _ => (0, 1)

instance pfCanMove_dec (c : Conf 2 5) (i : Fin 2) (s : Fin 5) :
    Decidable (pfI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

lemma pf_localDet_iff (j : ℕ) : LocalDet pfI pfC₀ pfRef j ↔
    ∀ i s, pfI.CanMove (refConf pfC₀ pfRef j) i s → (i, s) ≠ pfRef j →
      ∃ j' < j + 1, refConf pfC₀ pfRef j' i = s ∧
        ∀ j'' < j, j' ≤ j'' → pfI.twin (pfRef j'').2 ≠ some s := by
  unfold LocalDet
  constructor
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩
  · intro H i s h1 h2
    obtain ⟨j', h3, h4, h5⟩ := H i s h1 h2
    exact ⟨j', by omega, h4, fun j'' a b => h5 j'' b a⟩

instance pf_localDet_dec (j : ℕ) : Decidable (LocalDet pfI pfC₀ pfRef j) :=
  decidable_of_iff _ (pf_localDet_iff j).symm

theorem pf_legal : ∀ j < 3, pfI.CanMove (refConf pfC₀ pfRef j) (pfRef j).1 (pfRef j).2 := by
  decide

theorem pf_localDet : ∀ j < 3, LocalDet pfI pfC₀ pfRef j := by decide

theorem pf_end : ∀ i s, ¬ pfI.CanMove (refConf pfC₀ pfRef 3) i s := by decide

theorem pf_symm : pfI.SymmTwin := by
  have key : ∀ a b : Fin 5, pfTw a = some b → pfTw b = some a := by decide
  exact key

/-- Two parallel locks between `A` and `B`: not single-lock. -/
theorem pf_parallel : ¬ EarSingleLock pfI := by
  intro hS
  have := hS 0 1 3 4 rfl rfl rfl rfl
  exact absurd this (by decide)

/-- State `2` is free and is held at time `1`. -/
theorem pf_free : FreeSt pfI 2 ∧ refConf pfC₀ pfRef 1 0 = 2 :=
  ⟨fun s' h => by simp [pfTw] at h, rfl⟩

/-- The move at time `1` is a stay: both states of `B` are twinned to states of `A`. -/
theorem pf_stay : pfRef 1 = (1, 3) ∧ refConf pfC₀ pfRef 1 1 = 4 ∧
    pfI.twin 4 = some 1 ∧ pfI.twin 3 = some 0 ∧ pfI.owner 1 = 0 ∧ pfI.owner 0 = 0 := by
  decide

theorem pf_run : IsRun pfI (refConf pfC₀ pfRef) (fun t => some (pfRef t)) 3 := by
  intro t ht
  exact ⟨pf_legal t ht, rfl⟩

theorem pf_own : ∀ t, t ≤ 3 → ∀ j, pfI.owner (refConf pfC₀ pfRef t j) = j := by
  have key : ∀ t < 4, ∀ j, pfI.owner (refConf pfC₀ pfRef t j) = j := by decide
  exact fun t ht => key t (by omega)

theorem pf_inj : ∀ a b, a < b → b ≤ 3 → refConf pfC₀ pfRef a ≠ refConf pfC₀ pfRef b := by
  have key : ∀ b < 4, ∀ a < b, refConf pfC₀ pfRef a ≠ refConf pfC₀ pfRef b := by decide
  exact fun a b h1 h2 => key b (by omega) a h1

theorem pf_ret : RetProp pfI (refConf pfC₀ pfRef) (fun t => some (pfRef t)) 3 := by
  have key : ∀ z : Fin 2, ∀ b < 4, ∀ t < b, ∀ a < t + 1,
      refConf pfC₀ pfRef b z = refConf pfC₀ pfRef a z → (pfRef t).1 ≠ z := by decide
  intro z a b hb e t₀ h1 h2 s₀ ho
  have e1 : pfRef t₀ = (z, s₀) := Option.some.inj ho
  exact absurd (by rw [e1]) (key z b (by omega) t₀ h2 a (by omega) e)

theorem pf_seq : ∀ t, t < 3 → SeqAt pfI (refConf pfC₀ pfRef) (fun t => some (pfRef t)) t :=
  fun t ht => seqAt_of_localDet (pf_localDet t ht)

/-- **Exact cheapest distance** (`det_exact`): every cheapest run from the start to the end of the
reference trajectory has exactly `3` moves. -/
theorem pf_exact {conf : ℕ → Conf 2 5} {o : ℕ → Option (Fin 2 × Fin 5)} {L : ℕ}
    (hs : IsShortest pfI conf o L) (h0 : conf 0 = pfC₀) (hL : conf L = refConf pfC₀ pfRef 3) :
    nMoves o L = 3 :=
  det_exact hs h0 pf_localDet pf_legal hL (by
    have key : ∀ j < 3, refConf pfC₀ pfRef j ≠ refConf pfC₀ pfRef 3 := by decide
    exact key)

/-- `zp_dist_general` applies to the certified run (all its hypotheses hold). -/
theorem pf_covered : (∃ N, N ≤ zpB 2 5 ∧ Reach pfI pfC₀ (refConf pfC₀ pfRef 3) N) :=
  (zp_dist_general pf_symm pf_run pf_ret pf_seq pf_own (fun t => (pfRef t).1)
    (fun t _ => ⟨(pfRef t).2, rfl⟩) (j := 3) le_rfl).1

end Parallel
end MX
