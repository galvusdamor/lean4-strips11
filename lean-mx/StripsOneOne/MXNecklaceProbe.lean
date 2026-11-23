import StripsOneOne.MXCutVertexProbe

/-!
# Doubling necklaces are not walk-deletion-free (interleaving–deletion probe, HANDOFF.md §47)

§34's mutual-top doubling chains (`ro/sec34/mutual.py`) are necklaces of rings: ring `R_j` is
`U - c - L - d - U` with `U = T_{j-1}` (or the top doubler `X`), `L = T_j` (or the bottom token `B`),
2-state chain tokens `c`, `d` (one per lobe for `m = 1`) and twins `U.e ~ c.b`, `c.a ~ L.p`,
`U.f ~ d.b`, `d.a ~ L.p2`.  Every `T_j` is a cut vertex; its digraph is `p → p2 → {e, f} → p`.
They were the candidate for exponential walk-deletion-free runs.  They are not.

**Direct switch (the main mechanism, needs valid configurations).**  `T_j` moves from `p` straight
to `p2`, its two interface states towards the side `A` above it.  At that moment the twin of `p` is
free (`T_j` sits on `p`) and the twin of `p2` is free (`T_j` enters it): both upper neighbours point
away from `T_j`, so `A` is closed from inside (`nk_switch_inClosed`).  With the box lemma, after a
time where `T_j` is on a lobe it cannot return to `p` and then leave `p` again (`nk_switch_return`,
mirror `nk_switch_return'`): **`T_j` visits `{p, p2}` at most three times in a walk-deletion-free
run.**  The re-interleaving behind it: let the side above `T_j` run first, from a time where `T_j`
is on a lobe up to a later switch of `T_j`; then `T_j` and the rings below catch up with `p`, `p2`
free, and `T_j`'s lap between two entries into `p` is a single-token deletion.
* `nk_switch_inClosed`, `nk_first_move`, **`nk_switch_return`**, `nk_switch_return'`.

**Pair squeeze (second mechanism, no validity needed).**  Let `A₁` be everything below `U` and
`A₂` everything above `L`.  `A₁` is closed from inside when `c`, `d` are both on `a`, `A₂` when both
are on `b`.  Every move of `c` or `d` passes through one of these diagonal states.  If both cuts
are *pinched* (`U` returns to a lobe early and late, between times where it is off its lobes, and
likewise `L` to `p`), neither cut is ever closed from inside (`nk_pinched_open`), so `c`, `d` never
move (`nk_pair_still`, `nk_pair_const`), contradicting any return of `U` to `e` (`nk_squeeze`).
This covers variants in which `L` passes through a free state between `p` and `p2` (no switch).
* `NkRet`, `NkPinched`, **`nk_pinched_open`**, `nk_one_moves`, **`nk_pair_still`**,
  `nk_pair_const`, **`nk_squeeze`**.

**Paper consequences (report of 2026-11-03, necklaces).**
* *Necklace bound.*  From a valid start, each `T_j` has `≤ 3` visits to `{p, p2}` and `≤ 4` lobe
  stays; the return property transfers this along the rings (`c_j`, `d_j`: `≤ 4` stays on `a`,
  `≤ 5` on `b`; `X`: `≤ 6` stays per lobe).  **Every walk-deletion-free run, in particular every
  cheapest run, of the depth-`K` necklace with `m = 1` has at most `50 K + 36` moves**, and
  `O(K m²)` moves for chains of `m` tokens per lobe.  The interleaving–deletion conjecture holds
  for these families with a linear bound in `K`.
* The exponential runs of §34 (`130` moves at `K = 3`, `274` at `K = 4`) are not
  walk-deletion-free: `T₁` has at least `2^(K-1)` visits to `{p, p2}`, i.e. `≥ 4` for `K ≥ 3`.  (Independently, the top lock
  `X^L.p ~ X^R.p` is a bridge, and `lockBridge_bound` / `cut_once` apply to it.)
* `cv_free_entries` already gives a constant bound: every entry of `T_j` into `p2` is a *free*
  entry for the cut above `T_j` (never a relay entry), so the candidate fails at the doublers'
  upper side, not at their lobes.
-/

namespace MX

variable {k m : ℕ}

section Necklace

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A return across the cut `A` within `[t₁, t₂]`: some token is on the same state at both ends,
moves in between, and the twin of that state is owned on the other side of the cut. -/
def NkRet (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (A : Finset (Fin k)) (t₁ t₂ : ℕ) : Prop :=
  ∃ z s', t₁ ≤ t₂ ∧ conf t₂ z = conf t₁ z ∧ MovesIn o z t₁ t₂ ∧
    I.twin (conf t₁ z) = some s' ∧ (I.owner s' ∈ A ↔ z ∉ A)

/-- The cut `A` is *pinched*: a return across it that starts after a time where the outside is
closed ends no later than another return across it that ends before a later time where the
outside is closed begins. -/
def NkPinched (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (A : Finset (Fin k)) : Prop :=
  ∃ p₀ t₁ t₂ t₃ t₄ q₀, p₀ ≤ t₁ ∧ t₂ ≤ t₃ ∧ t₄ ≤ q₀ ∧ q₀ ≤ L ∧
    OutClosed I conf A p₀ ∧ OutClosed I conf A q₀ ∧ NkRet I conf o A t₁ t₂ ∧
    NkRet I conf o A t₃ t₄

/-- **A pinched cut is never closed from inside** in a walk-deletion-free run.  A closed time
after the early return contradicts the box lemma with the early return; a closed time before it
lies before the late return and contradicts the mirrored box lemma. -/
theorem nk_pinched_open (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    {A : Finset (Fin k)} (hp : NkPinched I conf o L A) : ∀ t ≤ L, ¬ InClosed I conf A t := by
  obtain ⟨p₀, t₁, t₂, t₃, t₄, q₀, h01, h23, h4q, hqL, hO₀, hOq, r₁, r₂⟩ := hp
  obtain ⟨z, s', h12, hs1, hm1, htw1, hx1⟩ := r₁
  obtain ⟨z', s'', h34, hs2, hm2, htw2, hx2⟩ := r₂
  intro t ht hin
  by_cases htt : t₂ ≤ t
  · exact cut_once hI h hw A (by omega) ht hO₀ hin h01 h12 htt hs1 hm1 htw1 hx1
  · exact cut_once' hI h hw A (by omega) hqL hin hOq (by omega) h34 h4q hs2 hm2 htw2 hx2

/-- One step moves at most one token: of two different tokens, one keeps its state. -/
lemma nk_one_moves (h : IsRun I conf o L) {c d : Fin k} (hcd : c ≠ d) {t : ℕ} (ht : t < L) :
    conf (t + 1) c = conf t c ∨ conf (t + 1) d = conf t d := by
  have hmv := h t ht
  cases hot : o t with
  | none =>
    rw [hot] at hmv
    left; rw [hmv]
  | some st =>
    obtain ⟨i, s⟩ := st
    rw [hot] at hmv
    by_cases hic : i = c
    · right
      have hdi : d ≠ i := by rw [hic]; exact Ne.symm hcd
      rw [hmv.2, Function.update_of_ne hdi]
    · left
      rw [hmv.2, Function.update_of_ne (Ne.symm hic)]

/-- **Two 2-state tokens closing two pinched cuts never move.**  Let `c ≠ d` take only the states
`ca, cb` and `da, db`; let `(ca, da)` close `A₁` and `(cb, db)` close `A₂` from inside.  If both
cuts are pinched, the pair `(c, d)` never changes in a walk-deletion-free run: it can only sit on
`(ca, db)` or `(cb, da)`, and a single move would pass through `(ca, da)` or `(cb, db)`. -/
theorem nk_pair_still (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    {A₁ A₂ : Finset (Fin k)} {c d : Fin k} {ca cb da db : Fin m} (hcd : c ≠ d)
    (hc : ∀ t ≤ L, conf t c = ca ∨ conf t c = cb) (hd : ∀ t ≤ L, conf t d = da ∨ conf t d = db)
    (h₁ : ∀ t ≤ L, conf t c = ca → conf t d = da → InClosed I conf A₁ t)
    (h₂ : ∀ t ≤ L, conf t c = cb → conf t d = db → InClosed I conf A₂ t)
    (hp₁ : NkPinched I conf o L A₁) (hp₂ : NkPinched I conf o L A₂) :
    ∀ t < L, conf (t + 1) c = conf t c ∧ conf (t + 1) d = conf t d := by
  have n₁ := nk_pinched_open hI h hw hp₁
  have n₂ := nk_pinched_open hI h hw hp₂
  -- at every time the pair is `(ca, db)` or `(cb, da)`
  have hca : ∀ t ≤ L, conf t c = ca → conf t d = db := by
    intro t ht hct
    rcases hd t ht with hdt | hdt
    · exact absurd (h₁ t ht hct hdt) (n₁ t ht)
    · exact hdt
  have hcb : ∀ t ≤ L, conf t c = cb → conf t d = da := by
    intro t ht hct
    rcases hd t ht with hdt | hdt
    · exact hdt
    · exact absurd (h₂ t ht hct hdt) (n₂ t ht)
  have hda : ∀ t ≤ L, conf t d = da → conf t c = cb := by
    intro t ht hdt
    rcases hc t ht with hct | hct
    · exact absurd (h₁ t ht hct hdt) (n₁ t ht)
    · exact hct
  have hdb : ∀ t ≤ L, conf t d = db → conf t c = ca := by
    intro t ht hdt
    rcases hc t ht with hct | hct
    · exact hct
    · exact absurd (h₂ t ht hct hdt) (n₂ t ht)
  intro t ht
  rcases nk_one_moves h hcd ht with hcs | hds
  · refine ⟨hcs, ?_⟩
    rcases hc t (by omega) with hct | hct
    · rw [hca t (by omega) hct, hca (t + 1) (by omega) (by rw [hcs]; exact hct)]
    · rw [hcb t (by omega) hct, hcb (t + 1) (by omega) (by rw [hcs]; exact hct)]
  · refine ⟨?_, hds⟩
    rcases hd t (by omega) with hdt | hdt
    · rw [hda t (by omega) hdt, hda (t + 1) (by omega) (by rw [hds]; exact hdt)]
    · rw [hdb t (by omega) hdt, hdb (t + 1) (by omega) (by rw [hds]; exact hdt)]

/-- The pair keeps its initial states throughout the run. -/
theorem nk_pair_const (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    {A₁ A₂ : Finset (Fin k)} {c d : Fin k} {ca cb da db : Fin m} (hcd : c ≠ d)
    (hc : ∀ t ≤ L, conf t c = ca ∨ conf t c = cb) (hd : ∀ t ≤ L, conf t d = da ∨ conf t d = db)
    (h₁ : ∀ t ≤ L, conf t c = ca → conf t d = da → InClosed I conf A₁ t)
    (h₂ : ∀ t ≤ L, conf t c = cb → conf t d = db → InClosed I conf A₂ t)
    (hp₁ : NkPinched I conf o L A₁) (hp₂ : NkPinched I conf o L A₂) :
    ∀ t ≤ L, conf t c = conf 0 c ∧ conf t d = conf 0 d := by
  have hst := nk_pair_still hI h hw hcd hc hd h₁ h₂ hp₁ hp₂
  intro t
  induction t with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨e₁, e₂⟩ := hst n (by omega)
    obtain ⟨f₁, f₂⟩ := ih (by omega)
    exact ⟨e₁.trans f₁, e₂.trans f₂⟩

/-- **The squeeze.**  Under the hypotheses of `nk_pair_still`, and if no token's digraph has a
self-loop, no token returns (with a move in between) to a state whose twin belongs to `c` or `d`:
by the return property the twin's owner would have to enter the twin in between, but `c` and `d`
never change state. -/
theorem nk_squeeze (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hloop : ∀ s, ¬ I.edge s s)
    {A₁ A₂ : Finset (Fin k)} {c d : Fin k} {ca cb da db : Fin m} (hcd : c ≠ d)
    (hc : ∀ t ≤ L, conf t c = ca ∨ conf t c = cb) (hd : ∀ t ≤ L, conf t d = da ∨ conf t d = db)
    (h₁ : ∀ t ≤ L, conf t c = ca → conf t d = da → InClosed I conf A₁ t)
    (h₂ : ∀ t ≤ L, conf t c = cb → conf t d = db → InClosed I conf A₂ t)
    (hp₁ : NkPinched I conf o L A₁) (hp₂ : NkPinched I conf o L A₂)
    {z : Fin k} {t₁ t₂ : ℕ} {s' : Fin m} (h2L : t₂ ≤ L)
    (hsame : conf t₂ z = conf t₁ z) (hmv : MovesIn o z t₁ t₂)
    (htw : I.twin (conf t₁ z) = some s') (hown : I.owner s' = c ∨ I.owner s' = d) : False := by
  have hst := nk_pair_still hI h hw hcd hc hd h₁ h₂ hp₁ hp₂
  have hret := (hw.delFree h).retProp
  obtain ⟨t₀, ht₀1, ht₀2, s₀, hot₀⟩ := hmv
  obtain ⟨t, ht1, ht2, i, s, hot, -, hts⟩ := hret z t₁ t₂ h2L hsame t₀ ht₀1 ht₀2 s₀ hot₀
  have hmv' := h t (by omega)
  rw [hot] at hmv'
  have hss : s = s' := by
    have := hI _ _ hts
    rw [htw] at this
    exact (Option.some.inj this).symm
  subst hss
  have hi : I.owner s = i := hmv'.1.2.1
  have hnew : conf (t + 1) i = s := by rw [hmv'.2, Function.update_self]
  have hedge : I.edge (conf t i) s := hmv'.1.1
  have hkeep : conf (t + 1) i = conf t i := by
    rcases hown with ho | ho
    · rw [ho] at hi; subst hi; exact (hst t (by omega)).1
    · rw [ho] at hi; subst hi; exact (hst t (by omega)).2
  rw [← hkeep, hnew] at hedge
  exact hloop s hedge

/-! ### Direct switches between two interface states -/

/-- **A direct switch closes the far side.**  Let every twin pair from an `A`-state to a state
outside `A` end at `p` or `p2` (`D`, the owner of `p` and `p2`, is a cut vertex whose interface
towards `A` is `{p, p2}`).  If `D` moves from `p` to `p2` at time `t` in a run through valid
configurations, `A` is closed from inside at `t`: the twin of `p` is free because `D` sits on `p`,
the twin of `p2` is free because `D` enters `p2`.  (In the doubling necklaces `D = T_j`,
`A` = everything above `T_j`, and both upper neighbours of `T_j` point away from it.) -/
theorem nk_switch_inClosed (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ j, I.owner (conf t j) = j)
    (hval : ∀ t ≤ L, ∀ i j, i ≠ j → I.twin (conf t i) ≠ some (conf t j))
    {A : Finset (Fin k)} {D : Fin k} {p p2 : Fin m}
    (hcut : ∀ s s', I.twin s = some s' → I.owner s ∈ A → I.owner s' ∉ A → s' = p ∨ s' = p2)
    {t : ℕ} (ht : t < L) (hD : conf t D = p) (hot : o t = some (D, p2)) :
    InClosed I conf A t := by
  intro j hj s' htw
  by_contra hs'
  have hjo := hown t (by omega) j
  rcases hcut (conf t j) s' htw (by rw [hjo]; exact hj) hs' with e | e
  · rw [e] at htw hs'
    have hDj : D ≠ j := by
      intro hDj
      apply hs'
      rw [← hD, hDj, hjo]
      exact hj
    exact hval t (by omega) D j hDj (by rw [hD]; exact hI _ _ htw)
  · rw [e] at htw hs'
    have hmv := h t ht
    rw [hot] at hmv
    have hjD : j ≠ D := by
      intro hjD
      apply hs'
      rw [hmv.1.2.1, ← hjD]
      exact hj
    exact hmv.1.2.2 j hjD (hI _ _ htw)

/-- The first move of a token in an interval starts from the state it had at the beginning. -/
lemma nk_first_move (h : IsRun I conf o L) {z : Fin k} {a b : ℕ} (hbL : b ≤ L)
    (hmv : MovesIn o z a b) :
    ∃ t, a ≤ t ∧ t < b ∧ (∃ s, o t = some (z, s)) ∧ conf t z = conf a z := by
  classical
  obtain ⟨t₀, h1, h2, s₀, hot⟩ := hmv
  have hex : ∃ n, ∃ s, o (a + n) = some (z, s) :=
    ⟨t₀ - a, s₀, by rw [Nat.add_sub_cancel' h1]; exact hot⟩
  have hle : Nat.find hex ≤ t₀ - a :=
    Nat.find_min' hex ⟨s₀, by rw [Nat.add_sub_cancel' h1]; exact hot⟩
  have hstill : ∀ i ≤ Nat.find hex, conf (a + i) z = conf a z := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hst := h (a + i) (by omega)
      have hnp : ¬ ∃ s, o (a + i) = some (z, s) := Nat.find_min hex (by omega)
      rw [← ih (by omega), show a + (i + 1) = a + i + 1 by omega]
      cases hot' : o (a + i) with
      | none => rw [hot'] at hst; rw [hst]
      | some st =>
        obtain ⟨j, s⟩ := st
        rw [hot'] at hst
        have hjz : j ≠ z := fun e => hnp ⟨s, by rw [hot', e]⟩
        rw [hst.2, Function.update_of_ne (Ne.symm hjz)]
  exact ⟨a + Nat.find hex, by omega, by omega, Nat.find_spec hex, hstill _ le_rfl⟩

/-- **Switch after a return (early form).**  In a walk-deletion-free run through valid
configurations, let `D`'s interface towards `A` be `{p, p2}`, with `p`'s twin owned in `A`, and let
`D`'s only arc out of `p` lead to `p2`.  Then after a time `p₀` at which `A`'s outside is closed
(`D` off `p` and `p2`), `D` cannot return to `p` and afterwards leave `p` again: the departure is a
switch `p → p2`, which closes `A` from inside (`nk_switch_inClosed`), and the box lemma
(`cut_once`) forbids the return in between.  So `D` visits `{p, p2}` at most three times, the last
visit never ending. -/
theorem nk_switch_return (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t ≤ L, ∀ j, I.owner (conf t j) = j)
    (hval : ∀ t ≤ L, ∀ i j, i ≠ j → I.twin (conf t i) ≠ some (conf t j))
    {A : Finset (Fin k)} {D : Fin k} {p p2 : Fin m}
    (hcut : ∀ s s', I.twin s = some s' → I.owner s ∈ A → I.owner s' ∉ A → s' = p ∨ s' = p2)
    (hpA : ∃ s', I.twin p = some s' ∧ I.owner s' ∈ A) (hDA : D ∉ A)
    (hexit : ∀ s, I.edge p s → s = p2)
    {p₀ t₁ t₂ t₃ : ℕ} (h01 : p₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h3L : t₃ ≤ L)
    (hO : OutClosed I conf A p₀) (hD1 : conf t₁ D = p) (hD2 : conf t₂ D = p)
    (hmv₁ : MovesIn o D t₁ t₂) (hmv₂ : MovesIn o D t₂ t₃) : False := by
  obtain ⟨t, ht2, ht3, ⟨s, hot⟩, hDt⟩ := nk_first_move h h3L hmv₂
  rw [hD2] at hDt
  have hmv := h t (by omega)
  rw [hot] at hmv
  have hs : s = p2 := hexit s (by rw [← hDt]; exact hmv.1.1)
  subst hs
  obtain ⟨s', htw, hs'A⟩ := hpA
  exact cut_once hI h hw A (by omega) (by omega) hO
    (nk_switch_inClosed hI h hown hval hcut (by omega) hDt hot) h01 h12 ht2
    (by rw [hD2, hD1]) hmv₁ (by rw [hD1]; exact htw) ⟨fun _ => hDA, fun _ => hs'A⟩

/-- **Switch before a return (late form)**, the time mirror: after a switch `p → p2` of `D`, `D`
cannot return to `p` before a time `q₀` at which `A`'s outside is closed. -/
theorem nk_switch_return' (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t ≤ L, ∀ j, I.owner (conf t j) = j)
    (hval : ∀ t ≤ L, ∀ i j, i ≠ j → I.twin (conf t i) ≠ some (conf t j))
    {A : Finset (Fin k)} {D : Fin k} {p p2 : Fin m}
    (hcut : ∀ s s', I.twin s = some s' → I.owner s ∈ A → I.owner s' ∉ A → s' = p ∨ s' = p2)
    (hpA : ∃ s', I.twin p = some s' ∧ I.owner s' ∈ A) (hDA : D ∉ A)
    {t t₁ t₂ q₀ : ℕ} (ht : t < L) (hDt : conf t D = p) (hot : o t = some (D, p2))
    (ht1 : t ≤ t₁) (h12 : t₁ ≤ t₂) (h2q : t₂ ≤ q₀) (hqL : q₀ ≤ L)
    (hO : OutClosed I conf A q₀) (hD1 : conf t₁ D = p) (hD2 : conf t₂ D = p)
    (hmv : MovesIn o D t₁ t₂) : False := by
  obtain ⟨s', htw, hs'A⟩ := hpA
  exact cut_once' hI h hw A (by omega) hqL (nk_switch_inClosed hI h hown hval hcut ht hDt hot) hO
    ht1 h12 h2q (by rw [hD2, hD1]) hmv (by rw [hD1]; exact htw) ⟨fun _ => hDA, fun _ => hs'A⟩

end Necklace

end MX
