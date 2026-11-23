import StripsOneOne.MXLapSwap

/-!
# Multi-token rescheduling, joint collapse at a lock, non-circular lap charge (§47, UB round 18)

Round 17 (`MXLapSwap`) showed that every single-token exchange is a rescheduling of one token in the
arena of the others, blocked exactly by holds, and that a figure-eight of `w` at its centre `P'`
survives all of them under an anti-phase hold pattern (fan-in by the lock partner `z` and an upper
token).  This file treats several tokens jointly.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms; any MX instance with
symmetric twins).
* *Joint rescheduling.*  `OutMv`, `KChg`, `jrsO`, `JResched` (new joint configurations `C` of a token
  set `K` on a window: agree outside the window and off `K`, `K` still across outside moves, one
  `K`-change per slot along an arc of its owner, **dynamic exclusion** — checked only right after a
  change of `z ∈ K` or an outside move), **`jresched_run`**, `kMv`, `jchg`, **`jresched_moves`**
  (`moves' + #K-moves(window) = moves + #change slots`), **`jresched_ge`** (in a cheapest run the
  restriction to any group `K` is a cheapest time-dependent path of the group in the arena of the
  rest), **`jresched_shortest`**, **`jresched_block`** (exact obstruction: only collisions with the
  twin of a `K`-state right after a change or an outside move), **`resched_joint`** (round 17's
  `Resched` is the case `K = {w}`).
* *Joint collapse.*  **`group_ret`** (a group whose configuration recurs needs an OUTSIDE entry into
  the twin of one of its states), **`lock_ret`** (pair `w, z` with `twin (state of w)` owned by `z`:
  only an outside entry into the twin of `z`'s state counts), **`eight_pair`** (a figure-eight — any
  excursion — of `w` at its centre during which its lock partner returns to its state `y` needs an
  outside eviction of `y`; holds on `w`'s branches, by `z` or by anybody, are irrelevant),
  `eight_partner_only` (held only by the pair ⇒ no such excursion).
* *A genuinely joint exchange.*  `detC`, **`partner_shortcut`**: if during `w`'s excursion the partner
  moves from `y` to `y'` (last entry `e'`) and `y → y'` is an arc, an outside token evicts `z` from `y`
  before `e'`; otherwise `w` stays on its centre and `z` jumps `y → y'` directly (neither token alone
  can be rescheduled: `z`'s detour pushes `w`'s centre).
* *Non-circular lap charge.*  `card_le_of_between`, `entWith` (entries of `w` into `x` while `z` sits
  on `y`), `outEnt` (entries into `twin y` by tokens outside `{w, z}`), **`lock_reent_card`**
  (`#entWith ≤ 1 + #outEnt`), **`lock_ent_card`** (`#entries(w, P') ≤ m + Σ_y #outEnt(w, z, y)`:
  `w`'s returns to its centre are paid one level up, by outside evictions of the PARTNER's parking
  states — unlike `lock_exact`, which is circular), `outEnt_empty`, **`lock_once`** (an upper token
  enters one tooth at most once while the partner is parked on another of its teeth).

**Paper (ro/sec47/paths.md, UB-36, UB-37).**  The lock charge turns the bite lemma into a tooth count:
the gain of a level is the number of distinct partner parking states whose twins one upper lap
enters; one tooth per lap gives `N_w ≤ N_up + m`.  The surviving pattern is a *switch gear*: the
lower lock pair's configuration graph under the upper occupancy is a path whose two ends are the only
configurations compatible with the holder, every alternation of the toothed upper token between its
teeth forces a full traversal, and a lap `Q → Y₁ → Y₂ → Q` alternates twice.  It is consistent with
every window, lock and pair constraint proved so far (`lock_ret`, `partner_shortcut`, `lock_once`
included); compounding it needs, per level, a lock pair whose first token carries the teeth (twinned
down) and whose partner carries parking states (twinned up).
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### Multi-token rescheduling -/

section JResched

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Step `t` is a move of a token outside `K`. -/
def OutMv (o : ℕ → Option (Fin k × Fin m)) (K : Finset (Fin k)) (t : ℕ) : Prop :=
  ∃ j s, o t = some (j, s) ∧ j ∉ K

/-- Some token of `K` changes its state at step `t` of the new configurations `C`. -/
def KChg (K : Finset (Fin k)) (C : ℕ → Conf k m) (t : ℕ) : Prop :=
  ∃ z ∈ K, C (t + 1) z ≠ C t z

open Classical in
/-- The jointly rescheduled steps: inside `[t₀, t₂)`, every step that is not a move of a token
outside `K` becomes the move of the (unique) `K`-token that changes in `C`, or a stutter. -/
noncomputable def jrsO (o : ℕ → Option (Fin k × Fin m)) (K : Finset (Fin k)) (t₀ t₂ : ℕ)
    (C : ℕ → Conf k m) : ℕ → Option (Fin k × Fin m) := fun t =>
  if t₀ ≤ t ∧ t < t₂ ∧ ¬ OutMv o K t then
    (if h : KChg K C t then some (h.choose, C (t + 1) h.choose) else none)
  else o t

/-- A joint rescheduling of the tokens of `K` on the window `[t₀, t₂]`: the new configurations `C`
agree with the old ones outside the window and on every token outside `K`, keep `K` still across
outside moves, change at most one `K`-token per slot, along an arc of its owner, and satisfy
**dynamic exclusion**: right after a change of `z ∈ K`, or right after a move of an outside token
`j`, the twin of `z`'s state is not `j`'s state. -/
structure JResched (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (K : Finset (Fin k)) (t₀ t₂ : ℕ) (C : ℕ → Conf k m) : Prop where
  out : ∀ t, (t ≤ t₀ ∨ t₂ ≤ t) → C t = conf t
  rest : ∀ t j, j ∉ K → C t j = conf t j
  busy : ∀ t, t₀ ≤ t → t < t₂ → OutMv o K t → ∀ z ∈ K, C (t + 1) z = C t z
  one : ∀ t, t₀ ≤ t → t < t₂ → ∀ z ∈ K, ∀ z' ∈ K, C (t + 1) z ≠ C t z →
    C (t + 1) z' ≠ C t z' → z = z'
  arc : ∀ t, t₀ ≤ t → t < t₂ → ∀ z ∈ K, C (t + 1) z ≠ C t z →
    I.edge (C t z) (C (t + 1) z) ∧ I.owner (C (t + 1) z) = z
  free : ∀ t, t₀ ≤ t → t < t₂ → ∀ z ∈ K, ∀ j, j ≠ z →
    (C (t + 1) z ≠ C t z ∨ (j ∉ K ∧ ∃ s, o t = some (j, s))) →
    I.twin (C (t + 1) z) ≠ some (C (t + 1) j)

lemma kchg_choose {K : Finset (Fin k)} {C : ℕ → Conf k m} {t : ℕ} (h : KChg K C t) :
    h.choose ∈ K ∧ C (t + 1) h.choose ≠ C t h.choose :=
  h.choose_spec

/-- **Joint rescheduling gives a run.** -/
theorem jresched_run (hI : I.SymmTwin) (h : IsRun I conf o L) {K : Finset (Fin k)} {t₀ t₂ : ℕ}
    {C : ℕ → Conf k m} (hr : JResched I conf o K t₀ t₂ C) :
    IsRun I C (jrsO o K t₀ t₂ C) L := by
  classical
  intro t ht
  have hold := h t ht
  by_cases hwin : t₀ ≤ t ∧ t < t₂
  · by_cases hoth : OutMv o K t
    · obtain ⟨j, s, hot, hjK⟩ := hoth
      have hO : jrsO o K t₀ t₂ C t = some (j, s) := by
        have : ¬ (t₀ ≤ t ∧ t < t₂ ∧ ¬ OutMv o K t) := fun hh => hh.2.2 ⟨j, s, hot, hjK⟩
        simp only [jrsO, this, ite_false, hot]
      rw [hot] at hold
      obtain ⟨⟨he, hown, hfr⟩, hnext⟩ := hold
      have hj1 : C (t + 1) j = s := by
        rw [hr.rest _ _ hjK, hnext, Function.update_self]
      have hstayK : ∀ z ∈ K, C (t + 1) z = C t z :=
        hr.busy t hwin.1 hwin.2 ⟨j, s, hot, hjK⟩
      rw [hO]
      refine ⟨⟨by rw [hr.rest _ _ hjK]; exact he, hown, ?_⟩, ?_⟩
      · intro i hij
        by_cases hiK : i ∈ K
        · intro htw
          have h2 : I.twin (C (t + 1) i) = some s := by
            rw [hstayK i hiK]; exact hI _ _ htw
          apply hr.free t hwin.1 hwin.2 i hiK j (fun e => hij e.symm)
            (Or.inr ⟨hjK, s, hot⟩)
          rw [h2, hj1]
        · rw [hr.rest _ _ hiK]; exact hfr i hij
      · funext i
        by_cases hiK : i ∈ K
        · have hij : i ≠ j := fun e => hjK (e ▸ hiK)
          rw [hstayK i hiK, Function.update_of_ne hij]
        · rw [hr.rest _ _ hiK, hnext]
          by_cases hij : i = j
          · subst hij; simp
          · rw [Function.update_of_ne hij, Function.update_of_ne hij, hr.rest _ _ hiK]
    · -- no outside move: outside tokens stay
      have hstay : ∀ i, i ∉ K → C (t + 1) i = C t i := by
        intro i hiK
        rw [hr.rest _ _ hiK, hr.rest _ _ hiK]
        apply run_other h ht
        intro s hos
        exact hoth ⟨i, s, hos, hiK⟩
      by_cases hch : KChg K C t
      · have hO : jrsO o K t₀ t₂ C t = some (hch.choose, C (t + 1) hch.choose) := by
          simp [jrsO, hwin, hoth, hch]
        rw [hO]
        obtain ⟨hzK, hzc⟩ := kchg_choose hch
        set z := hch.choose
        have hothers : ∀ i, i ≠ z → C (t + 1) i = C t i := by
          intro i hiz
          by_cases hiK : i ∈ K
          · by_contra hne
            exact hiz (hr.one t hwin.1 hwin.2 i hiK z hzK hne hzc)
          · exact hstay i hiK
        obtain ⟨he, hown⟩ := hr.arc t hwin.1 hwin.2 z hzK hzc
        refine ⟨⟨he, hown, ?_⟩, ?_⟩
        · intro j hjz
          rw [← hothers j hjz]
          exact hr.free t hwin.1 hwin.2 z hzK j hjz (Or.inl hzc)
        · funext i
          by_cases hiz : i = z
          · rw [hiz, Function.update_self]
          · rw [Function.update_of_ne hiz, hothers i hiz]
      · have hO : jrsO o K t₀ t₂ C t = none := by
          simp [jrsO, hwin, hoth, hch]
        rw [hO]
        show C (t + 1) = C t
        funext i
        by_cases hiK : i ∈ K
        · by_contra hne
          exact hch ⟨i, hiK, hne⟩
        · exact hstay i hiK
  · have hO : jrsO o K t₀ t₂ C t = o t := by
      have : ¬ (t₀ ≤ t ∧ t < t₂ ∧ ¬ OutMv o K t) := fun hh => hwin ⟨hh.1, hh.2.1⟩
      simp only [jrsO, this, ite_false]
    have h1 : C t = conf t := hr.out t (by omega)
    have h2 : C (t + 1) = conf (t + 1) := hr.out (t + 1) (by omega)
    rw [hO, h1, h2]
    exact hold

/-- The moves of `K`-tokens inside the window. -/
noncomputable def kMv (o : ℕ → Option (Fin k × Fin m)) (K : Finset (Fin k)) (t₀ t₂ L : ℕ) :
    Finset ℕ :=
  open Classical in
  (Finset.range L).filter (fun t => t₀ ≤ t ∧ t < t₂ ∧ ∃ z ∈ K, ∃ s, o t = some (z, s))

/-- The slots of the window at which some `K`-token changes in `C`. -/
noncomputable def jchg (K : Finset (Fin k)) (C : ℕ → Conf k m) (t₀ t₂ L : ℕ) : Finset ℕ :=
  open Classical in (Finset.range L).filter (fun t => t₀ ≤ t ∧ t < t₂ ∧ KChg K C t)

/-- **Cost of a joint rescheduling**: `moves' + #(old K-moves in the window) = moves + #(change
slots)`. -/
theorem jresched_moves {K : Finset (Fin k)} {t₀ t₂ : ℕ} {C : ℕ → Conf k m}
    (hbusy : ∀ t, t₀ ≤ t → t < t₂ → OutMv o K t → ∀ z ∈ K, C (t + 1) z = C t z) :
    nMoves (jrsO o K t₀ t₂ C) L + (kMv o K t₀ t₂ L).card =
      nMoves o L + (jchg K C t₀ t₂ L).card := by
  classical
  unfold nMoves kMv jchg
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases hwin : t₀ ≤ t ∧ t < t₂
  · by_cases hoth : OutMv o K t
    · obtain ⟨j, s, hot, hjK⟩ := hoth
      have hst := hbusy t hwin.1 hwin.2 ⟨j, s, hot, hjK⟩
      have hO : jrsO o K t₀ t₂ C t = o t := by
        have : ¬ (t₀ ≤ t ∧ t < t₂ ∧ ¬ OutMv o K t) := fun hh => hh.2.2 ⟨j, s, hot, hjK⟩
        simp only [jrsO, this, ite_false]
      have hnC : ¬ KChg K C t := by
        rintro ⟨z, hz, hne⟩; exact hne (hst z hz)
      simp [hO, hot, hnC, hjK]
    · have hO : jrsO o K t₀ t₂ C t =
          if h : KChg K C t then some (h.choose, C (t + 1) h.choose) else none := by
        simp [jrsO, hwin, hoth]
      rw [hO]
      have hK : (o t ≠ none) ↔ ∃ z ∈ K, ∃ s, o t = some (z, s) := by
        constructor
        · intro hne
          obtain ⟨⟨z, s⟩, hzs⟩ := Option.ne_none_iff_exists'.1 hne
          refine ⟨z, ?_, s, hzs⟩
          by_contra hzK; exact hoth ⟨z, s, hzs, hzK⟩
        · rintro ⟨z, -, s, hzs⟩; simp [hzs]
      by_cases hch : KChg K C t
      · by_cases hm : ∃ z ∈ K, ∃ s, o t = some (z, s)
        · simp [hch, hm, hwin, hK.2 hm]
        · have : o t = none := by
            by_contra hne; exact hm (hK.1 hne)
          simp [hch, hwin, this]
      · by_cases hm : ∃ z ∈ K, ∃ s, o t = some (z, s)
        · simp [hch, hm, hwin, hK.2 hm]
        · have : o t = none := by
            by_contra hne; exact hm (hK.1 hne)
          simp [hch, hwin, this]
  · have hO : jrsO o K t₀ t₂ C t = o t := by
      have : ¬ (t₀ ≤ t ∧ t < t₂ ∧ ¬ OutMv o K t) := fun hh => hwin ⟨hh.1, hh.2.1⟩
      simp only [jrsO, this, ite_false]
    rw [hO]
    by_cases h3 : t₀ ≤ t
    · have h4 : ¬ t < t₂ := fun h4 => hwin ⟨h3, h4⟩
      simp [h3, h4]
    · simp [h3]

lemma jrsC_zero {K : Finset (Fin k)} {t₀ t₂ : ℕ} {C : ℕ → Conf k m}
    (hr : JResched I conf o K t₀ t₂ C) : C 0 = conf 0 := hr.out 0 (Or.inl (Nat.zero_le _))

lemma jrsC_end {K : Finset (Fin k)} {t₀ t₂ : ℕ} {C : ℕ → Conf k m}
    (hr : JResched I conf o K t₀ t₂ C) (ht₂ : t₂ ≤ L) : C L = conf L := hr.out L (Or.inr ht₂)

/-- **Joint optimality.**  In a cheapest run no joint rescheduling of a token set `K` (all outside
moves fixed) uses fewer change slots than `K` has moves in the window: the restriction of a
cheapest run to `K` is a cheapest time-dependent path of the group `K` in the arena of the rest. -/
theorem jresched_ge (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {K : Finset (Fin k)}
    {t₀ t₂ : ℕ} {C : ℕ → Conf k m} (ht₂ : t₂ ≤ L) (hr : JResched I conf o K t₀ t₂ C) :
    (kMv o K t₀ t₂ L).card ≤ (jchg K C t₀ t₂ L).card := by
  have hrun := jresched_run hI hsh.1 hr
  have := hsh.2 _ ⟨_, _, L, hrun, jrsC_zero hr, jrsC_end hr ht₂, rfl⟩
  have hm := jresched_moves (L := L) hr.busy
  omega

/-- A joint rescheduling of a cheapest run that does not add change slots is again cheapest. -/
theorem jresched_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {K : Finset (Fin k)}
    {t₀ t₂ : ℕ} {C : ℕ → Conf k m} (ht₂ : t₂ ≤ L) (hr : JResched I conf o K t₀ t₂ C)
    (hle : (jchg K C t₀ t₂ L).card ≤ (kMv o K t₀ t₂ L).card) :
    IsShortest I C (jrsO o K t₀ t₂ C) L := by
  refine ⟨jresched_run hI hsh.1 hr, fun N hN => ?_⟩
  rw [jrsC_zero hr, jrsC_end hr ht₂] at hN
  have := hsh.2 N hN
  have hm := jresched_moves (L := L) hr.busy
  omega

/-- **Exact obstruction to joint exchanges.**  In a cheapest run, every joint trajectory of `K`
that fits the slots (agrees outside the window and off `K`, still across outside moves, one change
per slot, arcs at changes) and uses fewer change slots than `K` has moves in the window violates
dynamic exclusion: right after a change of some `z ∈ K` (or an outside move of `j`), `j` sits on
the twin of `z`'s state.  Holds by `K`-tokens on each other are part of the trajectory and can be
moved away jointly; only the listed collisions block. -/
theorem jresched_block (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {K : Finset (Fin k)}
    {t₀ t₂ : ℕ} {C : ℕ → Conf k m} (ht₂ : t₂ ≤ L)
    (hout : ∀ t, (t ≤ t₀ ∨ t₂ ≤ t) → C t = conf t) (hrest : ∀ t j, j ∉ K → C t j = conf t j)
    (hbusy : ∀ t, t₀ ≤ t → t < t₂ → OutMv o K t → ∀ z ∈ K, C (t + 1) z = C t z)
    (hone : ∀ t, t₀ ≤ t → t < t₂ → ∀ z ∈ K, ∀ z' ∈ K, C (t + 1) z ≠ C t z →
      C (t + 1) z' ≠ C t z' → z = z')
    (harc : ∀ t, t₀ ≤ t → t < t₂ → ∀ z ∈ K, C (t + 1) z ≠ C t z →
      I.edge (C t z) (C (t + 1) z) ∧ I.owner (C (t + 1) z) = z)
    (hlt : (jchg K C t₀ t₂ L).card < (kMv o K t₀ t₂ L).card) :
    ∃ t, t₀ ≤ t ∧ t < t₂ ∧ ∃ z ∈ K, ∃ j, j ≠ z ∧
      (C (t + 1) z ≠ C t z ∨ (j ∉ K ∧ ∃ s, o t = some (j, s))) ∧
      I.twin (C (t + 1) z) = some (C (t + 1) j) := by
  by_contra hno
  push Not at hno
  have := jresched_ge hI hsh ht₂
    ⟨hout, hrest, hbusy, hone, harc, fun t h1 h2 z hz j hjz hc => hno t h1 h2 z hz j hjz hc⟩
  omega

/-- The single-token rescheduling of round 17 is the case `K = {w}`. -/
theorem resched_joint {w : Fin k} {t₀ t₂ : ℕ} {g : ℕ → Fin m}
    (hr : Resched I conf o w t₀ t₂ g) : JResched I conf o {w} t₀ t₂ (rsC conf w g) := by
  have hOut : ∀ t, OutMv o {w} t ↔ OtherMv o w t := by
    intro t; simp [OutMv, OtherMv]
  refine ⟨fun t ht => rsC_eq (hr.out t ht), fun t j hj => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mem_singleton] at hj; exact rsC_other conf g t hj
  · intro t h1 h2 hO z hz
    rw [Finset.mem_singleton] at hz; subst hz
    rw [rsC_self, rsC_self]; exact hr.busy t h1 h2 ((hOut t).1 hO)
  · intro t _ _ z hz z' hz' _ _
    rw [Finset.mem_singleton] at hz hz'; rw [hz, hz']
  · intro t h1 h2 z hz hne
    rw [Finset.mem_singleton] at hz; subst hz
    rw [rsC_self, rsC_self] at hne ⊢
    exact hr.arc t h1 h2 hne
  · intro t h1 h2 z hz j hjz _
    rw [Finset.mem_singleton] at hz; subst hz
    rw [rsC_self, rsC_other conf g _ hjz]
    exact hr.free (t + 1) (by omega) (by omega) j hjz

end JResched

/-! ### Joint collapse at a lock -/

section Joint

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Group return.**  In a cheapest run, if every token of `K` is on the same state at `a` and `b`
and some token of `K` moves in between, some token OUTSIDE `K` enters, in `[a, b)`, the twin of a
state occupied by `K` at `a` (joint window deletion with one common window). -/
theorem group_ret (hsh : IsShortest I conf o L) (K : Finset (Fin k)) {a b : ℕ} (hb : b ≤ L)
    (hK : ∀ z ∈ K, conf b z = conf a z) {t₀ : ℕ} {z₀ : Fin k} {s₀ : Fin m} (h1 : a ≤ t₀)
    (h2 : t₀ < b) (hz₀ : z₀ ∈ K) (hot : o t₀ = some (z₀, s₀)) :
    ∃ t, a ≤ t ∧ t < b ∧ ∃ i s, o t = some (i, s) ∧ i ∉ K ∧ ∃ z ∈ K,
      I.twin s = some (conf a z) := by
  obtain ⟨t, -, i, s, hot', hnd, z, hz, -, ht1, ht2, htw⟩ :=
    blocked_of_shortest hsh K (fun _ => a) (fun _ => b) (fun z hz => ⟨hb, hK z hz⟩)
      (by omega) hot ⟨hz₀, h1, h2⟩
  refine ⟨t, ht1, ht2, i, s, hot', fun hiK => hnd ⟨hiK, ht1, ht2⟩, z, hz, htw⟩

/-- **Joint collapse at a lock.**  Let `w ≠ z`, and let the twin of `w`'s state `x = conf a w` (if
any) be owned by `z` — e.g. `x = P'`, `twin P' = P`, `owner P = z`.  In a cheapest run, if `w` is on
`x` and `z` on `y` at both `a` and `b`, and `w` or `z` moves in between, then a token outside
`{w, z}` enters `twin y` during `[a, b)`.  No hold on `w`'s branches (by `z` or by anybody) enters
the condition: only an outside eviction of the partner's parking state `y` protects the pair. -/
theorem lock_ret (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z : Fin k} (hwz : w ≠ z)
    {a b : ℕ} (hb : b ≤ L) (hw : conf b w = conf a w) (hz : conf b z = conf a z)
    (hx : ∀ x', I.twin (conf a w) = some x' → I.owner x' = z)
    {t₀ : ℕ} {z₀ : Fin k} {s₀ : Fin m} (h1 : a ≤ t₀) (h2 : t₀ < b) (hz₀ : z₀ = w ∨ z₀ = z)
    (hot : o t₀ = some (z₀, s₀)) :
    ∃ t, a ≤ t ∧ t < b ∧ ∃ i s, o t = some (i, s) ∧ i ≠ w ∧ i ≠ z ∧
      I.twin s = some (conf a z) := by
  classical
  obtain ⟨t, ht1, ht2, i, s, hot', hiK, u, hu, htw⟩ :=
    group_ret hsh {w, z} hb (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hw
      · exact hz) h1 h2 (by rcases hz₀ with rfl | rfl <;> simp) hot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiK
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  refine ⟨t, ht1, ht2, i, s, hot', hiK.1, hiK.2, ?_⟩
  rcases hu with rfl | rfl
  · exfalso
    have hown : I.owner s = i := owner_mover hsh.1 (by omega) hot'
    have := hx s (hI _ _ htw)
    exact hiK.2 (hown.symm.trans this)
  · exact htw

/-- **Joint collapse of a figure-eight.**  In a cheapest run let `w` leave its centre `P` at `d`
and re-enter it at `r` (any excursion: a single lap, a figure-eight `P → a → P → b → P`, …), where
`twin P` is owned by `w`'s lock partner `z` (or `P` is untwinned).  If `z` is on the same state `y`
at `d` and at `r + 1`, then a token outside `{w, z}` enters `twin y` during `[d, r)`.  Branch holds
(`branch_hold`, `eight_holds`) are irrelevant here: the excursion is protected only by an outside
eviction of the partner. -/
theorem eight_pair (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z : Fin k} (hwz : w ≠ z)
    {d r : ℕ} (hdr : d < r) (hrL : r < L) {P a y : Fin m} (hd : conf d w = P)
    (hod : o d = some (w, a)) (hor : o r = some (w, P))
    (hP : ∀ x', I.twin P = some x' → I.owner x' = z) (hzd : conf d z = y)
    (hzr : conf (r + 1) z = y) :
    ∃ t, d ≤ t ∧ t < r ∧ ∃ i s, o t = some (i, s) ∧ i ≠ w ∧ i ≠ z ∧ I.twin s = some y := by
  have hP1 : conf (r + 1) w = P := conf_after_move hsh.1 hrL hor
  obtain ⟨t, ht1, ht2, i, s, hot, hiw, hiz, htw⟩ :=
    lock_ret hI hsh hwz (a := d) (b := r + 1) (by omega) (by rw [hP1, hd]) (by rw [hzr, hzd])
      (by rw [hd]; exact hP) (le_refl d) (by omega) (Or.inl rfl) hod
  rw [hzd] at htw
  have htr : t ≠ r := by
    rintro rfl
    rw [hor] at hot
    exact hiw (Prod.mk.inj (Option.some.inj hot)).1.symm
  exact ⟨t, ht1, by omega, i, s, hot, hiw, hiz, htw⟩

/-- A figure-eight held only by the pair itself collapses: if, during `[d, r)`, every entry into
`twin y` is made by `w` or `z`, there is no such excursion in a cheapest run. -/
theorem eight_partner_only (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z : Fin k}
    (hwz : w ≠ z) {d r : ℕ} (hdr : d < r) (hrL : r < L) {P a y : Fin m} (hd : conf d w = P)
    (hod : o d = some (w, a)) (hor : o r = some (w, P))
    (hP : ∀ x', I.twin P = some x' → I.owner x' = z) (hzd : conf d z = y)
    (hzr : conf (r + 1) z = y)
    (honly : ∀ t, d ≤ t → t < r → ∀ i s, o t = some (i, s) → I.twin s = some y → i = w ∨ i = z) :
    False := by
  obtain ⟨t, h1, h2, i, s, hot, hiw, hiz, htw⟩ :=
    eight_pair hI hsh hwz hdr hrL hd hod hor hP hzd hzr
  rcases honly t h1 h2 i s hot htw with h | h
  · exact hiw h
  · exact hiz h

end Joint

/-! ### Non-circular lap charge at a lock -/

section Charge

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- If between any two elements of `A` lies an element of `B`, then `|A| ≤ 1 + |B|`. -/
lemma card_le_of_between {A B : Finset ℕ}
    (h : ∀ a₀ ∈ A, ∀ a ∈ A, a₀ < a → ∃ b ∈ B, a₀ < b ∧ b < a) : A.card ≤ 1 + B.card := by
  classical
  set R := A.filter (fun a => ∃ a₀ ∈ A, a₀ < a) with hR
  have h1 : A.card ≤ 1 + R.card := by
    set F := A.filter (fun a => ¬ ∃ a₀ ∈ A, a₀ < a) with hF
    have hF1 : F.card ≤ 1 := by
      refine Finset.card_le_one.2 (fun x hx y hy => ?_)
      rw [hF, Finset.mem_filter] at hx hy
      rcases Nat.lt_trichotomy x y with hlt | heq | hgt
      · exact absurd ⟨x, hx.1, hlt⟩ hy.2
      · exact heq
      · exact absurd ⟨y, hy.1, hgt⟩ hx.2
    have hsub : A ⊆ F ∪ R := by
      intro a ha
      by_cases hx : ∃ a₀ ∈ A, a₀ < a
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, hx⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, hx⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have h2 : R.card ≤ B.card := by
    refine Gain.card_le_of_charge
      (P := fun a b => a ∈ A ∧ b < a ∧ ∀ u ∈ A, b ≤ u → u < a → False) ?_ ?_
    · intro a ha
      rw [hR, Finset.mem_filter] at ha
      obtain ⟨haA, a₁, ha₁, hlt⟩ := ha
      obtain ⟨a₀, ha₀, ha₀A, hlast⟩ := Repeat.prev_of (P := fun t => t ∈ A) ⟨a₁, hlt, ha₁⟩
      obtain ⟨b, hb, hb1, hb2⟩ := h a₀ ha₀A a haA ha₀
      exact ⟨b, hb, haA, hb2, fun u hu q1 q2 => hlast u (by omega) q2 hu⟩
    · rintro a₁ a₂ b ⟨h1A, h1b, h1n⟩ ⟨h2A, h2b, h2n⟩
      rcases Nat.lt_trichotomy a₁ a₂ with hlt | heq | hgt
      · exact (h2n a₁ h1A (by omega) hlt).elim
      · exact heq
      · exact (h1n a₂ h2A (by omega) hgt).elim
  omega

open Classical in
/-- Entries of `w` into `x` made while `z` sits on `y`. -/
noncomputable def entWith (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (w z : Fin k) (x y : Fin m) : Finset ℕ :=
  (Finset.range L).filter (fun e => o e = some (w, x) ∧ conf e z = y)

open Classical in
/-- Entries into the twin of `y` by tokens outside `{w, z}` (outside evictions of `y`). -/
noncomputable def outEnt (I : Inst k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (w z : Fin k)
    (y : Fin m) : Finset ℕ :=
  (Finset.range L).filter (fun t => ∃ i s, o t = some (i, s) ∧ i ≠ w ∧ i ≠ z ∧ I.twin s = some y)

/-- **Non-circular lap charge at a lock.**  Let the twin of `x` (if any) be owned by `z ≠ w`.  In a
cheapest run, the entries of `w` into `x` made while `z` sits on `y` are at most `1 +` the outside
evictions of `y` (entries into `twin y` by tokens outside `{w, z}`). -/
theorem lock_reent_card (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z : Fin k}
    (hwz : w ≠ z) {x : Fin m} (hx : ∀ x', I.twin x = some x' → I.owner x' = z) (y : Fin m) :
    (entWith conf o L w z x y).card ≤ 1 + (outEnt I o L w z y).card := by
  classical
  refine card_le_of_between (fun e₀ he₀ e he hlt => ?_)
  simp only [entWith, Finset.mem_filter, Finset.mem_range] at he₀ he
  obtain ⟨he₀L, ho₀, hz₀⟩ := he₀
  obtain ⟨heL, ho, hz⟩ := he
  have hzw : ∀ {t : ℕ}, o t = some (w, x) → ∀ s, o t ≠ some (z, s) := by
    intro t hot s hs
    rw [hot] at hs
    exact hwz (Prod.mk.inj (Option.some.inj hs)).1
  have a0 : conf (e₀ + 1) w = x := conf_after_move hsh.1 he₀L ho₀
  have a1 : conf (e + 1) w = x := conf_after_move hsh.1 heL ho
  have b0 : conf (e₀ + 1) z = y := by rw [run_other hsh.1 he₀L (hzw ho₀), hz₀]
  have b1 : conf (e + 1) z = y := by rw [run_other hsh.1 heL (hzw ho), hz]
  obtain ⟨t, ht1, ht2, i, s, hot, hiw, hiz, htw⟩ :=
    lock_ret hI hsh hwz (a := e₀ + 1) (b := e + 1) (by omega) (by rw [a0, a1])
      (by rw [b0, b1]) (by rw [a0]; exact hx) (show e₀ + 1 ≤ e by omega) (by omega)
      (Or.inl rfl) ho
  rw [b0] at htw
  have hte : t ≠ e := by
    rintro rfl
    rw [ho] at hot
    exact hiw (Prod.mk.inj (Option.some.inj hot)).1.symm
  refine ⟨t, ?_, by omega, by omega⟩
  simp only [outEnt, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, i, s, hot, hiw, hiz, htw⟩

/-- **Laps at a lock are paid one level up.**  With `twin x` owned by the partner `z` (e.g. `x` the
centre `P'` of `w`, `twin P' = P`, `owner P = z`), in a cheapest run
`#entries(w, x) ≤ m + Σ_y #(outside evictions of y)`: every return of `w` to its centre after the
first one with the partner on `y` is paid injectively by an entry of a token outside `{w, z}` into
`twin y`.  Compare `lock_exact` (`#entries(w, P') = #entries(z, P) ± 1`), which is circular. -/
theorem lock_ent_card (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z : Fin k}
    (hwz : w ≠ z) {x : Fin m} (hx : ∀ x', I.twin x = some x' → I.owner x' = z) :
    (entT o L w x).card ≤ m + ∑ y : Fin m, (outEnt I o L w z y).card := by
  classical
  have hsub : entT o L w x ⊆ Finset.univ.biUnion (fun y => entWith conf o L w z x y) := by
    intro e he
    rw [mem_entT] at he
    refine Finset.mem_biUnion.2 ⟨conf e z, Finset.mem_univ _, ?_⟩
    simp only [entWith, Finset.mem_filter, Finset.mem_range]
    exact ⟨he.1, he.2, trivial⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ y : Fin m, (entWith conf o L w z x y).card ≤
      ∑ y : Fin m, (1 + (outEnt I o L w z y).card) :=
    Finset.sum_le_sum (fun y _ => lock_reent_card hI hsh hwz hx y)
  rw [Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

/-- Outside evictions of `y` are impossible when the twin of `y` (if any) is owned by `w` or `z`. -/
lemma outEnt_empty (h : IsRun I conf o L) {w z : Fin k} {y : Fin m}
    (hy : ∀ y', I.twin y = some y' → I.owner y' = w ∨ I.owner y' = z) (hI : I.SymmTwin) :
    outEnt I o L w z y = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  simp only [outEnt, Finset.mem_filter, Finset.mem_range] at ht
  obtain ⟨htL, i, s, hot, hiw, hiz, htw⟩ := ht
  have hown : I.owner s = i := owner_mover h htL hot
  rcases hy s (hI _ _ htw) with h1 | h1
  · exact hiw (hown.symm.trans h1)
  · exact hiz (hown.symm.trans h1)

/-- **Teeth exclude each other.**  If the twin of `x` is owned by `z` and the twin of `y` (if any)
is owned by `w` or `z` — e.g. `w` an upper token with two teeth `Y₁ = twin y₁`, `Y₂ = twin y₂` on the
parking states of `z`, `x = Y₁`, `y = y₂` — then in a cheapest run `w` enters `x` at most once while
`z` sits on `y`.  So in a sustained two-tooth gear the partner sits, at every tooth entry, on a state
whose twin belongs to a third token (typically its centre, pushed by its lock partner). -/
theorem lock_once (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z : Fin k} (hwz : w ≠ z)
    {x y : Fin m} (hx : ∀ x', I.twin x = some x' → I.owner x' = z)
    (hy : ∀ y', I.twin y = some y' → I.owner y' = w ∨ I.owner y' = z) :
    (entWith conf o L w z x y).card ≤ 1 := by
  have h1 := lock_reent_card hI hsh hwz hx y
  rw [outEnt_empty hsh.1 hy hI, Finset.card_empty] at h1
  exact h1

end Charge

/-! ### The partner's detour collapses (a genuinely joint exchange) -/

section Detour

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
/-- `w` frozen on `P` during `(d, r]`, and `z` waiting on `y` up to `e'`, then on `y'`. -/
noncomputable def detC (conf : ℕ → Conf k m) (w z : Fin k) (d r e' : ℕ) (P y y' : Fin m) :
    ℕ → Conf k m := fun t =>
  if d < t ∧ t ≤ r then
    Function.update (Function.update (conf t) w P) z (if t ≤ e' then y else y')
  else conf t

/-- **The partner's detour collapses.**  In a cheapest run let `w` leave its centre `P` at `d` and
re-enter it at `r`, with `twin P` owned by the partner `z` (or `P` untwinned).  Let `z` be on `y` at
`d`, enter `y'` at `e' ∈ [d, r)` and stay there up to `r + 1`, and let `y → y'` be an arc of `z`.
Then a token outside `{w, z}` evicts `z` from `y` before `e'`: it enters `twin y` during `[d, e')`.
Otherwise `w` stays on `P` throughout and `z` moves `y → y'` directly at `e'` — one move instead of
`w`'s two and `z`'s at least one (a JOINT rescheduling: neither single-token exchange is legal, since
`z`'s detour may pass `P`'s twin, which `w`'s staying blocks). -/
theorem partner_shortcut (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z : Fin k}
    (hwz : w ≠ z) {d r e' : ℕ} (hde : d ≤ e') (her : e' < r) (hrL : r < L) {P a y y' : Fin m}
    (hd : conf d w = P) (hod : o d = some (w, a)) (hor : o r = some (w, P))
    (hP : ∀ x', I.twin P = some x' → I.owner x' = z) (hzd : conf d z = y)
    (hoe : o e' = some (z, y')) (hzst : ∀ t, e' < t → t ≤ r + 1 → conf t z = y')
    (hyy : I.edge y y') :
    ∃ t, d ≤ t ∧ t < e' ∧ ∃ i s, o t = some (i, s) ∧ i ≠ w ∧ i ≠ z ∧ I.twin s = some y := by
  classical
  by_contra hno
  push Not at hno
  have h := hsh.1
  have hzw : z ≠ w := fun e => hwz e.symm
  set C := detC conf w z d r e' P y y' with hC
  have hP1 : conf (r + 1) w = P := conf_after_move h hrL hor
  have hde' : d < e' := by
    rcases Nat.lt_or_ge d e' with h1 | h1
    · exact h1
    · have : d = e' := by omega
      subst this
      rw [hod] at hoe
      exact absurd (Prod.mk.inj (Option.some.inj hoe)).1 hwz
  -- evaluations
  have cout : ∀ t, (t ≤ d ∨ r + 1 ≤ t) → C t = conf t := by
    intro t ht
    have : ¬ (d < t ∧ t ≤ r) := by omega
    simp [hC, detC, this]
  have co : ∀ t j, j ≠ w → j ≠ z → C t j = conf t j := by
    intro t j hjw hjz
    by_cases hin : d < t ∧ t ≤ r
    · simp [hC, detC, hin, hjw, hjz]
    · simp [hC, detC, hin]
  have cw : ∀ t, d ≤ t → t ≤ r + 1 → C t w = P := by
    intro t h1 h2
    by_cases hin : d < t ∧ t ≤ r
    · simp [hC, detC, hin, hwz]
    · rw [cout t (by omega)]
      rcases Nat.lt_or_ge d t with h3 | h3
      · rw [show t = r + 1 by omega, hP1]
      · rw [show t = d by omega, hd]
  have cz : ∀ t, d ≤ t → t ≤ r + 1 → C t z = if t ≤ e' then y else y' := by
    intro t h1 h2
    by_cases hin : d < t ∧ t ≤ r
    · simp [hC, detC, hin]
    · rw [cout t (by omega)]
      rcases Nat.lt_or_ge d t with h3 | h3
      · have ht : t = r + 1 := by omega
        rw [hzst t (by omega) h2]
        simp [show ¬ t ≤ e' by omega]
      · have ht : t = d := by omega
        rw [ht, hzd]
        simp [hde]
  have hy'own : I.owner y' = z := owner_mover h (by omega) hoe
  have hy'P : I.twin y' ≠ some P := by
    intro htw
    have hstep := h r hrL
    rw [hor] at hstep
    apply hstep.1.2.2 z hzw
    rw [hI _ _ htw, hzst r her (by omega)]
  have hstill : ∀ t, d ≤ t → t ≤ r → t ≠ e' → C (t + 1) z = C t z := by
    intro t h1 h2 hte
    rw [cz (t + 1) (by omega) (by omega), cz t h1 (by omega)]
    by_cases h3 : t + 1 ≤ e'
    · simp [h3, show t ≤ e' by omega]
    · simp [h3, show ¬ t ≤ e' by omega]
  have hwstill : ∀ t, d ≤ t → t ≤ r → C (t + 1) w = C t w := by
    intro t h1 h2
    rw [cw (t + 1) (by omega) (by omega), cw t h1 (by omega)]
  have hK : ∀ u, u ∈ ({w, z} : Finset (Fin k)) → u = w ∨ u = z := by
    intro u hu; simpa using hu
  have hnK : ∀ j, j ∉ ({w, z} : Finset (Fin k)) → j ≠ w ∧ j ≠ z := by
    intro j hj; simpa [not_or] using hj
  have hchg : ∀ t, d ≤ t → t ≤ r → ∀ u ∈ ({w, z} : Finset (Fin k)), C (t + 1) u ≠ C t u →
      u = z ∧ t = e' := by
    intro t h1 h2 u hu hne
    rcases hK u hu with rfl | rfl
    · exact absurd (hwstill t h1 h2) hne
    · refine ⟨rfl, ?_⟩
      by_contra hte
      exact hne (hstill t h1 h2 hte)
  have hr : JResched I conf o {w, z} d (r + 1) C := by
    refine ⟨cout, fun t j hj => co t j (hnK j hj).1 (hnK j hj).2, ?_, ?_, ?_, ?_⟩
    · intro t h1 h2 hO u hu
      by_contra hne
      obtain ⟨-, hte⟩ := hchg t h1 (by omega) u hu hne
      subst t
      obtain ⟨j, s, hot, hjK⟩ := hO
      rw [hoe] at hot
      have := (Prod.mk.inj (Option.some.inj hot)).1
      subst this
      exact hjK (by simp)
    · intro t h1 h2 u hu u' hu' hne hne'
      rw [(hchg t h1 (by omega) u hu hne).1, (hchg t h1 (by omega) u' hu' hne').1]
    · intro t h1 h2 u hu hne
      obtain ⟨hu', hte⟩ := hchg t h1 (by omega) u hu hne
      subst u t
      rw [cz (e' + 1) (by omega) (by omega), cz e' (by omega) (by omega)]
      simp only [le_refl, ite_true, show ¬ e' + 1 ≤ e' by omega, ite_false]
      exact ⟨hyy, hy'own⟩
    · intro t h1 h2 u hu j hju hcase
      rcases hK u hu with hu' | hu' <;> subst u
      · -- `w` never changes: an outside move
        rcases hcase with hne | ⟨hjK, s, hot⟩
        · exact absurd (hwstill t h1 (by omega)) hne
        · obtain ⟨hjw, hjz⟩ := hnK j hjK
          rw [cw (t + 1) (by omega) (by omega), co (t + 1) j hjw hjz,
            conf_after_move h (by omega) hot]
          intro htw
          exact hjz ((owner_mover h (by omega) hot).symm.trans (hP s htw))
      · rcases hcase with hne | ⟨hjK, s, hot⟩
        · obtain ⟨-, hte⟩ := hchg t h1 (by omega) z hu hne
          subst t
          rw [cz (e' + 1) (by omega) (by omega)]
          simp only [show ¬ e' + 1 ≤ e' by omega, ite_false]
          by_cases hjw : j = w
          · rw [hjw, cw (e' + 1) (by omega) (by omega)]; exact hy'P
          · rw [co (e' + 1) j hjw hju]
            have hstep := h e' (by omega)
            rw [hoe] at hstep
            rw [hstep.2, Function.update_of_ne hju]
            exact hstep.1.2.2 j hju
        · obtain ⟨hjw, hjz⟩ := hnK j hjK
          rw [co (t + 1) j hjw hjz, conf_after_move h (by omega) hot,
            cz (t + 1) (by omega) (by omega)]
          by_cases h3 : t + 1 ≤ e'
          · simp only [h3, ite_true]
            intro htw
            exact hno t h1 (by omega) j s hot hjw hjz (hI _ _ htw)
          · simp only [h3, ite_false]
            have hte : t ≠ e' := by
              rintro rfl
              rw [hoe] at hot
              exact hjz (Prod.mk.inj (Option.some.inj hot)).1.symm
            have hstep := h t (by omega)
            rw [hot] at hstep
            intro htw
            apply hstep.1.2.2 z (fun e => hjz e.symm)
            rw [hI _ _ htw, hzst t (by omega) (by omega)]
  have hge := jresched_ge hI hsh (by omega) hr
  have hsub : jchg {w, z} C d (r + 1) L ⊆ {e'} := by
    intro t ht
    simp only [jchg, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨-, h1, h2, u, hu, hne⟩ := ht
    simp [(hchg t h1 (by omega) u hu hne).2]
  have hsup : ({d, e', r} : Finset ℕ) ⊆ kMv o {w, z} d (r + 1) L := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [kMv, Finset.mem_filter, Finset.mem_range]
    rcases ht with rfl | rfl | rfl
    · exact ⟨by omega, le_rfl, by omega, w, by simp, a, hod⟩
    · exact ⟨by omega, hde, by omega, z, by simp, y', hoe⟩
    · exact ⟨hrL, by omega, by omega, w, by simp, P, hor⟩
  have c1 := Finset.card_le_card hsub
  have c2 := Finset.card_le_card hsup
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)] at c2
  simp at c1
  omega

end Detour

end ZeroPlayer
end MX
