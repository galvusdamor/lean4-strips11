import StripsOneOne.MXTwoChoice

/-!
# Staggered cuts: probes (HANDOFF.md §47, "consistent staggered cuts")

Question: in a long cheapest run, is there a consistent staggered cut (per-token start times
`T z`) whose parked-twin map has a cycle with at most two choice tokens?  This file collects the
self-contained facts behind the answer: the general deletion lemma for staggered windows, the
local step of the static obstruction, and an additive lap bound.  The answer is negative in
general: if every choice token has at most one state per class and no two choice tokens share two
classes (e.g. no cycle tokens and two tokens share at most one twin pair), every cycle of the
parked-twin map carries at least three choice tokens at every cut (paper: girth of the class
graph; Lean: the local steps below).

* **`conf_back`**: a token that sits on `s` at time `b` and does not enter `s` during `[a, b)` sat
  on `s` at time `a`.
* **`stagger_delete`** (staggered round deletion): `round_delete_set'` with a start time `T z`
  per token.  Along an edge `z → u = owner (twin p_z)` of the staggered parked-twin map two things
  are needed: *consistency* (`u` does not enter `twin p_z` during `[T z, T u)`), and *cover*
  measured from `T z` (if `u` enters `twin p_z` at or after `R u` inside `z`'s window, then it
  entered it at least `r z` times in `[T z, R u)`).
* **`stagger_twin_ne`** (no backtracking): at a cut that is consistent along `z → u` and along the
  reverse edge, `u` is not parked on `twin p_z`.  So a token on a cycle of the staggered
  parked-twin map has its cover state different from its parked state.
* **`ptw_no_two_cycle`**, **`stagger_no_two_cycle`**, **`ptw_period_ge_three`**: if two tokens share
  at most one twin pair (`Inst.UniquePairs`), the parked-twin map has no 2-cycles, at common times
  (valid configurations) and at consistent staggered cuts; with no sinks every cycle has length
  `≥ 3`.  In an instance without cycle tokens every cycle of the parked-twin map therefore carries
  at least three choice tokens, at every cut: the static obstruction in its simplest form.
* **`pair_no_repeat`**, **`pair_lap_bound`** (lap accounting): at two entries of `C` into `σ`, the
  owner `F` of `twin σ` cannot sit on the same state if that state is twinned only into `{C, F}`
  (the pair is a closed set, `closed_no_repeat`).  Hence `C` enters `σ` at most
  `m + 1 + (moves of F into states twinned to third tokens)` times: the laps of a token are paid
  by the *external* activity of any one of its twin neighbours.  **`pair_lap_bound'`**: with every
  external state of `F` entered at most `B` times, `C` enters `σ` at most `m + 1 + m * B` times.
-/

namespace MX

variable {k m : ℕ}

/-! ### Backward constancy -/

/-- A token that sits on `s` at time `b` and does not enter `s` during `[a, b)` sat on `s` at
time `a`. -/
lemma conf_back {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {u : Fin k} {s : Fin m} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (hs : conf b u = s) (hno : ∀ t, a ≤ t → t < b → o t ≠ some (u, s)) : conf a u = s := by
  induction b, hab using Nat.le_induction with
  | base => exact hs
  | succ b hab ih =>
    refine ih (by omega) ?_ (fun t h1 h2 => hno t h1 (by omega))
    have hmv := h b (by omega)
    cases hot : o b with
    | none => rw [hot] at hmv; rw [hmv] at hs; exact hs
    | some st =>
      obtain ⟨i, s₁⟩ := st
      rw [hot] at hmv
      by_cases hiu : i = u
      · have hc : conf (b + 1) u = s₁ := by rw [hmv.2, ← hiu, Function.update_self]
        have e : s₁ = s := hc.symm.trans hs
        exact absurd (show o b = some (u, s) by rw [hot, hiu, e]) (hno b hab (by omega))
      · rw [hmv.2, Function.update_of_ne (Ne.symm hiu)] at hs; exact hs

/-- If a token is on different states at times `a ≤ b`, it enters its time-`b` state during
`[a, b)`. -/
lemma exists_entry_of_ne {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {u : Fin k} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (hne : conf a u ≠ conf b u) : ∃ t, a ≤ t ∧ t < b ∧ o t = some (u, conf b u) := by
  by_contra hno
  push Not at hno
  exact hne (conf_back h hab hb rfl hno)

/-! ### Staggered round deletion -/

/-- **Staggered round deletion.**  In a cheapest run, park every token `z ∈ K` on its state at its
own start time `T z` until `R z`, where it is back on that state.  Suppose
* (stay) after `r z` re-entries of its parked state, counted from `T z`, `z` stays there until
  `R z`;
* (edges) for the owner `u ≠ z` of the twin `s'` of `z`'s parked state: `u ∈ K`; `u` does not
  enter `s'` during `[T z, T u)` inside `z`'s window (*consistency*); and if `u` enters `s'` at some
  time in `[max (R u) (T z), R z)`, then it entered `s'` at least `r z` times in `[T z, R u)`
  (*cover*, measured from `T z`).

Then no token of `K` moves inside its window. -/
theorem stagger_delete {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) (K : Finset (Fin k)) (T r R : Fin k → ℕ)
    (hR : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T z) z)
    (hstay : ∀ z ∈ K, ∀ t, T z ≤ t → t < R z → r z ≤ nEnt o z (conf (T z) z) (T z) t →
      conf t z = conf (T z) z)
    (hedge : ∀ z ∈ K, ∀ s', I.twin (conf (T z) z) = some s' → I.owner s' ≠ z →
      I.owner s' ∈ K ∧
      (∀ t, T z ≤ t → t < T (I.owner s') → t < R z → o t ≠ some (I.owner s', s')) ∧
      ((∃ t, R (I.owner s') ≤ t ∧ T z ≤ t ∧ t < R z ∧ o t = some (I.owner s', s')) →
        r z ≤ nEnt o (I.owner s') s' (T z) (R (I.owner s'))))
    {t₀ : ℕ} {i₀ : Fin k} {s₀ : Fin m} (hi₀ : i₀ ∈ K) (ht₀ : T i₀ ≤ t₀) (ht₀R : t₀ < R i₀)
    (hot₀ : o t₀ = some (i₀, s₀)) : False := by
  classical
  obtain ⟨t, htL, i, s, hot, hnd, z, hzK, hzi, h1, h2, htw⟩ :=
    blocked_of_shortest h K T R hR
      (lt_of_lt_of_le ht₀R (hR i₀ hi₀).1) hot₀ ⟨hi₀, ht₀, ht₀R⟩
  have hmv := h.1 t htL
  rw [hot] at hmv
  have hois : I.owner s = i := hmv.1.2.1
  obtain ⟨hiK, hcons, hc⟩ := hedge z hzK s (hI _ _ htw) (by rw [hois]; exact Ne.symm hzi)
  rw [hois] at hiK hcons hc
  -- the blocking move is not before `i`'s start (consistency) ...
  have hTi : T i ≤ t := by
    by_contra hlt
    exact hcons t h1 (by omega) h2 hot
  -- ... so it is after `i`'s window
  have hRi : R i ≤ t := by
    by_contra hc'
    exact hnd ⟨hiK, hTi, by omega⟩
  have hc := hc ⟨t, hRi, h1, h2, hot⟩
  have e1 : nEnt o i s (T z) (t + 1) = nEnt o i s (T z) t + 1 := by
    rw [nEnt_succ o i s h1]; simp [hot]
  have e2 := nEnt_mono o i s (a := T z) hRi
  have tw := nEnt_twin_le hI h htw (hown (T z) z) hzi (T z) (t + 1) htL
  have e3 : nEnt o z (conf (T z) z) (T z) (t + 1) = nEnt o z (conf (T z) z) (T z) t := by
    have hno : ¬ o t = some (z, conf (T z) z) := fun e => by
      rw [hot] at e
      exact hzi (Prod.ext_iff.1 (Option.some_inj.1 e)).1.symm
    rw [nEnt_succ o z _ h1]; simp [hno]
  have hst := hstay z hzK t h1 h2 (by omega)
  exact hmv.1.2.2 z hzi (by rw [hst]; exact htw)

/-! ### No backtracking at consistent cuts -/

/-- **No backtracking.**  Let `z` be parked at time `Tz` on a state with twin `s'`, owned by
`u ≠ z`, parked at time `Tu`.  If the cut is consistent along `z → u` (`u` does not enter `s'`
during `[Tz, Tu)`) and along the reverse edge (`z` does not enter its parked state during
`[Tu, Tz)`), then `u` is not parked on `s'`.  So on a cycle of the staggered parked-twin map the
cover state of a token (the twin of its predecessor's state) differs from its parked state. -/
theorem stagger_twin_ne {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L)
    (hval : ∀ t i j, i ≠ j → I.twin (conf t i) ≠ some (conf t j))
    {z u : Fin k} (hzu : z ≠ u) {Tz Tu : ℕ} (hTz : Tz ≤ L) (hTu : Tu ≤ L) {s' : Fin m}
    (htw : I.twin (conf Tz z) = some s')
    (hc₁ : ∀ t, Tz ≤ t → t < Tu → o t ≠ some (u, s'))
    (hc₂ : ∀ t, Tu ≤ t → t < Tz → o t ≠ some (z, conf Tz z)) :
    conf Tu u ≠ s' := by
  intro hu
  rcases le_total Tz Tu with hle | hle
  · have e := conf_back h hle hTu hu hc₁
    exact hval Tz z u hzu (by rw [e]; exact htw)
  · have e := conf_back h hle hTz rfl hc₂
    exact hval Tu z u hzu (by rw [e, hu]; exact htw)

/-! ### Unique twin pairs: no 2-cycles -/

/-- Two tokens share at most one twin pair: a twin pair is determined by the owners of its two
sides. -/
def Inst.UniquePairs (I : Inst k m) : Prop :=
  ∀ a b a' b', I.twin a = some b → I.twin a' = some b' →
    I.owner a = I.owner a' → I.owner b = I.owner b' → a = a'

/-- **No 2-cycles at a common time.**  If two tokens share at most one twin pair, the parked-twin
map of a valid configuration has no cycle of length two. -/
theorem ptw_no_two_cycle {I : Inst k m} (hI : I.SymmTwin) (hU : I.UniquePairs) {c : Conf k m}
    (hown : ∀ z, I.owner (c z) = z) (hval : ∀ i j, i ≠ j → I.twin (c i) ≠ some (c j))
    {z u : Fin k} (hzu : z ≠ u) (h1 : ptw I c z = u) (h2 : ptw I c u = z) : False := by
  cases hz : I.twin (c z) with
  | none => rw [ptw, hz] at h1; exact hzu h1
  | some s' =>
    cases hu : I.twin (c u) with
    | none => rw [ptw, hu] at h2; exact hzu h2.symm
    | some s'' =>
      rw [ptw_of_twin hz] at h1
      rw [ptw_of_twin hu] at h2
      have hs'' : I.twin s'' = some (c u) := hI _ _ hu
      have e : c z = s'' := hU _ _ _ _ hz hs'' (by rw [hown, h2]) (by rw [h1, hown])
      have e2 : I.twin (c z) = some (c u) := by rw [e]; exact hs''
      exact hval z u hzu e2

/-- **No 2-cycles at a consistent staggered cut.**  If two tokens share at most one twin pair, two
tokens `z`, `u` parked at times `Tz`, `Tu` cannot point at each other under the parked-twin map
when the cut is consistent along both edges. -/
theorem stagger_no_two_cycle {I : Inst k m} (hI : I.SymmTwin) (hU : I.UniquePairs)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t i j, i ≠ j → I.twin (conf t i) ≠ some (conf t j))
    {z u : Fin k} (hzu : z ≠ u) {Tz Tu : ℕ} (hTz : Tz ≤ L) (hTu : Tu ≤ L) {s' s'' : Fin m}
    (hz : I.twin (conf Tz z) = some s') (hzo : I.owner s' = u)
    (hu : I.twin (conf Tu u) = some s'') (huo : I.owner s'' = z)
    (hc₁ : ∀ t, Tz ≤ t → t < Tu → o t ≠ some (u, s'))
    (hc₂ : ∀ t, Tu ≤ t → t < Tz → o t ≠ some (z, s'')) : False := by
  have hs'' : I.twin s'' = some (conf Tu u) := hI _ _ hu
  have e : conf Tz z = s'' :=
    hU _ _ _ _ hz hs'' (by rw [hown, huo]) (by rw [hzo, hown])
  have e2 : s' = conf Tu u := by
    have : I.twin (conf Tz z) = some (conf Tu u) := by rw [e]; exact hs''
    rw [hz] at this; exact Option.some_inj.1 this
  exact stagger_twin_ne h hval hzu hTz hTu hz hc₁ (by rw [e]; exact hc₂) e2.symm

/-- **Cycles of length at least three.**  If two tokens share at most one twin pair and no token
is a sink at `c` (its state is twinned to a state of another token), every cycle of the
parked-twin map of a valid configuration has length at least three.  In an instance without cycle
tokens, every such cycle carries at least three choice tokens. -/
theorem ptw_period_ge_three {I : Inst k m} (hI : I.SymmTwin) (hU : I.UniquePairs)
    {c : Conf k m} (hown : ∀ z, I.owner (c z) = z)
    (hval : ∀ i j, i ≠ j → I.twin (c i) ≠ some (c j))
    (hsink : ∀ z, ∃ s', I.twin (c z) = some s' ∧ I.owner s' ≠ z)
    {z : Fin k} (hz : z ∈ Function.periodicPts (ptw I c)) :
    3 ≤ Function.minimalPeriod (ptw I c) z := by
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hz
  have hper := Function.isPeriodicPt_minimalPeriod (ptw I c) z
  have hnofix : ∀ y, ptw I c y ≠ y := by
    intro y hy
    obtain ⟨s', hs', ho⟩ := hsink y
    rw [ptw_of_twin hs'] at hy
    exact ho hy
  by_contra hlt
  have hcases : Function.minimalPeriod (ptw I c) z = 1 ∨
      Function.minimalPeriod (ptw I c) z = 2 := by omega
  rcases hcases with h1 | h2
  · rw [h1] at hper
    exact hnofix z hper
  · rw [h2] at hper
    have e : ptw I c (ptw I c z) = z := hper
    exact ptw_no_two_cycle hI hU hown hval (fun hzz => hnofix z hzz.symm) rfl e

/-! ### Lap accounting -/

/-- **Pair no-repeat.**  At two entries `t < t'` of `C` into `σ`, the owner `F` of `twin σ` cannot
sit on the same state `x` if every state twinned to `x` is owned by `C` or `F`: the pair `{C, F}`
is then a closed set with the same positions at `t + 1` and `t' + 1` (`closed_no_repeat`). -/
theorem pair_no_repeat {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    {C F : Fin k} {σ π x : Fin m} (hσ : I.twin σ = some π) (hπ : I.owner π = F)
    (hx : ∀ s, I.twin s = some x → I.owner s = C ∨ I.owner s = F)
    {t t' : ℕ} (htt : t < t') (ht' : t' < L) (ho : o t = some (C, σ))
    (ho' : o t' = some (C, σ)) (hF : conf (t + 1) F = x) (hF' : conf (t' + 1) F = x) :
    False := by
  classical
  have hC : conf (t + 1) C = σ := by
    have := h.1 t (by omega); rw [ho] at this; rw [this.2, Function.update_self]
  have hC' : conf (t' + 1) C = σ := by
    have := h.1 t' ht'; rw [ho'] at this; rw [this.2, Function.update_self]
  refine closed_no_repeat h {C, F} (T₀ := t + 1) (T₁ := t' + 1) (by omega) ?_ ?_
    (t₀ := t') (by omega) (by omega) ho' (Finset.mem_insert_self _ _)
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rw [hC, hC']
    · rw [Finset.mem_singleton.1 hz, hF, hF']
  · intro z hz s hs
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rw [hC] at hs
      have e : s = π := by
        have := hI _ _ hs; rw [hσ] at this; exact (Option.some_inj.1 this).symm
      rw [e, hπ]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.1 hz, hF] at hs
      rcases hx s hs with h1 | h1
      · rw [h1]; exact Finset.mem_insert_self _ _
      · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- A state of `F` is *external* to the pair `{C, F}` if it is twinned to a state of a third
token. -/
def ExtTo (I : Inst k m) (C F : Fin k) (x : Fin m) : Prop :=
  ∃ s, I.twin s = some x ∧ I.owner s ≠ C ∧ I.owner s ≠ F

open Classical in
/-- **Lap accounting.**  In a cheapest run, let `C ≠ F` and let `σ` be a state of `C` whose twin
`π` belongs to `F`.  On every window `[a, b)`, `C` enters `σ` at most
`m + 1 + (moves of F into states external to {C, F})` times.

At an entry of `C` into `σ` the parked-twin map sends `C` to `F`.  Either `F` points back into the
pair (or nowhere): this configuration of the pair cannot repeat (`pair_no_repeat`), so it occurs
at most `m` times.  Or `F` sits on an external state: between two such entries `F` must have
entered `π` (return lemma) and then an external state again. -/
theorem pair_lap_bound {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    {C F : Fin k} (hCF : C ≠ F) {σ π : Fin m} (hσ : I.twin σ = some π) (hπ : I.owner π = F)
    (hσC : I.owner σ = C) {a b : ℕ} (hb : b ≤ L) :
    nEnt o C σ a b ≤ m + 1 +
      ((Finset.Ico a b).filter (fun v => ∃ x, o v = some (F, x) ∧ ExtTo I C F x)).card := by
  classical
  set E := entSet o C σ a b with hE
  set X := (Finset.Ico a b).filter (fun v => ∃ x, o v = some (F, x) ∧ ExtTo I C F x) with hX
  set P : ℕ → Prop := fun t => ExtTo I C F (conf (t + 1) F) with hP
  have hmemE : ∀ t ∈ E, a ≤ t ∧ t < b ∧ o t = some (C, σ) := by
    intro t ht
    simp only [hE, entSet, Finset.mem_filter, Finset.mem_Ico] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  -- entries at which `F` is inside the pair: injective in `F`'s state
  have h1 : (E.filter (fun t => ¬ P t)).card ≤ m := by
    have hinj : Set.InjOn (fun t => conf (t + 1) F) ↑(E.filter (fun t => ¬ P t)) := by
      intro t ht t' ht' heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
      obtain ⟨a1, a2, a3⟩ := hmemE t ht.1
      obtain ⟨b1, b2, b3⟩ := hmemE t' ht'.1
      have hx : ∀ s, I.twin s = some (conf (t + 1) F) → I.owner s = C ∨ I.owner s = F := by
        intro s hs
        by_contra hn
        push Not at hn
        exact ht.2 ⟨s, hs, hn.1, hn.2⟩
      simp only at heq
      rcases lt_trichotomy t t' with hlt | heq' | hgt
      · exact (pair_no_repeat hI h hσ hπ hx hlt (by omega) a3 b3 rfl heq.symm).elim
      · exact heq'
      · have hx' : ∀ s, I.twin s = some (conf (t' + 1) F) → I.owner s = C ∨ I.owner s = F := by
          rw [← heq]; exact hx
        exact (pair_no_repeat hI h hσ hπ hx' hgt (by omega) b3 a3 rfl heq).elim
    have := Finset.card_le_card_of_injOn (fun t => conf (t + 1) F)
      (t := (Finset.univ : Finset (Fin m))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      hinj
    simpa using this
  -- entries at which `F` is outside the pair: separated by external moves of `F`
  have h2 : (E.filter P).card ≤ X.card + 1 := by
    apply card_le_of_between
    intro t ht t' ht' hlt
    rw [Finset.mem_filter] at ht ht'
    obtain ⟨a1, a2, a3⟩ := hmemE t ht.1
    obtain ⟨b1, b2, b3⟩ := hmemE t' ht'.1
    have hC : conf (t + 1) C = σ := by
      have := h.1 t (by omega); rw [a3] at this; rw [this.2, Function.update_self]
    have hC' : conf (t' + 1) C = σ := by
      have := h.1 t' (by omega); rw [b3] at this; rw [this.2, Function.update_self]
    -- `F` enters `π` in between
    obtain ⟨u, hu1, hu2, i, s, hou, hts⟩ := return_lemma h (z := C) (T := t + 1) (R := t' + 1)
      (by omega) (by rw [hC, hC']) (t₀ := t') (by omega) (by omega) b3
    rw [hC] at hts
    have hsπ : s = π := by
      have := hI _ _ hts; rw [hσ] at this; exact (Option.some_inj.1 this).symm
    subst hsπ
    have hmvu := h.1 u (by omega)
    rw [hou] at hmvu
    have hiF : i = F := by rw [← hmvu.1.2.1, hπ]
    subst hiF
    have hut : u ≠ t' := by
      intro e; rw [e, b3] at hou
      exact hCF (Prod.ext_iff.1 (Option.some_inj.1 hou)).1
    have hFu : conf (u + 1) i = s := by rw [hmvu.2, Function.update_self]
    -- at `t' + 1` the token `F` is on an external state, which is not `π`
    have hnπ : conf (t' + 1) i ≠ s := by
      intro e
      obtain ⟨s₀, hs₀, hn1, hn2⟩ := ht'.2
      rw [e] at hs₀
      have : I.twin s = some s₀ := hI _ _ hs₀
      have hs₀σ : s₀ = σ := by
        have h' := hI _ _ hσ; rw [this] at h'; exact Option.some_inj.1 h'
      exact hn1 (by rw [hs₀σ, hσC])
    obtain ⟨v, hv1, hv2, hov⟩ := exists_entry_of_ne h.1 (a := u + 1) (b := t' + 1) (by omega)
      (by omega) (by rw [hFu]; exact Ne.symm hnπ)
    have hvt : v ≠ t' := by
      intro e; rw [e, b3] at hov
      exact hCF (Prod.ext_iff.1 (Option.some_inj.1 hov)).1
    refine ⟨v, ?_, by omega, by omega⟩
    rw [hX, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, _, hov, ht'.2⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := E) P
  have : nEnt o C σ a b = E.card := rfl
  omega

open Classical in
/-- **Lap accounting, bounded form.**  If every state of `F` external to the pair `{C, F}` is
entered at most `B` times on `[a, b)`, then `C` enters `σ` at most `m + 1 + m * B` times there.
So a twin neighbour with bounded external activity bounds a token additively. -/
theorem pair_lap_bound' {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    {C F : Fin k} (hCF : C ≠ F) {σ π : Fin m} (hσ : I.twin σ = some π) (hπ : I.owner π = F)
    (hσC : I.owner σ = C) {a b B : ℕ} (hb : b ≤ L)
    (hB : ∀ x, ExtTo I C F x → nEnt o F x a b ≤ B) :
    nEnt o C σ a b ≤ m + 1 + m * B := by
  classical
  have h0 := pair_lap_bound hI h hCF hσ hπ hσC (a := a) hb
  set S := Finset.univ.filter (fun x : Fin m => ExtTo I C F x) with hS
  have hsub : (Finset.Ico a b).filter (fun v => ∃ x, o v = some (F, x) ∧ ExtTo I C F x) ⊆
      S.biUnion (fun x => entSet o F x a b) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hv1, x, hx1, hx2⟩ := hv
    rw [Finset.mem_biUnion]
    refine ⟨x, by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hx2⟩, ?_⟩
    simp only [entSet, Finset.mem_filter]
    exact ⟨hv1, hx1⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := S) (t := fun x => entSet o F x a b)
  have h3 : ∑ x ∈ S, (entSet o F x a b).card ≤ ∑ _x ∈ S, B := by
    apply Finset.sum_le_sum
    intro x hx
    rw [hS, Finset.mem_filter] at hx
    exact hB x hx.2
  have h4 : ∑ _x ∈ S, B = S.card * B := by rw [Finset.sum_const, smul_eq_mul]
  have h5 : S.card ≤ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = m := by simp
  have h6 : S.card * B ≤ m * B := Nat.mul_le_mul_right B h5
  omega

end MX
