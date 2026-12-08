import StripsOneOne.MXTwoChoiceClasses

/-!
# Probing for lower bounds in MX: ports and forests (HANDOFF.md §47, lower-bound probe)

Two self-contained facts that delimit where an exponential lower bound for cheapest MX runs could
come from.

**1. Twin alternation is exact at ports.**  `nEnt_twin_le` says that, on every window, the owner `u`
of `s'` enters `s'` at most once more than the owner `z` of the twin `s` enters `s`.  The `+1` is a
boundary effect, and it disappears exactly at *ports*, i.e. at window ends at which `z` sits on `s`:
* `twin_le_of_end`: if `z` is on `s` at the right end `b`, then `#u→s' ≤ #z→s` on `[a, b)`;
* `twin_ge_of_start`: if `z` is on `s` at the left end `a`, then `#z→s ≤ #u→s'` on `[a, b)`
  (every entry of `z` into `s` is then a return, and each return is preceded by an entry into `s'`);
* `twin_eq_of_anchor`: on a window at both ends of which `z` sits on `s`, the two counts are equal.

Read as lower-bound propagation ("if `z` makes many entries, `u` must make many"), a lower bound
passes a twin pair *losslessly* only out of a state on which its owner sits at the left end of the
window; for the whole run this is the start state.  Everywhere else it loses `1`.  Each token has a
single start state.  This is why gear chains with hub-twinned flowers cannot force exponentially
many laps from a configuration (HANDOFF §47, "a lower-bound attempt that fails"): the forcing has
the fixed point "one lap" (see the report of the lower-bound probe).

**2. Parked-twin cycles of a forest lie in one class.**  Classes `cls` are any labelling of states
in which twins share a class (`htw`).  The *class graph* is bipartite: classes against tokens, a
token adjacent to the classes of its states.  `ClsForest` says that no token `F` joins two
different classes that are also joined by a path avoiding `F`; for a bipartite graph this is
equivalent to having no cycle (a cycle passes some token between two distinct classes, and the
rest of the cycle is such a path).
* `cls_ptw_of_forest`: if the class graph is a forest, every periodic point `z` of the parked-twin
  map lies in the class of its image.  Proof: the rest of the cycle is a path in the class graph
  from the class of `ptw z`'s position to the class of the twin of `z`'s position (a state of
  `ptw z`) that avoids the token `ptw z`.
* `cls_iterate_of_forest`, `cls_sTw_of_forest`: the whole cycle, including the cover states of its
  choice tokens, lies in one class.

So the joint-domination obstruction of §47 (a cycle of the parked-twin map through many choice
tokens, with comparisons in different classes) needs a cycle in the class graph (a ring of
components); without one, all comparisons on a cycle are inside one rigid class.
-/

namespace MX

variable {k m : ℕ}

/-! ### Arrivals need entries -/

/-- A token that is not on `s` at time `x` but on `s` at time `b ≥ x` enters `s` at some time in
`[x, b)`. -/
lemma exists_entry_of_arrive {I : Inst k m} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) {z : Fin k} {s : Fin m}
    {x b : ℕ} (hxb : x ≤ b) (hb : b ≤ L) (hx : conf x z ≠ s) (hbz : conf b z = s) :
    ∃ t, x ≤ t ∧ t < b ∧ o t = some (z, s) := by
  revert hb hbz
  induction b, hxb using Nat.le_induction with
  | base => intro _ hbz; exact absurd hbz hx
  | succ b hxb ih =>
    intro hb hbz
    by_cases hc : conf b z = s
    · obtain ⟨t, h1, h2, h3⟩ := ih (by omega) hc
      exact ⟨t, h1, by omega, h3⟩
    · have hmv := h b (by omega)
      cases hot : o b with
      | none =>
        rw [hot] at hmv
        rw [hmv] at hbz
        exact absurd hbz hc
      | some st =>
        obtain ⟨i, s₂⟩ := st
        rw [hot] at hmv
        by_cases hiz : i = z
        · rw [hiz] at hmv
          rw [hmv.2, Function.update_self] at hbz
          rw [hiz, hbz] at hot
          exact ⟨b, hxb, by omega, hot⟩
        · rw [hmv.2, Function.update_of_ne (Ne.symm hiz)] at hbz
          exact absurd hbz hc

/-! ### Exact twin alternation at ports -/

/-- **Port at the right end.**  In a cheapest run, let `z ≠ u`, let `z` own `s` and let `s'` be the
twin of `s`.  If `z` sits on `s` at time `b`, then on `[a, b)` the token `u` enters `s'` at most as
often as `z` enters `s` (no `+1` as in `nEnt_twin_le`). -/
theorem twin_le_of_end {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {s s' : Fin m}
    (hss : I.twin s' = some s) {z u : Fin k} (hz : I.owner s = z) (hzu : z ≠ u) {a b : ℕ}
    (hb : b ≤ L) (hend : conf b z = s) : nEnt o u s' a b ≤ nEnt o z s a b := by
  classical
  have hbA : b ∉ entSet o u s' a b := by
    simp [entSet]
  have key := card_le_of_between (insert b (entSet o u s' a b)) (entSet o z s a b) ?_
  · rw [Finset.card_insert_of_notMem hbA] at key
    unfold nEnt; omega
  intro x hx y hy hxy
  -- `x` is an entry of `u` into `s'`
  have hxE : x ∈ entSet o u s' a b := by
    rcases Finset.mem_insert.1 hx with hxb | hx'
    · exfalso
      rcases Finset.mem_insert.1 hy with hyb | hy'
      · omega
      · simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hy'; omega
    · exact hx'
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hxE
  obtain ⟨⟨hax, hxb⟩, hox⟩ := hxE
  have hmvx := h.1 x (by omega)
  rw [hox] at hmvx
  rcases Finset.mem_insert.1 hy with hyb | hyE
  · -- `y = b`: `z` is not on `s` at `x` but on `s` at `b`
    rw [hyb] at hxy
    have hxz : conf x z ≠ s := by
      intro he
      exact hmvx.1.2.2 z hzu (by rw [hss, he])
    obtain ⟨t, h1, h2, h3⟩ := exists_entry_of_arrive h.1 (le_of_lt hxb) hb hxz hend
    refine ⟨t, ?_, h1, by rw [hyb]; exact h2⟩
    simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, h2⟩, h3⟩
  · -- two entries of `u` into `s'` enclose an entry of `z` into `s`
    simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at hyE
    obtain ⟨⟨hay, hyb⟩, hoy⟩ := hyE
    have hmvy := h.1 y (by omega)
    rw [hoy] at hmvy
    have hc₁ : conf (x + 1) u = s' := by rw [hmvx.2, Function.update_self]
    have hc₂ : conf (y + 1) u = s' := by rw [hmvy.2, Function.update_self]
    obtain ⟨t, h1, h2, i, s₂, hot, htw⟩ := return_lemma h (z := u) (T := x + 1) (R := y + 1)
      (by omega) (by rw [hc₁, hc₂]) (t₀ := y) (by omega) (by omega) hoy
    rw [hc₁] at htw
    have hs₂ : s₂ = s := by
      have := hI _ _ htw; rw [hss] at this; exact (Option.some_inj.1 this).symm
    rw [hs₂] at hot
    have hmv := h.1 t (by omega)
    rw [hot] at hmv
    have hi : i = z := by rw [← hmv.1.2.1, hz]
    rw [hi] at hot
    have hty : t ≠ y := by
      intro e; rw [e, hoy] at hot
      exact hzu (Prod.ext_iff.1 (Option.some_inj.1 hot)).1.symm
    refine ⟨t, ?_, by omega, by omega⟩
    simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hot⟩

/-- **Port at the left end.**  In a cheapest run, let `z ≠ u`, let `u` own `s'` and let `s` be its
twin.  If `z` sits on `s` at time `a`, then on `[a, b)` the token `z` enters `s` at most as often as
`u` enters `s'`: every entry of `z` into `s` is a return, and each return is preceded by an entry
of `u` into `s'` since the last departure. -/
theorem twin_ge_of_start {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {s s' : Fin m}
    (hss : I.twin s' = some s) {z u : Fin k} (hu : I.owner s' = u) (hzu : z ≠ u) {a b : ℕ}
    (hb : b ≤ L) (hstart : conf a z = s) : nEnt o z s a b ≤ nEnt o u s' a b := by
  classical
  set E := entSet o z s a b with hE
  have haE : a ∉ E.image (· + 1) := by
    intro ha
    obtain ⟨t, ht, he⟩ := Finset.mem_image.1 ha
    simp only [hE, entSet, Finset.mem_filter, Finset.mem_Ico] at ht
    omega
  have hcard : (E.image (· + 1)).card = E.card :=
    Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy)
  have key := card_le_of_between (insert a (E.image (· + 1))) (entSet o u s' a b) ?_
  · rw [Finset.card_insert_of_notMem haE, hcard] at key
    unfold nEnt; rw [← hE]; omega
  -- every element of the set is a time at which `z` is on `s`
  have hon : ∀ x ∈ insert a (E.image (· + 1)), conf x z = s ∧ a ≤ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hxa | hx'
    · rw [hxa]; exact ⟨hstart, le_rfl⟩
    · obtain ⟨t, ht, htx⟩ := Finset.mem_image.1 hx'
      simp only [hE, entSet, Finset.mem_filter, Finset.mem_Ico] at ht
      have hmv := h.1 t (by omega)
      rw [ht.2] at hmv
      rw [← htx]
      exact ⟨by rw [hmv.2, Function.update_self], by omega⟩
  intro x hx y hy hxy
  obtain ⟨hxs, hax⟩ := hon x hx
  rcases Finset.mem_insert.1 hy with hya | hy'
  · omega
  obtain ⟨ty, hty, hyty⟩ := Finset.mem_image.1 hy'
  rw [← hyty] at hxy ⊢
  simp only [hE, entSet, Finset.mem_filter, Finset.mem_Ico] at hty
  obtain ⟨⟨haty, htyb⟩, hoty⟩ := hty
  have hmvy := h.1 ty (by omega)
  rw [hoty] at hmvy
  have hcy : conf (ty + 1) z = s := by rw [hmvy.2, Function.update_self]
  obtain ⟨t, h1, h2, i, s₂, hot, htw⟩ := return_lemma h (z := z) (T := x) (R := ty + 1)
    (by omega) (by rw [hcy, hxs]) (t₀ := ty) (by omega) (by omega) hoty
  rw [hxs] at htw
  have hs₂ : s₂ = s' := by
    have e1 := hI _ _ hss
    have e2 := hI _ _ htw
    rw [e1] at e2; exact (Option.some_inj.1 e2).symm
  rw [hs₂] at hot
  have hmv := h.1 t (by omega)
  rw [hot] at hmv
  have hi : i = u := by rw [← hmv.1.2.1, hu]
  rw [hi] at hot
  have htne : t ≠ ty := by
    intro e; rw [e, hoty] at hot
    exact hzu (Prod.ext_iff.1 (Option.some_inj.1 hot)).1
  refine ⟨t, ?_, h1, by omega⟩
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, by omega⟩, hot⟩

/-- **Exact gear at anchored windows.**  If `z` sits on `s` at both ends of `[a, b)`, the owner of
the twin `s'` enters `s'` exactly as often as `z` re-enters `s`. -/
theorem twin_eq_of_anchor {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {s s' : Fin m}
    (hss : I.twin s' = some s) {z u : Fin k} (hz : I.owner s = z) (hu : I.owner s' = u)
    (hzu : z ≠ u) {a b : ℕ} (hb : b ≤ L) (ha : conf a z = s) (hbz : conf b z = s) :
    nEnt o u s' a b = nEnt o z s a b :=
  le_antisymm (twin_le_of_end hI h hss hz hzu hb hbz) (twin_ge_of_start hI h hss hu hzu hb ha)

/-! ### Forest class graphs: parked-twin cycles lie in one class -/

section Forest

open Function

variable {ι : Type*}

/-- Two classes are joined through a token other than `F`: some token `G ≠ F` owns a state in
each of them.  `ReflTransGen (ClsStep I cls F)` is reachability in the class graph avoiding `F`. -/
def ClsStep (I : Inst k m) (cls : Fin m → ι) (F : Fin k) (x y : ι) : Prop :=
  ∃ G, G ≠ F ∧ ∃ a b, I.owner a = G ∧ I.owner b = G ∧ cls a = x ∧ cls b = y

/-- The class graph is a forest: a token never joins two different classes that are also joined
by a path avoiding it. -/
def ClsForest (I : Inst k m) (cls : Fin m → ι) : Prop :=
  ∀ F a b, I.owner a = F → I.owner b = F →
    Relation.ReflTransGen (ClsStep I cls F) (cls a) (cls b) → cls a = cls b

/-- **Parked-twin cycles of a forest stay in one class.**  If twins share a class and the class
graph is a forest, then every periodic point of the parked-twin map lies in the class of its
image. -/
theorem cls_ptw_of_forest {I : Inst k m} {cls : Fin m → ι}
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s') (hF : ClsForest I cls)
    {c : Conf k m} (hown : ∀ z, I.owner (c z) = z) {z : Fin k}
    (hz : z ∈ periodicPts (ptw I c)) : cls (c (ptw I c z)) = cls (c z) := by
  classical
  have hnone : ∀ y, I.twin (c y) = none → ptw I c y = y := fun y hy => by simp [ptw, hy]
  set f := ptw I c with hf
  cases ht : I.twin (c z) with
  | none =>
    rw [hnone z ht]
  | some s' =>
    have hw : f z = I.owner s' := ptw_of_twin ht
    set w := f z with hwdef
    set n := minimalPeriod f z with hn
    have hn0 : 0 < n := minimalPeriod_pos_of_mem_periodicPts hz
    have hnw : minimalPeriod f w = n := minimalPeriod_apply hz
    -- the cycle does not pass `w` again before closing
    have hne : ∀ j, 2 ≤ j → j ≤ n → f^[j] z ≠ w := by
      intro j hj1 hj2 he
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hp : IsPeriodicPt f j' w := by
        show f^[j'] w = w
        have e : f^[j'] w = f^[j' + 1] z := by rw [hwdef, iterate_succ_apply]
        rw [e]; exact he
      have := hp.minimalPeriod_le (by omega)
      omega
    -- walk from the class of `w`'s position along the cycle, avoiding `w`
    have walk : ∀ j, 1 ≤ j → j ≤ n →
        Relation.ReflTransGen (ClsStep I cls w) (cls (c w)) (cls (c (f^[j] z))) := by
      intro j
      induction j with
      | zero => intro h1; omega
      | succ j ih =>
        intro hj1 hj2
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · rw [hj0]
          exact Relation.ReflTransGen.refl
        · have ih' := ih hjpos (by omega)
          rw [iterate_succ_apply']
          cases hty : I.twin (c (f^[j] z)) with
          | none =>
            rw [hnone _ hty]; exact ih'
          | some s'' =>
            have hfy : f (f^[j] z) = I.owner s'' := ptw_of_twin hty
            have hGw : f (f^[j] z) ≠ w := by
              have := hne (j + 1) (by omega) hj2
              rwa [iterate_succ_apply'] at this
            exact ih'.tail ⟨f (f^[j] z), hGw, s'', c (f (f^[j] z)), hfy.symm, hown _,
              (htw _ _ hty).symm, rfl⟩
    have hend := walk n hn0 le_rfl
    rw [hn, iterate_minimalPeriod] at hend
    have h1 : cls (c z) = cls s' := htw _ _ ht
    rw [h1] at hend
    have h2 := hF w (c w) s' (hown w) hw.symm hend
    rw [h2, h1]

/-- The whole cycle of the parked-twin map through `z` lies in the class of `z`'s position. -/
theorem cls_iterate_of_forest {I : Inst k m} {cls : Fin m → ι}
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s') (hF : ClsForest I cls)
    {c : Conf k m} (hown : ∀ z, I.owner (c z) = z) {z : Fin k}
    (hz : z ∈ periodicPts (ptw I c)) : ∀ j, cls (c ((ptw I c)^[j] z)) = cls (c z) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', cls_ptw_of_forest htw hF hown (iter_mem_periodicPts hz j), ih]

/-- On a cycle of the parked-twin map of a forest, the cover state of a token (the twin of its
predecessor's position) lies in the class of the token's own position: the cover comparison of
every choice token on the cycle takes place inside one class. -/
theorem cls_sTw_of_forest {I : Inst k m} {cls : Fin m → ι}
    (htw : ∀ s s', I.twin s = some s' → cls s = cls s') (hF : ClsForest I cls)
    {c : Conf k m} (hown : ∀ z, I.owner (c z) = z) {G : Fin k}
    (hG : G ∈ periodicPts (ptw I c)) : cls (sTw I c G) = cls (c G) := by
  rw [cls_sTw cls htw hG]
  have := cls_ptw_of_forest htw hF hown (cpred_mem hG)
  rw [apply_cpred hG] at this
  exact this.symm

end Forest

end MX
