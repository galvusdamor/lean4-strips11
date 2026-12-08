import StripsOneOne.MXJointResched

/-!
# The switch gear against group exchanges (§47, UB round 19)

Round 18 (`MXJointResched`) reduced the bite lemma to a tooth count and found the *switch gear*:
`w : P' ↔ x`, `z : y₁ ↔ P ↔ y₂`, holder `v` on `X`, toothed `u : Q → Y₁ → Y₂ → Q`, locks `P ~ P'`,
`x ~ X`, `y_i ~ Y_i`, with `N_w = N_z = N_v = 2·N_u`.  The remaining exchange was the joint
rescheduling of `{w, z, v}` against `u`.  This file shows that this exchange is a group return with
ONE exposed member, and draws the exact consequences.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms; any MX instance with
symmetric twins, any cheapest run).
* *Exposed groups.*  **`exposed_ret`**: if every member of `K` other than `g₀` sits (at `a`) on a
  state whose twin is owned inside `K`, a recurrence of `K` encloses an outside entry into the twin
  of `g₀`'s state (round 18's `lock_ret` is the case `K = {w, z}`, `g₀ = z`).
* *Group visit charge.*  `gVis` (the `K`-moves after which `K` is in configuration `c`), `gOut`,
  `gOutY`; **`group_visit_card`** (`#visits(c) ≤ 1 + #outside entries into the twins of c`),
  **`exposed_visit_card`**, **`exposed_ent_card`** (entries of a member `g` into a state while the
  non-exposed members sit on fixed states: `≤ m + Σ_y #outside entries into twin y`), and the
  global form **`group_moves_card`** (`#K-moves ≤ m^|K| · (1 + #outside entries into twins of states
  that K visits)`): the gain of a group per outside event is bounded by its configuration count —
  every doubling is internal to one group cycle.
* *The 3-token exchange in the switch gear.*  **`middle_card`**: the pair returns to its middle
  `(x, P)` at most `m + Σ_p #(outside-{w,z,v} entries into twin p)` times — the pair's traversals
  are paid by evictions of the HOLDER `v` from its parking states; **`end_card`**: `v`'s entries
  into `X` (with `w` on `P'`) are at most `m + Σ_y #(outside entries into twin y)` — paid by `u`'s
  teeth, not deletable.  **`gear_middle_paid`**, **`gear_end_paid`**: if `w` only ever sits on
  `P'` or `x`, these bound ALL entries of `z` into `P` and of `v` into `X`.  Together with
  `lock_ent_card` the gear's lap count is bounded both by `u`'s tooth entries and by the holder's
  evictions: the gear needs a SECOND tooth set (on `v`'s parking states).

**Paper (ro/sec47/paths.md, UB-38, UB-39).**  The second tooth set is cheap: `v` on a path
`X̄ – X – X̄'` with evictors `t` (`T̄ = twin X̄`), `t'` (`T̄' = twin X̄'`) passes every group return of
every subset of `{w, z, v}` and of `{w, z, v, u}`; the 7 driver events per `u`-lap pin the group at
four configurations at mutual distance 3, so the group's 12 moves per lap are a cheapest time-path
against the drivers and no joint exchange of `{w, z, v}` helps.  Count classes: `P, P', x, X` carry
`2N_u`, `y₁, y₂, X̄, X̄'` carry `N_u`; the group cycles once per `u`-lap (gain 1 per group cycle,
2 per lock, 1/2 per tooth entry).  Stacking needs four extra count-2 states per level as teeth for
the level below: in the bare gear every count-2 state is internally locked and every count-1 state
is a hub leaf twinned upwards.  So "gain ≤ 1 per level" is false as a count statement; whether the
stack exists is a scheduling question on inserted teeth (HD).
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

section Exposed

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Group return with one exposed member.**  In a cheapest run let the group `K` be on the same
states at `a` and `b`, with a `K`-move in between.  If every member `g ≠ g₀` of `K` sits at `a` on a
state whose twin (if any) is owned inside `K`, then a token outside `K` enters, during `[a, b)`, the
twin of the state of `g₀`. -/
theorem exposed_ret (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (K : Finset (Fin k))
    {g₀ : Fin k} {a b : ℕ} (hb : b ≤ L) (hK : ∀ z ∈ K, conf b z = conf a z)
    (hexp : ∀ g ∈ K, g ≠ g₀ → ∀ x', I.twin (conf a g) = some x' → I.owner x' ∈ K)
    {t₀ : ℕ} {z₀ : Fin k} {s₀ : Fin m} (h1 : a ≤ t₀) (h2 : t₀ < b) (hz₀ : z₀ ∈ K)
    (hot : o t₀ = some (z₀, s₀)) :
    ∃ t, a ≤ t ∧ t < b ∧ ∃ i s, o t = some (i, s) ∧ i ∉ K ∧ I.twin s = some (conf a g₀) := by
  obtain ⟨t, ht1, ht2, i, s, hot', hiK, z, hz, htw⟩ := group_ret hsh K hb hK h1 h2 hz₀ hot
  refine ⟨t, ht1, ht2, i, s, hot', hiK, ?_⟩
  by_cases hzg : z = g₀
  · subst hzg; exact htw
  · exfalso
    have hown : I.owner s = i := owner_mover hsh.1 (by omega) hot'
    have := hexp z hz hzg s (hI _ _ htw)
    rw [hown] at this
    exact hiK this

open Classical in
/-- The `K`-moves after which every member `g ∈ K` sits on `c g`. -/
noncomputable def gVis (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (K : Finset (Fin k)) (c : Conf k m) : Finset ℕ :=
  (Finset.range L).filter
    (fun e => (∃ g ∈ K, ∃ s, o e = some (g, s)) ∧ ∀ g ∈ K, conf (e + 1) g = c g)

open Classical in
/-- Entries by tokens outside `K` into the twin of some state `c g`, `g ∈ K`. -/
noncomputable def gOut (I : Inst k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (K : Finset (Fin k)) (c : Conf k m) : Finset ℕ :=
  (Finset.range L).filter
    (fun t => ∃ i s, o t = some (i, s) ∧ i ∉ K ∧ ∃ g ∈ K, I.twin s = some (c g))

open Classical in
/-- Entries by tokens outside `K` into the twin of `y` (outside evictions of `y`). -/
noncomputable def gOutY (I : Inst k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (K : Finset (Fin k)) (y : Fin m) : Finset ℕ :=
  (Finset.range L).filter (fun t => ∃ i s, o t = some (i, s) ∧ i ∉ K ∧ I.twin s = some y)

/-- **Group visit charge.**  In a cheapest run, the group `K` arrives in a configuration `c` at most
`1 +` (number of outside entries into the twins of the states of `c`) times. -/
theorem group_visit_card (hsh : IsShortest I conf o L) (K : Finset (Fin k)) (c : Conf k m) :
    (gVis conf o L K c).card ≤ 1 + (gOut I o L K c).card := by
  classical
  refine card_le_of_between (fun e₀ he₀ e he hlt => ?_)
  simp only [gVis, Finset.mem_filter, Finset.mem_range] at he₀ he
  obtain ⟨he₀L, -, hc₀⟩ := he₀
  obtain ⟨heL, ⟨g, hg, s, hos⟩, hc⟩ := he
  obtain ⟨t, ht1, ht2, i, s', hot, hiK, z, hz, htw⟩ :=
    group_ret hsh K (a := e₀ + 1) (b := e + 1) (by omega)
      (fun z hz => by rw [hc z hz, hc₀ z hz]) (show e₀ + 1 ≤ e by omega) (by omega) hg hos
  have hte : t ≠ e := by
    rintro rfl
    rw [hos] at hot
    have := (Prod.mk.inj (Option.some.inj hot)).1
    exact hiK (this ▸ hg)
  refine ⟨t, ?_, by omega, by omega⟩
  simp only [gOut, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, i, s', hot, hiK, z, hz, by rw [htw, hc₀ z hz]⟩

/-- **Exposed visit charge.**  If every member `g ≠ g₀` of `K` has, in `c`, a state whose twin is
owned inside `K`, then `K` arrives in `c` at most `1 + #(outside evictions of c g₀)` times. -/
theorem exposed_visit_card (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (K : Finset (Fin k))
    {g₀ : Fin k} (hg₀ : g₀ ∈ K) (c : Conf k m)
    (hexp : ∀ g ∈ K, g ≠ g₀ → ∀ x', I.twin (c g) = some x' → I.owner x' ∈ K) :
    (gVis conf o L K c).card ≤ 1 + (gOutY I o L K (c g₀)).card := by
  classical
  refine card_le_of_between (fun e₀ he₀ e he hlt => ?_)
  simp only [gVis, Finset.mem_filter, Finset.mem_range] at he₀ he
  obtain ⟨he₀L, -, hc₀⟩ := he₀
  obtain ⟨heL, ⟨g, hg, s, hos⟩, hc⟩ := he
  obtain ⟨t, ht1, ht2, i, s', hot, hiK, htw⟩ :=
    exposed_ret hI hsh K (g₀ := g₀) (a := e₀ + 1) (b := e + 1) (by omega)
      (fun z hz => by rw [hc z hz, hc₀ z hz])
      (fun g' hg' hne x' hx' => hexp g' hg' hne x' (by rw [← hc₀ g' hg']; exact hx'))
      (show e₀ + 1 ≤ e by omega) (by omega) hg hos
  have hte : t ≠ e := by
    rintro rfl
    rw [hos] at hot
    have := (Prod.mk.inj (Option.some.inj hot)).1
    exact hiK (this ▸ hg)
  refine ⟨t, ?_, by omega, by omega⟩
  simp only [gOutY, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, i, s', hot, hiK, ?_⟩
  rw [htw, hc₀ g₀ hg₀]


/-- **Exposed entry charge.**  Let `g, g₀ ∈ K` be distinct and let `c` give every non-exposed
member `h ≠ g₀` of `K` a state whose twin (if any) is owned inside `K`.  In a cheapest run, the
entries of `g` into `c g` made while every other non-exposed member `h` sits on `c h` number at most
`m + Σ_y #(outside entries into twin y)` (classify by the state `y` of the exposed member). -/
theorem exposed_ent_card (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (K : Finset (Fin k))
    {g g₀ : Fin k} (hg : g ∈ K) (hg₀ : g₀ ∈ K) (hgg : g ≠ g₀) (c : Conf k m)
    (hexp : ∀ h ∈ K, h ≠ g₀ → ∀ x', I.twin (c h) = some x' → I.owner x' ∈ K) :
    ((Finset.range L).filter (fun e => o e = some (g, c g) ∧
        ∀ h ∈ K, h ≠ g₀ → h ≠ g → conf e h = c h)).card ≤
      m + ∑ y : Fin m, (gOutY I o L K y).card := by
  classical
  have hsub : (Finset.range L).filter (fun e => o e = some (g, c g) ∧
        ∀ h ∈ K, h ≠ g₀ → h ≠ g → conf e h = c h) ⊆
      Finset.univ.biUnion (fun y => gVis conf o L K (Function.update c g₀ y)) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨heL, hoe, hrest⟩ := he
    refine Finset.mem_biUnion.2 ⟨conf (e + 1) g₀, Finset.mem_univ _, ?_⟩
    simp only [gVis, Finset.mem_filter, Finset.mem_range]
    refine ⟨heL, ⟨g, hg, c g, hoe⟩, fun h hh => ?_⟩
    by_cases h0 : h = g₀
    · subst h0; simp
    · rw [Function.update_of_ne h0]
      by_cases h1 : h = g
      · subst h1; exact conf_after_move hsh.1 heL hoe
      · have hmv : ∀ s, o e ≠ some (h, s) := by
          intro s hs
          rw [hoe] at hs
          exact h1 (Prod.mk.inj (Option.some.inj hs)).1.symm
        rw [run_other hsh.1 heL hmv]
        exact hrest h hh h0 h1
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ y : Fin m, (gVis conf o L K (Function.update c g₀ y)).card ≤
      ∑ y : Fin m, (1 + (gOutY I o L K y).card) := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    have := exposed_visit_card hI hsh K (conf := conf) (L := L) hg₀ (Function.update c g₀ y)
      (fun h hh hne x' hx' => hexp h hh hne x' (by rw [Function.update_of_ne hne] at hx'; exact hx'))
    simpa using this
  rw [Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

/-- The moves of members of `K`. -/
noncomputable def kMoves (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (K : Finset (Fin k)) :
    Finset ℕ :=
  open Classical in (Finset.range L).filter (fun e => ∃ g ∈ K, ∃ s, o e = some (g, s))

/-- Outside entries into the twin of a state that some member of `K` occupies at some time. -/
noncomputable def kOut (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (L : ℕ) (K : Finset (Fin k)) : Finset ℕ :=
  open Classical in (Finset.range L).filter (fun t => ∃ i s, o t = some (i, s) ∧ i ∉ K ∧
    ∃ y, I.twin s = some y ∧ ∃ g ∈ K, ∃ t', conf t' g = y)

/-- **A group's gain per outside event is at most its configuration count.**  In a cheapest run,
`#K-moves ≤ m^|K| · (1 + #(outside entries into twins of states visited by K))`.  So every
multiplicative gain of a group is internal to one cycle through its configurations; between two
outside events the group never repeats a configuration. -/
theorem group_moves_card (hsh : IsShortest I conf o L) (K : Finset (Fin k)) :
    (kMoves o L K).card ≤ m ^ K.card * (1 + (kOut I conf o L K).card) := by
  classical
  let res : ℕ → (↥K → Fin m) := fun e h => conf (e + 1) h.1
  let ext : (↥K → Fin m) → Conf k m := fun r j => if hj : j ∈ K then r ⟨j, hj⟩ else conf 0 j
  have hsub : kMoves o L K ⊆
      ((kMoves o L K).image res).biUnion (fun r => gVis conf o L K (ext r)) := by
    intro e he
    refine Finset.mem_biUnion.2 ⟨res e, Finset.mem_image_of_mem _ he, ?_⟩
    simp only [kMoves, Finset.mem_filter, Finset.mem_range] at he
    simp only [gVis, Finset.mem_filter, Finset.mem_range]
    refine ⟨he.1, he.2, fun g hg => ?_⟩
    simp [ext, hg, res]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ r ∈ (kMoves o L K).image res,
      (gVis conf o L K (ext r)).card ≤ 1 + (kOut I conf o L K).card := by
    intro r hr
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hr
    refine (group_visit_card hsh K _).trans (Nat.add_le_add_left (Finset.card_le_card ?_) 1)
    intro t ht
    simp only [gOut, kOut, Finset.mem_filter, Finset.mem_range] at ht ⊢
    obtain ⟨htL, i, s, hot, hiK, g, hg, htw⟩ := ht
    refine ⟨htL, i, s, hot, hiK, _, htw, g, hg, e + 1, ?_⟩
    simp [ext, hg, res]
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_const, smul_eq_mul] at h3
  have h4 : ((kMoves o L K).image res).card ≤ m ^ K.card := by
    refine (Finset.card_le_univ _).trans ?_
    simp
  calc (kMoves o L K).card ≤ _ := h1
    _ ≤ _ := h3
    _ ≤ m ^ K.card * (1 + (kOut I conf o L K).card) := Nat.mul_le_mul_right _ h4

end Exposed


/-! ### The 3-token exchange in the switch gear -/

section Gear

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The pair's middle returns are paid by the holder's evictions.**  Let `twin P` be owned by `w`
and `twin x` by `v` (switch gear: `P ~ P'`, `x ~ X`).  In a cheapest run, the entries of `z` into `P`
made while `w` sits on `x` number at most `m + Σ_p #(entries into twin p by tokens ∉ {w, z, v})`:
the group `{w, z, v}` at its middle `(x, P, p)` is exposed only through the holder's parking state
`p`.  This is the joint rescheduling of `{w, z, v}` against the rest. -/
theorem middle_card (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z v : Fin k} (hwz : w ≠ z)
    (hzv : z ≠ v) {P x : Fin m} (hP : ∀ p', I.twin P = some p' → I.owner p' = w)
    (hx : ∀ x', I.twin x = some x' → I.owner x' = v) :
    ((Finset.range L).filter (fun e => o e = some (z, P) ∧ conf e w = x)).card ≤
      m + ∑ p : Fin m, (gOutY I o L {w, z, v} p).card := by
  classical
  have hzw : z ≠ w := fun h => hwz h.symm
  have key := exposed_ent_card hI hsh {w, z, v} (conf := conf) (L := L) (g := z) (g₀ := v)
    (by simp) (by simp) hzv (Function.update (fun _ => P) w x) (by
      intro h hh hne x' hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · simp only [Function.update_self] at hx'
        simp [hx x' hx']
      · rw [Function.update_of_ne hzw] at hx'
        simp [hP x' hx']
      · exact absurd rfl hne)
  refine (Finset.card_le_card ?_).trans key
  intro e he
  simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
  refine ⟨he.1, by rw [Function.update_of_ne hzw]; exact he.2.1, fun h hh h0 h1 => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · simp [he.2.2]
  · exact absurd rfl h1
  · exact absurd rfl h0

/-- **The holder's visits are paid by the teeth.**  Let `twin P'` be owned by `z` and `twin X` by
`w`.  In a cheapest run, the entries of `v` into `X` made while `w` sits on `P'` number at most
`m + Σ_y #(entries into twin y by tokens ∉ {w, z, v})`: at the end `(P', y, X)` the group is exposed
only through the partner's parking state `y` (the teeth of `u`).  So `v`'s second `X`-visit per
`u`-lap is not deletable by any exchange of `{w, z, v}` while `u` enters the other tooth. -/
theorem end_card (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z v : Fin k} (hwv : w ≠ v)
    (hzv : z ≠ v) {P' X : Fin m} (hP' : ∀ p, I.twin P' = some p → I.owner p = z)
    (hX : ∀ x', I.twin X = some x' → I.owner x' = w) :
    ((Finset.range L).filter (fun e => o e = some (v, X) ∧ conf e w = P')).card ≤
      m + ∑ y : Fin m, (gOutY I o L {w, z, v} y).card := by
  classical
  have hvw : v ≠ w := fun h => hwv h.symm
  have hvz : v ≠ z := fun h => hzv h.symm
  have key := exposed_ent_card hI hsh {w, z, v} (conf := conf) (L := L) (g := v) (g₀ := z)
    (by simp) (by simp) hvz (Function.update (fun _ => X) w P') (by
      intro h hh hne x' hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · simp only [Function.update_self] at hx'
        simp [hP' x' hx']
      · exact absurd rfl hne
      · rw [Function.update_of_ne hvw] at hx'
        simp [hX x' hx'])
  refine (Finset.card_le_card ?_).trans key
  intro e he
  simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
  refine ⟨he.1, by rw [Function.update_of_ne hvw]; exact he.2.1, fun h hh h0 h1 => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · simp [he.2.2]
  · exact absurd rfl h0
  · exact absurd rfl h1

/-- The locks of a switch gear: `w` (centre `P'`, branch `x`), its lock partner `z` (centre `P`),
the holder `v` (on `X`); `P ~ P'`, `x ~ X`. -/
structure GearLocks (I : Inst k m) (w z v : Fin k) (P P' x X : Fin m) : Prop where
  wz : w ≠ z
  wv : w ≠ v
  zv : z ≠ v
  tP : I.twin P = some P'
  tX : I.twin X = some x
  oP : I.owner P = z
  oP' : I.owner P' = w
  ox : I.owner x = w
  oX : I.owner X = v

/-- **The switch gear is charged on both sides.**  In a cheapest run of a switch gear in which `w`
only ever sits on `P'` or `x`:
(1) `#entries(w, P') ≤ m + Σ_y #(entries into twin y by tokens ∉ {w, z})` (`lock_ent_card`: the
pair's laps are paid by the teeth on `z`'s parking states);
(2) `#entries(z, P) ≤ m + Σ_p #(entries into twin p by tokens ∉ {w, z, v})` (`middle_card`: and
ALSO by evictions of the holder from its parking states — the second tooth set);
(3) `#entries(v, X) ≤ m + Σ_y #(entries into twin y by tokens ∉ {w, z, v})` (`end_card`: the
holder's visits are paid by the teeth, not deletable). -/
theorem gear_charges (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z v : Fin k}
    {P P' x X : Fin m} (G : GearLocks I w z v P P' x X)
    (hw2 : ∀ t < L, conf t w = P' ∨ conf t w = x) :
    (entT o L w P').card ≤ m + ∑ y : Fin m, (outEnt I o L w z y).card ∧
    (entT o L z P).card ≤ m + ∑ p : Fin m, (gOutY I o L {w, z, v} p).card ∧
    (entT o L v X).card ≤ m + ∑ y : Fin m, (gOutY I o L {w, z, v} y).card := by
  classical
  have tP' : I.twin P' = some P := hI _ _ G.tP
  have tx : I.twin x = some X := hI _ _ G.tX
  have hP : ∀ p', I.twin P = some p' → I.owner p' = w := by
    intro p' h; rw [G.tP] at h; cases h; exact G.oP'
  have hP' : ∀ p, I.twin P' = some p → I.owner p = z := by
    intro p h; rw [tP'] at h; cases h; exact G.oP
  have hx : ∀ x', I.twin x = some x' → I.owner x' = v := by
    intro x' h; rw [tx] at h; cases h; exact G.oX
  have hX : ∀ x', I.twin X = some x' → I.owner x' = w := by
    intro x' h; rw [G.tX] at h; cases h; exact G.ox
  refine ⟨lock_ent_card hI hsh G.wz hP', ?_, ?_⟩
  · refine (Finset.card_le_card ?_).trans (middle_card hI hsh G.wz G.zv hP hx)
    intro e he
    rw [mem_entT] at he
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨he.1, he.2, ?_⟩
    have hstep := hsh.1 e he.1
    rw [he.2] at hstep
    have hne := hstep.1.2.2 w G.wz
    rcases hw2 e he.1 with h | h
    · exact absurd (show I.twin P = some (conf e w) by rw [G.tP, h]) hne
    · exact h
  · refine (Finset.card_le_card ?_).trans (end_card hI hsh G.wv G.zv hP' hX)
    intro e he
    rw [mem_entT] at he
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨he.1, he.2, ?_⟩
    have hstep := hsh.1 e he.1
    rw [he.2] at hstep
    have hne := hstep.1.2.2 w G.wv
    rcases hw2 e he.1 with h | h
    · exact h
    · exact absurd (show I.twin X = some (conf e w) by rw [G.tX, h]) hne

end Gear

end ZeroPlayer
end MX
