import StripsOneOne.MXRevisit

/-!
# Short continuation windows; re-arming drops (§47, upper-bound path, round 6)

Continues `MXRevisit.lean`.  Discharges the window hypothesis `hep` of the zero-player bounds and
formalises the re-arming of drops.

**Formal results** (namespace `MX.ZeroPlayer`).
* *Walks* (pure combinatorics on a mover sequence): `wEdge`, `wFresh`, `wFirst`, closing set
  `wF`, discovery potential `wρ`; **`wF_card`**: if every crossed adjacency is the start hole or the
  initial adjacency of a visited token, at most **two** first crossings enter an already visited
  token; **`wcert`**: the discovery potential is a feedback certificate (`fvs_rigid` form) with
  `F = wF` (every other token has only its discovery parent below it).
* `cw_next`, `cw_back` (continuations: the next mover is the old pointer target; the mover now points
  at the previous mover), **`cw_nowall`** (no walls in injective continuation windows).
* **`cont_window`**: in a single-lock run (owners, no free states, all moves) with no repeated
  configuration, every window of consecutive continuations has `≤ (k + 1) k²` moves.
  **`hep_of_inj`** (the window hypothesis holds with `M = zpM k = (k + 1) k²`).
* Hypothesis-free bounds: **`zp_length_inj`** (any digraphs, injective:
  `L ≤ ((W + 2)(2k + 2) M + 1) M`, `W` = drops), **`sym_zp_length'`, `scc_zp_length'`**,
  **`sym_zp_reach'`, `scc_zp_reach'`** (every configuration of a zero-player run occurs by time
  `sccP k m = ((m + 3)(2k + 2)(k + 1)k² + 1)(k + 1)k²`), `reach_prefix`, and the end-to-end
  **`scc_zp_dist`**: along a zero-player trajectory of an SCC-symmetric instance every `conf j` is
  reachable from `conf 0` in `≤ sccP k m` moves, so every cheapest run to it is that short.
* *Drops*: **`drop_hole`** (the drop bouncer `x = mv t` took the stick router's released hole at
  `s + 1` and still sits on the twin of the stick state at `t`), **`rearm_bounce`** (a re-entry into
  a state whose twin-holder left it and was not immediately followed is a bounce), **`drop_rearm`**:
  the first re-entry of the stick router into its stick state after a drop — needed by every later
  drop through that stick state — is the second move of a bounce (a *pull-in*), consuming exactly
  the hole the drop parked.

**Paper (ro/sec47/paths.md, UB-14, UB-15).**  Zero-player single-lock runs are polynomial except for
drops at one-way arcs inside strongly connected parts of token digraphs; each such drop is
re-armed by its own pull-in bounce (a matching, not a fan-in), and a pull-in's mirror reaches back
only to the immediately preceding bounce, so it un-executes the last drop exactly when no bounce
lies between them.  **Open:** a potential bounding re-arms (equivalently drops) polynomially.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### Walks: fresh entries and first crossings -/

section Walk

variable (mv : ℕ → Fin k) (p q : ℕ) (r : Fin k)

/-- The adjacency crossed by the walker at step `t + 1` (from `mv t` into `mv (t + 1)`). -/
def wEdge (t : ℕ) : Sym2 (Fin k) := s(mv t, mv (t + 1))

/-- Step `t + 1` enters a fresh token (not `r`, not visited in `[p, t]`). -/
def wFresh (t : ℕ) : Prop := mv (t + 1) ≠ r ∧ ∀ t', p ≤ t' → t' ≤ t → mv t' ≠ mv (t + 1)

/-- Step `t + 1` crosses its adjacency for the first time (the start hole `s(r, mv p)` counts as
crossed at the start). -/
def wFirst (t : ℕ) : Prop :=
  wEdge mv t ≠ s(r, mv p) ∧ ∀ t', p ≤ t' → t' < t → wEdge mv t' ≠ wEdge mv t

open Classical in
/-- The *closing* tokens: targets of first crossings that are not fresh. -/
noncomputable def wF : Finset (Fin k) :=
  ((Finset.Ico p (q - 1)).filter (fun t => wFirst mv p r t ∧ ¬ wFresh mv p r t)).image
    (fun t => mv (t + 1))

open Classical in
/-- The visited tokens (`r` and the movers of `[p, q)`). -/
noncomputable def wV : Finset (Fin k) := insert r ((Finset.Ico p q).image mv)

open Classical in
/-- First visit time. -/
noncomputable def fv (x : Fin k) : ℕ :=
  if hx : ∃ t, p ≤ t ∧ t < q ∧ mv t = x then Nat.find hx else 0

open Classical in
/-- Discovery potential: `r` first, then by first visit. -/
noncomputable def wρ (x : Fin k) : ℕ := if x = r then 0 else fv mv p q x + 1

variable {mv p q r}

lemma fv_spec {x : Fin k} {t : ℕ} (h1 : p ≤ t) (h2 : t < q) (h3 : mv t = x) :
    p ≤ fv mv p q x ∧ fv mv p q x ≤ t ∧ mv (fv mv p q x) = x := by
  classical
  have hx : ∃ t, p ≤ t ∧ t < q ∧ mv t = x := ⟨t, h1, h2, h3⟩
  have e : fv mv p q x = Nat.find hx := by simp only [fv, hx, ↓reduceDIte]
  rw [e]
  obtain ⟨a, -, c⟩ := Nat.find_spec hx
  exact ⟨a, Nat.find_min' hx ⟨h1, h2, h3⟩, c⟩

lemma fv_eq {x : Fin k} {t : ℕ} (h1 : p ≤ t) (h2 : t < q) (h3 : mv t = x)
    (hmin : ∀ t', p ≤ t' → t' < t → mv t' ≠ x) : fv mv p q x = t := by
  obtain ⟨a, b, c⟩ := fv_spec h1 h2 h3
  by_contra hne
  exact hmin _ a (by omega) c

open Classical in
/-- **At most two closing tokens.**  If every crossed adjacency is the start hole or the initial
adjacency `g x` of a visited token, then at most two first crossings are not fresh
(`|H| ≤ |V| + 1` adjacencies, `|V| - 1` of them first crossed by discovery steps). -/
theorem wF_card (g : Fin k → Sym2 (Fin k)) (hpq : p < q) (hr : r ≠ mv p)
    (hcross : ∀ t, p ≤ t → t + 1 < q →
      wEdge mv t ∈ insert s(r, mv p) ((wV mv p q r).image g)) :
    (wF mv p q r).card ≤ 2 := by
  classical
  set h0 := s(r, mv p) with hh0
  set V := wV mv p q r with hV
  set H := insert h0 ((Finset.Ico p (q - 1)).image (wEdge mv)) with hH
  set Fr := (Finset.Ico p (q - 1)).filter (fun t => wFresh mv p r t) with hFr
  set FC := (Finset.Ico p (q - 1)).filter (fun t => wFirst mv p r t) with hFC
  have hHS : H ⊆ insert h0 (V.image g) := by
    intro e he
    rw [hH, Finset.mem_insert, Finset.mem_image] at he
    rcases he with e0 | ⟨t, ht, rfl⟩
    · rw [e0]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_Ico] at ht
      exact hcross t ht.1 (by omega)
  have hHc : H.card ≤ V.card + 1 :=
    (Finset.card_le_card hHS).trans ((Finset.card_insert_le _ _).trans
      (by have := Finset.card_image_le (s := V) (f := g); omega))
  have hFrFC : Fr ⊆ FC := by
    intro t ht
    rw [hFr, Finset.mem_filter] at ht
    rw [hFC, Finset.mem_filter]
    obtain ⟨htI, hne, hmin⟩ := ht
    rw [Finset.mem_Ico] at htI
    refine ⟨Finset.mem_Ico.2 htI, ?_, ?_⟩
    · intro e
      unfold wEdge at e
      rw [Sym2.eq_iff] at e
      rcases e with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact hmin p le_rfl htI.1 e2.symm
      · exact hne e2
    · intro t' h1 h2 e
      unfold wEdge at e
      rw [Sym2.eq_iff] at e
      rcases e with ⟨-, e2⟩ | ⟨e1, -⟩
      · exact hmin (t' + 1) (by omega) (by omega) e2
      · exact hmin t' h1 (by omega) e1
  have hFCc : FC.card ≤ H.card - 1 := by
    have hsub : FC.image (wEdge mv) ⊆ H.erase h0 := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
      rw [hFC, Finset.mem_filter] at ht
      refine Finset.mem_erase.2 ⟨ht.2.1, ?_⟩
      rw [hH]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht.1)
    have hinj : Set.InjOn (wEdge mv) FC := by
      intro a ha b hb hab
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      rw [Finset.mem_Ico] at ha hb
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hb.2.2 a ha.1.1 hlt hab
      · exact ha.2.2 b hb.1.1 hlt hab.symm
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_insert_self _ _)]
      at this
    exact this
  have hFrc : V.card - 2 ≤ Fr.card := by
    have hsub : (V.erase r).erase (mv p) ⊆ Fr.image (fun t => mv (t + 1)) := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      obtain ⟨hxp, hxr, hxV⟩ := hx
      rw [hV, wV, Finset.mem_insert, Finset.mem_image] at hxV
      rcases hxV with e | ⟨t₀, ht₀, e⟩
      · exact absurd e hxr
      rw [Finset.mem_Ico] at ht₀
      obtain ⟨a, b, c⟩ := fv_spec ht₀.1 ht₀.2 e
      set f := fv mv p q x with hf
      have hfp : f ≠ p := fun h' => hxp (by rw [← c, h'])
      refine Finset.mem_image.2 ⟨f - 1, ?_, by rw [show f - 1 + 1 = f by omega]; exact c⟩
      rw [hFr, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, by rw [show f - 1 + 1 = f by omega, c]; exact hxr, ?_⟩
      intro t' h1 h2 e'
      rw [show f - 1 + 1 = f by omega, c] at e'
      have := (fv_spec (q := q) (x := x) h1 (by omega) e').2.1
      omega
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hpV : mv p ∈ V.erase r := Finset.mem_erase.2 ⟨Ne.symm hr, by
      rw [hV, wV]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_Ico.2 ⟨le_rfl, hpq⟩))⟩
    rw [Finset.card_erase_of_mem hpV, Finset.card_erase_of_mem (by
      rw [hV, wV]; exact Finset.mem_insert_self _ _)] at h1
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := FC) (p := fun t => wFresh mv p r t)
  have hA : (Finset.Ico p (q - 1)).filter (fun t => wFirst mv p r t ∧ ¬ wFresh mv p r t) ⊆
      FC.filter (fun t => ¬ wFresh mv p r t) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨by rw [hFC, Finset.mem_filter]; exact ⟨ht.1, ht.2.1⟩, ht.2.2⟩
  have hB : Fr ⊆ FC.filter (fun t => wFresh mv p r t) := by
    intro t ht
    rw [Finset.mem_filter]
    exact ⟨hFrFC ht, (Finset.mem_filter.1 ht).2⟩
  have hVc : 2 ≤ V.card := by
    have : ({r, mv p} : Finset (Fin k)) ⊆ V := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hV, wV]
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨le_rfl, hpq⟩))
    have := Finset.card_le_card this
    rw [Finset.card_pair hr] at this
    exact this
  unfold wF
  refine Finset.card_image_le.trans ?_
  have := Finset.card_le_card hA
  have := Finset.card_le_card hB
  omega

open Classical in
/-- **Discovery certificate.**  If every adjacency of `E` is the start hole or crossed by the walk,
then in `T` (tokens visited in `[p, q)`) every token outside the closing set `wF` has at most one
neighbour outside `wF` of smaller or equal discovery potential: its *parent* (the token it was
discovered from).  This is the feedback certificate of `fvs_rigid` with `F = wF`. -/
theorem wcert {T : Finset (Fin k)} {E : Finset (Sym2 (Fin k))}
    (hT : ∀ z ∈ T, ∃ t, p ≤ t ∧ t < q ∧ mv t = z)
    (hE : ∀ e ∈ E, e = s(r, mv p) ∨ ∃ t, p ≤ t ∧ t + 1 < q ∧ wEdge mv t = e) :
    ∀ z ∈ T, z ∉ wF mv p q r → ∀ w₁ ∈ T, w₁ ∉ wF mv p q r → ∀ w₂ ∈ T, w₂ ∉ wF mv p q r →
      w₁ ≠ z → w₂ ≠ z → s(z, w₁) ∈ E → s(z, w₂) ∈ E →
      wρ mv p q r w₁ ≤ wρ mv p q r z → wρ mv p q r w₂ ≤ wρ mv p q r z → w₁ = w₂ := by
  classical
  suffices key : ∀ z ∈ T, z ∉ wF mv p q r → ∀ w ∈ T, w ∉ wF mv p q r → w ≠ z → s(z, w) ∈ E →
      wρ mv p q r w ≤ wρ mv p q r z →
      w = if fv mv p q z = p then r else mv (fv mv p q z - 1) by
    intro z hz hzF w₁ h1 h1F w₂ h2 h2F n1 n2 e1 e2 l1 l2
    rw [key z hz hzF w₁ h1 h1F n1 e1 l1, key z hz hzF w₂ h2 h2F n2 e2 l2]
  intro z hz hzF w hw hwF hwz he hle
  have hρr : ∀ x, wρ mv p q r x = 0 → x = r := by
    intro x hx; unfold wρ at hx; by_contra hne; simp [hne] at hx
  by_cases hzr : z = r
  · exfalso
    have : wρ mv p q r z = 0 := by unfold wρ; simp [hzr]
    exact hwz ((hρr w (by omega)).trans hzr.symm)
  have hρz : wρ mv p q r z = fv mv p q z + 1 := by unfold wρ; simp [hzr]
  obtain ⟨tz, htz1, htz2, htz3⟩ := hT z hz
  have hFmem : ∀ t, p ≤ t → t + 1 < q → wFirst mv p r t → ¬ wFresh mv p r t →
      mv (t + 1) ∈ wF mv p q r := by
    intro t h1 h2 h3 h4
    unfold wF
    exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, h3, h4⟩, rfl⟩
  by_cases h0c : s(z, w) = s(r, mv p)
  · rw [Sym2.eq_iff] at h0c
    rcases h0c with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact absurd e1 hzr
    · have : fv mv p q z = p := fv_eq le_rfl (by omega) e1.symm (fun t' a b => by omega)
      simp only [this, ↓reduceIte]
      exact e2
  rcases hE _ he with e0 | ⟨t₀, h1, h2, e⟩
  · exact absurd e0 h0c
  have hex : ∃ t, p ≤ t ∧ t + 1 < q ∧ wEdge mv t = s(z, w) := ⟨t₀, h1, h2, e⟩
  obtain ⟨a1, a2, a3⟩ := Nat.find_spec hex
  set t := Nat.find hex with ht
  have hfirst : wFirst mv p r t := by
    refine ⟨by rw [a3]; exact h0c, ?_⟩
    intro t' b1 b2 eq
    have := Nat.find_min' hex ⟨b1, by omega, eq.trans a3⟩
    omega
  unfold wEdge at a3
  rw [Sym2.eq_iff] at a3
  rcases a3 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · by_cases hfr : wFresh mv p r t
    · exfalso
      have hw1 : w ≠ r := e2 ▸ hfr.1
      have hfw : fv mv p q w = t + 1 :=
        fv_eq (by omega) a2 e2 (fun t' b1 b2 => by rw [← e2]; exact hfr.2 t' b1 (by omega))
      have hρw : wρ mv p q r w = t + 2 := by unfold wρ; simp [hw1, hfw]
      have := (fv_spec (q := q) a1 (by omega) e1).2.1
      omega
    · exact absurd (e2 ▸ hFmem t a1 a2 hfirst hfr) hwF
  · by_cases hfr : wFresh mv p r t
    · have hfz : fv mv p q z = t + 1 :=
        fv_eq (by omega) a2 e2 (fun t' b1 b2 => by rw [← e2]; exact hfr.2 t' b1 (by omega))
      simp only [hfz, show t + 1 ≠ p by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact e1.symm
    · exact absurd (e2 ▸ hFmem t a1 a2 hfirst hfr) hzF

end Walk


/-! ### Continuation windows of injective runs are short -/

section Window

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma conf_const_mv (h : IsRun I conf o L) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {z : Fin k} {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ L) (hno : ∀ t, a ≤ t → t < b → mv t ≠ z) : conf b z = conf a z :=
  conf_const h hab hb (fun t h1 h2 s e => by
    obtain ⟨s', hs'⟩ := hmv t (by omega)
    rw [hs'] at e
    exact hno t h1 h2 (Prod.mk.inj (Option.some.inj e)).1)

lemma ptr_const (h : IsRun I conf o L) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {z : Fin k} {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ L) (hno : ∀ t, a ≤ t → t < b → mv t ≠ z) :
    holeTg I (conf b) z = holeTg I (conf a) z := by
  unfold holeTg; rw [conf_const_mv h mv hmv hab hb hno]

/-- In a continuation step the next mover is the token the previous mover pointed at. -/
lemma cw_next (hI : I.SymmTwin) (h : IsRun I conf o L) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {t : ℕ} (htL : t + 1 < L)
    (hc : ∀ i s, o (t + 1) = some (i, s) → I.twin s = some (conf t (mv t))) :
    holeTg I (conf t) (mv t) = mv (t + 1) := by
  obtain ⟨s₁, hot⟩ := hmv (t + 1) htL
  rw [holeTg_eq (hI _ _ (hc _ _ hot)), owner_mover h htL hot]

/-- After a continuation move the mover points at the previous mover. -/
lemma cw_back (h : IsRun I conf o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {t : ℕ} (htL : t + 1 < L)
    (hc : ∀ i s, o (t + 1) = some (i, s) → I.twin s = some (conf t (mv t))) :
    holeTg I (conf (t + 2)) (mv (t + 1)) = mv t := by
  obtain ⟨s₁, hot⟩ := hmv (t + 1) htL
  have h1 : conf (t + 1 + 1) (mv (t + 1)) = s₁ := conf_succ_mover h htL hot
  rw [show t + 2 = t + 1 + 1 by rfl, holeTg_eq (by rw [h1]; exact hc _ _ hot),
    hown t (by omega)]

/-- **No walls in injective continuation windows.**  If `a` and `b` point at each other at a time
`t` of the window and `a` moves in the window (before its last step), the configuration repeats:
the wall cannot have been created by a move (`CanMove`), and when one of them leaves, the other
"re-enters" its own state. -/
lemma cw_nowall (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {p q : ℕ} (hqL : q ≤ L)
    (hcont : ∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
      I.twin s = some (conf t (mv t)))
    {t : ℕ} (hpt : p ≤ t) (htq : t < q) {a b : Fin k} (hab : a ≠ b)
    (hmove : ∃ τ, p ≤ τ ∧ τ + 1 < q ∧ mv τ = a)
    (hta : holeTg I (conf t) a = b) (htb : holeTg I (conf t) b = a) : False := by
  classical
  -- the two states are twins of each other
  have htw : ∀ u u', holeTg I (conf t) u = u' → holeTg I (conf t) u' = u →
      I.twin (conf t u) = some (conf t u') := by
    intro u u' h1 h2
    obtain ⟨su, hsu, -⟩ := not_freeSt (hnf t (by omega) u)
    obtain ⟨su', hsu', -⟩ := not_freeSt (hnf t (by omega) u')
    rw [holeTg_eq hsu] at h1
    rw [holeTg_eq hsu'] at h2
    have e := hS su (conf t u') (conf t u) su' (hI _ _ hsu) hsu'
      (by rw [h1, hown t (by omega)]) (by rw [h2, hown t (by omega)])
    rw [hsu, e]
  have hab' := htw a b hta htb
  have hba' := htw b a htb hta
  -- (1) neither moved in `[p, t)`
  have step1 : ∀ u u', u ≠ u' → I.twin (conf t u) = some (conf t u') → ∀ c, c < t →
      mv c = u → (∀ d, c < d → d < t → mv d ≠ u ∧ mv d ≠ u') → False := by
    intro u u' huu e c hct hc hno
    obtain ⟨s, hs⟩ := hmv c (by omega)
    have hst := h c (by omega)
    rw [hs, hc] at hst
    have e1 : conf (c + 1) u = conf t u :=
      (conf_const_mv h mv hmv (a := c + 1) (b := t) (by omega) (by omega)
        (fun d h1 h2 => (hno d (by omega) h2).1)).symm
    have e2 : conf c u' = conf t u' :=
      (conf_const_mv h mv hmv (a := c) (b := t) (by omega) (by omega)
        (fun d h1 h2 => by
          rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
          · rw [hc]; exact huu
          · exact (hno d hlt h2).2)).symm
    have hsu : s = conf t u := by
      rw [← e1, hst.2, Function.update_self]
    exact hst.1.2.2 u' (Ne.symm huu) (by rw [hsu, e, e2])
  have hnomove : ∀ c, p ≤ c → c < t → mv c ≠ a ∧ mv c ≠ b := by
    by_contra hc
    push Not at hc
    obtain ⟨c₀, h1, h2, h3⟩ := hc
    have hP : mv c₀ = a ∨ mv c₀ = b := by
      by_cases hca : mv c₀ = a
      · exact Or.inl hca
      · exact Or.inr (h3 hca)
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_last (P := fun x => mv x = a ∨ mv x = b) h2 hP
    have hno : ∀ d, c < d → d < t → mv d ≠ a ∧ mv d ≠ b := fun d d1 d2 => by
      have := hc4 d d1 d2
      push Not at this
      exact this
    rcases hc3 with e | e
    · exact step1 a b hab hab' c hc2 e hno
    · exact step1 b a (Ne.symm hab) hba' c hc2 e (fun d d1 d2 => (hno d d1 d2).symm)
  -- (2) the first move of `a` or `b` from `t` on repeats the configuration
  have hex : ∃ τ, t ≤ τ ∧ τ + 1 < q ∧ (mv τ = a ∨ mv τ = b) := by
    obtain ⟨τ, h1, h2, h3⟩ := hmove
    by_cases hτ : τ < t
    · exact absurd h3 (hnomove τ h1 hτ).1
    · exact ⟨τ, by omega, h2, Or.inl h3⟩
  obtain ⟨b1, b2, b3⟩ := Nat.find_spec hex
  set τ := Nat.find hex with hτ
  have hfree : ∀ d, t ≤ d → d < τ → mv d ≠ a ∧ mv d ≠ b := by
    intro d d1 d2
    have := Nat.find_min hex (m := d) d2
    push Not at this
    have h' := this d1 (by omega)
    exact h'
  have step2 : ∀ u u', u ≠ u' → mv τ = u → holeTg I (conf t) u = u' →
      I.twin (conf t u) = some (conf t u') → (∀ d, t ≤ d → d < τ → mv d ≠ u ∧ mv d ≠ u') →
      False := by
    intro u u' huu hu hpu e hno
    have ec : ∀ x, x = u ∨ x = u' → conf τ x = conf t x := fun x hx =>
      conf_const_mv h mv hmv (by omega) (by omega) (fun d d1 d2 => by
        rcases hx with rfl | rfl
        · exact (hno d d1 d2).1
        · exact (hno d d1 d2).2)
    have hn := cw_next hI h mv hmv (t := τ) (by omega) (hcont τ (by omega) b2)
    rw [hu] at hn
    have hpu' : holeTg I (conf τ) u = u' := by unfold holeTg; rw [ec u (Or.inl rfl)]; exact hpu
    rw [hpu'] at hn
    obtain ⟨s₁, hot⟩ := hmv (τ + 1) (by omega)
    have htw1 := hcont τ (by omega) b2 _ _ hot
    rw [hu, ec u (Or.inl rfl)] at htw1
    have hs₁ : s₁ = conf t u' := by
      have := hI _ _ htw1
      rw [e] at this
      exact (Option.some.inj this).symm
    have hst := h (τ + 1) (by omega)
    rw [hot] at hst
    have hu'τ : conf (τ + 1) (mv (τ + 1)) = conf t u' := by
      rw [← hn]
      rw [conf_succ_other h (by omega) (fun s e' => by
        obtain ⟨s', hs'⟩ := hmv τ (by omega)
        rw [hs'] at e'
        have := (Prod.mk.inj (Option.some.inj e')).1
        rw [hu] at this
        exact huu this), ec u' (Or.inr rfl)]
    refine hinj (τ + 1) (τ + 1 + 1) (by omega) (by omega) ?_
    rw [hst.2, hs₁, ← hu'τ, Function.update_eq_self]
  rcases b3 with e | e
  · exact step2 a b hab e hta hab' hfree
  · exact step2 b a (Ne.symm hab) e htb hba' (fun d d1 d2 => (hfree d d1 d2).symm)

/-- **Continuation windows are short (discharges `hep`).**  In a single-lock run with owners
respected, no free states, every step a move and **no repeated configuration**, every window
`[p, q)` of consecutive continuations (every move after the first enters the twin of the state
the previous mover left) has `q - p ≤ (k + 1) k²` moves.

Proof: the walker crosses only the start hole and initial adjacencies of visited tokens, so at
most two first crossings enter an already visited token (`wF_card`); with the discovery
potential this is a feedback certificate (`wcert`) for the occupied adjacencies plus the hole
(`cont_occ`), walls are impossible (`cw_nowall`), and `fvs_rigid` makes the configuration a
function of (occupied adjacencies, pointers of the ≤ 2 closing tokens). -/
theorem cont_window (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    (hcont : ∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
      I.twin s = some (conf t (mv t))) :
    q - p ≤ (k + 1) * k ^ 2 := by
  classical
  rcases Nat.lt_or_ge q (p + 2) with hsmall | hbig
  · rcases Nat.eq_or_lt_of_le hpq with e | hlt
    · omega
    · have hk : 0 < k := Fin.pos (mv p)
      have : 1 ≤ (k + 1) * k ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos hk)
      omega
  have hk : 0 < k := Fin.pos (mv p)
  set q₁ := q - 1 with hq₁
  set r := holeTg I (conf (p + 1)) (mv p) with hr
  set T := (Finset.Ico p q₁).image mv with hT
  set F := wF mv p q r with hF
  set E := epochE I conf T p (mv p) with hE
  have hnext : ∀ t, p ≤ t → t + 1 < q → holeTg I (conf t) (mv t) = mv (t + 1) :=
    fun t h1 h2 => cw_next hI h mv hmv (by omega) (hcont t h1 h2)
  have hback : ∀ t, p ≤ t → t + 1 < q → holeTg I (conf (t + 2)) (mv (t + 1)) = mv t :=
    fun t h1 h2 => cw_back h hown mv hmv (by omega) (hcont t h1 h2)
  have hrne : r ≠ mv p := by
    obtain ⟨s', htw, hne⟩ := not_freeSt (hnf (p + 1) (by omega) (mv p))
    rw [hr, holeTg_eq htw]
    rwa [hown (p + 1) (by omega)] at hne
  -- every crossing is the start hole or the initial adjacency of a visited token
  have hcross : ∀ t, p ≤ t → t + 1 < q → wEdge mv t ∈ insert s(r, mv p)
      ((wV mv p q r).image (fun x => s(x, holeTg I (conf p) x))) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro h1 h2
      have hnx := hnext t h1 h2
      by_cases hm : ∃ σ, p ≤ σ ∧ σ < t ∧ mv σ = mv t
      · obtain ⟨σ₀, a1, a2, a3⟩ := hm
        obtain ⟨σ, c1, c2, c3, c4⟩ := exists_last (P := fun x => mv x = mv t) a2 a3
        have hpc : holeTg I (conf t) (mv t) = holeTg I (conf (σ + 1)) (mv t) :=
          ptr_const h mv hmv (by omega) (by omega) (fun d d1 d2 => c4 d (by omega) d2)
        rcases Nat.eq_or_lt_of_le (show p ≤ σ by omega) with e | hlt
        · apply Finset.mem_insert.2; left
          unfold wEdge
          rw [← hnx, hpc, ← c3, ← e, ← hr, Sym2.eq_swap]
        · have hb := hback (σ - 1) (by omega) (by omega)
          rw [show σ - 1 + 2 = σ + 1 by omega, show σ - 1 + 1 = σ by omega, c3] at hb
          have := ih (σ - 1) (by omega) (by omega) (by omega)
          unfold wEdge at this ⊢
          rw [show σ - 1 + 1 = σ by omega, c3] at this
          have e' : s(mv t, mv (σ - 1)) = s(mv (σ - 1), mv t) := Sym2.eq_swap
          rw [← hnx, hpc, hb, e']
          exact this
      · push Not at hm
        have hpc : holeTg I (conf t) (mv t) = holeTg I (conf p) (mv t) :=
          ptr_const h mv hmv h1 (by omega) (fun d d1 d2 => hm d d1 d2)
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.2 ⟨mv t, ?_, ?_⟩
        · unfold wV
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_Ico.2 ⟨h1, by omega⟩))
        · unfold wEdge; rw [← hnx, hpc]
  have hFc : F.card ≤ 2 := wF_card _ (by omega) hrne hcross
  -- the adjacencies of the epoch are crossed
  have hTw : ∀ z ∈ T, ∃ t, p ≤ t ∧ t < q ∧ mv t = z := by
    intro z hz
    obtain ⟨t, ht, e⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_Ico] at ht
    exact ⟨t, ht.1, by omega, e⟩
  have hEcr : ∀ e ∈ E, e = s(r, mv p) ∨ ∃ t, p ≤ t ∧ t + 1 < q ∧ wEdge mv t = e := by
    intro e he
    rw [hE] at he
    unfold epochE occE at he
    rw [Finset.mem_insert, Finset.mem_image] at he
    rcases he with e0 | ⟨z, hz, rfl⟩
    · left; rw [e0, ← hr, Sym2.eq_swap]
    · right
      obtain ⟨t₀, ht₀, e⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_Ico] at ht₀
      obtain ⟨a1, a2, a3⟩ := fv_spec (q := q) ht₀.1 (by omega) e
      set f := fv mv p q z with hf
      have hpc : holeTg I (conf f) z = holeTg I (conf p) z :=
        ptr_const h mv hmv a1 (by omega) (fun d d1 d2 e' => by
          have := (fv_spec (q := q) d1 (by omega) e').2.1
          omega)
      refine ⟨f, a1, by omega, ?_⟩
      unfold wEdge
      rw [← hnext f a1 (by omega), a3, hpc]
  have hcert := wcert (r := r) hTw hEcr
  -- occupied adjacencies stay in `E`
  have hocc := cont_occ hI h hown (p := p) (q := q₁) (by omega) T mv
    (fun t h1 h2 => hmv t (by omega)) (fun t h1 h2 => Finset.mem_image_of_mem _
      (Finset.mem_Ico.2 ⟨h1, h2⟩)) (fun t h1 h2 => hcont t h1 (by omega))
  have hadj : ∀ t, p ≤ t → t ≤ q₁ → ∀ z ∈ T, s(z, holeTg I (conf t) z) ∈ E :=
    fun t h1 h2 z hz => hocc t h1 h2 (by unfold occE; exact Finset.mem_image_of_mem _ hz)
  have hpt : ∀ t, t ≤ L → ∀ z, ∃ s', I.twin (conf t z) = some s' ∧
      holeTg I (conf t) z = I.owner s' := by
    intro t ht z
    obtain ⟨s', htw, -⟩ := not_freeSt (hnf t ht z)
    exact ⟨s', htw, holeTg_eq htw⟩
  have hEP : ∀ t, t ≤ L → ∀ z, EarPts I (conf t) z (holeTg I (conf t) z) := by
    intro t ht z
    obtain ⟨s', htw, he⟩ := hpt t ht z
    exact ⟨s', htw, he.symm⟩
  have hnwT : ∀ t, p ≤ t → t ≤ q₁ → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → holeTg I (conf t) a = b →
      holeTg I (conf t) b ≠ a := by
    intro t h1 h2 a ha b _ hab e1 e2
    obtain ⟨τ, hτ, e⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_Ico] at hτ
    exact cw_nowall hI hS h hown mv hmv hnf hinj hqL hcont h1 (by omega) hab
      ⟨τ, hτ.1, by omega, e⟩ e1 e2
  have hnwP : ∀ t, p ≤ t → t ≤ q₁ → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → EarPts I (conf t) a b →
      ¬ EarPts I (conf t) b a := by
    intro t h1 h2 a ha b hb hab ⟨s₁, h₁, e₁⟩ ⟨s₂, h₂, e₂⟩
    exact hnwT t h1 h2 a ha b hb hab (by rw [holeTg_eq h₁, e₁]) (by rw [holeTg_eq h₂, e₂])
  -- the key
  set key : ℕ → Finset (Sym2 (Fin k)) × (Fin k → Fin k) := fun t =>
    (T.image (fun z => s(z, holeTg I (conf t) z)),
      fun z => if z ∈ F then holeTg I (conf t) z else z) with hkey
  set Cod := (E.powersetCard T.card) ×ˢ
    (Fintype.piFinset (fun z : Fin k => if z ∈ F then (Finset.univ : Finset (Fin k)) else {z}))
    with hCod
  have hmem : ∀ t, p ≤ t → t ≤ q₁ → key t ∈ Cod := by
    intro t h1 h2
    refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact hadj t h1 h2 z hz
    · exact Finset.card_image_of_injOn (ear_pair_injOn I (conf t) T _
        (fun z _ => hEP t (by omega) z) (hnwP t h1 h2))
    · rw [Fintype.mem_piFinset]
      intro z
      by_cases hz : z ∈ F <;> simp [hkey, hz]
  have hdet : ∀ t₁ t₂, p ≤ t₁ → t₁ ≤ q₁ → p ≤ t₂ → t₂ ≤ q₁ → key t₁ = key t₂ →
      conf t₁ = conf t₂ := by
    intro t₁ t₂ a1 b1 a2 b2 he
    rw [hkey, Prod.mk.injEq] at he
    obtain ⟨himg, hFf⟩ := he
    have hFe : ∀ z ∈ F, holeTg I (conf t₁) z = holeTg I (conf t₂) z := by
      intro z hz
      have := congrFun hFf z
      simpa [hz] using this
    have hall := fvs_rigid (adj := fun a b => s(a, b) ∈ E) hcert (hadj t₁ a1 b1) (hadj t₂ a2 b2)
      himg (hnwT t₁ a1 b1) (hnwT t₂ a2 b2) hFe
    funext z
    by_cases hz : z ∈ T
    · obtain ⟨s₁, h₁, e₁⟩ := hpt t₁ (by omega) z
      obtain ⟨s₂, h₂, e₂⟩ := hpt t₂ (by omega) z
      exact hS _ _ _ _ h₁ h₂ (by rw [hown t₁ (by omega), hown t₂ (by omega)])
        (by rw [← e₁, ← e₂]; exact hall z hz)
    · have hno : ∀ d, p ≤ d → d < q₁ → mv d ≠ z := fun d d1 d2 e =>
        hz (by rw [← e]; exact Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨d1, d2⟩))
      rw [conf_const_mv h mv hmv a1 (by omega) (fun d d1 d2 => hno d d1 (by omega)),
        conf_const_mv h mv hmv a2 (by omega) (fun d d1 d2 => hno d d1 (by omega))]
  have hcard : (Finset.Icc p q₁).card ≤ Cod.card := by
    apply Finset.card_le_card_of_injOn key
    · intro t ht
      rw [Finset.coe_Icc, Set.mem_Icc] at ht
      exact hmem t ht.1 ht.2
    · intro a ha b hb hab
      rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have hc := hdet a b ha.1 ha.2 hb.1 hb.2 hab
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hinj a b hlt (by omega) hc
      · exact hinj b a hlt (by omega) hc.symm
  rw [Nat.card_Icc, hCod, Finset.card_product, Finset.card_powersetCard, card_piFinset_F] at hcard
  have h1 : E.card.choose T.card ≤ T.card + 1 := choose_le_succ (card_epochE_le I conf T p (mv p))
  have h2 : T.card ≤ k := by simpa using Finset.card_le_univ T
  have h3 : k ^ F.card ≤ k ^ 2 := Nat.pow_le_pow_right hk hFc
  calc q - p = q₁ + 1 - p := by omega
    _ ≤ E.card.choose T.card * k ^ F.card := hcard
    _ ≤ (k + 1) * k ^ 2 := Nat.mul_le_mul (by omega) h3

end Window

/-! ### Re-arming a drop needs a pull-in bounce -/

section Rearm

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The hole parked by a drop.**  Let `t` be a drop of an injective zero-player run
(`g = gap t`, `t₀ = t - g`, `s = t₀ - g`, `w = mv s` the stick router whose one-way move at `s`
stopped the mirror).  Then the drop bouncer `x = mv t = mv (t + 1)` is the router that took the
hole `w` released at `s` (`mv t = mv (s + 1)`), and at time `t` it still sits on the twin of `w`'s
stick state `σ = conf s w`: the first move of the drop releases `{x, w}` towards `w`, which refuses
(`drop_oneway`). -/
theorem drop_hole (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t : ℕ} (hd : IsDrop L mv t) :
    mv (t + 1) = mv t ∧
      mv t = mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t + 1) ∧
      mv t ≠ mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t) ∧
      I.twin (conf t (mv t)) = some (conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t)
        (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t))) := by
  obtain ⟨hbt, hg, hlt⟩ := hd
  set g := gap (Bnc L mv) t with hgdef
  set t₀ := t - g with ht₀
  set g₀ := gap (Bnc L mv) t₀ with hg₀def
  have hg1 : 1 ≤ g := one_le_gap (bnc := Bnc L mv) t
  have hgl₀ : g₀ ≤ t₀ + 1 := gap_le (bnc := Bnc L mv) t₀
  have hb₀ : Bnc L mv t₀ := gap_bnc hg
  have hfr := gap_free (bnc := Bnc L mv) (t := t)
  have hfr₀ := gap_free (bnc := Bnc L mv) (t := t₀)
  have htL := hbt.1
  have hlt' : g < g₀ := hlt
  have hj₀ : gap (Bnc L mv) (t - gap (Bnc L mv) t) = g₀ := rfl
  have hi₀ : t - gap (Bnc L mv) t = t₀ := rfl
  have hg₀' : gap (Bnc L mv) t = g := rfl
  have hv : ∀ τ, t₀ - (g - 1) ≤ τ → τ < t₀ → mv τ ≠ mv t₀ := by
    intro τ h1 h2 e
    obtain ⟨a, b, hab, hb, e'⟩ := rv_repeat hI h hret hseq hown mv hmv hbt hg
      ⟨τ, by omega, h2, by omega, e⟩
    exact hinj a b hab (by omega) e'
  obtain ⟨hm, -, hs⟩ := mirror hI h hret hseq hown mv hmv (t := t₀) (n := g - 1) (by omega)
    (by omega) hb₀.2
    (fun τ a b e => hfr₀ (τ - 1) (by omega) (by omega)
      ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact e⟩) hv
    (fun i a b e => hfr (t₀ + i) (by omega) (by omega)
      ⟨by omega, by rw [show t₀ + i + 1 = t₀ + 1 + i by omega]; exact e⟩) (g - 1) le_rfl
  rw [show t₀ + 1 + (g - 1) = t by omega, show t₀ - (g - 1) = t - g - g + 1 by omega] at hm hs
  rw [show t - g - g + 1 + 1 = t - g - g + 2 by omega] at hs
  have hne : mv (t - g - g + 1) ≠ mv (t - g - g) := fun e =>
    hfr₀ (t - g - g) (by omega) (by omega) ⟨by omega, e⟩
  have hc := cont_of_ne hI h hret hseq mv hmv (t := t - g - g) (by omega) hne
  refine ⟨hbt.2, hm, by rw [hm]; exact hne, ?_⟩
  rw [hm, hs]
  exact hc

/-- **Re-entry after a refusal is a bounce.**  Suppose `x = mv t` sits at time `t` on the twin `β`
of a state `σ` of `w ≠ x`, leaves it at `t`, and the next move is not by `w`.  Then the first later
entry of `w` into `σ` is the second move of a bounce of `w` (a *pull-in*): the hole on the wire
`{w, x}` is never re-offered by `x` (it would have to re-enter `β` first, `RetProp`). -/
theorem rearm_bounce (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {t τ : ℕ} {w : Fin k} {σ : Fin m} (htw : I.twin (conf t (mv t)) = some σ)
    (hw : I.owner σ = w) (hxw : mv t ≠ w) (hnext : mv (t + 1) ≠ w) (htτ : t < τ) (hτL : τ < L)
    (hot : o τ = some (w, σ)) (hfirst : ∀ t', t < t' → t' < τ → o t' ≠ some (w, σ)) :
    t + 2 ≤ τ ∧ mv (τ - 1) = w := by
  have hτ2 : t + 2 ≤ τ := by
    by_contra hc
    have e : τ = t + 1 := by omega
    subst e
    obtain ⟨s₁, hs₁⟩ := hmv (t + 1) hτL
    rw [hot] at hs₁
    exact hnext (Prod.mk.inj (Option.some.inj hs₁)).1.symm
  refine ⟨hτ2, ?_⟩
  obtain ⟨y, hy⟩ := hmv (τ - 1) (by omega)
  have hot' : o (τ - 1 + 1) = some (w, σ) := by rw [show τ - 1 + 1 = τ by omega]; exact hot
  rcases seq_step hI h hret (t := τ - 1) (by omega) (hseq (τ - 1) (by omega)) hy hot' with e | hc
  · exact e.symm
  · exfalso
    set x := mv t with hx
    have hβ : I.twin σ = some (conf t x) := hI _ _ htw
    rw [hβ] at hc
    have hcx : conf (τ - 1) (mv (τ - 1)) = conf t x := (Option.some.inj hc).symm
    have hj : mv (τ - 1) = x := by
      rw [← hown (τ - 1) (by omega) (mv (τ - 1)), hcx, hown t (by omega)]
    rw [hj] at hcx
    obtain ⟨s₀, hs₀⟩ := hmv t (by omega)
    obtain ⟨t'', h1, h2, i, s', hot'', hix, htw'⟩ :=
      hret x t (τ - 1) (by omega) hcx t le_rfl (by omega) s₀ hs₀
    have hs' : s' = σ := by
      have e1 := hI _ _ htw'
      rw [htw] at e1
      exact (Option.some.inj e1).symm
    subst hs'
    have hi : i = w := by rw [← hw, owner_mover h (by omega) hot'']
    subst hi
    rcases Nat.eq_or_lt_of_le h1 with e | hlt
    · subst e
      rw [hs₀] at hot''
      exact hxw (Prod.mk.inj (Option.some.inj hot'')).1
    · exact hfirst t'' hlt (by omega) hot''

/-- **Re-arming a drop is a pull-in bounce.**  After a drop `t` of an injective zero-player run with
stick router `w = mv s` and stick state `σ = conf s w` (`s = t - 2 gap t`), the first later entry of
`w` into `σ` — which every later drop through the same stick state needs — is the second move of a
bounce of `w`, at least two steps after the drop.  (It consumes exactly the hole parked by the
drop: `{x, w}` released by the bouncer `x`.) -/
theorem drop_rearm (hI : I.SymmTwin) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b)
    {t τ : ℕ} (hd : IsDrop L mv t) (htτ : t < τ) (hτL : τ < L)
    (hot : o τ = some (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t),
      conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t) (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t))))
    (hfirst : ∀ t', t < t' → t' < τ →
      o t' ≠ some (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t),
        conf (t - gap (Bnc L mv) t - gap (Bnc L mv) t)
          (mv (t - gap (Bnc L mv) t - gap (Bnc L mv) t)))) :
    t + 2 ≤ τ ∧ mv (τ - 1) = mv τ := by
  obtain ⟨hb, -, hne, htw⟩ := drop_hole hI h hret hseq hown mv hmv hinj hd
  set s := t - gap (Bnc L mv) t - gap (Bnc L mv) t with hsdef
  have hτ : mv τ = mv s := by
    obtain ⟨s₁, hs₁⟩ := hmv τ hτL
    rw [hot] at hs₁
    exact (Prod.mk.inj (Option.some.inj hs₁)).1.symm
  have := rearm_bounce hI h hret hseq hown mv hmv htw (hown s (by omega) (mv s)) hne
    (by rw [hb]; exact hne) htτ hτL hot hfirst
  exact ⟨this.1, this.2.trans hτ.symm⟩

end Rearm

/-! ### Hypothesis-free zero-player bounds -/

section Closed

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The continuation-window bound `M = (k + 1) k²`. -/
def zpM (k : ℕ) : ℕ := (k + 1) * k ^ 2

/-- **The window hypothesis `hep` holds in every injective run** with `M = zpM k`. -/
theorem hep_of_inj (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    ∀ p q, p ≤ q → q ≤ L →
      (∀ t, p ≤ t → t + 1 < q → ∀ i s, o (t + 1) = some (i, s) →
        I.twin s = some (conf t (mv t))) → q - p ≤ zpM k :=
  fun _ _ hpq hqL hc => cont_window hI hS h hown mv hmv hnf hinj hpq hqL hc

open Classical in
/-- **Injective zero-player runs, any digraphs:** `L ≤ ((W + 2)(2k + 2) M + 1) M` with
`M = (k + 1) k²` and `W` the number of drops (one-way stops, `drop_oneway`). -/
theorem zp_length_inj (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    L ≤ ((((Finset.range (L - 1)).filter (IsDrop L mv)).card + 2) * ((2 * k + 2) * zpM k) + 1) *
      zpM k :=
  (zp_length_drop hI hS h hret hseq hown mv hmv hnf _
    (hep_of_inj hI hS h hown mv hmv hnf hinj) hinj).2

/-- The polynomial bound of the SCC-symmetric case. -/
def sccP (k m : ℕ) : ℕ := ((m + 3) * ((2 * k + 2) * zpM k) + 1) * zpM k

/-- **SCC-symmetric digraphs, injective zero-player runs, hypothesis-free:**
`L ≤ ((m + 3)(2k + 2)(k + 1)k² + 1)(k + 1)k²`. -/
theorem scc_zp_length' (hsc : SccSym I) (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) : L ≤ sccP k m :=
  scc_zp_length hsc hI hS h hret hseq hown mv hmv hnf _
    (hep_of_inj hI hS h hown mv hmv hnf hinj) hinj

/-- **Symmetric digraphs, injective zero-player runs, hypothesis-free.** -/
theorem sym_zp_length' (hsym : ∀ s s', I.edge s s' → I.edge s' s) (hI : I.SymmTwin)
    (hS : EarSingleLock I) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    L ≤ (2 * ((2 * k + 2) * zpM k) + 1) * zpM k :=
  sym_zp_length hsym hI hS h hret hseq hown mv hmv hnf _
    (hep_of_inj hI hS h hown mv hmv hnf hinj) hinj

/-- **SCC-symmetric digraphs: every configuration of a zero-player run is reached early,**
at a time `≤ sccP k m` — no window hypothesis. -/
theorem scc_zp_reach' (hsc : SccSym I) (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L) (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) :
    ∀ j, j ≤ L → ∃ j', j' ≤ sccP k m ∧ conf j = conf j' :=
  reach_of_inj_bound h hseq mv hmv _ fun L' hL' hinj =>
    scc_zp_length' (L := L') hsc hI hS (isRun_mono h hL') (retProp_mono hret hL')
      (fun t ht => hseq t (by omega)) (fun t ht => hown t (by omega)) mv
      (fun t ht => hmv t (by omega)) (fun t ht => hnf t (by omega)) hinj

/-- **Symmetric digraphs: every configuration of a zero-player run is reached early** — no window
hypothesis. -/
theorem sym_zp_reach' (hsym : ∀ s s', I.edge s s' → I.edge s' s) (hI : I.SymmTwin)
    (hS : EarSingleLock I) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) :
    ∀ j, j ≤ L → ∃ j', j' ≤ (2 * ((2 * k + 2) * zpM k) + 1) * zpM k ∧ conf j = conf j' :=
  reach_of_inj_bound h hseq mv hmv _ fun L' hL' hinj =>
    sym_zp_length' (L := L') hsym hI hS (isRun_mono h hL') (retProp_mono hret hL')
      (fun t ht => hseq t (by omega)) (fun t ht => hown t (by omega)) mv
      (fun t ht => hmv t (by omega)) (fun t ht => hnf t (by omega)) hinj

/-- A prefix of a run of moves reaches its end configuration with that many moves. -/
lemma reach_prefix (h : IsRun I conf o L) (mv : ℕ → Fin k)
    (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s)) {j : ℕ} (hj : j ≤ L) :
    Reach I (conf 0) (conf j) j :=
  ⟨conf, o, j, isRun_mono h hj, rfl, rfl, nMoves_all fun t ht => by
    obtain ⟨s, hs⟩ := hmv t (by omega); rw [hs]; simp⟩

/-- **End-to-end (SCC-symmetric, zero-player).**  Along a zero-player trajectory (every step a
move, every step `SeqAt`, the return property, single locks, owners, no free states) of an
instance whose token digraphs are SCC-symmetric (symmetric or acyclic inside strongly connected
parts), every configuration `conf j` is reachable from `conf 0` with at most
`sccP k m = ((m + 3)(2k + 2)(k + 1)k² + 1)(k + 1)k²` moves; hence every cheapest run between
them is at most that long.  (With `det_exact`, the cheapest distance *equals* the first
occurrence index, which is therefore polynomial.) -/
theorem scc_zp_dist (hsc : SccSym I) (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L) (hret : RetProp I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ sccP k m ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ sccP k m := by
  have hex : ∃ N, N ≤ sccP k m ∧ Reach I (conf 0) (conf j) N := by
    by_cases hjP : j ≤ sccP k m
    · exact ⟨j, hjP, reach_prefix h mv hmv hj⟩
    · obtain ⟨j', hj', e⟩ := scc_zp_reach' hsc hI hS h hret hseq hown mv hmv hnf j hj
      exact ⟨j', hj', by rw [e]; exact reach_prefix h mv hmv (by omega)⟩
  refine ⟨hex, ?_⟩
  intro conf' o' L' hs h0 hL
  obtain ⟨N, hN, hr⟩ := hex
  exact (hs.2 N (by rw [h0, hL]; exact hr)).trans hN

end Closed

end ZeroPlayer
end MX
