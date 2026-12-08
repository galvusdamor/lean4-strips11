import StripsOneOne.MXInterleaveProbe

/-!
# Cut vertices in walk-deletion-free runs (interleaving–deletion probe, HANDOFF.md §47)

Setting: a token set `A` touches the rest of the token graph only through one token `X ∉ A`
(`CvCut I A X`: every twin pair from an `A`-state to a state outside `A` ends at a state of `X`).
For a bowtie (two cycles sharing `X`), `A` is the path `C₂ - X`.  `X` *points into* `A` at time
`t` (`PtsInto`) if its state at `t` is twinned with a state of an `A`-token.

* **`cv_engage_fwd`** (forward engagement).  Let `X` return, with a move in between, to a state
  twinned into `A` within `[t₁, t₂]`, and let `X` not point into `A` at some `p ≤ t₁`.  Then at every
  `q ≥ t₂` some `A`-token sits on the twin of a state that `X` entered in `[p, q)`.
  (Split run: `A` first.)
* **`cv_engage_bwd`** (backward engagement, the time mirror).  If `X` does not point into `A` at
  some `q ≥ t₂`, then at every `p ≤ t₁` some `A`-token sits on the twin of a state that `X` enters in
  `[p, q)`.  (Split run: the complement of `A` first.)
* **`cv_lock_in`** (two free entries lock `X` in).  If `X` enters the same `A`-twinned state at
  `t₁ < t₂` and at time `t₁` no `A`-token points at `X`, then `X` points into `A` at every time after
  `t₂`: it never leaves the `A`-twinned states again.
* **`cv_free_entries`** (general cut vertex).  Call an entry of `X` into an `A`-twinned state
  *free* if no `A`-token points at `X` at that time.  There is a time `τ` such that at most `|S| + 1`
  free entries happen up to `τ` and `X` points into `A` at every time after `τ`.  So all but
  `|S| + 1` crossings of `X` into `A`'s states are *engaged*: some `A`-token points at `X`.
* **`cv_partner_bound`** (one partner).  If every twin pair across the cut joins `X` and one token
  `x ∈ A` (the block of `X` on the `A` side is a multiple edge `X = x`, e.g. a bowtie one of whose
  cycles has length 2), then `X` enters its `A`-twinned states at most
  `r r' + 2 r + r (r r' + 1)` times (`r`, `r'` the numbers of bridge states of `X` and `x`).
  Proof: entries that end in the closed pair `{X, x}` are counted by `ll_card`; entries while `x`
  does not point at `X` are free, at most two per state before `X` is locked in (`cv_lock_in`);
  after lock-in every return of `X` needs an entry of `x` that ends in the closed pair.

**Paper (report of 2026-11-03, cut vertices).**  For a general cut vertex the free entries are
handled by `cv_lock_in`, entries closing a pair `{X, x}` by `ll_card`; what remains are *relay
entries*: `X` enters a state twinned with `x₁` while `x₁` does not point at `X` but another
neighbour `x_b` on the same side does.  The crossing bound of the bowtie is equivalent to a
polynomial bound on relay entries.
-/

namespace MX

variable {k m : ℕ}

/-- `X` is the only contact of `A` with the rest: every twin pair from an `A`-state to a state
outside `A` ends at a state of `X`. -/
def CvCut (I : Inst k m) (A : Finset (Fin k)) (X : Fin k) : Prop :=
  X ∉ A ∧ ∀ s s', I.twin s = some s' → I.owner s ∈ A → I.owner s' ∉ A → I.owner s' = X

/-- Token `z` points into `A` at time `t`: its state is twinned with a state of an `A`-token. -/
def PtsInto (I : Inst k m) (conf : ℕ → Conf k m) (A : Finset (Fin k)) (z : Fin k) (t : ℕ) :
    Prop :=
  ∃ s', I.twin (conf t z) = some s' ∧ I.owner s' ∈ A

section Engage

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Forward engagement.**  Let `X` be on the same state at `t₁ ≤ t₂`, with a move in between,
and let that state be twinned into `A`.  If `X` does not point into `A` at some `p ≤ t₁`, then for
every `q ≥ t₂` some move of `X` in `[p, q)` enters a state whose twin is held by an `A`-token at
time `q`. -/
theorem cv_engage_fwd (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {A : Finset (Fin k)} {X : Fin k} (hcut : CvCut I A X)
    {p t₁ t₂ q : ℕ} (hp1 : p ≤ t₁) (h12 : t₁ ≤ t₂) (h2q : t₂ ≤ q) (hqL : q ≤ L)
    (hpX : ¬ PtsInto I conf A X p) (hsame : conf t₂ X = conf t₁ X) (hmv : MovesIn o X t₁ t₂)
    (hin : PtsInto I conf A X t₁) :
    ∃ t, p ≤ t ∧ t < q ∧ ∃ s, o t = some (X, s) ∧ ∃ j ∈ A, I.twin s = some (conf q j) := by
  by_contra hno
  have hpq : p ≤ q := by omega
  obtain ⟨hrun, -, -⟩ := split_run h A hpq hqL
    (fun t h1 h2 i s hot hi j hj htw => by
      have hmv' := h t (by omega)
      rw [hot] at hmv'
      have hs : I.owner s = i := hmv'.1.2.1
      have hj' := hown p (by omega) j
      have e := hcut.2 s (conf p j) htw (by rw [hs]; exact hi) (by rw [hj']; exact hj)
      rw [hj'] at e
      subst e
      exact hpX ⟨s, hI _ _ htw, by rw [hs]; exact hi⟩)
    (fun t h1 h2 i s hot hi j hj htw => by
      have hmv' := h t (by omega)
      rw [hot] at hmv'
      have hs : I.owner s = i := hmv'.1.2.1
      have hj' := hown q hqL j
      have e := hcut.2 (conf q j) s (hI _ _ htw) (by rw [hj']; exact hj) (by rw [hs]; exact hi)
      rw [hs] at e
      subst e
      exact hno ⟨t, h1, h2, s, hot, j, hj, htw⟩)
  have hdf := hw _ _ _ hrun (split_walkEq A hpq hqL conf o)
  refine split_not_delFree_B A hpq hrun hqL hcut.1 hp1 h12 h2q hsame hmv ?_ hdf
  intro t ht1 ht2 i s hot hi _ htw
  obtain ⟨s', hs', hs'A⟩ := hin
  have hmv' := h t (by omega)
  rw [hot] at hmv'
  have e : s = s' := by
    have := hI _ _ htw; rw [hs'] at this; exact (Option.some_inj.1 this).symm
  subst e
  exact hi (by rw [← hmv'.1.2.1]; exact hs'A)

/-- **Backward engagement** (the time mirror of `cv_engage_fwd`).  Let `X` be on the same state at
`t₁ ≤ t₂`, with a move in between, and let that state be twinned into `A`.  If `X` does not point
into `A` at some `q ≥ t₂`, then for every `p ≤ t₁` some move of `X` in `[p, q)` enters a state
whose twin is held by an `A`-token at time `p`. -/
theorem cv_engage_bwd (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {A : Finset (Fin k)} {X : Fin k} (hcut : CvCut I A X)
    {p t₁ t₂ q : ℕ} (hp1 : p ≤ t₁) (h12 : t₁ ≤ t₂) (h2q : t₂ ≤ q) (hqL : q ≤ L)
    (hqX : ¬ PtsInto I conf A X q) (hsame : conf t₂ X = conf t₁ X) (hmv : MovesIn o X t₁ t₂)
    (hin : PtsInto I conf A X t₁) :
    ∃ t, p ≤ t ∧ t < q ∧ ∃ s, o t = some (X, s) ∧ ∃ j ∈ A, I.twin s = some (conf p j) := by
  classical
  by_contra hno
  have hpq : p ≤ q := by omega
  have hXc : X ∈ Aᶜ := Finset.mem_compl.2 hcut.1
  obtain ⟨hrun, -, -⟩ := split_run h Aᶜ hpq hqL
    (fun t h1 h2 i s hot hi j hj htw => by
      rw [Finset.mem_compl] at hi
      rw [Finset.mem_compl, not_not] at hj
      have hmv' := h t (by omega)
      rw [hot] at hmv'
      have hs : I.owner s = i := hmv'.1.2.1
      have hj' := hown p (by omega) j
      have e := hcut.2 (conf p j) s (hI _ _ htw) (by rw [hj']; exact hj) (by rw [hs]; exact hi)
      rw [hs] at e
      subst e
      exact hno ⟨t, h1, h2, s, hot, j, hj, htw⟩)
    (fun t h1 h2 i s hot hi j hj htw => by
      rw [Finset.mem_compl, not_not] at hi
      rw [Finset.mem_compl] at hj
      have hmv' := h t (by omega)
      rw [hot] at hmv'
      have hs : I.owner s = i := hmv'.1.2.1
      have hj' := hown q hqL j
      have e := hcut.2 s (conf q j) htw (by rw [hs]; exact hi) (by rw [hj']; exact hj)
      rw [hj'] at e
      subst e
      exact hqX ⟨s, hI _ _ htw, by rw [hs]; exact hi⟩)
  have hdf := hw _ _ _ hrun (split_walkEq Aᶜ hpq hqL conf o)
  refine split_not_delFree_A Aᶜ hrun hqL hXc hp1 h12 h2q hsame hmv ?_ hdf
  intro t ht1 ht2 i s hot hi _ htw
  rw [Finset.mem_compl] at hi
  obtain ⟨s', hs', hs'A⟩ := hin
  have hmv' := h t (by omega)
  rw [hot] at hmv'
  have e : s = s' := by
    have := hI _ _ htw; rw [hs'] at this; exact (Option.some_inj.1 this).symm
  subst e
  exact hi (by rw [← hmv'.1.2.1]; exact hs'A)

/-- **Two free entries lock `X` in.**  If `X` enters the same `A`-twinned state `s` at `t₁ < t₂`,
and at time `t₁` no `A`-token sits on a state twinned with a state of `X`, then `X` points into `A`
at every time `q > t₂` (up to `L`). -/
theorem cv_lock_in (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {A : Finset (Fin k)} {X : Fin k} (hcut : CvCut I A X)
    {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (h2L : t₂ < L) {s s' : Fin m}
    (ho₁ : o t₁ = some (X, s)) (ho₂ : o t₂ = some (X, s)) (hss : I.twin s = some s')
    (hs'A : I.owner s' ∈ A)
    (hfree : ∀ j ∈ A, ∀ x, I.twin (conf t₁ j) = some x → I.owner x ≠ X)
    {q : ℕ} (hq : t₂ < q) (hqL : q ≤ L) : PtsInto I conf A X q := by
  by_contra hqX
  have hm₁ := h t₁ (by omega)
  rw [ho₁] at hm₁
  have hm₂ := h t₂ h2L
  rw [ho₂] at hm₂
  have hc₁ : conf (t₁ + 1) X = s := by rw [hm₁.2, Function.update_self]
  have hc₂ : conf (t₂ + 1) X = s := by rw [hm₂.2, Function.update_self]
  obtain ⟨t, -, ht2, x, hot, j, hj, htw⟩ :=
    cv_engage_bwd hI h hw hown hcut (p := t₁) (t₁ := t₁ + 1) (t₂ := t₂ + 1) (q := q)
      (by omega) (by omega) (by omega) hqL hqX (by rw [hc₁, hc₂])
      ⟨t₂, by omega, by omega, s, ho₂⟩ ⟨s', by rw [hc₁]; exact hss, hs'A⟩
  have hm := h t (by omega)
  rw [hot] at hm
  exact hfree j hj x (hI _ _ htw) hm.1.2.1

/-! ### One partner: the block of `X` on the `A` side is a multiple edge -/

/-- **One partner.**  If every twin pair from `X` into `A` joins `X` and one token `x ∈ A`, then in
a walk-deletion-free run `X` enters its states twinned with `x` at most `r r' + (r + 1) + r (r r' + 1)`
times, where `r`, `r'` are the numbers of bridge states of `X` and `x`. -/
theorem cv_partner_bound (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {A : Finset (Fin k)} {X x : Fin k} (hcut : CvCut I A X) (hx : x ∈ A)
    (hpart : ∀ s s', I.twin s = some s' → I.owner s = X → I.owner s' ∈ A → I.owner s' = x) :
    (entIn o X (bstates I X x) 0 L).card ≤
      (bstates I X x).card * (bstates I x X).card + ((bstates I X x).card + 1) +
        (bstates I X x).card * ((bstates I X x).card * (bstates I x X).card + 1) := by
  classical
  have hdf := hw.delFree h
  have hret := hdf.retProp
  have hXx : X ≠ x := fun e => hcut.1 (e ▸ hx)
  set S := bstates I X x with hSdef
  set T := bstates I x X with hTdef
  set E := entIn o X S 0 L with hEdef
  -- entries ending in the closed pair `{X, x}`
  set LL := (Finset.range L).filter (fun t =>
    ((∃ s, o t = some (X, s)) ∨ (∃ s, o t = some (x, s))) ∧
      conf (t + 1) X ∈ S ∧ conf (t + 1) x ∈ T) with hLLdef
  have hLL : LL.card ≤ S.card * T.card := by
    apply ll_card hI hdf LL
    intro t ht
    rw [hLLdef, Finset.mem_filter, Finset.mem_range] at ht
    exact ⟨ht.1, ht.2⟩
  -- landing facts
  have land : ∀ t ∈ E, t < L ∧ ∃ s ∈ S, o t = some (X, s) ∧ conf (t + 1) X = s ∧
      conf (t + 1) x = conf t x := by
    intro t ht
    rw [hEdef, mem_entIn] at ht
    obtain ⟨⟨-, htL⟩, s, hs, hot⟩ := ht
    have hmv := h t htL
    rw [hot] at hmv
    exact ⟨htL, s, hs, hot, by rw [hmv.2, Function.update_self],
      by rw [hmv.2, Function.update_of_ne (Ne.symm hXx)]⟩
  -- an entry while `x` does not point at `X` is free: no `A`-token points at `X`
  have hfreeAt : ∀ t ∈ E, conf (t + 1) x ∉ T →
      ∀ j ∈ A, ∀ y, I.twin (conf t j) = some y → I.owner y ≠ X := by
    intro t ht hT j hj y hy hyX
    obtain ⟨htL, -, -, -, -, hxx⟩ := land t ht
    have hoj := hown t (by omega) j
    have e := hpart y (conf t j) (hI _ _ hy) hyX (by rw [hoj]; exact hj)
    rw [hoj] at e
    subst e
    exact hT (by rw [hxx]; exact mem_bstates.2 ⟨hoj, y, hy, hyX⟩)
  -- pointing into `A` means sitting on a state of `S`
  have hptsS : ∀ q, q ≤ L → PtsInto I conf A X q → conf q X ∈ S := by
    intro q hq ⟨z, hz, hzA⟩
    have hoX := hown q hq X
    have e := hpart (conf q X) z hz hoX hzA
    exact mem_bstates.2 ⟨hoX, z, hz, e⟩
  set Ea := E.filter (fun t => conf (t + 1) x ∈ T) with hEa
  set Eb := E.filter (fun t => conf (t + 1) x ∉ T) with hEb
  have hEaLL : Ea ⊆ LL := by
    intro t ht
    rw [hEa, Finset.mem_filter] at ht
    obtain ⟨htL, s, hs, hot, hcX, -⟩ := land t ht.1
    rw [hLLdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨htL, Or.inl ⟨s, hot⟩, by rw [hcX]; exact hs, ht.2⟩
  have hEaCard : Ea.card ≤ S.card * T.card := (Finset.card_le_card hEaLL).trans hLL
  -- a set of entries with pairwise different steps has at most `|S|` elements
  have hinj : ∀ F ⊆ E, (∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ < t₂ → o t₁ ≠ o t₂) → F.card ≤ S.card := by
    intro F hF hne
    have hle : F.card ≤ (S.image (fun s => (some (X, s) : Option (Fin k × Fin m)))).card := by
      apply Finset.card_le_card_of_injOn (fun t => o t)
      · intro t ht
        obtain ⟨-, s, hs, hot, -⟩ := land t (hF (Finset.mem_coe.1 ht))
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, hs, hot.symm⟩)
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe] at ht₁ ht₂
        rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
        · exact (hne t₁ ht₁ t₂ ht₂ hlt heq).elim
        · exact heq'
        · exact (hne t₂ ht₂ t₁ ht₁ hgt heq.symm).elim
    exact hle.trans Finset.card_image_le
  have hEsub : E ⊆ Ea ∪ Eb := by
    intro t ht
    rw [Finset.mem_union, hEa, hEb, Finset.mem_filter, Finset.mem_filter]
    by_cases hT : conf (t + 1) x ∈ T
    · exact Or.inl ⟨ht, hT⟩
    · exact Or.inr ⟨ht, hT⟩
  set P := Eb.filter (fun t => ∃ t' ∈ Eb, t' < t ∧ o t' = o t) with hPdef
  rcases P.eq_empty_or_nonempty with hP | hP
  · -- no free state is entered twice
    have hEbCard : Eb.card ≤ S.card := by
      apply hinj Eb (Finset.filter_subset _ _)
      intro t₁ ht₁ t₂ ht₂ hlt heq
      have : t₂ ∈ P := by
        rw [hPdef, Finset.mem_filter]; exact ⟨ht₂, t₁, ht₁, hlt, heq⟩
      rw [hP] at this
      exact Finset.notMem_empty _ this
    have := (Finset.card_le_card hEsub).trans (Finset.card_union_le _ _)
    omega
  · -- the first repeated free entry locks `X` in
    set τ := P.min' hP with hτdef
    have hτP : τ ∈ P := P.min'_mem hP
    have hτmin : ∀ t ∈ P, τ ≤ t := fun t ht => P.min'_le t ht
    rw [hPdef, Finset.mem_filter] at hτP
    obtain ⟨hτEb, t', ht'Eb, ht'τ, ho'⟩ := hτP
    have hτE : τ ∈ E := (Finset.mem_filter.1 hτEb).1
    have ht'E : t' ∈ E := (Finset.mem_filter.1 ht'Eb).1
    obtain ⟨hτL, s, hs, hoτ, -, -⟩ := land τ hτE
    have lockin : ∀ q, τ < q → q ≤ L → PtsInto I conf A X q := by
      obtain ⟨-, s', hs', ho''⟩ := mem_bstates.1 hs
      exact fun q hq hqL => cv_lock_in hI h hw hown hcut ht'τ hτL (s := s) (s' := s')
        (by rw [ho']; exact hoτ) hoτ hs' (by rw [ho'']; exact hx)
        (hfreeAt t' ht'E (Finset.mem_filter.1 ht'Eb).2) hq hqL
    -- before `τ`: pairwise different steps
    set Eb₀ := Eb.filter (· < τ) with hEb₀
    have hEb₀Card : Eb₀.card ≤ S.card := by
      apply hinj Eb₀ (fun t ht => (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1)
      intro t₁ ht₁ t₂ ht₂ hlt heq
      rw [hEb₀, Finset.mem_filter] at ht₁ ht₂
      have : t₂ ∈ P := by
        rw [hPdef, Finset.mem_filter]; exact ⟨ht₂.1, t₁, ht₁.1, hlt, heq⟩
      have := hτmin t₂ this
      omega
    -- after `τ`: every return of `X` needs an entry of `x` ending in the closed pair
    set E₁ := E.filter (τ < ·) with hE₁
    have hE₁s : ∀ s ∈ S, (E₁.filter (fun t => o t = some (X, s))).card ≤ LL.card + 1 := by
      intro s hs
      apply card_le_of_between
      intro a ha a' ha' hlt
      rw [Finset.mem_filter, hE₁, Finset.mem_filter] at ha ha'
      obtain ⟨⟨haE, hτa⟩, hoa⟩ := ha
      obtain ⟨⟨ha'E, -⟩, hoa'⟩ := ha'
      obtain ⟨haL, -, -, -, hca, -⟩ := land a haE
      obtain ⟨ha'L, -, -, -, -, -⟩ := land a' ha'E
      have hma := h a haL
      rw [hoa] at hma
      have hma' := h a' ha'L
      rw [hoa'] at hma'
      have hc₁ : conf (a + 1) X = s := by rw [hma.2, Function.update_self]
      have hc₂ : conf (a' + 1) X = s := by rw [hma'.2, Function.update_self]
      obtain ⟨t, h1, h2, i, y, hot, hiX, htw⟩ :=
        hret X (a + 1) (a' + 1) (by omega) (by rw [hc₁, hc₂]) a' (by omega) (by omega) s hoa'
      rw [hc₁] at htw
      have hmt := h t (by omega)
      rw [hot] at hmt
      have hyo : I.owner y = i := hmt.1.2.1
      obtain ⟨hsX, s', hs', hs'x⟩ := mem_bstates.1 hs
      have hy : y = s' := by
        have := hI _ _ htw; rw [hs'] at this; exact (Option.some_inj.1 this).symm
      have hix : i = x := by rw [← hyo, hy, hs'x]
      have htne : t ≠ a' := by
        rintro rfl; rw [hoa'] at hot
        exact hiX (Prod.ext_iff.1 (Option.some_inj.1 hot)).1.symm
      refine ⟨t, ?_, by omega, by omega⟩
      rw [hLLdef, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, Or.inr ⟨y, by rw [← hix]; exact hot⟩, ?_, ?_⟩
      · exact hptsS (t + 1) (by omega) (lockin (t + 1) (by omega) (by omega))
      · rw [hmt.2, hix, Function.update_self]
        exact mem_bstates.2 ⟨hyo.trans hix, s, htw, hsX⟩
    have hE₁Card : E₁.card ≤ S.card * (LL.card + 1) := by
      have hsub : E₁ ⊆ S.biUnion (fun s => E₁.filter (fun t => o t = some (X, s))) := by
        intro t ht
        obtain ⟨-, s, hs, hot, -⟩ := land t (Finset.mem_filter.1 ht).1
        exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨ht, hot⟩⟩
      calc E₁.card ≤ (S.biUnion (fun s => E₁.filter (fun t => o t = some (X, s)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ s ∈ S, (E₁.filter (fun t => o t = some (X, s))).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S, (LL.card + 1) := Finset.sum_le_sum hE₁s
        _ = S.card * (LL.card + 1) := Finset.sum_const_nat (fun _ _ => rfl)
    have hsub : E ⊆ Ea ∪ Eb₀ ∪ {τ} ∪ E₁ := by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_singleton]
      by_cases hT : conf (t + 1) x ∈ T
      · left; left; left; rw [hEa, Finset.mem_filter]; exact ⟨ht, hT⟩
      · rcases lt_trichotomy t τ with hlt | heq | hgt
        · left; left; right
          rw [hEb₀, Finset.mem_filter, hEb, Finset.mem_filter]; exact ⟨⟨ht, hT⟩, hlt⟩
        · left; right; exact heq
        · right; rw [hE₁, Finset.mem_filter]; exact ⟨ht, hgt⟩
    have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    rw [Finset.card_singleton] at hc
    have h2 : S.card * (LL.card + 1) ≤ S.card * (S.card * T.card + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-! ### Free entries: the general cut vertex -/

/-- The states of `X` twinned into `A`. -/
def cvStates (I : Inst k m) (A : Finset (Fin k)) (X : Fin k) : Finset (Fin m) :=
  Finset.univ.filter (fun s => I.owner s = X ∧ ∃ s', I.twin s = some s' ∧ I.owner s' ∈ A)

lemma mem_cvStates {I : Inst k m} {A : Finset (Fin k)} {X : Fin k} {s : Fin m} :
    s ∈ cvStates I A X ↔ I.owner s = X ∧ ∃ s', I.twin s = some s' ∧ I.owner s' ∈ A := by
  simp [cvStates]

/-- **Free entries of a cut vertex.**  Call an entry of `X` into a state twinned into `A` *free* if
at that time no `A`-token sits on a state twinned with a state of `X`.  There is a time `τ ≤ L`
such that at most `|S| + 1` free entries happen up to `τ` (`S` = the states of `X` twinned into
`A`), and `X` points into `A` at every time after `τ`.  So `X` crosses into `A`'s states at most
`|S| + 1` times by free entries; all other crossings are *engaged* (an `A`-token points at `X`). -/
theorem cv_free_entries (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {A : Finset (Fin k)} {X : Fin k} (hcut : CvCut I A X) :
    ∃ τ, τ ≤ L ∧
      ((entIn o X (cvStates I A X) 0 L).filter (fun t => t ≤ τ ∧
        ∀ j ∈ A, ∀ y, I.twin (conf t j) = some y → I.owner y ≠ X)).card ≤
          (cvStates I A X).card + 1 ∧
      ∀ q, τ < q → q ≤ L → PtsInto I conf A X q := by
  classical
  set S := cvStates I A X with hSdef
  set F := (entIn o X S 0 L).filter
    (fun t => ∀ j ∈ A, ∀ y, I.twin (conf t j) = some y → I.owner y ≠ X) with hFdef
  have land : ∀ t ∈ F, t < L ∧ ∃ s ∈ S, o t = some (X, s) := by
    intro t ht
    rw [hFdef, Finset.mem_filter, mem_entIn] at ht
    exact ⟨ht.1.1.2, ht.1.2⟩
  have hinj : ∀ G ⊆ F, (∀ t₁ ∈ G, ∀ t₂ ∈ G, t₁ < t₂ → o t₁ ≠ o t₂) → G.card ≤ S.card := by
    intro G hG hne
    have hle : G.card ≤ (S.image (fun s => (some (X, s) : Option (Fin k × Fin m)))).card := by
      apply Finset.card_le_card_of_injOn (fun t => o t)
      · intro t ht
        obtain ⟨-, s, hs, hot⟩ := land t (hG (Finset.mem_coe.1 ht))
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, hs, hot.symm⟩)
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe] at ht₁ ht₂
        rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
        · exact (hne t₁ ht₁ t₂ ht₂ hlt heq).elim
        · exact heq'
        · exact (hne t₂ ht₂ t₁ ht₁ hgt heq.symm).elim
    exact hle.trans Finset.card_image_le
  set P := F.filter (fun t => ∃ t' ∈ F, t' < t ∧ o t' = o t) with hPdef
  rcases P.eq_empty_or_nonempty with hP | hP
  · refine ⟨L, le_refl L, ?_, fun q hq hqL => absurd hqL (by omega)⟩
    have hsub : (entIn o X S 0 L).filter (fun t => t ≤ L ∧
        ∀ j ∈ A, ∀ y, I.twin (conf t j) = some y → I.owner y ≠ X) ⊆ F := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [hFdef, Finset.mem_filter]; exact ⟨ht.1, ht.2.2⟩
    have : F.card ≤ S.card := by
      apply hinj F (subset_refl _)
      intro t₁ ht₁ t₂ ht₂ hlt heq
      have : t₂ ∈ P := by
        rw [hPdef, Finset.mem_filter]; exact ⟨ht₂, t₁, ht₁, hlt, heq⟩
      rw [hP] at this
      exact Finset.notMem_empty _ this
    have := (Finset.card_le_card hsub).trans this
    omega
  · set τ := P.min' hP with hτdef
    have hτP : τ ∈ P := P.min'_mem hP
    have hτmin : ∀ t ∈ P, τ ≤ t := fun t ht => P.min'_le t ht
    rw [hPdef, Finset.mem_filter] at hτP
    obtain ⟨hτF, t', ht'F, ht'τ, ho'⟩ := hτP
    obtain ⟨hτL, s, hs, hoτ⟩ := land τ hτF
    obtain ⟨-, s', hs', hs'A⟩ := mem_cvStates.1 hs
    have ht'free := (Finset.mem_filter.1 ht'F).2
    refine ⟨τ, by omega, ?_, fun q hq hqL => cv_lock_in hI h hw hown hcut ht'τ hτL
      (s := s) (s' := s') (by rw [ho']; exact hoτ) hoτ hs' hs'A ht'free hq hqL⟩
    set F₀ := F.filter (· < τ) with hF₀
    have hF₀card : F₀.card ≤ S.card := by
      apply hinj F₀ (Finset.filter_subset _ _)
      intro t₁ ht₁ t₂ ht₂ hlt heq
      rw [hF₀, Finset.mem_filter] at ht₁ ht₂
      have : t₂ ∈ P := by
        rw [hPdef, Finset.mem_filter]; exact ⟨ht₂.1, t₁, ht₁.1, hlt, heq⟩
      have := hτmin t₂ this
      omega
    have hsub : (entIn o X S 0 L).filter (fun t => t ≤ τ ∧
        ∀ j ∈ A, ∀ y, I.twin (conf t j) = some y → I.owner y ≠ X) ⊆ F₀ ∪ {τ} := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_union, Finset.mem_singleton]
      rcases Nat.lt_or_ge t τ with hlt | hge
      · left; rw [hF₀, Finset.mem_filter, hFdef, Finset.mem_filter]
        exact ⟨⟨ht.1, ht.2.2⟩, hlt⟩
      · right; omega
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at this
    omega

end Engage

end MX
