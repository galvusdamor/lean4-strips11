import StripsOneOne.MXChoice

/-!
# Vacancy chains: a partition of every cheapest MX run (HANDOFF.md §34)

A move `o t = some (u, b)` is a *departure* of `u` from `a := conf t u`.  It is a *non-last
departure* (`NonLast`) if `u` enters `a` again later, and a *last departure* otherwise.

**Cause** (`cause_exists_unique`, `cause_eq`).  In a cheapest run, let `t` be a non-last departure
of `u` from `a`, and `t'` the next return of `u` to `a`.  Then `a` has a twin `a'`, its owner `w` is
not `u`, and `w` enters `a'` exactly once in `(t, t')`.  This entry is `cause t`, the first move after
`t` into the twin of `a`.
* Existence (`cause_of_ret`): the excursion `[t, t']` of `u` is a window that ends on its starting
  state.  In a cheapest run it is blocked (`blocked_of_shortest`), so another token enters the twin
  of `a` inside it.  In particular `a` is twinned: an excursion from an untwinned state, or one
  during which nobody enters the twin, could be deleted.  No case split on how `u` came to `a` is
  needed.
* Uniqueness: two entries of `w` into `a'` enclose an entry of `u` into `a` (`twin_between`), which
  would be an earlier return.

**Injectivity** (`cause_inj`).  The entry `c` into `a'` determines `a` (the twin of `a'`) and `u` (the
owner of `a`).  If two departures `t₁ < t₂` of `u` from `a` had the same cause, `u` would return to
`a` in between, so `cause t₁` comes before `t₂ < cause t₂`.  This uses that a cheapest run has no
self-loops (`ne_of_move`): a departure really leaves its state.

**Last departures** (`last_dep_card`).  Two last departures from the same state are equal, since the
owner of the state is the mover.  So there are at most `m` of them.

**Partition** (`vacancy_partition`).  Iterating `cause` from a move ends in a last departure
`chEnd t`, because `cause` strictly increases and stays below `L`.  Each fibre of `chEnd` is a single
`cause`-chain (`chEnd_fibre`), by injectivity.  So the moves split into at most `m` disjoint chains,
and `nMoves o L ≤ m · Λ` if every chain has at most `Λ` moves (`nMoves_le_mul`).

**Interpretation.**  A chain is the trajectory of a *vacancy*.  The departure at `t` frees the lock
`{a, a'}`.  Its cause is the next move that takes this lock, and that move frees the lock of the
state it leaves.  So MX is pebble motion with typed pebbles in which each lock is usable by two
pebbles, and a cheapest run is short iff every vacancy chain is short.  A vacancy that circulates
around a cycle of slots is exactly what no window deletion can remove (HANDOFF §34).
-/

namespace MX

variable {k m : ℕ}

/-! ### Definitions -/

section Defs

variable (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)

/-- `t'` is a return for the move at `t`: at time `t' ∈ (t, L)` the mover re-enters the state it
left at `t`. -/
def IsRet (t t' : ℕ) : Prop :=
  t < t' ∧ t' < L ∧ ∃ u b, o t = some (u, b) ∧ o t' = some (u, conf t u)

/-- A *non-last departure*: a move whose mover later re-enters the state it left. -/
def NonLast (t : ℕ) : Prop := ∃ t', IsRet conf o L t t'

/-- `c` is a move at a time in `(t, L)` into the twin of the state left at `t`. -/
def IsCause (t c : ℕ) : Prop :=
  t < c ∧ c < L ∧ ∃ u b w s, o t = some (u, b) ∧ o c = some (w, s) ∧ I.twin (conf t u) = some s

open Classical in
/-- The *cause* of the departure at `t`: the first later move into the twin of the state it left
(`t` itself if there is none). -/
noncomputable def cause (t : ℕ) : ℕ :=
  if h : ∃ c, IsCause I conf o L t c then Nat.find h else t

/-- One link of a vacancy chain: `t` is a non-last departure and `c` is its cause. -/
def CauseStep (t c : ℕ) : Prop := NonLast conf o L t ∧ cause I conf o L t = c

open Classical in
/-- The end of the vacancy chain through `t`: follow `cause` as long as the current move is a
non-last departure. -/
noncomputable def chEnd (t : ℕ) : ℕ :=
  if _h : NonLast conf o L t ∧ t < cause I conf o L t ∧ cause I conf o L t < L then
    chEnd (cause I conf o L t) else t
termination_by L - t
decreasing_by omega

open Classical in
/-- The times of the moves of the run. -/
noncomputable def moveSet : Finset ℕ := (Finset.range L).filter (fun t => o t ≠ none)

open Classical in
/-- The times of the last departures of the run. -/
noncomputable def lastDepSet : Finset ℕ :=
  (Finset.range L).filter (fun t => o t ≠ none ∧ ¬ NonLast conf o L t)

end Defs

/-! ### Causes -/

section Lemmas

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma mem_moveSet {t : ℕ} : t ∈ moveSet o L ↔ t < L ∧ o t ≠ none := by
  classical
  unfold moveSet
  simp

lemma mem_lastDepSet {t : ℕ} :
    t ∈ lastDepSet conf o L ↔ t < L ∧ o t ≠ none ∧ ¬ NonLast conf o L t := by
  classical
  unfold lastDepSet
  simp

/-- **No self-loops**: in a cheapest run a move leaves its state. -/
theorem ne_of_move (h : IsShortest I conf o L) {t : ℕ} (ht : t < L) {u : Fin k} {b : Fin m}
    (hot : o t = some (u, b)) : b ≠ conf t u := by
  intro hb
  have hmv := h.1 t ht
  rw [hot] at hmv
  obtain ⟨t₁, _, i, s, hot₁, _, z, hz, hzi, h1, h2, _⟩ :=
    blocked_of_shortest h {u} (fun _ => t) (fun _ => t + 1)
      (fun z hz => by
        rw [Finset.mem_singleton] at hz; subst hz
        exact ⟨by omega, by rw [hmv.2, Function.update_self, hb]⟩)
      ht hot ⟨Finset.mem_singleton_self u, le_rfl, by omega⟩
  rw [Finset.mem_singleton] at hz
  subst hz
  have : t₁ = t := by omega
  subst this
  rw [hot] at hot₁
  exact hzi (Prod.ext_iff.1 (Option.some_inj.1 hot₁)).1

/-- The mover of a returning departure owns the state it leaves: the return is a valid move. -/
lemma owner_of_ret (h : IsRun I conf o L) {t t' : ℕ} {u : Fin k} (ht' : t' < L)
    (hret : o t' = some (u, conf t u)) : I.owner (conf t u) = u := by
  have hmv := h t' ht'
  rw [hret] at hmv
  exact hmv.1.2.1

lemma owner_of_nonLast (h : IsRun I conf o L) {t : ℕ} (hn : NonLast conf o L t) {u : Fin k}
    {b : Fin m} (hot : o t = some (u, b)) : I.owner (conf t u) = u := by
  obtain ⟨t', _, ht', u', b', hot', hret⟩ := hn
  rw [hot] at hot'
  have hu : u' = u := (Prod.ext_iff.1 (Option.some_inj.1 hot')).1.symm
  subst hu
  exact owner_of_ret h ht' hret

/-- **Existence of a cause.**  In a cheapest run, between a departure of `u` from `a` and any later
return of `u` to `a`, the owner `w ≠ u` of a twin `a'` of `a` enters `a'`. -/
theorem cause_of_ret (hI : I.SymmTwin) (h : IsShortest I conf o L) {t t' : ℕ} {u : Fin k}
    {b : Fin m} (hot : o t = some (u, b)) (htt' : t < t') (ht' : t' < L)
    (hret : o t' = some (u, conf t u)) :
    ∃ c, t < c ∧ c < t' ∧ ∃ a', I.twin (conf t u) = some a' ∧ I.owner a' ≠ u ∧
      o c = some (I.owner a', a') := by
  have hmv' := h.1 t' ht'
  rw [hret] at hmv'
  obtain ⟨c, hcL, i, s, hoc, _, z, hz, hzi, h1, h2, htw⟩ :=
    blocked_of_shortest h {u} (fun _ => t) (fun _ => t' + 1)
      (fun z hz => by
        rw [Finset.mem_singleton] at hz; subst hz
        exact ⟨by omega, by rw [hmv'.2, Function.update_self]⟩)
      (by omega) hot ⟨Finset.mem_singleton_self u, le_rfl, by omega⟩
  rw [Finset.mem_singleton] at hz
  subst hz
  have hmv := h.1 c hcL
  rw [hoc] at hmv
  have hown_s : I.owner s = i := hmv.1.2.1
  have hct : c ≠ t := by
    rintro rfl; rw [hot] at hoc; exact hzi (Prod.ext_iff.1 (Option.some_inj.1 hoc)).1
  have hct' : c ≠ t' := by
    rintro rfl; rw [hret] at hoc; exact hzi (Prod.ext_iff.1 (Option.some_inj.1 hoc)).1
  refine ⟨c, by omega, by omega, s, hI _ _ htw, by rw [hown_s]; exact Ne.symm hzi, ?_⟩
  rw [hown_s, hoc]

/-- **The cause exists and is unique.**  In a cheapest run, let `t` be a departure of `u` from
`a = conf t u` and `t'` the next return of `u` to `a`.  Then `a` has a twin `a'` whose owner is not
`u`, and this owner enters `a'` exactly once in `(t, t')`. -/
theorem cause_exists_unique (hI : I.SymmTwin) (h : IsShortest I conf o L) {t t' : ℕ} {u : Fin k}
    {b : Fin m} (hot : o t = some (u, b)) (htt' : t < t') (ht' : t' < L)
    (hret : o t' = some (u, conf t u))
    (hmin : ∀ r, t < r → r < t' → o r ≠ some (u, conf t u)) :
    ∃ a', I.twin (conf t u) = some a' ∧ I.owner a' ≠ u ∧
      ∃! c, t < c ∧ c < t' ∧ o c = some (I.owner a', a') := by
  obtain ⟨c, h1, h2, a', htw, hne, hoc⟩ := cause_of_ret hI h hot htt' ht' hret
  refine ⟨a', htw, hne, c, ⟨h1, h2, hoc⟩, ?_⟩
  rintro c' ⟨h1', h2', hoc'⟩
  have hown_a := owner_of_ret h.1 ht' hret
  have htw' : I.twin a' = some (conf t u) := hI _ _ htw
  by_contra hcc
  rcases Nat.lt_or_gt_of_ne hcc with hlt | hlt
  · obtain ⟨r, hr1, hr2, hor⟩ :=
      twin_between hI h htw' hown_a (Ne.symm hne) hlt (by omega) hoc' hoc
    exact hmin r (by omega) (by omega) hor
  · obtain ⟨r, hr1, hr2, hor⟩ :=
      twin_between hI h htw' hown_a (Ne.symm hne) hlt (by omega) hoc hoc'
    exact hmin r (by omega) (by omega) hor

lemma isCause_of_nonLast (hI : I.SymmTwin) (h : IsShortest I conf o L) {t : ℕ}
    (hn : NonLast conf o L t) : ∃ c, IsCause I conf o L t c := by
  obtain ⟨t', htt', ht', u, b, hot, hret⟩ := hn
  obtain ⟨c, h1, h2, a', htw, _, hoc⟩ := cause_of_ret hI h hot htt' ht' hret
  exact ⟨c, h1, by omega, u, b, _, a', hot, hoc, htw⟩

/-- `cause t` is the first move after `t` into the twin of the state left at `t`. -/
theorem cause_spec (hI : I.SymmTwin) (h : IsShortest I conf o L) {t : ℕ}
    (hn : NonLast conf o L t) :
    IsCause I conf o L t (cause I conf o L t) ∧
      ∀ c, IsCause I conf o L t c → cause I conf o L t ≤ c := by
  classical
  have hex := isCause_of_nonLast hI h hn
  unfold cause
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact ⟨Nat.find_spec hex, fun c hc => Nat.find_min' hex hc⟩

/-- The cause comes before every return. -/
theorem cause_lt_ret (hI : I.SymmTwin) (h : IsShortest I conf o L) {t t' : ℕ}
    (hr : IsRet conf o L t t') : cause I conf o L t < t' := by
  obtain ⟨htt', ht', u, b, hot, hret⟩ := hr
  obtain ⟨c, h1, h2, a', htw, _, hoc⟩ := cause_of_ret hI h hot htt' ht' hret
  have := (cause_spec hI h ⟨t', htt', ht', u, b, hot, hret⟩).2 c
    ⟨h1, by omega, u, b, _, a', hot, hoc, htw⟩
  omega

/-- **`cause t` is the unique entry of `cause_exists_unique`.** -/
theorem cause_eq (hI : I.SymmTwin) (h : IsShortest I conf o L) {t t' : ℕ} {u : Fin k}
    {b : Fin m} (hot : o t = some (u, b)) (htt' : t < t') (ht' : t' < L)
    (hret : o t' = some (u, conf t u))
    (hmin : ∀ r, t < r → r < t' → o r ≠ some (u, conf t u)) {a' : Fin m}
    (htw : I.twin (conf t u) = some a') :
    t < cause I conf o L t ∧ cause I conf o L t < t' ∧
      o (cause I conf o L t) = some (I.owner a', a') ∧
      ∀ c, t < c → c < t' → o c = some (I.owner a', a') → c = cause I conf o L t := by
  have hr : IsRet conf o L t t' := ⟨htt', ht', u, b, hot, hret⟩
  obtain ⟨a'', htw', _, c, _, huniq⟩ := cause_exists_unique hI h hot htt' ht' hret hmin
  rw [htw] at htw'
  have ha : a'' = a' := (Option.some_inj.1 htw').symm
  subst ha
  obtain ⟨⟨h1, h2, u₀, b₀, w, s, hot₀, hoc, htw₀⟩, _⟩ := cause_spec hI h ⟨t', hr⟩
  rw [hot] at hot₀
  have hu : u₀ = u := (Prod.ext_iff.1 (Option.some_inj.1 hot₀)).1.symm
  subst hu
  rw [htw] at htw₀
  have hs : s = a'' := (Option.some_inj.1 htw₀).symm
  subst hs
  have hmv := h.1 _ h2
  rw [hoc] at hmv
  have hw : I.owner s = w := hmv.1.2.1
  have hlt := cause_lt_ret hI h hr
  have hoc' : o (cause I conf o L t) = some (I.owner s, s) := by rw [hw]; exact hoc
  have hcc := huniq _ ⟨h1, hlt, hoc'⟩
  refine ⟨h1, hlt, hoc', fun c' h1' h2' hoc'' => ?_⟩
  rw [huniq c' ⟨h1', h2', hoc''⟩, hcc]

/-- A departure of `u` from `a`, followed by a later time at which `u` sits on `a`, has a return
before that time (no self-loops). -/
lemma ret_of_dep (h : IsShortest I conf o L) {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (ht₂ : t₂ ≤ L)
    {u : Fin k} {b₁ : Fin m} (hot₁ : o t₁ = some (u, b₁)) (hsame : conf t₂ u = conf t₁ u) :
    ∃ r, r < t₂ ∧ IsRet conf o L t₁ r := by
  have hmv := h.1 t₁ (by omega)
  rw [hot₁] at hmv
  have hb : conf (t₁ + 1) u = b₁ := by rw [hmv.2, Function.update_self]
  obtain ⟨r, hr1, hr2, hor⟩ := exists_entry h.1 (z := u) (s := conf t₁ u) (a := t₁ + 1)
    (b := t₂) ht₂ (by rw [hb]; exact ne_of_move h (by omega) hot₁) hsame (by omega)
  exact ⟨r, hr2, by omega, by omega, u, b₁, hot₁, hor⟩

/-- **The cause map is injective** on non-last departures. -/
theorem cause_inj (hI : I.SymmTwin) (h : IsShortest I conf o L) {t₁ t₂ : ℕ}
    (hn₁ : NonLast conf o L t₁) (hn₂ : NonLast conf o L t₂)
    (heq : cause I conf o L t₁ = cause I conf o L t₂) : t₁ = t₂ := by
  obtain ⟨⟨h11, h12, u₁, b₁, w₁, s₁, hot₁, hoc₁, htw₁⟩, _⟩ := cause_spec hI h hn₁
  obtain ⟨⟨h21, h22, u₂, b₂, w₂, s₂, hot₂, hoc₂, htw₂⟩, _⟩ := cause_spec hI h hn₂
  rw [heq, hoc₂] at hoc₁
  have hs : s₂ = s₁ := (Prod.ext_iff.1 (Option.some_inj.1 hoc₁)).2
  subst hs
  have ha : conf t₁ u₁ = conf t₂ u₂ := by
    have e1 := hI _ _ htw₁
    have e2 := hI _ _ htw₂
    rw [e1] at e2
    exact Option.some_inj.1 e2
  have hu : u₁ = u₂ := by
    rw [← owner_of_nonLast h.1 hn₁ hot₁, ← owner_of_nonLast h.1 hn₂ hot₂, ha]
  subst hu
  rcases lt_trichotomy t₁ t₂ with hlt | heq' | hlt
  · obtain ⟨r, hr, hret⟩ := ret_of_dep h hlt (by omega) hot₁ ha.symm
    have := cause_lt_ret hI h hret
    omega
  · exact heq'
  · obtain ⟨r, hr, hret⟩ := ret_of_dep h hlt (by omega) hot₂ ha
    have := cause_lt_ret hI h hret
    omega

/-! ### Last departures -/

/-- **Two last departures from the same state are equal.** -/
theorem last_dep_unique (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ∈ lastDepSet conf o L) (ht₂ : t₂ ∈ lastDepSet conf o L)
    {u₁ u₂ : Fin k} {b₁ b₂ : Fin m} (hot₁ : o t₁ = some (u₁, b₁)) (hot₂ : o t₂ = some (u₂, b₂))
    (hsame : conf t₁ u₁ = conf t₂ u₂) : t₁ = t₂ := by
  rw [mem_lastDepSet] at ht₁ ht₂
  have hu : u₁ = u₂ := by rw [← hown t₁ u₁, ← hown t₂ u₂, hsame]
  subst hu
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hlt
  · obtain ⟨r, _, hret⟩ := ret_of_dep h hlt (by omega) hot₁ hsame.symm
    exact absurd ⟨r, hret⟩ ht₁.2.2
  · exact heq
  · obtain ⟨r, _, hret⟩ := ret_of_dep h hlt (by omega) hot₂ hsame
    exact absurd ⟨r, hret⟩ ht₂.2.2

/-- **At most `m` last departures.** -/
theorem last_dep_card (h : IsShortest I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) :
    (lastDepSet conf o L).card ≤ m := by
  classical
  have key : ∀ t ∈ lastDepSet conf o L, ∃ u b, o t = some (u, b) := by
    intro t ht
    rw [mem_lastDepSet] at ht
    obtain ⟨⟨u, b⟩, hot⟩ := Option.ne_none_iff_exists'.1 ht.2.1
    exact ⟨u, b, hot⟩
  let f : ℕ → Option (Fin m) := fun t => (o t).map (fun p => conf t p.1)
  calc (lastDepSet conf o L).card
      ≤ ((Finset.univ : Finset (Fin m)).map Function.Embedding.some).card := by
        apply Finset.card_le_card_of_injOn f
        · intro t ht
          obtain ⟨u, b, hot⟩ := key t ht
          simp [f, hot]
        · intro t₁ ht₁ t₂ ht₂ hf
          obtain ⟨u₁, b₁, hot₁⟩ := key t₁ ht₁
          obtain ⟨u₂, b₂, hot₂⟩ := key t₂ ht₂
          simp only [f, hot₁, hot₂, Option.map_some, Option.some_inj] at hf
          exact last_dep_unique h hown ht₁ ht₂ hot₁ hot₂ hf
    _ = m := by simp

/-! ### Chains -/

lemma chEnd_of_nonLast (hI : I.SymmTwin) (h : IsShortest I conf o L) {t : ℕ}
    (hn : NonLast conf o L t) :
    chEnd I conf o L t = chEnd I conf o L (cause I conf o L t) := by
  obtain ⟨⟨h1, h2, _⟩, _⟩ := cause_spec hI h hn
  rw [chEnd, dite_eq_left_of_eq_true (eq_true ⟨hn, h1, h2⟩)]

lemma chEnd_of_last {t : ℕ} (hn : ¬ NonLast conf o L t) : chEnd I conf o L t = t := by
  rw [chEnd, dite_eq_right_of_eq_false (eq_false (fun hc => hn hc.1))]

lemma cause_mem_moveSet (hI : I.SymmTwin) (h : IsShortest I conf o L) {t : ℕ}
    (hn : NonLast conf o L t) :
    t < cause I conf o L t ∧ cause I conf o L t ∈ moveSet o L := by
  obtain ⟨⟨h1, h2, _, _, w, s, _, hoc, _⟩, _⟩ := cause_spec hI h hn
  refine ⟨h1, mem_moveSet.2 ⟨h2, ?_⟩⟩
  rw [hoc]; exact Option.some_ne_none _

/-- **Every move lies on a chain that ends in a last departure.** -/
theorem chEnd_spec (hI : I.SymmTwin) (h : IsShortest I conf o L) :
    ∀ t ∈ moveSet o L, chEnd I conf o L t ∈ lastDepSet conf o L ∧
      Relation.ReflTransGen (CauseStep I conf o L) t (chEnd I conf o L t) := by
  suffices H : ∀ n t, L - t = n → t ∈ moveSet o L → chEnd I conf o L t ∈ lastDepSet conf o L ∧
      Relation.ReflTransGen (CauseStep I conf o L) t (chEnd I conf o L t) from
    fun t ht => H _ t rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn ht
  by_cases hnl : NonLast conf o L t
  · obtain ⟨h1, hcm⟩ := cause_mem_moveSet hI h hnl
    have hcL := (mem_moveSet.1 hcm).1
    obtain ⟨ih1, ih2⟩ := ih (L - cause I conf o L t) (by omega) _ rfl hcm
    rw [chEnd_of_nonLast hI h hnl]
    exact ⟨ih1, Relation.ReflTransGen.head ⟨hnl, rfl⟩ ih2⟩
  · rw [chEnd_of_last hnl]
    rw [mem_moveSet] at ht
    exact ⟨mem_lastDepSet.2 ⟨ht.1, ht.2, hnl⟩, Relation.ReflTransGen.refl⟩

/-- **Each fibre of `chEnd` is a single chain**: of two moves with the same chain end, the later one
is reached from the earlier one by iterating `cause`. -/
theorem chEnd_fibre (hI : I.SymmTwin) (h : IsShortest I conf o L) {t₁ t₂ : ℕ}
    (ht₁ : t₁ ∈ moveSet o L) (ht₂ : t₂ ∈ moveSet o L) (hle : t₁ ≤ t₂)
    (heq : chEnd I conf o L t₁ = chEnd I conf o L t₂) :
    Relation.ReflTransGen (CauseStep I conf o L) t₁ t₂ := by
  suffices H : ∀ n t₂, L - t₂ = n → t₂ ∈ moveSet o L → t₁ ≤ t₂ →
      chEnd I conf o L t₁ = chEnd I conf o L t₂ →
      Relation.ReflTransGen (CauseStep I conf o L) t₁ t₂ from H _ t₂ rfl ht₂ hle heq
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t₂ hn ht₂ hle heq
  by_cases hnl : NonLast conf o L t₂
  · obtain ⟨h1, hcm⟩ := cause_mem_moveSet hI h hnl
    have hcL := (mem_moveSet.1 hcm).1
    rw [chEnd_of_nonLast hI h hnl] at heq
    have hr := ih (L - cause I conf o L t₂) (by omega) _ rfl hcm (by omega) heq
    rcases hr.cases_tail with he | ⟨x, hx, hxn, hxc⟩
    · omega
    · have := cause_inj hI h hxn hnl hxc
      subst this
      exact hx
  · rw [chEnd_of_last hnl] at heq
    have := (chEnd_spec hI h t₁ ht₁).2
    rwa [heq] at this

/-- **Vacancy partition.**  In a cheapest run (symmetric twins, every token on its own states):
* every move `t` lies on a `cause`-chain that ends in the last departure `chEnd t`;
* moves with the same chain end lie on one chain;
* there are at most `m` last departures, hence at most `m` chains;
* the moves are the disjoint union of the chains. -/
theorem vacancy_partition (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) :
    (∀ t ∈ moveSet o L, chEnd I conf o L t ∈ lastDepSet conf o L ∧
      Relation.ReflTransGen (CauseStep I conf o L) t (chEnd I conf o L t)) ∧
    (∀ t₁ ∈ moveSet o L, ∀ t₂ ∈ moveSet o L, t₁ ≤ t₂ →
      chEnd I conf o L t₁ = chEnd I conf o L t₂ →
      Relation.ReflTransGen (CauseStep I conf o L) t₁ t₂) ∧
    (lastDepSet conf o L).card ≤ m ∧
    nMoves o L = ∑ d ∈ lastDepSet conf o L,
      ((moveSet o L).filter (fun t => chEnd I conf o L t = d)).card := by
  classical
  refine ⟨chEnd_spec hI h, fun t₁ ht₁ t₂ ht₂ hle heq => chEnd_fibre hI h ht₁ ht₂ hle heq,
    last_dep_card h hown, ?_⟩
  have hcard : nMoves o L = (moveSet o L).card := rfl
  rw [hcard]
  exact Finset.card_eq_sum_card_fiberwise (fun t ht => (chEnd_spec hI h t ht).1)

/-- **A cheapest run has at most `m · Λ` moves if every vacancy chain has at most `Λ` moves.** -/
theorem nMoves_le_mul (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z) {Λ : ℕ}
    (hΛ : ∀ d ∈ lastDepSet conf o L,
      ((moveSet o L).filter (fun t => chEnd I conf o L t = d)).card ≤ Λ) :
    nMoves o L ≤ m * Λ := by
  classical
  rw [(vacancy_partition hI h hown).2.2.2]
  calc _ ≤ ∑ _d ∈ lastDepSet conf o L, Λ := Finset.sum_le_sum hΛ
    _ = (lastDepSet conf o L).card * Λ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ m * Λ := Nat.mul_le_mul_right _ (last_dep_card h hown)

end Lemmas

end MX
