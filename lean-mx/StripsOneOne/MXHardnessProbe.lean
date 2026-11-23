import StripsOneOne.MXCount

/-!
# Probe: holding chains in MX — why NCL's AND has no local MX gadget

Question (HANDOFF §47 follow-up): is MX reachability PSPACE-hard, e.g. by a reduction from
Nondeterministic Constraint Logic?  NCL's OR vertex has an exact MX gadget (one witness token), but
the AND vertex needs *fan-out*: while the blue edge points out, two red edges must stay in.  This
file proves the dynamic form of "one token, one lock", which rules out every gadget in which that
fan-out is realised by tokens being *held in place*.

Setting.  `c` is a configuration in which every token sits on one of its own states (`Owned`).
For a set `W` of tokens, `HeldBy I W c z` says: in every run from `c` that keeps the tokens of `W`
on their `c`-states, `z` stays on its `c`-state.  `HeldBy I ⊥ c z` (no token kept) means that `z`
is *permanently stuck* at `c`.

The *lock map* `lam I c y` is the owner of the twin of `y`'s current state (or `y` itself if that
state has no twin): the unique token whose move `y` currently blocks.

* `closed_stay`: a set of tokens each of whose exits is locked by a member of the set never moves.
* `locker`: every exit of a held token is locked by a token that is itself kept or held.
* **`held_chain`** (holding-chain lemma): every token that is held by `W` but not permanently stuck
  is reached from `W` along the lock map through such tokens.
* `chain_iter`: hence, for `W = {w}`, these tokens form an initial segment of the single orbit
  `w, lam w, lam² w, …` (the lock map is a function: *no fan-out*).
* **`no_local_fanout`**: if keeping one token `w` holds two distinct tokens `u₁, u₂` of a gadget `G`
  that sit on port states (their lock-map image is outside `G`), and neither is permanently stuck,
  then keeping `w` also holds a token `x ∉ G` and a token `y ∉ G` whose lock-map image lies in `G`:
  the hold leaves the gadget through `u₁`'s (or `u₂`'s) port and re-enters through another port.
* `closed_stay_rel`, `held_after`: everything held by `w` that does not lie strictly before `u` on
  `w`'s orbit is held by `u` alone.
* **`coupling`**: if keeping one token `w` holds two distinct, not permanently stuck tokens
  `u₁, u₂`, then `u₁` alone holds `u₂` or `u₂` alone holds `u₁`.  So with single-state red ports
  an AND vertex is impossible: after blue returns, one red could never leave while the other stays.
* `held_succ`: if `w` holds two escape-lockers `L₁, L₂`, it also holds `lam L₁` or `lam L₂` (the
  token one of them blocks); so region ports guarded by frozen lockers fail as well.
-/

namespace MX
namespace HardProbe

variable {k m : ℕ}

/-- Every token sits on one of its own states. -/
def Owned (I : Inst k m) (c : Conf k m) : Prop := ∀ i, I.owner (c i) = i

/-- A run keeps the tokens of `W` on their `c`-states up to time `L`. -/
def Holds (W : Fin k → Prop) (c : Conf k m) (conf : ℕ → Conf k m) (L : ℕ) : Prop :=
  ∀ t ≤ L, ∀ w, W w → conf t w = c w

/-- `z` is held by `W` at `c`: every run from `c` that keeps `W` in place keeps `z` in place. -/
def HeldBy (I : Inst k m) (W : Fin k → Prop) (c : Conf k m) (z : Fin k) : Prop :=
  ∀ (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ),
    IsRun I conf o L → conf 0 = c → Holds W c conf L → ∀ t ≤ L, conf t z = c z

/-- An exit of `z` at `c`: an arc of `z`'s digraph from its current state to another own state. -/
def Exit (I : Inst k m) (c : Conf k m) (z : Fin k) (s : Fin m) : Prop :=
  I.edge (c z) s ∧ I.owner s = z ∧ s ≠ c z

/-- The lock map: the owner of the twin of `y`'s current state (`y` itself if there is none).
It is literally the parked-twin map `ptw` of `MXTwoChoice.lean` (same definition, restated here to
keep the imports light). -/
def lam (I : Inst k m) (c : Conf k m) (y : Fin k) : Fin k :=
  match I.twin (c y) with
  | some s => I.owner s
  | none => y

lemma owned_run {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (h0 : Owned I (conf 0)) : ∀ t ≤ L, Owned I (conf t) := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    have hs := h t (by omega)
    cases hot : o t with
    | none => rw [hot] at hs; rw [hs]; exact ih
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hs
      obtain ⟨⟨_, hown, _⟩, hc⟩ := hs
      intro j
      rw [hc]
      by_cases hj : j = i
      · rw [hj, Function.update_self]; exact hown
      · rw [Function.update_of_ne hj]; exact ih j

lemma isRun_prefix {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L t : ℕ} (h : IsRun I conf o L) (ht : t ≤ L) : IsRun I conf o t :=
  fun t' ht' => h t' (by omega)

lemma isRun_nil (I : Inst k m) (c : Conf k m) :
    IsRun I (fun _ => c) (fun _ => none) 0 := fun _ ht => absurd ht (Nat.not_lt_zero _)

/-- Append one move to a run. -/
lemma run_snoc {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) {i : Fin k} {s : Fin m} (hm : I.CanMove (conf L) i s) :
    IsRun I (fun t => if t ≤ L then conf t else Function.update (conf L) i s)
      (fun t => if t < L then o t else some (i, s)) (L + 1) := by
  intro t ht
  by_cases htL : t < L
  · have h1 := h t htL
    have e1 : t ≤ L := by omega
    have e2 : t + 1 ≤ L := by omega
    simp only [htL, e1, e2, ite_true]
    exact h1
  · have htL' : t = L := by omega
    subst htL'
    have e2 : ¬ (t + 1 ≤ t) := by omega
    simp only [lt_irrefl, le_refl, e2, ite_true, ite_false]
    exact ⟨hm, trivial⟩

/-- **Closed sets never move.**  If every exit of every member of `P` is locked by a member of
`P`, then the members of `P` stay on their `c`-states in every run from `c`. -/
theorem closed_stay {I : Inst k m} {c : Conf k m} {P : Fin k → Prop}
    (hP : ∀ z, P z → ∀ s, Exit I c z s → ∃ j, j ≠ z ∧ I.twin s = some (c j) ∧ P j)
    (W : Fin k → Prop) : ∀ z, P z → HeldBy I W c z := by
  intro z hz conf o L hrun h0 _ t ht
  have key : ∀ t ≤ L, ∀ y, P y → conf t y = c y := by
    intro t
    induction t with
    | zero => intro _ y _; rw [h0]
    | succ t ih =>
      intro ht y hy
      have ih := ih (by omega)
      have hs := hrun t (by omega)
      cases hot : o t with
      | none => rw [hot] at hs; rw [hs]; exact ih y hy
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot] at hs
        obtain ⟨⟨hedge, hown, hfree⟩, hc⟩ := hs
        rw [hc]
        by_cases hyi : y = i
        · rw [hyi] at hy ⊢
          rw [Function.update_self]
          by_contra hne
          have hci := ih i hy
          rw [hci] at hedge
          obtain ⟨j, hji, htw, hPj⟩ := hP i hy s ⟨hedge, hown, hne⟩
          exact hfree j hji (by rw [htw, ih j hPj])
        · rw [Function.update_of_ne hyi]; exact ih y hy
  exact key t ht z hz

/-- **Lockers.**  Every exit of a token held by `W` (and not in `W`) is locked by a token that is
in `W` or itself held by `W`. -/
theorem locker {I : Inst k m} {c : Conf k m} (hc : Owned I c) {W : Fin k → Prop} {z : Fin k}
    (hz : HeldBy I W c z) (hWz : ¬ W z) {s : Fin m} (hs : Exit I c z s) :
    ∃ j, j ≠ z ∧ I.twin s = some (c j) ∧ (W j ∨ HeldBy I W c j) := by
  -- extension principle: a W-keeping run after which `s` is free contradicts `hz`
  have ext : ∀ (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ),
      IsRun I conf o L → conf 0 = c → Holds W c conf L →
      (∀ j, j ≠ z → I.twin s ≠ some (conf L j)) → False := by
    intro conf o L hr h0 hH hfree
    have hzL : conf L z = c z := hz conf o L hr h0 hH L le_rfl
    have hm : I.CanMove (conf L) z s := ⟨by rw [hzL]; exact hs.1, hs.2.1, hfree⟩
    have hr' := run_snoc hr hm
    have hH' : Holds W c (fun t => if t ≤ L then conf t else Function.update (conf L) z s)
        (L + 1) := by
      intro t ht w hw
      by_cases htL : t ≤ L
      · simp only [htL, ite_true]; exact hH t htL w hw
      · simp only [htL, ite_false]
        have hwz : w ≠ z := fun e => hWz (e ▸ hw)
        rw [Function.update_of_ne hwz]; exact hH L le_rfl w hw
    have h0' : (fun t => if t ≤ L then conf t else Function.update (conf L) z s) 0 = c := by
      simp only [Nat.zero_le, ite_true]; exact h0
    have := hz _ _ (L + 1) hr' h0' hH' (L + 1) le_rfl
    have e : ¬ (L + 1 ≤ L) := by omega
    simp only [e, ite_false, Function.update_self] at this
    exact hs.2.2 this
  by_contra hcon
  by_cases hex : ∃ j, j ≠ z ∧ I.twin s = some (c j)
  · obtain ⟨j, hjz, htw⟩ := hex
    have hnot : ¬ W j ∧ ¬ HeldBy I W c j := by
      refine ⟨fun hW => hcon ⟨j, hjz, htw, Or.inl hW⟩, fun hH => hcon ⟨j, hjz, htw, Or.inr hH⟩⟩
    have hH := hnot.2
    unfold HeldBy at hH
    push Not at hH
    obtain ⟨conf, o, L, hr, h0, hHo, t, ht, hne⟩ := hH
    refine ext conf o t (isRun_prefix hr ht) h0 (fun t' ht' => hHo t' (by omega)) ?_
    intro j' hj' e
    rw [htw] at e
    have e' : c j = conf t j' := Option.some.inj e
    have ho := owned_run hr (by rw [h0]; exact hc) t ht
    have : j' = j := by rw [← ho j', ← e', hc j]
    rw [this] at e'
    exact hne e'.symm
  · refine ext (fun _ => c) (fun _ => none) 0 (isRun_nil I c) rfl
      (fun _ _ w _ => rfl) ?_
    intro j hj e
    exact hex ⟨j, hj, e⟩

/-- Tokens reached from `W` along the lock map through tokens satisfying `D`. -/
inductive Chain (I : Inst k m) (c : Conf k m) (W D : Fin k → Prop) : Fin k → Prop
  | base {w : Fin k} : W w → Chain I c W D w
  | step {y : Fin k} : Chain I c W D y → D (lam I c y) → Chain I c W D (lam I c y)

/-- The tokens held by `W` that are not permanently stuck. -/
def Dep (I : Inst k m) (W : Fin k → Prop) (c : Conf k m) (x : Fin k) : Prop :=
  HeldBy I W c x ∧ ¬ HeldBy I (fun _ => False) c x

/-- **Holding-chain lemma.**  A token that is held by `W` but not permanently stuck is reached from
`W` along the lock map through such tokens. -/
theorem held_chain {I : Inst k m} (hI : I.SymmTwin) {c : Conf k m} (hc : Owned I c)
    (W : Fin k → Prop) {z : Fin k} (hz : HeldBy I W c z) (hWz : ¬ W z)
    (hfree : ¬ HeldBy I (fun _ => False) c z) : Chain I c W (Dep I W c) z := by
  classical
  let P : Fin k → Prop := fun y =>
    (HeldBy I W c y ∧ ¬ W y ∧ ¬ Chain I c W (Dep I W c) y) ∨ HeldBy I (fun _ => False) c y
  have hP : ∀ y, P y → ∀ s, Exit I c y s → ∃ j, j ≠ y ∧ I.twin s = some (c j) ∧ P j := by
    intro y hy s hs
    by_cases h0 : HeldBy I (fun _ => False) c y
    · obtain ⟨j, hjy, htw, hj⟩ := locker hc h0 (by simp) hs
      exact ⟨j, hjy, htw, Or.inr (hj.resolve_left (by simp))⟩
    · rcases hy with ⟨hHy, hWy, hCy⟩ | hy
      · obtain ⟨j, hjy, htw, hj⟩ := locker hc hHy hWy hs
        have hlam : lam I c j = y := by
          simp only [lam, hI _ _ htw]; exact hs.2.1
        have hDy : Dep I W c (lam I c j) := by rw [hlam]; exact ⟨hHy, h0⟩
        refine ⟨j, hjy, htw, ?_⟩
        by_cases hWj : W j
        · exfalso; apply hCy
          have := Chain.step (Chain.base (I := I) (c := c) (D := Dep I W c) hWj) hDy
          rwa [hlam] at this
        · have hHj : HeldBy I W c j := hj.resolve_left hWj
          by_cases h0j : HeldBy I (fun _ => False) c j
          · exact Or.inr h0j
          · left
            refine ⟨hHj, hWj, fun hCj => hCy ?_⟩
            have := Chain.step hCj hDy
            rwa [hlam] at this
      · exact absurd hy h0
  by_contra hC
  exact hfree (closed_stay hP (fun _ => False) z (Or.inl ⟨hz, hWz, hC⟩))

/-- A chain is an initial piece of a lock-map orbit from `W`. -/
theorem chain_iter {I : Inst k m} {c : Conf k m} {W D : Fin k → Prop} {z : Fin k}
    (h : Chain I c W D z) :
    ∃ w n, W w ∧ (lam I c)^[n] w = z ∧ ∀ i, 0 < i → i ≤ n → D ((lam I c)^[i] w) := by
  induction h with
  | base hw => exact ⟨_, 0, hw, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
  | step _ hD ih =>
    obtain ⟨w, n, hw, hn, hi⟩ := ih
    refine ⟨w, n + 1, hw, by rw [Function.iterate_succ_apply', hn], fun i h1 h2 => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · exact hi i h1 (by omega)
    · have : i = n + 1 := by omega
      subst this
      rw [Function.iterate_succ_apply', hn]; exact hD

/-- Discrete intermediate value: a predicate false at `p` and true at `q ≥ p` switches on. -/
lemma exists_switch (f : ℕ → Prop) {p q : ℕ} (hp : ¬ f p) (hq : f q) (hpq : p ≤ q) :
    ∃ i, p ≤ i ∧ i < q ∧ ¬ f i ∧ f (i + 1) := by
  induction q with
  | zero =>
    have : p = 0 := by omega
    subst this; exact absurd hq hp
  | succ q ih =>
    have hpq' : p ≠ q + 1 := fun e => hp (e ▸ hq)
    by_cases hfq : f q
    · obtain ⟨i, h1, h2, h3, h4⟩ := ih hfq (by omega)
      exact ⟨i, h1, by omega, h3, h4⟩
    · exact ⟨q, by omega, by omega, hfq, hq⟩

/-- One ordered half of `no_local_fanout`. -/
lemma fanout_ordered {I : Inst k m} {c : Conf k m} {D G : Fin k → Prop} {w : Fin k} {a b : ℕ}
    (hab : a < b) (hD : ∀ i, 0 < i → i ≤ b → D ((lam I c)^[i] w))
    (hGb : G ((lam I c)^[b] w)) (hpa : ¬ G (lam I c ((lam I c)^[a] w))) :
    ∃ x y, ¬ G x ∧ D x ∧ ¬ G y ∧ G (lam I c y) ∧ D y := by
  have hx : ¬ G ((lam I c)^[a + 1] w) := by rw [Function.iterate_succ_apply']; exact hpa
  have hab' : a + 1 ≤ b := hab
  obtain ⟨i, h1, h2, h3, h4⟩ :=
    exists_switch (fun i => G ((lam I c)^[i] w)) hx hGb hab'
  refine ⟨(lam I c)^[a + 1] w, (lam I c)^[i] w, hx, hD _ (by omega) hab', h3, ?_,
    hD _ (by omega) (by omega)⟩
  rw [← Function.iterate_succ_apply' (lam I c) i w]; exact h4

/-- **No local fan-out.**  Keep one token `w` in place.  If this holds two distinct tokens
`u₁, u₂` of a gadget `G` that sit on port states (`lam u₁, lam u₂ ∉ G`) and are not permanently
stuck, then it also holds a token `x` outside `G` (not permanently stuck), and a token `y` outside
`G` whose lock-map image lies in `G`: the hold must leave `G` through a port and come back. -/
theorem no_local_fanout {I : Inst k m} (hI : I.SymmTwin) {c : Conf k m} (hc : Owned I c)
    {w u₁ u₂ : Fin k} (G : Fin k → Prop)
    (h₁ : HeldBy I (· = w) c u₁) (h₂ : HeldBy I (· = w) c u₂)
    (hw₁ : u₁ ≠ w) (hw₂ : u₂ ≠ w) (hne : u₁ ≠ u₂)
    (f₁ : ¬ HeldBy I (fun _ => False) c u₁) (f₂ : ¬ HeldBy I (fun _ => False) c u₂)
    (hG₁ : G u₁) (hG₂ : G u₂) (p₁ : ¬ G (lam I c u₁)) (p₂ : ¬ G (lam I c u₂)) :
    ∃ x y, ¬ G x ∧ Dep I (· = w) c x ∧ ¬ G y ∧ G (lam I c y) ∧ Dep I (· = w) c y := by
  obtain ⟨w₁, a, rfl, ha, hDa⟩ := chain_iter (held_chain hI hc (· = w) h₁ hw₁ f₁)
  obtain ⟨w₂, b, hw, hb, hDb⟩ := chain_iter (held_chain hI hc (· = w₁) h₂ hw₂ f₂)
  subst hw
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact fanout_ordered hab hDb (by rw [hb]; exact hG₂) (by rw [ha]; exact p₁)
  · subst hab; exact absurd (ha.symm.trans hb) hne
  · exact fanout_ordered hab hDa (by rw [ha]; exact hG₁) (by rw [hb]; exact p₂)

/-- Relative form of `closed_stay`: if every exit of every member of `P` is locked by a member of
`P` or of the kept set `W`, then the members of `P` are held by `W`. -/
theorem closed_stay_rel {I : Inst k m} {c : Conf k m} {P W : Fin k → Prop}
    (hP : ∀ z, P z → ∀ s, Exit I c z s → ∃ j, j ≠ z ∧ I.twin s = some (c j) ∧ (P j ∨ W j)) :
    ∀ z, P z → HeldBy I W c z := by
  intro z hz conf o L hrun h0 hH t ht
  have key : ∀ t ≤ L, ∀ y, P y → conf t y = c y := by
    intro t
    induction t with
    | zero => intro _ y _; rw [h0]
    | succ t ih =>
      intro ht y hy
      have ih := ih (by omega)
      have hs := hrun t (by omega)
      cases hot : o t with
      | none => rw [hot] at hs; rw [hs]; exact ih y hy
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot] at hs
        obtain ⟨⟨hedge, hown, hfree⟩, hc⟩ := hs
        rw [hc]
        by_cases hyi : y = i
        · rw [hyi] at hy ⊢
          rw [Function.update_self]
          by_contra hne
          have hci := ih i hy
          rw [hci] at hedge
          obtain ⟨j, hji, htw, hPj⟩ := hP i hy s ⟨hedge, hown, hne⟩
          have hj : conf t j = c j := by
            rcases hPj with hPj | hWj
            · exact ih j hPj
            · exact hH t (by omega) j hWj
          exact hfree j hji (by rw [htw, hj])
        · rw [Function.update_of_ne hyi]; exact ih y hy
  exact key t ht z hz

/-- Everything held by `w` that lies *after* the first occurrence of `u` on `w`'s lock-map orbit
(i.e. not strictly before it) is held by `u` alone. -/
theorem held_after {I : Inst k m} (hI : I.SymmTwin) {c : Conf k m} (hc : Owned I c)
    {w u : Fin k} {a : ℕ} (ha : (lam I c)^[a] w = u) (hmin : ∀ l < a, (lam I c)^[l] w ≠ u)
    (huw : u ≠ w) {z : Fin k} (hz : Dep I (· = w) c z) (hzu : z ≠ u)
    (hzT : ∀ l < a, (lam I c)^[l] w ≠ z) : HeldBy I (· = u) c z := by
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; exact absurd ha.symm huw
    · exact h
  let P : Fin k → Prop := fun y => HeldBy I (fun _ => False) c y ∨
    (Dep I (· = w) c y ∧ y ≠ u ∧ ∀ l < a, (lam I c)^[l] w ≠ y)
  refine closed_stay_rel (P := P) ?_ z (Or.inr ⟨hz, hzu, hzT⟩)
  intro y hy s hs
  rcases hy with h0 | ⟨⟨hHy, h0⟩, hyu, hyT⟩
  · obtain ⟨j, hjy, htw, hj⟩ := locker hc h0 (by simp) hs
    exact ⟨j, hjy, htw, Or.inl (Or.inl (hj.resolve_left (by simp)))⟩
  · have hyw : ¬ y = w := fun e => hyT 0 ha0 (by rw [e]; rfl)
    obtain ⟨j, hjy, htw, hj⟩ := locker hc hHy hyw hs
    have hlam : lam I c j = y := by simp only [lam, hI _ _ htw]; exact hs.2.1
    refine ⟨j, hjy, htw, ?_⟩
    by_cases hju : j = u
    · exact Or.inr hju
    -- `j` is not strictly before `u` on the orbit
    have hjT : ∀ l < a, (lam I c)^[l] w ≠ j := by
      intro l hl e
      have e1 : (lam I c)^[l + 1] w = y := by rw [Function.iterate_succ_apply', e, hlam]
      rcases Nat.lt_or_ge (l + 1) a with h | h
      · exact hyT _ h e1
      · have : l + 1 = a := by omega
        rw [this, ha] at e1; exact hyu e1.symm
    rcases hj with hjw | hHj
    · exact absurd (by rw [hjw]; rfl) (hjT 0 ha0)
    · by_cases h0j : HeldBy I (fun _ => False) c j
      · exact Or.inl (Or.inl h0j)
      · exact Or.inl (Or.inr ⟨⟨hHj, h0j⟩, hju, hjT⟩)

/-- **Coupling lemma (one hold cannot enforce two independent "in"s).**  If keeping one token `w`
in place holds two distinct tokens `u₁, u₂` (neither permanently stuck), then one of them alone
holds the other.  NCL reading: if "blue out" at an AND vertex is kept by one token and the two red
ports are single states, then one red can never be released while the other stays in — even after
blue returns.  This contradicts the AND vertex's requirement. -/
theorem coupling {I : Inst k m} (hI : I.SymmTwin) {c : Conf k m} (hc : Owned I c)
    {w u₁ u₂ : Fin k}
    (h₁ : HeldBy I (· = w) c u₁) (h₂ : HeldBy I (· = w) c u₂)
    (hw₁ : u₁ ≠ w) (hw₂ : u₂ ≠ w) (hne : u₁ ≠ u₂)
    (f₁ : ¬ HeldBy I (fun _ => False) c u₁) (f₂ : ¬ HeldBy I (fun _ => False) c u₂) :
    HeldBy I (· = u₁) c u₂ ∨ HeldBy I (· = u₂) c u₁ := by
  classical
  have e₁ : ∃ n, (lam I c)^[n] w = u₁ := by
    obtain ⟨w', n, hw', hn, -⟩ := chain_iter (held_chain hI hc (· = w) h₁ hw₁ f₁)
    exact ⟨n, by rw [← hw']; exact hn⟩
  have e₂ : ∃ n, (lam I c)^[n] w = u₂ := by
    obtain ⟨w', n, hw', hn, -⟩ := chain_iter (held_chain hI hc (· = w) h₂ hw₂ f₂)
    exact ⟨n, by rw [← hw']; exact hn⟩
  have ha := Nat.find_spec e₁
  have hb := Nat.find_spec e₂
  have hmina : ∀ l < Nat.find e₁, (lam I c)^[l] w ≠ u₁ := fun l hl => Nat.find_min e₁ hl
  have hminb : ∀ l < Nat.find e₂, (lam I c)^[l] w ≠ u₂ := fun l hl => Nat.find_min e₂ hl
  by_cases hT : ∃ l < Nat.find e₁, (lam I c)^[l] w = u₂
  · -- `u₂` comes first: `u₂` holds `u₁`
    right
    obtain ⟨l, hl, hle⟩ := hT
    have hbl : Nat.find e₂ ≤ l := Nat.find_min' e₂ hle
    refine held_after hI hc hb hminb hw₂ ⟨h₁, f₁⟩ hne (fun l' hl' e => ?_)
    have := Nat.find_min' e₁ e
    omega
  · left
    push Not at hT
    exact held_after hI hc ha hmina hw₁ ⟨h₂, f₂⟩ (Ne.symm hne) hT

/-- **Region ports do not help (frozen escape-lockers).**  If keeping `w` holds two distinct, not
permanently stuck tokens `L₁, L₂`, then it also holds the token blocked by one of them
(`lam L₁` or `lam L₂`), and that token is not permanently stuck.  In a lock-pair design the red
port tokens `u_i = lam L_i` must keep moving inside their regions, so they are not held: then one
hold cannot freeze both escape-lockers. -/
theorem held_succ {I : Inst k m} (hI : I.SymmTwin) {c : Conf k m} (hc : Owned I c)
    {w L₁ L₂ : Fin k}
    (h₁ : HeldBy I (· = w) c L₁) (h₂ : HeldBy I (· = w) c L₂)
    (hw₁ : L₁ ≠ w) (hw₂ : L₂ ≠ w) (hne : L₁ ≠ L₂)
    (f₁ : ¬ HeldBy I (fun _ => False) c L₁) (f₂ : ¬ HeldBy I (fun _ => False) c L₂) :
    Dep I (· = w) c (lam I c L₁) ∨ Dep I (· = w) c (lam I c L₂) := by
  obtain ⟨w₁, a, rfl, ha, hDa⟩ := chain_iter (held_chain hI hc (· = w) h₁ hw₁ f₁)
  obtain ⟨w₂, b, hw, hb, hDb⟩ := chain_iter (held_chain hI hc (· = w₁) h₂ hw₂ f₂)
  subst hw
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · left
    have := hDb (a + 1) (by omega) hab
    rwa [Function.iterate_succ_apply', ha] at this
  · subst hab; exact absurd (ha.symm.trans hb) hne
  · right
    have := hDa (b + 1) (by omega) hab
    rwa [Function.iterate_succ_apply', hb] at this

end HardProbe
end MX
