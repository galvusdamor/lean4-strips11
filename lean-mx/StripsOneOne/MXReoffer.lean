import StripsOneOne.MXParallel
import StripsOneOne.MXFreshFree

/-!
# Choices in cheapest runs: re-offered options and lower bounds for all runs (§47, HD round 13)

Hardness side, round 13.  The zero-player route is closed for every MX instance
(`MXParallel.zp_dist_general`), and by Theorem F (`MXTheoremF.theoremF`,
`polyBound_of_newMoveBound`) cheapest runs are polynomial unless they make super-polynomially many
*choice changes*.  So a lower bound must hold for **all** runs, and long cheapest runs can only come
from choices that are re-made.  This file (a) gives a lower-bound technique valid for all runs of
small instances, (b) certifies that an abandoned option *is* re-offered after the history that made
it a back-move is overwritten, and declined, in every cheapest run of a small instance, and
(c) proves that re-offering a passed-up door from the same state costs a complete lock cycle.

**Formal results** (namespace `MX.Choice`, no `sorry`, standard axioms).
* *Breadth-first balls.*  `succs`, `preds`, `fball` (configurations within `n` moves of `c₀`),
  `bball` (configurations within `n` moves of `c₁`), `mem_succs`, `mem_preds`, `fball_mono`,
  `fball_step`, `bball_step`; **`run_fball`** / **`run_bball`** (after `j` of its `D` moves every run
  lies in `fball c₀ j` and in `bball c₁ (D - j)`), `reach_fball`, **`run_gt`** (if the end is outside
  the radius-`n` ball around the start, the run has more than `n` moves — every run, choices
  included), **`run_pin`**.  For tiny instances `decide` evaluates the balls: exact cheapest
  distances, and every cheapest run is pinned layer by layer, without any determinism hypothesis
  (unlike `det_exact`).
* *Run helpers.*  `exists_move_time` (the time of the `j`-th move), **`cross_entry`** (a token that
  leaves a state set whose only exits enter `x` has entered `x`).
* **`reoffer_cycle`** (formal UB-26 (4)): in a cheapest run, if `u` leaves `σ` at `τ` while `s` is a
  door parked towards it (far end on `x = twin s` at `a₀ ≤ τ`, nobody entered `s` since, `x` free at
  `τ`) and later takes `σ → s` from `σ` at `e`, then in `(τ, e)` first `u` re-enters `s` and afterwards
  the far end re-takes `x`: a full cycle of the lock `{s, x}` overwrites the stale history before the
  door is re-offered (from `no_postpone` and the return property).
* **`remade_witness`** (with `exists_exit`): a re-made choice (`z` left `p` at `d'`, is back at `d`,
  moves to `s` with `x = twin s`) in a cheapest run with owners needs, inside the loop `[d', d]`,
  (A) an entry of another token into the twin of `p` and (B) the owner of `x` on `x` at some `t`,
  (C) leaving `x` at some `τ ∈ [t, d)`: two far-end events on two different locks per forced
  re-made choice.
* *Certified instance `roI`* (2 tokens, 10 states, three locks; `decide`): `u : σ → s → r → σ, σ → σ'`,
  `w : z → y → x → w₂ → w₃ → w₄`, locks `σ ~ y`, `s ~ x`, `σ' ~ w₃`.  `ro_symm`, `ro_legal`,
  `ro_ref_end`, `ro_far`, `ro_layer1`, `ro_layer8`, `ro_layer_s`, `ro_cross`; **`ro_len`** (every
  cheapest run from `(σ, z)` to `(σ', w₄)` has exactly 9 moves); **`ro_decline`** (in *every* cheapest
  run `u` takes `σ → s` at `t₁`, `w` enters `x` at `t' > t₁`, and at `t > t'` the option `σ → s` is
  re-offered — `u` on `σ`, the move legal and not a back-move — and declined: `u` moves `σ → σ'`);
  **`ro_not_usedZP`** (no cheapest run of `roI` is zero-player on the arcs it uses, and the culprit is
  an intra-token decline, not concurrency; so `shortest_poly_of_usedZP` cannot cover cheapest runs
  even of 2-token instances).

**Paper (ro/sec47/paths.md, HD-25, HD-26).**  Answer to the round's test: yes, an option that was
taken, became a (stale) back-move and was overwritten by the far end is offered again and declined
in every cheapest run (`ro_decline`); re-offering a door from the same state requires a full lock
cycle (`reoffer_cycle`).  Iterating it needs the lock (and the twin of `σ`, by the return property)
to cycle again each time, i.e. exactly the super-polynomial choice-change traffic that Theorem F
isolates; no amplifying mechanism was found.
-/

namespace MX
namespace Choice

open SlideProbe ZeroPlayer

variable {k m : ℕ}

/-! ### Breadth-first balls: lower bounds valid for every run

`fball I c₀ n` is the set of configurations reachable from `c₀` with at most `n` moves and
`bball I c₁ n` the set of configurations from which `c₁` is reachable with at most `n` moves, both
computed by breadth-first search.  Every run visits, after `j` of its `D` moves, a configuration of
`fball c₀ j ∩ bball c₁ (D - j)` (`run_fball`, `run_bball`).  For a tiny instance `decide` evaluates
these sets; this certifies exact cheapest distances and pins every cheapest run, choices included,
without any determinism hypothesis. -/

section Balls

variable (I : Inst k m) [∀ c i s, Decidable (I.CanMove c i s)]

/-- The configurations one move away. -/
def succs (c : Conf k m) : Finset (Conf k m) :=
  (Finset.univ.filter (fun p : Fin k × Fin m => I.CanMove c p.1 p.2)).image
    (fun p => Function.update c p.1 p.2)

/-- The configurations from which one move leads to `c`. -/
def preds (c : Conf k m) : Finset (Conf k m) :=
  (Finset.univ.filter (fun p : Fin k × Fin m =>
      I.CanMove (Function.update c p.1 p.2) p.1 (c p.1))).image
    (fun p => Function.update c p.1 p.2)

/-- Forward ball: configurations reachable from `c₀` with at most `n` moves. -/
def fball (c₀ : Conf k m) : ℕ → Finset (Conf k m)
  | 0 => {c₀}
  | n + 1 => fball c₀ n ∪ (fball c₀ n).biUnion (succs I)

/-- Backward ball: configurations from which `c₁` is reachable with at most `n` moves. -/
def bball (c₁ : Conf k m) : ℕ → Finset (Conf k m)
  | 0 => {c₁}
  | n + 1 => bball c₁ n ∪ (bball c₁ n).biUnion (preds I)

variable {I}

lemma mem_succs {c : Conf k m} {i : Fin k} {s : Fin m} (h : I.CanMove c i s) :
    Function.update c i s ∈ succs I c :=
  Finset.mem_image.2 ⟨(i, s), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

lemma mem_preds {c : Conf k m} {i : Fin k} {s : Fin m} (h : I.CanMove c i s) :
    c ∈ preds I (Function.update c i s) := by
  refine Finset.mem_image.2 ⟨(i, c i), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · simp only [Function.update_idem, Function.update_eq_self, Function.update_self]
    exact h
  · simp

lemma fball_mono (c₀ : Conf k m) {n n' : ℕ} (h : n ≤ n') : fball I c₀ n ⊆ fball I c₀ n' := by
  induction n', h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ n' _ ih => exact ih.trans Finset.subset_union_left

lemma fball_step {c₀ c : Conf k m} {n : ℕ} (hc : c ∈ fball I c₀ n) {i : Fin k} {s : Fin m}
    (h : I.CanMove c i s) : Function.update c i s ∈ fball I c₀ (n + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, mem_succs h⟩)

lemma bball_step {c₁ c : Conf k m} {n : ℕ} {i : Fin k} {s : Fin m}
    (hc : Function.update c i s ∈ bball I c₁ n) (h : I.CanMove c i s) :
    c ∈ bball I c₁ (n + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hc, mem_preds h⟩)

variable {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Forward soundness.**  After `nMoves o t` moves a run is in the forward ball of that radius. -/
theorem run_fball (h : IsRun I conf o L) : ∀ t ≤ L, conf t ∈ fball I (conf 0) (nMoves o t) := by
  intro t
  induction t with
  | zero =>
    intro _
    have : nMoves o 0 = 0 := by simp [nMoves]
    rw [this]
    exact Finset.mem_singleton_self _
  | succ t ih =>
    intro ht
    have hs := h t (by omega)
    have hn := nMoves_succ o t
    cases hot : o t with
    | none =>
      rw [hot] at hs
      simp only [hot, ite_true, add_zero] at hn
      rw [hs, hn]
      exact ih (by omega)
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hs
      simp only [hot, reduceCtorEq, ite_false] at hn
      rw [hs.2, hn]
      exact fball_step (ih (by omega)) hs.1

/-- **Backward soundness.**  A run with `nMoves o L - nMoves o t` moves left is in the backward
ball of its end of that radius. -/
theorem run_bball (h : IsRun I conf o L) :
    ∀ t ≤ L, conf t ∈ bball I (conf L) (nMoves o L - nMoves o t) := by
  suffices H : ∀ d t, t + d = L → conf t ∈ bball I (conf L) (nMoves o L - nMoves o t) from
    fun t ht => H (L - t) t (by omega)
  intro d
  induction d with
  | zero =>
    intro t ht
    rw [Nat.add_zero] at ht
    subst ht
    rw [Nat.sub_self]
    exact Finset.mem_singleton_self _
  | succ d ih =>
    intro t ht
    have h1 := ih (t + 1) (by omega)
    have hs := h t (by omega)
    have hn := nMoves_succ o t
    have hmono := nMoves_mono o (show t + 1 ≤ L by omega)
    cases hot : o t with
    | none =>
      rw [hot] at hs
      simp only [hot, ite_true, add_zero] at hn
      rw [hs, hn] at h1
      exact h1
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hs
      simp only [hot, reduceCtorEq, ite_false] at hn
      rw [hs.2] at h1
      have := bball_step h1 hs.1
      rwa [show nMoves o L - nMoves o (t + 1) + 1 = nMoves o L - nMoves o t by omega] at this

/-- Reachability with `N` moves puts the target into the forward ball of radius `N`. -/
theorem reach_fball {c₀ c₁ : Conf k m} {N : ℕ} (h : Reach I c₀ c₁ N) : c₁ ∈ fball I c₀ N := by
  obtain ⟨conf, o, L, hr, h0, hL, hN⟩ := h
  have := run_fball hr L le_rfl
  rwa [h0, hL, hN] at this

/-- **Lower bound for every run.**  If the end of a run is outside the forward ball of radius `n`
around its start, the run has more than `n` moves. -/
theorem run_gt (h : IsRun I conf o L) {n : ℕ} (hn : conf L ∉ fball I (conf 0) n) :
    n < nMoves o L := by
  by_contra hle
  push Not at hle
  exact hn (fball_mono _ hle (run_fball h L le_rfl))

/-- **Pinning.**  A run with `D` moves is, after `j` moves, in `fball c₀ j ∩ bball c₁ (D - j)`. -/
theorem run_pin (h : IsRun I conf o L) {t : ℕ} (ht : t ≤ L) :
    conf t ∈ fball I (conf 0) (nMoves o t) ∧
      conf t ∈ bball I (conf L) (nMoves o L - nMoves o t) :=
  ⟨run_fball h t ht, run_bball h t ht⟩

end Balls

/-! ### Run helpers -/

section Helpers

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The `j`-th move (counting from `0`) of a run with more than `j` moves happens at some time. -/
lemma exists_move_time (o : ℕ → Option (Fin k × Fin m)) {L j : ℕ} (hj : j < nMoves o L) :
    ∃ t < L, nMoves o t = j ∧ o t ≠ none := by
  classical
  have hex : ∃ t, j < nMoves o (t + 1) := by
    rcases L with _ | L
    · simp [nMoves] at hj
    · exact ⟨L, hj⟩
  set t := Nat.find hex with ht
  have h1 : j < nMoves o (t + 1) := Nat.find_spec hex
  have h2 : nMoves o t ≤ j := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]; simp [nMoves]
    · have := Nat.find_min hex (show t - 1 < t by omega)
      rw [show t - 1 + 1 = t by omega] at this
      omega
  have h3 := nMoves_succ o t
  have htL : t < L := by
    by_contra hge
    push Not at hge
    have := nMoves_mono o (show L ≤ t by omega)
    omega
  refine ⟨t, htL, ?_, ?_⟩
  · split_ifs at h3 <;> omega
  · intro hn
    rw [hn] at h3
    simp only [ite_true, add_zero] at h3
    omega

/-- **Crossing.**  If every arc of `I` leaving a state set `P` (of `w`) enters `x`, a token that is
in `P` at `a` and outside at `b` entered `x` in between. -/
lemma cross_entry (h : IsRun I conf o L) {w : Fin k} {x : Fin m} {P : Fin m → Prop}
    (hP : ∀ a b, P a → I.edge a b → ¬ P b → b = x) {a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L)
    (ha : P (conf a w)) (hb : ¬ P (conf b w)) : ∃ t, a ≤ t ∧ t < b ∧ o t = some (w, x) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd ha hb
  | succ b hab ih =>
    by_cases hPb : P (conf b w)
    · have hs := h b (by omega)
      cases hot : o b with
      | none =>
        rw [hot] at hs
        rw [hs] at hb
        exact absurd hPb hb
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot] at hs
        by_cases hiw : i = w
        · rw [hiw] at hs hot
          have e : conf (b + 1) w = s := by rw [hs.2, Function.update_self]
          rw [e] at hb
          have := hP _ _ hPb hs.1.1 hb
          exact ⟨b, hab, by omega, by rw [hot, this]⟩
        · have e : conf (b + 1) w = conf b w := by
            rw [hs.2, Function.update_of_ne (Ne.symm hiw)]
          rw [e] at hb
          exact absurd hPb hb
    · obtain ⟨t, h1, h2, h3⟩ := ih (by omega) hPb
      exact ⟨t, h1, by omega, h3⟩

end Helpers

/-! ### Re-offered doors cost a full lock cycle

Formal form of UB-26 (4).  In a cheapest run, let `u` leave `σ` at `τ` while `s` is a door parked
towards it (the far end `w = owner x` sat on `x = twin s` at `a₀ ≤ τ`, nobody entered `s` during
`[a₀, τ)`, nobody sits on `x` at `τ`).  If `u` later comes back to `σ` and takes `σ → s` at `e`, then
in between `u` itself re-entered `s` (necessarily from another state) **and afterwards** the far end
re-took `x`.  So an abandoned door is re-offered from the same state only after the stale history
was overwritten by a complete cycle of the lock `{s, x}`. -/

section Cycle

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Re-offer needs a lock cycle.** -/
theorem reoffer_cycle (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {u : Fin k} {τ e a₀ : ℕ}
    (hτe : τ < e) (heL : e < L) {a s x : Fin m} (hoτ : o τ = some (u, a))
    (hσ : conf e u = conf τ u) (hoe : o e = some (u, s)) (htw : I.twin s = some x)
    (ha₀ : a₀ ≤ τ) (hw : conf a₀ (I.owner x) = x)
    (hdoor : ∀ t', a₀ ≤ t' → t' < τ → ∀ j y, o t' = some (j, y) → y ≠ s)
    (hfree : ∀ j, conf τ j ≠ x) :
    ∃ t₁, τ ≤ t₁ ∧ t₁ < e ∧ o t₁ = some (u, s) ∧
      ∃ t₂, t₁ < t₂ ∧ t₂ < e ∧ o t₂ = some (I.owner x, x) := by
  have h := hsh.1
  have hret := hsh.retProp
  have hex : ∃ t₁, τ ≤ t₁ ∧ t₁ < e ∧ o t₁ = some (u, s) := by
    by_contra hno
    push Not at hno
    refine no_postpone hI hsh hτe heL hoτ hσ hoe htw ha₀ hw ?_ hfree
    intro t' h1 h2 j y hy hys
    rcases Nat.lt_or_ge t' τ with hlt | hge
    · exact hdoor t' h1 hlt j y hy hys
    · have hju : j = u := by
        rw [← owner_mover h (by omega) hy, hys, owner_mover h heL hoe]
      rw [hju, hys] at hy
      exact hno t' hge h2 hy
  obtain ⟨t₁, h1, h2, h3⟩ := hex
  refine ⟨t₁, h1, h2, h3, ?_⟩
  have ha : conf (t₁ + 1) u = s := conf_succ_mover h (by omega) h3
  have hb : conf (e + 1) u = s := conf_succ_mover h heL hoe
  obtain ⟨t, c1, c2, i, y, hot, hiu, hty⟩ :=
    hret u (t₁ + 1) (e + 1) (by omega) (by rw [ha, hb]) e (by omega) (by omega) s hoe
  rw [ha] at hty
  have hyx : y = x := by
    have := hI _ _ hty
    rw [htw] at this
    exact (Option.some.inj this).symm
  have hte : t ≠ e := by
    intro hte
    rw [hte, hoe] at hot
    exact hiu (Prod.mk.inj (Option.some.inj hot)).1.symm
  have hio : i = I.owner x := by
    have := owner_mover h (by omega) hot
    rw [hyx] at this
    exact this.symm
  refine ⟨t, by omega, by omega, ?_⟩
  rw [hot, hio, hyx]

end Cycle

/-! ### What a re-made choice needs inside its loop

A *re-made choice* (Theorem F's choice change; UB's `remade_shortest`): `z` left `p` at `d'` towards
`a`, is back on `p` at `d`, and now leaves towards `s ≠ a`.  In a cheapest run the loop window
`[d', d]` must contain (A) an entry into the twin of `p` by another token (return property) and
(B) a time at which the owner of `x = twin s` sits on `x`, which (C) it then leaves before `d`
(`shortcut`; otherwise `z` would have taken `s` at `d'`).  So every forced re-made choice is
witnessed by far-end traffic on two locks during the loop: the lock of `p` (the hole `z` released
travels on) and the lock of `s` (a hole is released towards `z`). -/

section Remade

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A token on `x` at `t` and off `x` at `b` leaves `x` by a move in `[t, b)`. -/
lemma exists_exit (h : IsRun I conf o L) {w : Fin k} {x : Fin m} {t b : ℕ} (htb : t ≤ b)
    (hbL : b ≤ L) (ht : conf t w = x) (hb : conf b w ≠ x) :
    ∃ τ, t ≤ τ ∧ τ < b ∧ conf τ w = x ∧ ∃ y, o τ = some (w, y) := by
  induction b, htb using Nat.le_induction with
  | base => exact absurd ht hb
  | succ b hab ih =>
    by_cases hbx : conf b w = x
    · by_cases hm : ∃ y, o b = some (w, y)
      · exact ⟨b, hab, by omega, hbx, hm⟩
      · push Not at hm
        exact absurd (by rw [conf_succ_other h (by omega) hm]; exact hbx) hb
    · obtain ⟨τ, h1, h2, h3⟩ := ih (by omega) hbx
      exact ⟨τ, h1, by omega, h3⟩

/-- **Witnesses of a re-made choice.**  In a cheapest run (owners respected) let `z` leave its state
at `d'`, be back on it at `d > d'` and move to `s` at `d`, with `x = twin s`.  Then in the loop
(A) another token enters the twin of `conf d' z`, and (B) the owner of `x` sits on `x` at some
`t ∈ [d', d]` and (C) leaves `x` at some `τ ∈ [t, d)`. -/
theorem remade_witness (hI : I.SymmTwin) (hsh : IsShortest I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {z : Fin k} {d' d : ℕ}
    (hdd : d' < d) (hdL : d < L) {a s x : Fin m} (ho' : o d' = some (z, a))
    (hp : conf d z = conf d' z) (ho : o d = some (z, s)) (htw : I.twin s = some x) :
    (∃ t, d' ≤ t ∧ t < d ∧ ∃ j y, o t = some (j, y) ∧ j ≠ z ∧
        I.twin y = some (conf d' z)) ∧
      ∃ t, d' ≤ t ∧ t ≤ d ∧ conf t (I.owner x) = x ∧
        ∃ τ, t ≤ τ ∧ τ < d ∧ conf τ (I.owner x) = x ∧ ∃ y, o τ = some (I.owner x, y) := by
  have h := hsh.1
  refine ⟨hsh.retProp z d' d (by omega) hp d' le_rfl hdd a ho', ?_⟩
  obtain ⟨t, h1, h2, j, hjz, hj⟩ := shortcut hI hsh hdd hdL ho' hp ho
  have hjx : conf t j = x := by rw [htw] at hj; exact (Option.some.inj hj).symm
  have hjo : j = I.owner x := by rw [← hjx, hown t (by omega) j]
  have hjx' := hjx
  rw [hjo] at hjx'
  refine ⟨t, h1, h2, hjx', ?_⟩
  have hd : conf d (I.owner x) ≠ x := by
    have hs := h d hdL
    rw [ho] at hs
    have hzo : z ≠ I.owner x := by rw [← hjo]; exact Ne.symm hjz
    intro hx
    exact hs.1.2.2 (I.owner x) (Ne.symm hzo) (by rw [htw, hx])
  obtain ⟨τ, c1, c2, c3, c4⟩ := exists_exit h (show t ≤ d by omega) (by omega) hjx' hd
  exact ⟨τ, c1, c2, c3, c4⟩

end Remade

/-! ### A certified re-offered and declined option

Two tokens.  `u = 0` with states `σ = 0, s = 1, r = 2, σ' = 3` and arcs `σ → s → r → σ`, `σ → σ'`;
`w = 1` with states `z = 4, y = 5, x = 6, w₂ = 7, w₃ = 8, w₄ = 9` and the path
`z → y → x → w₂ → w₃ → w₄`.  Locks `σ ~ y`, `s ~ x`, `σ' ~ w₃` (the other states are free).
Start `(σ, z)`, target `(σ', w₄)`.

`w` needs `u` off `σ` (to enter `y`), off `s` (to enter `x`) and off `σ'` (to pass `w₃`); `σ'` is a
sink of `u`, so `u` enters it last, and the only way off `σ` before is `σ → s`.  Every cheapest run
(9 moves) therefore **takes** `σ → s` first, leaves `s` via `r`, lets `w` enter `x` (overwriting the
history that made `σ → s` a back-move), returns to `σ` and finally, with `x` free again, **declines**
the re-offered option `σ → s` (legal, non-back, non-virgin, along a used arc) for `σ → σ'`. -/

section Reoffer

set_option maxRecDepth 100000

/-- Twin table: `0 ~ 5`, `1 ~ 6`, `3 ~ 8`. -/
def roTw (s : Fin 10) : Option (Fin 10) :=
  ([some 5, some 6, none, some 8, none, some 0, some 1, none, some 3, none] : List _).getD s.val none

/-- The instance. -/
abbrev roI : Inst 2 10 where
  owner := fun s => if s.val < 4 then 0 else 1
  twin := roTw
  edge := fun a b => (a, b) ∈ ([(0, 1), (1, 2), (2, 0), (0, 3), (4, 5), (5, 6), (6, 7), (7, 8),
    (8, 9)] : List (Fin 10 × Fin 10))

instance roCanMove_dec (c : Conf 2 10) (i : Fin 2) (s : Fin 10) :
    Decidable (roI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

/-- Start `(σ, z)`. -/
def roC₀ : Conf 2 10 := ![0, 4]

/-- Target `(σ', w₄)`. -/
def roC₁ : Conf 2 10 := ![3, 9]

/-- A cheapest run. -/
def roRef : ℕ → Fin 2 × Fin 10
  | 0 => (0, 1) | 1 => (1, 5) | 2 => (0, 2) | 3 => (1, 6) | 4 => (0, 0) | 5 => (1, 7)
  | 6 => (1, 8) | 7 => (1, 9) | _ => (0, 3)

theorem ro_symm : roI.SymmTwin := by
  have key : ∀ a b : Fin 10, roTw a = some b → roTw b = some a := by decide
  exact key

theorem ro_legal : ∀ j < 9, roI.CanMove (refConf roC₀ roRef j) (roRef j).1 (roRef j).2 := by
  decide

theorem ro_ref_end : refConf roC₀ roRef 9 = roC₁ := by decide

/-- The target is not within 8 moves (breadth-first search). -/
theorem ro_far : roC₁ ∉ fball roI roC₀ 8 := by decide

/-- After the first move every cheapest run is at `(s, z)`. -/
theorem ro_layer1 : ∀ c ∈ fball roI roC₀ 1, c ∈ bball roI roC₁ 8 → c = ![1, 4] := by decide

/-- Before the last move every cheapest run is at `(σ, w₄)`. -/
theorem ro_layer8 : ∀ c ∈ fball roI roC₀ 8, c ∈ bball roI roC₁ 1 → c = ![0, 9] := by decide

/-- Whenever a cheapest run has `u` on `s`, `w` has not yet entered `x`. -/
theorem ro_layer_s : ∀ j : Fin 10, ∀ c ∈ fball roI roC₀ j.val, c ∈ bball roI roC₁ (9 - j.val) →
    c 0 = 1 → c 1 = 4 ∨ c 1 = 5 := by decide

/-- `w`'s states before `x` are left only into `x`. -/
theorem ro_cross : ∀ a b : Fin 10, (a = 4 ∨ a = 5) → roI.edge a b → ¬ (b = 4 ∨ b = 5) → b = 6 := by
  decide

theorem ro_step1 : ∀ i s, Function.update roC₀ i s = ![1, 4] → i = 0 ∧ s = 1 := by decide

theorem ro_step9 : ∀ i s, Function.update (![0, 9] : Conf 2 10) i s = roC₁ → i = 0 ∧ s = 3 := by
  decide

theorem ro_offer : roI.CanMove ![0, 9] 0 1 := by decide

variable {conf : ℕ → Conf 2 10} {o : ℕ → Option (Fin 2 × Fin 10)} {L : ℕ}

/-- **Exact cheapest distance 9.** -/
theorem ro_len (hs : IsShortest roI conf o L) (h0 : conf 0 = roC₀) (hL : conf L = roC₁) :
    nMoves o L = 9 := by
  have hle := hs.2 9 (by rw [h0, hL, ← ro_ref_end]; exact ref_reach ro_legal)
  have hgt := run_gt hs.1 (n := 8) (by rw [h0, hL]; exact ro_far)
  omega

/-- **Every cheapest run declines a re-offered option.**  There are times `t₁ < t' < t < L` such
that `u` takes `σ → s` at `t₁`, `w` enters `x` at `t'`, and at `t` `u` sits on `σ`, the move
`σ → s` is legal and not a back-move, but `u` moves `σ → σ'` instead. -/
theorem ro_decline (hs : IsShortest roI conf o L) (h0 : conf 0 = roC₀) (hL : conf L = roC₁) :
    ∃ t₁ t' t, t₁ < t' ∧ t' < t ∧ t < L ∧
      conf t₁ 0 = 0 ∧ o t₁ = some (0, 1) ∧ o t' = some (1, 6) ∧
      conf t 0 = 0 ∧ roI.CanMove (conf t) 0 1 ∧ o t = some (0, 3) ∧
      ¬ BackAt roI conf o t 0 1 := by
  have h := hs.1
  have hlen := ro_len hs h0 hL
  have pin : ∀ t ≤ L, conf t ∈ fball roI roC₀ (nMoves o t) ∧
      conf t ∈ bball roI roC₁ (9 - nMoves o t) := by
    intro t ht
    have := run_pin h ht
    rw [h0, hL, hlen] at this
    exact this
  -- the first move
  obtain ⟨t₁, ht₁L, hn₁, hmv₁⟩ := exists_move_time o (L := L) (j := 0) (by omega)
  obtain ⟨⟨i₁, s₁⟩, ho₁⟩ := Option.ne_none_iff_exists'.1 hmv₁
  have hc₁ : conf t₁ = roC₀ := by
    have := (pin t₁ (by omega)).1
    rw [hn₁] at this
    exact Finset.mem_singleton.1 this
  have hn₁' : nMoves o (t₁ + 1) = 1 := by
    have := nMoves_succ o t₁
    simp only [ho₁, reduceCtorEq, ite_false] at this
    omega
  have hc₁' : conf (t₁ + 1) = ![1, 4] := by
    have := pin (t₁ + 1) (by omega)
    rw [hn₁'] at this
    exact ro_layer1 _ this.1 this.2
  have hs₁ := h t₁ ht₁L
  rw [ho₁] at hs₁
  obtain ⟨e1, e2⟩ := ro_step1 i₁ s₁ (by rw [← hc₁, ← hs₁.2, hc₁'])
  subst e1 e2
  -- the last move
  obtain ⟨t, htL, hn, hmv⟩ := exists_move_time o (L := L) (j := 8) (by omega)
  obtain ⟨⟨i, s⟩, ho⟩ := Option.ne_none_iff_exists'.1 hmv
  have hc : conf t = ![0, 9] := by
    have := pin t (by omega)
    rw [hn] at this
    exact ro_layer8 _ this.1 this.2
  have hn' : nMoves o (t + 1) = 9 := by
    have := nMoves_succ o t
    simp only [ho, reduceCtorEq, ite_false] at this
    omega
  have hc' : conf (t + 1) = roC₁ := by
    have := (pin (t + 1) (by omega)).2
    rw [hn'] at this
    exact Finset.mem_singleton.1 this
  have hs₉ := h t htL
  rw [ho] at hs₉
  obtain ⟨e1, e2⟩ := ro_step9 i s (by rw [← hc, ← hs₉.2, hc'])
  subst e1 e2
  have ht₁t : t₁ + 1 ≤ t := by
    by_contra hlt
    push Not at hlt
    have := nMoves_mono o (show t ≤ t₁ by omega)
    omega
  -- `w` enters `x` between
  have hP := ro_cross
  obtain ⟨t', c1, c2, c3⟩ := cross_entry (w := 1) (x := 6) (P := fun b => b = 4 ∨ b = 5) h hP
    ht₁t htL.le (by rw [hc₁']; decide) (by rw [hc]; decide)
  refine ⟨t₁, t', t, by omega, c2, htL, by rw [hc₁]; rfl, ho₁, c3, by rw [hc]; rfl,
    by rw [hc]; exact ro_offer, ho, ?_⟩
  -- not a back-move: whenever `u` sat on `s`, `w` entered `x` afterwards
  rintro ⟨a, hat, hau, hno⟩
  have hpa := pin a (by omega)
  have hw : conf a 1 = 4 ∨ conf a 1 = 5 :=
    ro_layer_s ⟨nMoves o a, by have := nMoves_mono o (show a ≤ L by omega); omega⟩ _
      hpa.1 hpa.2 hau
  obtain ⟨t'', d1, d2, d3⟩ := cross_entry (w := 1) (x := 6) (P := fun b => b = 4 ∨ b = 5) h hP
    hat htL.le hw (by rw [hc]; decide)
  exact hno t'' d1 d2 1 6 d3 rfl

/-- **The used-arc zero-player transfer never applies here.**  No cheapest run from `(σ, z)` to
`(σ', w₄)` is zero-player on the arcs it uses: at the decline time the option `σ → s` is a legal,
non-back move along an arc the run uses (at its first move). -/
theorem ro_not_usedZP (hs : IsShortest roI conf o L) (h0 : conf 0 = roC₀) (hL : conf L = roC₁) :
    ∃ t < L, ¬ SeqAt (usedI roI conf o L) conf o t := by
  obtain ⟨t₁, t', t, h1, h2, htL, hc₁, ho₁, -, hc, hcan, ho, hnb⟩ := ro_decline hs h0 hL
  refine ⟨t, htL, fun hseq => hnb ?_⟩
  have hused : usedArc conf o L (conf t 0) 1 := ⟨t₁, by omega, 0, ho₁, by rw [hc₁, hc]⟩
  exact hseq 0 1 ⟨⟨hcan.1, hused⟩, hcan.2.1, hcan.2.2⟩ (by rw [ho]; simp)

end Reoffer

end Choice
end MX
