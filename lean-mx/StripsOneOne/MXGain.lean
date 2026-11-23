import StripsOneOne.MXReoffer
import StripsOneOne.MXConcurrent

/-!
# Gain of re-made choices across a lock (§47, HD round 14)

Hardness side, round 14.  Question of the round: is there a *relay with gain > 1* — one re-made
choice of a far-end token forcing two re-made choices of `z` in every cheapest run — or is the gain
`≤ 1`?  Answer, in two parts.

**Per lock the gain is additive, and only repeats can multiply it (formal, any MX instance with
symmetric twins).**  A *departure* `Dep z p t s` (`z` on `p` moves to `s ≠ p`); a *re-made choice*
`Remade z p d' d` (consecutive departures from `p` towards different targets); a *repeat*
`Repeat z p d' d` (consecutive departures towards the same target).
* `stay_on`, `last_entry`, `exists_dep`, `dep_le_of_noDep`, `prev_dep` (run helpers).
* **`remade_charge`**: in a cheapest run, for a re-made choice of `z` at `p` (loop `[d', d)`), `p`
  has a twin `p'` owned by another token `w`, and `w` departs `p'` **exactly once** inside the loop
  (the return property gives an entry of `w` into `p'`; `z` back on `p` excludes a second visit).
* **`charge_cases`**: that departure is `w`'s first departure from `p'`, or its previous departure
  from `p'` lies **before** `d'` and the pair is a re-made choice **or a repeat** of `w` at `p'`.
* `card_le_of_charge`, `depT` / `remT` / `repT` (departure, re-made-choice and repeat times),
  **`remade_card`** (`#re-made(z, p) ≤ #departures(w, p')`: the charge is injective, loops of
  consecutive departures are disjoint), **`dep_card`** (`#departures ≤ 1 + #re-made + #repeats`),
  **`remade_gain`**: `R(z, p) ≤ 1 + R(w, p') + Rep(w, p')`, and **`remade_balance`**: on a lock whose
  far end never repeats, `R(z, p) ≤ R(w, p') + 1`.  So a far-end re-made choice feeds at most one
  re-made choice of `z` through one lock (gain 1, plus an additive 1); any multiplicative relay has
  to be paid by *repeats* of the far end (identical departures, i.e. laps), which is where the
  move-by-move charge of HD-26 stops and lap/window arguments (UB-28/29) must take over.

**The additive +1 is attained: a certified gain-2 relay** (`decide` on the balls of `MXReoffer`).
`gnI`, 2 tokens, 8 states: `z` star `P ↔ A, P ↔ S`; `w`: `S' → P' → X → P' → A' → Y`; locks
`P ~ P'`, `A ~ A'`, `S ~ S'`.  `gn_legal`, `gn_ref_end`, `gn_far`, `gn_moves` (the move pattern on
every layer), `gn_len` (every cheapest run from `(P, S')` to `(A, Y)` has exactly 10 moves),
`gn_pattern`, `idx_lt`, `idx_inj`, `gn_move`, and **`gn_relay`**: in every cheapest run `z` departs `P`
exactly three times, towards `A, S, A` (two re-made choices), and `w` departs `P'` exactly twice,
towards `X, A'` (one re-made choice).  It is the `+1` of `remade_gain` on a partner orbit of length
2, so (UB `orbit_shortest`) it cannot be iterated as it stands.

**Verdict (paper, ro/sec47/paths.md HD-27/28).**  "Gain ≤ 1" holds per lock up to `+1 + repeats`
(formal); a multiplicative relay needs repeat departures of the far ends on long partner chains
(UB `orbit_shortest`) — the gear/flower count mechanism, which exists in counts but is not forced
(visibility).  The obstacle for hardness is forcing, not gain.
-/


namespace MX
namespace Gain

open SlideProbe ZeroPlayer Choice

variable {k m : ℕ}

/-! ### Departures, re-made choices, and the lock-level charge -/

section Charge

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- `z` *departs* `p` at `t` towards `s`: it sits on `p` and moves to `s ≠ p`. -/
def Dep (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (p : Fin m) (t : ℕ)
    (s : Fin m) : Prop :=
  conf t z = p ∧ o t = some (z, s) ∧ s ≠ p

/-- No departure of `z` from `p` strictly between `a` and `b`. -/
def NoDep (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (p : Fin m)
    (a b : ℕ) : Prop :=
  ∀ t, a < t → t < b → ∀ y, ¬ Dep conf o z p t y

/-- A *re-made choice* of `z` at `p`: two consecutive departures from `p`, at `d' < d`, towards
different targets. -/
def Remade (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (p : Fin m)
    (d' d : ℕ) : Prop :=
  d' < d ∧ NoDep conf o z p d' d ∧ ∃ a s, Dep conf o z p d' a ∧ Dep conf o z p d s ∧ a ≠ s

/-- A *repeat* of `z` at `p`: two consecutive departures from `p` towards the same target. -/
def Repeat (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (p : Fin m)
    (d' d : ℕ) : Prop :=
  d' < d ∧ NoDep conf o z p d' d ∧ ∃ a, Dep conf o z p d' a ∧ Dep conf o z p d a

/-- Without departures from `p`, a token on `p` stays on `p`. -/
lemma stay_on (h : IsRun I conf o L) {z : Fin k} {p : Fin m} {u v : ℕ} (hv : v ≤ L)
    (hu : conf u z = p) (hno : ∀ t, u ≤ t → t < v → ∀ y, ¬ Dep conf o z p t y) :
    ∀ t, u ≤ t → t ≤ v → conf t z = p := by
  intro t hut htv
  induction t, hut using Nat.le_induction with
  | base => exact hu
  | succ t hut ih =>
    have hp := ih (by omega)
    by_cases hm : ∃ s, o t = some (z, s)
    · obtain ⟨s, hs⟩ := hm
      have e := conf_succ_mover h (by omega) hs
      by_cases hsp : s = p
      · rw [e, hsp]
      · exact absurd ⟨hp, hs, hsp⟩ (hno t hut (by omega) s)
    · push Not at hm
      rw [conf_succ_other h (by omega) hm]
      exact hp

/-- The last entry: a token off `y` at `a` and on `y` at `b` entered `y` at some `e ∈ [a, b)` and
stayed on `y` during `(e, b]`. -/
lemma last_entry (h : IsRun I conf o L) {w : Fin k} {y : Fin m} {a b : ℕ} (hab : a ≤ b)
    (hbL : b ≤ L) (ha : conf a w ≠ y) (hb : conf b w = y) :
    ∃ e, a ≤ e ∧ e < b ∧ o e = some (w, y) ∧ ∀ t, e < t → t ≤ b → conf t w = y := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd hb ha
  | succ b hab ih =>
    by_cases hbw : conf b w = y
    · obtain ⟨e, h1, h2, h3, h4⟩ := ih (by omega) hbw
      refine ⟨e, h1, by omega, h3, fun t ht1 ht2 => ?_⟩
      rcases Nat.lt_or_ge t (b + 1) with hlt | hge
      · exact h4 t ht1 (by omega)
      · rw [show t = b + 1 by omega]; exact hb
    · have hm : ∃ s, o b = some (w, s) := by
        by_contra hno
        push Not at hno
        exact hbw (by rw [← conf_succ_other h (by omega) hno]; exact hb)
      obtain ⟨s, hs⟩ := hm
      have hsy : s = y := (conf_succ_mover h (by omega) hs).symm.trans hb
      refine ⟨b, hab, by omega, by rw [hs, hsy], fun t ht1 ht2 => ?_⟩
      rw [show t = b + 1 by omega]; exact hb

/-- A token on `y` at `t` and off `y` at `b` departs `y` at some `τ ∈ [t, b)`. -/
lemma exists_dep (h : IsRun I conf o L) {w : Fin k} {y : Fin m} {t b : ℕ} (htb : t ≤ b)
    (hbL : b ≤ L) (ht : conf t w = y) (hb : conf b w ≠ y) :
    ∃ τ, t ≤ τ ∧ τ < b ∧ ∃ y', Dep conf o w y τ y' := by
  induction b, htb using Nat.le_induction with
  | base => exact absurd ht hb
  | succ b hab ih =>
    by_cases hbw : conf b w = y
    · have hm : ∃ s, o b = some (w, s) := by
        by_contra hno
        push Not at hno
        exact hb (by rw [conf_succ_other h (by omega) hno]; exact hbw)
      obtain ⟨s, hs⟩ := hm
      have e := conf_succ_mover h (by omega) hs
      exact ⟨b, hab, by omega, s, hbw, hs, fun hsy => hb (by rw [e, hsy])⟩
    · obtain ⟨τ, h1, h2, h3⟩ := ih (by omega) hbw
      exact ⟨τ, h1, by omega, h3⟩

/-- Consecutive departures: a departure before the second end of a re-made choice (or repeat)
lies at or before its first end. -/
lemma dep_le_of_noDep {z : Fin k} {p : Fin m} {d₁ d' d : ℕ} {y : Fin m}
    (hno : NoDep conf o z p d' d) (h1 : Dep conf o z p d₁ y) (h1d : d₁ < d) : d₁ ≤ d' := by
  by_contra hlt
  push Not at hlt
  exact hno d₁ hlt h1d y h1

/-- **The lock-level charge.**  In a cheapest run, let `z` make a re-made choice at `p` (consecutive
departures `d' < d`).  Then `p` has a twin `p'` owned by another token `w`, and `w` departs `p'`
**exactly once** in the loop `[d', d)`. -/
theorem remade_charge (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k} {p : Fin m}
    {d' d : ℕ} (hR : Remade conf o z p d' d) (hdL : d < L) :
    ∃ p', I.twin p = some p' ∧ I.owner p' ≠ z ∧
      ∃ τ, d' ≤ τ ∧ τ < d ∧ (∃ y, Dep conf o (I.owner p') p' τ y) ∧
        ∀ τ₂, d' ≤ τ₂ → τ₂ < d → ∀ y₂, Dep conf o (I.owner p') p' τ₂ y₂ → τ₂ = τ := by
  have h := hsh.1
  obtain ⟨hdd, hno, a, s, ⟨h1, h2, h3⟩, ⟨h4, h5, -⟩, -⟩ := hR
  -- `z` returns to `p` at `r ∈ (d', d)` and stays there
  have ha : conf (d' + 1) z = a := conf_succ_mover h (by omega) h2
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ :=
    last_entry h (show d' + 1 ≤ d by omega) (by omega) (by rw [ha]; exact h3) h4
  have hown : I.owner p = z := owner_mover h (by omega) hr3
  -- the return property: another token enters the twin of `p`
  obtain ⟨e, he1, he2, i, y, hoe, hiz, hty⟩ :=
    hsh.retProp z d' d (by omega) (by rw [h4, h1]) d' le_rfl hdd a h2
  have hpy : I.twin p = some y := by rw [h1] at hty; exact hI _ _ hty
  have hiy : I.owner y = i := owner_mover h (by omega) hoe
  -- the entry precedes the return
  have hzr : ∀ t, r < t → t ≤ d → conf t z = p := hr4
  have her : e < r := by
    rcases Nat.lt_trichotomy e r with hlt | heq | hgt
    · exact hlt
    · exfalso; rw [heq, hr3] at hoe
      exact hiz (Prod.mk.inj (Option.some.inj hoe)).1.symm
    · exfalso
      have hs := h e (by omega)
      rw [hoe] at hs
      exact hs.1.2.2 z (Ne.symm hiz) (by rw [hty, hzr e hgt (by omega), h1])
  have hie : conf (e + 1) i = y := conf_succ_mover h (by omega) hoe
  have hir : conf r i ≠ y := by
    intro hy
    have hs := h r (by omega)
    rw [hr3] at hs
    exact hs.1.2.2 i hiz (by rw [hpy, hy])
  obtain ⟨τ, hτ1, hτ2, y', hdep⟩ := exists_dep h (show e + 1 ≤ r by omega) (by omega) hie hir
  rw [← hiy] at hdep hiz
  refine ⟨y, hpy, hiz, τ, by omega, by omega, ⟨y', hdep⟩, ?_⟩
  -- uniqueness: two departures of `i` from `y` inside the loop are impossible
  have two : ∀ t₁ t₂, d' ≤ t₁ → t₁ < t₂ → t₂ < d → ∀ y₁ y₂,
      Dep conf o (I.owner y) y t₁ y₁ → Dep conf o (I.owner y) y t₂ y₂ → False := by
    rintro t₁ t₂ c1 c2 c3 y₁ y₂ ⟨g1, g2, g3⟩ ⟨g4, -, -⟩
    obtain ⟨t, f1, f2, j, x, hot, hji, htx⟩ :=
      hsh.retProp (I.owner y) t₁ t₂ (by omega) (by rw [g4, g1]) t₁ le_rfl c2 y₁ g2
    rw [g1] at htx
    have hxp : x = p := by
      have := hI _ _ htx
      rw [hty, h1] at this
      exact (Option.some.inj this).symm
    have hjz : j = z := by rw [← owner_mover h (by omega) hot, hxp, hown]
    rw [hxp, hjz] at hot
    -- `z` is on `p` from `t + 1` to `d`
    have hst : ∀ t', t + 1 ≤ t' → t' ≤ d → conf t' z = p :=
      stay_on h (by omega) (conf_succ_mover h (by omega) hot)
        (fun t' q1 q2 y'' => hno t' (by omega) q2 y'')
    have hoff : conf (t₁ + 1) (I.owner y) ≠ y := by
      rw [conf_succ_mover h (by omega) g2]; exact g3
    obtain ⟨e₂, k1, k2, k3, k4⟩ := last_entry h (show t₁ + 1 ≤ t₂ by omega) (by omega) hoff g4
    rcases Nat.lt_trichotomy e₂ t with hlt | heq | hgt
    · have hs := h t (by omega)
      rw [hot] at hs
      exact hs.1.2.2 (I.owner y) hiz
        (by rw [hpy, k4 t hlt (by omega)])
    · rw [heq, hot] at k3
      exact hiz (Prod.mk.inj (Option.some.inj k3)).1.symm
    · have hs := h e₂ (by omega)
      rw [k3] at hs
      exact hs.1.2.2 z (Ne.symm hiz) (by rw [hty, hst e₂ (by omega) (by omega), h1])
  intro τ₂ c1 c2 y₂ hd2
  rcases Nat.lt_trichotomy τ₂ τ with hlt | heq | hgt
  · exact (two τ₂ τ c1 hlt (by omega) y₂ y' hd2 hdep).elim
  · exact heq
  · exact (two τ τ₂ (by omega) hgt c2 y' y₂ hdep hd2).elim

/-- The previous departure: if `w` departed `p` at some time before `τ`, there is a last one `τ'`,
and there is no departure in between. -/
lemma prev_dep {w : Fin k} {p : Fin m} {τ : ℕ} (hex : ∃ t < τ, ∃ y, Dep conf o w p t y) :
    ∃ τ' < τ, NoDep conf o w p τ' τ ∧ ∃ y', Dep conf o w p τ' y' := by
  classical
  set S := (Finset.range τ).filter (fun t => ∃ y, Dep conf o w p t y) with hS
  have hne : S.Nonempty := by
    obtain ⟨t, ht, hy⟩ := hex
    exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hy⟩⟩
  have hmax : S.max' hne ∈ S := Finset.max'_mem S hne
  have hmax' : S.max' hne < τ ∧ ∃ y, Dep conf o w p (S.max' hne) y := by
    have := hmax
    simp only [hS, Finset.mem_filter, Finset.mem_range] at this
    exact this
  replace hmax := hmax'
  refine ⟨S.max' hne, hmax.1, fun t h1 h2 y hy => ?_, hmax.2⟩
  have : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, y, hy⟩
  exact absurd (Finset.le_max' S t this) (by omega)

/-- **Classification of the charge.**  The departure of the far end `w` charged to a re-made
choice of `z` at `p` (`remade_charge`) is `w`'s first departure from `p'`, or its previous departure
from `p'` lies **before** the loop and the pair is a re-made choice or a repeat of `w` at `p'`. -/
theorem charge_cases (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k} {p : Fin m}
    {d' d : ℕ} (hR : Remade conf o z p d' d) (hdL : d < L) :
    ∃ p', I.twin p = some p' ∧ I.owner p' ≠ z ∧
      ∃ τ, d' ≤ τ ∧ τ < d ∧ (∃ y, Dep conf o (I.owner p') p' τ y) ∧
        ((∀ t < τ, ∀ y, ¬ Dep conf o (I.owner p') p' t y) ∨
          ∃ τ' < d', Remade conf o (I.owner p') p' τ' τ ∨ Repeat conf o (I.owner p') p' τ' τ) := by
  obtain ⟨p', hp', hw, τ, h1, h2, ⟨y, hy⟩, huniq⟩ := remade_charge hI hsh hR hdL
  refine ⟨p', hp', hw, τ, h1, h2, ⟨y, hy⟩, ?_⟩
  by_cases hfirst : ∀ t < τ, ∀ y, ¬ Dep conf o (I.owner p') p' t y
  · exact Or.inl hfirst
  · right
    push Not at hfirst
    obtain ⟨τ', hτ', hno, y', hy'⟩ := prev_dep hfirst
    have hτd : τ' < d' := by
      by_contra hge
      push Not at hge
      have := huniq τ' hge (by omega) y' hy'
      omega
    refine ⟨τ', hτd, ?_⟩
    by_cases hyy : y' = y
    · subst hyy
      exact Or.inr ⟨hτ', hno, y', hy', hy⟩
    · exact Or.inl ⟨hτ', hno, y', y, hy', hy, hyy⟩

/-- An abstract charging lemma: an injective relation into `B` bounds `|A|` by `|B|`. -/
lemma card_le_of_charge {A B : Finset ℕ} {P : ℕ → ℕ → Prop}
    (hex : ∀ d ∈ A, ∃ τ ∈ B, P d τ) (hinj : ∀ d₁ d₂ τ, P d₁ τ → P d₂ τ → d₁ = d₂) :
    A.card ≤ B.card := by
  classical
  let f : ℕ → ℕ := fun d => if h : ∃ τ ∈ B, P d τ then Classical.choose h else 0
  have hf : ∀ d ∈ A, f d ∈ B ∧ P d (f d) := by
    intro d hd
    have h := hex d hd
    have e : f d = Classical.choose h := by simp only [f, h, dite_true]
    rw [e]
    exact Classical.choose_spec h
  refine Finset.card_le_card_of_injOn f (fun d hd => (hf d hd).1) ?_
  intro d₁ h₁ d₂ h₂ he
  exact hinj d₁ d₂ (f d₁) (hf d₁ h₁).2 (by rw [he]; exact (hf d₂ h₂).2)

open Classical in
/-- Departure times of `z` from `p` among the first `L` steps. -/
noncomputable def depT (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k)
    (p : Fin m) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun t => ∃ y, Dep conf o z p t y)

open Classical in
/-- Times of re-made choices of `z` at `p` (the second departure). -/
noncomputable def remT (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k)
    (p : Fin m) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun d => ∃ d', Remade conf o z p d' d)

open Classical in
/-- Times of repeats of `z` at `p` (the second departure). -/
noncomputable def repT (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k)
    (p : Fin m) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun d => ∃ d', Repeat conf o z p d' d)

/-- **Lock-level gain ≤ 1 (count form).**  In a cheapest run the re-made choices of `z` at `p` are
at most the departures of the owner of `p' = twin p` from `p'`. -/
theorem remade_card (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k} {p p' : Fin m}
    (htw : I.twin p = some p') :
    (remT conf o z p L).card ≤ (depT conf o (I.owner p') p' L).card := by
  classical
  refine card_le_of_charge (P := fun d τ => ∃ d', Remade conf o z p d' d ∧ d' ≤ τ ∧ τ < d)
    ?_ ?_
  · intro d hd
    simp only [remT, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdL, d', hR⟩ := hd
    obtain ⟨p'', hp'', -, τ, h1, h2, hy, -⟩ := remade_charge hI hsh hR hdL
    have e : p'' = p' := by rw [htw] at hp''; exact (Option.some.inj hp'').symm
    subst e
    refine ⟨τ, ?_, d', hR, h1, h2⟩
    simp only [depT, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hy⟩
  · rintro d₁ d₂ τ ⟨d₁', ⟨-, hno₁, -, s₁, -, hs₁, -⟩, c1, c2⟩ ⟨d₂', ⟨-, hno₂, -, s₂, -, hs₂, -⟩, c3, c4⟩
    rcases Nat.lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · have := dep_le_of_noDep hno₂ hs₁ hlt
      omega
    · exact heq
    · have := dep_le_of_noDep hno₁ hs₂ hgt
      omega

/-- Every departure is the first one, the second end of a re-made choice, or of a repeat. -/
theorem dep_card (w : Fin k) (p : Fin m) :
    (depT conf o w p L).card ≤ 1 + (remT conf o w p L).card + (repT conf o w p L).card := by
  classical
  set F := (depT conf o w p L).filter (fun t => ∀ t' < t, ∀ y, ¬ Dep conf o w p t' y) with hF
  have hF1 : F.card ≤ 1 := by
    refine Finset.card_le_one.2 (fun a ha b hb => ?_)
    rw [hF, Finset.mem_filter] at ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    simp only [depT, Finset.mem_filter] at ha1 hb1
    obtain ⟨-, ya, hya⟩ := ha1
    obtain ⟨-, yb, hyb⟩ := hb1
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hya (hb2 a hlt ya)
    · exact heq
    · exact absurd hyb (ha2 b hgt yb)
  have hsub : depT conf o w p L ⊆ F ∪ (remT conf o w p L ∪ repT conf o w p L) := by
    intro t ht
    by_cases hfirst : ∀ t' < t, ∀ y, ¬ Dep conf o w p t' y
    · exact Finset.mem_union_left _ (by rw [hF, Finset.mem_filter]; exact ⟨ht, hfirst⟩)
    · push Not at hfirst
      obtain ⟨τ', hτ', hno, y', hy'⟩ := prev_dep hfirst
      have ht' := ht
      simp only [depT, Finset.mem_filter, Finset.mem_range] at ht'
      obtain ⟨htL, y, hy⟩ := ht'
      refine Finset.mem_union_right _ ?_
      by_cases hyy : y' = y
      · subst hyy
        refine Finset.mem_union_right _ ?_
        simp only [repT, Finset.mem_filter, Finset.mem_range]
        exact ⟨htL, τ', hτ', hno, y', hy', hy⟩
      · refine Finset.mem_union_left _ ?_
        simp only [remT, Finset.mem_filter, Finset.mem_range]
        exact ⟨htL, τ', hτ', hno, y', y, hy', hy, hyy⟩
  calc (depT conf o w p L).card
      ≤ (F ∪ (remT conf o w p L ∪ repT conf o w p L)).card := Finset.card_le_card hsub
    _ ≤ F.card + (remT conf o w p L ∪ repT conf o w p L).card := Finset.card_union_le _ _
    _ ≤ F.card + ((remT conf o w p L).card + (repT conf o w p L).card) := by
        have := Finset.card_union_le (remT conf o w p L) (repT conf o w p L)
        omega
    _ ≤ 1 + (remT conf o w p L).card + (repT conf o w p L).card := by omega

/-- **Lock-level gain (main form).**  In a cheapest run, through one lock `{p, p'}` the far end
`w = owner p'` feeds at most one re-made choice of `z` at `p` per departure from `p'`:
`R(z, p) ≤ 1 + R(w, p') + Rep(w, p')`.  Any multiplicative gain must come from repeats. -/
theorem remade_gain (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k} {p p' : Fin m}
    (htw : I.twin p = some p') :
    (remT conf o z p L).card ≤
      1 + (remT conf o (I.owner p') p' L).card + (repT conf o (I.owner p') p' L).card :=
  (remade_card hI hsh htw).trans (dep_card _ _)

/-- **Repeat-free locks conserve re-made choices.**  If the far end never repeats a departure from
`p'`, the re-made choices of `z` at `p` exceed those of the far end at `p'` by at most one. -/
theorem remade_balance (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k}
    {p p' : Fin m} (htw : I.twin p = some p') (hrep : repT conf o (I.owner p') p' L = ∅) :
    (remT conf o z p L).card ≤ (remT conf o (I.owner p') p' L).card + 1 := by
  have := remade_gain hI hsh (z := z) htw
  rw [hrep, Finset.card_empty] at this
  omega

end Charge

/-! ### A certified gain-2 relay

Two tokens.  `z = 0` with states `P = 0, A = 1, S = 2` (star `P ↔ A`, `P ↔ S`); `w = 1` with states
`S' = 3, P' = 4, X = 5, A' = 6, Y = 7` and arcs `S' → P' → X → P' → A' → Y`; locks `P ~ P'`,
`A ~ A'`, `S ~ S'`.  Start `(P, S')`, target `(A, Y)`.  `w` must pass `P'` and `A'`; `z` on `A`
blocks `A'` and can only retreat through `P`, so `w` steps aside to `X`, `z` retreats to `P`, then
leaves `P` again towards `S` (towards `A` would block `A'` again), `w` passes, and `z` returns to `A`:
`z` departs `P` towards `A, S, A`, `w` departs `P'` towards `X, A'`. -/

section Gadget

set_option maxRecDepth 100000

/-- Twin table: `0 ~ 4`, `1 ~ 6`, `2 ~ 3`. -/
def gnTw (s : Fin 8) : Option (Fin 8) :=
  ([some 4, some 6, some 3, some 2, some 0, none, some 1, none] : List _).getD s.val none

/-- The instance. -/
abbrev gnI : Inst 2 8 where
  owner := fun s => if s.val < 3 then 0 else 1
  twin := gnTw
  edge := fun a b => (a, b) ∈ ([(0, 1), (1, 0), (0, 2), (2, 0), (3, 4), (4, 5), (5, 4), (4, 6),
    (6, 7)] : List (Fin 8 × Fin 8))

instance gnCanMove_dec (c : Conf 2 8) (i : Fin 2) (s : Fin 8) :
    Decidable (gnI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

/-- Start `(P, S')`. -/
def gnC₀ : Conf 2 8 := ![0, 3]

/-- Target `(A, Y)`. -/
def gnC₁ : Conf 2 8 := ![1, 7]

/-- A cheapest run. -/
def gnRef : ℕ → Fin 2 × Fin 8
  | 0 => (0, 1) | 1 => (1, 4) | 2 => (1, 5) | 3 => (0, 0) | 4 => (0, 2) | 5 => (1, 4)
  | 6 => (1, 6) | 7 => (0, 0) | 8 => (1, 7) | _ => (0, 1)

theorem gn_legal : ∀ j < 10, gnI.CanMove (refConf gnC₀ gnRef j) (gnRef j).1 (gnRef j).2 := by
  decide

theorem gn_ref_end : refConf gnC₀ gnRef 10 = gnC₁ := by decide

/-- The target is not within 9 moves (breadth-first search). -/
theorem gn_far : gnC₁ ∉ fball gnI gnC₀ 9 := by decide

/-- The move pattern of every cheapest run (checked on the balls): `z` departs `P` exactly at
move indices `0, 4, 9` (towards `A, S, A`), `w` departs `P'` exactly at indices `2, 6` (towards
`X, A'`). -/
def GnP (j : ℕ) (c : Conf 2 8) (i : Fin 2) (s : Fin 8) : Prop :=
  ((i = 0 ∧ c 0 = 0) ↔ (j = 0 ∨ j = 4 ∨ j = 9)) ∧ (j = 4 → s = 2) ∧ (j = 0 ∨ j = 9 → s = 1) ∧
    ((i = 1 ∧ c 1 = 4) ↔ (j = 2 ∨ j = 6)) ∧ (j = 2 → s = 5) ∧ (j = 6 → s = 6)

instance (j : ℕ) (c : Conf 2 8) (i : Fin 2) (s : Fin 8) : Decidable (GnP j c i s) := by
  unfold GnP; infer_instance

theorem gn_moves : ∀ j : Fin 10, ∀ c ∈ fball gnI gnC₀ j.val, c ∈ bball gnI gnC₁ (10 - j.val) →
    ∀ i s, gnI.CanMove c i s → Function.update c i s ∈ bball gnI gnC₁ (10 - (j.val + 1)) →
      GnP j.val c i s := by
  decide

variable {conf : ℕ → Conf 2 8} {o : ℕ → Option (Fin 2 × Fin 8)} {L : ℕ}

theorem gn_len (hs : IsShortest gnI conf o L) (h0 : conf 0 = gnC₀) (hL : conf L = gnC₁) :
    nMoves o L = 10 := by
  have hle := hs.2 10 (by rw [h0, hL, ← gn_ref_end]; exact ref_reach gn_legal)
  have hgt := run_gt hs.1 (n := 9) (by rw [h0, hL]; exact gn_far)
  omega

/-- Every move of a cheapest run satisfies the pattern `GnP` at its index. -/
theorem gn_pattern (hs : IsShortest gnI conf o L) (h0 : conf 0 = gnC₀) (hL : conf L = gnC₁)
    {t : ℕ} (htL : t < L) {i : Fin 2} {s : Fin 8} (hot : o t = some (i, s)) :
    nMoves o t < 10 ∧ GnP (nMoves o t) (conf t) i s := by
  have h := hs.1
  have hlen := gn_len hs h0 hL
  have hn : nMoves o (t + 1) = nMoves o t + 1 := by
    have := nMoves_succ o t
    simp only [hot, reduceCtorEq, ite_false] at this
    exact this
  have hlt : nMoves o t < 10 := by
    have := nMoves_mono o (show t + 1 ≤ L by omega)
    omega
  have p1 := run_pin h htL.le
  have p2 := (run_pin h (show t + 1 ≤ L by omega)).2
  rw [h0, hL, hlen] at p1
  rw [hL, hlen, hn] at p2
  have hst := h t htL
  rw [hot] at hst
  rw [hst.2] at p2
  exact ⟨hlt, gn_moves ⟨nMoves o t, hlt⟩ _ p1.1 p1.2 i s hst.1 p2⟩

/-- Moves of different indices happen at different times, in order. -/
lemma idx_lt {t t' : ℕ} (htt : t < t') (hm : o t ≠ none) : nMoves o t < nMoves o t' := by
  have := nMoves_succ o t
  simp only [hm, ite_false] at this
  have := nMoves_mono o (show t + 1 ≤ t' by omega)
  omega

lemma idx_inj {t t' : ℕ} (hm : o t ≠ none) (hm' : o t' ≠ none) (he : nMoves o t = nMoves o t') :
    t = t' := by
  rcases Nat.lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd he (Nat.ne_of_lt (idx_lt hlt hm))
  · exact heq
  · exact absurd he.symm (Nat.ne_of_lt (idx_lt hgt hm'))

/-- The `j`-th move of a cheapest run, `j < 10`. -/
lemma gn_move (hs : IsShortest gnI conf o L) (h0 : conf 0 = gnC₀) (hL : conf L = gnC₁) (j : ℕ)
    (hj : j < 10) : ∃ t < L, nMoves o t = j ∧ ∃ i s, o t = some (i, s) ∧ GnP j (conf t) i s := by
  obtain ⟨t, htL, hn, hm⟩ := exists_move_time o (L := L) (j := j) (by rw [gn_len hs h0 hL]; exact hj)
  obtain ⟨⟨i, s⟩, ho⟩ := Option.ne_none_iff_exists'.1 hm
  have := (gn_pattern hs h0 hL htL ho).2
  rw [hn] at this
  exact ⟨t, htL, hn, i, s, ho, this⟩

/-- **A certified gain-2 relay (in re-made choices).**  In every cheapest run of `gnI` from
`(P, S')` to `(A, Y)` (exactly 10 moves), `z` departs `P` exactly three times, towards `A`, `S`, `A`
(two re-made choices), and `w` departs `P'` exactly twice, towards `X`, `A'` (one re-made choice). -/
theorem gn_relay (hs : IsShortest gnI conf o L) (h0 : conf 0 = gnC₀) (hL : conf L = gnC₁) :
    nMoves o L = 10 ∧
    (∃ d₀ d₁ d₂, d₂ < L ∧ Remade conf o 0 0 d₀ d₁ ∧ Remade conf o 0 0 d₁ d₂ ∧
      Dep conf o 0 0 d₀ 1 ∧ Dep conf o 0 0 d₁ 2 ∧ Dep conf o 0 0 d₂ 1 ∧
      ∀ t < L, ∀ y, Dep conf o 0 0 t y → t = d₀ ∨ t = d₁ ∨ t = d₂) ∧
    (∃ e₀ e₁, e₁ < L ∧ Remade conf o 1 4 e₀ e₁ ∧ Dep conf o 1 4 e₀ 5 ∧ Dep conf o 1 4 e₁ 6 ∧
      ∀ t < L, ∀ y, Dep conf o 1 4 t y → t = e₀ ∨ t = e₁) := by
  have hlen := gn_len hs h0 hL
  -- a departure of `z` from `P` happens at index 0, 4 or 9; of `w` from `P'` at index 2 or 6
  have depZ : ∀ t < L, ∀ y, Dep conf o 0 0 t y →
      nMoves o t = 0 ∨ nMoves o t = 4 ∨ nMoves o t = 9 := by
    rintro t htL y ⟨h1, h2, -⟩
    exact ((gn_pattern hs h0 hL htL h2).2.1).1 ⟨rfl, h1⟩
  have depW : ∀ t < L, ∀ y, Dep conf o 1 4 t y → nMoves o t = 2 ∨ nMoves o t = 6 := by
    rintro t htL y ⟨h1, h2, -⟩
    exact ((gn_pattern hs h0 hL htL h2).2.2.2.2.1).1 ⟨rfl, h1⟩
  -- the moves of indices 0, 4, 9 (z) and 2, 6 (w)
  have getZ : ∀ j, (j = 0 ∨ j = 4 ∨ j = 9) → ∃ t < L, nMoves o t = j ∧ o t ≠ none ∧
      ∃ s, Dep conf o 0 0 t s ∧ (j = 4 → s = 2) ∧ (j = 0 ∨ j = 9 → s = 1) := by
    intro j hj
    obtain ⟨t, htL, hn, i, s, ho, hP⟩ := gn_move hs h0 hL j (by omega)
    obtain ⟨hi, hc⟩ := hP.1.2 hj
    subst hi
    refine ⟨t, htL, hn, by rw [ho]; simp, s, ⟨hc, ho, ?_⟩, hP.2.1, hP.2.2.1⟩
    have h := hs.1 t htL
    rw [ho] at h
    intro hsp
    rw [hsp, ← hc] at h
    exact absurd h.1.1 (by revert hc; generalize conf t 0 = c; decide +revert)
  have getW : ∀ j, (j = 2 ∨ j = 6) → ∃ t < L, nMoves o t = j ∧ o t ≠ none ∧
      ∃ s, Dep conf o 1 4 t s ∧ (j = 2 → s = 5) ∧ (j = 6 → s = 6) := by
    intro j hj
    obtain ⟨t, htL, hn, i, s, ho, hP⟩ := gn_move hs h0 hL j (by omega)
    obtain ⟨hi, hc⟩ := hP.2.2.2.1.2 hj
    subst hi
    refine ⟨t, htL, hn, by rw [ho]; simp, s, ⟨hc, ho, ?_⟩, hP.2.2.2.2.1, hP.2.2.2.2.2⟩
    have h := hs.1 t htL
    rw [ho] at h
    intro hsp
    rw [hsp, ← hc] at h
    exact absurd h.1.1 (by revert hc; generalize conf t 1 = c; decide +revert)
  obtain ⟨d₀, hd₀L, hn₀, hm₀, s₀, hD₀, -, hs₀⟩ := getZ 0 (by omega)
  obtain ⟨d₁, hd₁L, hn₁, hm₁, s₁, hD₁, hs₁, -⟩ := getZ 4 (by omega)
  obtain ⟨d₂, hd₂L, hn₂, hm₂, s₂, hD₂, -, hs₂⟩ := getZ 9 (by omega)
  obtain ⟨e₀, he₀L, hm₀', hmm₀, y₀, hE₀, hy₀, -⟩ := getW 2 (by omega)
  obtain ⟨e₁, he₁L, hm₁', hmm₁, y₁, hE₁, -, hy₁⟩ := getW 6 (by omega)
  have s₀e := hs₀ (Or.inl rfl)
  have s₁e := hs₁ rfl
  have s₂e := hs₂ (Or.inr rfl)
  have y₀e := hy₀ rfl
  have y₁e := hy₁ rfl
  subst s₀e s₁e s₂e y₀e y₁e
  -- order of the times from the order of the indices
  have ord : ∀ t t', o t ≠ none → o t' ≠ none → nMoves o t < nMoves o t' → t < t' := by
    intro t t' hm hm' hlt
    rcases Nat.lt_or_ge t t' with h | h
    · exact h
    · rcases Nat.eq_or_lt_of_le h with h | h
      · rw [h] at hlt; omega
      · have := idx_lt h hm'; omega
  have o01 := ord d₀ d₁ hm₀ hm₁ (by omega)
  have o12 := ord d₁ d₂ hm₁ hm₂ (by omega)
  have o' := ord e₀ e₁ hmm₀ hmm₁ (by omega)
  have mvZ : ∀ t y, Dep conf o 0 0 t y → o t ≠ none := by
    rintro t y ⟨-, h, -⟩; rw [h]; simp
  have mvW : ∀ t y, Dep conf o 1 4 t y → o t ≠ none := by
    rintro t y ⟨-, h, -⟩; rw [h]; simp
  -- uniqueness of the departure times
  have uZ : ∀ t < L, ∀ y, Dep conf o 0 0 t y → t = d₀ ∨ t = d₁ ∨ t = d₂ := by
    intro t htL y hD
    rcases depZ t htL y hD with h | h | h
    · exact Or.inl (idx_inj (mvZ t y hD) hm₀ (by omega))
    · exact Or.inr (Or.inl (idx_inj (mvZ t y hD) hm₁ (by omega)))
    · exact Or.inr (Or.inr (idx_inj (mvZ t y hD) hm₂ (by omega)))
  have uW : ∀ t < L, ∀ y, Dep conf o 1 4 t y → t = e₀ ∨ t = e₁ := by
    intro t htL y hD
    rcases depW t htL y hD with h | h
    · exact Or.inl (idx_inj (mvW t y hD) hmm₀ (by omega))
    · exact Or.inr (idx_inj (mvW t y hD) hmm₁ (by omega))
  refine ⟨hlen, ⟨d₀, d₁, d₂, hd₂L, ⟨o01, ?_, 1, 2, hD₀, hD₁, by decide⟩,
    ⟨o12, ?_, 2, 1, hD₁, hD₂, by decide⟩, hD₀, hD₁, hD₂, uZ⟩,
    ⟨e₀, e₁, he₁L, ⟨o', ?_, 5, 6, hE₀, hE₁, by decide⟩, hE₀, hE₁, uW⟩⟩
  · intro t h1 h2 y hD
    rcases uZ t (by omega) y hD with h | h | h <;> omega
  · intro t h1 h2 y hD
    rcases uZ t (by omega) y hD with h | h | h <;> omega
  · intro t h1 h2 y hD
    rcases uW t (by omega) y hD with h | h <;> omega

end Gadget

end Gain
end MX
