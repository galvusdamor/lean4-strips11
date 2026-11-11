/-
  THE GATE-REALISATION LEMMA FOR THE ENGINE FAMILY (swarm smwca1w0a, member m2).

  `M1Hub.hub_lower` is conditional on the greedy emitter phase of the hub word `l` of a plan
  reaching `0` (`(phGo hubNone l L 0).1 = 0`).  This file discharges that hypothesis for the hub
  word of an ARBITRARY solving plan of `engTask L`, which makes the engine profile law

      7 + 8*(L/2)  <=  wcnt π (Sum.inl 4)      for EVERY solving plan π, every L

  unconditional (with `M1Plan.plan_cost` the matching upper side).

  Part 1 (sections 1-4 here) is the pure combinatorics of the greedy fold over hub states;
  Part 2 extracts the hub word and the emission schedule from a plan.
-/
import Mathlib
import Strips11.M1Hub
import Strips11.M1Class

set_option maxRecDepth 100000

namespace Strips11
namespace M1Gate

open M10Engine M1Hub

/-! ## 1. The hub-state sequence of a hub word, and the greedy fold over it -/

/-- The hub states visited by the hub word `l` from `h`: `[h, hstep h a₁, …]` (length `|l|+1`). -/
def hseq (h : Hub) : List HA → List Hub
  | [] => [h]
  | a :: l => h :: hseq (hstep h a) l

@[simp] theorem hseq_nil (h : Hub) : hseq h [] = [h] := rfl

theorem hseq_cons (h : Hub) (a : HA) (l : List HA) :
    hseq h (a :: l) = h :: hseq (hstep h a) l := rfl

theorem hseq_length (h : Hub) : ∀ (l : List HA), (hseq h l).length = l.length + 1
  | [] => rfl
  | a :: l => by
      simp only [hseq_cons, List.length_cons, hseq_length (hstep h a) l]

/-- The greedy discharge fold over a list of hub states. -/
def gfold (H : List Hub) (q : ℕ × ℕ) : ℕ × ℕ := H.foldl (fun q h => advM h q.1 q.2) q

@[simp] theorem gfold_nil (q : ℕ × ℕ) : gfold [] q = q := rfl

theorem gfold_cons (h : Hub) (H : List Hub) (q : ℕ × ℕ) :
    gfold (h :: H) q = gfold H (advM h q.1 q.2) := rfl

theorem gfold_append (H₁ H₂ : List Hub) (q : ℕ × ℕ) :
    gfold (H₁ ++ H₂) q = gfold H₂ (gfold H₁ q) := List.foldl_append

/-- `phGo` is the greedy fold over the hub-state sequence. -/
theorem phGo_eq_gfold (h : Hub) : ∀ (l : List HA) (m s : ℕ),
    phGo h l m s = gfold (hseq h l) (m, s)
  | [], m, s => rfl
  | a :: l, m, s => by
      rw [show phGo h (a :: l) m s
            = phGo (hstep h a) l (advM h m s).1 (advM h m s).2 from rfl,
        phGo_eq_gfold (hstep h a) l (advM h m s).1 (advM h m s).2]
      rfl

/-! ## 2. Elementary facts about the greedy discharge `advM` -/

theorem flip_le_one (s : ℕ) : M1Hub.flip s ≤ 1 := by unfold M1Hub.flip; split <;> omega

theorem flip_eq (s : ℕ) (hs : s ≤ 1) : M1Hub.flip s = 1 - s := by
  unfold M1Hub.flip; split <;> omega

theorem mod2_a (L m q : ℕ) (hq : q ≤ m) (hm : m ≤ L) :
    ((L - m) % 2 + (m - q)) % 2 = (L - q) % 2 := by omega

theorem mod2_b (s m q : ℕ) (hs : s ≤ 1) (hq : q ≤ m) :
    ((1 - s) + (m - q)) % 2 = (s + (m + 1 - q)) % 2 := by
  have h : s = 0 ∨ s = 1 := by omega
  rcases h with h | h <;> subst h <;> omega

theorem advM_zero (h : Hub) (s : ℕ) : advM h 0 s = (0, s) := rfl

theorem advM_succ (h : Hub) (m s : ℕ) :
    advM h (m + 1) s = if gateOK h s then advM h m (M1Hub.flip s) else (m + 1, s) := rfl

theorem advM_le (h : Hub) : ∀ (m s : ℕ), (advM h m s).1 ≤ m
  | 0, s => Nat.zero_le _
  | (m + 1), s => by
      have ih := advM_le h m (M1Hub.flip s)
      rw [advM_succ]
      by_cases hg : gateOK h s = true
      · rw [if_pos hg]; omega
      · rw [if_neg hg]

theorem advM_lt (h : Hub) : ∀ (m s : ℕ), gateOK h s = true → 0 < m → (advM h m s).1 < m
  | 0, s, _, h0 => absurd h0 (by omega)
  | (m + 1), s, hg, _ => by
      have ih := advM_le h m (M1Hub.flip s)
      rw [advM_succ]
      by_cases hg2 : gateOK h s = true
      · rw [if_pos hg2]; omega
      · exact absurd hg hg2

theorem advM_lt' (h : Hub) (m s : ℕ) (hg : gateOK h s = true) (hm : 0 < m) :
    (advM h m s).1 ≤ m - 1 := by
  have h1 := advM_lt h m s hg hm
  omega

theorem advM_not_gate (h : Hub) (m s : ℕ) (hg : gateOK h s = false) : advM h m s = (m, s) := by
  cases m with
  | zero => rfl
  | succ m =>
      rw [advM_succ]
      by_cases hg2 : gateOK h s = true
      · rw [hg] at hg2; exact absurd hg2 (by simp)
      · rw [if_neg hg2]

theorem advM_s_le (h : Hub) : ∀ (m s : ℕ), s ≤ 1 → (advM h m s).2 ≤ 1
  | 0, s, hs => hs
  | (m + 1), s, hs => by
      have ih := advM_s_le h m (M1Hub.flip s) (flip_le_one s)
      rw [advM_succ]
      by_cases hg : gateOK h s = true
      · rw [if_pos hg]; exact ih
      · rw [if_neg hg]; omega

/-! ## 3. The phase invariant: the phase is `(#discharged) mod 2` -/

/-- Phase bookkeeping for a pending pair `(m, s)` relative to `L` requirements: `m ≤ L`, `s ≤ 1`,
and if `m > 0` then `s ≡ L - m (mod 2)`. -/
def OKq (L : ℕ) (q : ℕ × ℕ) : Prop :=
  q.1 ≤ L ∧ q.2 ≤ 1 ∧ (q.1 = 0 ∨ q.2 = (L - q.1) % 2)

theorem OKq_init (L : ℕ) : OKq L (L, 0) := ⟨le_rfl, by omega, Or.inr (by simp)⟩

/-- One step of the greedy discharge preserves the phase invariant's shape. -/
theorem advM_phase (h : Hub) : ∀ (m s : ℕ), s ≤ 1 →
    (advM h m s).1 = 0 ∨ (advM h m s).2 = (s + (m - (advM h m s).1)) % 2
  | 0, s, hs => Or.inl rfl
  | (m + 1), s, hs => by
      have hle := advM_le h m (M1Hub.flip s)
      have ih := advM_phase h m (M1Hub.flip s) (flip_le_one s)
      rw [advM_succ]
      by_cases hg : gateOK h s = true
      · rw [if_pos hg]
        rcases ih with h0 | hph
        · exact Or.inl h0
        · refine Or.inr ?_
          rw [hph, flip_eq s hs]
          exact mod2_b s m _ hs (advM_le h m (1 - s))
      · rw [if_neg hg]
        refine Or.inr ?_
        have hz : m + 1 - (m + 1) = 0 := by omega
        rw [hz, Nat.add_zero]
        omega

theorem advM_OKq (h : Hub) {L : ℕ} (m s : ℕ) (hq : OKq L (m, s)) : OKq L (advM h m s) := by
  obtain ⟨h1, h2, h3⟩ := hq
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [advM_zero]
    exact ⟨by omega, h2, by rcases h3 with h | h <;> [exact Or.inl rfl; exact Or.inr h]⟩
  · have hph := advM_phase h m s h2
    have hle := advM_le h m s
    have hse := advM_s_le h m s h2
    refine ⟨by omega, hse, ?_⟩
    rcases hph with h0 | hph
    · exact Or.inl h0
    · refine Or.inr ?_
      rw [hph]
      have h3' : s = (L - m) % 2 := h3.resolve_left (by omega)
      rw [h3']
      exact mod2_a L m _ (advM_le h m ((L - m) % 2)) h1

theorem gfold_OKq (H : List Hub) {L : ℕ} (q : ℕ × ℕ) (hq : OKq L q) :
    OKq L (gfold H q) := by
  induction H generalizing q with
  | nil => exact hq
  | cons h H ih => rw [gfold_cons]; exact ih _ (advM_OKq h q.1 q.2 hq)

theorem gfold_m_le' (H : List Hub) (q : ℕ × ℕ) : (gfold H q).1 ≤ q.1 := by
  induction H generalizing q with
  | nil => exact le_rfl
  | cons h H ih =>
      rw [gfold_cons]
      exact le_trans (ih _) (advM_le h _ _)

theorem gfold_m_le (H₁ H₂ : List Hub) (q : ℕ × ℕ) : (gfold (H₁ ++ H₂) q).1 ≤ (gfold H₁ q).1 := by
  rw [gfold_append]
  exact gfold_m_le' H₂ (gfold H₁ q)

/-! ## 4. The clearing lemma: a monotone schedule of gate opportunities clears `L` requirements -/

theorem take_succ_get {α : Type*} {H : List α} {j : ℕ} (hj : j < H.length) :
    H.take (j + 1) = H.take j ++ [H[j]'hj] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  rfl

theorem gfold_succ_take {H : List Hub} {j : ℕ} (hj : j < H.length) (q : ℕ × ℕ) :
    gfold (H.take (j + 1)) q = advM (H[j]'hj) (gfold (H.take j) q).1 (gfold (H.take j) q).2 := by
  rw [take_succ_get hj, gfold_append]
  rfl

theorem take_take' {α : Type*} (l : List α) (j j' : ℕ) (h : j ≤ j') :
    (l.take j').take j = l.take j := by
  rw [List.take_take, Nat.min_eq_left h]

theorem gfold_m_mono {H : List Hub} {j j' : ℕ} (hjj : j ≤ j') (q : ℕ × ℕ) :
    (gfold (H.take j') q).1 ≤ (gfold (H.take j) q).1 := by
  have h : H.take j' = H.take j ++ (H.take j').drop j := by
    conv_lhs => rw [← List.take_append_drop j (H.take j')]
    rw [take_take' _ _ _ hjj]
  conv_lhs => rw [h]
  exact gfold_m_le _ _ q

/-- The greedy discharge leaves the phase in a "stuck" configuration whenever requirements remain. -/
theorem advM_stuck (h : Hub) : ∀ (m s : ℕ), (advM h m s).1 ≠ 0 → gateOK h (advM h m s).2 = false
  | 0, s, h0 => absurd rfl h0
  | (m + 1), s, h0 => by
      rw [advM_succ] at h0 ⊢
      by_cases hg : gateOK h s = true
      · rw [if_pos hg] at h0 ⊢
        exact advM_stuck h m (M1Hub.flip s) h0
      · rw [if_neg hg] at h0 ⊢
        cases hb : gateOK h s with
        | true => exact absurd hb hg
        | false => rfl

/-- One step of the clearing induction: if the processing of state `j` leaves at most `L - k`
requirements outstanding and state `j` itself offers the gate of requirement `k`, then it leaves at
most `L - (k+1)` outstanding. -/
theorem clear_here (H : List Hub) (L k j : ℕ) (hj : j < H.length)
    (hgate : gateOK (H[j]'hj) (k % 2) = true) (hk : k < L)
    (hpre : (gfold (H.take (j + 1)) (L, 0)).1 ≤ L - k) :
    (gfold (H.take (j + 1)) (L, 0)).1 ≤ L - (k + 1) := by
  rw [gfold_succ_take hj] at hpre ⊢
  have hOK := gfold_OKq (H.take (j + 1)) (L, 0) (OKq_init L)
  rw [gfold_succ_take hj] at hOK
  by_contra hcon
  push Not at hcon
  have hm0 : (advM (H[j]'hj) (gfold (H.take j) (L, 0)).1 (gfold (H.take j) (L, 0)).2).1 ≠ 0 := by omega
  have hst := advM_stuck (H[j]'hj) _ _ hm0
  have hph : (advM (H[j]'hj) (gfold (H.take j) (L, 0)).1
      (gfold (H.take j) (L, 0)).2).2 = k % 2 := by
    rcases hOK.2.2 with h0 | hph
    · exact absurd h0 hm0
    · rw [hph]
      have hsub : L - (advM (H[j]'hj) (gfold (H.take j) (L, 0)).1
          (gfold (H.take j) (L, 0)).2).1 = k := by omega
      rw [hsub]
  rw [hph] at hst
  rw [hst] at hgate
  exact absurd hgate (by simp)

/-- **Clearing lemma.**  If the hub-state sequence `H` offers, at nondecreasing state indices
`p 0 ≤ p 1 ≤ … ≤ p (L-1)`, the gates `P, M, P, M, …` needed by the `L` emitters, then the greedy
phase fold starting with all `L` requirements outstanding clears them all. -/
theorem gfold_clears (H : List Hub) (L : ℕ) (p : Fin L → ℕ) (hp : ∀ k, p k < H.length)
    (hmono : ∀ k k' : Fin L, k ≤ k' → p k ≤ p k')
    (hgate : ∀ k : Fin L, gateOK (H[p k]'(hp k)) (k.val % 2) = true) (hL : 0 < L) :
    (gfold H (L, 0)).1 = 0 := by
  have key : ∀ kk : ℕ, ∀ (hk : kk < L),
      (gfold (H.take (p ⟨kk, hk⟩ + 1)) (L, 0)).1 ≤ L - (kk + 1) := by
    intro kk
    induction kk with
    | zero =>
        intro hk
        have hOK := gfold_OKq (H.take (p ⟨0, hk⟩ + 1)) (L, 0) (OKq_init L)
        exact clear_here H L 0 (p ⟨0, hk⟩) (hp _) (hgate ⟨0, hk⟩) hk (by simpa using hOK.1)
    | succ kk ih =>
        intro hk
        have hprev := ih (by omega)
        have hmono1 : (⟨kk, by omega⟩ : Fin L) ≤ ⟨kk + 1, hk⟩ := Fin.mk_le_mk.2 (by omega)
        have hmono2 : (gfold (H.take (p ⟨kk + 1, hk⟩ + 1)) (L, 0)).1
            ≤ (gfold (H.take (p ⟨kk, by omega⟩ + 1)) (L, 0)).1 :=
          gfold_m_mono (by have := hmono _ _ hmono1; omega) (L, 0)
        exact clear_here H L (kk + 1) (p ⟨kk + 1, hk⟩) (hp _) (hgate ⟨kk + 1, hk⟩) hk (by omega)
  have hlast := key (L - 1) (by omega)
  have hfin : (gfold H (L, 0)).1 ≤ (gfold (H.take (p ⟨L - 1, by omega⟩ + 1)) (L, 0)).1 := by
    have hfull : (gfold (H.take H.length) (L, 0)).1 = (gfold H (L, 0)).1 := by
      rw [List.take_length]
    rw [← hfull]
    exact gfold_m_mono (H := H) (j := p ⟨L - 1, by omega⟩ + 1) (j' := H.length)
      (by have := hp ⟨L - 1, by omega⟩; omega) (L, 0)
  omega

/-! ## 5. The hub word of a plan -/

/-- The hub action underlying `a`, if both of its literals are hub literals. -/
def hubOf (a : Action (V L)) : Option HA :=
  match a.pre.var, a.eff.var with
  | Sum.inl i, Sum.inl j => some ⟨i, a.pre.val, j, a.eff.val⟩
  | _, _ => none

@[simp] theorem hubOf_hAct (p : HA) : hubOf (L := L) (hAct p) = some p := rfl

theorem hubOf_emitP (hL : 0 < L) : hubOf (L := L) (emitP hL) = none := rfl

theorem hubOf_emitM (hL : 0 < L) : hubOf (L := L) (emitM hL) = none := rfl

theorem hubOf_tAct (i : Fin L) (b : Bool) (j : Fin L) (c : Bool) :
    hubOf (L := L) (tAct i b j c) = none := rfl

theorem eq_hAct_of_hubOf {a : Action (V L)} {p : HA} (h : hubOf a = some p) : a = hAct p := by
  obtain ⟨⟨i, b⟩, ⟨j, c⟩⟩ := a
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          simp only [hubOf, Option.some.injEq] at h
          rw [← h]
          rfl
      | inr j => simp [hubOf] at h
  | inr i => cases j <;> simp [hubOf] at h

/-- The hub actions of a plan, in order. -/
def hubWord (π : List (Action (V L))) : List HA := π.filterMap hubOf

theorem hubWord_nil : hubWord (L := L) [] = [] := rfl

theorem hubWord_cons_some {a : Action (V L)} {p : HA} (h : hubOf a = some p)
    (π : List (Action (V L))) : hubWord (a :: π) = p :: hubWord π := by
  simp [hubWord, h]

theorem hubWord_cons_none {a : Action (V L)} (h : hubOf a = none)
    (π : List (Action (V L))) : hubWord (a :: π) = hubWord π := by
  simp [hubWord, h]

/-- The hub state after one plan action (only hub actions move it). -/
def hubStep (h : Hub) (a : Action (V L)) : Hub :=
  match hubOf a with
  | some p => hstep h p
  | none => h

/-- The greedy phase process along the plan: discharge at the current hub state, then act. -/
def pgo : List (Action (V L)) → Hub → ℕ × ℕ → ℕ × ℕ
  | [], h, q => q
  | a :: l, h, q => pgo l (hubStep h a) (advM h q.1 q.2)

theorem advM_idem (h : Hub) (m s : ℕ) :
    advM h (advM h m s).1 (advM h m s).2 = advM h m s := by
  by_cases h0 : (advM h m s).1 = 0
  · rw [show advM h m s = (0, (advM h m s).2) from Prod.ext h0 rfl]
    rfl
  · have hst := advM_stuck h m s h0
    have hng := advM_not_gate h (advM h m s).1 (advM h m s).2 hst
    rw [hng]

theorem phGo_advM (h : Hub) : ∀ (l : List HA) (q : ℕ × ℕ),
    phGo h l (advM h q.1 q.2).1 (advM h q.1 q.2).2 = phGo h l q.1 q.2
  | [], q => advM_idem h q.1 q.2
  | a :: l, q => by
      show phGo (hstep h a) l (advM h (advM h q.1 q.2).1 (advM h q.1 q.2).2).1
            (advM h (advM h q.1 q.2).1 (advM h q.1 q.2).2).2
          = phGo (hstep h a) l (advM h q.1 q.2).1 (advM h q.1 q.2).2
      rw [advM_idem h q.1 q.2]

/-- One final discharge after the plan turns the plan-level phase into `phGo` of the hub word. -/
theorem pgo_phGo (h : Hub) : ∀ (π : List (Action (V L))) (q : ℕ × ℕ),
    advM (hrun h (hubWord π)) (pgo π h q).1 (pgo π h q).2 = phGo h (hubWord π) q.1 q.2
  | [], q => rfl
  | a :: l, q => by
      cases hh : hubOf a with
      | some p =>
          have hgo : pgo (a :: l) h q = pgo l (hstep h p) (advM h q.1 q.2) := by
            have h1 : hubStep h a = hstep h p := by simp [hubStep, hh]
            rw [show pgo (a :: l) h q = pgo l (hubStep h a) (advM h q.1 q.2) from rfl, h1]
          have hwd : hubWord (L := L) (a :: l) = p :: hubWord l := hubWord_cons_some hh l
          rw [hwd, hgo]
          exact pgo_phGo (hstep h p) l (advM h q.1 q.2)
      | none =>
          have hgo : pgo (a :: l) h q = pgo l h (advM h q.1 q.2) := by
            have h1 : hubStep h a = h := by simp [hubStep, hh]
            rw [show pgo (a :: l) h q = pgo l (hubStep h a) (advM h q.1 q.2) from rfl, h1]
          have hwd : hubWord (L := L) (a :: l) = hubWord l := hubWord_cons_none hh l
          rw [hwd, hgo, ← phGo_advM h (hubWord l) q]
          exact pgo_phGo h l (advM h q.1 q.2)


def zstep (p : ℕ × ℕ) (v : Bool) : ℕ × ℕ :=
  if v = (p.1 == 0) then (1 - p.1, p.2 + 1) else p

def zrun (g : ℕ) (l : List Bool) : ℕ × ℕ := l.foldl zstep (g, 0)

theorem zrun_append (g : ℕ) (l l' : List Bool) :
    zrun g (l ++ l') = l'.foldl zstep (zrun g l) := List.foldl_append

theorem zrun_append_sing (g : ℕ) (l : List Bool) (v : Bool) :
    zrun g (l ++ [v]) = zstep (zrun g l) v := by
  rw [zrun_append]; rfl

theorem foldl_zstep_pair (g : ℕ) (n : ℕ) : ∀ (l : List Bool),
    l.foldl zstep (g, n) = ((zrun g l).1, n + (zrun g l).2)
  | [] => by simp [zrun]
  | x :: l => by
      rw [List.foldl_cons]
      by_cases hx : x = (g == 0)
      · have hzs : zstep (g, n) x = (1 - g, n + 1) := by unfold zstep; rw [if_pos hx]
        have hz0 : zstep (g, 0) x = (1 - g, 0 + 1) := by unfold zstep; rw [if_pos hx]
        rw [hzs, foldl_zstep_pair (1 - g) (n + 1) l]
        have hz : zrun g (x :: l) = ((zrun (1 - g) l).1, (zrun (1 - g) l).2 + 1) := by
          rw [zrun, List.foldl_cons, hz0, foldl_zstep_pair (1 - g) (0 + 1) l]
          ac_rfl
        rw [hz]
        simp only [Prod.mk.injEq]
        exact ⟨trivial, by ac_rfl⟩
      · have hzs : zstep (g, n) x = (g, n) := by unfold zstep; rw [if_neg hx]
        have hz0 : zstep (g, 0) x = (g, 0) := by unfold zstep; rw [if_neg hx]
        rw [hzs, foldl_zstep_pair g n l]
        have hz : zrun g (x :: l) = zrun g l := by
          rw [zrun, List.foldl_cons, hz0]; rfl
        rw [hz]

theorem zrun_gate (g : ℕ) (hg : g ≤ 1) : ∀ (l : List Bool),
    (zrun g l).1 ≤ 1 ∧ (zrun g l).1 = (g + (zrun g l).2) % 2
  | [] => by
      have h : zrun g [] = (g, 0) := rfl
      rw [h]; omega
  | x :: l => by
      have hz : zrun g (x :: l)
          = (if x = (g == 0) then ((zrun (1 - g) l).1, (zrun (1 - g) l).2 + 1)
             else zrun g l) := by
        rw [zrun, List.foldl_cons]
        by_cases hx : x = (g == 0)
        · have hz0 : zstep (g, 0) x = (1 - g, 0 + 1) := by unfold zstep; rw [if_pos hx]
          rw [hz0, if_pos hx, foldl_zstep_pair (1 - g) (0 + 1) l]
          ac_rfl
        · have hz0 : zstep (g, 0) x = (g, 0) := by unfold zstep; rw [if_neg hx]
          rw [hz0, if_neg hx]; rfl
      rw [hz]
      by_cases hx : x = (g == 0)
      · rw [if_pos hx]
        have ih := zrun_gate (1 - g) (by omega) l
        refine ⟨ih.1, ?_⟩
        rw [ih.2]
        omega
      · rw [if_neg hx]
        exact zrun_gate g hg l

theorem zrun_flip_ge_one (g : ℕ) (hg : g ≤ 1) : ∀ (l : List Bool),
    (zrun g l).1 ≠ g → 1 ≤ (zrun g l).2
  | [] => by
      have h : zrun g [] = (g, 0) := rfl
      rw [h]; simp
  | x :: l => by
      have hz : zrun g (x :: l)
          = (if x = (g == 0) then ((zrun (1 - g) l).1, (zrun (1 - g) l).2 + 1)
             else zrun g l) := by
        rw [zrun, List.foldl_cons]
        by_cases hx : x = (g == 0)
        · have hz0 : zstep (g, 0) x = (1 - g, 0 + 1) := by unfold zstep; rw [if_pos hx]
          rw [hz0, if_pos hx, foldl_zstep_pair (1 - g) (0 + 1) l]
          ac_rfl
        · have hz0 : zstep (g, 0) x = (g, 0) := by unfold zstep; rw [if_neg hx]
          rw [hz0, if_neg hx]; rfl
      rw [hz]
      by_cases hx : x = (g == 0)
      · rw [if_pos hx]; intro _; simp
      · rw [if_neg hx]; intro h1
        exact zrun_flip_ge_one g hg l h1

def HasAlt (g : ℕ) : List Bool → ℕ → Prop
  | _, 0 => True
  | l, (m + 1) => ∃ A B : List Bool, l = A ++ (g == 0) :: B ∧ HasAlt (1 - g) B m

theorem hasAlt_prepend (g : ℕ) {l : List Bool} {m : ℕ} (C : List Bool) :
    HasAlt g l m → HasAlt g (C ++ l) m := by
  induction m generalizing g l with
  | zero => intro _; trivial
  | succ m ih =>
      intro h
      obtain ⟨A, B, hAB, hB⟩ := h
      exact ⟨C ++ A, B, by rw [hAB, List.append_assoc], hB⟩

theorem hasAlt_of_drop {g : ℕ} {l : List Bool} {n m : ℕ} (_hn : n ≤ l.length)
    (h : HasAlt g (l.drop n) m) : HasAlt g l m := by
  have h2 := hasAlt_prepend g (l.take n) h
  rwa [List.take_append_drop] at h2

theorem hasAlt_le_zrun (g : ℕ) (hg : g ≤ 1) :
    ∀ (l : List Bool) (m : ℕ), HasAlt g l m → m ≤ (zrun g l).2
  | _, 0, _ => Nat.zero_le _
  | l, (m + 1), h => by
      obtain ⟨A, B, hAB, hB⟩ := h
      have ihB : m ≤ (zrun (1 - g) B).2 := hasAlt_le_zrun (1 - g) (by omega) B m hB
      have hkey : 1 + (zrun (1 - g) B).2 ≤ (zrun g (A ++ (g == 0) :: B)).2 := by
        have h1 : zrun g (A ++ (g == 0) :: B)
            = B.foldl zstep (zstep (zrun g A) (g == 0)) := by
          rw [zrun_append]; rfl
        rw [h1]
        by_cases hq : (zrun g A).1 = g
        · have hzs : zstep (zrun g A) (g == 0) = (1 - g, (zrun g A).2 + 1) := by
            have hb : ((zrun g A).1 == 0) = (g == 0) := by rw [hq]
            unfold zstep; rw [hb]; simp only [if_true]; rw [hq]
          rw [hzs, foldl_zstep_pair]
          omega
        · have hq' : (zrun g A).1 = 1 - g := by
            have := (zrun_gate g hg A).1
            omega
          have hzs : zstep (zrun g A) (g == 0) = zrun g A := by
            have hb : ¬ ((g == 0) = ((zrun g A).1 == 0)) := by
              rw [hq']
              by_cases hg0 : g = 0
              · subst hg0; simp
              · have hg1 : g = 1 := by omega
                subst hg1; simp
            unfold zstep
            rw [if_neg hb]
          have hqe : zrun g A = (1 - g, (zrun g A).2) := Prod.ext hq' rfl
          rw [hzs, hqe, foldl_zstep_pair]
          have h1 : 1 ≤ (zrun g A).2 := zrun_flip_ge_one g hg A hq
          omega
      rw [hAB]
      omega

#check @hasAlt_le_zrun


/-! ## Audit lines (in-file) -/

#print axioms M1Gate.gfold_clears
#print axioms M1Gate.clear_here
#print axioms M1Gate.phGo_eq_gfold
#print axioms M1Gate.advM_idem
#print axioms M1Gate.pgo_phGo
#print axioms M1Gate.hasAlt_le_zrun

end M1Gate
end Strips11
