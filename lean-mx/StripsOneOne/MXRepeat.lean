import StripsOneOne.MXGain
import StripsOneOne.MXLapDelete

/-!
# Forced repeats and the next link of the charge chain (§47, HD round 15)

Hardness side, round 15.  Round 14 (`MXGain`) showed that a re-made choice of `z` at `p` is charged
to the unique departure of the far end `w = owner p'` (`p' = twin p`) from `p'` inside `z`'s loop,
and that this departure is a first departure, a re-made choice, or a **repeat** of `w`
(`charge_cases`); only repeats can multiply.  Question of the round: can a repeat be FORCED, on a
partner chain of length `≥ 3`, and what pays for it?

**The next link of the charge chain (formal, any MX instance with symmetric twins, any run with the
return property — in particular every cheapest run).**
* `prev_of` (last time before `τ` with a property).
* **`ent_pay`**: between two entries `e₀ < e` of `w` into `y`, the state `y` has a twin `y'` owned by
  another token, and that owner *departs* `y'` strictly between `e₀` and `e`.
* `reentT` (non-first entries), `entT_le_reent`, **`reent_card`** (lock alternation, entry form:
  `#re-entries(w, y) ≤ #departures(owner y', y')`, injective via the last departure before each
  re-entry), **`reent_none`** / **`ent_none`** (an untwinned state is entered at most once).
* `repInto` (repeats of `w`, at any state, towards `y`), `repInto_sub`, **`rep_card`**: repeats
  towards `y` are paid injectively by departures of `owner (twin y)` from `twin y` — every repeat lap
  of `w` contains a full visit of the next partner to the twin of `y`; `twinDep`,
  `repInto_le_twinDep`, `repT_le_sum`, and **`remade_chain`**:
  `R(z, p) ≤ 1 + R(w, p') + Σ_y D(owner (twin y), twin y)`.
  So repeats are never free; per lock the transfer is `1 : 1` (`reent_card` + `dep_card`), and a
  multiplicative relay can only come from the flow of the lap digraphs (a far end whose laps leave
  its centre alternately through different up-twinned states — a re-made choice at the branch
  point), i.e. the gear count mechanism; counting alone (this file + `remade_gain`) admits it.

**A certified forced repeat on a partner chain of length 3** (`decide +kernel` on the balls of
`MXReoffer`).  `frI`, 3 tokens, 13 states: `z`: `Z0 → P`, `P ↔ A`, `P → S`; `w`: triangle
`P' → Y → Q → P'` and exit `Y → T`; `v`: path `V0 → V1 → V2 → V3 → V4`; locks `Z0 ~ V1`, `P ~ P'`,
`S ~ Q`, `Y ~ V3`, `T ~ V2`.  Start `(Z0, P', V0)`, target `(S, T, V4)`.  `v` entering `V1` evicts `z`
into `P` (so `w` leaves `P'`), `v` on `V2` blocks `T`, `v` entering `V3` evicts `w` from `Y`; `w` must
come round through `Q` (which blocks `S`) and `P'`, so `z` steps aside to `A`, and `w` leaves `P'`
towards `Y` a second time.  `fr_legal`, `fr_ref_end`, `fr_far`, `fr_len` (every cheapest run has
exactly 13 moves), `fz` / `fw` (move counts of `z`, `w` read off the configuration), `FrP`,
`fr_moves` (pattern on every layer of the corridor), `fr_pattern`, `fr_count` (the configuration
determines the move counts along every cheapest run), `fr_symm`, and **`fr_forced`**: in every
cheapest run `z` makes a re-made choice at `P` (towards `A`, then `S`), `w` repeats at `P'` (towards
`Y` twice), the times interlace `τ' < d' ≤ τ < d`, `τ` is the unique departure of `w` from `P'` in
`z`'s loop (via `remade_charge`, so `charge_cases` lands in its repeat branch), and at the re-made
choice the partner orbit of `z` is `z → w → v → v` (`¬ OrbLe … 2`, `OrbLe … 3`).  The repeat lap is
paid (`rep_card`) by `v`'s FIRST visit to `V3 = twin Y`: the chain ends there (gain 1 per level).

**Verdict (paper, ro/sec47/paths.md HD-29/30).**  Repeats can be forced (even in every run), at the
visibility cost of twinning every state of the forced lap (`reent_none`) with a partner visit per
lap (`reent_card`).  Iterating needs the next partner to re-visit its twin once per lap, so gain `> 1`
requires laps that branch (re-made choices of the far end at its centre) — forcing those
alternations is the open hardness question (equivalently UB-30's ping-pong odometer as a cheapest run).
-/

namespace MX
namespace Repeat

open SlideProbe ZeroPlayer Choice Gain

variable {k m : ℕ}

section Link

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The last time before `τ` with a property. -/
lemma prev_of {P : ℕ → Prop} {τ : ℕ} (hex : ∃ t < τ, P t) :
    ∃ τ' < τ, P τ' ∧ ∀ t, τ' < t → t < τ → ¬ P t := by
  classical
  set S := (Finset.range τ).filter P with hS
  have hne : S.Nonempty := by
    obtain ⟨t, ht, hy⟩ := hex
    exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hy⟩⟩
  have hmax' : S.max' hne ∈ S := Finset.max'_mem S hne
  have hmax : S.max' hne < τ ∧ P (S.max' hne) := by
    have := hmax'
    simp only [hS, Finset.mem_filter, Finset.mem_range] at this
    exact this
  refine ⟨S.max' hne, hmax.1, hmax.2, fun t h1 h2 hP => ?_⟩
  have : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, hP⟩
  exact absurd (Finset.le_max' S t this) (by omega)

/-- **Re-entries are paid by the twin's owner.**  Between two entries `e₀ < e` of `w` into `y`,
`y` has a twin `y'` owned by another token, which *departs* `y'` strictly between them. -/
theorem ent_pay (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {w : Fin k} {y : Fin m} {e₀ e : ℕ} (he₀ : o e₀ = some (w, y)) (he : o e = some (w, y))
    (hlt : e₀ < e) (heL : e < L) :
    ∃ y', I.twin y = some y' ∧ I.owner y' ≠ w ∧
      ∃ δ, e₀ < δ ∧ δ < e ∧ ∃ s, Gain.Dep conf o (I.owner y') y' δ s := by
  have a0 : conf (e₀ + 1) w = y := conf_succ_mover h (by omega) he₀
  have a1 : conf (e + 1) w = y := conf_succ_mover h (by omega) he
  obtain ⟨t, ht1, ht2, i, s, hot, hiw, hts⟩ :=
    hret w (e₀ + 1) (e + 1) (by omega) (by rw [a0, a1]) e (by omega) (by omega) y he
  rw [a0] at hts
  have hys : I.twin y = some s := hI _ _ hts
  have his : I.owner s = i := owner_mover h (by omega) hot
  have hte : t < e := by
    rcases Nat.lt_or_ge t e with h1 | h1
    · exact h1
    · have : t = e := by omega
      rw [this, he] at hot
      exact absurd (Prod.mk.inj (Option.some.inj hot)).1 (Ne.symm hiw)
  have hon : conf (t + 1) i = s := conf_succ_mover h (by omega) hot
  have hoff : conf e i ≠ s := by
    intro hc
    have hs := h e heL
    rw [he] at hs
    exact hs.1.2.2 i hiw (by rw [hys, hc])
  obtain ⟨δ, hδ1, hδ2, s', hdep⟩ := exists_dep h (show t + 1 ≤ e by omega) (by omega) hon hoff
  rw [← his] at hdep hiw
  exact ⟨s, hys, hiw, δ, by omega, hδ2, s', hdep⟩

open Classical in
/-- Entries of `w` into `y` that are not its first one. -/
noncomputable def reentT (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (w : Fin k) (y : Fin m) :
    Finset ℕ :=
  (entT o L w y).filter (fun e => ∃ e₀ < e, o e₀ = some (w, y))

lemma entT_le_reent (w : Fin k) (y : Fin m) :
    (entT o L w y).card ≤ 1 + (reentT o L w y).card := by
  classical
  set F := (entT o L w y).filter (fun e => ¬ ∃ e₀ < e, o e₀ = some (w, y)) with hF
  have hF1 : F.card ≤ 1 := by
    refine Finset.card_le_one.2 (fun a ha b hb => ?_)
    rw [hF, Finset.mem_filter, mem_entT] at ha hb
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact absurd ⟨a, hlt, ha.1.2⟩ hb.2
    · exact heq
    · exact absurd ⟨b, hgt, hb.1.2⟩ ha.2
  have hsub : entT o L w y ⊆ F ∪ reentT o L w y := by
    intro e he
    by_cases hx : ∃ e₀ < e, o e₀ = some (w, y)
    · exact Finset.mem_union_right _ (by unfold reentT; exact Finset.mem_filter.2 ⟨he, hx⟩)
    · exact Finset.mem_union_left _ (by rw [hF]; exact Finset.mem_filter.2 ⟨he, hx⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- **Lock alternation, entry form.**  Re-entries of `w` into `y` are at most the departures of the
twin's owner from the twin: `#re-entries(w, y) ≤ #departures(owner y', y')`. -/
theorem reent_card (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {w : Fin k} {y y' : Fin m} (htw : I.twin y = some y') :
    (reentT o L w y).card ≤ (depT conf o (I.owner y') y' L).card := by
  classical
  refine card_le_of_charge
    (P := fun e δ => o e = some (w, y) ∧ δ < e ∧ ∀ t, δ ≤ t → t < e → o t ≠ some (w, y)) ?_ ?_
  · intro e he
    simp only [reentT, Finset.mem_filter, mem_entT] at he
    obtain ⟨⟨heL, hoe⟩, hex⟩ := he
    obtain ⟨e₀, he₀, hoe₀, hlast⟩ := prev_of hex
    obtain ⟨y'', hy'', -, δ, hδ1, hδ2, s, hdep⟩ := ent_pay hI h hret hoe₀ hoe he₀ heL
    rw [htw] at hy''
    cases Option.some.inj hy''
    refine ⟨δ, ?_, hoe, hδ2, fun t q1 q2 => hlast t (by omega) q2⟩
    simp only [depT, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, s, hdep⟩
  · rintro e₁ e₂ δ ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
    rcases Nat.lt_trichotomy e₁ e₂ with hlt | heq | hgt
    · exact absurd a0 (b2 e₁ (by omega) hlt)
    · exact heq
    · exact absurd b0 (a2 e₂ (by omega) hgt)

/-- **Untwinned states are entered at most once** (in a run with the return property). -/
theorem reent_none (h : IsRun I conf o L) (hret : RetProp I conf o L) (hI : I.SymmTwin)
    {w : Fin k} {y : Fin m} (hy : I.twin y = none) : (reentT o L w y).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  simp only [reentT, Finset.mem_filter, mem_entT] at he
  obtain ⟨⟨heL, hoe⟩, e₀, he₀, hoe₀⟩ := he
  obtain ⟨y', hy', -⟩ := ent_pay hI h hret hoe₀ hoe he₀ heL
  rw [hy] at hy'
  exact absurd hy' (by simp)

theorem ent_none (h : IsRun I conf o L) (hret : RetProp I conf o L) (hI : I.SymmTwin)
    {w : Fin k} {y : Fin m} (hy : I.twin y = none) : (entT o L w y).card ≤ 1 := by
  have := entT_le_reent (o := o) (L := L) w y
  rw [reent_none h hret hI hy] at this
  exact this

open Classical in
/-- Second ends of repeats of `w` (at any state) whose common target is `y`. -/
noncomputable def repInto (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (w : Fin k)
    (y : Fin m) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter
    (fun τ => ∃ p' τ', Gain.Repeat conf o w p' τ' τ ∧ Gain.Dep conf o w p' τ y)

lemma repInto_sub (w : Fin k) (y : Fin m) : repInto conf o w y L ⊆ reentT o L w y := by
  classical
  intro τ hτ
  simp only [repInto, Finset.mem_filter, Finset.mem_range] at hτ
  obtain ⟨hτL, p', τ', ⟨hlt, -, a, ⟨-, h1, -⟩, ⟨-, h2, -⟩⟩, ⟨-, h3, -⟩⟩ := hτ
  have hay : a = y := by rw [h2] at h3; exact (Prod.mk.inj (Option.some.inj h3)).2
  subst hay
  simp only [reentT, Finset.mem_filter, mem_entT]
  exact ⟨⟨hτL, h2⟩, τ', hlt, h1⟩

/-- **The next link of the charge chain.**  Repeats of `w` towards `y` (from any state) are paid
injectively by departures of the owner of `y' = twin y` from `y'`: every repeat lap of `w` through
`y` contains a full visit of the next partner to the twin of `y`. -/
theorem rep_card (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {w : Fin k} {y y' : Fin m} (htw : I.twin y = some y') :
    (repInto conf o w y L).card ≤ (depT conf o (I.owner y') y' L).card :=
  (Finset.card_le_card (repInto_sub w y)).trans (reent_card hI h hret htw)

/-- The departure count of the twin's owner from the twin of `y` (zero for untwinned `y`). -/
noncomputable def twinDep (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (L : ℕ) (y : Fin m) : ℕ :=
  match I.twin y with
  | some y' => (depT conf o (I.owner y') y' L).card
  | none => 0

lemma repInto_le_twinDep (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (w : Fin k) (y : Fin m) : (repInto conf o w y L).card ≤ twinDep I conf o L y := by
  unfold twinDep
  rcases hy : I.twin y with _ | y'
  · have := Finset.card_le_card (repInto_sub (conf := conf) (o := o) (L := L) w y)
    rw [reent_none h hret hI hy] at this
    exact this
  · exact rep_card hI h hret hy

lemma repT_le_sum (w : Fin k) (p' : Fin m) :
    (repT conf o w p' L).card ≤ ∑ y : Fin m, (repInto conf o w y L).card := by
  classical
  have hsub : repT conf o w p' L ⊆ Finset.univ.biUnion (fun y => repInto conf o w y L) := by
    intro τ hτ
    simp only [repT, Finset.mem_filter, Finset.mem_range] at hτ
    obtain ⟨hτL, τ', hR⟩ := hτ
    obtain ⟨-, -, a, -, hDa⟩ := id hR
    refine Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, ?_⟩
    simp only [repInto, Finset.mem_filter, Finset.mem_range]
    exact ⟨hτL, p', τ', hR, hDa⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- **Charge chain, two links.**  In a cheapest run, the re-made choices of `z` at `p` are bounded
by `1 +` the re-made choices of the far end `w = owner p'` at `p' = twin p` `+` the departures of the
NEXT partners (owners of `twin y`, `y` a state of `w`) from those twins:
`R(z, p) ≤ 1 + R(w, p') + Σ_y D(owner (twin y), twin y)`.  Repeats are never free: each one is
paid by a visit of the next token on the partner chain. -/
theorem remade_chain (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k} {p p' : Fin m}
    (htw : I.twin p = some p') :
    (remT conf o z p L).card ≤
      1 + (remT conf o (I.owner p') p' L).card + ∑ y : Fin m, twinDep I conf o L y := by
  have h1 := remade_gain hI hsh (z := z) htw
  have h2 := repT_le_sum (conf := conf) (o := o) (L := L) (I.owner p') p'
  have h3 : ∑ y : Fin m, (repInto conf o (I.owner p') y L).card ≤
      ∑ y : Fin m, twinDep I conf o L y :=
    Finset.sum_le_sum (fun y _ => repInto_le_twinDep hI hsh.1 hsh.retProp _ y)
  omega

end Link

section Gadget

set_option maxRecDepth 100000

/-- Twin table: `Z0 ~ V1`, `P ~ P'`, `S ~ Q`, `Y ~ V3`, `T ~ V2`. -/
def frTw (s : Fin 13) : Option (Fin 13) :=
  ([some 9, some 4, none, some 6, some 1, some 11, some 3, some 10, none, some 0, some 7, some 5,
    none] : List _).getD s.val none

/-- The instance. -/
abbrev frI : Inst 3 13 where
  owner := fun s => if s.val < 4 then 0 else if s.val < 8 then 1 else 2
  twin := frTw
  edge := fun a b => (a, b) ∈ ([(0, 1), (1, 2), (2, 1), (1, 3), (4, 5), (5, 6), (6, 4), (5, 7),
    (8, 9), (9, 10), (10, 11), (11, 12)] : List (Fin 13 × Fin 13))

instance frCanMove_dec (c : Conf 3 13) (i : Fin 3) (s : Fin 13) :
    Decidable (frI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

def frC₀ : Conf 3 13 := ![0, 4, 8]
def frC₁ : Conf 3 13 := ![3, 7, 12]

def frRef : ℕ → Fin 3 × Fin 13
  | 0 => (1, 5) | 1 => (0, 1) | 2 => (2, 9) | 3 => (1, 6) | 4 => (2, 10) | 5 => (0, 2)
  | 6 => (1, 4) | 7 => (2, 11) | 8 => (2, 12) | 9 => (1, 5) | 10 => (0, 1) | 11 => (0, 3)
  | _ => (1, 7)

theorem fr_legal : ∀ j < 13, frI.CanMove (refConf frC₀ frRef j) (frRef j).1 (frRef j).2 := by
  decide

theorem fr_ref_end : refConf frC₀ frRef 13 = frC₁ := by decide

theorem fr_far : frC₁ ∉ fball frI frC₀ 12 := by decide +kernel


/-- `z`'s move count as a function of the configuration (on the cheapest corridor). -/
def fz (c : Conf 3 13) : ℕ :=
  if c 0 = 0 then 0 else if c 0 = 1 then (if c 2 = 12 ∧ (c 1 = 5 ∨ c 1 = 7) then 3 else 1)
  else if c 0 = 2 then 2 else 4

/-- `w`'s move count as a function of the configuration (on the cheapest corridor). -/
def fw (c : Conf 3 13) : ℕ :=
  if c 1 = 4 then (if c 0 = 0 then 0 else 3) else if c 1 = 5 then (if c 2 = 12 then 4 else 1)
  else if c 1 = 6 then 2 else 5

/-- The move pattern of every cheapest run. -/
def FrP (c : Conf 3 13) (i : Fin 3) (s : Fin 13) : Prop :=
  fz (Function.update c i s) = fz c + (if i = 0 then 1 else 0) ∧
  fw (Function.update c i s) = fw c + (if i = 1 then 1 else 0) ∧
  (i = 0 → fz c = 1 → c 0 = 1 ∧ s = 2 ∧ 1 ≤ fw c) ∧
  (i = 0 → fz c = 3 → c 0 = 1 ∧ s = 3 ∧ 4 ≤ fw c ∧
    nextP frI c 0 = 1 ∧ nextP frI c 1 = 2 ∧ nextP frI c 2 = 2) ∧
  (i = 1 → fw c = 0 → c 1 = 4 ∧ s = 5) ∧
  (i = 1 → fw c = 3 → c 1 = 4 ∧ s = 5 ∧ fz c = 2)

instance (c : Conf 3 13) (i : Fin 3) (s : Fin 13) : Decidable (FrP c i s) := by
  unfold FrP nextP; infer_instance

theorem fr_moves : ∀ j : Fin 13, ∀ c ∈ fball frI frC₀ j.val, c ∈ bball frI frC₁ (13 - j.val) →
    ∀ i s, frI.CanMove c i s → Function.update c i s ∈ bball frI frC₁ (13 - (j.val + 1)) →
      FrP c i s := by
  decide +kernel

theorem fr_symm : frI.SymmTwin := by
  have key : ∀ a b : Fin 13, frTw a = some b → frTw b = some a := by decide
  exact key

lemma fz_one {c : Conf 3 13} (h : c 0 = 1) : fz c = 1 ∨ fz c = 3 := by
  unfold fz; simp only [h]; split_ifs <;> simp_all

lemma fw_four {c : Conf 3 13} (h : c 1 = 4) : fw c = 0 ∨ fw c = 3 := by
  unfold fw; simp only [h]; split_ifs <;> simp_all

/-- The moves of token `i` only. -/
def oT (o : ℕ → Option (Fin 3 × Fin 13)) (i : Fin 3) (t : ℕ) : Option (Fin 3 × Fin 13) :=
  match o t with
  | some (j, s) => if j = i then some (j, s) else none
  | none => none

lemma oT_some {o : ℕ → Option (Fin 3 × Fin 13)} {i : Fin 3} {t : ℕ} (h : oT o i t ≠ none) :
    ∃ s, o t = some (i, s) := by
  unfold oT at h
  rcases ho : o t with _ | ⟨j, s⟩
  · rw [ho] at h; exact absurd rfl h
  · rw [ho] at h
    by_cases hj : j = i
    · exact ⟨s, by rw [hj]⟩
    · simp [hj] at h

lemma oT_of {o : ℕ → Option (Fin 3 × Fin 13)} {i : Fin 3} {t : ℕ} {s : Fin 13}
    (h : o t = some (i, s)) : oT o i t ≠ none := by
  unfold oT; rw [h]; simp

/-- Strict monotonicity of a move count across a move. -/
lemma cnt_lt {o' : ℕ → Option (Fin 3 × Fin 13)} {t t' : ℕ} (htt : t < t') (hm : o' t ≠ none) :
    nMoves o' t < nMoves o' t' := by
  have := nMoves_succ o' t
  simp only [hm, ite_false] at this
  have := nMoves_mono o' (show t + 1 ≤ t' by omega)
  omega

lemma cnt_succ {o' : ℕ → Option (Fin 3 × Fin 13)} {t : ℕ} (hm : o' t ≠ none) :
    nMoves o' (t + 1) = nMoves o' t + 1 := by
  have := nMoves_succ o' t
  simp only [hm, ite_false] at this
  exact this

lemma lt_of_cnt {o' : ℕ → Option (Fin 3 × Fin 13)} {t t' : ℕ} (h : nMoves o' t < nMoves o' t') :
    t < t' := by
  by_contra hc
  push Not at hc
  have := nMoves_mono o' hc
  omega

variable {conf : ℕ → Conf 3 13} {o : ℕ → Option (Fin 3 × Fin 13)} {L : ℕ}

theorem fr_len (hs : IsShortest frI conf o L) (h0 : conf 0 = frC₀) (hL : conf L = frC₁) :
    nMoves o L = 13 := by
  have hle := hs.2 13 (by rw [h0, hL, ← fr_ref_end]; exact ref_reach fr_legal)
  have hgt := run_gt hs.1 (n := 12) (by rw [h0, hL]; exact fr_far)
  omega

/-- Every move of a cheapest run satisfies the pattern `FrP`. -/
theorem fr_pattern (hs : IsShortest frI conf o L) (h0 : conf 0 = frC₀) (hL : conf L = frC₁)
    {t : ℕ} (htL : t < L) {i : Fin 3} {s : Fin 13} (hot : o t = some (i, s)) :
    FrP (conf t) i s := by
  have h := hs.1
  have hlen := fr_len hs h0 hL
  have hn : nMoves o (t + 1) = nMoves o t + 1 := cnt_succ (by rw [hot]; simp)
  have hlt : nMoves o t < 13 := by
    have := nMoves_mono o (show t + 1 ≤ L by omega)
    omega
  have p1 := run_pin h htL.le
  have p2 := (run_pin h (show t + 1 ≤ L by omega)).2
  rw [h0, hL, hlen] at p1
  rw [hL, hlen, hn] at p2
  have hst := h t htL
  rw [hot] at hst
  rw [hst.2] at p2
  exact fr_moves ⟨nMoves o t, hlt⟩ _ p1.1 p1.2 i s hst.1 p2

/-- The configuration determines the move counts of `z` and `w` along every cheapest run. -/
theorem fr_count (hs : IsShortest frI conf o L) (h0 : conf 0 = frC₀) (hL : conf L = frC₁) :
    ∀ t ≤ L, fz (conf t) = nMoves (oT o 0) t ∧ fw (conf t) = nMoves (oT o 1) t := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [h0]
    simp only [nMoves, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    decide
  | succ t ih =>
    intro ht
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hst := hs.1 t (by omega)
    have e0 := nMoves_succ (oT o 0) t
    have e1 := nMoves_succ (oT o 1) t
    rcases hot : o t with _ | ⟨i, s⟩
    · rw [hot] at hst
      have a0 : oT o 0 t = none := by unfold oT; rw [hot]
      have a1 : oT o 1 t = none := by unfold oT; rw [hot]
      rw [a0] at e0; rw [a1] at e1
      simp only [ite_true, add_zero] at e0 e1
      rw [hst, e0, e1]; exact ⟨ih1, ih2⟩
    · rw [hot] at hst
      have hP := fr_pattern hs h0 hL (by omega) hot
      rw [hst.2, hP.1, hP.2.1, e0, e1, ih1, ih2]
      have a0 : oT o 0 t = if i = 0 then some (i, s) else none := by unfold oT; rw [hot]
      have a1 : oT o 1 t = if i = 1 then some (i, s) else none := by unfold oT; rw [hot]
      rw [a0, a1]
      constructor <;> split_ifs <;> simp_all

/-- **A forced repeat on a partner chain of length 3.**  In every cheapest run of `frI` from
`(Z0, P', V0)` to `(S, T, V4)` (exactly 13 moves): `z` makes a re-made choice at `P` (departures
`d' < d` towards `A` then `S`); `w` repeats at `P'` (departures `τ' < τ`, both towards `Y`); the loops
interlace as `τ' < d' ≤ τ < d`; `τ` is the unique departure of `w` from `P'` inside `z`'s loop (so it is
the departure charged by `remade_charge`, in the repeat branch of `charge_cases`); and at the re-made
choice the partner orbit of `z` is `z → w → v → v`, of length 3 (`¬ OrbLe … 2`, `OrbLe … 3`). -/
theorem fr_forced (hs : IsShortest frI conf o L) (h0 : conf 0 = frC₀) (hL : conf L = frC₁) :
    nMoves o L = 13 ∧
    ∃ d' d τ' τ, d < L ∧ τ' < d' ∧ d' ≤ τ ∧ τ < d ∧
      Gain.Remade conf o 0 1 d' d ∧ Gain.Dep conf o 0 1 d' 2 ∧ Gain.Dep conf o 0 1 d 3 ∧
      Gain.Repeat conf o 1 4 τ' τ ∧ Gain.Dep conf o 1 4 τ' 5 ∧ Gain.Dep conf o 1 4 τ 5 ∧
      (∀ τ₂, d' ≤ τ₂ → τ₂ < d → ∀ y, Gain.Dep conf o 1 4 τ₂ y → τ₂ = τ) ∧
      nextP frI (conf d) 0 = 1 ∧ nextP frI (conf d) 1 = 2 ∧ nextP frI (conf d) 2 = 2 ∧
      ¬ OrbLe frI (conf d) 0 2 ∧ OrbLe frI (conf d) 0 3 := by
  have h := hs.1
  have hlen := fr_len hs h0 hL
  have hc := fr_count hs h0 hL
  have hzL : nMoves (oT o 0) L = 4 := by rw [← (hc L le_rfl).1, hL]; decide
  have hwL : nMoves (oT o 1) L = 5 := by rw [← (hc L le_rfl).2, hL]; decide
  -- the four relevant moves
  have getM : ∀ (i : Fin 3) j, j < nMoves (oT o i) L →
      ∃ t < L, nMoves (oT o i) t = j ∧ oT o i t ≠ none ∧ ∃ s, o t = some (i, s) := by
    intro i j hj
    obtain ⟨t, htL, hn, hm⟩ := exists_move_time (oT o i) hj
    exact ⟨t, htL, hn, hm, oT_some hm⟩
  obtain ⟨d', hd'L, hn1, hm1, s1, ho1⟩ := getM 0 1 (by omega)
  obtain ⟨d, hdL, hn3, hm3, s3, ho3⟩ := getM 0 3 (by omega)
  obtain ⟨τ', hτ'L, hw0, hmw0, y0, how0⟩ := getM 1 0 (by omega)
  obtain ⟨τ, hτL, hw3, hmw3, y3, how3⟩ := getM 1 3 (by omega)
  have P1 := fr_pattern hs h0 hL hd'L ho1
  have P3 := fr_pattern hs h0 hL hdL ho3
  have W0 := fr_pattern hs h0 hL hτ'L how0
  have W3 := fr_pattern hs h0 hL hτL how3
  have c1 := hc d' hd'L.le
  have c3 := hc d hdL.le
  have cw0 := hc τ' hτ'L.le
  have cw3 := hc τ hτL.le
  obtain ⟨a1, b1, e1⟩ := P1.2.2.1 rfl (by rw [c1.1, hn1])
  obtain ⟨a3, b3, e3, n0, n1, n2⟩ := P3.2.2.2.1 rfl (by rw [c3.1, hn3])
  obtain ⟨a5, b5⟩ := W0.2.2.2.2.1 rfl (by rw [cw0.2, hw0])
  obtain ⟨a6, b6, e6⟩ := W3.2.2.2.2.2 rfl (by rw [cw3.2, hw3])
  subst b1 b3 b5 b6
  -- order of the four times
  have o1 : τ' < d' := lt_of_cnt (o' := oT o 1) (by rw [← c1.2]; omega)
  have o2 : d' < τ := lt_of_cnt (o' := oT o 0) (by rw [← cw3.1]; omega)
  have o3 : τ < d := lt_of_cnt (o' := oT o 1) (by rw [← c3.2]; omega)
  have D1 : Gain.Dep conf o 0 1 d' 2 := ⟨a1, ho1, by decide⟩
  have D3 : Gain.Dep conf o 0 1 d 3 := ⟨a3, ho3, by decide⟩
  have E0 : Gain.Dep conf o 1 4 τ' 5 := ⟨a5, how0, by decide⟩
  have E3 : Gain.Dep conf o 1 4 τ 5 := ⟨a6, how3, by decide⟩
  have hR : Gain.Remade conf o 0 1 d' d := by
    refine ⟨by omega, fun t q1 q2 y ⟨g1, g2, _⟩ => ?_, 2, 3, D1, D3, by decide⟩
    have ct := (hc t (by omega)).1
    have l1 := cnt_lt (o' := oT o 0) q1 hm1
    have l2 := cnt_lt (o' := oT o 0) q2 (oT_of g2)
    rcases fz_one g1 with g | g <;> omega
  have hRp : Gain.Repeat conf o 1 4 τ' τ := by
    refine ⟨o1.trans o2, fun t q1 q2 y ⟨g1, g2, _⟩ => ?_, 5, E0, E3⟩
    have ct := (hc t (by omega)).2
    have l1 := cnt_lt (o' := oT o 1) q1 hmw0
    have l2 := cnt_lt (o' := oT o 1) q2 (oT_of g2)
    rcases fw_four g1 with g | g <;> omega
  -- uniqueness from the general lock-level charge
  have huniq : ∀ τ₂, d' ≤ τ₂ → τ₂ < d → ∀ y, Gain.Dep conf o 1 4 τ₂ y → τ₂ = τ := by
    obtain ⟨p', hp', -, τ₀, -, -, -, hu⟩ := remade_charge fr_symm hs hR hdL
    have e : p' = 4 := by
      have : frTw 1 = some p' := hp'
      simp only [frTw] at this
      exact (Option.some.inj this).symm
    subst e
    have hw : frI.owner 4 = 1 := by decide
    rw [hw] at hu
    intro τ₂ q1 q2 y hy
    rw [hu τ₂ q1 q2 y hy, hu τ (by omega) o3 5 E3]
  have it2 : (nextP frI (conf d))^[2] 0 = 2 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, n0, n1]
  refine ⟨hlen, d', d, τ', τ, hdL, o1, o2.le, o3, hR, D1, D3, hRp, E0, E3, huniq, n0, n1, n2,
    ?_, ?_⟩
  · rintro ⟨i, hi, he⟩
    rw [it2] at he
    rcases (show i = 0 ∨ i = 1 by omega) with e | e <;> subst e
    · simp at he
    · simp [n0] at he
  · refine ⟨2, by omega, ?_⟩
    rw [it2]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, n0, n1, n2]

end Gadget

end Repeat
end MX
