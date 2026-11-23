import StripsOneOne.MXBlock
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Small blocks and two-state blocks (HANDOFF.md §37)

Two ways to answer the region reachability questions of the block reduction (`block_bound_run`):

* **Pigeonhole** (`reachIn_short`, `regReach_prod`): a region-`r` run from `c` only visits
  configurations in which every token sits on `c`'s state or on one of its own region-`r` states,
  so a shortest one never repeats a configuration and has at most `∏ i, (n_{r,i} + 1)` moves
  (`n_{r,i}` = number of region-`r` states of token `i`).  Hence `block_bound_prod`: blocks with a
  bounded number of tokens (for example two-token blocks, as in the star of HANDOFF §12) are
  polynomial.
* **Two states** (`regReach_two`): if every token owns at most two region-`r` states, a region-`r`
  run from a conflict-free `c` to `c'` can be replaced by one in which every token whose state
  differs moves exactly once (and the others do not move).  This is the 2-SAT (bijunctive) argument
  of Gopalan–Kolaitis–Maneva–Papadimitriou: replacing every configuration `u` of the run by
  `maj(c, u, c')` (agreeing tokens frozen) keeps it conflict-free, and the first move of the
  projected run can be made first.  Hence `block_bound_two`: if every token owns at most two states
  in every region (rings and bridges; this is the case when the token graph is a pseudoforest,
  e.g. under the hypotheses of Theorem C), cheapest runs have at most `m + (m + 1)·q·k` moves.
-/

namespace MX

variable {k m q : ℕ}

/-! ### Shortening by pigeonhole -/

/-- Reachability through configurations of a finite set `S`. -/
def ReachIn (I : Inst k m) (S : Finset (Conf k m)) (c c' : Conf k m) (N : ℕ) : Prop :=
  ∃ conf o L, IsRun I conf o L ∧ conf 0 = c ∧ conf L = c' ∧ nMoves o L = N ∧
    ∀ t ≤ L, conf t ∈ S

/-- Cutting a run at two times with the same configuration. -/
lemma reachIn_cut {I : Inst k m} {S : Finset (Conf k m)} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L) (hS : ∀ t ≤ L, conf t ∈ S)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2L : t₂ ≤ L) (heq : conf t₁ = conf t₂) :
    ReachIn I S (conf 0) (conf L) (nMoves o t₁ + nMoves (fun t => o (t₂ + t)) (L - t₂)) := by
  have h₁ : IsRun I conf o t₁ := fun t ht => h t (by omega)
  have h₂ : IsRun I (fun t => conf (t₂ + t)) (fun t => o (t₂ + t)) (L - t₂) := by
    intro t ht
    have := h (t₂ + t) (by omega)
    dsimp only
    rw [show t₂ + (t + 1) = t₂ + t + 1 by omega]
    exact this
  refine ⟨_, _, t₁ + (L - t₂), isRun_glue h₁ h₂ (by simpa using heq), ?_, ?_,
    nMoves_glue o (fun t => o (t₂ + t)) t₁ (L - t₂), ?_⟩
  · simp
  · by_cases h0 : L - t₂ = 0
    · have h2 : t₂ = L := by omega
      simp only [h0, Nat.add_zero, le_refl, ite_true]; rw [heq, h2]
    · simp only [show ¬ t₁ + (L - t₂) ≤ t₁ by omega, ite_false, Nat.add_sub_cancel_left]
      rw [Nat.add_sub_cancel' h2L]
  · intro t ht
    split_ifs with h'
    · exact hS t (by omega)
    · exact hS _ (by omega)

/-- A stretch that starts with a move contains a move. -/
lemma nMoves_pos_of {o : ℕ → Option (Fin k × Fin m)} {a n : ℕ} (hn : 0 < n) (ha : o a ≠ none) :
    0 < nMoves (fun t => o (a + t)) n := by
  classical
  unfold nMoves
  apply Finset.card_pos.2
  exact ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, by simpa using ha⟩⟩

/-- **Pigeonhole.**  A run through configurations of `S` can be shortened to at most `|S|` moves. -/
theorem reachIn_short {I : Inst k m} {S : Finset (Conf k m)} :
    ∀ N (c c' : Conf k m), ReachIn I S c c' N → ∃ N', N' ≤ S.card ∧ Reach I c c' N' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rintro c c' ⟨conf, o, L, hr, h0, hL, hN, hS⟩
  by_cases hle : N ≤ S.card
  · exact ⟨N, hle, conf, o, L, hr, h0, hL, hN⟩
  · classical
    have key : ∀ a b, a < b → b < L → o a ≠ none → conf a = conf b →
        ∃ N', N' ≤ S.card ∧ Reach I c c' N' := by
      intro a b hab hbL hoa heq
      have hR := reachIn_cut hr hS hab.le hbL.le heq
      rw [h0, hL] at hR
      have c1 : nMoves o L = nMoves o b + nMoves (fun t => o (b + t)) (L - b) := by
        have := nMoves_split o b (L - b); rwa [show b + (L - b) = L by omega] at this
      have c2 : nMoves o b = nMoves o a + nMoves (fun t => o (a + t)) (b - a) := by
        have := nMoves_split o a (b - a); rwa [show a + (b - a) = b by omega] at this
      have c3 := nMoves_pos_of (show 0 < b - a by omega) hoa
      exact ih _ (by omega) c c' hR
    have hcard : S.card < ((Finset.range L).filter (fun t => o t ≠ none)).card := by
      have : nMoves o L = ((Finset.range L).filter (fun t => o t ≠ none)).card := by
        unfold nMoves; congr 1
      omega
    obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := conf) (fun t ht => hS t (by
        have := (Finset.mem_filter.1 ht).1; rw [Finset.mem_range] at this; omega))
    have ha' := Finset.mem_filter.1 ha; have hb' := Finset.mem_filter.1 hb
    rw [Finset.mem_range] at ha' hb'
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b hlt hb'.1 ha'.2 heq
    · exact key b a hlt ha'.1 hb'.2 heq.symm

/-! ### Region runs stay in a box -/

/-- The region-`r` states owned by token `i`. -/
def regStates (I : Inst k m) (reg : Fin m → Fin q) (r : Fin q) (i : Fin k) : Finset (Fin m) :=
  Finset.univ.filter (fun s => I.twin s ≠ none ∧ reg s = r ∧ I.owner s = i)

lemma mem_regStates {I : Inst k m} {reg : Fin m → Fin q} {r : Fin q} {i : Fin k} {s : Fin m} :
    s ∈ regStates I reg r i ↔ I.twin s ≠ none ∧ reg s = r ∧ I.owner s = i := by
  simp [regStates]

/-- In a region-`r` run every token is on its start state, or it started on a region-`r` state and
is on one. -/
lemma regRun_box {I : Inst k m} {reg : Fin m → Fin q} {r : Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hreg : ∀ t < L, ∀ i s, o t = some (i, s) → RegMove I reg r (conf t i) s)
    (hown : ∀ j, I.owner (conf 0 j) = j) :
    ∀ t ≤ L, ∀ i, conf t i = conf 0 i ∨
      (conf 0 i ∈ regStates I reg r i ∧ conf t i ∈ regStates I reg r i) := by
  have howt := owner_conf h hown
  intro t
  induction t with
  | zero => intro _ i; exact Or.inl rfl
  | succ t ih =>
    intro ht i
    have hst := h t (by omega)
    have ih' := ih (by omega)
    cases hot : o t with
    | none =>
      rw [hot] at hst; rw [show conf (t + 1) = conf t from hst]; exact ih' i
    | some p =>
      obtain ⟨j, s⟩ := p
      rw [hot] at hst
      obtain ⟨hcm, hc⟩ := hst
      have hrm := hreg t (by omega) j s hot
      rw [hc]
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        have hsR : s ∈ regStates I reg r i := mem_regStates.2 ⟨hrm.2.1, hrm.2.2.2, hcm.2.1⟩
        have htR : conf t i ∈ regStates I reg r i :=
          mem_regStates.2 ⟨hrm.1, hrm.2.2.1, howt t (by omega) i⟩
        rcases ih' i with h1 | h1
        · exact Or.inr ⟨h1 ▸ htR, hsR⟩
        · exact Or.inr ⟨h1.1, hsR⟩
      · rw [Function.update_of_ne hij]; exact ih' i

/-- **Region runs in products.**  A region-`r` run from `c` can be replaced by one with at most
`∏ i, (n_{r,i} + 1)` moves. -/
theorem regReach_prod {I : Inst k m} {reg : Fin m → Fin q} {r : Fin q} {c c' : Conf k m}
    {N : ℕ} (hown : ∀ j, I.owner (c j) = j) (hR : RegReach I reg r c c' N) :
    ∃ N', N' ≤ ∏ i, ((regStates I reg r i).card + 1) ∧ Reach I c c' N' := by
  classical
  obtain ⟨conf, o, L, hr, h0, hL, hN, hreg⟩ := hR
  subst h0
  set A : ∀ _ : Fin k, Finset (Fin m) := fun i => insert (conf 0 i) (regStates I reg r i) with hA
  have hbox := regRun_box hr hreg hown
  have hin : ReachIn I (Fintype.piFinset A) (conf 0) c' N := by
    refine ⟨conf, o, L, hr, rfl, hL, hN, fun t ht => Fintype.mem_piFinset.2 (fun i => ?_)⟩
    rcases hbox t ht i with h1 | h1
    · rw [h1]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem h1.2
  obtain ⟨N', hN', hR'⟩ := reachIn_short N _ _ hin
  refine ⟨N', le_trans hN' ?_, hR'⟩
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_prod (fun i _ => Finset.card_insert_le _ _)

/-- **Block reduction with product bounds**: every cheapest run has at most
`m + (m + 1) · ∑ r, ∏ i, (n_{r,i} + 1)` moves. -/
theorem block_bound_prod {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hreg : ∀ s s', I.twin s = some s' → reg s = reg s')
    (hsep : Separated I reg) :
    nMoves o L ≤ m + (m + 1) * ∑ r, ∏ i, ((regStates I reg r i).card + 1) :=
  block_bound_run h hown hsym hreg hsep _
    (fun _ a ha _ _ hR => regReach_prod (owner_conf h.1 hown a ha) hR)

/-! ### Two-state regions -/

/-- No two tokens sit on twin states. -/
def Valid (I : Inst k m) (c : Conf k m) : Prop := ∀ i j, i ≠ j → I.twin (c i) ≠ some (c j)

lemma valid_step {I : Inst k m} (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    {c : Conf k m} {i : Fin k} {s : Fin m} (hv : Valid I c) (hm : I.CanMove c i s) :
    Valid I (Function.update c i s) := by
  intro a b hab
  by_cases ha : a = i
  · subst ha
    rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
    exact hm.2.2 b (Ne.symm hab)
  · by_cases hb : b = i
    · subst hb
      rw [Function.update_of_ne ha, Function.update_self]
      intro htw; exact hm.2.2 a ha (hsym _ _ htw)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hv a b hab

lemma valid_run {I : Inst k m} (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (h0 : Valid I (conf 0)) : ∀ t ≤ L, Valid I (conf t) := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht
    have hst := h t (by omega)
    cases hot : o t with
    | none => rw [hot] at hst; rw [show conf (t + 1) = conf t from hst]; exact ih (by omega)
    | some p =>
      obtain ⟨j, s⟩ := p
      rw [hot] at hst
      rw [hst.2]; exact valid_step hsym (ih (by omega)) hst.1

lemma eq_or_eq_of_card_le_two {α : Type*} [DecidableEq α] {S : Finset α} {a b x : α}
    (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (h2 : S.card ≤ 2) : x = a ∨ x = b := by
  by_contra hne
  push Not at hne
  have hsub : ({x, a, b} : Finset α) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have h3 : ({x, a, b} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2]), Finset.card_pair hab]
  have := Finset.card_le_card hsub
  omega

/-- The projected configurations: tokens on which `c` and `c'` agree are frozen. -/
def projC (c c' : Conf k m) (conf : ℕ → Conf k m) (t : ℕ) : Conf k m :=
  fun i => if c i = c' i then c i else conf t i

/-- The projected steps: moves of agreeing tokens become stutters. -/
def projO (c c' : Conf k m) (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) :
    Option (Fin k × Fin m) :=
  match o t with
  | none => none
  | some (i, s) => if c i = c' i then none else some (i, s)

/-- For a token whose start and end states differ, these two are its only region states. -/
lemma two_states_eq {I : Inst k m} {reg : Fin m → Fin q} {r : Fin q}
    (h2 : ∀ i, (regStates I reg r i).card ≤ 2)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hreg : ∀ t < L, ∀ i s, o t = some (i, s) → RegMove I reg r (conf t i) s)
    (hown : ∀ j, I.owner (conf 0 j) = j) {i : Fin k} (hi : conf 0 i ≠ conf L i) {s : Fin m}
    (hs : s ∈ regStates I reg r i) : s = conf 0 i ∨ s = conf L i := by
  classical
  rcases regRun_box h hreg hown L le_rfl i with h1 | h1
  · exact absurd h1.symm hi
  · exact eq_or_eq_of_card_le_two hi h1.1 h1.2 hs (h2 i)

/-- **Projection.**  In a region run from a conflict-free configuration, in which every token owns
at most two region states, freezing the tokens on which start and end agree gives a region run with
the same start and end, whose moves are moves of differing tokens. -/
lemma proj_run {I : Inst k m} {reg : Fin m → Fin q} {r : Fin q}
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (h2 : ∀ i, (regStates I reg r i).card ≤ 2)
    {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hreg : ∀ t < L, ∀ i s, o t = some (i, s) → RegMove I reg r (conf t i) s)
    (hown : ∀ j, I.owner (conf 0 j) = j) (hv : Valid I (conf 0)) :
    IsRun I (projC (conf 0) (conf L) conf) (projO (conf 0) (conf L) o) L ∧
      (∀ t < L, ∀ i s, projO (conf 0) (conf L) o t = some (i, s) →
        RegMove I reg r (projC (conf 0) (conf L) conf t i) s ∧ conf 0 i ≠ conf L i) := by
  classical
  have hvL := valid_run hsym h hv L le_rfl
  refine ⟨fun t ht => ?_, fun t ht i s hot => ?_⟩
  · have hst := h t ht
    unfold projO
    cases hot : o t with
    | none =>
      rw [hot] at hst
      simp only
      funext j; unfold projC; rw [hst]
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hst
      obtain ⟨hcm, hcu⟩ := hst
      simp only
      by_cases hi : conf 0 i = conf L i
      · simp only [hi, ↓reduceIte]
        funext j; unfold projC
        by_cases hj : conf 0 j = conf L j
        · simp [hj]
        · have hji : j ≠ i := fun e => hj (e ▸ hi)
          simp only [hj, ↓reduceIte]; rw [hcu, Function.update_of_ne hji]
      · simp only [hi, ↓reduceIte]
        refine ⟨⟨?_, hcm.2.1, fun j hji => ?_⟩, ?_⟩
        · unfold projC; simp only [hi, ↓reduceIte]; exact hcm.1
        · unfold projC
          by_cases hj : conf 0 j = conf L j
          · simp only [hj, ↓reduceIte]
            have hrm := hreg t ht i s hot
            have hsR : s ∈ regStates I reg r i := mem_regStates.2 ⟨hrm.2.1, hrm.2.2.2, hcm.2.1⟩
            rcases two_states_eq h2 h hreg hown hi hsR with rfl | rfl
            · rw [← hj]; exact hv _ _ (Ne.symm hji)
            · exact hvL _ _ (Ne.symm hji)
          · simp only [hj, ↓reduceIte]; exact hcm.2.2 j hji
        · funext j; unfold projC
          by_cases hji : j = i
          · subst hji; simp only [hi, ↓reduceIte, Function.update_self]
            rw [hcu, Function.update_self]
          · rw [Function.update_of_ne hji]
            by_cases hj : conf 0 j = conf L j
            · simp [hj]
            · simp only [hj, ↓reduceIte]; rw [hcu, Function.update_of_ne hji]
  · unfold projO at hot
    cases hot' : o t with
    | none => rw [hot'] at hot; exact absurd hot (by simp)
    | some p =>
      obtain ⟨i', s'⟩ := p
      rw [hot'] at hot
      simp only at hot
      by_cases hi : conf 0 i' = conf L i'
      · simp [hi] at hot
      · simp only [hi, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hot
        obtain ⟨rfl, rfl⟩ := hot
        refine ⟨?_, hi⟩
        unfold projC; simp only [hi, ↓reduceIte]
        exact hreg t ht _ _ hot'

/-- **Two-state regions.**  If every token owns at most two region-`r` states, a region-`r` run
between conflict-free configurations `c`, `c'` can be replaced by a run with one move per token
on which `c` and `c'` differ. -/
theorem regReach_two {I : Inst k m} {reg : Fin m → Fin q} {r : Fin q}
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (h2 : ∀ i, (regStates I reg r i).card ≤ 2) :
    ∀ d (c c' : Conf k m) N, (Finset.univ.filter (fun i => c i ≠ c' i)).card = d →
      Valid I c → (∀ j, I.owner (c j) = j) → RegReach I reg r c c' N → Reach I c c' d := by
  classical
  intro d
  induction d with
  | zero =>
    intro c c' N hd _ _ _
    have hcc : c = c' := by
      funext i; by_contra hi
      have hm : i ∈ Finset.univ.filter (fun i => c i ≠ c' i) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      rw [Finset.card_eq_zero.1 hd] at hm; simp at hm
    subst hcc
    exact ⟨fun _ => c, fun _ => none, 0, fun t ht => absurd ht (by omega), rfl, rfl,
      by simp [nMoves]⟩
  | succ d ih =>
    intro c c' N hd hv hown hR
    obtain ⟨conf, o, L, hr, h0, hL, _, hreg⟩ := hR
    subst h0; subst hL
    obtain ⟨hpr, hpreg⟩ := proj_run hsym h2 hr hreg hown hv
    set v := projC (conf 0) (conf L) conf with hvdef
    set o' := projO (conf 0) (conf L) o with ho'def
    have hv0 : v 0 = conf 0 := by
      funext i; simp only [hvdef, projC]; split_ifs <;> rfl
    have hvL : v L = conf L := by
      funext i; simp only [hvdef, projC]; split_ifs with hh
      · exact hh
      · rfl
    have hne : conf 0 ≠ conf L := by
      intro he; rw [he] at hd; simp at hd
    have hex : ∃ t, t < L ∧ v (t + 1) ≠ v t := by
      by_contra hno; push Not at hno
      have hc : ∀ t ≤ L, v t = v 0 := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t ih' => intro ht; rw [hno t (by omega), ih' (by omega)]
      exact hne (by rw [← hv0, ← hvL, hc L le_rfl])
    have ht₀ := Nat.find_spec hex
    set t₀ := Nat.find hex with ht₀def
    have hbefore : ∀ t ≤ t₀, v t = v 0 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih' =>
        intro ht
        have hmin := Nat.find_min hex (show t < t₀ by omega)
        push Not at hmin
        rw [hmin (by omega), ih' (by omega)]
    have hst := hpr t₀ ht₀.1
    cases hot : o' t₀ with
    | none =>
      rw [hot] at hst; exact absurd hst ht₀.2
    | some p =>
      obtain ⟨y, s⟩ := p
      rw [hot] at hst
      obtain ⟨hcm, hcu⟩ := hst
      obtain ⟨hrm, hy⟩ := hpreg t₀ ht₀.1 y s hot
      have hvt := hbefore t₀ le_rfl
      rw [hvt, hv0] at hcm hcu
      have hsR : s ∈ regStates I reg r y := by
        have hrm' := hrm
        rw [hvt, hv0] at hrm'
        exact mem_regStates.2 ⟨hrm'.2.1, hrm'.2.2.2, hcm.2.1⟩
      have hs : s = conf L y := by
        rcases two_states_eq h2 hr hreg hown hy hsR with h1 | h1
        · exfalso; apply ht₀.2; rw [hcu, hvt, hv0, h1, Function.update_eq_self]
        · exact h1
      subst hs
      set c₁ := Function.update (conf 0) y (conf L y) with hc₁
      -- one move from `conf 0` to `c₁`
      have hstep : Reach I (conf 0) c₁ 1 := by
        refine ⟨fun t => if t = 0 then conf 0 else c₁, fun _ => some (y, conf L y), 1, ?_, by simp,
          by simp, by simp [nMoves]⟩
        intro t ht
        have h0 : t = 0 := by omega
        subst h0
        simp only [Nat.zero_add, one_ne_zero, ↓reduceIte]
        exact ⟨hcm, rfl⟩
      -- the rest of the projected run
      have hrest : RegReach I reg r c₁ (conf L)
          (nMoves (fun t => o' (t₀ + 1 + t)) (L - (t₀ + 1))) := by
        refine ⟨fun t => v (t₀ + 1 + t), fun t => o' (t₀ + 1 + t), L - (t₀ + 1), ?_, ?_, ?_, rfl,
          ?_⟩
        · intro t ht
          have := hpr (t₀ + 1 + t) (by omega)
          dsimp only
          rw [show t₀ + 1 + (t + 1) = t₀ + 1 + t + 1 by omega]
          exact this
        · simp only [Nat.add_zero]; rw [hcu]
        · simp only; rw [show t₀ + 1 + (L - (t₀ + 1)) = L by omega, hvL]
        · intro t ht i s' hot'
          exact (hpreg (t₀ + 1 + t) (by omega) i s' hot').1
      have hd₁ : (Finset.univ.filter (fun i => c₁ i ≠ conf L i)).card = d := by
        have he : Finset.univ.filter (fun i => c₁ i ≠ conf L i) =
            (Finset.univ.filter (fun i => conf 0 i ≠ conf L i)).erase y := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hc₁]
          by_cases hiy : i = y
          · subst hiy; simp
          · rw [Function.update_of_ne hiy]; simp [hiy]
        rw [he, Finset.card_erase_of_mem (show y ∈ Finset.univ.filter (fun i => conf 0 i ≠ conf L i)
          from Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩), hd]
        rfl
      have hv₁ : Valid I c₁ := valid_step hsym hv hcm
      have hown₁ : ∀ j, I.owner (c₁ j) = j := by
        intro j
        by_cases hjy : j = y
        · subst hjy; rw [hc₁, Function.update_self]; exact hcm.2.1
        · rw [hc₁, Function.update_of_ne hjy]; exact hown j
      have := reach_trans hstep (ih c₁ (conf L) _ hd₁ hv₁ hown₁ hrest)
      rwa [Nat.add_comm] at this

/-- **Block reduction for two-state regions.**  If every token owns at most two states in every
region (rings and bridges of the token graph; e.g. a pseudoforest token graph), every cheapest run
from a conflict-free configuration has at most `m + (m + 1) · q · k` moves. -/
theorem block_bound_two {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hreg : ∀ s s', I.twin s = some s' → reg s = reg s')
    (hsep : Separated I reg) (hval : Valid I (conf 0))
    (h2 : ∀ r i, (regStates I reg r i).card ≤ 2) :
    nMoves o L ≤ m + (m + 1) * (q * k) := by
  classical
  have hb := block_bound_run h hown hsym hreg hsep (fun _ => k) (fun r a ha c' N hR =>
    ⟨_, (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]),
      regReach_two hsym (h2 r) _ _ _ N rfl (valid_run hsym h.1 hval a ha)
        (owner_conf h.1 hown a ha) hR⟩)
  rwa [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin] at hb

open Classical in
/-- **Mixed block bound.**  Two-state regions contribute `k`, the others the product bound. -/
theorem block_bound_mixed {I : Inst k m} {reg : Fin m → Fin q} {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j)
    (hsym : ∀ s s', I.twin s = some s' → I.twin s' = some s)
    (hreg : ∀ s s', I.twin s = some s' → reg s = reg s')
    (hsep : Separated I reg) (hval : Valid I (conf 0)) :
    nMoves o L ≤ m + (m + 1) * ∑ r, (if ∀ i, (regStates I reg r i).card ≤ 2 then k
      else ∏ i, ((regStates I reg r i).card + 1)) := by
  refine block_bound_run h hown hsym hreg hsep _ (fun r a ha c' N hR => ?_)
  by_cases h2 : ∀ i, (regStates I reg r i).card ≤ 2
  · rw [ite_eq_left_iff.2 (fun hn => absurd h2 hn)]
    exact ⟨_, (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]),
      regReach_two hsym h2 _ _ _ N rfl (valid_run hsym h.1 hval a ha)
        (owner_conf h.1 hown a ha) hR⟩
  · rw [ite_eq_right_iff.2 (fun hc => absurd hc h2)]
    exact regReach_prod (owner_conf h.1 hown a ha) hR

end MX
