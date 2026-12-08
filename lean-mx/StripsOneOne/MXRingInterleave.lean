import StripsOneOne.MXInterleaveProbe

/-!
# Rings and bridged components (interleaving–deletion probe, HANDOFF.md §47)

`MXInterleaveProbe.lean` proves the interleaving–deletion conjecture for forest token twin graphs
(`forest_bound`).  This file proves it for **rings** (the token twin graph is a cycle, any number of
parallel locks) and reduces the general case to **components** joined by lock bridges; together:
**polynomial bounds whenever every 2-edge-connected component of the token twin graph is a cycle
or a single token** (`cactus_bound`, `cactus_shortest`).

**Tools.**
* Counting on the time line: `rg_exists_rise`, `rg_fall_card` (falls ≤ rises + 1),
  **`rg_count_split`** (if every event-free interval has `≤ B` marked times, `[a, L)` has
  `≤ e (B + 1) + B`, `e` the number of events).
* Windows: `isRun_window`, `nMoves_window`; the splice of a run into a window (`spConf`, `spStep`,
  `spRun`, `spWalkEq`, `sp_delFree`); **`WDelFree.window`**: windows of walk-deletion-free runs are
  walk-deletion-free.  `WDelFree.of_walkEq`: so are walk-equivalent runs.
* Inert tokens: `inertInst I Z` removes every twin pair touching a state of `Z`;
  **`WDelFree.inert'`**: if the `Z`-tokens do not move and the twins of their states are never
  entered by their owners, the run stays walk-deletion-free in `inertInst I Z` (`WDelFree.inert`:
  the idle version).
* `forest_of_levels`: an injective level changing by `1` along locks gives the lock bridges needed by
  `forest_bound`.

**Rings** (`IsTokRing`: ring tokens at positions `0, …, n - 1`, `n ≥ 3`, locks only between cyclic
neighbours; `isTokRing_fin`: the standard ring on `Fin k`).
* A step is *quiet* (`QuietAt`) unless it enters or leaves a free state (`FreeSt`) or a wall (a
  closed pair, `InPair`).  **`rg_events_card`**: at most `m + k (m + 1) + k² m² + k² (m² + 1)`
  steps are not quiet (free entries once each by the return property, walls by `ll_card`, exits by
  `rg_fall_card`).
* **`rg_quiet_bound`**: an interval of quiet steps has at most `m + k² (2m² + 4m + 2)` moves.  If
  some ring token is frozen at its start (on a free state or in a wall: `frozen_free`,
  `frozen_pair`), the window with that token's locks made inert is a walk-deletion-free run on a
  path (levels `rgLev`), so `forest_bound` applies.  Otherwise every ring token points to a
  neighbour, without walls all point in the same direction (`ring_close`, `rg_cyc`), quiet steps
  keep this (`ring_step`), and then each state is entered at most once (`ring_once`).
* **`ring_bound`**, `ring_shortest`: walk-deletion-free (in particular cheapest) runs on rings have
  at most `ringBound k m = E (B + 1) + B` moves, `E = m + k (m + 1) + k² m² + k² (m² + 1)`,
  `B = m + k² (2m² + 4m + 2)`, i.e. `O(k⁴ m⁴)`.  (The paper decomposes at wall events and applies the
  forest bound between walls; here one frozen token per quiet interval suffices.)

**Components.**
* **`comp_block`**: if no token of `C` enters a bridge state (twin owned outside `C`) in `[p, q)`,
  the moves of `C` there are replayed first as a block (`split_run`; the other tokens never
  conflict), and the block is a walk-deletion-free run of `inertInst I Cᶜ` in which only `C` moves.
* `comp_moves`, **`comp_reduction`**: if all locks between different components are lock bridges and
  `P₂` bounds such single-component runs, every walk-deletion-free run has at most
  `k (k² (2m² + 4m + 2) (P₂ + 1) + P₂)` moves (bridge entries by `lockBridge_bound`).
* **`cactus_bound`**, `cactus_shortest`: with `P₂ = ringBound k m` for components that are rings or
  have no internal locks.

**Open** (HANDOFF.md §47): 2-edge-connected components that are not cycles (the bowtie — two
cycles sharing a token —, theta graphs, ladders, the cubic-girth family).  By `comp_reduction` a
polynomial bound `P₂` for walk-deletion-free runs on such components is all that is missing.
-/

namespace MX

variable {k m : ℕ}

/-! ### Counting on the time line -/

/-- A discrete intermediate value step: if `P` fails at `a` and holds at `b ≥ a`, it rises at
some `τ ∈ [a, b)`. -/
lemma rg_exists_rise (P : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (ha : ¬ P a) (hb : P b) :
    ∃ τ, a ≤ τ ∧ τ < b ∧ ¬ P τ ∧ P (τ + 1) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact absurd hb ha
  | succ b ih =>
    rcases Nat.lt_or_ge b a with h | h
    · have : a = b + 1 := by omega
      subst this; exact absurd hb ha
    · by_cases hP : P b
      · obtain ⟨τ, h1, h2, h3, h4⟩ := ih h hP
        exact ⟨τ, h1, by omega, h3, h4⟩
      · exact ⟨b, h, by omega, hP, hb⟩

/-- Falls of a predicate are at most one more than its rises. -/
lemma rg_fall_card (P : ℕ → Prop) [DecidablePred P] (L : ℕ) :
    ((Finset.range L).filter (fun t => P t ∧ ¬ P (t + 1))).card ≤
      ((Finset.range L).filter (fun t => ¬ P t ∧ P (t + 1))).card + 1 := by
  apply card_le_of_between
  intro a ha a' ha' hlt
  rw [Finset.mem_filter, Finset.mem_range] at ha ha'
  obtain ⟨τ, h1, h2, h3, h4⟩ := rg_exists_rise P (by omega : a + 1 ≤ a') ha.2.2 ha'.2.1
  exact ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h3, h4⟩, by omega, h2⟩

/-- **Splitting the time line at events.**  If every event-free interval contains at most `B`
times of `M`, then `[a, L)` contains at most `e (B + 1) + B` of them, `e` the number of events. -/
lemma rg_count_split (M Ev : ℕ → Prop) [DecidablePred M] [DecidablePred Ev] (B L : ℕ)
    (hq : ∀ p q, p ≤ q → q ≤ L → (∀ t, p ≤ t → t < q → ¬ Ev t) →
      ((Finset.Ico p q).filter M).card ≤ B) :
    ∀ n a, L - a = n → a ≤ L → ((Finset.Ico a L).filter M).card ≤
      ((Finset.Ico a L).filter Ev).card * (B + 1) + B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn haL
  by_cases hE : ∃ t, a ≤ t ∧ t < L ∧ Ev t
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec hE
    have hmin : ∀ t, a ≤ t → t < Nat.find hE → ¬ Ev t := fun t ha ht hev =>
      absurd (Nat.find_min' hE ⟨ha, by omega, hev⟩) (by omega)
    have hA := hq a (Nat.find hE) h1 (by omega) hmin
    have hB := ih (L - (Nat.find hE + 1)) (by omega) (Nat.find hE + 1) rfl (by omega)
    have hsubE : insert (Nat.find hE) ((Finset.Ico (Nat.find hE + 1) L).filter Ev) ⊆
        (Finset.Ico a L).filter Ev := by
      intro t ht
      rw [Finset.mem_insert] at ht
      rw [Finset.mem_filter, Finset.mem_Ico]
      rcases ht with rfl | ht
      · exact ⟨⟨h1, h2⟩, h3⟩
      · rw [Finset.mem_filter, Finset.mem_Ico] at ht; exact ⟨⟨by omega, ht.1.2⟩, ht.2⟩
    have hcE := Finset.card_le_card hsubE
    rw [Finset.card_insert_of_notMem (by simp)] at hcE
    have hsubM : (Finset.Ico a L).filter M ⊆ ((Finset.Ico a (Nat.find hE)).filter M ∪
        {Nat.find hE}) ∪ (Finset.Ico (Nat.find hE + 1) L).filter M := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_Ico] at ht
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      rcases lt_trichotomy t (Nat.find hE) with h | h | h
      · left; left; exact ⟨⟨ht.1.1, h⟩, ht.2⟩
      · left; right; exact h
      · right; exact ⟨⟨h, ht.1.2⟩, ht.2⟩
    have hcM := (Finset.card_le_card hsubM).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_singleton] at hcM
    have hm := Nat.mul_le_mul_right (B + 1) hcE
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  · push Not at hE
    have := hq a L haL le_rfl (fun t h1 h2 => hE t h1 h2)
    omega

/-! ### Windows of walk-deletion-free runs -/

section Window

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A window of a run is a run. -/
lemma isRun_window (h : IsRun I conf o L) {p n : ℕ} (hpn : p + n ≤ L) :
    IsRun I (fun t => conf (p + t)) (fun t => o (p + t)) n := fun t ht => h (p + t) (by omega)

lemma walkOf_add (o : ℕ → Option (Fin k × Fin m)) (a b : ℕ) (z : Fin k) :
    walkOf o (a + b) z = walkOf o a z ++ walkOf (fun t => o (a + t)) b z := by
  unfold walkOf
  rw [List.range_add, List.filterMap_append, List.filterMap_map]
  rfl

lemma walkOf_congr {o o' : ℕ → Option (Fin k × Fin m)} {n : ℕ} (h : ∀ t < n, o' t = o t)
    (z : Fin k) : walkOf o' n z = walkOf o n z := by
  unfold walkOf
  apply List.filterMap_congr
  intro t ht
  rw [h t (List.mem_range.1 ht)]

/-- The moves of a window are counted by the moves of the run in the window. -/
lemma nMoves_window (o : ℕ → Option (Fin k × Fin m)) (p n : ℕ) :
    nMoves (fun t => o (p + t)) n =
      ((Finset.Ico p (p + n)).filter (fun t => o t ≠ none)).card := by
  classical
  unfold nMoves
  have : (Finset.Ico p (p + n)).filter (fun t => o t ≠ none) =
      ((Finset.range n).filter (fun t => o (p + t) ≠ none)).image (fun t => p + t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨t - p, ⟨by omega, by rw [show p + (t - p) = t by omega]; exact h3⟩, by omega⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, h2⟩
  rw [this, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]

end Window

section Splice

variable (conf c : ℕ → Conf k m) (o o' : ℕ → Option (Fin k × Fin m)) (p q n : ℕ)

/-- The run with the window `[p, q]` replaced by a run `c` of length `n`. -/
def spConf (t : ℕ) : Conf k m :=
  if t ≤ p then conf t else if t ≤ p + n then c (t - p) else conf (t - p - n + q)

/-- The steps of the spliced run. -/
def spStep (t : ℕ) : Option (Fin k × Fin m) :=
  if t < p then o t else if t < p + n then o' (t - p) else o (t - p - n + q)

end Splice

section SpliceLemmas

variable {conf c : ℕ → Conf k m} {o o' : ℕ → Option (Fin k × Fin m)} {p q n : ℕ}

lemma spConf_pre {t : ℕ} (ht : t ≤ p) : spConf conf c p q n t = conf t := by
  unfold spConf; rw [ite_eq_left ht]

lemma spConf_mid (hc0 : c 0 = conf p) {t : ℕ} (h1 : p ≤ t) (h2 : t ≤ p + n) :
    spConf conf c p q n t = c (t - p) := by
  unfold spConf
  by_cases ht : t ≤ p
  · rw [ite_eq_left ht]
    have : t = p := by omega
    subst this; rw [Nat.sub_self, hc0]
  · rw [ite_eq_right ht, ite_eq_left h2]

lemma spConf_post (hc0 : c 0 = conf p) (hcn : c n = conf q) {t : ℕ} (h : p + n ≤ t) :
    spConf conf c p q n t = conf (t - p - n + q) := by
  unfold spConf
  by_cases ht : t ≤ p
  · rw [ite_eq_left ht]
    have h0 : n = 0 := by omega
    have : t = p := by omega
    subst h0 this
    rw [show t - t - 0 + q = q by omega, ← hcn, hc0]
  · rw [ite_eq_right ht]
    by_cases h2 : t ≤ p + n
    · rw [ite_eq_left h2]
      have : t = p + n := by omega
      subst this
      rw [show p + n - p - n + q = q by omega, show p + n - p = n by omega, hcn]
    · rw [ite_eq_right h2]

lemma spStep_pre {t : ℕ} (ht : t < p) : spStep o o' p q n t = o t := by
  unfold spStep; rw [ite_eq_left ht]

lemma spStep_mid {t : ℕ} (h1 : p ≤ t) (h2 : t < p + n) : spStep o o' p q n t = o' (t - p) := by
  unfold spStep; rw [ite_eq_right (by omega), ite_eq_left h2]

lemma spStep_post {t : ℕ} (h : p + n ≤ t) : spStep o o' p q n t = o (t - p - n + q) := by
  unfold spStep; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

variable {I : Inst k m} {L : ℕ}

/-- **The spliced run is a run.** -/
theorem spRun (h : IsRun I conf o L) (h' : IsRun I c o' n) (hc0 : c 0 = conf p)
    (hcn : c n = conf q) (hpq : p ≤ q) (hqL : q ≤ L) :
    IsRun I (spConf conf c p q n) (spStep o o' p q n) (p + n + (L - q)) := by
  intro t ht
  rcases Nat.lt_or_ge t p with h1 | h1
  · rw [spStep_pre h1, spConf_pre (by omega : t + 1 ≤ p), spConf_pre (by omega : t ≤ p)]
    exact h t (by omega)
  rcases Nat.lt_or_ge t (p + n) with h2 | h2
  · rw [spStep_mid h1 h2, spConf_mid hc0 (by omega : p ≤ t + 1) (by omega : t + 1 ≤ p + n),
      spConf_mid hc0 h1 (by omega : t ≤ p + n), show t + 1 - p = t - p + 1 by omega]
    exact h' (t - p) (by omega)
  · rw [spStep_post h2, spConf_post hc0 hcn (by omega : p + n ≤ t + 1),
      spConf_post hc0 hcn h2, show t + 1 - p - n + q = t - p - n + q + 1 by omega]
    exact h (t - p - n + q) (by omega)

/-- **The spliced run is walk-equivalent to the run** if the inserted run is walk-equivalent to the
window. -/
theorem spWalkEq (hpq : p ≤ q) (hqL : q ≤ L)
    (hweq : ∀ z, walkOf o' n z = walkOf (fun t => o (p + t)) (q - p) z) :
    WalkEq conf o L (spConf conf c p q n) (spStep o o' p q n) (p + n + (L - q)) := by
  refine ⟨spConf_pre (Nat.zero_le _), fun z => ?_⟩
  rw [walkOf_add, walkOf_add]
  have hL : walkOf o L z = walkOf o (p + (q - p) + (L - q)) z := by
    congr 1; omega
  rw [hL, walkOf_add, walkOf_add]
  have e1 : walkOf (spStep o o' p q n) p z = walkOf o p z :=
    walkOf_congr (fun t ht => spStep_pre ht) z
  have e2 : walkOf (fun t => spStep o o' p q n (p + t)) n z = walkOf o' n z :=
    walkOf_congr (fun t ht => by rw [spStep_mid (by omega) (by omega), Nat.add_sub_cancel_left]) z
  have e3 : walkOf (fun t => spStep o o' p q n (p + n + t)) (L - q) z =
      walkOf (fun t => o (p + (q - p) + t)) (L - q) z :=
    walkOf_congr (fun t ht => by
      rw [spStep_post (by omega)]; congr 1; omega) z
  rw [e1, e2, e3, hweq z]

/-- Deletion-freeness of a spliced run passes to the inserted run. -/
theorem sp_delFree (h : IsRun I conf o L) (h' : IsRun I c o' n) (hc0 : c 0 = conf p)
    (hcn : c n = conf q) (hpq : p ≤ q) (hqL : q ≤ L)
    (hdf : DelFree I (spConf conf c p q n) (spStep o o' p q n) (p + n + (L - q))) :
    DelFree I c o' n := by
  have hG := spRun h h' hc0 hcn hpq hqL
  rw [delFree_iff h']
  intro K T₀ R hwin hcov z hz hmv
  have hmid : ∀ x, x ≤ n → spConf conf c p q n (x + p) = c x := fun x hx => by
    rw [spConf_mid hc0 (by omega) (by omega), Nat.add_sub_cancel]
  refine (delFree_iff hG).1 hdf K (fun z => min (T₀ z) (R z) + p) (fun z => R z + p) ?_ ?_ z hz ?_
  · intro w hw
    obtain ⟨h1, h2⟩ := hwin w hw
    refine ⟨by omega, ?_⟩
    rw [hmid _ h1, hmid _ (by omega)]
    rcases le_total (T₀ w) (R w) with h3 | h3
    · rw [min_eq_left h3, h2]
    · rw [min_eq_right h3]
  · intro t ht i s hot hnd w hw hwi h1 h2 htw
    beta_reduce at h1 h2 htw hnd
    have hRw := (hwin w hw).1
    have hT : T₀ w ≤ t - p := by
      rcases le_total (T₀ w) (R w) with h3 | h3
      · rw [min_eq_left h3] at h1; omega
      · rw [min_eq_right h3] at h1; omega
    rw [spStep_mid (by omega) (by omega)] at hot
    rw [hmid _ (by omega), min_eq_left (by omega)] at htw
    refine hcov (t - p) (by omega) i s hot ?_ w hw hwi hT (by omega) htw
    rintro ⟨hiK, h3, h4⟩
    exact hnd ⟨hiK, by have := min_le_left (T₀ i) (R i); omega, by omega⟩
  · obtain ⟨t, h1, h2, s, hot⟩ := hmv
    have hRz := (hwin z hz).1
    refine ⟨t + p, by have := min_le_left (T₀ z) (R z); omega, by omega, s, ?_⟩
    rw [spStep_mid (by omega) (by omega), Nat.add_sub_cancel]
    exact hot

end SpliceLemmas

/-- **Windows of walk-deletion-free runs are walk-deletion-free.**  A walk-equivalent run of the
window `[p, q]` is spliced into the run; the result is walk-equivalent to the run, hence
deletion-free, and deletion-freeness passes to the inserted part. -/
theorem WDelFree.window {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hw : WDelFree I conf o L) {p q : ℕ} (hpq : p ≤ q)
    (hqL : q ≤ L) :
    WDelFree I (fun t => conf (p + t)) (fun t => o (p + t)) (q - p) := by
  intro c o' n h' hweq
  have hc0 : c 0 = conf p := by rw [hweq.1]; rfl
  have hrw := isRun_window h (show p + (q - p) ≤ L by omega)
  have hcn : c n = conf q := by
    funext z
    rw [conf_end_walk h' z, hweq.2 z, hweq.1, ← conf_end_walk hrw z,
      show p + (q - p) = q by omega]
  exact sp_delFree h h' hc0 hcn hpq hqL
    (hw _ _ _ (spRun h h' hc0 hcn hpq hqL) (spWalkEq hpq hqL hweq.2))


/-! ### Idle tokens and inert instances -/

/-- Token `w` does not move in the first `L` steps. -/
def Idle (o : ℕ → Option (Fin k × Fin m)) (w : Fin k) (L : ℕ) : Prop :=
  ∀ t < L, ∀ s, o t ≠ some (w, s)

lemma walkOf_nil_of_idle {o : ℕ → Option (Fin k × Fin m)} {w : Fin k} {L : ℕ} (h : Idle o w L) :
    walkOf o L w = [] := by
  unfold walkOf
  rw [List.filterMap_eq_nil_iff]
  intro t ht
  rw [List.mem_range] at ht
  cases hot : o t with
  | none => rfl
  | some st =>
    obtain ⟨i, s⟩ := st
    simp only [tgtOf]
    rw [ite_eq_right]
    rintro rfl
    exact h t ht s hot

lemma idle_of_walkOf_nil {o : ℕ → Option (Fin k × Fin m)} {w : Fin k} {L : ℕ}
    (h : walkOf o L w = []) : Idle o w L := by
  unfold walkOf at h
  rw [List.filterMap_eq_nil_iff] at h
  intro t ht s hot
  have := h t (List.mem_range.2 ht)
  rw [hot] at this
  simp [tgtOf] at this

section Idle

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- An idle token stays where it is. -/
lemma conf_idle (h : IsRun I conf o L) {w : Fin k} (hw : Idle o w L) :
    ∀ t ≤ L, conf t w = conf 0 w := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [← ih (by omega)]
    have hs := h t (by omega)
    cases hot : o t with
    | none => rw [hot] at hs; rw [hs]
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hs
      have hiw : w ≠ i := fun e => hw t (by omega) s (by rw [hot, e])
      rw [hs.2, Function.update_of_ne hiw]

/-- Runs keep every token on its own states. -/
lemma run_owner (h : IsRun I conf o L) (h0 : ∀ j, I.owner (conf 0 j) = j) :
    ∀ t ≤ L, ∀ j, I.owner (conf t j) = j := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht j
    have hs := h t (by omega)
    cases hot : o t with
    | none => rw [hot] at hs; rw [hs]; exact ih (by omega) j
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hs
      rw [hs.2]
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]; exact hs.1.2.1
      · rw [Function.update_of_ne hji]; exact ih (by omega) j

end Idle

/-- The instance with every twin pair that touches a state of a token of `Z` removed. -/
def inertInst (I : Inst k m) (Z : Finset (Fin k)) : Inst k m where
  owner := I.owner
  edge := I.edge
  twin := fun s => (I.twin s).bind
    (fun s' => if I.owner s ∈ Z ∨ I.owner s' ∈ Z then none else some s')

lemma inertInst_twin {I : Inst k m} {Z : Finset (Fin k)} {s s' : Fin m} :
    (inertInst I Z).twin s = some s' ↔ I.twin s = some s' ∧ I.owner s ∉ Z ∧ I.owner s' ∉ Z := by
  show (I.twin s).bind _ = _ ↔ _
  cases h : I.twin s with
  | none => simp
  | some x =>
    simp only [Option.bind_some, Option.some.injEq]
    split_ifs with hx
    · simp only [false_iff]
      rintro ⟨rfl, h1, h2⟩
      tauto
    · constructor
      · intro e; cases e; push Not at hx; exact ⟨rfl, hx⟩
      · rintro ⟨rfl, -⟩; rfl

lemma inertInst_symm {I : Inst k m} (hI : I.SymmTwin) (Z : Finset (Fin k)) :
    (inertInst I Z).SymmTwin := by
  intro a b h
  obtain ⟨h1, h2, h3⟩ := inertInst_twin.1 h
  exact inertInst_twin.2 ⟨hI _ _ h1, h3, h2⟩

lemma isRun_inert {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (Z : Finset (Fin k)) : IsRun (inertInst I Z) conf o L := by
  intro t ht
  have hs := h t ht
  cases hot : o t with
  | none => rw [hot] at hs; exact hs
  | some st =>
    obtain ⟨i, s⟩ := st
    rw [hot] at hs
    exact ⟨⟨hs.1.1, hs.1.2.1, fun j hj htw => hs.1.2.2 j hj (inertInst_twin.1 htw).1⟩, hs.2⟩

lemma mem_walkOf {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} {w : Fin k} {s : Fin m} :
    s ∈ walkOf o L w ↔ ∃ t < L, o t = some (w, s) := by
  unfold walkOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, hts⟩
    refine ⟨t, List.mem_range.1 ht, ?_⟩
    cases hot : o t with
    | none => rw [hot] at hts; simp [tgtOf] at hts
    | some st =>
      obtain ⟨i, x⟩ := st
      rw [hot] at hts
      simp only [tgtOf] at hts
      split_ifs at hts with hiw
      · cases hts; rw [hiw]
  · rintro ⟨t, ht, hot⟩
    exact ⟨t, List.mem_range.2 ht, by rw [hot]; simp [tgtOf]⟩

/-- **Inert tokens.**  Let the tokens of `Z` not move, and let the twin of each of their states
never be entered by its owner.  Then removing all twin pairs that touch `Z`-states keeps the run
walk-deletion-free.  (Walk-equivalent runs make the same moves per token, so the removed twin pairs
never block a move nor cover a window.) -/
theorem WDelFree.inert' {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (hw : WDelFree I conf o L)
    (hown0 : ∀ j, I.owner (conf 0 j) = j) (Z : Finset (Fin k)) (hZ : ∀ z ∈ Z, Idle o z L)
    (hZt : ∀ z ∈ Z, ∀ s', I.twin (conf 0 z) = some s' → ∀ t < L, o t ≠ some (I.owner s', s')) :
    WDelFree (inertInst I Z) conf o L := by
  intro c o' n h' hweq
  have hid : ∀ w, Idle o w L → Idle o' w n := fun w hwi =>
    idle_of_walkOf_nil (by rw [hweq.2 w]; exact walkOf_nil_of_idle hwi)
  have hent : ∀ w x, (∀ t < L, o t ≠ some (w, x)) → ∀ t < n, o' t ≠ some (w, x) := by
    intro w x hno t ht hot
    obtain ⟨t', ht', hot'⟩ := mem_walkOf.1 (by rw [← hweq.2 w]; exact mem_walkOf.2 ⟨t, ht, hot⟩)
    exact hno t' ht' hot'
  have hc0 : c 0 = conf 0 := hweq.1
  have hownc : ∀ t ≤ n, ∀ j, I.owner (c t j) = j :=
    run_owner (I := inertInst I Z) h' (by rw [hc0]; exact hown0)
  have hconst : ∀ z ∈ Z, ∀ t ≤ n, c t z = conf 0 z := fun z hz t ht => by
    rw [conf_idle h' (hid z (hZ z hz)) t ht, hc0]
  have key : ∀ t, t < n → ∀ i s, o' t = some (i, s) → ∀ x, x ≤ n → ∀ j,
      I.twin s = some (c x j) → (inertInst I Z).twin s = some (c x j) := by
    intro t ht i s hot x hx j htw
    have hs := h' t ht
    rw [hot] at hs
    have hos : I.owner s = i := hs.1.2.1
    refine inertInst_twin.2 ⟨htw, ?_, ?_⟩
    · rw [hos]; intro hi; exact hid i (hZ i hi) t ht s hot
    · rw [hownc x hx j]; intro hj
      rw [hconst j hj x hx] at htw
      have := hZt j hj s (hI _ _ htw)
      rw [hos] at this
      exact hent i s this t ht hot
  have hrunI : IsRun I c o' n := by
    intro t ht
    have hs := h' t ht
    cases hot : o' t with
    | none => rw [hot] at hs; exact hs
    | some st =>
      obtain ⟨i, s⟩ := st
      rw [hot] at hs
      exact ⟨⟨hs.1.1, hs.1.2.1, fun j hji htw =>
        hs.1.2.2 j hji (key t ht i s hot t (by omega) j htw)⟩, hs.2⟩
  have hdf := hw c o' n hrunI hweq
  rw [delFree_iff h']
  intro K T₀ R hwin hcov
  apply (delFree_iff hrunI).1 hdf K T₀ R hwin
  intro t ht i s hot hnd z hz hzi h1 h2 htw
  exact hcov t ht i s hot hnd z hz hzi h1 h2 (key t ht i s hot (T₀ z) (by omega) z htw)

/-- **Inert tokens** (idle version): the tokens of `Z` and the owners of the twins of their states
do not move. -/
theorem WDelFree.inert {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (hw : WDelFree I conf o L)
    (hown0 : ∀ j, I.owner (conf 0 j) = j) (Z : Finset (Fin k)) (hZ : ∀ z ∈ Z, Idle o z L)
    (hZt : ∀ z ∈ Z, ∀ s', I.twin (conf 0 z) = some s' → Idle o (I.owner s') L) :
    WDelFree (inertInst I Z) conf o L :=
  WDelFree.inert' hI hw hown0 Z hZ (fun z hz s' htw t ht => hZt z hz s' htw t ht s')

/-! ### Levels give forests -/

/-- **Path levels give lock bridges.**  If the tokens that share locks carry an injective level
that changes by exactly `1` along every twin pair of different owners, then every adjacent pair of
tokens is a lock bridge (cut at the level of `z`): the hypothesis of `forest_bound`. -/
theorem forest_of_levels {I : Inst k m} (S : Finset (Fin k)) (lev : Fin k → ℕ)
    (hlev : ∀ a ∈ S, ∀ b ∈ S, lev a = lev b → a = b)
    (hS : ∀ s s', I.twin s = some s' → I.owner s ≠ I.owner s' → I.owner s ∈ S ∧
      I.owner s' ∈ S ∧ (lev (I.owner s') = lev (I.owner s) + 1 ∨
        lev (I.owner s) = lev (I.owner s') + 1)) :
    ∀ z u : Fin k, z ≠ u → (bstates I z u).Nonempty → ∃ A, IsLockBridge I A z u := by
  classical
  intro z u hzu ⟨s, hs⟩
  obtain ⟨hos, s', htw, hos'⟩ := mem_bstates.1 hs
  obtain ⟨hzS, huS, hst⟩ := hS s s' htw (by rw [hos, hos']; exact hzu)
  rw [hos] at hzS hst
  rw [hos'] at huS hst
  rcases hst with h1 | h1
  · refine ⟨Finset.univ.filter (fun w => lev w ≤ lev z), by simp, by simp; omega, ?_⟩
    intro a a' hta ha ha'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha ha'
    have hne : I.owner a ≠ I.owner a' := fun e => by rw [e] at ha; omega
    obtain ⟨haS, ha'S, h2⟩ := hS a a' hta hne
    rcases h2 with h2 | h2
    · exact ⟨hlev _ haS z hzS (by omega), hlev _ ha'S u huS (by omega)⟩
    · omega
  · refine ⟨Finset.univ.filter (fun w => lev u < lev w), by simp; omega, by simp, ?_⟩
    intro a a' hta ha ha'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha ha'
    have hne : I.owner a ≠ I.owner a' := fun e => by rw [e] at ha; omega
    obtain ⟨haS, ha'S, h2⟩ := hS a a' hta hne
    rcases h2 with h2 | h2
    · omega
    · exact ⟨hlev _ haS z hzS (by omega), hlev _ ha'S u huS (by omega)⟩


/-! ### Cyclic positions -/

/-- The cyclic successor of a position in `[0, n)`. -/
def rgNext (n a : ℕ) : ℕ := if a + 1 = n then 0 else a + 1

/-- The cyclic predecessor of a position in `[0, n)`. -/
def rgPrev (n a : ℕ) : ℕ := if a = 0 then n - 1 else a - 1

/-- The neighbour of a position in direction `d` (`true`: successor, `false`: predecessor). -/
def rgDir (n : ℕ) (d : Bool) (a : ℕ) : ℕ := cond d (rgNext n a) (rgPrev n a)

lemma rg_dir_back {n a : ℕ} (ha : a < n) (d : Bool) : rgDir n (!d) (rgDir n d a) = a := by
  cases d <;> simp only [rgDir, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false,
    rgNext, rgPrev] <;> split_ifs <;> (try contradiction) <;> omega

lemma rg_dir_back' {n a : ℕ} (ha : a < n) (d : Bool) : rgDir n d (rgDir n (!d) a) = a := by
  have := rg_dir_back ha (!d)
  rwa [Bool.not_not] at this

lemma rg_dir_ne {n a : ℕ} (hn : 3 ≤ n) (d : Bool) : rgDir n d a ≠ a := by
  cases d <;> simp only [rgDir, Bool.cond_true, Bool.cond_false, rgNext, rgPrev] <;> split_ifs <;>
    omega

lemma rg_dir_two {n a b : ℕ} (hn : 3 ≤ n) (d : Bool)
    (h1 : b = rgDir n d a) (h2 : a = rgDir n d b) : False := by
  cases d <;> simp only [rgDir, Bool.cond_true, Bool.cond_false, rgNext, rgPrev] at h1 h2 <;>
    split_ifs at h1 h2 <;> omega

/-- A level along the ring cut open behind position `pf`. -/
def rgLev (n pf a : ℕ) : ℕ := if pf < a then a - pf - 1 else a + n - pf - 1

lemma rgLev_inj {n pf a b : ℕ} (ha : a < n) (hb : b < n) (hf : pf < n)
    (h : rgLev n pf a = rgLev n pf b) : a = b := by
  unfold rgLev at h; split_ifs at h <;> omega

lemma rgLev_step {n pf a b : ℕ} (ha : a < n) (hb : b < n) (hf : pf < n) (haf : a ≠ pf)
    (hbf : b ≠ pf) (hadj : b = rgNext n a ∨ b = rgPrev n a) :
    rgLev n pf b = rgLev n pf a + 1 ∨ rgLev n pf a = rgLev n pf b + 1 := by
  unfold rgLev rgNext rgPrev at *
  split_ifs at hadj ⊢ <;> omega

/-- Propagation around the cycle of positions. -/
lemma rg_cyc_nat (n : ℕ) (d : Bool) (Q : ℕ → Prop) (hQ : ∀ j < n, Q j → Q (rgDir n d j))
    (a : ℕ) (ha : a < n) (h : Q a) : ∀ j < n, Q j := by
  cases d
  · have down : ∀ b, b < n → Q b → ∀ i ≤ b, Q (b - i) := by
      intro b hb hQb i
      induction i with
      | zero => intro _; rw [Nat.sub_zero]; exact hQb
      | succ i ih =>
        intro hi
        have := hQ (b - i) (by omega) (ih (by omega))
        simp only [rgDir, Bool.cond_false, rgPrev] at this
        rw [ite_eq_right (by omega)] at this
        rwa [show b - (i + 1) = b - i - 1 by omega]
    have h0 : Q 0 := by
      have := down a ha h a le_rfl
      rwa [Nat.sub_self] at this
    have hlast : Q (n - 1) := by
      have := hQ 0 (by omega) h0
      simp only [rgDir, Bool.cond_false, rgPrev, ↓reduceIte] at this
      exact this
    intro j hj
    have := down (n - 1) (by omega) hlast (n - 1 - j) (by omega)
    rwa [show n - 1 - (n - 1 - j) = j by omega] at this
  · have up : ∀ b, Q b → ∀ i, b + i < n → Q (b + i) := by
      intro b hQb i
      induction i with
      | zero => intro _; rw [Nat.add_zero]; exact hQb
      | succ i ih =>
        intro hi
        have := hQ (b + i) (by omega) (ih (by omega))
        simp only [rgDir, Bool.cond_true, rgNext] at this
        rw [ite_eq_right (by omega)] at this
        rwa [show b + (i + 1) = b + i + 1 by omega]
    have hlast : Q (n - 1) := by
      have := up a h (n - 1 - a) (by omega)
      rwa [show a + (n - 1 - a) = n - 1 by omega] at this
    have h0 : Q 0 := by
      have := hQ (n - 1) (by omega) hlast
      simp only [rgDir, Bool.cond_true, rgNext] at this
      rwa [ite_eq_left (by omega)] at this
    intro j hj
    have := up 0 h0 j (by omega)
    rwa [Nat.zero_add] at this

/-! ### Rings of tokens -/

/-- **A ring of tokens.**  The tokens of `R` sit bijectively at the positions `pos` of a cycle of
length `n ≥ 3`, and every twin pair of different owners joins two ring tokens at cyclically
adjacent positions (several twin pairs per adjacent pair are allowed; an adjacent pair may also
share no lock).  Tokens outside `R` have no locks with other tokens. -/
structure IsTokRing (I : Inst k m) (R : Finset (Fin k)) (n : ℕ) (pos : Fin k → ℕ) : Prop where
  three : 3 ≤ n
  lt : ∀ z ∈ R, pos z < n
  inj : ∀ a ∈ R, ∀ b ∈ R, pos a = pos b → a = b
  surj : ∀ j < n, ∃ z ∈ R, pos z = j
  adj : ∀ s s', I.twin s = some s' → I.owner s ≠ I.owner s' →
    I.owner s ∈ R ∧ I.owner s' ∈ R ∧ (pos (I.owner s') = rgNext n (pos (I.owner s)) ∨
      pos (I.owner s') = rgPrev n (pos (I.owner s)))

/-- A free state: its twin, if any, has the same owner. -/
def FreeSt (I : Inst k m) (s : Fin m) : Prop :=
  ∀ s', I.twin s = some s' → I.owner s' = I.owner s

/-- Token `i` is in a closed pair (a *wall*): it and some other token sit on states twinned with
each other's states. -/
def InPair (I : Inst k m) (c : Conf k m) (i : Fin k) : Prop :=
  ∃ w, w ≠ i ∧ c i ∈ bstates I i w ∧ c w ∈ bstates I w i

/-- Step `t` is quiet: a stutter, or a move from a non-free state to a non-free state of a token
that is in a closed pair neither before nor after the move. -/
def QuietAt (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (t : ℕ) :
    Prop :=
  ∀ i s, o t = some (i, s) → ¬ FreeSt I (conf t i) ∧ ¬ FreeSt I s ∧ ¬ InPair I (conf t) i ∧
    ¬ InPair I (conf (t + 1)) i

/-- Token `j` sits on a state twinned with its neighbour in direction `d`. -/
def PtDir (I : Inst k m) (n : ℕ) (pos : Fin k → ℕ) (d : Bool) (c : Conf k m) (j : Fin k) :
    Prop :=
  ∃ s', I.twin (c j) = some s' ∧ pos (I.owner s') = rgDir n d (pos j)

section Ring

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {R : Finset (Fin k)} {n : ℕ} {pos : Fin k → ℕ}

lemma conf_succ_other (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {x : Fin k}
    (hx : ∀ s, o t ≠ some (x, s)) : conf (t + 1) x = conf t x := by
  have hs := h t ht
  cases hot : o t with
  | none => rw [hot] at hs; rw [hs]
  | some st =>
    obtain ⟨i, s⟩ := st
    rw [hot] at hs
    have hxi : x ≠ i := fun e => hx s (by rw [hot, e])
    rw [hs.2, Function.update_of_ne hxi]

lemma conf_succ_mover (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {i : Fin k} {s : Fin m}
    (hot : o t = some (i, s)) : conf (t + 1) i = s := by
  have hs := h t ht
  rw [hot] at hs
  rw [hs.2, Function.update_self]

lemma owner_mover (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {i : Fin k} {s : Fin m}
    (hot : o t = some (i, s)) : I.owner s = i := by
  have hs := h t ht
  rw [hot] at hs
  exact hs.1.2.1

lemma rg_moved_of_ne (h : IsRun I conf o L) {t : ℕ} (ht : t < L) {x : Fin k}
    (hne : conf (t + 1) x ≠ conf t x) : ∃ s, o t = some (x, s) := by
  by_contra hno
  push Not at hno
  exact hne (conf_succ_other h ht hno)

/-- A non-free ring token points to one of its two neighbours. -/
lemma ring_pt (hR : IsTokRing I R n pos) {c : Conf k m} {j : Fin k} (hown : I.owner (c j) = j)
    (hnf : ¬ FreeSt I (c j)) (d : Bool) :
    j ∈ R ∧ (PtDir I n pos d c j ∨ PtDir I n pos (!d) c j) := by
  unfold FreeSt at hnf
  push Not at hnf
  obtain ⟨s', htw, hne⟩ := hnf
  obtain ⟨hjR, -, hadj⟩ := hR.adj _ _ htw (Ne.symm hne)
  rw [hown] at hjR hadj
  refine ⟨hjR, ?_⟩
  cases d
  · rcases hadj with h1 | h1
    · right; exact ⟨s', htw, h1⟩
    · left; exact ⟨s', htw, h1⟩
  · rcases hadj with h1 | h1
    · left; exact ⟨s', htw, h1⟩
    · right; exact ⟨s', htw, h1⟩

/-- The neighbour pointed at is a ring token different from `j`. -/
lemma pt_owner (hR : IsTokRing I R n pos) {c : Conf k m} {j : Fin k} {d : Bool}
    (hown : I.owner (c j) = j) (hpt : PtDir I n pos d c j) :
    ∃ s', I.twin (c j) = some s' ∧ I.owner s' ∈ R ∧ pos (I.owner s') = rgDir n d (pos j) ∧
      I.owner s' ≠ j := by
  obtain ⟨s', htw, hp⟩ := hpt
  have hne : I.owner s' ≠ j := fun e => by
    rw [e] at hp; exact rg_dir_ne hR.three d hp.symm
  obtain ⟨-, hR', -⟩ := hR.adj _ _ htw (by rw [hown]; exact Ne.symm hne)
  exact ⟨s', htw, hR', hp, hne⟩

/-- Pointers propagate around a ring without walls and free states. -/
lemma ring_close (hR : IsTokRing I R n pos) {c : Conf k m} (hown : ∀ j, I.owner (c j) = j)
    (hnf : ∀ z ∈ R, ¬ FreeSt I (c z) ∧ ¬ InPair I c z) (d : Bool) {z z' : Fin k} (hz : z ∈ R)
    (hz' : z' ∈ R) (hpos : pos z' = rgDir n d (pos z)) (hpt : PtDir I n pos d c z) :
    PtDir I n pos d c z' := by
  rcases (ring_pt hR (hown z') (hnf z' hz').1 d).2 with h | h
  · exact h
  · exfalso
    obtain ⟨s2, htw2, ho2R, hpos2, -⟩ := pt_owner hR (hown z') h
    have e2 : I.owner s2 = z := hR.inj _ ho2R _ hz (by
      rw [hpos2, hpos, rg_dir_back (hR.lt z hz)])
    obtain ⟨s1, htw1, ho1R, hpos1, -⟩ := pt_owner hR (hown z) hpt
    have e1 : I.owner s1 = z' := hR.inj _ ho1R _ hz' (by rw [hpos1, hpos])
    have hzz : z ≠ z' := fun e => by
      subst e; exact rg_dir_ne hR.three d hpos.symm
    exact (hnf z hz).2 ⟨z', Ne.symm hzz, mem_bstates.2 ⟨hown z, s1, htw1, e1⟩,
      mem_bstates.2 ⟨hown z', s2, htw2, e2⟩⟩

lemma rg_cyc (hR : IsTokRing I R n pos) (d : Bool) (P : Fin k → Prop)
    (hP : ∀ z ∈ R, ∀ z' ∈ R, pos z' = rgDir n d (pos z) → P z → P z') {z₀ : Fin k}
    (hz₀ : z₀ ∈ R) (h₀ : P z₀) : ∀ z ∈ R, P z := by
  have hall := rg_cyc_nat n d (fun j => ∀ z ∈ R, pos z = j → P z)
    (fun j hj hQj z' hz' hpz' => by
      obtain ⟨z, hz, hpz⟩ := hR.surj j hj
      exact hP z hz z' hz' (by rw [hpz', hpz]) (hQj z hz hpz))
    (pos z₀) (hR.lt z₀ hz₀) (fun z hz hpz => by rw [hR.inj z hz z₀ hz₀ hpz]; exact h₀)
  intro z hz
  exact hall (pos z) (hR.lt z hz) z hz rfl

/-- A quiet step keeps all ring tokens pointing in direction `d`. -/
lemma ring_step (hR : IsTokRing I R n pos) (h : IsRun I conf o L) {t : ℕ} (ht : t < L)
    (hown0 : ∀ j, I.owner (conf t j) = j) (hown1 : ∀ j, I.owner (conf (t + 1) j) = j)
    (hq : QuietAt I conf o t) {d : Bool} (hall : ∀ z ∈ R, PtDir I n pos d (conf t) z) :
    ∀ z ∈ R, PtDir I n pos d (conf (t + 1)) z := by
  intro z hz
  by_cases hmv : ∃ s, o t = some (z, s)
  · obtain ⟨s, hot⟩ := hmv
    have hc := conf_succ_mover h ht hot
    obtain ⟨-, hns, -, hnp⟩ := hq z s hot
    rw [← hc] at hns
    rcases (ring_pt hR (hown1 z) hns d).2 with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨s2, htw2, ho2R, hpos2, hne2⟩ := pt_owner hR (hown1 z) h1
      have hz'c : conf (t + 1) (I.owner s2) = conf t (I.owner s2) :=
        conf_succ_other h ht (fun s' e => hne2 (by
          rw [hot] at e; exact (Prod.ext_iff.1 (Option.some_inj.1 e)).1.symm))
      obtain ⟨s1, htw1, ho1R, hpos1, -⟩ := pt_owner hR (hown0 _) (hall _ ho2R)
      have e1 : I.owner s1 = z := hR.inj _ ho1R _ hz (by
        rw [hpos1, hpos2, rg_dir_back' (hR.lt z hz)])
      exact hnp ⟨I.owner s2, hne2, mem_bstates.2 ⟨hown1 z, s2, htw2, rfl⟩,
        mem_bstates.2 ⟨hown1 _, s1, by rw [hz'c]; exact htw1, e1⟩⟩
  · push Not at hmv
    have hc := conf_succ_other h ht hmv
    obtain ⟨s', htw, hp⟩ := hall z hz
    exact ⟨s', by rw [hc]; exact htw, hp⟩

/-- **No wall, no free token: each state is entered at most once.**  If throughout `[p, q]` all
ring tokens point in the same direction `d`, a return of `z` to a state would need its neighbour
`z'` to enter the twin, i.e. to point back at `z`. -/
lemma ring_once (hI : I.SymmTwin) (hR : IsTokRing I R n pos) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ}
    (hqL : q ≤ L) (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t) {d : Bool}
    (hall : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ R, PtDir I n pos d (conf t) z) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ m := by
  classical
  set F := (Finset.Ico p q).filter (fun t => o t ≠ none) with hF
  have key : ∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ < t₂ → o t₁ = o t₂ → False := by
    intro t₁ ht₁ t₂ ht₂ hlt heq
    rw [hF, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
    obtain ⟨⟨hp₁, hq₁⟩, hne⟩ := ht₁
    obtain ⟨⟨hp₂, hq₂⟩, -⟩ := ht₂
    obtain ⟨⟨i, s⟩, hot₁⟩ := Option.ne_none_iff_exists'.1 hne
    have hot₂ : o t₂ = some (i, s) := by rw [← heq, hot₁]
    have hc₁ := conf_succ_mover h (by omega) hot₁
    have hc₂ := conf_succ_mover h (by omega) hot₂
    have hns := (hq t₁ hp₁ hq₁ i s hot₁).2.1
    rw [← hc₁] at hns
    have hiR := (ring_pt hR (hown (t₁ + 1) (by omega) i) hns d).1
    obtain ⟨τ, h1, h2, i₂, s₂, hot', hi₂, htw⟩ :=
      hret i (t₁ + 1) (t₂ + 1) (by omega) (by rw [hc₁, hc₂]) t₂ (by omega) (by omega) s hot₂
    obtain ⟨s1, htw1, -, hpos1, -⟩ := pt_owner hR (hown (t₁ + 1) (by omega) i)
      (hall (t₁ + 1) (by omega) (by omega) i hiR)
    have e1 : s1 = s₂ := by rw [hI _ _ htw] at htw1; exact (Option.some_inj.1 htw1).symm
    rw [e1, owner_mover h (by omega) hot'] at hpos1
    have hi₂R : i₂ ∈ R := by
      have := (hR.adj _ _ htw (by
        rw [owner_mover h (by omega) hot', hc₁, owner_mover h (by omega) hot₁]; exact hi₂)).1
      rwa [owner_mover h (by omega) hot'] at this
    have hc' := conf_succ_mover h (by omega) hot'
    obtain ⟨s3, htw3, -, hpos3, -⟩ := pt_owner hR (hown (τ + 1) (by omega) i₂)
      (hall (τ + 1) (by omega) (by omega) i₂ hi₂R)
    rw [hc', htw, hc₁] at htw3
    rw [← Option.some_inj.1 htw3, owner_mover h (by omega) hot₁] at hpos3
    exact rg_dir_two hR.three d hpos1 hpos3
  have hle : F.card ≤ ((Finset.univ : Finset (Fin m)).image
      (fun s => (some (I.owner s, s) : Option (Fin k × Fin m)))).card := by
    apply Finset.card_le_card_of_injOn (fun t => o t)
    · intro t ht
      rw [Finset.mem_coe, hF, Finset.mem_filter, Finset.mem_Ico] at ht
      obtain ⟨⟨-, htq⟩, hne⟩ := ht
      obtain ⟨⟨i, s⟩, hot⟩ := Option.ne_none_iff_exists'.1 hne
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, Finset.mem_univ _, ?_⟩)
      show some (I.owner s, s) = o t
      rw [hot, owner_mover h (by omega) hot]
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe] at ht₁ ht₂
      rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
      · exact (key t₁ ht₁ t₂ ht₂ hlt heq).elim
      · exact heq'
      · exact (key t₂ ht₂ t₁ ht₁ hgt heq.symm).elim
  refine hle.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fin]

/-- A token on a free state at the start of a quiet interval does not move in it. -/
lemma frozen_free (h : IsRun I conf o L) {p q : ℕ} (hqL : q ≤ L)
    (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t) {f : Fin k} (hf : FreeSt I (conf p f)) :
    Idle (fun t => o (p + t)) f (q - p) := by
  have hconst : ∀ i, p + i ≤ q → conf (p + i) f = conf p f := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hnm : ∀ s, o (p + i) ≠ some (f, s) := by
        intro s hot
        have := (hq (p + i) (by omega) (by omega) f s hot).1
        rw [ih (by omega)] at this
        exact this hf
      rw [← ih (by omega)]
      exact conf_succ_other h (t := p + i) (by omega) hnm
  intro t ht s hot
  have := (hq (p + t) (by omega) (by omega) f s hot).1
  rw [hconst t (by omega)] at this
  exact this hf

/-- The two tokens of a wall at the start of a quiet interval do not move in it. -/
lemma frozen_pair (h : IsRun I conf o L) {p q : ℕ} (hqL : q ≤ L)
    (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t) {f w : Fin k} (hwf : w ≠ f)
    (h1 : conf p f ∈ bstates I f w) (h2 : conf p w ∈ bstates I w f) :
    Idle (fun t => o (p + t)) f (q - p) ∧ Idle (fun t => o (p + t)) w (q - p) := by
  have hpair : ∀ t, conf t f = conf p f → conf t w = conf p w →
      InPair I (conf t) f ∧ InPair I (conf t) w := fun t e1 e2 =>
    ⟨⟨w, hwf, by rw [e1]; exact h1, by rw [e2]; exact h2⟩,
      ⟨f, Ne.symm hwf, by rw [e2]; exact h2, by rw [e1]; exact h1⟩⟩
  have hconst : ∀ i, p + i ≤ q → conf (p + i) f = conf p f ∧ conf (p + i) w = conf p w := by
    intro i
    induction i with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨e1, e2⟩ := ih (by omega)
      have hp := hpair (p + i) e1 e2
      have hnf : ∀ s, o (p + i) ≠ some (f, s) := fun s hot =>
        (hq (p + i) (by omega) (by omega) f s hot).2.2.1 hp.1
      have hnw : ∀ s, o (p + i) ≠ some (w, s) := fun s hot =>
        (hq (p + i) (by omega) (by omega) w s hot).2.2.1 hp.2
      rw [← e1, ← e2]
      exact ⟨conf_succ_other h (t := p + i) (by omega) hnf,
        conf_succ_other h (t := p + i) (by omega) hnw⟩
  constructor
  · intro t ht s hot
    obtain ⟨e1, e2⟩ := hconst t (by omega)
    exact (hq (p + t) (by omega) (by omega) f s hot).2.2.1 (hpair _ e1 e2).1
  · intro t ht s hot
    obtain ⟨e1, e2⟩ := hconst t (by omega)
    exact (hq (p + t) (by omega) (by omega) w s hot).2.2.1 (hpair _ e1 e2).2

open Classical in
/-- Free states are entered at most once each (return property). -/
theorem rg_freeEnt_card (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L) :
    ((Finset.range L).filter (fun t => ∃ i s, o t = some (i, s) ∧ FreeSt I s)).card ≤ m := by
  set F := (Finset.range L).filter (fun t => ∃ i s, o t = some (i, s) ∧ FreeSt I s) with hF
  have key : ∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ < t₂ → o t₁ = o t₂ → False := by
    intro t₁ ht₁ t₂ ht₂ hlt heq
    rw [hF, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    obtain ⟨hL₁, i, s, hot₁, hfr⟩ := ht₁
    obtain ⟨hL₂, -⟩ := ht₂
    have hot₂ : o t₂ = some (i, s) := by rw [← heq, hot₁]
    have hc₁ := conf_succ_mover h hL₁ hot₁
    have hc₂ := conf_succ_mover h hL₂ hot₂
    obtain ⟨τ, h1, h2, i₂, s₂, hot', hi₂, htw⟩ :=
      hret i (t₁ + 1) (t₂ + 1) (by omega) (by rw [hc₁, hc₂]) t₂ (by omega) (by omega) s hot₂
    rw [hc₁] at htw
    have := hfr s₂ (hI _ _ htw)
    rw [owner_mover h (by omega) hot', owner_mover h hL₁ hot₁] at this
    exact hi₂ this
  have hle : F.card ≤ ((Finset.univ : Finset (Fin m)).image
      (fun s => (some (I.owner s, s) : Option (Fin k × Fin m)))).card := by
    apply Finset.card_le_card_of_injOn (fun t => o t)
    · intro t ht
      rw [Finset.mem_coe, hF, Finset.mem_filter] at ht
      obtain ⟨htL, i, s, hot, -⟩ := ht
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, Finset.mem_univ _, ?_⟩)
      show some (I.owner s, s) = o t
      rw [hot, owner_mover h (Finset.mem_range.1 htL) hot]
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe] at ht₁ ht₂
      rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
      · exact (key t₁ ht₁ t₂ ht₂ hlt heq).elim
      · exact heq'
      · exact (key t₂ ht₂ t₁ ht₁ hgt heq.symm).elim
  refine hle.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fin]

open Classical in
/-- **Counting events.**  In a deletion-free run, at most
`m + k (m + 1) + k² m² + k² (m² + 1)` steps are not quiet: entries into free states (at most once
each), exits from free states (at most one more than the entries, per token), entries into walls
(closed pairs, `ll_card`), and exits from walls (at most one more than the entries, per pair). -/
theorem rg_events_card (hI : I.SymmTwin) (h : IsRun I conf o L) (hdf : DelFree I conf o L) :
    ((Finset.range L).filter (fun t => ¬ QuietAt I conf o t)).card ≤
      m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1) := by
  have hret := hdf.retProp
  set FE := (Finset.range L).filter (fun t => ∃ i s, o t = some (i, s) ∧ FreeSt I s) with hFE
  set fx : Fin k → Finset ℕ := fun i => (Finset.range L).filter
    (fun t => FreeSt I (conf t i) ∧ ¬ FreeSt I (conf (t + 1) i)) with hfx
  set E : Fin k × Fin k → Finset ℕ := fun x => (Finset.range L).filter (fun t =>
    ((∃ s, o t = some (x.1, s)) ∨ (∃ s, o t = some (x.2, s))) ∧
      conf (t + 1) x.1 ∈ bstates I x.1 x.2 ∧ conf (t + 1) x.2 ∈ bstates I x.2 x.1) with hE
  set px : Fin k × Fin k → Finset ℕ := fun x => (Finset.range L).filter (fun t =>
    (conf t x.1 ∈ bstates I x.1 x.2 ∧ conf t x.2 ∈ bstates I x.2 x.1) ∧
      ¬ (conf (t + 1) x.1 ∈ bstates I x.1 x.2 ∧ conf (t + 1) x.2 ∈ bstates I x.2 x.1)) with hpx
  set P := (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)) with hP
  have hsub : (Finset.range L).filter (fun t => ¬ QuietAt I conf o t) ⊆
      FE ∪ Finset.univ.biUnion fx ∪ P.biUnion E ∪ P.biUnion px := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htL, hq⟩ := ht
    simp only [QuietAt, not_forall] at hq
    obtain ⟨i, s, hot, hq⟩ := hq
    have hc := conf_succ_mover h htL hot
    simp only [Finset.mem_union, Finset.mem_biUnion]
    by_cases h1 : FreeSt I s
    · left; left; left
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 htL, i, s, hot, h1⟩
    by_cases h2 : FreeSt I (conf t i)
    · left; left; right
      exact ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_range.2 htL, h2,
        by rw [hc]; exact h1⟩⟩
    by_cases h3 : InPair I (conf (t + 1)) i
    · left; right
      obtain ⟨w, -, hw1, hw2⟩ := h3
      exact ⟨(i, w), by simp [hP], Finset.mem_filter.2 ⟨Finset.mem_range.2 htL,
        Or.inl ⟨s, hot⟩, hw1, hw2⟩⟩
    by_cases h4 : InPair I (conf t) i
    · right
      obtain ⟨w, hwi, hw1, hw2⟩ := h4
      refine ⟨(i, w), by simp [hP], Finset.mem_filter.2 ⟨Finset.mem_range.2 htL, ⟨hw1, hw2⟩, ?_⟩⟩
      rintro ⟨h5, h6⟩
      exact h3 ⟨w, hwi, h5, h6⟩
    exact absurd ⟨h2, h1, h4, h3⟩ hq
  have cFE : FE.card ≤ m := rg_freeEnt_card hI h hret
  have cfx : ∀ i, (fx i).card ≤ m + 1 := by
    intro i
    refine (rg_fall_card (fun t => FreeSt I (conf t i)) L).trans (Nat.add_le_add_right
      ((Finset.card_le_card ?_).trans cFE) 1)
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htL, h1, h2⟩ := ht
    obtain ⟨s, hot⟩ := rg_moved_of_ne h htL (fun e => by rw [e] at h2; exact h1 h2)
    have hc := conf_succ_mover h htL hot
    rw [hc] at h2
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 htL, i, s, hot, h2⟩
  have cE : ∀ x, (E x).card ≤ m * m := by
    intro x
    refine (ll_card hI hdf (z := x.1) (u := x.2) (E x) ?_).trans (Nat.mul_le_mul ?_ ?_)
    · intro t ht
      rw [hE, Finset.mem_filter, Finset.mem_range] at ht
      exact ⟨ht.1, ht.2⟩
    · have := Finset.card_le_univ (bstates I x.1 x.2); rwa [Fintype.card_fin] at this
    · have := Finset.card_le_univ (bstates I x.2 x.1); rwa [Fintype.card_fin] at this
  have cpx : ∀ x, (px x).card ≤ m * m + 1 := by
    intro x
    refine (rg_fall_card (fun t => conf t x.1 ∈ bstates I x.1 x.2 ∧
      conf t x.2 ∈ bstates I x.2 x.1) L).trans (Nat.add_le_add_right
      ((Finset.card_le_card ?_).trans (cE x)) 1)
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htL, h1, h2⟩ := ht
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 htL, ?_, h2⟩
    by_contra hno
    push Not at hno
    rw [conf_succ_other h htL hno.1, conf_succ_other h htL hno.2] at h2
    exact h1 h2
  have hPc : P.card = k * k := by
    rw [hP, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have s1 : (Finset.univ.biUnion fx).card ≤ k * (m + 1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun i _ => cfx i)).trans ?_)
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
  have s2 : (P.biUnion E).card ≤ k * k * (m * m) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun x _ => cE x)).trans ?_)
    rw [Finset.sum_const_nat (fun _ _ => rfl), hPc]
  have s3 : (P.biUnion px).card ≤ k * k * (m * m + 1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun x _ => cpx x)).trans ?_)
    rw [Finset.sum_const_nat (fun _ _ => rfl), hPc]
  have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  omega

/-- **Quiet intervals.**  Between two events the moves are bounded.  If some ring token is frozen
(on a free state or in a wall) at the start, it stays frozen; the ring cut open there is a path,
and the window — with that token's locks made inert — is a walk-deletion-free run on a forest
(`WDelFree.window`, `WDelFree.inert`, `forest_of_levels`, `forest_bound`).  Otherwise all ring
tokens point in one direction throughout (`rg_cyc`, `ring_step`) and each state is entered at most
once (`ring_once`). -/
theorem rg_quiet_bound (hI : I.SymmTwin) (hR : IsTokRing I R n pos) (h : IsRun I conf o L)
    (hw : WDelFree I conf o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ}
    (hpq : p ≤ q) (hqL : q ≤ L) (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤
      m + k * k * (2 * (m * m) + 4 * m + 2) := by
  by_cases hfz : ∃ f ∈ R, FreeSt I (conf p f) ∨ InPair I (conf p) f
  · obtain ⟨f, hfR, hf⟩ := hfz
    have hidle : Idle (fun t => o (p + t)) f (q - p) ∧ ∀ s', I.twin (conf p f) = some s' →
        Idle (fun t => o (p + t)) (I.owner s') (q - p) := by
      rcases hf with hf | ⟨w, hwf, h1, h2⟩
      · have hi := frozen_free h hqL hq hf
        refine ⟨hi, fun s' htw => ?_⟩
        rw [hf s' htw, hown p (by omega) f]
        exact hi
      · obtain ⟨hi1, hi2⟩ := frozen_pair h hqL hq hwf h1 h2
        refine ⟨hi1, fun s' htw => ?_⟩
        obtain ⟨-, s'', htw', ho⟩ := mem_bstates.1 h1
        rw [htw] at htw'
        rw [Option.some_inj.1 htw', ho]
        exact hi2
    have hW := WDelFree.window h hw hpq hqL
    have hWI := WDelFree.inert hI hW (fun j => hown p (by omega) j) {f}
      (fun z hz => by rw [Finset.mem_singleton] at hz; subst hz; exact hidle.1)
      (fun z hz => by rw [Finset.mem_singleton] at hz; subst hz; exact hidle.2)
    have hfor := forest_bound (inertInst_symm hI {f})
      (isRun_inert (isRun_window h (show p + (q - p) ≤ L by omega)) {f}) hWI
      (fun t ht j => hown (p + t) (by omega) j)
      (forest_of_levels R (fun z => rgLev n (pos f) (pos z))
        (fun a ha b hb hab => hR.inj a ha b hb
          (rgLev_inj (hR.lt a ha) (hR.lt b hb) (hR.lt f hfR) hab))
        (fun s s' htw hne => by
          obtain ⟨htw', hs, hs'⟩ := inertInst_twin.1 htw
          obtain ⟨hsR, hs'R, hadj⟩ := hR.adj s s' htw' hne
          refine ⟨hsR, hs'R, rgLev_step (hR.lt _ hsR) (hR.lt _ hs'R) (hR.lt f hfR) ?_ ?_ hadj⟩
          · intro e; exact hs (Finset.mem_singleton.2 (hR.inj _ hsR f hfR e))
          · intro e; exact hs' (Finset.mem_singleton.2 (hR.inj _ hs'R f hfR e))))
    rw [nMoves_window, show p + (q - p) = q by omega] at hfor
    exact hfor
  · push Not at hfz
    obtain ⟨z₀, hz₀, -⟩ := hR.surj 0 (by have := hR.three; omega)
    have hd : ∃ d, PtDir I n pos d (conf p) z₀ := by
      rcases (ring_pt hR (hown p (by omega) z₀) (hfz z₀ hz₀).1 true).2 with h1 | h1
      · exact ⟨true, h1⟩
      · exact ⟨false, h1⟩
    obtain ⟨d, hd⟩ := hd
    have hallp : ∀ z ∈ R, PtDir I n pos d (conf p) z :=
      rg_cyc hR d _ (fun z hz z' hz' hpos hpt =>
        ring_close hR (hown p (by omega)) hfz d hz hz' hpos hpt) hz₀ hd
    have hall : ∀ i, p + i ≤ q → ∀ z ∈ R, PtDir I n pos d (conf (p + i)) z := by
      intro i
      induction i with
      | zero => intro _; exact hallp
      | succ i ih =>
        intro hi
        exact ring_step hR h (t := p + i) (by omega) (hown (p + i) (by omega))
          (hown (p + i + 1) (by omega)) (hq (p + i) (by omega) (by omega)) (ih (by omega))
    have hc := ring_once hI hR h (hw.delFree h).retProp hown hqL hq (d := d)
      (fun t h1 h2 => by
        have := hall (t - p) (by omega)
        rwa [show p + (t - p) = t by omega] at this)
    omega

/-- **Rings (the interleaving–deletion conjecture for ring token graphs).**  If the token twin
graph is a ring (`IsTokRing`: the lock-sharing tokens sit on a cycle of length `≥ 3`, locks only
between cyclic neighbours, any number of parallel locks), every run all of whose walk-equivalent
runs are deletion-free has at most `E (B + 1) + B` moves, where
`E = m + k (m + 1) + k² m² + k² (m² + 1)` bounds the events (`rg_events_card`) and
`B = m + k² (2m² + 4m + 2)` bounds the moves between two events (`rg_quiet_bound`). -/
theorem ring_bound (hI : I.SymmTwin) (hR : IsTokRing I R n pos) (h : IsRun I conf o L)
    (hw : WDelFree I conf o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) :
    nMoves o L ≤ (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) *
      (m + k * k * (2 * (m * m) + 4 * m + 2) + 1) + (m + k * k * (2 * (m * m) + 4 * m + 2)) := by
  classical
  have hev := rg_events_card hI h (hw.delFree h)
  have hsplit := rg_count_split (fun t => o t ≠ none) (fun t => ¬ QuietAt I conf o t)
    (m + k * k * (2 * (m * m) + 4 * m + 2)) L
    (fun p q hpq hqL hq => rg_quiet_bound hI hR h hw hown hpq hqL
      (fun t h1 h2 => Classical.not_not.1 (hq t h1 h2))) (L - 0) 0 rfl (Nat.zero_le _)
  unfold nMoves
  rw [Finset.range_eq_Ico]
  rw [Finset.range_eq_Ico] at hev
  exact hsplit.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hev) _)

/-- The ring bound `E (B + 1) + B` of `ring_bound`, with `E = m + k (m + 1) + k² m² + k² (m² + 1)`
and `B = m + k² (2m² + 4m + 2)`. -/
def ringBound (k m : ℕ) : ℕ :=
  (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) *
    (m + k * k * (2 * (m * m) + 4 * m + 2) + 1) + (m + k * k * (2 * (m * m) + 4 * m + 2))

/-- Cheapest runs on ring token graphs obey the same bound (`ring_bound` with
`IsShortest.wDelFree`). -/
theorem ring_shortest (hI : I.SymmTwin) (hR : IsTokRing I R n pos) (h : IsShortest I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) :
    nMoves o L ≤ (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) *
      (m + k * k * (2 * (m * m) + 4 * m + 2) + 1) + (m + k * k * (2 * (m * m) + 4 * m + 2)) :=
  ring_bound hI hR h.1 h.wDelFree hown

end Ring

/-- The standard ring: tokens `0, …, k - 1` in cyclic order, `k ≥ 3`, every lock between two
cyclically adjacent tokens. -/
theorem isTokRing_fin {I : Inst k m} (hk : 3 ≤ k)
    (hadj : ∀ s s', I.twin s = some s' → I.owner s ≠ I.owner s' →
      (I.owner s').val = rgNext k (I.owner s).val ∨ (I.owner s').val = rgPrev k (I.owner s).val) :
    IsTokRing I Finset.univ k (fun z => z.val) :=
  ⟨hk, fun z _ => z.isLt, fun _ _ _ _ hab => Fin.ext hab,
    fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩,
    fun s s' htw hne => ⟨Finset.mem_univ _, Finset.mem_univ _, hadj s s' htw hne⟩⟩


/-! ### Reduction to 2-edge-connected components -/

section Components

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- A run walk-equivalent to a walk-deletion-free run is walk-deletion-free. -/
lemma WDelFree.of_walkEq {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ}
    (hw : WDelFree I conf o L) (he : WalkEq conf o L conf' o' L') : WDelFree I conf' o' L' :=
  fun c o'' n h' he' => hw c o'' n h' ⟨he'.1.trans he.1, fun z => (he'.2 z).trans (he.2 z)⟩

lemma aPart_eq_some {A : Finset (Fin k)} {x : Option (Fin k × Fin m)} {i : Fin k} {s : Fin m} :
    aPart A x = some (i, s) ↔ x = some (i, s) ∧ i ∈ A := by
  rcases x with _ | ⟨i', s'⟩
  · simp [aPart]
  · by_cases hi' : i' ∈ A
    · simp only [aPart, hi', ite_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hi'⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
    · simp only [aPart, hi', ite_false, reduceCtorEq, false_iff, not_and,
        Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact hi'

/-- **Component blocks.**  Let no token of `C` enter a *bridge state* (a state whose twin is owned
outside `C`) during `[p, q)`.  Then the moves of `C` in `[p, q)` can be replayed first, as a block
with the other tokens frozen (`split_run`: they never conflict), and the block is a
walk-deletion-free run of the instance with all locks outside `C` removed (`WDelFree.window`,
`WDelFree.inert'`) in which only `C` moves.  So a bound `P₂` for such runs bounds the moves of `C`
in `[p, q)`. -/
theorem comp_block (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (C : Finset (Fin k)) (P₂ : ℕ)
    (hP₂ : ∀ (c' : ℕ → Conf k m) (o' : ℕ → Option (Fin k × Fin m)) (L' : ℕ),
      IsRun (inertInst I Cᶜ) c' o' L' → WDelFree (inertInst I Cᶜ) c' o' L' →
      (∀ t, t ≤ L' → ∀ j, I.owner (c' t j) = j) → (∀ j, j ∉ C → Idle o' j L') →
      nMoves o' L' ≤ P₂)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    (hno : ∀ t, p ≤ t → t < q → ∀ i s s', o t = some (i, s) → i ∈ C → I.twin s = some s' →
      I.owner s' ∈ C) :
    ((Finset.Ico p q).filter (fun t => ∃ i s, o t = some (i, s) ∧ i ∈ C)).card ≤ P₂ := by
  classical
  have hA : ∀ t, p ≤ t → t < q → ∀ i s, o t = some (i, s) → i ∈ C → ∀ j, j ∉ C →
      I.twin s ≠ some (conf p j) := by
    intro t h1 h2 i s hot hi j hj htw
    have := hno t h1 h2 i s _ hot hi htw
    rw [hown p (by omega) j] at this
    exact hj this
  have hB : ∀ t, p ≤ t → t < q → ∀ i s, o t = some (i, s) → i ∉ C → ∀ j, j ∈ C →
      I.twin s ≠ some (conf q j) := by
    intro t h1 h2 i s hot hi j hj htw
    have hstay : ∀ d, t + d ≤ q → conf (q - d) j = conf q j := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hnm : ∀ x, o (q - d - 1) ≠ some (j, x) := by
          intro x hx
          have hc := conf_succ_mover h (t := q - d - 1) (by omega) hx
          rw [show q - d - 1 + 1 = q - d by omega, ih (by omega)] at hc
          have := hno (q - d - 1) (by omega) (by omega) j x s hx hj (by rw [← hc]; exact hI _ _ htw)
          rw [owner_mover h (by omega) hot] at this
          exact hi this
        have := conf_succ_other h (t := q - d - 1) (by omega) hnm
        rw [show q - d - 1 + 1 = q - d by omega, ih (by omega)] at this
        rw [show q - (d + 1) = q - d - 1 by omega, ← this]
    have hjt : conf t j = conf q j := by
      have := hstay (q - t) (by omega)
      rwa [show q - (q - t) = t by omega] at this
    have hmv := h t (by omega)
    rw [hot] at hmv
    exact hmv.1.2.2 j (fun e => hi (e ▸ hj)) (by rw [hjt]; exact htw)
  obtain ⟨hrun, -, -⟩ := split_run h C hpq hqL hA hB
  have hwS := WDelFree.of_walkEq hw (split_walkEq C hpq hqL conf o)
  have hW := WDelFree.window hrun hwS hpq (by omega : q ≤ L + (q - p))
  have hWr := isRun_window hrun (show p + (q - p) ≤ L + (q - p) by omega)
  have hWc0 : sconf C p q conf (p + 0) = conf p := sconf_pre hpq conf le_rfl
  have hWo : ∀ t < q - p, sstep C p q o (p + t) = aPart C (o (p + t)) := fun t ht =>
    sstep_phaseA o (by omega) (by omega)
  have hWown : ∀ t, t ≤ q - p → ∀ j, I.owner (sconf C p q conf (p + t) j) = j := by
    intro t ht j
    rw [sconf_phaseA conf (by omega) (by omega)]
    split_ifs
    · exact hown _ (by omega) j
    · exact hown _ (by omega) j
  have hidle : ∀ j, j ∉ C → Idle (fun t => sstep C p q o (p + t)) j (q - p) := by
    intro j hj t ht s hot
    simp only at hot
    rw [hWo t ht, aPart_eq_some] at hot
    exact hj hot.2
  have hnoent : ∀ z ∈ Cᶜ, ∀ s', I.twin (sconf C p q conf (p + 0) z) = some s' →
      ∀ t < q - p, sstep C p q o (p + t) ≠ some (I.owner s', s') := by
    intro z hz s' htw t ht hot
    rw [hWo t ht, aPart_eq_some] at hot
    rw [hWc0] at htw
    have := hno (p + t) (by omega) (by omega) _ s' _ hot.1 hot.2 (hI _ _ htw)
    rw [hown p (by omega) z] at this
    exact (Finset.mem_compl.1 hz) this
  have hWI := WDelFree.inert' hI hW (by intro j; rw [hWc0]; exact hown p (by omega) j) Cᶜ
    (fun z hz => hidle z (Finset.mem_compl.1 hz)) hnoent
  have hb := hP₂ _ _ _ (isRun_inert hWr Cᶜ) hWI hWown hidle
  rw [nMoves_window, show p + (q - p) = q by omega] at hb
  refine le_trans (le_of_eq ?_) hb
  congr 1
  apply Finset.filter_congr
  intro t ht
  rw [Finset.mem_Ico] at ht
  rw [sstep_phaseA o ht.1 ht.2]
  constructor
  · rintro ⟨i, s, hot, hi⟩
    rw [hot]; simp [aPart, hi]
  · intro hne
    obtain ⟨⟨i, s⟩, hot⟩ := Option.ne_none_iff_exists'.1 hne
    exact ⟨i, s, (aPart_eq_some.1 hot).1, (aPart_eq_some.1 hot).2⟩

open Classical in
/-- **Moves of one component.**  If every lock between `C` and its complement is a lock bridge,
the moves of `C` are at most `e (P₂ + 1) + P₂`, where `e ≤ k² (2m² + 4m + 2)` bounds the entries of
`C`-tokens into bridge states (`lockBridge_bound` per pair) and `P₂` the moves of `C` between two
such entries (`comp_block`). -/
theorem comp_moves (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (C : Finset (Fin k)) (P₂ : ℕ)
    (hP₂ : ∀ (c' : ℕ → Conf k m) (o' : ℕ → Option (Fin k × Fin m)) (L' : ℕ),
      IsRun (inertInst I Cᶜ) c' o' L' → WDelFree (inertInst I Cᶜ) c' o' L' →
      (∀ t, t ≤ L' → ∀ j, I.owner (c' t j) = j) → (∀ j, j ∉ C → Idle o' j L') →
      nMoves o' L' ≤ P₂)
    (hbr : ∀ s s', I.twin s = some s' → I.owner s ∈ C → I.owner s' ∉ C →
      ∃ A, IsLockBridge I A (I.owner s) (I.owner s')) :
    ((Finset.range L).filter (fun t => ∃ i s, o t = some (i, s) ∧ i ∈ C)).card ≤
      k * k * (2 * (m * m) + 4 * m + 2) * (P₂ + 1) + P₂ := by
  have hsplit := rg_count_split (fun t => ∃ i s, o t = some (i, s) ∧ i ∈ C)
    (fun t => ∃ i s s', o t = some (i, s) ∧ i ∈ C ∧ I.twin s = some s' ∧ I.owner s' ∉ C) P₂ L
    (fun p q hpq hqL hq => comp_block hI h hw hown C P₂ hP₂ hpq hqL (by
      intro t h1 h2 i s s' hot hi htw
      by_contra hs'
      exact hq t h1 h2 ⟨i, s, s', hot, hi, htw, hs'⟩)) (L - 0) 0 rfl (Nat.zero_le _)
  set P := ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).filter
    (fun x => x.1 ∈ C ∧ x.2 ∉ C) with hP
  have hsub : (Finset.Ico 0 L).filter (fun t => ∃ i s s', o t = some (i, s) ∧ i ∈ C ∧
      I.twin s = some s' ∧ I.owner s' ∉ C) ⊆
      P.biUnion (fun x => entIn o x.1 (bstates I x.1 x.2) 0 L) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Ico] at ht
    obtain ⟨⟨-, htL⟩, i, s, s', hot, hi, htw, hs'⟩ := ht
    refine Finset.mem_biUnion.2 ⟨(i, I.owner s'), ?_, mem_entIn.2 ⟨⟨Nat.zero_le _, htL⟩, s,
      mem_bstates.2 ⟨owner_mover h htL hot, s', htw, rfl⟩, hot⟩⟩
    rw [hP, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi, hs'⟩
  have hpair : ∀ x ∈ P, (entIn o x.1 (bstates I x.1 x.2) 0 L).card ≤
      2 * (m * m) + 4 * m + 2 := by
    intro x hx
    rw [hP, Finset.mem_filter] at hx
    rcases (bstates I x.1 x.2).eq_empty_or_nonempty with he | ⟨s, hs⟩
    · have : entIn o x.1 (bstates I x.1 x.2) 0 L = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨-, s, hs, -⟩ := mem_entIn.1 ht
        rw [he] at hs; exact Finset.notMem_empty s hs
      rw [this, Finset.card_empty]; omega
    · obtain ⟨hos, s', htw, hos'⟩ := mem_bstates.1 hs
      obtain ⟨A, hb⟩ := hbr s s' htw (by rw [hos]; exact hx.2.1) (by rw [hos']; exact hx.2.2)
      rw [hos, hos'] at hb
      have hbb := lockBridge_bound hI h hw hown hb
      have r1 : (bstates I x.1 x.2).card ≤ m := by
        have := Finset.card_le_univ (bstates I x.1 x.2); rwa [Fintype.card_fin] at this
      have r2 : (bstates I x.2 x.1).card ≤ m := by
        have := Finset.card_le_univ (bstates I x.2 x.1); rwa [Fintype.card_fin] at this
      have r3 : (bstates I x.1 x.2).card * (bstates I x.2 x.1).card ≤ m * m :=
        Nat.mul_le_mul r1 r2
      omega
  have hPc : P.card ≤ k * k := by
    have := Finset.card_filter_le ((Finset.univ : Finset (Fin k)) ×ˢ
      (Finset.univ : Finset (Fin k))) (fun x => x.1 ∈ C ∧ x.2 ∉ C)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hev : ((Finset.Ico 0 L).filter (fun t => ∃ i s s', o t = some (i, s) ∧ i ∈ C ∧
      I.twin s = some s' ∧ I.owner s' ∉ C)).card ≤ k * k * (2 * (m * m) + 4 * m + 2) :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum hpair).trans (by
        rw [Finset.sum_const_nat (fun _ _ => rfl)]
        exact Nat.mul_le_mul_right _ hPc)))
  rw [Finset.range_eq_Ico]
  exact hsplit.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hev) _)

/-- The component of `z` under a component labelling `cmp`. -/
def compOf (cmp : Fin k → ℕ) (z : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun w => cmp w = cmp z)

/-- **Reduction to components (e.g. the 2-edge-connected components).**  Let `cmp` label the tokens
by components such that every lock between different components is a lock bridge, and let `P₂`
bound every walk-deletion-free run of a single component (the instance with all locks outside the
component removed, only the component moving).  Then every walk-deletion-free run has at most
`k (k² (2m² + 4m + 2) (P₂ + 1) + P₂)` moves. -/
theorem comp_reduction (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (cmp : Fin k → ℕ)
    (hbr : ∀ s s', I.twin s = some s' → cmp (I.owner s) ≠ cmp (I.owner s') →
      ∃ A, IsLockBridge I A (I.owner s) (I.owner s'))
    (P₂ : ℕ)
    (hP₂ : ∀ (z : Fin k) (c' : ℕ → Conf k m) (o' : ℕ → Option (Fin k × Fin m)) (L' : ℕ),
      IsRun (inertInst I (compOf cmp z)ᶜ) c' o' L' →
      WDelFree (inertInst I (compOf cmp z)ᶜ) c' o' L' →
      (∀ t, t ≤ L' → ∀ j, I.owner (c' t j) = j) → (∀ j, j ∉ compOf cmp z → Idle o' j L') →
      nMoves o' L' ≤ P₂) :
    nMoves o L ≤ k * (k * k * (2 * (m * m) + 4 * m + 2) * (P₂ + 1) + P₂) := by
  classical
  unfold nMoves
  have hsub : (Finset.range L).filter (fun t => o t ≠ none) ⊆
      (Finset.univ : Finset (Fin k)).biUnion (fun z => (Finset.range L).filter
        (fun t => ∃ i s, o t = some (i, s) ∧ i ∈ compOf cmp z)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨⟨i, s⟩, hot⟩ := Option.ne_none_iff_exists'.1 ht.2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨ht.1, i, s, hot, by simp [compOf]⟩⟩
  have hz : ∀ z ∈ (Finset.univ : Finset (Fin k)), ((Finset.range L).filter
      (fun t => ∃ i s, o t = some (i, s) ∧ i ∈ compOf cmp z)).card ≤
      k * k * (2 * (m * m) + 4 * m + 2) * (P₂ + 1) + P₂ := by
    intro z _
    refine comp_moves hI h hw hown (compOf cmp z) P₂ (hP₂ z)
      (fun s s' htw hs hs' => hbr s s' htw ?_)
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    rw [hs]; exact Ne.symm hs'
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hz).trans ?_))
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]

/-- **Rings joined by bridges.**  If every lock between different components is a lock bridge and
every component either has no internal locks or carries a ring (`IsTokRing` for the instance with
the outside locks removed) — e.g. every 2-edge-connected component of the token twin graph is a
cycle or a single token — then walk-deletion-free runs (in particular cheapest runs) are
polynomially bounded: `comp_reduction` with `P₂` the ring bound of `ring_bound` (a component
without internal locks is a forest, `forest_bound`). -/
theorem cactus_bound (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (cmp : Fin k → ℕ)
    (hbr : ∀ s s', I.twin s = some s' → cmp (I.owner s) ≠ cmp (I.owner s') →
      ∃ A, IsLockBridge I A (I.owner s) (I.owner s'))
    (hcomp : ∀ z : Fin k, (∀ s s', I.twin s = some s' → I.owner s ∈ compOf cmp z →
        I.owner s' ∈ compOf cmp z → I.owner s = I.owner s') ∨
      ∃ n pos, IsTokRing (inertInst I (compOf cmp z)ᶜ) (compOf cmp z) n pos) :
    nMoves o L ≤ k * (k * k * (2 * (m * m) + 4 * m + 2) * (ringBound k m + 1) + ringBound k m) := by
  refine comp_reduction hI h hw hown cmp hbr _ ?_
  intro z c' o' L' h' hw' hown' _
  rcases hcomp z with hno | ⟨n, pos, hR⟩
  · have hfor := forest_bound (inertInst_symm hI _) h' hw' hown' (by
      intro a b hab ⟨s, hs⟩
      obtain ⟨hos, s', htw, hos'⟩ := mem_bstates.1 hs
      obtain ⟨htw', h1, h2⟩ := inertInst_twin.1 htw
      rw [Finset.mem_compl, not_not] at h1 h2
      exact absurd (hos.symm.trans ((hno s s' htw' h1 h2).trans hos')) hab)
    exact hfor.trans (Nat.le_add_left _ _)
  · exact ring_bound (inertInst_symm hI _) hR h' hw' hown'

/-- Cheapest runs on rings joined by bridges obey the bound of `cactus_bound`. -/
theorem cactus_shortest (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) (cmp : Fin k → ℕ)
    (hbr : ∀ s s', I.twin s = some s' → cmp (I.owner s) ≠ cmp (I.owner s') →
      ∃ A, IsLockBridge I A (I.owner s) (I.owner s'))
    (hcomp : ∀ z : Fin k, (∀ s s', I.twin s = some s' → I.owner s ∈ compOf cmp z →
        I.owner s' ∈ compOf cmp z → I.owner s = I.owner s') ∨
      ∃ n pos, IsTokRing (inertInst I (compOf cmp z)ᶜ) (compOf cmp z) n pos) :
    nMoves o L ≤ k * (k * k * (2 * (m * m) + 4 * m + 2) * (ringBound k m + 1) + ringBound k m) :=
  cactus_bound hI h.1 h.wDelFree hown cmp hbr hcomp

end Components

end MX
