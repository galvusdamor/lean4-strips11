import StripsOneOne.MXSwitch
import StripsOneOne.MXLiveHandle

/-!
# LRU depth and untouched entries (§47, upper-bound path, round 10)

Continues `MXSwitch.lean` (round 9: windows are exponential only in their *old pick-ups*,
`old_import_window`, `pickup_window`).  Read holes as walkers: at a bounce the travelling walker
parks and a parked one is re-activated, so walkers form a move-to-front list.  The **LRU depth** of
the entry at `τ`, whose adjacency was last released at `ρ`, is the number of distinct walkers
re-activated since then, which is exactly `|impMoves ρ τ|`.  The *ruler pattern* of UB-19 is
unbounded depth.

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms).
* *Wire alternation.*  `relA_ne_entA`; **`ent_twice`**: two entries of one adjacency are separated
  by a release (injective single-lock runs).
* *Pending holes.*  `Pend ρ p` (holes released in `[ρ, p)` and still pending at `p`);
  **`pend_card`**: `|Pend ρ p| ≤ |impMoves ρ p| + 1`.
* *Bounded depth ⇒ polynomial.*  `DepthLE` (every entry with an earlier release has LRU depth
  `≤ d`); **`depth_window`** (a window without virgin entries imports `≤ d + 1` holes),
  `depth_window_len`, `virgin_card` (`≤ k²` virgin entries), **`zp_length_depth`** (any injective
  single-lock run: `L ≤ (k² + 1) · impB k (d + 1)`), **`zp_dist_of_depth`** (end-to-end for
  zero-player trajectories, arbitrary digraphs, any start), **`depth_nonswitch`** (continuations and
  non-switch pick-ups have depth `≤ 1`, so only switches can be deep).
* *Link ledger.*  **`fire_link`**: when the head of a door parked at `ρ` takes it at `τ`, right
  after entering by a continuation the hole released by `j`, the link `j → h` is *dormant* (`j`
  idle since `ρ`) or *import-set* (`j`'s last move entered the old adjacency `{j, h}` and is one of
  the imports counted by the depth).
* *Untouched entries.*  `untouched` (entries after time `0` into adjacencies never released
  before), **`zp_length_untouched`** (`L ≤ impB k V`, `V = |untouched|`: `old_import_window` on the
  whole run), **`zp_dist_of_untouched`** (end-to-end).  So HD's conjecture (HD-19: a single untouched
  pick-up), and already any constant bound on untouched pick-ups, makes zero-player single-lock
  runs polynomial without switch or depth bookkeeping.

**Paper (ro/sec47/paths.md, UB-20, UB-21).**  Untouched entries form at most three
non-branching *freshness chains*.  Each untouched pick-up follows an entry into a never-held
state, whose adjacency was first held by the other end through an earlier untouched entry, or is
`h₀` or the first refused hole `X₁`.  So `V ≤ 3ℓ + 1`.  The depth lemma (depth `≤ 2`) and the chain
length `ℓ` remain open.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe HandleProbe FanIn

variable {k m : ℕ}

section Alternation

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- With single locks the pointer target determines the state: two times at which `x` points at
the same router find `x` on the same state. -/
lemma state_of_holeTg (hS : EarSingleLock I) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {t t' : ℕ} (ht : t ≤ L) (ht' : t' ≤ L)
    {x : Fin k} (he : holeTg I (conf t) x = holeTg I (conf t') x) : conf t x = conf t' x := by
  obtain ⟨a, ha, -⟩ := not_freeSt (hnf t ht x)
  obtain ⟨b, hb, -⟩ := not_freeSt (hnf t' ht' x)
  rw [holeTg_eq ha, holeTg_eq hb] at he
  exact hS _ _ _ _ ha hb (by rw [hown t ht, hown t' ht']) he

/-- **A move never re-enters the adjacency it releases** (injective single-lock runs). -/
theorem relA_ne_entA (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {τ : ℕ} (hτ : τ < L) :
    relA I conf mv τ ≠ entA I conf mv τ := by
  intro e
  unfold relA entA at e
  have hne := holeTg_ne hnf hown (t := τ + 1) (by omega) (mv τ)
  rcases Sym2.eq_iff.1 e with ⟨-, e2⟩ | ⟨e1, -⟩
  · have hs := state_of_holeTg hS hown hnf (by omega) (by omega) e2
    obtain ⟨s, hos⟩ := hmv τ hτ
    apply hinj τ (τ + 1) (by omega) (by omega)
    funext j
    by_cases hj : j = mv τ
    · subst hj; exact hs
    · exact (conf_succ_other h hτ (fun s' e' => by
        rw [hos] at e'; exact hj (Prod.mk.inj (Option.some.inj e')).1.symm)).symm
  · exact hne e1.symm

/-- **Wire alternation of entries.**  Two entries into the same adjacency are separated by a
release of it (injective single-lock run, owners, no free states). -/
theorem ent_twice (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {τ₁ τ₂ : ℕ} (h12 : τ₁ < τ₂) (hτ₂ : τ₂ < L)
    (he : entA I conf mv τ₁ = entA I conf mv τ₂) :
    ∃ τ, τ₁ < τ ∧ τ < τ₂ ∧ relA I conf mv τ = entA I conf mv τ₁ := by
  by_contra hno
  push Not at hno
  set x := mv τ₁ with hx
  set y := holeTg I (conf (τ₁ + 1)) x with hy
  have hxy : x ≠ y := (holeTg_ne hnf hown (t := τ₁ + 1) (by omega) x).symm
  -- `x` stays on its state during `(τ₁, τ₂]`
  have hstay : ∀ t, τ₁ + 1 ≤ t → t ≤ τ₂ → conf t x = conf (τ₁ + 1) x := by
    intro t h1 h2
    induction t, h1 using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have ih' := ih (by omega)
      by_cases hm : mv t = x
      · exfalso
        apply hno t (by omega) (by omega)
        unfold relA entA
        rw [hm]
        congr 1
        unfold holeTg
        rw [ih']
      · rw [← ih']
        exact conf_succ_other h (by omega) (fun s e => by
          obtain ⟨s', hs'⟩ := hmv t (by omega)
          rw [hs'] at e; exact hm (Prod.mk.inj (Option.some.inj e)).1)
  have hx2 := hstay τ₂ (by omega) le_rfl
  have hty : holeTg I (conf τ₂) x = y := by
    show holeTg I (conf τ₂) x = holeTg I (conf (τ₁ + 1)) x
    unfold holeTg; rw [hx2]
  have he' : s(mv τ₂, holeTg I (conf (τ₂ + 1)) (mv τ₂)) = s(x, y) := by
    have := he.symm; unfold entA at this; exact this
  rcases Sym2.eq_iff.1 he' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · apply relA_ne_entA hS h hown mv hmv hnf hinj hτ₂
    unfold relA entA
    rw [e1] at e2 ⊢
    rw [e2, hty]
  · obtain ⟨s, hos⟩ := hmv τ₂ hτ₂
    rw [e1] at hos
    have hst := h τ₂ hτ₂
    rw [hos] at hst
    have hys : conf (τ₂ + 1) y = s := conf_succ_mover h hτ₂ hos
    obtain ⟨u, hu, -⟩ := not_freeSt (hnf (τ₂ + 1) (by omega) y)
    obtain ⟨v, hv, -⟩ := not_freeSt (hnf τ₂ (by omega) x)
    rw [e1, holeTg_eq hu] at e2
    have hvy : I.owner v = y := by
      have := hty; rw [holeTg_eq hv] at this; exact this
    have hsx : conf τ₂ x = u := hS _ _ _ _ hv (hI _ _ hu)
      (by rw [hown τ₂ (by omega), e2]) (by rw [hvy, hown (τ₂ + 1) (by omega)])
    apply hst.1.2.2 x hxy
    rw [← hys, hu, hsx]

end Alternation

section Pending

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
/-- The holes **pending at `p` since `ρ`**: adjacencies released at some `τ ∈ [ρ, p)` and not
entered during `(τ, p)`. -/
noncomputable def Pend (I : Inst k m) (conf : ℕ → Conf k m) (mv : ℕ → Fin k) (ρ p : ℕ) :
    Finset (Sym2 (Fin k)) :=
  ((Finset.Ico ρ p).filter (fun τ => ∀ τ'', τ < τ'' → τ'' < p →
    entA I conf mv τ'' ≠ relA I conf mv τ)).image (relA I conf mv)

/-- `impMoves` grows with the right end of the window. -/
lemma impMoves_mono {mv : ℕ → Fin k} {p q q' : ℕ} (hq : q ≤ q') :
    impMoves I conf mv p q ⊆ impMoves I conf mv p q' := by
  classical
  intro τ hτ
  unfold impMoves at hτ ⊢
  rw [Finset.mem_filter, Finset.mem_Ico] at hτ ⊢
  exact ⟨⟨hτ.1.1, by omega⟩, hτ.2⟩

/-- **Pending holes are paid by imports.**  The holes released since `ρ` and still pending at `p`
number at most one more than the moves of `(ρ, p)` entering an adjacency not released since
`ρ`. -/
theorem pend_card (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {ρ p : ℕ} (hρp : ρ ≤ p) (hpL : p ≤ L) :
    (Pend I conf mv ρ p).card ≤ (impMoves I conf mv ρ p).card + 1 := by
  classical
  induction p, hρp using Nat.le_induction with
  | base => simp [Pend]
  | succ p hρp ih =>
    have ih' := ih (by omega)
    have hsub : Pend I conf mv ρ (p + 1) ⊆
        insert (relA I conf mv p) ((Pend I conf mv ρ p).erase (entA I conf mv p)) := by
      intro a ha
      unfold Pend at ha
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 ha
      rw [Finset.mem_filter, Finset.mem_Ico] at hτ
      by_cases hτp : τ = p
      · subst hτp; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, ?_⟩)
        · exact fun e => hτ.2 p (by omega) (by omega) e.symm
        · unfold Pend
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.2
            ⟨Finset.mem_Ico.2 ⟨hτ.1.1, by omega⟩, fun τ'' a b => hτ.2 τ'' a (by omega)⟩)
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hmono := Finset.card_le_card (impMoves_mono (I := I) (conf := conf) (mv := mv)
      (p := ρ) (q := p) (q' := p + 1) (by omega))
    by_cases hin : entA I conf mv p ∈ Pend I conf mv ρ p
    · have := Finset.card_erase_of_mem hin
      have hpos : 0 < (Pend I conf mv ρ p).card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · rw [Finset.erase_eq_of_notMem hin] at hc1
      rcases Nat.eq_or_lt_of_le hρp with e | hlt
      · subst e
        have : Pend I conf mv ρ ρ = ∅ := by simp [Pend]
        rw [this] at hc1
        simp at hc1
        omega
      · have hpm : p ∈ impMoves I conf mv ρ (p + 1) := by
          unfold impMoves
          refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
          rintro ⟨τ₀, a1, a2, a3⟩
          obtain ⟨τ', b1, b2, b3, b4⟩ :=
            exists_last (P := fun x => relA I conf mv x = entA I conf mv p) a2 a3
          apply hin
          unfold Pend
          refine Finset.mem_image.2 ⟨τ', Finset.mem_filter.2
            ⟨Finset.mem_Ico.2 ⟨by omega, b2⟩, ?_⟩, b3⟩
          intro τ'' c1 c2 c3
          rw [b3] at c3
          obtain ⟨x, d1, d2, d3⟩ := ent_twice hI hS h hown mv hmv hnf hinj c2 (by omega) c3
          exact b4 x (by omega) d2 (by rw [d3, c3])
        have hnot : p ∉ impMoves I conf mv ρ p := by
          unfold impMoves; rw [Finset.mem_filter, Finset.mem_Ico]; omega
        have : (insert p (impMoves I conf mv ρ p)).card ≤ (impMoves I conf mv ρ (p + 1)).card :=
          Finset.card_le_card (Finset.insert_subset hpm (impMoves_mono (Nat.le_succ p)))
        rw [Finset.card_insert_of_notMem hnot] at this
        omega

end Pending

section Depth

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **LRU depth hypothesis** with bound `d`: whenever the move at `τ` enters an adjacency whose
last release before `τ` was at `ρ`, at most `d` moves of `(ρ, τ)` enter adjacencies not released
since `ρ` — i.e. at most `d` distinct parked holes (walkers) were re-activated since that hole
was parked. -/
def DepthLE (I : Inst k m) (conf : ℕ → Conf k m) (mv : ℕ → Fin k) (L d : ℕ) : Prop :=
  ∀ ρ τ, ρ < τ → τ < L → relA I conf mv ρ = entA I conf mv τ →
    (∀ τ', ρ < τ' → τ' < τ → relA I conf mv τ' ≠ entA I conf mv τ) →
    (impMoves I conf mv ρ τ).card ≤ d

open Classical in
/-- **Windows without virgin entries import at most `d + 1` holes** under LRU depth `≤ d`.  If
every move of `(p, q)` enters an adjacency released at some earlier time, then
`|impMoves p q| ≤ d + 1`: the import with the oldest parking time `ρ₀` sees every other imported
hole pending since `ρ₀` (`pend_card`). -/
theorem depth_window (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {d : ℕ} (hdep : DepthLE I conf mv L d)
    {p q : ℕ} (hqL : q ≤ L)
    (hnv : ∀ τ, p < τ → τ < q → ∃ τ', τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ) :
    (impMoves I conf mv p q).card ≤ d + 1 := by
  set Imp := impMoves I conf mv p q with hImp
  by_cases hne : Imp.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have hmemI : ∀ τ ∈ Imp, p < τ ∧ τ < q ∧
      ¬ ∃ τ', p ≤ τ' ∧ τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ := by
    intro τ hτ
    rw [hImp] at hτ; unfold impMoves at hτ
    rw [Finset.mem_filter, Finset.mem_Ico] at hτ
    exact ⟨by omega, hτ.1.2, hτ.2⟩
  set rel : ℕ → ℕ := fun τ =>
    Nat.findGreatest (fun x => relA I conf mv x = entA I conf mv τ) (τ - 1) with hrel
  have hrelS : ∀ τ ∈ Imp, relA I conf mv (rel τ) = entA I conf mv τ ∧ rel τ < p ∧
      ∀ x, rel τ < x → x < τ → relA I conf mv x ≠ entA I conf mv τ := by
    intro τ hτ
    obtain ⟨a1, a2, a3⟩ := hmemI τ hτ
    obtain ⟨τ', b1, b2⟩ := hnv τ a1 a2
    have hs : relA I conf mv (rel τ) = entA I conf mv τ :=
      Nat.findGreatest_spec (P := fun x => relA I conf mv x = entA I conf mv τ)
        (m := τ') (by omega) b2
    have hle : rel τ ≤ τ - 1 := Nat.findGreatest_le _
    refine ⟨hs, ?_, ?_⟩
    · by_contra hc
      exact a3 ⟨rel τ, by omega, by omega, hs⟩
    · intro x c1 c2
      exact Nat.findGreatest_is_greatest (P := fun x => relA I conf mv x = entA I conf mv τ)
        c1 (by omega)
  obtain ⟨τ₀, hτ₀, hmin⟩ := Finset.exists_min_image Imp rel hne
  obtain ⟨r1, r2, r3⟩ := hrelS τ₀ hτ₀
  obtain ⟨m1, m2, -⟩ := hmemI τ₀ hτ₀
  -- the imported adjacencies are pending at `p` since `rel τ₀`
  have hsub : Imp.image (entA I conf mv) ⊆ Pend I conf mv (rel τ₀) p := by
    intro a ha
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨s1, s2, s3⟩ := hrelS τ hτ
    obtain ⟨n1, n2, -⟩ := hmemI τ hτ
    unfold Pend
    refine Finset.mem_image.2 ⟨rel τ, Finset.mem_filter.2
      ⟨Finset.mem_Ico.2 ⟨hmin τ hτ, s2⟩, ?_⟩, s1⟩
    intro τ'' c1 c2 c3
    rw [s1] at c3
    obtain ⟨x, d1, d2, d3⟩ := ent_twice hI hS h hown mv hmv hnf hinj (by omega : τ'' < τ)
      (by omega) c3
    exact s3 x (by omega) d2 (by rw [d3, c3])
  have hinjI : Set.InjOn (entA I conf mv) Imp := by
    intro a ha b hb e
    by_contra hab
    have key : ∀ a ∈ Imp, ∀ b ∈ Imp, a < b → entA I conf mv a = entA I conf mv b → False := by
      intro a ha b hb hlt e
      obtain ⟨-, b2, b3⟩ := hmemI b hb
      obtain ⟨a1, -, -⟩ := hmemI a ha
      obtain ⟨x, d1, d2, d3⟩ := ent_twice hI hS h hown mv hmv hnf hinj hlt (by omega) e
      exact b3 ⟨x, by omega, d2, by rw [d3, e]⟩
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a ha b hb hlt e
    · exact key b hb a ha hlt e.symm
  have c1 : Imp.card ≤ (Pend I conf mv (rel τ₀) p).card := by
    rw [← Finset.card_image_of_injOn hinjI]; exact Finset.card_le_card hsub
  have c2 := pend_card hI hS h hown mv hmv hnf hinj (ρ := rel τ₀) (p := p) (by omega) (by omega)
  have c3 := Finset.card_le_card (impMoves_mono (I := I) (conf := conf) (mv := mv)
    (p := rel τ₀) (q := p) (q' := τ₀) (by omega))
  have c4 := hdep (rel τ₀) τ₀ (by omega) (by omega) r1 r3
  omega

/-- **Window length under LRU depth `≤ d`**: a window without virgin entries has
`q - p ≤ impB k (d + 1) = (k + d + 3)^(d + 2) k^(2d + 4)`. -/
theorem depth_window_len (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {d : ℕ} (hdep : DepthLE I conf mv L d)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    (hnv : ∀ τ, p < τ → τ < q → ∃ τ', τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ) :
    q - p ≤ impB k (d + 1) := by
  rcases Nat.eq_or_lt_of_le hpq with e | hlt
  · subst e; simp
  have hk : 0 < k := Fin.pos (mv p)
  exact (old_import_window hI hS h hown mv hmv hnf hinj hpq hqL).trans
    (impB_mono hk (depth_window hI hS h hown mv hmv hnf hinj hdep hqL hnv))

open Classical in
/-- **Virgin entries are few**: the moves entering an adjacency never released before number at
most `k²` (they enter pairwise distinct adjacencies, `ent_twice`). -/
theorem virgin_card (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    ((Finset.range L).filter (fun τ =>
      ¬ ∃ τ', τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ)).card ≤ k * k := by
  set V := (Finset.range L).filter (fun τ =>
      ¬ ∃ τ', τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ) with hV
  have hinjV : Set.InjOn (entA I conf mv) V := by
    have key : ∀ a ∈ V, ∀ b ∈ V, a < b → entA I conf mv a = entA I conf mv b → False := by
      intro a _ b hb hlt e
      rw [hV, Finset.mem_filter, Finset.mem_range] at hb
      obtain ⟨x, -, d2, d3⟩ := ent_twice hI hS h hown mv hmv hnf hinj hlt hb.1 e
      exact hb.2 ⟨x, d2, by rw [d3, e]⟩
    intro a ha b hb e
    by_contra hab
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a ha b hb hlt e
    · exact key b hb a ha hlt e.symm
  rw [← Finset.card_image_of_injOn hinjV]
  have hsub : V.image (entA I conf mv) ⊆
      (Finset.univ : Finset (Fin k × Fin k)).image (fun x => s(x.1, x.2)) := by
    intro z _
    induction z using Sym2.ind with
    | h a b => exact Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

open Classical in
/-- **Injective single-lock runs of bounded LRU depth are polynomial.**  If every re-activation of
a parked hole has LRU depth `≤ d` (`DepthLE`), then `L ≤ (k² + 1) · impB k (d + 1)`.  The run is
cut at its `≤ k²` virgin entries (`virgin_card`, `seg_count`); each piece imports `≤ d + 1` holes
(`depth_window`). -/
theorem zp_length_depth (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {d : ℕ} (hdep : DepthLE I conf mv L d) :
    L ≤ (k * k + 1) * impB k (d + 1) := by
  set vg : ℕ → Prop := fun τ => ¬ ∃ τ', τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ with hvg
  have hseg := seg_count (fun t => vg (t + 1)) (impB k (d + 1)) L (by
    intro p q hpq hqL hno
    refine depth_window_len hI hS h hown mv hmv hnf hinj hdep hpq hqL ?_
    intro τ h1 h2
    have := hno (τ - 1) (by omega) (by omega)
    rw [show τ - 1 + 1 = τ by omega] at this
    simpa [hvg] using this) L le_rfl
  refine hseg.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ 1))
  refine le_trans ?_ (virgin_card hI hS h hown mv hmv hnf hinj)
  refine Finset.card_le_card_of_injOn (fun t => t + 1) ?_ (fun a _ b _ e => by simpa using e)
  intro t ht
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
  exact ⟨by omega, ht.2⟩

/-- **End-to-end under bounded LRU depth** (arbitrary digraphs, any start).  Along a zero-player
trajectory (single locks, owners, no free states, every step a move) whose re-activations have LRU
depth `≤ d`, every configuration `conf j` is reachable from `conf 0` within
`(k² + 1) · impB k (d + 1)` moves, and every cheapest run to it is that short. -/
theorem zp_dist_of_depth (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {d : ℕ} (hdep : DepthLE I conf mv L d)
    {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ (k * k + 1) * impB k (d + 1) ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ (k * k + 1) * impB k (d + 1) := by
  have hreach := reach_of_inj_bound h hseq mv hmv ((k * k + 1) * impB k (d + 1))
    fun L' hL' hinj =>
      zp_length_depth (L := L') hI hS (isRun_mono h hL') (fun t ht => hown t (by omega)) mv
        (fun t ht => hmv t (by omega)) (fun t ht => hnf t (by omega)) hinj
        (fun ρ τ a b c e => hdep ρ τ a (by omega) c e)
  have hex : ∃ N, N ≤ (k * k + 1) * impB k (d + 1) ∧ Reach I (conf 0) (conf j) N := by
    by_cases hjP : j ≤ (k * k + 1) * impB k (d + 1)
    · exact ⟨j, hjP, reach_prefix h mv hmv hj⟩
    · obtain ⟨j', hj', e⟩ := hreach j hj
      exact ⟨j', hj', by rw [e]; exact reach_prefix h mv hmv (by omega)⟩
  refine ⟨hex, ?_⟩
  intro conf' o' L' hs h0 hL
  obtain ⟨N, hN, hr⟩ := hex
  exact (hs.2 N (by rw [h0, hL]; exact hr)).trans hN

/-- **Only switches can be deep.**  In a zero-player run with the return property, the LRU depth of
the entry at `τ` is `≤ 1` unless the move at `τ` is the pick-up of a switch: a continuation
re-enters the hole released just before (depth 0), and a non-switch pick-up consumes the hole of
the previous bounce, whose epoch has a single import (its own pick-up).  So `DepthLE … d` with
`d ≥ 1` needs checking at switches only. -/
theorem depth_nonswitch (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    {ρ τ : ℕ} (hρτ : ρ < τ) (hτL : τ < L)
    (hlast : ∀ τ', ρ < τ' → τ' < τ → relA I conf mv τ' ≠ entA I conf mv τ)
    (hnsw : ¬ Sw I conf L mv (τ - 1)) :
    (impMoves I conf mv ρ τ).card ≤ 1 := by
  classical
  -- every import of `(ρ, τ)` is a pick-up (second move of a bounce)
  have himp : ∀ x ∈ impMoves I conf mv ρ τ, mv x = mv (x - 1) := by
    intro x hx
    unfold impMoves at hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    by_contra hne
    have := entA_cont hI h hret hseq hown mv hmv (τ := x - 1) (by omega)
      (by rw [show x - 1 + 1 = x by omega]; exact hne)
    rw [show x - 1 + 1 = x by omega] at this
    exact hx.2 ⟨x - 1, by omega, by omega, this.symm⟩
  by_cases hb : mv τ = mv (τ - 1)
  · have hB : Bnc L mv (τ - 1) := ⟨by omega, by rw [show τ - 1 + 1 = τ by omega]; exact hb⟩
    have hx : gap (Bnc L mv) (τ - 1) ≤ τ - 1 ∧
        entA I conf mv (τ - 1 + 1) = relA I conf mv (τ - 1 - gap (Bnc L mv) (τ - 1)) := by
      by_contra hx; exact hnsw ⟨hB, hx⟩
    rw [show τ - 1 + 1 = τ by omega] at hx
    set c := τ - 1 - gap (Bnc L mv) (τ - 1) with hc
    have hg := one_le_gap (bnc := Bnc L mv) (τ - 1)
    have hcρ : c ≤ ρ := by
      by_contra hlt
      exact hlast c (by omega) (by omega) hx.2.symm
    have hfree := gap_free (bnc := Bnc L mv) (t := τ - 1)
    have hsub : impMoves I conf mv ρ τ ⊆ {c + 1} := by
      intro x hxI
      have hxm := himp x hxI
      unfold impMoves at hxI
      rw [Finset.mem_filter, Finset.mem_Ico] at hxI
      rw [Finset.mem_singleton]
      by_contra hne
      exact hfree (x - 1) (by omega) (by omega)
        ⟨by omega, by rw [show x - 1 + 1 = x by omega]; exact hxm⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  · have := entA_cont hI h hret hseq hown mv hmv (τ := τ - 1) (by omega)
      (by rw [show τ - 1 + 1 = τ by omega]; exact hb)
    rw [show τ - 1 + 1 = τ by omega] at this
    have hρ : τ - 1 ≤ ρ := by
      by_contra hlt
      exact hlast (τ - 1) (by omega) (by omega) this.symm
    have : impMoves I conf mv ρ τ = ∅ := by
      unfold impMoves
      apply Finset.filter_false_of_mem
      intro x hx; rw [Finset.mem_Ico] at hx; omega
    rw [this]; simp

end Depth


section Link

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

lemma sym2_cross {α : Type*} {p q p' q' : α} (hne : p ≠ p') (he : s(p, q) = s(p', q')) :
    q = p' ∧ q' = p := by
  rcases Sym2.eq_iff.1 he with ⟨e1, -⟩ | ⟨e1, e2⟩
  · exact absurd e1 hne
  · exact ⟨e2, e1.symm⟩

/-- A router that is off `x` at `a` and on `x` at `b` entered `x` by a move in `[a, b)`. -/
lemma exists_entry (h : IsRun I conf o L) {z : Fin k} {x : Fin m} {a b : ℕ} (hab : a ≤ b)
    (hbL : b ≤ L) (ha : conf a z ≠ x) (hb : conf b z = x) :
    ∃ t, a ≤ t ∧ t < b ∧ o t = some (z, x) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd hb ha
  | succ b hab ih =>
    by_cases hbz : conf b z = x
    · obtain ⟨t, h1, h2, h3⟩ := ih (by omega) hbz
      exact ⟨t, h1, by omega, h3⟩
    · by_cases hm : ∃ s, o b = some (z, s)
      · obtain ⟨s, hs⟩ := hm
        have := conf_succ_mover h (by omega) hs
        rw [hb] at this
        exact ⟨b, hab, by omega, by rw [hs, this]⟩
      · push Not at hm
        exact absurd (by rw [← conf_succ_other h (by omega) hm]; exact hb) hbz

open Classical in
/-- **The last hop of a re-activation is a dormant or an import-set link.**  If the head `h` of a
door parked at `ρ` takes it at `τ` right after entering, by a continuation, the hole released by
`j = mv (τ - 2)`, then `j` has either been idle since `ρ` (a *dormant* link `j → h`, set before the
parking), or its last move set the link by entering the old adjacency `{j, h}` (released by `h`
before `ρ`) — an import counted in the LRU depth `|impMoves ρ τ|`.  (`hent`: the door's releaser
had entered its state by a move, which excludes a wall at the start.) -/
theorem fire_link (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hseq : ∀ t, t + 1 < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) {ρ τ : ℕ} (hρτ : ρ + 1 < τ) (hτL : τ < L)
    (hrel : relA I conf mv ρ = entA I conf mv τ)
    (hlast : ∀ τ', ρ < τ' → τ' < τ → relA I conf mv τ' ≠ entA I conf mv τ)
    (hpk : mv τ = mv (τ - 1)) (hcont : mv (τ - 1) ≠ mv (τ - 2))
    (hent : ∃ e, e < ρ ∧ o e = some (mv ρ, conf ρ (mv ρ))) :
    (∀ t, ρ ≤ t → t < τ - 2 → mv t ≠ mv (τ - 2)) ∨
      ∃ t, t ∈ impMoves I conf mv ρ τ ∧ mv t = mv (τ - 2) ∧
        entA I conf mv t = relA I conf mv (τ - 2) ∧
        ∀ t', t < t' → t' < τ - 2 → mv t' ≠ mv (τ - 2) := by
  have hmvo : ∀ t i s1, t < L → o t = some (i, s1) → mv t = i := by
    intro t i s1 ht e
    obtain ⟨s', hs'⟩ := hmv t ht
    rw [hs'] at e
    exact (Prod.mk.inj (Option.some.inj e)).1
  have hjh : mv τ ≠ mv (τ - 2) := by rw [hpk]; exact hcont
  -- no entry of the door adjacency strictly between `ρ` and `τ`
  have noEnt : ∀ t₁, ρ < t₁ → t₁ < τ → entA I conf mv t₁ ≠ entA I conf mv τ := by
    intro t₁ h1 h2 e
    obtain ⟨τ'', d1, d2, d3⟩ := ent_twice hI hS h hown mv hmv hnf hinj h2 hτL e
    exact hlast τ'' (by omega) d2 (by rw [d3, e])
  obtain ⟨sρ, hoρ⟩ := hmv ρ (by omega)
  obtain ⟨sτ, hoτ⟩ := hmv τ hτL
  have hsτ : conf (τ + 1) (mv τ) = sτ := conf_succ_mover h hτL hoτ
  rw [← hsτ] at hoτ
  -- the releaser of the door is not its head
  have hzh : mv ρ ≠ mv τ := by
    intro ezh
    have e1 := hrel
    unfold relA entA at e1
    rw [ezh, Sym2.congr_right] at e1
    have hc := state_of_holeTg hS hown hnf (by omega) (by omega) e1
    rw [ezh] at hoρ
    obtain ⟨t₁, a1, a2, i, s1, ho1, hi, htw1⟩ :=
      hret (mv τ) ρ (τ + 1) (by omega) hc.symm ρ le_rfl (by omega) sρ hoρ
    have hit : mv t₁ = i := hmvo t₁ i s1 (by omega) ho1
    have hown1 : I.owner s1 = i := owner_mover h (by omega) ho1
    have hg1 : holeTg I (conf (t₁ + 1)) i = mv τ := by
      rw [holeTg_eq (by rw [conf_succ_mover h (by omega) ho1]; exact htw1), hown ρ (by omega)]
    have hg2 : holeTg I (conf ρ) (mv τ) = i := by
      rw [holeTg_eq (hI _ _ htw1), hown1]
    have ht1ρ : t₁ ≠ ρ := fun e => hi (by rw [← hit, e, ← ezh])
    have ht1τ : t₁ ≠ τ := fun e => hi (by rw [← hit, e])
    apply noEnt t₁ (by omega) (by omega)
    rw [← hrel]
    unfold relA entA
    rw [hit, hg1, ezh, hg2, Sym2.eq_swap]
  -- the door adjacency is `{mv ρ, mv τ}`
  have hD : holeTg I (conf ρ) (mv ρ) = mv τ ∧ holeTg I (conf (τ + 1)) (mv τ) = mv ρ := by
    have e1 := hrel
    unfold relA entA at e1
    exact sym2_cross hzh e1
  have htw : I.twin (conf (τ + 1) (mv τ)) = some (conf ρ (mv ρ)) := by
    obtain ⟨x', hx', -⟩ := not_freeSt (hnf ρ (by omega) (mv ρ))
    obtain ⟨s', hs', -⟩ := not_freeSt (hnf (τ + 1) (by omega) (mv τ))
    have ox' : I.owner x' = mv τ := by rw [← hD.1, holeTg_eq hx']
    have os' : I.owner s' = mv ρ := by rw [← hD.2, holeTg_eq hs']
    have := hS _ _ _ _ hx' (hI _ _ hs') (by rw [hown ρ (by omega), os'])
      (by rw [ox', hown (τ + 1) (by omega)])
    rw [hs', this]
  have htwx : I.twin (conf ρ (mv ρ)) = some (conf (τ + 1) (mv τ)) := hI _ _ htw
  -- the last entry of the releaser into its door state before `ρ`
  classical
  obtain ⟨e₀, he1, he2⟩ := hent
  obtain ⟨e, -, heρ, heo, helast⟩ :=
    exists_last (P := fun e => o e = some (mv ρ, conf ρ (mv ρ))) he1 he2
  have zon : ∀ t', e < t' → t' ≤ ρ → conf t' (mv ρ) = conf ρ (mv ρ) := by
    intro t' h1 h2
    by_contra hne
    obtain ⟨t₁, a1, a2, a3⟩ := exists_entry h h2 (by omega) hne rfl
    exact helast t₁ (by omega) a2 a3
  -- no wall between the door's ends after `e`
  have nowall : ∀ t', e < t' → t' ≤ L → conf t' (mv ρ) = conf ρ (mv ρ) →
      conf t' (mv τ) ≠ conf (τ + 1) (mv τ) := by
    intro t' h1 h2 hz hh
    have g1 : holeTg I (conf t') (mv τ) = mv ρ := by
      rw [holeTg_eq (by rw [hh]; exact htw), hown ρ (by omega)]
    have g2 : holeTg I (conf t') (mv ρ) = mv τ := by
      rw [holeTg_eq (by rw [hz]; exact htwx), hown (τ + 1) (by omega)]
    obtain ⟨w1, -⟩ := wall_mono hI hS h hown hnf (t' := e) (t := t') (by omega) h2
      (Ne.symm hzh) g1 g2
    have hce := state_of_holeTg hS hown hnf (by omega) h2 (w1.trans g1.symm)
    have hst := h e (by omega)
    rw [heo] at hst
    exact hst.1.2.2 (mv τ) (Ne.symm hzh) (by rw [hce, hh, htwx])
  have hzx : ∀ t', ρ < t' → t' ≤ τ → conf t' (mv ρ) ≠ conf ρ (mv ρ) := by
    intro t' h1 h2 hc
    obtain ⟨t₁, a1, a2, i, s1, ho1, hi, htw1⟩ :=
      hret (mv ρ) ρ t' (by omega) hc ρ le_rfl h1 sρ hoρ
    have hs1 : s1 = conf (τ + 1) (mv τ) := by
      have := hI _ _ htw1
      rw [htwx] at this
      exact (Option.some.inj this).symm
    have hi' : i = mv τ := by rw [← owner_mover h (by omega) ho1, hs1, hown (τ + 1) (by omega)]
    have hit : mv t₁ = i := hmvo t₁ i s1 (by omega) ho1
    have ht1 : t₁ ≠ ρ := fun e' => hi (by rw [← hit, e'])
    have ho1' : o t₁ = some (mv τ, s1) := by rw [← hi']; exact ho1
    have hg : holeTg I (conf (t₁ + 1)) (mv τ) = mv ρ := by
      rw [holeTg_eq (by rw [conf_succ_mover h (by omega) ho1', hs1]; exact htw),
        hown ρ (by omega)]
    apply noEnt t₁ (by omega) (by omega)
    unfold entA
    rw [hit, hi', hg, hD.2]
  have hys : ∀ t', e < t' → t' ≤ τ → conf t' (mv τ) ≠ conf (τ + 1) (mv τ) := by
    intro t' h1 h2 hc
    by_cases ht' : t' ≤ ρ
    · exact nowall t' h1 (by omega) (zon t' h1 ht') hc
    · have hρs : conf ρ (mv τ) ≠ conf (τ + 1) (mv τ) :=
        nowall ρ heρ (by omega) rfl
      obtain ⟨t₁, a1, a2, a3⟩ := exists_entry h (a := ρ) (b := t') (by omega) (by omega) hρs hc
      have hit : mv t₁ = mv τ := hmvo t₁ _ _ (by omega) a3
      have ht1 : t₁ ≠ ρ := fun e' => hzh (by rw [← e', hit])
      apply noEnt t₁ (by omega) (by omega)
      unfold entA
      rw [hit]
      congr 1
      unfold holeTg
      rw [conf_succ_mover h (by omega) a3]
  -- the head never sits on its entry state `conf τ (mv τ)` in `(ρ, τ)`
  have hedge : I.edge (conf τ (mv τ)) (conf (τ + 1) (mv τ)) := by
    have hst := h τ hτL
    rw [hoτ] at hst
    exact hst.1.1
  have NA : ∀ t'', ρ < t'' → t'' < τ → conf t'' (mv τ) ≠ conf τ (mv τ) := by
    intro t'' h1 h2 hc
    exact parked_unready hI h hseq hown hτL heρ.le heo htw (hown (τ + 1) (by omega) (mv τ)) hzx hys
      t'' h1 h2 (by rw [hc]; exact hedge)
  -- the link `j → h`
  have hcont' := entA_cont hI h hret hseq hown mv hmv (τ := τ - 2) (by omega)
    (by rw [show τ - 2 + 1 = τ - 1 by omega]; exact hcont)
  rw [show τ - 2 + 1 = τ - 1 by omega] at hcont'
  have he1 : entA I conf mv (τ - 1) = s(mv τ, holeTg I (conf τ) (mv τ)) := by
    unfold entA; rw [show τ - 1 + 1 = τ by omega, ← hpk]
  have hlink : holeTg I (conf τ) (mv τ) = mv (τ - 2) ∧
      holeTg I (conf (τ - 2)) (mv (τ - 2)) = mv τ := by
    have := hcont'.symm.trans he1
    unfold relA at this
    have := sym2_cross (Ne.symm hjh) this
    exact ⟨this.2, this.1⟩
  have hA : relA I conf mv (τ - 2) = s(mv (τ - 2), mv τ) := by
    unfold relA; rw [hlink.2]
  by_cases hidle : ∀ t, ρ ≤ t → t < τ - 2 → mv t ≠ mv (τ - 2)
  · exact Or.inl hidle
  right
  push Not at hidle
  obtain ⟨t₀, a1, a2, a3⟩ := hidle
  obtain ⟨t, b1, b2, b3, b4⟩ := exists_last (P := fun t => mv t = mv (τ - 2)) a2 a3
  have hc : conf (τ - 2) (mv (τ - 2)) = conf (t + 1) (mv (τ - 2)) :=
    conf_const_mv h mv hmv (by omega) (by omega) (fun d d1 d2 => b4 d (by omega) d2)
  have hEnt : entA I conf mv t = relA I conf mv (τ - 2) := by
    unfold entA relA
    rw [b3]
    congr 1
    unfold holeTg
    rw [hc]
  have hEntT : entA I conf mv t = s(mv (τ - 2), mv τ) := hEnt.trans hA
  have htg : holeTg I (conf (t + 1)) (mv (τ - 2)) = mv τ := by
    have := hEntT
    unfold entA at this
    rw [b3, Sym2.congr_right] at this
    exact this
  refine ⟨t, ?_, b3, hEnt, fun t' c1 c2 => b4 t' c1 c2⟩
  have htρ : t ≠ ρ := by
    intro etr
    apply relA_ne_entA hS h hown mv hmv hnf hinj (τ := ρ) (by omega)
    have e2 : entA I conf mv ρ = s(mv (τ - 2), mv τ) := by rw [← etr]; exact hEntT
    rw [e2]
    unfold relA
    rw [hD.1, ← etr, b3]
  unfold impMoves
  refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
  rintro ⟨τ', c1, c2, c3⟩
  rw [hEntT] at c3
  unfold relA at c3
  rcases Sym2.eq_iff.1 c3 with ⟨d1, d2⟩ | ⟨d1, d2⟩
  · -- released by `j`: `j` re-enters at `t` the state it left at `τ'`
    rw [d1] at d2
    have hcj := state_of_holeTg hS hown hnf (by omega) (by omega) (htg.trans d2.symm)
    obtain ⟨sj, hsj⟩ := hmv τ' (by omega)
    rw [d1] at hsj
    obtain ⟨t₁, f1, f2, i, s1, ho1, hi, htw1⟩ :=
      hret (mv (τ - 2)) τ' (t + 1) (by omega) hcj τ' le_rfl (by omega) sj hsj
    have hi' : i = mv τ := by
      rw [← d2, holeTg_eq (hI _ _ htw1), owner_mover h (by omega) ho1]
    rw [hi'] at ho1
    apply NA (t₁ + 1) (by omega) (by omega)
    apply state_of_holeTg hS hown hnf (by omega) (by omega)
    rw [hlink.1, holeTg_eq (by rw [conf_succ_mover h (by omega) ho1]; exact htw1),
      hown τ' (by omega)]
  · -- released by the head `h` itself
    rw [d1] at d2
    have hch := state_of_holeTg hS hown hnf (by omega) (by omega) (d2.trans hlink.1.symm)
    by_cases hτρ : τ' = ρ
    · exact hzh (by rw [← hτρ, d1])
    · exact NA τ' (by omega) (by omega) hch

end Link

section Untouched

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
/-- The **untouched entries** of `[0, L)` after the first move: moves `τ ∈ [1, L)` entering an
adjacency that no earlier move released (free since time `0`, or held since time `0` by the other
end and never released).  In zero-player runs these are HD's *untouched pick-ups*
(`MXSwChain.untouched_bounce`). -/
noncomputable def untouched (I : Inst k m) (conf : ℕ → Conf k m) (mv : ℕ → Fin k) (L : ℕ) :
    Finset ℕ :=
  (Finset.Ico 1 L).filter (fun τ => ¬ ∃ τ', τ' < τ ∧ relA I conf mv τ' = entA I conf mv τ)

lemma untouched_eq (mv : ℕ → Fin k) (L : ℕ) :
    untouched I conf mv L = impMoves I conf mv 0 L := by
  classical
  unfold untouched impMoves
  refine Finset.filter_congr (fun τ _ => ?_)
  constructor
  · rintro hn ⟨τ', -, a, b⟩; exact hn ⟨τ', a, b⟩
  · rintro hn ⟨τ', a, b⟩; exact hn ⟨τ', Nat.zero_le _, a, b⟩

lemma untouched_mono (mv : ℕ → Fin k) {L L' : ℕ} (hL : L' ≤ L) :
    untouched I conf mv L' ⊆ untouched I conf mv L := by
  classical
  intro τ hτ
  unfold untouched at hτ ⊢
  rw [Finset.mem_filter, Finset.mem_Ico] at hτ ⊢
  exact ⟨⟨hτ.1.1, by omega⟩, hτ.2⟩

/-- **Few untouched entries ⇒ short run** (any injective single-lock run, walls allowed):
`L ≤ (k + V + 2)^(V + 1) k^(2V + 2)` where `V = |untouched|`.  This is `old_import_window` on the
whole run: the only imports of `[0, L)` are the untouched entries.  So HD's conjecture (HD-19: one
untouched pick-up in the injective prefix) — and already any constant bound on untouched pick-ups —
makes zero-player runs polynomial, with no switch or depth bookkeeping. -/
theorem zp_length_untouched (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j))
    (hinj : ∀ a b, a < b → b ≤ L → conf a ≠ conf b) :
    L ≤ impB k (untouched I conf mv L).card := by
  have := old_import_window hI hS h hown mv hmv hnf hinj (Nat.zero_le L) le_rfl
  rw [untouched_eq]
  simpa using this

/-- **End-to-end from an untouched-entry bound** (arbitrary digraphs, any start).  Along a
zero-player trajectory (single locks, owners, no free states, every step a move) with at most `V₀`
untouched entries, every configuration `conf j` is reachable from `conf 0` within
`impB k V₀ = (k + V₀ + 2)^(V₀ + 1) k^(2V₀ + 2)` moves, and every cheapest run to it is that short. -/
theorem zp_dist_of_untouched (hI : I.SymmTwin) (hS : EarSingleLock I)
    (h : IsRun I conf o L) (hseq : ∀ t, t < L → SeqAt I conf o t)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    (mv : ℕ → Fin k) (hmv : ∀ t, t < L → ∃ s, o t = some (mv t, s))
    (hnf : ∀ t, t ≤ L → ∀ j, ¬ FreeSt I (conf t j)) {V₀ : ℕ}
    (hV : (untouched I conf mv L).card ≤ V₀) {j : ℕ} (hj : j ≤ L) :
    (∃ N, N ≤ impB k V₀ ∧ Reach I (conf 0) (conf j) N) ∧
      ∀ {conf' : ℕ → Conf k m} {o' : ℕ → Option (Fin k × Fin m)} {L' : ℕ},
        IsShortest I conf' o' L' → conf' 0 = conf 0 → conf' L' = conf j →
        nMoves o' L' ≤ impB k V₀ := by
  have hreach := reach_of_inj_bound h hseq mv hmv (impB k V₀) fun L' hL' hinj => by
    rcases Nat.eq_zero_or_pos L' with e | hpos
    · rw [e]; exact Nat.zero_le _
    have hk : 0 < k := Fin.pos (mv 0)
    refine (zp_length_untouched (L := L') hI hS (isRun_mono h hL')
      (fun t ht => hown t (by omega)) mv (fun t ht => hmv t (by omega))
      (fun t ht => hnf t (by omega)) hinj).trans (impB_mono hk ?_)
    exact (Finset.card_le_card (untouched_mono mv hL')).trans hV
  have hex : ∃ N, N ≤ impB k V₀ ∧ Reach I (conf 0) (conf j) N := by
    by_cases hjP : j ≤ impB k V₀
    · exact ⟨j, hjP, reach_prefix h mv hmv hj⟩
    · obtain ⟨j', hj', e⟩ := hreach j hj
      exact ⟨j', hj', by rw [e]; exact reach_prefix h mv hmv (by omega)⟩
  refine ⟨hex, ?_⟩
  intro conf' o' L' hs h0 hL
  obtain ⟨N, hN, hr⟩ := hex
  exact (hs.2 N (by rw [h0, hL]; exact hr)).trans hN

end Untouched

end ZeroPlayer
end MX
