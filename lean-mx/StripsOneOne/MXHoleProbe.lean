import StripsOneOne.MXEarProbe
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Hole probe: quiet windows, one hole, cyclomatic number two (HANDOFF.md §47, upper-bound path)

In a window without free tokens and walls every token points along one adjacency (no two tokens
on one adjacency), the unoccupied adjacencies are the *holes* (`ear_hole_card`), and with single
locks the targets determine the configuration (`ear_conf_eq_of_tg`).  This file turns that into
polynomial bounds for components of cyclomatic number two (B4 at `β = 2`).

**Feedback rigidity and the quiet core.**
* **`fvs_rigid`**: two wall-free pointer assignments on `T` with the same occupied adjacencies that
  agree on a set `F` coincide, provided `T \ F` carries no cycle (certificate: a potential with
  at most one lower neighbour off `F`).  The differing tokens are closed under both assignments; a
  token of maximal potential among them has two lower neighbours.
* **`hole_quiet_core`**: in a deletion-free run with single locks, a window in which the tokens
  outside `T` stand still and every `T`-token points without walls has at most
  `C(|E|, |T|) · k^|F|` moves (`E` ⊇ adjacencies of `T`): the configuration after a move is
  determined by its occupied adjacencies and the targets on `F`, and never repeats.

**Assembly** (generic): `unfrozen_prop` (an unfrozen quiet interval stays unfrozen, outsiders
idle), `frozen_window` (a frozen token makes the window a run of `inertInst I {f}`),
`quiet_assembly` (events `×` quiet windows, via `rg_events_card`, `rg_count_split`);
`bridge_att` (a path hanging at an attachment token consists of lock bridges).

**Bowtie** (`IsBowtie` of `MXBowtieReduce.lean`).
* `IsBowtie.lock`, `free_out`, `btE`/`card_btE` (one hole), `cert` (`X` is a feedback token).
* `IsBowtie.frozen_X` (forest), `IsBowtie.frozen_side` (ring with hanging paths, cactus),
  `bow_frozen_window` — no single-lock hypothesis.
* **`bow_bound`** (any locks): a bowtie run is polynomial once its *unfrozen* quiet windows are.
* **`sbow_unfrozen`**, **`sbow_bound`, `sbow_shortest`**: with single locks (`EarSingleLock`)
  walk-deletion-free / cheapest runs on a bowtie are polynomial.
* **`hbow_cross`, `hbow_bound`**: it suffices that the adjacencies of *one side* `insert X A` carry
  single locks (`SingleOn`); side `B` and `X`'s locks into `B` may be parallel.  Clean crossings
  of `X` into `A` leave `insert X A` closed and hole-free, determined by `X`'s target, hence at
  most `k` of them (`DelFree.closed_repeat`); the others lie at events or in frozen windows.

**Theta** (`IsTheta`: branch tokens `u ≠ v`, three paths with positions, at most one empty).
* `IsTheta.ring` (two paths form a ring), `frozen_end` (spider: forest), `frozen_path` (ring with
  two hanging pieces: cactus), `th_frozen_window`, **`th_bound`** (any locks: reduction to
  unfrozen windows), `thE`/`card_thE` (one hole), `cert` (feedback set `{u, v}`).
* **`sth_unfrozen`, `sth_bound`, `sth_shortest`**: single-lock thetas are polynomial.

**Walkers and stays.**
* **`hole_next_filler`** (single locks, return property): an adjacency vacated by `z` is next
  occupied by its other endpoint — every hole is a walker without immediate reversal, and with all
  tokens pointing a deterministic one (exit = previous entry).
* **`stay_once`** (parallel locks): while `a` points at `b` and `b` never points back, `a` never
  re-enters a state; stays per pointing epoch are at most the number of parallel locks.

**Paper (ro/sec47/paths.md, UB-2/UB-3).**  Exchange theorem: in unfrozen quiet windows every token
is an independent automaton reading its own arrival sequence (nothing blocks except "the target
adjacency must be a hole"), so cheapest runs of bowties/thetas with arbitrary parallel locks have
polynomial unfrozen windows (Chrobak normal form for degree-2 tokens, product of the router
automata); with `bow_bound`/`th_bound` they are polynomial.  Not formal (it builds a new run).
Single-lock MX without free states is an ownership game on the router graph; complete router
digraphs (matching reconfiguration) and rotor routers (marked graphs) are polynomial, so a hard
family needs unboundedly many choice routers.
-/

namespace MX

variable {k m : ℕ}

/-! ### Feedback rigidity of pointer assignments -/

section Rigid

/-- One step of the difference set: if `g` and `g'` occupy the same adjacencies and `g` has no
wall, then a token `z` on which they differ points (under `g`) at a token `g z ≠ z` of `T` on which
they differ as well. -/
lemma rigid_step {T : Finset (Fin k)} {g g' : Fin k → Fin k}
    (himg : T.image (fun z => s(z, g z)) = T.image (fun z => s(z, g' z)))
    (hnw : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → g a = b → g b ≠ a) {z : Fin k} (hz : z ∈ T)
    (hne : g z ≠ g' z) : g z ∈ T ∧ g z ≠ z ∧ g (g z) ≠ g' (g z) := by
  classical
  have hmem : s(z, g z) ∈ T.image (fun z => s(z, g' z)) :=
    himg ▸ Finset.mem_image_of_mem (fun z => s(z, g z)) hz
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 hmem
  rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · subst e1; exact absurd e2.symm hne
  · -- `w = g z` and `g' w = z`
    have hgz : g z ≠ z := by
      intro h'
      apply hne
      have hw' : w = z := e1.trans h'
      rw [hw'] at e2
      rw [h', e2]
    have hwT : g z ∈ T := e1 ▸ hw
    refine ⟨hwT, hgz, ?_⟩
    rw [← e1, e2, e1]
    exact hnw z hz (g z) hwT (Ne.symm hgz) rfl

/-- **Feedback rigidity.**  Let `tg`, `tg'` be wall-free pointer assignments on `T` (every
`z ∈ T` points at an adjacent `tg z`) that occupy the same adjacencies and agree on `F`.  If
`T \ F` carries no cycle — certified by a potential `ρ` such that every `z ∈ T \ F` has at most one
neighbour in `T \ F` of potential `≤ ρ z` — then `tg = tg'` on `T`.  (The tokens on which they
differ are closed under both assignments; a token of maximal potential among them has two such
neighbours.) -/
theorem fvs_rigid {T F : Finset (Fin k)} {adj : Fin k → Fin k → Prop} {ρ : Fin k → ℕ}
    (hcert : ∀ z ∈ T, z ∉ F → ∀ w₁ ∈ T, w₁ ∉ F → ∀ w₂ ∈ T, w₂ ∉ F → w₁ ≠ z → w₂ ≠ z →
      adj z w₁ → adj z w₂ → ρ w₁ ≤ ρ z → ρ w₂ ≤ ρ z → w₁ = w₂)
    {tg tg' : Fin k → Fin k} (hadj : ∀ z ∈ T, adj z (tg z)) (hadj' : ∀ z ∈ T, adj z (tg' z))
    (himg : T.image (fun z => s(z, tg z)) = T.image (fun z => s(z, tg' z)))
    (hnw : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → tg a = b → tg b ≠ a)
    (hnw' : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → tg' a = b → tg' b ≠ a)
    (hF : ∀ z ∈ F, tg z = tg' z) : ∀ z ∈ T, tg z = tg' z := by
  classical
  by_contra hno
  push Not at hno
  set D := T.filter (fun z => tg z ≠ tg' z) with hD
  have hDne : D.Nonempty := by
    obtain ⟨z, hz, hne⟩ := hno
    exact ⟨z, Finset.mem_filter.2 ⟨hz, hne⟩⟩
  obtain ⟨z, hzD, hmax⟩ := Finset.exists_max_image D ρ hDne
  rw [hD, Finset.mem_filter] at hzD
  obtain ⟨hzT, hne⟩ := hzD
  have hnF : ∀ w, tg w ≠ tg' w → w ∉ F := fun w h' hw => h' (hF w hw)
  obtain ⟨h1T, h1z, h1D⟩ := rigid_step himg hnw hzT hne
  obtain ⟨h2T, h2z, h2D⟩ := rigid_step himg.symm hnw' hzT (Ne.symm hne)
  have hle1 : ρ (tg z) ≤ ρ z := hmax _ (Finset.mem_filter.2 ⟨h1T, h1D⟩)
  have hle2 : ρ (tg' z) ≤ ρ z := hmax _ (Finset.mem_filter.2 ⟨h2T, Ne.symm h2D⟩)
  exact hne (hcert z hzT (hnF z hne) _ h1T (hnF _ h1D) _ h2T (hnF _ (Ne.symm h2D)) h1z h2z
    (hadj z hzT) (hadj' z hzT) hle1 hle2)

end Rigid

/-! ### Quiet windows with single locks -/

section Quiet

/-- The token that `z` points at in configuration `c` (`z` itself if its state has no twin). -/
def holeTg (I : Inst k m) (c : Conf k m) (z : Fin k) : Fin k :=
  ((I.twin (c z)).map I.owner).getD z

lemma holeTg_eq {I : Inst k m} {c : Conf k m} {z : Fin k} {s' : Fin m}
    (h : I.twin (c z) = some s') : holeTg I c z = I.owner s' := by
  simp [holeTg, h]

lemma not_freeSt {I : Inst k m} {s : Fin m} (h : ¬ FreeSt I s) :
    ∃ s', I.twin s = some s' ∧ I.owner s' ≠ I.owner s := by
  unfold FreeSt at h
  push Not at h
  exact h

lemma choose_le_succ {a b : ℕ} (h : a ≤ b + 1) : a.choose b ≤ b + 1 := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
  · rcases Nat.eq_or_lt_of_le hge with e | hlt
    · rw [← e, Nat.choose_self]; omega
    · have : a = b + 1 := by omega
      rw [this, Nat.choose_succ_self_right]

lemma card_piFinset_F (F : Finset (Fin k)) :
    (Fintype.piFinset (fun z : Fin k => if z ∈ F then (Finset.univ : Finset (Fin k)) else {z})).card
      = k ^ F.card := by
  classical
  rw [Fintype.card_piFinset]
  have : ∀ z : Fin k, ((if z ∈ F then (Finset.univ : Finset (Fin k)) else {z})).card =
      if z ∈ F then k else 1 := by
    intro z; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Quiet windows with single locks.**  In a deletion-free run with single locks, let `[p, q]`
be a window in which the tokens outside `T` stand still, every `T`-token sits on a state twinned
with another token (no free token) and no `T`-token is in a wall.  Let `E` contain the adjacencies
of `T`, and let `F ⊆` tokens be a feedback set: `T \ F` carries no cycle (potential certificate
as in `fvs_rigid`).  Then the window has at most `C(|E|, |T|) · k ^ |F|` moves: the configuration
after each move is determined by its occupied adjacencies (a `|T|`-subset of `E`, `ear_hole_card`)
and the targets of the `F`-tokens (`fvs_rigid`, `ear_conf_eq_of_tg`), and configurations never
repeat across a move (`ear_conf_ne`). -/
theorem hole_quiet_core (hS : EarSingleLock I) (hd : DelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {p q : ℕ} (hqL : q ≤ L) (T F : Finset (Fin k)) (E : Finset (Sym2 (Fin k))) (ρ : Fin k → ℕ)
    (hnf : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, ¬ FreeSt I (conf t z))
    (hnp : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, ¬ InPair I (conf t) z)
    (hstat : ∀ t, p ≤ t → t ≤ q → ∀ z, z ∉ T → conf t z = conf p z)
    (hE : ∀ z ∈ T, ∀ s s', I.owner s = z → I.twin s = some s' → I.owner s' ≠ z →
      s(z, I.owner s') ∈ E)
    (hcert : ∀ z ∈ T, z ∉ F → ∀ w₁ ∈ T, w₁ ∉ F → ∀ w₂ ∈ T, w₂ ∉ F → w₁ ≠ z → w₂ ≠ z →
      EarAdj I z w₁ → EarAdj I z w₂ → ρ w₁ ≤ ρ z → ρ w₂ ≤ ρ z → w₁ = w₂) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ E.card.choose T.card * k ^ F.card := by
  classical
  -- pointing data at a time of the window
  have hpt : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, ∃ s', I.twin (conf t z) = some s' ∧
      I.owner s' ≠ z ∧ holeTg I (conf t) z = I.owner s' := by
    intro t h1 h2 z hz
    obtain ⟨s', htw, hne⟩ := not_freeSt (hnf t h1 h2 z hz)
    rw [hown t (by omega) z] at hne
    exact ⟨s', htw, hne, holeTg_eq htw⟩
  have hEP : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, EarPts I (conf t) z (holeTg I (conf t) z) := by
    intro t h1 h2 z hz
    obtain ⟨s', htw, -, he⟩ := hpt t h1 h2 z hz
    exact ⟨s', htw, he.symm⟩
  have hnwP : ∀ t, p ≤ t → t ≤ q → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → EarPts I (conf t) a b →
      ¬ EarPts I (conf t) b a := by
    intro t h1 h2 a ha b _ hab ⟨s₁, h₁, e₁⟩ ⟨s₂, h₂, e₂⟩
    exact hnp t h1 h2 a ha ⟨b, Ne.symm hab, mem_bstates.2 ⟨hown t (by omega) a, s₁, h₁, e₁⟩,
      mem_bstates.2 ⟨hown t (by omega) b, s₂, h₂, e₂⟩⟩
  have hnwT : ∀ t, p ≤ t → t ≤ q → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → holeTg I (conf t) a = b →
      holeTg I (conf t) b ≠ a := by
    intro t h1 h2 a ha b hb hab e1 e2
    have p1 := hEP t h1 h2 a ha
    have p2 := hEP t h1 h2 b hb
    rw [e1] at p1; rw [e2] at p2
    exact hnwP t h1 h2 a ha b hb hab p1 p2
  have hadjT : ∀ t, p ≤ t → t ≤ q → ∀ z ∈ T, EarAdj I z (holeTg I (conf t) z) := by
    intro t h1 h2 z hz
    obtain ⟨s', htw, -, he⟩ := hpt t h1 h2 z hz
    exact ⟨conf t z, s', htw, hown t (by omega) z, he.symm⟩
  -- the key of a time
  set key : ℕ → Finset (Sym2 (Fin k)) × (Fin k → Fin k) := fun t =>
    (T.image (fun z => s(z, holeTg I (conf t) z)),
      fun z => if z ∈ F then holeTg I (conf t) z else z) with hkey
  set Cod := (E.powersetCard T.card) ×ˢ
    (Fintype.piFinset (fun z : Fin k => if z ∈ F then (Finset.univ : Finset (Fin k)) else {z}))
    with hCod
  have hmem : ∀ t, p ≤ t → t ≤ q → key t ∈ Cod := by
    intro t h1 h2
    refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨s', htw, hne, he'⟩ := hpt t h1 h2 z hz
      rw [he']
      exact hE z hz (conf t z) s' (hown t (by omega) z) htw hne
    · exact Finset.card_image_of_injOn (ear_pair_injOn I (conf t) T _ (hEP t h1 h2)
        (hnwP t h1 h2))
    · rw [Fintype.mem_piFinset]
      intro z
      by_cases hz : z ∈ F <;> simp [hkey, hz]
  have hdet : ∀ t₁ t₂, p ≤ t₁ → t₁ ≤ q → p ≤ t₂ → t₂ ≤ q → key t₁ = key t₂ →
      conf t₁ = conf t₂ := by
    intro t₁ t₂ a1 b1 a2 b2 he
    rw [hkey, Prod.mk.injEq] at he
    obtain ⟨himg, hFf⟩ := he
    have hF : ∀ z ∈ F, holeTg I (conf t₁) z = holeTg I (conf t₂) z := by
      intro z hz
      have := congrFun hFf z
      simpa [hz] using this
    have hall := fvs_rigid hcert (hadjT t₁ a1 b1) (hadjT t₂ a2 b2) himg (hnwT t₁ a1 b1)
      (hnwT t₂ a2 b2) hF
    funext z
    by_cases hz : z ∈ T
    · obtain ⟨s₁, h₁, -, e₁⟩ := hpt t₁ a1 b1 z hz
      obtain ⟨s₂, h₂, -, e₂⟩ := hpt t₂ a2 b2 z hz
      exact hS _ _ _ _ h₁ h₂ (by rw [hown t₁ (by omega), hown t₂ (by omega)])
        (by rw [← e₁, ← e₂]; exact hall z hz)
    · rw [hstat t₁ a1 b1 z hz, hstat t₂ a2 b2 z hz]
  calc ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ Cod.card := by
        apply Finset.card_le_card_of_injOn (fun t => key (t + 1))
        · intro t ht
          rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at ht
          exact hmem (t + 1) (by omega) (by omega)
        · intro a ha b hb hab
          rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at ha hb
          have hc := hdet (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) hab
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact ear_conf_ne hd (a := a + 1) (b := b + 1) (by omega) (by omega) (t₀ := b)
              (by omega) (by omega) hb.2 hc.symm
          · exact ear_conf_ne hd (a := b + 1) (b := a + 1) (by omega) (by omega) (t₀ := a)
              (by omega) (by omega) ha.2 hc
    _ = E.card.choose T.card * k ^ F.card := by
        rw [hCod, Finset.card_product, Finset.card_powersetCard, card_piFinset_F]

end Quiet

/-! ### Bridges along a path through an attachment token -/

/-- **Bridges of a path with an attachment token.**  Let `Q` carry injective levels, and let every
lock of a `Q`-token other than `X` lead to a `Q`-token one level up or down (the attachment token
`X ∈ Q` may have further locks, e.g. into a ring).  Then every lock between two `Q`-tokens of
adjacent levels is a lock bridge: cut on the side away from `X`. -/
lemma bridge_att {J : Inst k m} (hJ : J.SymmTwin) (Q : Finset (Fin k)) (X : Fin k)
    (lev : Fin k → ℕ) (hlev : ∀ a ∈ Q, ∀ b ∈ Q, lev a = lev b → a = b)
    (hQ : ∀ s s', J.twin s = some s' → J.owner s ≠ J.owner s' → J.owner s ∈ Q →
      J.owner s ≠ X → J.owner s' ∈ Q ∧
        (lev (J.owner s') = lev (J.owner s) + 1 ∨ lev (J.owner s) = lev (J.owner s') + 1))
    {x y : Fin k} (hx : x ∈ Q) (hy : y ∈ Q)
    (hxy : lev y = lev x + 1 ∨ lev x = lev y + 1) : ∃ S, IsLockBridge J S x y := by
  classical
  have hX : ∀ a ∈ Q, lev a ≠ lev X → a ≠ X := fun a _ hne e => hne (by rw [e])
  rcases hxy with hxy | hxy
  · by_cases hc : lev y ≤ lev X
    · refine ⟨Q.filter (fun a => lev a ≤ lev x), Finset.mem_filter.2 ⟨hx, le_rfl⟩,
        fun hm => by have := (Finset.mem_filter.1 hm).2; omega, ?_⟩
      intro s s' htw hs hs'
      rw [Finset.mem_filter] at hs hs'
      have hne : J.owner s ≠ J.owner s' := fun e => hs' (e ▸ hs)
      obtain ⟨h1, h2⟩ := hQ s s' htw hne hs.1 (hX _ hs.1 (by omega))
      have hlt : lev x < lev (J.owner s') := by
        by_contra hc'; exact hs' ⟨h1, by omega⟩
      have hs2 := hs.2
      exact ⟨hlev _ hs.1 x hx (by omega), hlev _ h1 y hy (by omega)⟩
    · refine ⟨Finset.univ.filter (fun a => ¬ (a ∈ Q ∧ lev y ≤ lev a)),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hm => by omega⟩,
        fun hm => (Finset.mem_filter.1 hm).2 ⟨hy, le_rfl⟩, ?_⟩
      intro s s' htw hs hs'
      rw [Finset.mem_filter] at hs hs'
      have hs'' : J.owner s' ∈ Q ∧ lev y ≤ lev (J.owner s') := by
        by_contra hc'; exact hs' ⟨Finset.mem_univ _, hc'⟩
      have hne : J.owner s' ≠ J.owner s := fun e => hs.2 (e ▸ hs'')
      obtain ⟨h1, h2⟩ := hQ s' s (hJ _ _ htw) hne hs''.1 (hX _ hs''.1 (by omega))
      have hlt : lev (J.owner s) < lev y := by
        by_contra hc'; exact hs.2 ⟨h1, by omega⟩
      have hs2 := hs''.2
      exact ⟨hlev _ h1 x hx (by omega), hlev _ hs''.1 y hy (by omega)⟩
  · by_cases hc : lev X ≤ lev y
    · refine ⟨Q.filter (fun a => lev x ≤ lev a), Finset.mem_filter.2 ⟨hx, le_rfl⟩,
        fun hm => by have := (Finset.mem_filter.1 hm).2; omega, ?_⟩
      intro s s' htw hs hs'
      rw [Finset.mem_filter] at hs hs'
      have hne : J.owner s ≠ J.owner s' := fun e => hs' (e ▸ hs)
      obtain ⟨h1, h2⟩ := hQ s s' htw hne hs.1 (hX _ hs.1 (by omega))
      have hlt : lev (J.owner s') < lev x := by
        by_contra hc'; exact hs' ⟨h1, by omega⟩
      have hs2 := hs.2
      exact ⟨hlev _ hs.1 x hx (by omega), hlev _ h1 y hy (by omega)⟩
    · refine ⟨Finset.univ.filter (fun a => ¬ (a ∈ Q ∧ lev a ≤ lev y)),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hm => by omega⟩,
        fun hm => (Finset.mem_filter.1 hm).2 ⟨hy, le_rfl⟩, ?_⟩
      intro s s' htw hs hs'
      rw [Finset.mem_filter] at hs hs'
      have hs'' : J.owner s' ∈ Q ∧ lev (J.owner s') ≤ lev y := by
        by_contra hc'; exact hs' ⟨Finset.mem_univ _, hc'⟩
      have hne : J.owner s' ≠ J.owner s := fun e => hs.2 (e ▸ hs'')
      obtain ⟨h1, h2⟩ := hQ s' s (hJ _ _ htw) hne hs''.1 (hX _ hs''.1 (by omega))
      have hlt : lev y < lev (J.owner s) := by
        by_contra hc'; exact hs.2 ⟨h1, by omega⟩
      have hs2 := hs''.2
      exact ⟨hlev _ h1 x hx (by omega), hlev _ hs''.1 y hy (by omega)⟩

/-! ### The single-lock bowtie -/

lemma rgNext_lt {n a : ℕ} (ha : a < n) : rgNext n a < n := by
  unfold rgNext; split_ifs <;> omega

lemma rgLev_lt {n pf a : ℕ} (ha : a < n) (hf : pf < n) : rgLev n pf a < n := by
  unfold rgLev; split_ifs <;> omega

lemma rgNext_prev {n a : ℕ} (ha : a < n) : rgNext n (rgPrev n a) = a :=
  rg_dir_back ha false

open Classical in
/-- The ring successor of a token (the token at the next position). -/
noncomputable def rgSucc (R : Finset (Fin k)) (n : ℕ) (pos : Fin k → ℕ) (z : Fin k) : Fin k :=
  if h : ∃ y ∈ R, pos y = rgNext n (pos z) then Classical.choose h else z

lemma rgSucc_spec {I' : Inst k m} {R : Finset (Fin k)} {n : ℕ} {pos : Fin k → ℕ}
    (hR : IsTokRing I' R n pos) {z : Fin k} (hz : z ∈ R) :
    rgSucc R n pos z ∈ R ∧ pos (rgSucc R n pos z) = rgNext n (pos z) := by
  classical
  have h : ∃ y ∈ R, pos y = rgNext n (pos z) := hR.surj _ (rgNext_lt (hR.lt z hz))
  unfold rgSucc
  split_ifs
  exact Classical.choose_spec h

/-- Two adjacent ring tokens form one of the ring's adjacencies `s(z, succ z)`. -/
lemma ring_pair_mem {I' : Inst k m} {R : Finset (Fin k)} {n : ℕ} {pos : Fin k → ℕ}
    (hR : IsTokRing I' R n pos) {z w : Fin k} (hz : z ∈ R) (hw : w ∈ R)
    (hadj : pos w = rgNext n (pos z) ∨ pos w = rgPrev n (pos z)) :
    s(z, w) ∈ R.image (fun z => s(z, rgSucc R n pos z)) := by
  classical
  rcases hadj with e | e
  · obtain ⟨h1, h2⟩ := rgSucc_spec hR hz
    have e' : rgSucc R n pos z = w := hR.inj _ h1 w hw (by rw [h2, e])
    exact Finset.mem_image.2 ⟨z, hz, by rw [e']⟩
  · obtain ⟨h1, h2⟩ := rgSucc_spec hR hw
    have e' : rgSucc R n pos w = z := hR.inj _ h1 z hz (by rw [h2, e, rgNext_prev (hR.lt z hz)])
    exact Finset.mem_image.2 ⟨w, hw, by rw [e', Sym2.eq_swap]⟩

section Bowtie

variable {I : Inst k m} {X : Fin k} {A B : Finset (Fin k)} {n₁ n₂ : ℕ} {pos₁ pos₂ : Fin k → ℕ}

lemma IsBowtie.notB (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) {z : Fin k} (hz : z ∈ insert X A) :
    z ∉ B := by
  rcases Finset.mem_insert.1 hz with e | e
  · subst e; exact hB.xB
  · exact Finset.disjoint_left.1 hB.disj e

/-- **Every lock of a bowtie lies on one of its two rings.** -/
lemma IsBowtie.lock (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) {s s' : Fin m}
    (htw : I.twin s = some s') (hne : I.owner s ≠ I.owner s') :
    (I.owner s ∈ insert X B ∧ I.owner s' ∈ insert X B ∧ I.owner s ∉ A ∧ I.owner s' ∉ A ∧
      (pos₁ (I.owner s') = rgNext n₁ (pos₁ (I.owner s)) ∨
        pos₁ (I.owner s') = rgPrev n₁ (pos₁ (I.owner s)))) ∨
    (I.owner s ∈ insert X A ∧ I.owner s' ∈ insert X A ∧ I.owner s ∉ B ∧ I.owner s' ∉ B ∧
      (pos₂ (I.owner s') = rgNext n₂ (pos₂ (I.owner s)) ∨
        pos₂ (I.owner s') = rgPrev n₂ (pos₂ (I.owner s)))) := by
  by_cases hA : I.owner s ∈ A ∨ I.owner s' ∈ A
  · right
    have h1 : I.owner s ∈ insert X A ∧ I.owner s' ∈ insert X A := by
      rcases hA with hA | hA
      · refine ⟨Finset.mem_insert_of_mem hA, ?_⟩
        by_cases h' : I.owner s' ∈ A
        · exact Finset.mem_insert_of_mem h'
        · rw [hB.cut.2 s s' htw hA h']; exact Finset.mem_insert_self _ _
      · refine ⟨?_, Finset.mem_insert_of_mem hA⟩
        by_cases h' : I.owner s ∈ A
        · exact Finset.mem_insert_of_mem h'
        · rw [hB.cut.2 s' s (hI _ _ htw) hA h']; exact Finset.mem_insert_self _ _
    have n1 := hB.notB h1.1
    have n2 := hB.notB h1.2
    obtain ⟨-, -, hp⟩ := hB.ring₂.adj s s' (inertInst_twin.2 ⟨htw, n1, n2⟩) hne
    exact ⟨h1.1, h1.2, n1, n2, hp⟩
  · left
    push Not at hA
    obtain ⟨h1, h2, hp⟩ := hB.ring₁.adj s s' (inertInst_twin.2 ⟨htw, hA.1, hA.2⟩) hne
    exact ⟨h1, h2, hA.1, hA.2, hp⟩

/-- Tokens outside a bowtie sit on free states only. -/
lemma IsBowtie.free_out (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) {s : Fin m}
    (hs : I.owner s ∉ insert X (A ∪ B)) : FreeSt I s := by
  intro s' htw
  by_contra hne
  rcases hB.lock hI htw (Ne.symm hne) with ⟨h1, -⟩ | ⟨h1, -⟩
  · apply hs
    rcases Finset.mem_insert.1 h1 with e | e
    · rw [e]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ e)
  · apply hs
    rcases Finset.mem_insert.1 h1 with e | e
    · rw [e]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ e)

/-- The adjacencies of a bowtie: the two rings. -/
noncomputable def btE (X : Fin k) (A B : Finset (Fin k)) (n₁ n₂ : ℕ) (pos₁ pos₂ : Fin k → ℕ) :
    Finset (Sym2 (Fin k)) :=
  (insert X B).image (fun z => s(z, rgSucc (insert X B) n₁ pos₁ z)) ∪
    (insert X A).image (fun z => s(z, rgSucc (insert X A) n₂ pos₂ z))

lemma IsBowtie.card_T (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) :
    (insert X (A ∪ B)).card = A.card + B.card + 1 := by
  rw [Finset.card_insert_of_notMem (fun h' => by
      rcases Finset.mem_union.1 h' with e | e
      · exact hB.cut.1 e
      · exact hB.xB e),
    Finset.card_union_of_disjoint hB.disj]

/-- **One hole**: a bowtie has one adjacency more than tokens. -/
lemma IsBowtie.card_btE (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) :
    (btE X A B n₁ n₂ pos₁ pos₂).card ≤ (insert X (A ∪ B)).card + 1 := by
  rw [hB.card_T]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := (Finset.card_image_le (s := insert X B)
    (f := fun z => s(z, rgSucc (insert X B) n₁ pos₁ z))).trans (Finset.card_insert_le X B)
  have h2 := (Finset.card_image_le (s := insert X A)
    (f := fun z => s(z, rgSucc (insert X A) n₂ pos₂ z))).trans (Finset.card_insert_le X A)
  omega

lemma IsBowtie.mem_btE (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) {s s' : Fin m}
    (htw : I.twin s = some s') (hne : I.owner s' ≠ I.owner s) :
    s(I.owner s, I.owner s') ∈ btE X A B n₁ n₂ pos₁ pos₂ := by
  rcases hB.lock hI htw (Ne.symm hne) with ⟨h1, h2, -, -, hp⟩ | ⟨h1, h2, -, -, hp⟩
  · exact Finset.mem_union_left _ (ring_pair_mem hB.ring₁ h1 h2 hp)
  · exact Finset.mem_union_right _ (ring_pair_mem hB.ring₂ h1 h2 hp)

/-- Neighbours on side `A` change the level along the ring `insert X A` (cut open at `X`) by `1`. -/
lemma IsBowtie.side_lev (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) {z w : Fin k}
    (hz : z ∈ A) (hwz : w ≠ z) (hwX : w ≠ X) (hadj : EarAdj I z w) :
    w ∈ A ∧ (rgLev n₂ (pos₂ X) (pos₂ w) = rgLev n₂ (pos₂ X) (pos₂ z) + 1 ∨
      rgLev n₂ (pos₂ X) (pos₂ z) = rgLev n₂ (pos₂ X) (pos₂ w) + 1) := by
  obtain ⟨s, s', htw, hos, hos'⟩ := hadj
  have hXA : X ∈ insert X A := Finset.mem_insert_self _ _
  rcases hB.lock hI htw (by rw [hos, hos']; exact Ne.symm hwz) with ⟨-, -, h3, -⟩ | ⟨h1, h2, -, -, hp⟩
  · exact absurd (hos ▸ hz) h3
  · rw [hos] at h1 hp; rw [hos'] at h2 hp
    have hwA : w ∈ A := by
      rcases Finset.mem_insert.1 h2 with e | e
      · exact absurd e hwX
      · exact e
    refine ⟨hwA, ?_⟩
    have hzX : z ≠ X := fun e => hB.cut.1 (e ▸ hz)
    exact rgLev_step (hB.ring₂.lt z h1) (hB.ring₂.lt w h2) (hB.ring₂.lt X hXA)
      (fun e => hzX (hB.ring₂.inj z h1 X hXA e)) (fun e => hwX (hB.ring₂.inj w h2 X hXA e)) hp

/-- The certificate potential of a bowtie: levels along each ring cut open at `X`. -/
def btRho (X : Fin k) (A : Finset (Fin k)) (n₁ n₂ : ℕ) (pos₁ pos₂ : Fin k → ℕ) (z : Fin k) : ℕ :=
  if z ∈ A then rgLev n₂ (pos₂ X) (pos₂ z) else rgLev n₁ (pos₁ X) (pos₁ z)

/-- **`X` is a feedback token of the bowtie**: the bowtie minus `X` is two paths. -/
lemma IsBowtie.cert (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) :
    ∀ z ∈ insert X (A ∪ B), z ∉ ({X} : Finset (Fin k)) → ∀ w₁ ∈ insert X (A ∪ B),
      w₁ ∉ ({X} : Finset (Fin k)) → ∀ w₂ ∈ insert X (A ∪ B), w₂ ∉ ({X} : Finset (Fin k)) →
      w₁ ≠ z → w₂ ≠ z → EarAdj I z w₁ → EarAdj I z w₂ →
      btRho X A n₁ n₂ pos₁ pos₂ w₁ ≤ btRho X A n₁ n₂ pos₁ pos₂ z →
      btRho X A n₁ n₂ pos₁ pos₂ w₂ ≤ btRho X A n₁ n₂ pos₁ pos₂ z → w₁ = w₂ := by
  intro z hz hzX w₁ _ hw₁X w₂ _ hw₂X h1 h2 a1 a2 l1 l2
  rw [Finset.mem_singleton] at hzX hw₁X hw₂X
  have hzAB : z ∈ A ∪ B := by
    rcases Finset.mem_insert.1 hz with e | e
    · exact absurd e hzX
    · exact e
  have hXA : X ∈ insert X A := Finset.mem_insert_self _ _
  have hXB : X ∈ insert X B := Finset.mem_insert_self _ _
  by_cases hzA : z ∈ A
  · obtain ⟨b1, e1⟩ := hB.side_lev hI hzA h1 hw₁X a1
    obtain ⟨b2, e2⟩ := hB.side_lev hI hzA h2 hw₂X a2
    simp only [btRho, hzA, b1, b2, ite_true] at l1 l2
    have hm1 : w₁ ∈ insert X A := Finset.mem_insert_of_mem b1
    have hm2 : w₂ ∈ insert X A := Finset.mem_insert_of_mem b2
    exact hB.ring₂.inj w₁ hm1 w₂ hm2 (rgLev_inj (hB.ring₂.lt w₁ hm1) (hB.ring₂.lt w₂ hm2)
      (hB.ring₂.lt X hXA) (by omega))
  · have hzB : z ∈ B := by
      rcases Finset.mem_union.1 hzAB with e | e
      · exact absurd e hzA
      · exact e
    have hBs := hB.symm hI
    obtain ⟨b1, e1⟩ := hBs.side_lev hI hzB h1 hw₁X a1
    obtain ⟨b2, e2⟩ := hBs.side_lev hI hzB h2 hw₂X a2
    have n1 : w₁ ∉ A := Finset.disjoint_right.1 hB.disj b1
    have n2 : w₂ ∉ A := Finset.disjoint_right.1 hB.disj b2
    simp only [btRho, hzA, n1, n2, ite_false] at l1 l2
    have hm1 : w₁ ∈ insert X B := Finset.mem_insert_of_mem b1
    have hm2 : w₂ ∈ insert X B := Finset.mem_insert_of_mem b2
    exact hB.ring₁.inj w₁ hm1 w₂ hm2 (rgLev_inj (hB.ring₁.lt w₁ hm1) (hB.ring₁.lt w₂ hm2)
      (hB.ring₁.lt X hXB) (by omega))

/-- **A frozen token on side `A`.**  With the locks of `f ∈ A` removed, the bowtie is the ring
`insert X B` with the two remaining pieces of `A` hanging at `X`: a cactus (`cactus_bound`; the
hanging locks are lock bridges by `bridge_att`, levels along `insert X A` cut open at `f`). -/
theorem IsBowtie.frozen_side (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) {f : Fin k}
    (hfA : f ∈ A) {c : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun (inertInst I {f}) c o L) (hw : WDelFree (inertInst I {f}) c o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (c t j) = j) :
    nMoves o L ≤ cactusBound k m := by
  classical
  have hfA' : f ∈ insert X A := Finset.mem_insert_of_mem hfA
  set Q := (insert X A).erase f with hQdef
  set lev : Fin k → ℕ := fun z => rgLev n₂ (pos₂ f) (pos₂ z) with hlevdef
  have hlev : ∀ a ∈ Q, ∀ b ∈ Q, lev a = lev b → a = b := by
    intro a ha b hb e
    have ha' := Finset.mem_of_mem_erase ha
    have hb' := Finset.mem_of_mem_erase hb
    exact hB.ring₂.inj a ha' b hb' (rgLev_inj (hB.ring₂.lt a ha') (hB.ring₂.lt b hb')
      (hB.ring₂.lt f hfA') e)
  have hside : ∀ s s', (inertInst I {f}).twin s = some s' → I.owner s ≠ I.owner s' →
      (I.owner s ∈ insert X B ∧ I.owner s' ∈ insert X B) ∨ (I.owner s ∈ Q ∧ I.owner s' ∈ Q ∧
        (lev (I.owner s') = lev (I.owner s) + 1 ∨ lev (I.owner s) = lev (I.owner s') + 1)) := by
    intro s s' htw hne
    obtain ⟨htw', hs, hs'⟩ := inertInst_twin.1 htw
    rw [Finset.mem_singleton] at hs hs'
    rcases hB.lock hI htw' hne with ⟨h1, h2, -⟩ | ⟨h1, h2, -, -, hp⟩
    · left; exact ⟨h1, h2⟩
    · right
      refine ⟨Finset.mem_erase.2 ⟨hs, h1⟩, Finset.mem_erase.2 ⟨hs', h2⟩, ?_⟩
      exact rgLev_step (hB.ring₂.lt _ h1) (hB.ring₂.lt _ h2) (hB.ring₂.lt f hfA')
        (fun e => hs (hB.ring₂.inj _ h1 f hfA' e)) (fun e => hs' (hB.ring₂.inj _ h2 f hfA' e)) hp
  refine cactus_bound (inertInst_symm hI {f}) h hw hown (ringCmp (insert X B)) ?_ ?_
  · intro s s' htw hcmp
    have hne : I.owner s ≠ I.owner s' := fun e => hcmp (by
      show ringCmp (insert X B) (I.owner s) = ringCmp (insert X B) (I.owner s'); rw [e])
    rcases hside s s' htw hne with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact absurd ((ringCmp_ring h2).2 h1) hcmp
    · refine bridge_att (inertInst_symm hI {f}) Q X lev hlev ?_ h1 h2 h3
      intro a a' hta hne' ha haX
      rcases hside a a' hta hne' with ⟨h1', -⟩ | ⟨-, h2', h3'⟩
      · exfalso
        have haA : I.owner a ∈ A := by
          rcases Finset.mem_insert.1 (Finset.mem_of_mem_erase ha) with e | e
          · exact absurd e haX
          · exact e
        rcases Finset.mem_insert.1 h1' with e | e
        · exact haX e
        · exact Finset.disjoint_left.1 hB.disj haA e
      · exact ⟨h2', h3'⟩
  · intro z
    by_cases hz : z ∈ insert X B
    · right
      have e : compOf (ringCmp (insert X B)) z = insert X B := by
        ext w
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ringCmp_ring hz
      rw [e]
      refine ⟨n₁, pos₁, hB.ring₁.mono (fun _ => rfl) (fun s s' htw _ => ?_)⟩
      obtain ⟨htw', h1, h2⟩ := inertInst_twin.1 htw
      rw [Finset.mem_compl, not_not] at h1 h2
      obtain ⟨htw'', -, -⟩ := inertInst_twin.1 htw'
      exact inertInst_twin.2 ⟨htw'', (hB.symm hI).notB h1, (hB.symm hI).notB h2⟩
    · left
      intro s s' _ hs hs'
      simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
      rw [ringCmp_single hz hs, ringCmp_single hz hs']

/-- **The shared token frozen.**  With the locks of `X` removed, the bowtie is two paths: a forest
(`forest_bound`, levels along the two rings cut open at `X`). -/
theorem IsBowtie.frozen_X (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂)
    {c : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun (inertInst I {X}) c o L) (hw : WDelFree (inertInst I {X}) c o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (c t j) = j) :
    nMoves o L ≤ m + k * k * (2 * (m * m) + 4 * m + 2) := by
  classical
  have hXA : X ∈ insert X A := Finset.mem_insert_self _ _
  have hXB : X ∈ insert X B := Finset.mem_insert_self _ _
  set lev : Fin k → ℕ := fun z => if z ∈ A then rgLev n₂ (pos₂ X) (pos₂ z)
    else rgLev n₁ (pos₁ X) (pos₁ z) + n₂ with hlevdef
  have hlevA : ∀ z ∈ insert X A, rgLev n₂ (pos₂ X) (pos₂ z) < n₂ := fun z hz =>
    rgLev_lt (hB.ring₂.lt z hz) (hB.ring₂.lt X hXA)
  have hlev : ∀ a ∈ A ∪ B, ∀ b ∈ A ∪ B, lev a = lev b → a = b := by
    intro a ha b hb e
    have hB' : ∀ z ∈ A ∪ B, z ∉ A → z ∈ insert X B := fun z hz hzA => by
      rcases Finset.mem_union.1 hz with e | e
      · exact absurd e hzA
      · exact Finset.mem_insert_of_mem e
    by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> simp only [hlevdef, haA, hbA, ite_true,
      ite_false] at e
    · have ha' : a ∈ insert X A := Finset.mem_insert_of_mem haA
      have hb' : b ∈ insert X A := Finset.mem_insert_of_mem hbA
      exact hB.ring₂.inj a ha' b hb' (rgLev_inj (hB.ring₂.lt a ha') (hB.ring₂.lt b hb')
        (hB.ring₂.lt X hXA) e)
    · have := hlevA a (Finset.mem_insert_of_mem haA); omega
    · have := hlevA b (Finset.mem_insert_of_mem hbA); omega
    · have ha' := hB' a ha haA
      have hb' := hB' b hb hbA
      exact hB.ring₁.inj a ha' b hb' (rgLev_inj (hB.ring₁.lt a ha') (hB.ring₁.lt b hb')
        (hB.ring₁.lt X hXB) (by omega))
  have hS' : ∀ s s', (inertInst I {X}).twin s = some s' → I.owner s ≠ I.owner s' →
      I.owner s ∈ A ∪ B ∧ I.owner s' ∈ A ∪ B ∧ (lev (I.owner s') = lev (I.owner s) + 1 ∨
        lev (I.owner s) = lev (I.owner s') + 1) := by
    intro s s' htw hne
    obtain ⟨htw', hs, hs'⟩ := inertInst_twin.1 htw
    rw [Finset.mem_singleton] at hs hs'
    rcases hB.lock hI htw' hne with ⟨h1, h2, n1, n2, hp⟩ | ⟨h1, h2, -, -, hp⟩
    · have b1 : I.owner s ∈ B := by
        rcases Finset.mem_insert.1 h1 with e | e
        · exact absurd e hs
        · exact e
      have b2 : I.owner s' ∈ B := by
        rcases Finset.mem_insert.1 h2 with e | e
        · exact absurd e hs'
        · exact e
      refine ⟨Finset.mem_union_right _ b1, Finset.mem_union_right _ b2, ?_⟩
      have := rgLev_step (hB.ring₁.lt _ h1) (hB.ring₁.lt _ h2) (hB.ring₁.lt X hXB)
        (fun e => hs (hB.ring₁.inj _ h1 X hXB e)) (fun e => hs' (hB.ring₁.inj _ h2 X hXB e)) hp
      simp only [hlevdef, n1, n2, ite_false]
      omega
    · have a1 : I.owner s ∈ A := by
        rcases Finset.mem_insert.1 h1 with e | e
        · exact absurd e hs
        · exact e
      have a2 : I.owner s' ∈ A := by
        rcases Finset.mem_insert.1 h2 with e | e
        · exact absurd e hs'
        · exact e
      refine ⟨Finset.mem_union_left _ a1, Finset.mem_union_left _ a2, ?_⟩
      have := rgLev_step (hB.ring₂.lt _ h1) (hB.ring₂.lt _ h2) (hB.ring₂.lt X hXA)
        (fun e => hs (hB.ring₂.inj _ h1 X hXA e)) (fun e => hs' (hB.ring₂.inj _ h2 X hXA e)) hp
      simp only [hlevdef, a1, a2, ite_true]
      exact this
  exact forest_bound (inertInst_symm hI {X}) h hw hown (forest_of_levels (A ∪ B) lev hlev hS')

end Bowtie

/-! ### Quiet intervals and the single-lock bowtie theorem -/

lemma noPair_of_free {I : Inst k m} {c : Conf k m} {z : Fin k} (hown : I.owner (c z) = z)
    (hf : FreeSt I (c z)) : ¬ InPair I c z := by
  rintro ⟨w, hwz, h1, -⟩
  obtain ⟨-, s', htw, ho⟩ := mem_bstates.1 h1
  exact hwz (by rw [← ho, hf s' htw, hown])

/-- **Unfrozen quiet intervals stay unfrozen.**  If the tokens outside `T` sit on free states only,
and at the start of a quiet interval no `T`-token is on a free state or in a wall, then throughout
the interval no `T`-token is free, there is no wall, and the outside tokens stand still. -/
lemma unfrozen_prop {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {T : Finset (Fin k)} (hout : ∀ t, t ≤ L → ∀ z, z ∉ T → FreeSt I (conf t z)) {p q : ℕ}
    (hqL : q ≤ L) (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t)
    (hfz : ∀ f ∈ T, ¬ FreeSt I (conf p f) ∧ ¬ InPair I (conf p) f) :
    ∀ t, p ≤ t → t ≤ q → (∀ z ∈ T, ¬ FreeSt I (conf t z)) ∧
      (∀ z, ¬ InPair I (conf t) z) ∧ (∀ z, z ∉ T → conf t z = conf p z) := by
  have hprop : ∀ i, p + i ≤ q → (∀ z ∈ T, ¬ FreeSt I (conf (p + i) z)) ∧
      (∀ z, ¬ InPair I (conf (p + i)) z) ∧ (∀ z, z ∉ T → conf (p + i) z = conf p z) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun z hz => (hfz z hz).1, fun z => ?_, fun z _ => rfl⟩
      by_cases hz : z ∈ T
      · exact (hfz z hz).2
      · exact noPair_of_free (hown p (by omega) z) (hout p (by omega) z hz)
    | succ i ih =>
      intro hi
      obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
      have ht : p + i < L := by omega
      rw [show p + (i + 1) = p + i + 1 by omega]
      cases hot : o (p + i) with
      | none =>
        have hs := h (p + i) ht
        rw [hot] at hs
        rw [show conf (p + i + 1) = conf (p + i) from hs]
        exact ⟨ih1, ih2, ih3⟩
      | some js =>
        obtain ⟨j, s⟩ := js
        obtain ⟨hq1, hq2, -, hq4⟩ := hq (p + i) (by omega) (by omega) j s hot
        have hjT : j ∈ T := by
          by_contra hj
          exact hq1 (hout (p + i) (by omega) j hj)
        have hother : ∀ x, x ≠ j → conf (p + i + 1) x = conf (p + i) x := by
          intro x hx
          refine conf_succ_other h ht (fun s' e => hx ?_)
          rw [hot] at e
          exact (Prod.ext_iff.1 (Option.some_inj.1 e)).1.symm
        refine ⟨fun z hz => ?_, fun z => ?_, fun z hz => ?_⟩
        · by_cases hzj : z = j
          · subst hzj; rw [conf_succ_mover h ht hot]; exact hq2
          · rw [hother z hzj]; exact ih1 z hz
        · by_cases hzj : z = j
          · subst hzj; exact hq4
          · rintro ⟨w, hwz, h1, h2⟩
            by_cases hwj : w = j
            · subst hwj; exact hq4 ⟨z, Ne.symm hwz, h2, h1⟩
            · rw [hother z hzj] at h1
              rw [hother w hwj] at h2
              exact ih2 z ⟨w, hwz, h1, h2⟩
        · have hzj : z ≠ j := fun e => hz (e ▸ hjT)
          rw [hother z hzj]; exact ih3 z hz
  intro t h1 h2
  have := hprop (t - p) (by omega)
  rwa [show p + (t - p) = t by omega] at this

/-- The bound of a quiet interval of a bowtie whose unfrozen quiet windows have `≤ Q` moves. -/
def bowQ (k m Q : ℕ) : ℕ := (m + k * k * (2 * (m * m) + 4 * m + 2)) + cactusBound k m + Q

/-- The bound of a quiet interval of a single-lock bowtie. -/
def sbowQ (k m : ℕ) : ℕ := bowQ k m ((k + 1) * k)

section BowtieQuiet

variable {I : Inst k m} {X : Fin k} {A B : Finset (Fin k)} {n₁ n₂ : ℕ} {pos₁ pos₂ : Fin k → ℕ}
  {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Frozen quiet windows of a bowtie (any locks).**  If at the start of a quiet interval some
bowtie token is on a free state or in a wall, it and its pointee stay put; with its locks made
inert the window is a run on two paths (`frozen_X`) or on a ring with hanging paths
(`frozen_side`).  No single-lock hypothesis. -/
theorem bow_frozen_window (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂)
    (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t) {f : Fin k} (hfT : f ∈ insert X (A ∪ B))
    (hf : FreeSt I (conf p f) ∨ InPair I (conf p) f) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤
      (m + k * k * (2 * (m * m) + 4 * m + 2)) + cactusBound k m := by
  classical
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
  have hrun := isRun_inert (isRun_window h (show p + (q - p) ≤ L by omega)) {f}
  have hown' : ∀ t, t ≤ q - p → ∀ j, I.owner (conf (p + t) j) = j :=
    fun t ht j => hown (p + t) (by omega) j
  have hb : nMoves (fun t => o (p + t)) (q - p) ≤
      (m + k * k * (2 * (m * m) + 4 * m + 2)) + cactusBound k m := by
    rcases Finset.mem_insert.1 hfT with e | e
    · subst e
      have := hB.frozen_X hI hrun hWI hown'
      omega
    · rcases Finset.mem_union.1 e with e | e
      · have := hB.frozen_side hI e hrun hWI hown'
        omega
      · have := (hB.symm hI).frozen_side hI e hrun hWI hown'
        omega
  rw [nMoves_window, show p + (q - p) = q by omega] at hb
  exact hb

/-- **Bowtie reduction to unfrozen quiet windows (any locks).**  If every quiet interval that
starts with all bowtie tokens pointing and wall-free has at most `Q` moves, every
walk-deletion-free run on the bowtie has at most `E (bowQ k m Q + 1) + bowQ k m Q` moves (`E` the
event bound of `rg_events_card`).  So a polynomial bound for the *unfrozen quiet one-hole regime*
— every bowtie token points along an adjacency, no walls, exactly one unoccupied adjacency at the
level of adjacencies, parallel locks allowed — is all that is missing for bowties with parallel
locks. -/
theorem bow_bound (hI : I.SymmTwin) (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂)
    (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {Q : ℕ}
    (hQ : ∀ p q, p ≤ q → q ≤ L → (∀ t, p ≤ t → t < q → QuietAt I conf o t) →
      (∀ f ∈ insert X (A ∪ B), ¬ FreeSt I (conf p f) ∧ ¬ InPair I (conf p) f) →
      ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ Q) :
    nMoves o L ≤ (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) * (bowQ k m Q + 1) +
      bowQ k m Q := by
  classical
  have hev := rg_events_card hI h (hw.delFree h)
  have hquiet : ∀ p q, p ≤ q → q ≤ L → (∀ t, p ≤ t → t < q → ¬ ¬ QuietAt I conf o t) →
      ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ bowQ k m Q := by
    intro p q hpq hqL hq'
    have hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t :=
      fun t h1 h2 => Classical.not_not.1 (hq' t h1 h2)
    unfold bowQ
    by_cases hfz : ∃ f ∈ insert X (A ∪ B), FreeSt I (conf p f) ∨ InPair I (conf p) f
    · obtain ⟨f, hfT, hf⟩ := hfz
      have := bow_frozen_window hI hB h hw hown hpq hqL hq hfT hf
      omega
    · push Not at hfz
      have := hQ p q hpq hqL hq hfz
      omega
  have hsplit := rg_count_split (fun t => o t ≠ none) (fun t => ¬ QuietAt I conf o t)
    (bowQ k m Q) L hquiet (L - 0) 0 rfl (Nat.zero_le _)
  unfold nMoves
  rw [Finset.range_eq_Ico]
  rw [Finset.range_eq_Ico] at hev
  exact hsplit.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hev) _)

/-- **Unfrozen quiet windows of a single-lock bowtie.**  If every bowtie token points and none is
in a wall at the start of a quiet interval, this persists, the outside tokens (free states only)
stand still, and `hole_quiet_core` with the one-hole adjacency set `btE` and the feedback token
`X` (`IsBowtie.cert`) gives at most `(k + 1) k` moves. -/
theorem sbow_unfrozen (hI : I.SymmTwin) (hS : EarSingleLock I)
    (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ} (hqL : q ≤ L)
    (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t)
    (hfz : ∀ f ∈ insert X (A ∪ B), ¬ FreeSt I (conf p f) ∧ ¬ InPair I (conf p) f) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ (k + 1) * k := by
  classical
  set T := insert X (A ∪ B) with hT
  have hout : ∀ t, t ≤ L → ∀ z, z ∉ T → FreeSt I (conf t z) := fun t ht z hz =>
    hB.free_out hI (by rw [hown t ht z]; exact hz)
  have hat := unfrozen_prop h hown hout hqL hq hfz
  have hcore := hole_quiet_core hS (hw.delFree h) hown hqL T {X} (btE X A B n₁ n₂ pos₁ pos₂)
    (btRho X A n₁ n₂ pos₁ pos₂) (fun t h1 h2 => (hat t h1 h2).1)
    (fun t h1 h2 z _ => (hat t h1 h2).2.1 z) (fun t h1 h2 => (hat t h1 h2).2.2)
    (fun z _ s s' hos htw hne => by
      subst hos
      exact hB.mem_btE hI htw hne)
    (hB.cert hI)
  have hch : (btE X A B n₁ n₂ pos₁ pos₂).card.choose T.card ≤ T.card + 1 :=
    choose_le_succ hB.card_btE
  have hTk : T.card ≤ k := by
    have := Finset.card_le_univ T
    rwa [Fintype.card_fin] at this
  rw [Finset.card_singleton, pow_one] at hcore
  have h3 : (btE X A B n₁ n₂ pos₁ pos₂).card.choose T.card * k ≤ (k + 1) * k :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The single-lock bowtie (B4 at cyclomatic number 2, formal).**  If every adjacency carries a
single lock (`EarSingleLock`), every walk-deletion-free run on a bowtie — in particular every
cheapest run (`sbow_shortest`) — has at most `E (sbowQ k m + 1) + sbowQ k m` moves, `E` the event
bound of `rg_events_card` and `sbowQ k m = forest bound + cactusBound k m + (k + 1) k`:
polynomial, `O(k⁴m⁴ · k⁷m⁶)`.  (`bow_bound` with `sbow_unfrozen`.) -/
theorem sbow_bound (hI : I.SymmTwin) (hS : EarSingleLock I)
    (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) :
    nMoves o L ≤ (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) * (sbowQ k m + 1) +
      sbowQ k m :=
  bow_bound hI hB h hw hown (fun _ _ _ hqL hq hfz => sbow_unfrozen hI hS hB h hw hown hqL hq hfz)

/-- Cheapest runs on a single-lock bowtie obey the bound of `sbow_bound`. -/
theorem sbow_shortest (hI : I.SymmTwin) (hS : EarSingleLock I)
    (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) (h : IsShortest I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) :
    nMoves o L ≤ (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) * (sbowQ k m + 1) +
      sbowQ k m :=
  sbow_bound hI hS hB h.1 h.wDelFree hown

end BowtieQuiet

/-! ### Holes are walkers; stays are bounded -/

section Walker

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The next filler of a vacated adjacency is its other endpoint (single locks).**  If `z`
points at `a` at time `u` and moves at `u`, and the adjacency `{z, a}` stays unoccupied (neither
points at the other) during `(u, v]`, then the first token to occupy it again (at `v + 1`) is `a`,
not `z`.  So in a run with the return property every hole performs a walk without immediate
reversal: a hole that arrives at `{z, a}` because `z` left it moves on through `a` (`a` re-points
at `z`, and the hole jumps to `a`'s old adjacency).  With all tokens pointing this makes each hole
a deterministic walker (exit = previous entry); the only freedom is which hole moves next. -/
theorem hole_next_filler (hI : I.SymmTwin) (hS : EarSingleLock I) (h : IsRun I conf o L)
    (hret : RetProp I conf o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j)
    {z a : Fin k} {u v : ℕ} (huv : u ≤ v) (hvL : v + 1 ≤ L)
    (hu : EarPts I (conf u) z a) (hmv : ∃ s, o u = some (z, s))
    (hgap : ∀ t, u < t → t ≤ v → ¬ EarPts I (conf t) z a ∧ ¬ EarPts I (conf t) a z)
    (hocc : EarPts I (conf (v + 1)) z a ∨ EarPts I (conf (v + 1)) a z) :
    EarPts I (conf (v + 1)) a z := by
  rcases hocc with hza | haz
  · exfalso
    obtain ⟨s₁, h₁, e₁⟩ := hu
    obtain ⟨s₂, h₂, e₂⟩ := hza
    have hsame : conf (v + 1) z = conf u z :=
      hS _ _ _ _ h₂ h₁ (by rw [hown (v + 1) hvL z, hown u (by omega) z]) (by rw [e₁, e₂])
    obtain ⟨s₀, hot₀⟩ := hmv
    obtain ⟨t, ht1, ht2, i, s₃, hot, hiz, htw⟩ :=
      hret z u (v + 1) hvL hsame u le_rfl (by omega) s₀ hot₀
    have hi : i = a := by
      have e := hI _ _ htw
      rw [h₁, Option.some_inj] at e
      rw [← owner_mover h (by omega) hot, ← e, e₁]
    subst hi
    have hc := conf_succ_mover h (by omega) hot
    have hpt : EarPts I (conf (t + 1)) i z :=
      ⟨conf u z, by rw [hc]; exact htw, hown u (by omega) z⟩
    rcases Nat.lt_or_ge (t + 1) (v + 1) with hlt | hge
    · exact (hgap (t + 1) (by omega) (by omega)).2 hpt
    · have htv : t = v := by omega
      subst htv
      have hzv : conf t z = conf (t + 1) z :=
        (conf_succ_other h (by omega) (fun s' e => hiz (by
          rw [hot] at e; exact (Prod.ext_iff.1 (Option.some_inj.1 e)).1))).symm
      have hcan := h t (by omega)
      rw [hot] at hcan
      exact hcan.1.2.2 z (Ne.symm hiz) (by rw [hzv, hsame]; exact htw)
  · exact haz

/-- **Stays are bounded (parallel locks).**  If throughout `[t₁, t₂]` token `a` points at `b` and
`b` never points back (no wall), then `a` never re-enters a state in `[t₁, t₂]`: its moves there
are at most the number of its states twinned into `b` (one per parallel lock).  A return would need
`b` to enter the twin, i.e. to point back at `a`. -/
theorem stay_once (hI : I.SymmTwin) (h : IsRun I conf o L) (hret : RetProp I conf o L)
    {a b : Fin k} {t₁ t₂ : ℕ} (h2L : t₂ ≤ L)
    (hpt : ∀ t, t₁ ≤ t → t ≤ t₂ → EarPts I (conf t) a b)
    (hnb : ∀ t, t₁ ≤ t → t ≤ t₂ → ¬ EarPts I (conf t) b a) :
    ((Finset.Ico t₁ t₂).filter (fun t => ∃ s, o t = some (a, s))).card ≤ (bstates I a b).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun t => conf (t + 1) a)
  · intro t ht
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at ht
    obtain ⟨⟨h1, h2⟩, s, hot⟩ := ht
    obtain ⟨s', htw, ho⟩ := hpt (t + 1) (by omega) (by omega)
    refine Finset.mem_coe.2 (mem_bstates.2 ⟨?_, s', htw, ho⟩)
    show I.owner (conf (t + 1) a) = a
    rw [conf_succ_mover h (by omega) hot]
    exact owner_mover h (by omega) hot
  · intro u hu v hv huv
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hu hv
    by_contra hne
    -- a return of `a` between two of its moves
    have key : ∀ x y, t₁ ≤ x → x < y → y < t₂ → (∃ s, o x = some (a, s)) →
        (∃ s, o y = some (a, s)) → conf (x + 1) a = conf (y + 1) a → False := by
      intro x y hx hxy hy _ ⟨sy, hoty⟩ he
      obtain ⟨t, ht1, ht2, i, s₃, hot, hia, htw⟩ :=
        hret a (x + 1) (y + 1) (by omega) he.symm y (by omega) (by omega) sy hoty
      obtain ⟨s', htw', ho⟩ := hpt (x + 1) (by omega) (by omega)
      have hi : i = b := by
        have e := hI _ _ htw
        rw [htw', Option.some_inj] at e
        rw [← owner_mover h (by omega) hot, ← e, ho]
      subst hi
      have hc := conf_succ_mover h (by omega) hot
      have hown : I.owner (conf (x + 1) a) = a := by
        obtain ⟨sx, hotx⟩ := ‹∃ s, o x = some (a, s)›
        rw [conf_succ_mover h (by omega) hotx]
        exact owner_mover h (by omega) hotx
      exact hnb (t + 1) (by omega) (by omega) ⟨conf (x + 1) a, by rw [hc]; exact htw, hown⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key u v hu.1.1 hlt hv.1.2 hu.2 hv.2 huv
    · exact key v u hv.1.1 hlt hu.1.2 hv.2 hu.2 huv.symm

end Walker

/-! ### Generic assembly: frozen windows, unfrozen windows, events -/

section Assembly

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Frozen quiet windows.**  If at the start of a quiet interval the token `f` is on a free state
or in a wall, the interval is a walk-deletion-free run of `inertInst I {f}`; so any bound `P` for
such runs bounds its moves. -/
theorem frozen_window (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t) {f : Fin k}
    (hf : FreeSt I (conf p f) ∨ InPair I (conf p) f) {P : ℕ}
    (hP : ∀ (c : ℕ → Conf k m) (o' : ℕ → Option (Fin k × Fin m)) (L' : ℕ),
      IsRun (inertInst I {f}) c o' L' → WDelFree (inertInst I {f}) c o' L' →
      (∀ t, t ≤ L' → ∀ j, I.owner (c t j) = j) → nMoves o' L' ≤ P) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ P := by
  classical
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
  have hrun := isRun_inert (isRun_window h (show p + (q - p) ≤ L by omega)) {f}
  have hb := hP _ _ _ hrun hWI (fun t ht j => hown (p + t) (by omega) j)
  rw [nMoves_window, show p + (q - p) = q by omega] at hb
  exact hb

/-- **Assembly.**  If every quiet interval starting with a frozen `T`-token has `≤ Pf` moves and
every quiet interval starting with all `T`-tokens unfrozen has `≤ Q` moves, then the run has at
most `E (Pf + Q + 1) + (Pf + Q)` moves (`E` the event bound of `rg_events_card`). -/
theorem quiet_assembly (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    {T : Finset (Fin k)} {Pf Q : ℕ}
    (hfro : ∀ p q, p ≤ q → q ≤ L → (∀ t, p ≤ t → t < q → QuietAt I conf o t) → ∀ f ∈ T,
      (FreeSt I (conf p f) ∨ InPair I (conf p) f) →
      ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ Pf)
    (hQ : ∀ p q, p ≤ q → q ≤ L → (∀ t, p ≤ t → t < q → QuietAt I conf o t) →
      (∀ f ∈ T, ¬ FreeSt I (conf p f) ∧ ¬ InPair I (conf p) f) →
      ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ Q) :
    nMoves o L ≤ (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) * (Pf + Q + 1) +
      (Pf + Q) := by
  classical
  have hev := rg_events_card hI h (hw.delFree h)
  have hquiet : ∀ p q, p ≤ q → q ≤ L → (∀ t, p ≤ t → t < q → ¬ ¬ QuietAt I conf o t) →
      ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ Pf + Q := by
    intro p q hpq hqL hq'
    have hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t :=
      fun t h1 h2 => Classical.not_not.1 (hq' t h1 h2)
    by_cases hfz : ∃ f ∈ T, FreeSt I (conf p f) ∨ InPair I (conf p) f
    · obtain ⟨f, hfT, hf⟩ := hfz
      have := hfro p q hpq hqL hq f hfT hf
      omega
    · push Not at hfz
      have := hQ p q hpq hqL hq hfz
      omega
  have hsplit := rg_count_split (fun t => o t ≠ none) (fun t => ¬ QuietAt I conf o t)
    (Pf + Q) L hquiet (L - 0) 0 rfl (Nat.zero_le _)
  unfold nMoves
  rw [Finset.range_eq_Ico]
  rw [Finset.range_eq_Ico] at hev
  exact hsplit.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hev) _)

end Assembly

/-! ### The theta graph -/

/-- Extended position on path `i` of a theta: `u` at `0`, the path at `1, …, len i`, `v` at
`len i + 1`. -/
def thEp (u v : Fin k) (len : Fin 3 → ℕ) (ps : Fin k → ℕ) (i : Fin 3) (z : Fin k) : ℕ :=
  if z = u then 0 else if z = v then len i + 1 else ps z

/-- The tokens of path `i` together with its two ends. -/
def thExt (u v : Fin k) (P : Fin 3 → Finset (Fin k)) (i : Fin 3) : Finset (Fin k) :=
  insert u (insert v (P i))

/-- **A theta**: two branch tokens `u ≠ v` joined by three internally disjoint paths `P i` (path
tokens at positions `1, …, len i`, at most one path empty), every lock between two different
tokens joins two consecutive tokens of one path (with `u`, `v` as its ends).  Tokens outside have
no locks with other tokens. -/
structure IsTheta (I : Inst k m) (u v : Fin k) (P : Fin 3 → Finset (Fin k)) (len : Fin 3 → ℕ)
    (ps : Fin k → ℕ) : Prop where
  ne : u ≠ v
  nu : ∀ i, u ∉ P i
  nv : ∀ i, v ∉ P i
  disj : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  range : ∀ i, ∀ z ∈ P i, 1 ≤ ps z ∧ ps z ≤ len i
  inj : ∀ i, ∀ a ∈ P i, ∀ b ∈ P i, ps a = ps b → a = b
  surj : ∀ i p, 1 ≤ p → p ≤ len i → ∃ z ∈ P i, ps z = p
  two : ∀ i j, i ≠ j → 1 ≤ len i + len j
  lock : ∀ s s', I.twin s = some s' → I.owner s ≠ I.owner s' → ∃ i,
    I.owner s ∈ thExt u v P i ∧ I.owner s' ∈ thExt u v P i ∧
    (thEp u v len ps i (I.owner s') = thEp u v len ps i (I.owner s) + 1 ∨
      thEp u v len ps i (I.owner s) = thEp u v len ps i (I.owner s') + 1)

section Theta

variable {I : Inst k m} {u v : Fin k} {P : Fin 3 → Finset (Fin k)} {len : Fin 3 → ℕ}
  {ps : Fin k → ℕ}

lemma thEp_u (i : Fin 3) : thEp u v len ps i u = 0 := by simp [thEp]

lemma IsTheta.ep_v (hT : IsTheta I u v P len ps) (i : Fin 3) :
    thEp u v len ps i v = len i + 1 := by
  simp [thEp, Ne.symm hT.ne]

lemma IsTheta.ep_P (hT : IsTheta I u v P len ps) {i : Fin 3} {z : Fin k} (hz : z ∈ P i) :
    thEp u v len ps i z = ps z := by
  have h1 : z ≠ u := fun e => hT.nu i (e ▸ hz)
  have h2 : z ≠ v := fun e => hT.nv i (e ▸ hz)
  simp [thEp, h1, h2]

lemma IsTheta.ep_le (hT : IsTheta I u v P len ps) {i : Fin 3} {z : Fin k}
    (hz : z ∈ thExt u v P i) : thEp u v len ps i z ≤ len i + 1 := by
  rcases Finset.mem_insert.1 hz with e | hz
  · subst e; rw [thEp_u]; omega
  rcases Finset.mem_insert.1 hz with e | hz
  · subst e; rw [hT.ep_v]
  · rw [hT.ep_P hz]; have := hT.range i z hz; omega

lemma IsTheta.ep_inj (hT : IsTheta I u v P len ps) {i : Fin 3} {a b : Fin k}
    (ha : a ∈ thExt u v P i) (hb : b ∈ thExt u v P i)
    (e : thEp u v len ps i a = thEp u v len ps i b) : a = b := by
  have key : ∀ z ∈ thExt u v P i, (z = u ∧ thEp u v len ps i z = 0) ∨
      (z = v ∧ thEp u v len ps i z = len i + 1) ∨
      (z ∈ P i ∧ thEp u v len ps i z = ps z ∧ 1 ≤ ps z ∧ ps z ≤ len i) := by
    intro z hz
    rcases Finset.mem_insert.1 hz with e | hz
    · subst e; left; exact ⟨rfl, thEp_u i⟩
    rcases Finset.mem_insert.1 hz with e | hz
    · subst e; right; left; exact ⟨rfl, hT.ep_v i⟩
    · right; right; exact ⟨hz, hT.ep_P hz, hT.range i z hz⟩
  rcases key a ha with ⟨ea, xa⟩ | ⟨ea, xa⟩ | ⟨ma, xa, ra, ra'⟩ <;>
    rcases key b hb with ⟨eb, xb⟩ | ⟨eb, xb⟩ | ⟨mb, xb, rb, rb'⟩ <;>
    first
    | (exfalso; omega)
    | (rw [ea, eb])
    | exact hT.inj i a ma b mb (by omega)

/-- A lock from a path token stays on its path. -/
lemma IsTheta.lock_path (hT : IsTheta I u v P len ps) {s s' : Fin m}
    (htw : I.twin s = some s') (hne : I.owner s ≠ I.owner s') {i : Fin 3}
    (hz : I.owner s ∈ P i) : I.owner s' ∈ thExt u v P i ∧
      (thEp u v len ps i (I.owner s') = thEp u v len ps i (I.owner s) + 1 ∨
        thEp u v len ps i (I.owner s) = thEp u v len ps i (I.owner s') + 1) := by
  obtain ⟨j, h1, h2, h3⟩ := hT.lock s s' htw hne
  have hj : j = i := by
    by_contra hji
    have hzj : I.owner s ∈ P j := by
      rcases Finset.mem_insert.1 h1 with e | h1
      · exact absurd (e ▸ hz) (hT.nu i)
      rcases Finset.mem_insert.1 h1 with e | h1
      · exact absurd (e ▸ hz) (hT.nv i)
      · exact h1
    exact Finset.disjoint_left.1 (hT.disj j i hji) hzj hz
  subst hj
  exact ⟨h2, h3⟩

/-- The theta's tokens. -/
def thT (u v : Fin k) (P : Fin 3 → Finset (Fin k)) : Finset (Fin k) :=
  insert u (insert v (P 0 ∪ P 1 ∪ P 2))

lemma mem_thT_of_ext {i : Fin 3} {z : Fin k} (hz : z ∈ thExt u v P i) : z ∈ thT u v P := by
  unfold thExt at hz; unfold thT
  rcases Finset.mem_insert.1 hz with e | hz
  · rw [e]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hz with e | hz
  · rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases h3 i with e | e | e <;> subst e <;> simp [hz]

lemma mem_P_of_thT {z : Fin k} (hz : z ∈ thT u v P)
    (hzu : z ≠ u) (hzv : z ≠ v) : ∃ i, z ∈ P i := by
  unfold thT at hz
  rcases Finset.mem_insert.1 hz with e | hz
  · exact absurd e hzu
  rcases Finset.mem_insert.1 hz with e | hz
  · exact absurd e hzv
  rcases Finset.mem_union.1 hz with hz | hz
  · rcases Finset.mem_union.1 hz with hz | hz
    · exact ⟨0, hz⟩
    · exact ⟨1, hz⟩
  · exact ⟨2, hz⟩

lemma IsTheta.card_T (hT : IsTheta I u v P len ps) :
    (thT u v P).card = (P 0).card + (P 1).card + (P 2).card + 2 := by
  unfold thT
  have hu : u ∉ insert v (P 0 ∪ P 1 ∪ P 2) := by
    intro h'
    rcases Finset.mem_insert.1 h' with e | h'
    · exact hT.ne e
    · simp only [Finset.mem_union] at h'
      rcases h' with (h' | h') | h'
      · exact hT.nu 0 h'
      · exact hT.nu 1 h'
      · exact hT.nu 2 h'
  have hv : v ∉ P 0 ∪ P 1 ∪ P 2 := by
    simp only [Finset.mem_union]
    rintro ((h' | h') | h')
    · exact hT.nv 0 h'
    · exact hT.nv 1 h'
    · exact hT.nv 2 h'
  rw [Finset.card_insert_of_notMem hu, Finset.card_insert_of_notMem hv,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
      ⟨hT.disj 0 2 (by decide), hT.disj 1 2 (by decide)⟩),
    Finset.card_union_of_disjoint (hT.disj 0 1 (by decide))]

/-- Tokens outside a theta sit on free states only. -/
lemma IsTheta.free_out (hT : IsTheta I u v P len ps) {s : Fin m}
    (hs : I.owner s ∉ thT u v P) : FreeSt I s := by
  intro s' htw
  by_contra hne
  obtain ⟨i, h1, -⟩ := hT.lock s s' htw (Ne.symm hne)
  exact hs (mem_thT_of_ext h1)

open Classical in
/-- The next token along path `i` (by extended position). -/
noncomputable def thNx (u v : Fin k) (P : Fin 3 → Finset (Fin k)) (len : Fin 3 → ℕ)
    (ps : Fin k → ℕ) (i : Fin 3) (z : Fin k) : Fin k :=
  if h : ∃ y ∈ thExt u v P i, thEp u v len ps i y = thEp u v len ps i z + 1 then
    Classical.choose h else z

lemma IsTheta.nx_spec (hT : IsTheta I u v P len ps) {i : Fin 3} {z : Fin k}
    (hz : z ∈ thExt u v P i) (hzv : z ≠ v) :
    thNx u v P len ps i z ∈ thExt u v P i ∧
      thEp u v len ps i (thNx u v P len ps i z) = thEp u v len ps i z + 1 := by
  classical
  have h : ∃ y ∈ thExt u v P i, thEp u v len ps i y = thEp u v len ps i z + 1 := by
    have hle : thEp u v len ps i z ≤ len i := by
      rcases Finset.mem_insert.1 hz with e | hz'
      · subst e; rw [thEp_u]; omega
      rcases Finset.mem_insert.1 hz' with e | hz'
      · exact absurd e hzv
      · rw [hT.ep_P hz']; exact (hT.range i z hz').2
    rcases Nat.lt_or_ge (thEp u v len ps i z) (len i) with hlt | hge
    · obtain ⟨y, hy, e⟩ := hT.surj i (thEp u v len ps i z + 1) (by omega) (by omega)
      exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy), by rw [hT.ep_P hy, e]⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by rw [hT.ep_v]; omega⟩
  unfold thNx
  split_ifs
  exact Classical.choose_spec h

/-- The adjacencies of a theta: along each path. -/
noncomputable def thE (u v : Fin k) (P : Fin 3 → Finset (Fin k)) (len : Fin 3 → ℕ)
    (ps : Fin k → ℕ) : Finset (Sym2 (Fin k)) :=
  Finset.univ.biUnion (fun i => (insert u (P i)).image (fun z => s(z, thNx u v P len ps i z)))

lemma IsTheta.card_thE (hT : IsTheta I u v P len ps) :
    (thE u v P len ps).card ≤ (thT u v P).card + 1 := by
  rw [hT.card_T]
  refine Finset.card_biUnion_le.trans ?_
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ((insert u (P i)).image (fun z => s(z, thNx u v P len ps i z))).card ≤ (P i).card + 1 :=
    fun i _ => Finset.card_image_le.trans (Finset.card_insert_le _ _)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Fin.sum_univ_three]
  omega

lemma IsTheta.mem_thE (hT : IsTheta I u v P len ps) {s s' : Fin m}
    (htw : I.twin s = some s') (hne : I.owner s' ≠ I.owner s) :
    s(I.owner s, I.owner s') ∈ thE u v P len ps := by
  obtain ⟨i, h1, h2, h3⟩ := hT.lock s s' htw (Ne.symm hne)
  have hlo : ∀ x y, x ∈ thExt u v P i → y ∈ thExt u v P i →
      thEp u v len ps i y = thEp u v len ps i x + 1 → s(x, y) ∈ thE u v P len ps := by
    intro x y hx hy e
    have hxv : x ≠ v := by
      intro hv; subst hv
      have := hT.ep_le hy; rw [hT.ep_v] at e; omega
    have hx' : x ∈ insert u (P i) := by
      rcases Finset.mem_insert.1 hx with e' | hx
      · rw [e']; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hx with e' | hx
      · exact absurd e' hxv
      · exact Finset.mem_insert_of_mem hx
    obtain ⟨n1, n2⟩ := hT.nx_spec hx hxv
    have : thNx u v P len ps i x = y := hT.ep_inj n1 hy (by rw [n2, e])
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx', by rw [this]⟩⟩
  rcases h3 with e | e
  · exact hlo _ _ h1 h2 e
  · rw [Sym2.eq_swap]; exact hlo _ _ h2 h1 e

/-- **`{u, v}` is a feedback set of the theta**: without its branch tokens it is three paths
(potential: the path position). -/
lemma IsTheta.cert (hT : IsTheta I u v P len ps) :
    ∀ z ∈ thT u v P, z ∉ ({u, v} : Finset (Fin k)) → ∀ w₁ ∈ thT u v P,
      w₁ ∉ ({u, v} : Finset (Fin k)) → ∀ w₂ ∈ thT u v P, w₂ ∉ ({u, v} : Finset (Fin k)) →
      w₁ ≠ z → w₂ ≠ z → EarAdj I z w₁ → EarAdj I z w₂ → ps w₁ ≤ ps z → ps w₂ ≤ ps z →
      w₁ = w₂ := by
  intro z hz hzF w₁ _ hw₁F w₂ _ hw₂F h1 h2 a1 a2 l1 l2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzF hw₁F hw₂F
  obtain ⟨i, hzi⟩ := mem_P_of_thT hz hzF.1 hzF.2
  have side : ∀ w, w ≠ z → w ≠ u → w ≠ v → EarAdj I z w → w ∈ P i ∧ ps w + 1 = ps z ∨
      w ∈ P i ∧ ps w = ps z + 1 := by
    intro w hwz hwu hwv ⟨s, s', htw, hos, hos'⟩
    have hzi' : I.owner s ∈ P i := hos ▸ hzi
    obtain ⟨hm, he⟩ := hT.lock_path htw (by rw [hos, hos']; exact Ne.symm hwz) hzi'
    rw [hos'] at hm
    rw [hos, hos'] at he
    have hwi : w ∈ P i := by
      rcases Finset.mem_insert.1 hm with e | hm
      · exact absurd e hwu
      rcases Finset.mem_insert.1 hm with e | hm
      · exact absurd e hwv
      · exact hm
    rw [hT.ep_P hwi, hT.ep_P hzi] at he
    rcases he with e | e
    · right; exact ⟨hwi, e⟩
    · left; exact ⟨hwi, e.symm⟩
  rcases side w₁ h1 hw₁F.1 hw₁F.2 a1 with ⟨b1, e1⟩ | ⟨b1, e1⟩ <;>
    rcases side w₂ h2 hw₂F.1 hw₂F.2 a2 with ⟨b2, e2⟩ | ⟨b2, e2⟩
  · exact hT.inj i w₁ b1 w₂ b2 (by omega)
  all_goals omega

/-- The ring formed by paths `j` and `k` of a theta (`u`, path `j`, `v`, path `k` backwards). -/
noncomputable def thRp (u v : Fin k) (P : Fin 3 → Finset (Fin k)) (len : Fin 3 → ℕ)
    (ps : Fin k → ℕ) (j k' : Fin 3) (z : Fin k) : ℕ :=
  open Classical in
  if z ∈ thExt u v P j then thEp u v len ps j z else len j + len k' + 2 - ps z

lemma fin3_cases : ∀ i l : Fin 3, l = i ∨ l = i + 1 ∨ l = i + 2 := by decide

lemma fin3_ne : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide

/-- **Two paths of a theta form a ring** (with the third path's locks removed), provided the third
path is not empty. -/
lemma IsTheta.ring (hT : IsTheta I u v P len ps) (i : Fin 3) (hi : 1 ≤ len i) :
    IsTokRing (inertInst I (P i)) (insert u (insert v (P (i + 1) ∪ P (i + 2))))
      (len (i + 1) + len (i + 2) + 2) (thRp u v P len ps (i + 1) (i + 2)) := by
  classical
  obtain ⟨nij, nik, njk⟩ := fin3_ne i
  set j := i + 1 with hj
  set k' := i + 2 with hk
  set n := len j + len k' + 2 with hn
  have hext : ∀ z, z ∈ insert u (insert v (P j ∪ P k')) ↔ z ∈ thExt u v P j ∨ z ∈ P k' := by
    intro z; simp only [thExt, Finset.mem_insert, Finset.mem_union]; tauto
  have rpj : ∀ z ∈ thExt u v P j, thRp u v P len ps j k' z = thEp u v len ps j z := by
    intro z hz; simp [thRp, hz]
  have nPk : ∀ z ∈ P k', z ∉ thExt u v P j := by
    intro z hz hz'
    rcases Finset.mem_insert.1 hz' with e | hz'
    · exact hT.nu k' (e ▸ hz)
    rcases Finset.mem_insert.1 hz' with e | hz'
    · exact hT.nv k' (e ▸ hz)
    · exact Finset.disjoint_left.1 (hT.disj j k' njk) hz' hz
  have rpk : ∀ z ∈ P k', thRp u v P len ps j k' z = n - ps z := by
    intro z hz; simp [thRp, nPk z hz, hn]
  have two := hT.two j k' njk
  -- the ring position on path `k'` in terms of its extended position
  have rpk' : ∀ z ∈ thExt u v P k', z ≠ u →
      thRp u v P len ps j k' z = n - thEp u v len ps k' z := by
    intro z hz hzu
    rcases Finset.mem_insert.1 hz with e | hz
    · exact absurd e hzu
    rcases Finset.mem_insert.1 hz with e | hz
    · subst e
      rw [rpj _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hT.ep_v, hT.ep_v]
      omega
    · rw [rpk z hz, hT.ep_P hz]
  have rpu : thRp u v P len ps j k' u = 0 := by
    rw [rpj _ (Finset.mem_insert_self _ _), thEp_u]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases (hext z).1 hz with hz | hz
    · rw [rpj z hz]; have := hT.ep_le hz; omega
    · rw [rpk z hz]; have := hT.range k' z hz; omega
  · intro a ha b hb e
    rcases (hext a).1 ha with ha | ha <;> rcases (hext b).1 hb with hb | hb
    · rw [rpj a ha, rpj b hb] at e; exact hT.ep_inj ha hb e
    · rw [rpj a ha, rpk b hb] at e
      have := hT.ep_le ha; have := hT.range k' b hb; omega
    · rw [rpk a ha, rpj b hb] at e
      have := hT.ep_le hb; have := hT.range k' a ha; omega
    · rw [rpk a ha, rpk b hb] at e
      have := hT.range k' a ha; have := hT.range k' b hb
      exact hT.inj k' a ha b hb (by omega)
  · intro p hp
    rcases Nat.lt_or_ge p (len j + 2) with hp1 | hp1
    · rcases Nat.eq_zero_or_pos p with e | hp0
      · exact ⟨u, Finset.mem_insert_self _ _, by rw [rpu, e]⟩
      · rcases Nat.lt_or_ge p (len j + 1) with hp2 | hp2
        · obtain ⟨z, hz, e⟩ := hT.surj j p (by omega) (by omega)
          have hz' : z ∈ thExt u v P j := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
          exact ⟨z, (hext z).2 (Or.inl hz'), by rw [rpj z hz', hT.ep_P hz, e]⟩
        · have hv' : v ∈ thExt u v P j := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          exact ⟨v, (hext v).2 (Or.inl hv'), by rw [rpj v hv', hT.ep_v]; omega⟩
    · obtain ⟨z, hz, e⟩ := hT.surj k' (n - p) (by omega) (by omega)
      exact ⟨z, (hext z).2 (Or.inr hz), by rw [rpk z hz, e]; omega⟩
  · intro s s' htw hne
    simp only [show (inertInst I (P i)).owner = I.owner from rfl] at hne ⊢
    obtain ⟨htw', hs, hs'⟩ := inertInst_twin.1 htw
    obtain ⟨l, h1, h2, h3⟩ := hT.lock s s' htw' hne
    have hRl : ∀ z, z ∈ thExt u v P l → l ≠ i → z ∈ insert u (insert v (P j ∪ P k')) := by
      intro z hz hli
      rcases fin3_cases i l with e | e | e
      · exact absurd e hli
      · subst e; exact (hext z).2 (Or.inl hz)
      · subst e
        rcases Finset.mem_insert.1 hz with e | hz
        · rw [e]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.1 hz with e | hz
        · rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact (hext z).2 (Or.inr hz)
    have hli : l ≠ i := by
      intro e; subst e
      have hu' : ∀ z ∈ thExt u v P l, z ∉ P l → z = u ∨ z = v := by
        intro z hz hzP
        rcases Finset.mem_insert.1 hz with e | hz
        · left; exact e
        rcases Finset.mem_insert.1 hz with e | hz
        · right; exact e
        · exact absurd hz hzP
      rcases hu' _ h1 hs with e1 | e1 <;> rcases hu' _ h2 hs' with e2 | e2
      · exact hne (e1.trans e2.symm)
      · rw [e1, e2, thEp_u, hT.ep_v] at h3; omega
      · rw [e1, e2, thEp_u, hT.ep_v] at h3; omega
      · exact hne (e1.trans e2.symm)
    refine ⟨hRl _ h1 hli, hRl _ h2 hli, ?_⟩
    rcases fin3_cases i l with e | e | e
    · exact absurd e hli
    · -- path `j`: positions agree with the extended positions
      have e' : l = j := e
      subst e'
      rw [rpj _ h1, rpj _ h2]
      have := hT.ep_le h1; have := hT.ep_le h2
      unfold rgNext rgPrev
      rcases h3 with h3 | h3
      · left; split_ifs <;> omega
      · right; split_ifs <;> omega
    · -- path `k'`: positions are reversed
      have e' : l = k' := e
      subst e'
      have := hT.ep_le h1; have := hT.ep_le h2
      by_cases hx : I.owner s = u
      · have hy : I.owner s' ≠ u := fun e => hne (hx.trans e.symm)
        rw [hx, rpu, rpk' _ h2 hy]
        rw [hx, thEp_u] at h3
        right; unfold rgPrev; simp only [ite_true]; omega
      · by_cases hy : I.owner s' = u
        · rw [hy, rpu, rpk' _ h1 hx]
          rw [hy, thEp_u] at h3
          left; unfold rgNext; split_ifs <;> omega
        · rw [rpk' _ h1 hx, rpk' _ h2 hy]
          have hx0 : thEp u v len ps k' (I.owner s) ≠ 0 := by
            intro e0
            have := hT.ep_inj h1 (Finset.mem_insert_self _ _) (by rw [e0, thEp_u])
            exact hx this
          have hy0 : thEp u v len ps k' (I.owner s') ≠ 0 := by
            intro e0
            have := hT.ep_inj h2 (Finset.mem_insert_self _ _) (by rw [e0, thEp_u])
            exact hy this
          unfold rgNext rgPrev
          rcases h3 with h3 | h3
          · right; split_ifs <;> omega
          · left; split_ifs <;> omega

/-- **A branch token frozen**: the rest of the theta is a spider (three paths hanging at the other
branch token), a forest; every lock is a bridge by `bridge_att`. -/
theorem IsTheta.frozen_end (hI : I.SymmTwin) (hT : IsTheta I u v P len ps) {f X : Fin k}
    (hfX : (f = u ∧ X = v) ∨ (f = v ∧ X = u)) {c : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun (inertInst I {f}) c o L) (hw : WDelFree (inertInst I {f}) c o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (c t j) = j) :
    nMoves o L ≤ m + k * k * (2 * (m * m) + 4 * m + 2) := by
  classical
  have huv : ∀ z, z ≠ f → z ≠ X → z ≠ u ∧ z ≠ v := by
    intro z h1 h2
    rcases hfX with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
    · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
  refine forest_bound (inertInst_symm hI {f}) h hw hown ?_
  intro z w hzw ⟨s, hs⟩
  obtain ⟨hos, s', htw, hos'⟩ := mem_bstates.1 hs
  change I.owner s = z at hos
  change I.owner s' = w at hos'
  obtain ⟨htw', hf1, hf2⟩ := inertInst_twin.1 htw
  rw [Finset.mem_singleton] at hf1 hf2
  obtain ⟨i, hi1, hi2, hi3⟩ := hT.lock s s' htw' (by rw [hos, hos']; exact hzw)
  rw [hos] at hi1 hi3 hf1; rw [hos'] at hi2 hi3 hf2
  refine bridge_att (inertInst_symm hI {f}) ((thExt u v P i).erase f) X (thEp u v len ps i)
    (fun a ha b hb e => hT.ep_inj (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) e)
    ?_ (Finset.mem_erase.2 ⟨hf1, hi1⟩) (Finset.mem_erase.2 ⟨hf2, hi2⟩) hi3
  intro a a' hta hne ha haX
  obtain ⟨hta', ha1, ha2⟩ := inertInst_twin.1 hta
  rw [Finset.mem_singleton] at ha1 ha2
  obtain ⟨hau, hav⟩ := huv _ ha1 haX
  have haP : (inertInst I {f}).owner a ∈ P i := by
    have := Finset.mem_of_mem_erase ha
    rcases Finset.mem_insert.1 this with e | this
    · exact absurd e hau
    rcases Finset.mem_insert.1 this with e | this
    · exact absurd e hav
    · exact this
  obtain ⟨hm, he⟩ := hT.lock_path hta' hne haP
  exact ⟨Finset.mem_erase.2 ⟨ha2, hm⟩, he⟩

/-- **A path token frozen**: the other two paths form a ring (`IsTheta.ring`), the two pieces of
the frozen path hang at `u` and at `v`: a cactus (`cactus_bound`; bridges by `bridge_att`). -/
theorem IsTheta.frozen_path (hI : I.SymmTwin) (hT : IsTheta I u v P len ps) {f : Fin k}
    {i : Fin 3} (hfi : f ∈ P i) {c : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun (inertInst I {f}) c o L) (hw : WDelFree (inertInst I {f}) c o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (c t j) = j) :
    nMoves o L ≤ cactusBound k m := by
  classical
  obtain ⟨nij, nik, njk⟩ := fin3_ne i
  set R := insert u (insert v (P (i + 1) ∪ P (i + 2))) with hR
  have hfr := hT.range i f hfi
  have hring := hT.ring i (by omega)
  have hep_f : thEp u v len ps i f = ps f := hT.ep_P hfi
  have hfext : f ∈ thExt u v P i := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hfi)
  -- locks between different owners off `R` lie on path `i`
  have hRl : ∀ l, l ≠ i → ∀ z ∈ thExt u v P l, z ∈ R := by
    intro l hli z hz
    rcases fin3_cases i l with e | e | e
    · exact absurd e hli
    all_goals
      subst e
      rcases Finset.mem_insert.1 hz with e | hz
      · rw [e]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hz with e | hz
      · rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        simp [hz]
  have nRi : ∀ z ∈ R, z ∉ P i := by
    intro z hz hzi
    rcases Finset.mem_insert.1 hz with e | hz
    · exact hT.nu i (e ▸ hzi)
    rcases Finset.mem_insert.1 hz with e | hz
    · exact hT.nv i (e ▸ hzi)
    rcases Finset.mem_union.1 hz with hz | hz
    · exact Finset.disjoint_left.1 (hT.disj (i + 1) i (Ne.symm nij)) hz hzi
    · exact Finset.disjoint_left.1 (hT.disj (i + 2) i (Ne.symm nik)) hz hzi
  -- the bridge certificate for one side of `f`
  have side : ∀ (Q : Finset (Fin k)) (X : Fin k), (∀ a ∈ Q, a ∈ thExt u v P i) →
      (∀ a ∈ Q, a ≠ X → a ∈ P i) →
      (∀ a ∈ Q, ∀ a' ∈ thExt u v P i, a' ≠ f → (thEp u v len ps i a' = thEp u v len ps i a + 1 ∨
        thEp u v len ps i a = thEp u v len ps i a' + 1) → a' ∈ Q) →
      ∀ x y, x ∈ Q → y ∈ Q → (thEp u v len ps i y = thEp u v len ps i x + 1 ∨
        thEp u v len ps i x = thEp u v len ps i y + 1) →
      ∃ S, IsLockBridge (inertInst I {f}) S x y := by
    intro Q X hQ hP hclose x y hx hy hxy
    refine bridge_att (inertInst_symm hI {f}) Q X (thEp u v len ps i)
      (fun a ha b hb e => hT.ep_inj (hQ a ha) (hQ b hb) e) ?_ hx hy hxy
    intro a a' hta hne ha haX
    obtain ⟨hta', -, ha2⟩ := inertInst_twin.1 hta
    rw [Finset.mem_singleton] at ha2
    obtain ⟨hm, he⟩ := hT.lock_path hta' hne (hP _ ha haX)
    exact ⟨hclose _ ha _ hm ha2 he, he⟩
  have hu_ext : u ∈ thExt u v P i := Finset.mem_insert_self _ _
  have hv_ext : v ∈ thExt u v P i := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hPof : ∀ a ∈ thExt u v P i, a ≠ u → a ≠ v → a ∈ P i := by
    intro a ha h1 h2
    rcases Finset.mem_insert.1 ha with e | ha
    · exact absurd e h1
    rcases Finset.mem_insert.1 ha with e | ha
    · exact absurd e h2
    · exact ha
  have hne_f : ∀ a ∈ thExt u v P i, a ≠ f → thEp u v len ps i a ≠ thEp u v len ps i f :=
    fun a ha hne e => hne (hT.ep_inj ha hfext e)
  set Q₁ := (thExt u v P i).filter (fun a => thEp u v len ps i a < thEp u v len ps i f) with hQ₁
  set Q₂ := (thExt u v P i).filter (fun a => thEp u v len ps i f < thEp u v len ps i a) with hQ₂
  have s₁ := side Q₁ u (fun a ha => (Finset.mem_filter.1 ha).1)
    (fun a ha hau => by
      rw [Finset.mem_filter] at ha
      refine hPof a ha.1 hau (fun e => ?_)
      have := ha.2; rw [e, hT.ep_v, hep_f] at this; omega)
    (fun a ha a' ha' hne' he => by
      rw [Finset.mem_filter] at ha ⊢
      have := hne_f a' ha' hne'
      exact ⟨ha', by omega⟩)
  have s₂ := side Q₂ v (fun a ha => (Finset.mem_filter.1 ha).1)
    (fun a ha hav => by
      rw [Finset.mem_filter] at ha
      refine hPof a ha.1 (fun e => ?_) hav
      have := ha.2; rw [e, thEp_u] at this; omega)
    (fun a ha a' ha' hne' he => by
      rw [Finset.mem_filter] at ha ⊢
      have := hne_f a' ha' hne'
      exact ⟨ha', by omega⟩)
  refine cactus_bound (inertInst_symm hI {f}) h hw hown (ringCmp R) ?_ ?_
  · intro s s' htw hcmp
    simp only [show (inertInst I {f}).owner = I.owner from rfl] at hcmp ⊢
    have hne : I.owner s ≠ I.owner s' := fun e => hcmp (by rw [e])
    obtain ⟨htw', hf1, hf2⟩ := inertInst_twin.1 htw
    rw [Finset.mem_singleton] at hf1 hf2
    obtain ⟨l, h1, h2, h3⟩ := hT.lock s s' htw' hne
    by_cases hli : l = i
    · subst hli
      have a1 := hne_f _ h1 hf1
      have a2 := hne_f _ h2 hf2
      rcases Nat.lt_or_gt_of_ne a1 with b1 | b1
      · exact s₁ _ _ (Finset.mem_filter.2 ⟨h1, b1⟩) (Finset.mem_filter.2 ⟨h2, by omega⟩) h3
      · exact s₂ _ _ (Finset.mem_filter.2 ⟨h1, b1⟩) (Finset.mem_filter.2 ⟨h2, by omega⟩) h3
    · exact absurd ((ringCmp_ring (hRl l hli _ h2)).2 (hRl l hli _ h1)) hcmp
  · intro z
    by_cases hz : z ∈ R
    · right
      have e : compOf (ringCmp R) z = R := by
        ext w
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ringCmp_ring hz
      rw [e]
      refine ⟨_, _, hring.mono (fun _ => rfl) (fun s s' htw _ => ?_)⟩
      obtain ⟨htw', h1, h2⟩ := inertInst_twin.1 htw
      rw [Finset.mem_compl, not_not] at h1 h2
      obtain ⟨htw'', -, -⟩ := inertInst_twin.1 htw'
      exact inertInst_twin.2 ⟨htw'', nRi _ h1, nRi _ h2⟩
    · left
      intro s s' _ hs hs'
      simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
      rw [ringCmp_single hz hs, ringCmp_single hz hs']

end Theta

section ThetaBound

variable {I : Inst k m} {u v : Fin k} {P : Fin 3 → Finset (Fin k)} {len : Fin 3 → ℕ}
  {ps : Fin k → ℕ} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Frozen quiet windows of a theta (any locks).** -/
theorem th_frozen_window (hI : I.SymmTwin) (hT : IsTheta I u v P len ps)
    (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L)
    (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t) {f : Fin k} (hfT : f ∈ thT u v P)
    (hf : FreeSt I (conf p f) ∨ InPair I (conf p) f) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤
      (m + k * k * (2 * (m * m) + 4 * m + 2)) + cactusBound k m := by
  refine frozen_window hI h hw hown hpq hqL hq hf (fun c o' L' h' hw' hown' => ?_)
  by_cases hfu : f = u
  · have := hT.frozen_end hI (Or.inl ⟨hfu, rfl⟩) h' hw' hown'; omega
  by_cases hfv : f = v
  · have := hT.frozen_end hI (Or.inr ⟨hfv, rfl⟩) h' hw' hown'; omega
  obtain ⟨i, hi⟩ := mem_P_of_thT hfT hfu hfv
  have := hT.frozen_path hI hi h' hw' hown'
  omega

/-- **Unfrozen quiet windows of a single-lock theta**: `hole_quiet_core` with the adjacencies
`thE` (one hole) and the feedback set `{u, v}` (`IsTheta.cert`): at most `(k + 1) k²` moves. -/
theorem sth_unfrozen (hS : EarSingleLock I) (hT : IsTheta I u v P len ps)
    (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {p q : ℕ} (hqL : q ≤ L)
    (hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t)
    (hfz : ∀ f ∈ thT u v P, ¬ FreeSt I (conf p f) ∧ ¬ InPair I (conf p) f) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ (k + 1) * (k * k) := by
  classical
  set T := thT u v P with hTdef
  have hout : ∀ t, t ≤ L → ∀ z, z ∉ T → FreeSt I (conf t z) := fun t ht z hz =>
    hT.free_out (by rw [hown t ht z]; exact hz)
  have hat := unfrozen_prop h hown hout hqL hq hfz
  have hcore := hole_quiet_core hS (hw.delFree h) hown hqL T {u, v} (thE u v P len ps) ps
    (fun t h1 h2 => (hat t h1 h2).1) (fun t h1 h2 z _ => (hat t h1 h2).2.1 z)
    (fun t h1 h2 => (hat t h1 h2).2.2)
    (fun z _ s s' hos htw hne => by
      subst hos
      exact hT.mem_thE htw hne)
    hT.cert
  have hch : (thE u v P len ps).card.choose T.card ≤ T.card + 1 := choose_le_succ hT.card_thE
  have hTk : T.card ≤ k := by
    have := Finset.card_le_univ T
    rwa [Fintype.card_fin] at this
  rw [Finset.card_pair hT.ne, pow_two] at hcore
  have h3 : (thE u v P len ps).card.choose T.card * (k * k) ≤ (k + 1) * (k * k) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Theta reduction to unfrozen quiet windows (any locks).** -/
theorem th_bound (hI : I.SymmTwin) (hT : IsTheta I u v P len ps) (h : IsRun I conf o L)
    (hw : WDelFree I conf o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) {Q : ℕ}
    (hQ : ∀ p q, p ≤ q → q ≤ L → (∀ t, p ≤ t → t < q → QuietAt I conf o t) →
      (∀ f ∈ thT u v P, ¬ FreeSt I (conf p f) ∧ ¬ InPair I (conf p) f) →
      ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ Q) :
    nMoves o L ≤ (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) *
      (bowQ k m Q + 1) + bowQ k m Q :=
  quiet_assembly hI h hw (T := thT u v P)
    (fun _ _ hpq hqL hq _ hfT hf => th_frozen_window hI hT h hw hown hpq hqL hq hfT hf) hQ

/-- The bound of a quiet interval of a single-lock theta. -/
def sthQ (k m : ℕ) : ℕ := bowQ k m ((k + 1) * (k * k))

/-- **The single-lock theta (B4 at cyclomatic number 2, formal).**  Every walk-deletion-free run —
in particular every cheapest run (`sth_shortest`) — on a theta with single locks has at most
`E (sthQ k m + 1) + sthQ k m` moves. -/
theorem sth_bound (hI : I.SymmTwin) (hS : EarSingleLock I) (hT : IsTheta I u v P len ps)
    (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) :
    nMoves o L ≤ (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) * (sthQ k m + 1) +
      sthQ k m :=
  th_bound hI hT h hw hown (fun _ _ _ hqL hq hfz => sth_unfrozen hS hT h hw hown hqL hq hfz)

/-- Cheapest runs on a single-lock theta obey the bound of `sth_bound`. -/
theorem sth_shortest (hI : I.SymmTwin) (hS : EarSingleLock I) (hT : IsTheta I u v P len ps)
    (h : IsShortest I conf o L) (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) :
    nMoves o L ≤ (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) * (sthQ k m + 1) +
      sthQ k m :=
  sth_bound hI hS hT h.1 h.wDelFree hown

end ThetaBound

/-! ### A bowtie with one single-lock side -/

/-- Single locks on the adjacencies inside `K`. -/
def SingleOn (I : Inst k m) (K : Finset (Fin k)) : Prop :=
  ∀ s₁ s₂ t₁ t₂, I.twin s₁ = some t₁ → I.twin s₂ = some t₂ → I.owner s₁ = I.owner s₂ →
    I.owner t₁ = I.owner t₂ → I.owner s₁ ∈ K → I.owner t₁ ∈ K → s₁ = s₂

section HalfBowtie

variable {I : Inst k m} {X : Fin k} {A B : Finset (Fin k)} {n₁ n₂ : ℕ} {pos₁ pos₂ : Fin k → ℕ}
  {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Crossings of `X` into a single-lock side.**  Let the adjacencies of `insert X A` carry single
locks (the side `B`, and `X`'s locks into `B`, are arbitrary).  Crossings of `X` into `A` at which
all of `insert X A` points and is wall-free afterwards ("clean crossings") are at most `k`: right
after such a crossing `insert X A` is closed (`X` points into `A`), a ring without a hole, so its
configuration is determined by `X`'s target (`fvs_rigid` with `F = {X}`), and closed
configurations do not repeat (`DelFree.closed_repeat`).  All other crossings happen in frozen
quiet windows or at events (`rg_count_split`, `bow_frozen_window`, `unfrozen_prop`). -/
theorem hbow_cross (hI : I.SymmTwin) (hSA : SingleOn I (insert X A))
    (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) :
    (cvCross I conf o A X L).card ≤ k + ((m + k * (m + 1) + k * k * (m * m) +
      k * k * (m * m + 1)) * ((m + k * k * (2 * (m * m) + 4 * m + 2)) + cactusBound k m + 1) +
        ((m + k * k * (2 * (m * m) + 4 * m + 2)) + cactusBound k m)) := by
  classical
  set K := insert X A with hK
  set C := cvCross I conf o A X L with hC
  set Pf := (m + k * k * (2 * (m * m) + 4 * m + 2)) + cactusBound k m with hPf
  have hXK : X ∈ K := Finset.mem_insert_self _ _
  -- clean crossings
  set good : ℕ → Prop := fun t => ∀ z ∈ K, ¬ FreeSt I (conf (t + 1) z) ∧
    ¬ InPair I (conf (t + 1)) z with hgood
  have memC : ∀ t ∈ C, t < L ∧ ∃ sX ∈ cvStates I A X, o t = some (X, sX) := by
    intro t ht
    rw [hC, cvCross, Finset.mem_filter, mem_entIn] at ht
    exact ⟨ht.1.1.2, ht.1.2⟩
  -- (1) clean crossings are at most `k`
  have hgoodC : (C.filter good).card ≤ k := by
    have hd := hw.delFree h
    -- data at a clean crossing
    have dat : ∀ t ∈ C.filter good, (∀ z ∈ K, ∃ s', I.twin (conf (t + 1) z) = some s' ∧
        I.owner s' ∈ K ∧ I.owner s' ≠ z ∧ holeTg I (conf (t + 1)) z = I.owner s') ∧
        (∀ z ∈ K, ¬ InPair I (conf (t + 1)) z) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨htC, hg⟩ := ht
      obtain ⟨htL, sX, hsX, hot⟩ := memC t htC
      refine ⟨fun z hz => ?_, fun z hz => (hg z hz).2⟩
      obtain ⟨s', htw, hne⟩ := not_freeSt (hg z hz).1
      rw [hown (t + 1) (by omega) z] at hne
      refine ⟨s', htw, ?_, hne, holeTg_eq htw⟩
      by_cases hzX : z = X
      · subst hzX
        rw [conf_succ_mover h htL hot] at htw
        obtain ⟨-, s'', htw', hA⟩ := mem_cvStates.1 hsX
        rw [htw, Option.some_inj] at htw'
        rw [htw']; exact Finset.mem_insert_of_mem hA
      · have hzA : z ∈ A := by
          rcases Finset.mem_insert.1 hz with e | e
          · exact absurd e hzX
          · exact e
        by_cases hs'A : I.owner s' ∈ A
        · exact Finset.mem_insert_of_mem hs'A
        · rw [hB.cut.2 _ _ htw (by rw [hown (t + 1) (by omega) z]; exact hzA) hs'A]
          exact hXK
    -- the adjacencies of the ring `insert X A`
    set EA := K.image (fun z => s(z, rgSucc K n₂ pos₂ z)) with hEA
    have hEAc : EA.card ≤ K.card := Finset.card_image_le
    have hEAm : ∀ t ∈ C.filter good, ∀ z ∈ K,
        s(z, holeTg I (conf (t + 1) ) z) ∈ EA := by
      intro t ht z hz
      obtain ⟨s', htw, hs'K, hne, he⟩ := (dat t ht).1 z hz
      have htL := (memC t (Finset.mem_filter.1 ht).1).1
      rw [he]
      have hz' : I.owner (conf (t + 1) z) = z := hown (t + 1) (by omega) z
      rcases hB.lock hI htw (by rw [hz']; exact Ne.symm hne) with
        ⟨h1, h2, n1, n2, -⟩ | ⟨h1, h2, -, -, hp⟩
      · exfalso
        rw [hz'] at n1
        rcases Finset.mem_insert.1 hz with e | e
        · -- `X` points into `A`
          subst e
          rcases Finset.mem_insert.1 hs'K with e' | e'
          · exact hne e'
          · exact n2 e'
        · exact n1 e
      · rw [hz'] at h1 hp
        exact ring_pair_mem hB.ring₂ h1 h2 hp
    have himgEq : ∀ t ∈ C.filter good,
        K.image (fun z => s(z, holeTg I (conf (t + 1)) z)) = EA := by
      intro t ht
      have htL := (memC t (Finset.mem_filter.1 ht).1).1
      have hsub : K.image (fun z => s(z, holeTg I (conf (t + 1)) z)) ⊆ EA := by
        intro e he
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
        exact hEAm t ht z hz
      refine Finset.eq_of_subset_of_card_le hsub ?_
      have hinj : Set.InjOn (fun z => s(z, holeTg I (conf (t + 1)) z)) K := by
        refine ear_pair_injOn I (conf (t + 1)) K _ (fun z hz => ?_) (fun a ha b hb hab p1 p2 => ?_)
        · obtain ⟨s', htw, -, -, he⟩ := (dat t ht).1 z hz
          exact ⟨s', htw, he.symm⟩
        · obtain ⟨s₁, h₁, e₁⟩ := p1
          obtain ⟨s₂, h₂, e₂⟩ := p2
          exact (dat t ht).2 a ha ⟨b, Ne.symm hab,
            mem_bstates.2 ⟨hown (t + 1) (by omega) a, s₁, h₁, e₁⟩,
            mem_bstates.2 ⟨hown (t + 1) (by omega) b, s₂, h₂, e₂⟩⟩
      exact hEAc.trans (Finset.card_image_of_injOn hinj).symm.le
    -- certificate on `K \ {X} = A`
    have hcert : ∀ z ∈ K, z ∉ ({X} : Finset (Fin k)) → ∀ w₁ ∈ K,
        w₁ ∉ ({X} : Finset (Fin k)) → ∀ w₂ ∈ K, w₂ ∉ ({X} : Finset (Fin k)) →
        w₁ ≠ z → w₂ ≠ z → EarAdj I z w₁ → EarAdj I z w₂ →
        rgLev n₂ (pos₂ X) (pos₂ w₁) ≤ rgLev n₂ (pos₂ X) (pos₂ z) →
        rgLev n₂ (pos₂ X) (pos₂ w₂) ≤ rgLev n₂ (pos₂ X) (pos₂ z) → w₁ = w₂ := by
      intro z hz hzX w₁ _ hw₁X w₂ _ hw₂X h1 h2 a1 a2 l1 l2
      rw [Finset.mem_singleton] at hzX hw₁X hw₂X
      have hzA : z ∈ A := by
        rcases Finset.mem_insert.1 hz with e | e
        · exact absurd e hzX
        · exact e
      obtain ⟨b1, e1⟩ := hB.side_lev hI hzA h1 hw₁X a1
      obtain ⟨b2, e2⟩ := hB.side_lev hI hzA h2 hw₂X a2
      have hm1 : w₁ ∈ insert X A := Finset.mem_insert_of_mem b1
      have hm2 : w₂ ∈ insert X A := Finset.mem_insert_of_mem b2
      exact hB.ring₂.inj w₁ hm1 w₂ hm2 (rgLev_inj (hB.ring₂.lt w₁ hm1) (hB.ring₂.lt w₂ hm2)
        (hB.ring₂.lt X hXK) (by omega))
    refine (Finset.card_le_card_of_injOn (fun t => holeTg I (conf (t + 1)) X)
      (t := (Finset.univ : Finset (Fin k))) ?_ ?_).trans (by simp)
    · intro t _; exact Finset.mem_coe.2 (Finset.mem_univ _)
    · -- injectivity: equal targets of `X` force equal closed configurations
      have key : ∀ t₁ ∈ C.filter good, ∀ t₂ ∈ C.filter good, t₁ < t₂ →
          holeTg I (conf (t₁ + 1)) X = holeTg I (conf (t₂ + 1)) X → False := by
        intro t₁ h₁ t₂ h₂ hlt he
        have hL₂ := (memC t₂ (Finset.mem_filter.1 h₂).1)
        have hall := fvs_rigid (T := K) (F := {X}) (adj := EarAdj I)
          (ρ := fun z => rgLev n₂ (pos₂ X) (pos₂ z)) hcert
          (tg := holeTg I (conf (t₁ + 1))) (tg' := holeTg I (conf (t₂ + 1)))
          (fun z hz => by
            obtain ⟨s', htw, -, -, e⟩ := (dat t₁ h₁).1 z hz
            exact ⟨conf (t₁ + 1) z, s', htw, hown (t₁ + 1) (by omega) z, e.symm⟩)
          (fun z hz => by
            obtain ⟨s', htw, -, -, e⟩ := (dat t₂ h₂).1 z hz
            exact ⟨conf (t₂ + 1) z, s', htw, hown (t₂ + 1) (by omega) z, e.symm⟩)
          ((himgEq t₁ h₁).trans (himgEq t₂ h₂).symm)
          (fun a ha b hb hab e1 e2 => by
            obtain ⟨s₁, h₁', -, -, f₁⟩ := (dat t₁ h₁).1 a ha
            obtain ⟨s₂, h₂', -, -, f₂⟩ := (dat t₁ h₁).1 b hb
            exact (dat t₁ h₁).2 a ha ⟨b, Ne.symm hab,
              mem_bstates.2 ⟨hown (t₁ + 1) (by omega) a, s₁, h₁', by rw [← f₁, e1]⟩,
              mem_bstates.2 ⟨hown (t₁ + 1) (by omega) b, s₂, h₂', by rw [← f₂, e2]⟩⟩)
          (fun a ha b hb hab e1 e2 => by
            obtain ⟨s₁, h₁', -, -, f₁⟩ := (dat t₂ h₂).1 a ha
            obtain ⟨s₂, h₂', -, -, f₂⟩ := (dat t₂ h₂).1 b hb
            exact (dat t₂ h₂).2 a ha ⟨b, Ne.symm hab,
              mem_bstates.2 ⟨hown (t₂ + 1) (by omega) a, s₁, h₁', by rw [← f₁, e1]⟩,
              mem_bstates.2 ⟨hown (t₂ + 1) (by omega) b, s₂, h₂', by rw [← f₂, e2]⟩⟩)
          (fun z hz => by rw [Finset.mem_singleton] at hz; subst hz; exact he)
        have hsame : ∀ z ∈ K, conf (t₂ + 1) z = conf (t₁ + 1) z := by
          intro z hz
          obtain ⟨s₁, f₁, hk₁, -, g₁⟩ := (dat t₁ h₁).1 z hz
          obtain ⟨s₂, f₂, -, -, g₂⟩ := (dat t₂ h₂).1 z hz
          refine hSA _ _ _ _ f₂ f₁ (by rw [hown (t₂ + 1) (by omega), hown (t₁ + 1) (by omega)])
            (by rw [← g₁, ← g₂, hall z hz]) (by rw [hown (t₂ + 1) (by omega)]; exact hz) ?_
          rw [← g₂, ← hall z hz, g₁]; exact hk₁
        obtain ⟨sX, -, hot⟩ := hL₂.2
        exact hd.closed_repeat K (T₀ := t₁ + 1) (T₁ := t₂ + 1) (by omega) hsame
          (fun z hz s htw => by
            obtain ⟨s', f', hk, -, -⟩ := (dat t₁ h₁).1 z hz
            have := hI _ _ htw
            rw [f', Option.some_inj] at this
            rw [← this]; exact hk)
          (by omega) (by omega) hot hXK
      intro t₁ h₁ t₂ h₂ he
      rw [Finset.mem_coe] at h₁ h₂
      rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
      · exact (key t₁ h₁ t₂ h₂ hlt he).elim
      · exact heq
      · exact (key t₂ h₂ t₁ h₁ hgt he.symm).elim
  -- (2) the other crossings lie at events or in frozen windows
  have hbad : (C.filter (fun t => ¬ good t)).card ≤
      (m + k * (m + 1) + k * k * (m * m) + k * k * (m * m + 1)) * (Pf + 1) + Pf := by
    have hev := rg_events_card hI h (hw.delFree h)
    have hsplit := rg_count_split (fun t => t ∈ C ∧ ¬ good t) (fun t => ¬ QuietAt I conf o t)
      Pf L (fun p q hpq hqL hq' => by
        have hq : ∀ t, p ≤ t → t < q → QuietAt I conf o t :=
          fun t h1 h2 => Classical.not_not.1 (hq' t h1 h2)
        by_cases hfz : ∃ f ∈ insert X (A ∪ B), FreeSt I (conf p f) ∨ InPair I (conf p) f
        · obtain ⟨f, hfT, hf⟩ := hfz
          refine le_trans (Finset.card_le_card ?_) (bow_frozen_window hI hB h hw hown hpq hqL hq hfT hf)
          intro t ht
          rw [Finset.mem_filter] at ht ⊢
          obtain ⟨-, sX, -, hot⟩ := memC t ht.2.1
          exact ⟨ht.1, by rw [hot]; exact Option.some_ne_none _⟩
        · push Not at hfz
          have hout : ∀ t, t ≤ L → ∀ z, z ∉ insert X (A ∪ B) → FreeSt I (conf t z) :=
            fun t ht z hz => hB.free_out hI (by rw [hown t ht z]; exact hz)
          have hat := unfrozen_prop h hown hout hqL hq hfz
          have : (Finset.Ico p q).filter (fun t => t ∈ C ∧ ¬ good t) = ∅ := by
            apply Finset.filter_eq_empty_iff.2
            intro t ht ⟨_, hng⟩
            rw [Finset.mem_Ico] at ht
            apply hng
            intro z hz
            have hzT : z ∈ insert X (A ∪ B) := by
              rcases Finset.mem_insert.1 hz with e | e
              · rw [e]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ e)
            obtain ⟨a1, a2, -⟩ := hat (t + 1) (by omega) (by omega)
            exact ⟨a1 z hzT, a2 z⟩
          rw [this, Finset.card_empty]; exact Nat.zero_le _) (L - 0) 0 rfl (Nat.zero_le _)
    have hCsub : C.filter (fun t => ¬ good t) ⊆
        (Finset.Ico 0 L).filter (fun t => t ∈ C ∧ ¬ good t) := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, (memC t ht.1).1⟩, ht⟩
    rw [Finset.range_eq_Ico] at hev
    exact (Finset.card_le_card hCsub).trans (hsplit.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ hev) _))
  have hsplitC := Finset.card_filter_add_card_filter_not (s := C) good
  omega

/-- **A bowtie with one single-lock side is polynomial.**  If the adjacencies inside
`insert X A` carry single locks — the other side `B` and the locks between `X` and `B` may be
parallel — every walk-deletion-free (in particular every cheapest) run has at most
`2 (cactusBound k m + 1) (N + 1)` moves with `N` the polynomial crossing bound of
`hbow_cross` (`bowtie_cross_bound`). -/
theorem hbow_bound (hI : I.SymmTwin) (hSA : SingleOn I (insert X A))
    (hB : IsBowtie I X A B n₁ n₂ pos₁ pos₂) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    (hown : ∀ t, t ≤ L → ∀ j, I.owner (conf t j) = j) :
    nMoves o L ≤ 2 * (cactusBound k m + 1) * (k + ((m + k * (m + 1) + k * k * (m * m) +
      k * k * (m * m + 1)) * ((m + k * k * (2 * (m * m) + 4 * m + 2)) + cactusBound k m + 1) +
        ((m + k * k * (2 * (m * m) + 4 * m + 2)) + cactusBound k m)) + 1) :=
  bowtie_cross_bound hI h hw hown hB (hbow_cross hI hSA hB h hw hown)

end HalfBowtie

end MX
