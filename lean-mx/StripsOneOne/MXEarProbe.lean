import StripsOneOne.MXBowtieReduce
import Mathlib.Data.Sym.Sym2

/-!
# Ear probe: the zigzag criterion and the hole count of quiet configurations (HANDOFF.md §47)

Towards a polynomial bound for walk-deletion-free runs inside one 2-edge-connected component
of the token twin graph.  Two self-contained ingredients.

**Zigzag criterion** (paper item of the re-interleaving report, now formal).
* `EarPts I c a b`: in configuration `c`, token `a` *points at* `b` (its state is twinned with a
  state of `b`).
* `EarZZ I conf p q a b`: the zigzag arc `a ⟶ b` of the window `[p, q]`: `a` points at `b` at time
  `q`, or `b` points at `a` at time `p` (forward arcs of `G_q`, backward arcs of `G_p`).
* **`ear_zigzag`**: in a walk-deletion-free run, if a token `z` returns within `[p, q]` (with a move
  in between) to a state whose twin is owned by `u`, then `u` is reachable from `z` along zigzag
  arcs, and `z` is reachable from `u`: `z` and `u` lie in one strongly connected component of
  `G_q ∪ G_pᵀ`.  (Proof: the zigzag closure of `z`, resp. `u`, is closed at `p` from outside and at
  `q` from inside, so the box lemma `cut_once` applies.)
* `ear_zigzag_fwd` is the one-sided statement.

**Hole count** (the combinatorial core of the quiet regime).
* `ear_pair_injOn`: if no two distinct tokens of `T` point at each other (no wall) and every
  `z ∈ T` points at `tg z`, then `z ↦ s(z, tg z)` is injective on `T`: every pointing token
  *occupies* its own adjacency (unordered pair of tokens).
* **`ear_hole_card`**: if moreover all these adjacencies lie in a set `E` of adjacencies, then the
  unoccupied adjacencies (*holes*) number exactly `|E| - |T|`.  For a component with `|E| = |T|`
  (one cycle) there is no hole; for cyclomatic number `2` (bowtie, theta) exactly one.

**Configurations and single locks.**
* `ear_conf_ne`: in a deletion-free run the configuration never recurs across a move;
  **`ear_moves_le_confs`**: the moves of a window are at most the number of configurations it
  reaches.
* `EarSingleLock` (every adjacency carries one lock), **`ear_conf_eq_of_tg`**: then the targets
  of the tokens determine the configuration.  Together with the hole count: in a quiet window
  (no free token, no wall) with single locks the moves are bounded by the number of hole
  placements, polynomial for a bounded number of holes.

**Box vacuity.**  `EarAdj`, `earInAdj`; **`ear_inClosed_card`**: a side that is closed from inside,
whose tokens all sit on locked states without walls, spans at least as many adjacencies as tokens.
Hence in a wall-free, free-token-free window the box lemma (and `ear_zigzag`) needs cyclomatic
number `≥ 3`: closed cuts never occur in the doubly pressed regime of bowtie and theta graphs.
-/

namespace MX

variable {k m : ℕ}

/-! ### Pointing and the zigzag relation -/

/-- In configuration `c`, token `a` points at token `b`. -/
def EarPts (I : Inst k m) (c : Conf k m) (a b : Fin k) : Prop :=
  ∃ s', I.twin (c a) = some s' ∧ I.owner s' = b

/-- The zigzag arcs of the window `[p, q]`: `a` points at `b` at time `q`, or `b` points at `a`
at time `p`. -/
def EarZZ (I : Inst k m) (conf : ℕ → Conf k m) (p q : ℕ) (a b : Fin k) : Prop :=
  EarPts I (conf q) a b ∨ EarPts I (conf p) b a

section Zigzag

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

open Classical in
/-- The zigzag closure of a token. -/
noncomputable def earCl (I : Inst k m) (conf : ℕ → Conf k m) (p q : ℕ) (z : Fin k) :
    Finset (Fin k) :=
  Finset.univ.filter (fun x => Relation.ReflTransGen (EarZZ I conf p q) z x)

lemma mem_earCl {p q : ℕ} {z x : Fin k} :
    x ∈ earCl I conf p q z ↔ Relation.ReflTransGen (EarZZ I conf p q) z x := by
  classical
  simp [earCl]

/-- The zigzag closure is closed from outside at `p`. -/
lemma earCl_outClosed {p q : ℕ} (z : Fin k) : OutClosed I conf (earCl I conf p q z) p := by
  intro j hj s' htw hs'
  apply hj
  rw [mem_earCl] at hs' ⊢
  exact hs'.tail (Or.inr ⟨s', htw, rfl⟩)

/-- The zigzag closure is closed from inside at `q`. -/
lemma earCl_inClosed {p q : ℕ} (z : Fin k) : InClosed I conf (earCl I conf p q z) q := by
  intro j hj s' htw
  rw [mem_earCl] at hj ⊢
  exact hj.tail (Or.inl ⟨s', htw, rfl⟩)

/-- **Zigzag criterion, one side.**  A return of `z` within `[p, q]` to a state whose twin is
owned by `u` forces `u` to be zigzag-reachable from `z`. -/
theorem ear_zigzag_fwd (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) {z : Fin k} {t₁ t₂ : ℕ} (h1 : p ≤ t₁)
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ q) (hsame : conf t₂ z = conf t₁ z) (hmv : MovesIn o z t₁ t₂)
    {s' : Fin m} (htw : I.twin (conf t₁ z) = some s') :
    Relation.ReflTransGen (EarZZ I conf p q) z (I.owner s') := by
  by_contra hu
  have hz : z ∈ earCl I conf p q z := mem_earCl.2 Relation.ReflTransGen.refl
  have hu' : I.owner s' ∉ earCl I conf p q z := fun hm => hu (mem_earCl.1 hm)
  exact cut_once hI h hw (earCl I conf p q z) hpq hqL (earCl_outClosed z) (earCl_inClosed z)
    h1 h12 h2 hsame hmv htw ⟨fun hm => absurd hm hu', fun hn => absurd hz hn⟩

/-- **Zigzag criterion.**  A return of `z` within `[p, q]` (with a move in between) to a state
whose twin is owned by `u` forces `z` and `u` into one strongly connected component of the
zigzag digraph `G_q ∪ G_pᵀ`. -/
theorem ear_zigzag (hI : I.SymmTwin) (h : IsRun I conf o L) (hw : WDelFree I conf o L)
    {p q : ℕ} (hpq : p ≤ q) (hqL : q ≤ L) {z : Fin k} {t₁ t₂ : ℕ} (h1 : p ≤ t₁)
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ q) (hsame : conf t₂ z = conf t₁ z) (hmv : MovesIn o z t₁ t₂)
    {s' : Fin m} (htw : I.twin (conf t₁ z) = some s') :
    Relation.ReflTransGen (EarZZ I conf p q) z (I.owner s') ∧
      Relation.ReflTransGen (EarZZ I conf p q) (I.owner s') z := by
  refine ⟨ear_zigzag_fwd hI h hw hpq hqL h1 h12 h2 hsame hmv htw, ?_⟩
  by_contra hz
  have hu : I.owner s' ∈ earCl I conf p q (I.owner s') :=
    mem_earCl.2 Relation.ReflTransGen.refl
  have hz' : z ∉ earCl I conf p q (I.owner s') := fun hm => hz (mem_earCl.1 hm)
  exact cut_once hI h hw (earCl I conf p q (I.owner s')) hpq hqL (earCl_outClosed _)
    (earCl_inClosed _) h1 h12 h2 hsame hmv htw ⟨fun _ => hz', fun _ => hu⟩

end Zigzag

/-! ### Occupied adjacencies and holes -/

section Holes

/-- **Each pointing token occupies its own adjacency.**  Without walls (no two distinct tokens of
`T` pointing at each other), `z ↦ s(z, tg z)` is injective on `T`. -/
lemma ear_pair_injOn (I : Inst k m) (c : Conf k m) (T : Finset (Fin k)) (tg : Fin k → Fin k)
    (hpt : ∀ z ∈ T, EarPts I c z (tg z))
    (hnw : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → EarPts I c a b → ¬ EarPts I c b a) :
    Set.InjOn (fun z => s(z, tg z)) T := by
  intro a ha b hb hab
  simp only [Sym2.eq_iff] at hab
  rcases hab with ⟨e, -⟩ | ⟨e₁, e₂⟩
  · exact e
  · by_contra hne
    have hpa := hpt a ha
    have hpb := hpt b hb
    rw [e₂] at hpa
    rw [← e₁] at hpb
    exact hnw a ha b hb hne hpa hpb

/-- **Hole count.**  Without walls, if every token of `T` points along an adjacency of `E`, the
adjacencies of `E` occupied by no token number exactly `|E| - |T|`. -/
theorem ear_hole_card (I : Inst k m) (c : Conf k m) (T : Finset (Fin k)) (tg : Fin k → Fin k)
    (E : Finset (Sym2 (Fin k)))
    (hpt : ∀ z ∈ T, EarPts I c z (tg z))
    (hnw : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → EarPts I c a b → ¬ EarPts I c b a)
    (hE : ∀ z ∈ T, s(z, tg z) ∈ E) :
    (E \ T.image (fun z => s(z, tg z))).card = E.card - T.card ∧ T.card ≤ E.card := by
  classical
  have hinj := ear_pair_injOn I c T tg hpt hnw
  have hcard : (T.image (fun z => s(z, tg z))).card = T.card := Finset.card_image_of_injOn hinj
  have hsub : T.image (fun z => s(z, tg z)) ⊆ E := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact hE z hz
  refine ⟨?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hsub, hcard]
  · rw [← hcard]; exact Finset.card_le_card hsub

end Holes

/-! ### Distinct configurations and single locks -/

section Distinct

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Configurations do not repeat across a move** in a deletion-free run (`closed_repeat` with
all tokens). -/
theorem ear_conf_ne (hd : DelFree I conf o L) {a b : ℕ} (_hab : a < b) (hbL : b ≤ L)
    {t₀ : ℕ} (h₁ : a ≤ t₀) (h₂ : t₀ < b) (hmv : o t₀ ≠ none) : conf b ≠ conf a := by
  intro he
  cases hot : o t₀ with
  | none => exact hmv hot
  | some st =>
    exact hd.closed_repeat Finset.univ hbL (fun z _ => by rw [he])
      (fun _ _ _ _ => Finset.mem_univ _) h₁ h₂ hot (Finset.mem_univ _)

/-- **Moves are bounded by configurations.**  In a deletion-free run, the moves of `[p, q)` are at
most the number of configurations of any set containing all configurations reached by them. -/
theorem ear_moves_le_confs (hd : DelFree I conf o L) {p q : ℕ} (hqL : q ≤ L)
    (Q : Finset (Conf k m)) (hQ : ∀ t, p ≤ t → t < q → o t ≠ none → conf (t + 1) ∈ Q) :
    ((Finset.Ico p q).filter (fun t => o t ≠ none)).card ≤ Q.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun t => conf (t + 1))
  · intro t ht
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at ht
    exact hQ t ht.1.1 ht.1.2 ht.2
  · intro a ha b hb hab
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ear_conf_ne hd (a := a + 1) (b := b + 1) (by omega) (by omega) (t₀ := b) (by omega)
        (by omega) hb.2 hab.symm
    · exact ear_conf_ne hd (a := b + 1) (b := a + 1) (by omega) (by omega) (t₀ := a) (by omega)
        (by omega) ha.2 hab

/-- Every adjacency carries at most one lock: two states of one token twinned into one token
coincide. -/
def EarSingleLock (I : Inst k m) : Prop :=
  ∀ s₁ s₂ t₁ t₂, I.twin s₁ = some t₁ → I.twin s₂ = some t₂ → I.owner s₁ = I.owner s₂ →
    I.owner t₁ = I.owner t₂ → s₁ = s₂

/-- **With single locks the targets determine the configuration**: if every token points at
`tg z` in both `c` and `c'` (and sits on its own states), then `c = c'`. -/
theorem ear_conf_eq_of_tg (hS : EarSingleLock I) {c c' : Conf k m} (tg : Fin k → Fin k)
    (hown : ∀ z, I.owner (c z) = z) (hown' : ∀ z, I.owner (c' z) = z)
    (hpt : ∀ z, EarPts I c z (tg z)) (hpt' : ∀ z, EarPts I c' z (tg z)) : c = c' := by
  funext z
  obtain ⟨t₁, h₁, e₁⟩ := hpt z
  obtain ⟨t₂, h₂, e₂⟩ := hpt' z
  exact hS _ _ _ _ h₁ h₂ (by rw [hown, hown']) (by rw [e₁, e₂])

end Distinct

/-! ### Closed sides need a cycle (box vacuity at cyclomatic number `≤ 2`) -/

section Vacuity

/-- Tokens `a` and `b` share a lock. -/
def EarAdj (I : Inst k m) (a b : Fin k) : Prop :=
  ∃ s s', I.twin s = some s' ∧ I.owner s = a ∧ I.owner s' = b

open Classical in
/-- The adjacencies inside a token set. -/
noncomputable def earInAdj (I : Inst k m) (A : Finset (Fin k)) : Finset (Sym2 (Fin k)) :=
  ((A ×ˢ A).filter (fun x => EarAdj I x.1 x.2)).image (fun x => s(x.1, x.2))

/-- **A closed side carries a cycle.**  If at time `t` the side `A` is closed from inside
(`InClosed`), every `A`-token sits on a locked state of its own, and no two `A`-tokens point at
each other, then `A` spans at least `|A|` adjacencies.  So a path segment (or any forest) is never
closed from inside, and in a 2-edge-connected component with no free token and no wall the box
lemma needs `|E(A)| ≥ |A|` and `|E(Aᶜ)| ≥ |Aᶜ|`, hence cyclomatic number `≥ 3`: for the bowtie and
theta graphs closed cuts never occur in the doubly pressed (unfrozen quiet) regime. -/
theorem ear_inClosed_card {I : Inst k m} {conf : ℕ → Conf k m} {A : Finset (Fin k)} {t : ℕ}
    (hcl : InClosed I conf A t) (hown : ∀ j, I.owner (conf t j) = j)
    (hlk : ∀ z ∈ A, ∃ s', I.twin (conf t z) = some s')
    (hnw : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → EarPts I (conf t) a b → ¬ EarPts I (conf t) b a) :
    A.card ≤ (earInAdj I A).card := by
  classical
  let tg : Fin k → Fin k := fun z =>
    if h : ∃ s', I.twin (conf t z) = some s' then I.owner (Classical.choose h) else z
  have hpt : ∀ z ∈ A, EarPts I (conf t) z (tg z) := by
    intro z hz
    have h := hlk z hz
    refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
    simp only [tg, h, dite_true]
  have hE : ∀ z ∈ A, s(z, tg z) ∈ earInAdj I A := by
    intro z hz
    obtain ⟨s', hs', ho⟩ := hpt z hz
    refine Finset.mem_image.2 ⟨(z, tg z), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz, ?_⟩,
      ⟨conf t z, s', hs', hown z, ho⟩⟩, rfl⟩
    rw [← ho]; exact hcl z hz s' hs'
  exact (ear_hole_card I (conf t) A tg (earInAdj I A) hpt hnw hE).2

end Vacuity

end MX
