import StripsOneOne.Clone
import StripsOneOne.TGDom

/-!
# Theorem H: old tokens are isolated (HANDOFF.md §24)

A *clear path* to a literal `x` at time `t` is a path `z = l₀ → l₁ → … → l_d = x` of actions of the
task, from a literal `z ≠ x` that carries a token at `t`, whose inner variables
`var l₁, …, var l_{d-1}` are free at `t` (`ClearPath`).  The literal `x` is *isolated* at `t` if
no other token has a clear path to it (`Isolated`).

Tokens carry the refreshing names of `Tokens.lean` (`tokAt true`): a token is renamed at every
split from its literal.  So the moves of one name (`nameMoves`) are the moves of a token since its
last split or its creation.

* `clear_path_simple`: a clear path can be taken simple.  Cut out the loop between two visits of
  one literal; the inner literals of the shorter path are inner literals of the old one.  A simple
  path visits at most `2n` literals, so `d ≤ 2n − 1`.
* `isolated_of_old` (isolation): a token that has made at least `2n` moves since its last split
  (or creation) is isolated.  Otherwise take a simple clear path of length `d ≤ 2n − 1`; then
  `d + 1` moves of the token are superfluous, and `clone_path` contradicts shortness.
* `young_moves_le` (counting): at most `4n²` moves are *young*, i.e. made by a token that has
  made fewer than `2n` moves since its birth.  A name makes fewer than `2n` young moves, and there
  are at most `|P₀| + 2·#splits ≤ 2n` names (`card_tokRange_le`).
* **`theoremH`**: in a shortest TG solution every old move is made by an isolated token, and all
  but at most `4n²` moves are old.  So at most `4n²` moves are made by non-isolated tokens.

Interpretation.  Every super-quadratic behaviour of shortest plans happens among isolated tokens.
MX is the case where isolation is automatic: a component carries one token, so no other token has
a path to it.  Theorem H is the bridge from TG to MX of HANDOFF §31 (PLAN WP5c): cut a run at the
`≤ 4n²` non-isolated moves; in the pieces only isolated tokens move.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-! ### Clear paths -/

/-- A *clear path* of length `d` from `z` to `x` in the configuration `Q`: a path
`z = path 0 → path 1 → … → path d = x` of actions of `T` whose inner variables
`var (path 1), …, var (path (d - 1))` are free in `Q`. -/
def ClearPath (T : Task n) (Q : Finset (Lit n)) (z x : Lit n) (d : ℕ) (path : ℕ → Lit n) : Prop :=
  path 0 = z ∧ path d = x ∧ (∀ i < d, (⟨path i, path (i + 1)⟩ : Act n) ∈ T.acts) ∧
    ∀ i, 1 ≤ i → i < d → Free Q (path i).var

lemma ClearPath.one_le {T : Task n} {Q : Finset (Lit n)} {z x : Lit n} {d : ℕ}
    {path : ℕ → Lit n} (hp : ClearPath T Q z x d path) (hzx : z ≠ x) : 1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd (hp.1.symm.trans hp.2.1) hzx
  · exact hd

/-- Cutting out the loop between two visits of one literal keeps a clear path clear. -/
lemma ClearPath.shortcut {T : Task n} {Q : Finset (Lit n)} {z x : Lit n} {d : ℕ}
    {path : ℕ → Lit n} (hp : ClearPath T Q z x d path) {i j : ℕ} (hij : i < j) (hjd : j ≤ d)
    (heq : path i = path j) :
    ClearPath T Q z x (d - (j - i)) (fun k => if k ≤ i then path k else path (k + (j - i))) := by
  obtain ⟨h0, hd, hacts, hinner⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0]
  · dsimp only
    by_cases hc : d - (j - i) ≤ i
    · simp only [hc, ↓reduceIte]
      rw [show d - (j - i) = i by omega, heq, show j = d by omega, hd]
    · simp only [hc, ↓reduceIte]
      rw [show d - (j - i) + (j - i) = d by omega, hd]
  · intro k hk
    dsimp only
    rcases Nat.lt_trichotomy k i with hki | rfl | hki
    · simp only [show k ≤ i by omega, show k + 1 ≤ i by omega, ↓reduceIte]
      exact hacts k (by omega)
    · simp only [le_refl, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]
      rw [heq, show k + 1 + (j - k) = j + 1 by omega]
      exact hacts j (by omega)
    · simp only [show ¬ k ≤ i by omega, show ¬ (k + 1 ≤ i) by omega, ↓reduceIte]
      rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]
      exact hacts _ (by omega)
  · intro k h1 h2
    dsimp only
    by_cases hki : k ≤ i
    · simp only [hki, ↓reduceIte]; exact hinner k h1 (by omega)
    · simp only [hki, ↓reduceIte]; exact hinner _ (by omega) (by omega)

/-- **A clear path can be taken simple** (HANDOFF §24): of length `d' ≤ 2n − 1`, without repeated
literals, with the same ends and inner variables free. -/
theorem clear_path_simple {T : Task n} {Q : Finset (Lit n)} {z x : Lit n} (hzx : z ≠ x)
    {d : ℕ} {path : ℕ → Lit n} (hp : ClearPath T Q z x d path) :
    ∃ d' path', ClearPath T Q z x d' path' ∧ 1 ≤ d' ∧ d' ≤ d ∧ d' + 1 ≤ 2 * n ∧
      ∀ i j, i ≤ d' → j ≤ d' → path' i = path' j → i = j := by
  classical
  have hP : ∃ d, ∃ path, ClearPath T Q z x d path := ⟨d, path, hp⟩
  obtain ⟨path₀, hp₀⟩ := Nat.find_spec hP
  have key : ∀ i j, i < j → j ≤ Nat.find hP → path₀ i ≠ path₀ j := by
    intro i j hij hj heq
    exact Nat.find_min hP (show Nat.find hP - (j - i) < Nat.find hP by omega)
      ⟨_, hp₀.shortcut hij hj heq⟩
  have hinj : ∀ i j, i ≤ Nat.find hP → j ≤ Nat.find hP → path₀ i = path₀ j → i = j := by
    intro i j hi hj heq
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (key i j hlt hj)
    · rfl
    · exact absurd heq.symm (key j i hgt hi)
  refine ⟨Nat.find hP, path₀, hp₀, hp₀.one_le hzx, Nat.find_min' hP ⟨path, hp⟩, ?_, hinj⟩
  have := Fintype.card_le_of_injective (fun k : Fin (Nat.find hP + 1) => path₀ k)
    (fun a b hab => Fin.ext (hinj a b (Nat.lt_succ_iff.1 a.isLt) (Nat.lt_succ_iff.1 b.isLt) hab))
  simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using this

/-! ### Isolation -/

/-- The literal `x` is *isolated* at time `t`: no token on another literal has a clear path to
`x`. -/
def Isolated (T : Task n) (P₀ : Finset (Lit n)) (ss : List (Step n)) (t : ℕ) (x : Lit n) : Prop :=
  ∀ z ∈ conf P₀ ss t, z ≠ x → ∀ d path, ¬ ClearPath T (conf P₀ ss t) z x d path

/-- **Isolation, in the interface of `clone_path`.**  A token followed from its birth `a` to `τ`
that has `2n` superfluous steps in its life is isolated at `τ`. -/
theorem isolated_of_clone {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {a τ : ℕ} (haτ : a ≤ τ) (hτ : τ ≤ ss.length) (pos : ℕ → Lit n)
    (hbirth : (a = 0 ∧ pos 0 ∈ P₀) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.eff = pos a) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧ ss[s].act.pre = pos a))
    (hwalk : ∀ t (ht : t < ss.length), a ≤ t → t < τ →
      (ss[t].split = false ∧ ss[t].act.pre = pos t ∧ ss[t].act.eff = pos (t + 1)) ∨
      (pos (t + 1) = pos t ∧ ss[t].act.pre ≠ pos t))
    (S : Finset ℕ) (hS : 2 * n ≤ S.card)
    (hSmem : ∀ k ∈ S, k < τ ∧ ∃ hk : k < ss.length,
        (a ≤ k ∧ ss[k].split = false ∧ ss[k].act.pre = pos k ∧ ss[k].act.eff = pos (k + 1)) ∨
        (k + 1 = a ∧ ss[k].split = true ∧ ss[k].act.eff = pos a)) :
    Isolated T P₀ ss τ (pos τ) := by
  intro z hz hzx d path hp
  obtain ⟨d', path', ⟨h0, hend, hacts, hinner⟩, hd1, -, hd2, -⟩ := clear_path_simple hzx hp
  obtain ⟨S', hS'S, hS'⟩ := Finset.exists_subset_card_eq (show d' + 1 ≤ S.card by omega)
  exact clone_path h haτ hτ pos hbirth hwalk hd1 path' (by rw [h0]; exact hz) (by rw [h0]; exact hzx)
    hend hacts hinner S' hS' (fun k hk => hSmem k (hS'S hk))

/-! ### Token names -/

/-- A move carries its name to the effect. -/
lemma tokAt_succ_eff_of_move {r : Bool} {P₀ : Finset (Lit n)} {ss : List (Step n)} {k : ℕ}
    (hk : k < ss.length) (hs : ss[k].split = false) :
    tokAt r P₀ ss (k + 1) ss[k].act.eff = tokAt r P₀ ss k ss[k].act.pre := by
  simp [tokAt, hk, hs]

/-- **The birth of a name** (refreshing convention): at the first time `a` it is present, the name
is initial, the new copy of the split at `a - 1`, or the renamed staying copy of that split.  This
is the hypothesis `hbirth` of `clone_path`. -/
lemma tok_birth {P₀ : Finset (Lit n)} {ss : List (Step n)} {τ : Tok n} {a : ℕ} {la : Lit n}
    (ha : tokAt true P₀ ss a la = some τ) (hmin : ∀ t < a, ∀ l, tokAt true P₀ ss t l ≠ some τ)
    (l₀ : Lit n) :
    (a = 0 ∧ tokPos P₀ ss τ l₀ 0 ∈ P₀) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧
        ss[s].act.eff = tokPos P₀ ss τ l₀ a) ∨
      (∃ s, ∃ hs : s < ss.length, a = s + 1 ∧ ss[s].split = true ∧
        ss[s].act.pre = tokPos P₀ ss τ l₀ a) := by
  have hpa : tokPos P₀ ss τ l₀ a = la := tokPos_eq ha
  rcases a with _ | s
  · left
    refine ⟨rfl, ?_⟩
    rw [hpa]
    by_contra hl
    simp [tokAt, hl] at ha
  · right
    by_cases hs : s < ss.length
    · rcases tokAt_succ_cases hs ha with ⟨a1, a2, -⟩ | ⟨-, -, b3⟩ | ⟨-, c2, c3, -, -⟩ |
          ⟨-, -, -, d4⟩
      · exact Or.inl ⟨s, hs, rfl, a2, by rw [hpa, a1]⟩
      · exact absurd b3 (hmin s (by omega) _)
      · exact Or.inr ⟨s, hs, rfl, c3, by rw [hpa, c2]⟩
      · exact absurd d4 (hmin s (by omega) _)
    · simp only [tokAt, hs, dite_false] at ha
      exact absurd ha (hmin s (by omega) _)

open Classical in
/-- The moves made before time `t` by the token named `o` (refreshing names): the moves of a token
since its last split or its creation. -/
noncomputable def nameMoves (P₀ : Finset (Lit n)) (ss : List (Step n)) (o : Option (Tok n))
    (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun j => ∃ hj : j < ss.length, ss[j].split = false ∧
    tokAt true P₀ ss j ss[j].act.pre = o)

/-- **Isolation (Theorem H, part 1).**  In a shortest TG solution, a token that has made at least
`2n` moves since its last split (or creation) is isolated. -/
theorem isolated_of_old {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) {t : ℕ} (ht : t ≤ ss.length) {x : Lit n} {τ : Tok n}
    (hx : tokAt true P₀ ss t x = some τ) (hold : 2 * n ≤ (nameMoves P₀ ss (some τ) t).card) :
    Isolated T P₀ ss t x := by
  classical
  have hex : ∃ s, ∃ l, tokAt true P₀ ss s l = some τ := ⟨t, x, hx⟩
  obtain ⟨la, hla⟩ := Nat.find_spec hex
  have hmin : ∀ s < Nat.find hex, ∀ l, tokAt true P₀ ss s l ≠ some τ :=
    fun s hs l hl => Nat.find_min hex hs ⟨l, hl⟩
  have hat : Nat.find hex ≤ t := Nat.find_min' hex ⟨x, hx⟩
  have alive := tokAt_alive_between hla hx hat
  have hpt : tokPos P₀ ss τ x t = x := tokPos_eq hx
  have hiso := isolated_of_clone h hat ht (tokPos P₀ ss τ x) (tok_birth hla hmin x)
    (fun s hs h1 h2 => tokPos_walk hs (alive s h1 h2.le) (alive (s + 1) (by omega) (by omega)))
    (nameMoves P₀ ss (some τ) t) hold (by
      intro k hk
      simp only [nameMoves, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hkt, hkL, hks, hkτ⟩ := hk
      refine ⟨hkt, hkL, Or.inl ⟨?_, hks, (tokPos_eq hkτ).symm, (tokPos_eq ?_).symm⟩⟩
      · by_contra hlt
        push Not at hlt
        exact hmin k hlt _ hkτ
      · rw [tokAt_succ_eff_of_move hkL hks]; exact hkτ)
  rwa [hpt] at hiso

/-! ### Counting young moves -/

open Classical in
/-- The *young* moves: moves whose token has made fewer than `2n` moves since its last split (or
creation). -/
noncomputable def youngMoves (P₀ : Finset (Lit n)) (ss : List (Step n)) : Finset ℕ :=
  (Finset.range ss.length).filter (fun k => ∃ hk : k < ss.length, ss[k].split = false ∧
    (nameMoves P₀ ss (tokAt true P₀ ss k ss[k].act.pre) k).card < 2 * n)

/-- A later move of the same name has seen strictly more moves of that name. -/
lemma card_nameMoves_lt {P₀ : Finset (Lit n)} {ss : List (Step n)} {o : Option (Tok n)}
    {k k' : ℕ} (hkk' : k < k') (hk : k < ss.length) (hs : ss[k].split = false)
    (ho : tokAt true P₀ ss k ss[k].act.pre = o) :
    (nameMoves P₀ ss o k).card < (nameMoves P₀ ss o k').card := by
  classical
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨k, ?_, ?_⟩
  · intro j hj
    simp only [nameMoves, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, hj.2⟩
  · simp only [nameMoves, Finset.mem_filter, Finset.mem_range]
    exact ⟨hkk', hk, hs, ho⟩
  · simp [nameMoves]

/-- **Counting (Theorem H, part 2).**  In a shortest TG solution at most `4n²` moves are young. -/
theorem young_moves_le {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)}
    (h : IsShortest T P₀ ss) : (youngMoves P₀ ss).card ≤ 2 * n * (2 * n) := by
  classical
  have hrun := h.1.2
  let F : ℕ → Option (Tok n) × ℕ := fun k => if hk : k < ss.length then
      (tokAt true P₀ ss k ss[k].act.pre,
        (nameMoves P₀ ss (tokAt true P₀ ss k ss[k].act.pre) k).card)
    else (none, 0)
  have hmaps : ∀ k ∈ youngMoves P₀ ss,
      F k ∈ ((tokRange P₀ ss).erase none) ×ˢ Finset.range (2 * n) := by
    intro k hk
    simp only [youngMoves, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨-, hkL, -, hlt⟩ := hk
    simp only [F, hkL, dite_true, Finset.mem_product, Finset.mem_erase, Finset.mem_range]
    exact ⟨⟨tokAt_ne_none hrun k hkL.le _ (valid_conf hrun k hkL).2.1, tokAt_mem _ _ _ _⟩, hlt⟩
  have hinj : Set.InjOn F (youngMoves P₀ ss) := by
    intro k hk k' hk' heq
    replace hk := Finset.mem_coe.1 hk
    replace hk' := Finset.mem_coe.1 hk'
    simp only [youngMoves, Finset.mem_filter, Finset.mem_range] at hk hk'
    obtain ⟨-, hkL, hks, -⟩ := hk
    obtain ⟨-, hkL', hks', -⟩ := hk'
    simp only [F, hkL, hkL', dite_true, Prod.mk.injEq] at heq
    obtain ⟨htok, hcard⟩ := heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := card_nameMoves_lt hlt hkL hks htok
      rw [htok] at hcard
      omega
    · have := card_nameMoves_lt hlt hkL' hks' htok.symm
      rw [htok] at hcard this
      omega
  have hcard := Finset.card_le_card_of_injOn F
    (fun k hk => Finset.mem_coe.2 (hmaps k (Finset.mem_coe.1 hk))) hinj
  rw [Finset.card_product, Finset.card_range] at hcard
  have h1 := card_tokRange_le h
  have h2 : ((tokRange P₀ ss).erase none).card = (tokRange P₀ ss).card - 1 :=
    Finset.card_erase_of_mem (by simp [tokRange])
  calc (youngMoves P₀ ss).card ≤ ((tokRange P₀ ss).erase none).card * (2 * n) := hcard
    _ ≤ 2 * n * (2 * n) := Nat.mul_le_mul_right _ (by omega)

/-! ### Theorem H -/

open Classical in
/-- The moves whose token is not isolated when it moves. -/
noncomputable def nonIsolatedMoves (T : Task n) (P₀ : Finset (Lit n)) (ss : List (Step n)) :
    Finset ℕ :=
  (Finset.range ss.length).filter (fun k => ∃ hk : k < ss.length, ss[k].split = false ∧
    ¬ Isolated T P₀ ss k ss[k].act.pre)

/-- **Theorem H** (HANDOFF §24).  In a shortest TG solution every move that is not young (its
token has made at least `2n` moves since its last split or creation) is made by an isolated
token; at most `4n²` moves are young; hence at most `4n²` moves are made by non-isolated
tokens. -/
theorem theoremH {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss) :
    (∀ k (hk : k < ss.length), ss[k].split = false → k ∉ youngMoves P₀ ss →
      Isolated T P₀ ss k ss[k].act.pre) ∧
    (youngMoves P₀ ss).card ≤ 2 * n * (2 * n) ∧
    (nonIsolatedMoves T P₀ ss).card ≤ 2 * n * (2 * n) := by
  classical
  have hrun := h.1.2
  have hold : ∀ k (hk : k < ss.length), ss[k].split = false → k ∉ youngMoves P₀ ss →
      Isolated T P₀ ss k ss[k].act.pre := by
    intro k hk hs hy
    have hne := tokAt_ne_none (r := true) hrun k hk.le _ (valid_conf hrun k hk).2.1
    obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 hne
    refine isolated_of_old h hk.le hτ ?_
    rw [← hτ]
    by_contra hlt
    push Not at hlt
    exact hy (by
      simp only [youngMoves, Finset.mem_filter, Finset.mem_range]
      exact ⟨hk, hk, hs, hlt⟩)
  refine ⟨hold, young_moves_le h, le_trans (Finset.card_le_card ?_) (young_moves_le h)⟩
  intro k hk
  simp only [nonIsolatedMoves, Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨-, hkL, hks, hni⟩ := hk
  by_contra hy
  exact hni (hold k hkL hks hy)

end STRIPS.OneOne
