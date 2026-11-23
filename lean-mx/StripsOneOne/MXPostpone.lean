import StripsOneOne.MXResched
import StripsOneOne.MXTop

/-!
# The postponement lemma and the cut-vertex lemma (HANDOFF.md §34, §35, §42)

Setting: a cheapest run, a token `X`, and a *lap* of `X` at a state `hs`: `X` enters `hs` at step
`a₁` (stay `σ₁`), and again at step `a₂` (stay `σ₂`).  Deleting the lap means deleting `X`'s moves
in the steps `a₁ + 1, …, a₂`: the two stays merge, and `X` waits on `hs`.  The trace `G′` of the
result is the dependency relation `Dep` restricted to the kept steps (`keptDep`).

**Window deletions as reschedulings.**  `winKept` is the set of kept steps when the tokens of `K`
lose their moves inside windows `[T₀ z, R z)` that end where they start.  The conditions `hpos` and
`hend` of `resched_run` hold automatically (`winKept_hpos`, `winKept_end`), and the only
merged-stay conflicts are kept moves into the twin of a parked state.  `window_postpone`: if each
conflict is resolved by an extra order edge to a kept move of the parked token, and no kept
`Dep`-path leads from a target of an extra edge back to a source of one, no move was deleted.

**Postponement lemma (B).**  Let `u` own the twin `q` of `hs`.  The only conflicts of a lap
deletion are `u`'s entries into `q` during the lap.  Postpone them after `X`'s next departure `d`
(the edge `dep(σ₂) → arr(ρ)`).  So in a cheapest run every lap carries a *support path*: some entry
`b` of `u` into `q` during the lap has a kept `Dep`-path `b ⇝ d` (`lap_support`,
`lap_support_stays`).  Between consecutive entries of `X` the entry `ρ` of `u` is unique
(`lap_partner`, twin alternation), and `postpone_lap` is the paper's form: if `G′` has no path
`arr(ρ) ⇝ dep(σ₂)`, the run is not cheapest.

**Preponement (A) is not expressible with `resched_run`.**  Both `arr(σ₁) = a₁` and `arr(ρ) = b`
are kept, and `Dep a₁ b` holds (`X` enters `hs`, later `u` enters its twin).  So every admissible
new order has `a₁` before `b`, and `u`'s stay at `q` can only move after `X`'s merged stay.  (A)
needs the reverse.  It is (B) for the time-reversed run (`isShortest_rev`), but `Dep` is not
time-symmetric (arrival-arrival edges become departure-departure edges), so the hypothesis of (A)
in terms of the original trace needs a path translation, which is not done here.

**Cut-vertex lemma.**  Let `d` be `X`'s first move after `a₂`, from `hs` to `h′`, and `w` the owner
of the twin of `h′`.  A support path `b ⇝ d` uses no event of `X`: its inner steps lie strictly
between `a₁` and `d`, where `X` has no kept moves.  Consecutive steps of the path belong to the same
token or to tokens joined by a twin pair, and the last one belongs to `w`.  So `u` and `w` are
connected in the token graph minus `X` (`lap_connects`, `lap_connects_of_shortest`).  Hence:
* `cut_vertex_depart`: if a set `S` of tokens touches the rest only through `X`, the twin of `hs`
  is owned in `S` and the twin of `h′` is not (or `h′` is untwinned), then `X` cannot enter `hs`
  twice and then, at its next move, leave it towards `h′`;
* `cut_vertex_once`: if every arc out of `hs` is separating in this sense, `X` never moves again
  after its second entry into `hs`;
* `cut_vertex_enter` (the mirror case, from `sep_no_return`): if every arc into `hs` is
  separating, `X` enters `hs` at most once.

**Interpretation.**  Pure deletion (`window_delete`) needs the parked state to be free during the
whole window, so the separated side blocks the deletion.  Rescheduling lets the separated side
wait: `u`'s visit to `q` is moved after `X`'s departure.  This is why rescheduled lap deletions
remove the laps of cut-vertex doublers (the doubler chains of §34).
-/

namespace MX

variable {k m : ℕ}

/-! ### Window deletions as reschedulings -/

open Classical in
/-- The kept steps of a window deletion: all steps before `L` except the moves of the tokens
`z ∈ K` inside their windows `[T₀ z, R z)`. -/
noncomputable def winKept (K : Finset (Fin k)) (T₀ R : Fin k → ℕ)
    (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun t => ∀ i s, o t = some (i, s) → ¬ (i ∈ K ∧ T₀ i ≤ t ∧ t < R i))

lemma mem_winKept {K : Finset (Fin k)} {T₀ R : Fin k → ℕ} {o : ℕ → Option (Fin k × Fin m)}
    {L t : ℕ} : t ∈ winKept K T₀ R o L ↔
      t < L ∧ ∀ i s, o t = some (i, s) → ¬ (i ∈ K ∧ T₀ i ≤ t ∧ t < R i) := by
  unfold winKept
  rw [Finset.mem_filter, Finset.mem_range]

/-- The dependency relation between kept steps (the trace after the deletion). -/
def keptDep (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m))
    (S : Finset ℕ) (a b : ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ Dep I conf o a b

lemma filter_lt_add_one (S : Finset ℕ) (t : ℕ) :
    S.filter (· < t + 1) = if t ∈ S then insert t (S.filter (· < t)) else S.filter (· < t) := by
  ext u
  split_ifs with ht
  · simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hu, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
      · exact Or.inr ⟨hu, hlt⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hu, hlt⟩)
      · exact ⟨ht, Nat.lt_succ_self _⟩
      · exact ⟨hu, by omega⟩
  · simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, hlt⟩
      refine ⟨hu, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
      · exact hlt
      · exact absurd hu ht
    · rintro ⟨hu, hlt⟩; exact ⟨hu, by omega⟩

/-- Outside the interior of its window a token is where the run has it. -/
lemma pconf_of_not_inside {K : Finset (Fin k)} {T₀ R : Fin k → ℕ} {conf : ℕ → Conf k m}
    (hwin : ∀ z ∈ K, conf (R z) z = conf (T₀ z) z) {z : Fin k} {t : ℕ}
    (h : ¬ (z ∈ K ∧ T₀ z < t ∧ t < R z)) : pconf K T₀ R conf t z = conf t z := by
  unfold pconf Parked
  split_ifs with hp
  · obtain ⟨hK, h1, h2⟩ := hp
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · rw [e]
    · have ht : t = R z := by
        by_contra hne; exact h ⟨hK, e, by omega⟩
      rw [ht, hwin z hK]
  · rfl

/-- Inside its window a token is parked. -/
lemma pconf_of_inside {K : Finset (Fin k)} {T₀ R : Fin k → ℕ} {conf : ℕ → Conf k m} {z : Fin k}
    {t : ℕ} (hz : z ∈ K) (h1 : T₀ z ≤ t) (h2 : t ≤ R z) :
    pconf K T₀ R conf t z = conf (T₀ z) z := by
  unfold pconf Parked
  split_ifs with hp
  · rfl
  · exact absurd ⟨hz, h1, h2⟩ hp

/-- After the kept steps before `t`, every token is where the window deletion has it. -/
theorem posAfter_winKept {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {K : Finset (Fin k)} {T₀ R : Fin k → ℕ}
    (hwin : ∀ z ∈ K, conf (R z) z = conf (T₀ z) z) :
    ∀ t ≤ L, posAfter conf o ((winKept K T₀ R o L).filter (· < t)) = pconf K T₀ R conf t := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    rw [show (winKept K T₀ R o L).filter (· < 0) = ∅ by ext; simp, posAfter_empty]
    funext z
    exact (pconf_of_not_inside hwin (fun hc => by omega)).symm
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    have hstep := h t (by omega)
    rw [filter_lt_add_one]
    cases hot : o t with
    | none =>
      rw [hot] at hstep
      have e : posAfter conf o (if t ∈ winKept K T₀ R o L then
            insert t ((winKept K T₀ R o L).filter (· < t))
          else (winKept K T₀ R o L).filter (· < t)) =
          posAfter conf o ((winKept K T₀ R o L).filter (· < t)) := by
        split_ifs
        · exact posAfter_insert_none hot
        · rfl
      rw [e, ih]
      funext z
      exact (pconf_stay hwin (congrFun hstep z)).symm
    | some p =>
      obtain ⟨i, s⟩ := p
      rw [hot] at hstep
      by_cases hin : i ∈ K ∧ T₀ i ≤ t ∧ t < R i
      · -- a deleted move
        have htS : t ∉ winKept K T₀ R o L := fun htS => (mem_winKept.1 htS).2 i s hot hin
        simp only [htS, ite_false]
        rw [ih]
        funext z
        by_cases hzi : z = i
        · rw [hzi, pconf_of_inside hin.1 hin.2.1 (by omega),
            pconf_of_inside hin.1 (by omega) (by omega)]
        · exact (pconf_stay hwin (by rw [hstep.2, Function.update_of_ne hzi])).symm
      · -- a kept move
        have htS : t ∈ winKept K T₀ R o L := by
          refine mem_winKept.2 ⟨by omega, fun i' s' hot' => ?_⟩
          rw [hot] at hot'
          have e1 : i = i' := (Prod.mk.inj (Option.some_inj.1 hot')).1
          rw [← e1]; exact hin
        simp only [htS, ite_true]
        funext z
        by_cases hzi : z = i
        · rw [hzi, posAfter_insert_last h (by omega) hot (fun u hu => by
              simp only [movesIn, Finset.mem_filter] at hu; exact hu.1.2),
            pconf_of_not_inside hwin (fun hc => hin ⟨hc.1, by omega, by omega⟩), hstep.2,
            Function.update_self]
        · rw [posAfter_congr (movesIn_insert_other hot hzi), congrFun ih z]
          exact (pconf_stay hwin (by rw [hstep.2, Function.update_of_ne hzi])).symm

/-- Condition `hpos` of `resched_run` holds for window deletions. -/
lemma winKept_hpos {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {K : Finset (Fin k)} {T₀ R : Fin k → ℕ}
    (hwin : ∀ z ∈ K, conf (R z) z = conf (T₀ z) z) :
    ∀ t ∈ winKept K T₀ R o L, ∀ i s, o t = some (i, s) →
      conf t i = posAfter conf o ((winKept K T₀ R o L).filter (· < t)) i := by
  intro t ht i s hot
  have ht' := mem_winKept.1 ht
  rw [posAfter_winKept h hwin t ht'.1.le,
    pconf_of_not_inside hwin (fun hc => ht'.2 i s hot ⟨hc.1, hc.2.1.le, hc.2.2⟩)]

/-- Condition `hend` of `resched_cost` holds for window deletions. -/
lemma winKept_end {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) {K : Finset (Fin k)} {T₀ R : Fin k → ℕ}
    (hwin : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T₀ z) z) :
    posAfter conf o (winKept K T₀ R o L) = conf L := by
  have hw : ∀ z ∈ K, conf (R z) z = conf (T₀ z) z := fun z hz => (hwin z hz).2
  have e : (winKept K T₀ R o L).filter (· < L) = winKept K T₀ R o L := by
    ext t
    simp only [Finset.mem_filter]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', (mem_winKept.1 h').1⟩⟩
  rw [← e, posAfter_winKept h hw L le_rfl]
  funext z
  exact pconf_of_not_inside hw (fun hc => by have := (hwin z hc.1).1; omega)

/-- **Window postponement.**  In a cheapest run, delete the moves of the tokens `z ∈ K` inside
windows `[T₀ z, R z)` that end where they start.  Resolve every conflict (a kept move into the twin
of a parked state) by an extra order edge `E` to a kept move of the parked token on the other side.
If no kept `Dep`-path leads from a target of an extra edge back to a source of one, then no move
was deleted. -/
theorem window_postpone {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsShortest I conf o L) (K : Finset (Fin k)) (T₀ R : Fin k → ℕ)
    (hwin : ∀ z ∈ K, R z ≤ L ∧ conf (R z) z = conf (T₀ z) z) (E : ℕ → ℕ → Prop)
    (hE : ∀ c t, E c t → ∀ c' t', E c' t' →
      ¬ Relation.ReflTransGen (keptDep I conf o (winKept K T₀ R o L)) t c')
    (hfree : ∀ t < L, ∀ i s, o t = some (i, s) → ¬ (i ∈ K ∧ T₀ i ≤ t ∧ t < R i) →
      ∀ z ∈ K, z ≠ i → T₀ z ≤ t → t < R z → I.twin s = some (conf (T₀ z) z) →
      (∃ t' ∈ winKept K T₀ R o L, t' < t ∧ (∃ s', o t' = some (z, s')) ∧ E t t') ∨
      (∃ t' ∈ winKept K T₀ R o L, t < t' ∧ (∃ s', o t' = some (z, s')) ∧ E t' t))
    {t₀ : ℕ} (ht₀ : t₀ < L) {i₀ : Fin k} {s₀ : Fin m} (hot₀ : o t₀ = some (i₀, s₀))
    (hin₀ : i₀ ∈ K ∧ T₀ i₀ ≤ t₀ ∧ t₀ < R i₀) : False := by
  have hw : ∀ z ∈ K, conf (R z) z = conf (T₀ z) z := fun z hz => (hwin z hz).2
  refine resched_postpone h (S := winKept K T₀ R o L) (fun t ht => (mem_winKept.1 ht).1) E hE
    (winKept_hpos h.1 hw) (fun t ht i s hot j hji htw => ?_) (winKept_end h.1 hwin) ht₀
    (fun ht => (mem_winKept.1 ht).2 i₀ s₀ hot₀ hin₀) (by rw [hot₀]; exact Option.some_ne_none _)
  have ht' := mem_winKept.1 ht
  rw [posAfter_winKept h.1 hw t ht'.1.le] at htw
  by_cases hj : j ∈ K ∧ T₀ j ≤ t ∧ t < R j
  · rw [pconf_of_inside hj.1 hj.2.1 hj.2.2.le] at htw
    exact hfree t ht'.1 i s hot (ht'.2 i s hot) j hj.1 hji hj.2.1 hj.2.2 htw
  · rw [pconf_of_not_inside hw (fun hc => hj ⟨hc.1, hc.2.1.le, hc.2.2⟩)] at htw
    have hmv := h.1 t ht'.1
    rw [hot] at hmv
    exact absurd htw (hmv.1.2.2 j hji)

/-! ### Laps and the postponement lemma (B) -/

/-- The kept steps of a lap deletion: `X` loses its moves in the window `[T₁, T₂)`. -/
noncomputable def lapKept (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (X : Fin k) (T₁ T₂ : ℕ) :
    Finset ℕ :=
  winKept {X} (fun _ => T₁) (fun _ => T₂) o L

lemma mem_lapKept {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} {X : Fin k} {T₁ T₂ t : ℕ} :
    t ∈ lapKept o L X T₁ T₂ ↔ t < L ∧ ¬ (T₁ ≤ t ∧ t < T₂ ∧ ∃ s, o t = some (X, s)) := by
  unfold lapKept
  rw [mem_winKept]
  constructor
  · rintro ⟨htL, hno⟩
    refine ⟨htL, fun ⟨h1, h2, s, hot⟩ => hno X s hot ⟨Finset.mem_singleton_self X, h1, h2⟩⟩
  · rintro ⟨htL, hno⟩
    refine ⟨htL, fun i s hot ⟨hi, h1, h2⟩ => hno ⟨h1, h2, s, ?_⟩⟩
    rw [hot, Finset.mem_singleton.1 hi]

/-- **Every lap carries a support path (B).**  In a cheapest run, let `X` be on `hs` at times `T₁`
and `T₂`, with a move in `[T₁, T₂)`, and let `d ≥ T₂` be a later move of `X` (typically its first
one: the departure of the merged stay).  Then the twin `q` of `hs` is owned by another token `u`,
and some entry `b` of `u` into `q` in `[T₁, T₂)` has a `Dep`-path to `d` through kept steps.
Otherwise postponing all these entries after `d` would make the lap deletable. -/
theorem lap_support {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {X : Fin k}
    {hs : Fin m} {T₁ T₂ : ℕ} (h₁ : conf T₁ X = hs) (h₂ : conf T₂ X = hs)
    {t₀ : ℕ} (ht₀ : T₁ ≤ t₀ ∧ t₀ < T₂) {s₀ : Fin m} (hot₀ : o t₀ = some (X, s₀))
    {d : ℕ} (hd : T₂ ≤ d) (hdL : d < L) {h' : Fin m} (hod : o d = some (X, h')) :
    ∃ q b, I.twin hs = some q ∧ I.owner q ≠ X ∧ T₁ ≤ b ∧ b < T₂ ∧ o b = some (I.owner q, q) ∧
      Relation.TransGen (keptDep I conf o (lapKept o L X T₁ T₂)) b d := by
  by_contra hno
  refine window_postpone h {X} (fun _ => T₁) (fun _ => T₂) ?_
    (fun c t => c = d ∧ ∃ q, I.twin hs = some q ∧ I.owner q ≠ X ∧ T₁ ≤ t ∧ t < T₂ ∧
      o t = some (I.owner q, q)) ?_ ?_ (t₀ := t₀) (by omega) hot₀
    ⟨Finset.mem_singleton_self X, ht₀.1, ht₀.2⟩
  · intro z hz
    rw [Finset.mem_singleton.1 hz]
    exact ⟨by omega, by rw [h₁, h₂]⟩
  · intro c t hct c' t' hct' hp
    obtain ⟨-, q, hq, hqX, h1, h2, hob⟩ := hct
    rw [hct'.1] at hp
    have hp' : Relation.TransGen (keptDep I conf o (lapKept o L X T₁ T₂)) t d :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 hp).resolve_left (by intro e; omega)
    exact hno ⟨q, t, hq, hqX, h1, h2, hob, hp'⟩
  · intro t ht i s hot _ z hz hzi h1 h2 htw
    have hzX : z = X := Finset.mem_singleton.1 hz
    have h1' : T₁ ≤ t := h1
    have h2' : t < T₂ := h2
    have htw' : I.twin s = some (conf T₁ z) := htw
    rw [hzX, h₁] at htw'
    have hmv := h.1 t ht
    rw [hot] at hmv
    have hown : I.owner s = i := hmv.1.2.1
    have hiX : i ≠ X := fun e => hzi (hzX.trans e.symm)
    refine Or.inr ⟨d, mem_winKept.2 ⟨hdL, fun i' s' _ hin => ?_⟩, by omega,
      ⟨h', by rw [hzX]; exact hod⟩, rfl, s, hI _ _ htw', by rw [hown]; exact hiX, h1', h2',
      by rw [hown]; exact hot⟩
    have : d < T₂ := hin.2.2
    omega

/-- **Support path of a lap between two stays (B).**  `X` enters `hs` at `a₁` and again at `a₂`,
and moves again at `d > a₂`.  Then the owner `u` of the twin `q` of `hs` enters `q` at some step
`b` strictly between `a₁` and `a₂`, with a kept `Dep`-path `b ⇝ d` after deleting the lap. -/
theorem lap_support_stays {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {X : Fin k}
    {hs : Fin m} {a₁ a₂ d : ℕ} (ha : a₁ < a₂) (ho₁ : o a₁ = some (X, hs))
    (ho₂ : o a₂ = some (X, hs)) (had : a₂ < d) (hdL : d < L) {h' : Fin m}
    (hod : o d = some (X, h')) :
    ∃ q b, I.twin hs = some q ∧ I.owner q ≠ X ∧ a₁ < b ∧ b < a₂ ∧ o b = some (I.owner q, q) ∧
      Relation.TransGen (keptDep I conf o (lapKept o L X (a₁ + 1) (a₂ + 1))) b d := by
  have hc : ∀ a, a < L → o a = some (X, hs) → conf (a + 1) X = hs := by
    intro a haL hoa
    have := h.1 a haL
    rw [hoa] at this
    rw [this.2, Function.update_self]
  obtain ⟨q, b, hq, hqX, h1, h2, hob, hp⟩ := lap_support hI h (hc a₁ (by omega) ho₁)
    (hc a₂ (by omega) ho₂) (t₀ := a₂) ⟨by omega, by omega⟩ ho₂ (by omega) hdL hod
  refine ⟨q, b, hq, hqX, by omega, ?_, hob, hp⟩
  rcases Nat.lt_or_ge b a₂ with hb | hb
  · exact hb
  · have e : b = a₂ := by omega
    rw [e, ho₂] at hob
    exact absurd (Prod.ext_iff.1 (Option.some_inj.1 hob)).1.symm hqX

/-- **The partner stay.**  Between two consecutive entries of `X` into `hs`, the owner of the twin
`q` of `hs` enters `q` exactly once (strict twin alternation). -/
theorem lap_partner {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {X : Fin k}
    {hs q : Fin m} (hq : I.twin hs = some q) (hqX : I.owner q ≠ X) {a₁ a₂ : ℕ} (ha : a₁ < a₂)
    (ha₂ : a₂ < L) (ho₁ : o a₁ = some (X, hs)) (ho₂ : o a₂ = some (X, hs))
    (hnext : ∀ t, a₁ < t → t < a₂ → o t ≠ some (X, hs)) :
    ∃ b, a₁ < b ∧ b < a₂ ∧ o b = some (I.owner q, q) ∧
      ∀ b', a₁ < b' → b' < a₂ → o b' = some (I.owner q, q) → b' = b := by
  have hown : I.owner hs = X := by
    have := h.1 a₁ (by omega)
    rw [ho₁] at this
    exact this.1.2.1
  obtain ⟨b, h1, h2, hob⟩ := twin_between hI h hq rfl hqX ha ha₂ ho₁ ho₂
  refine ⟨b, h1, h2, hob, fun b' h1' h2' hob' => ?_⟩
  have hqs : I.twin q = some hs := hI _ _ hq
  rcases lt_trichotomy b' b with hlt | heq | hgt
  · obtain ⟨t, ht1, ht2, hot⟩ := twin_between hI h hqs hown (Ne.symm hqX) hlt (by omega) hob' hob
    exact absurd hot (hnext t (by omega) (by omega))
  · exact heq
  · obtain ⟨t, ht1, ht2, hot⟩ := twin_between hI h hqs hown (Ne.symm hqX) hgt (by omega) hob hob'
    exact absurd hot (hnext t (by omega) (by omega))

/-- **The postponement lemma (B), paper form.**  In a cheapest run, let `X` enter `hs` at `a₁`
and next at `a₂` (stays `σ₁`, `σ₂`), let `b` be the entry of the owner of the twin `q` of `hs`
into `q` between them (`arr ρ`), and let `d > a₂` be a move of `X` (e.g. `dep σ₂`).  If the trace
after deleting the lap has no path `b ⇝ d`, the run is not cheapest: postpone `ρ` after `d`. -/
theorem postpone_lap {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L) {X : Fin k}
    {hs q : Fin m} (hq : I.twin hs = some q) {a₁ a₂ d : ℕ} (ha : a₁ < a₂)
    (ho₁ : o a₁ = some (X, hs)) (ho₂ : o a₂ = some (X, hs))
    (hnext : ∀ t, a₁ < t → t < a₂ → o t ≠ some (X, hs))
    {b : ℕ} (hb₁ : a₁ < b) (hb₂ : b < a₂) (hob : o b = some (I.owner q, q))
    (had : a₂ < d) (hdL : d < L) {h' : Fin m} (hod : o d = some (X, h'))
    (hno : ¬ Relation.ReflTransGen (keptDep I conf o (lapKept o L X (a₁ + 1) (a₂ + 1))) b d) :
    False := by
  obtain ⟨q', b', hq', hqX, h1, h2, hob', hp⟩ := lap_support_stays hI h ha ho₁ ho₂ had hdL hod
  have e : q' = q := Option.some_inj.1 (hq'.symm.trans hq)
  rw [e] at hqX hob'
  obtain ⟨_, _, _, _, huniq⟩ := lap_partner hI h hq hqX ha (by omega) ho₁ ho₂ hnext
  have hbb : b' = b := (huniq b' h1 h2 hob').trans (huniq b hb₁ hb₂ hob).symm
  rw [hbb] at hp
  exact hno hp.to_reflTransGen

/-! ### The cut-vertex lemma -/

/-- Adjacency in the token graph without `X`: a twin pair joins `z` and `z'`, and neither is `X`. -/
def AdjOff (I : Inst k m) (X z z' : Fin k) : Prop :=
  z ≠ X ∧ z' ≠ X ∧ ∃ s s', I.twin s = some s' ∧ I.owner s = z ∧ I.owner s' = z'

lemma keptDep_le {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {S : Finset ℕ} {a b : ℕ} (hp : Relation.ReflTransGen (keptDep I conf o S) a b) : a ≤ b := by
  induction hp with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans ih hs.2.2.1.le

/-- **A support path avoids `X`.**  Start a kept `Dep`-path at a move `b ≥ T₁` of a token
`u ≠ X`.  Up to `X`'s first move `d` after the window, every step of it is a move of a token
`≠ X`, reached from `u` in the token graph without `X`. -/
lemma lap_walk {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {X : Fin k} {T₁ T₂ d : ℕ}
    (hstay : ∀ t, T₂ ≤ t → t < d → ∀ s, o t ≠ some (X, s))
    {b : ℕ} (hb : T₁ ≤ b) {u : Fin k} {q : Fin m} (hob : o b = some (u, q)) (huX : u ≠ X) :
    ∀ x, Relation.ReflTransGen (keptDep I conf o (lapKept o L X T₁ T₂)) b x → x < d →
      ∃ z s, o x = some (z, s) ∧ z ≠ X ∧ Relation.ReflTransGen (AdjOff I X) u z := by
  intro x hp
  induction hp with
  | refl => intro _; exact ⟨u, q, hob, huX, Relation.ReflTransGen.refl⟩
  | @tail y w hpy hyw ih =>
    intro hwd
    obtain ⟨_, hwS, hlt, i, s, i', s', hoy, how, hor⟩ := hyw
    obtain ⟨z, sz, hoz, hzX, hwalk⟩ := ih (by omega)
    have hzs := Option.some_inj.1 (hoz.symm.trans hoy)
    have hzi : i = z := (Prod.ext_iff.1 hzs).1.symm
    have hszs : s = sz := (Prod.ext_iff.1 hzs).2.symm
    rw [hzi, hszs] at hor
    have hby := keptDep_le hpy
    have hwL : w < L := (mem_lapKept.1 hwS).1
    have hi'X : i' ≠ X := by
      intro e
      rw [e] at how
      rcases Nat.lt_or_ge w T₂ with h2 | h2
      · exact (mem_lapKept.1 hwS).2 ⟨by omega, h2, s', how⟩
      · exact hstay w h2 hwd s' how
    refine ⟨i', s', how, hi'X, ?_⟩
    have hmy := h y (by omega)
    rw [hoz] at hmy
    have hmw := h w hwL
    rw [how] at hmw
    rcases hor with e | e | e
    · rw [← e]; exact hwalk
    · exact hwalk.tail ⟨hzX, hi'X, conf y z, s', hI _ _ e, hown y (by omega) z, hmw.1.2.1⟩
    · exact hwalk.tail ⟨hzX, hi'X, sz, s', e, hmy.1.2.1, hmw.1.2.1⟩

/-- **A support path connects the partners.**  If the kept `Dep`-path runs from an entry `b ≥ T₁`
of `u ≠ X` to `X`'s first move `d` after the window, from `hs` to `h′`, then `h′` has a twin, and
its owner `w` is connected to `u` in the token graph without `X`. -/
theorem lap_connects {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsRun I conf o L)
    (hown : ∀ t ≤ L, ∀ z, I.owner (conf t z) = z) {X : Fin k} {T₁ T₂ d : ℕ}
    (hstay : ∀ t, T₂ ≤ t → t < d → ∀ s, o t ≠ some (X, s)) {h' : Fin m}
    (hod : o d = some (X, h')) {b : ℕ} (hb : T₁ ≤ b) {u : Fin k} {q : Fin m}
    (hob : o b = some (u, q)) (huX : u ≠ X)
    (hp : Relation.TransGen (keptDep I conf o (lapKept o L X T₁ T₂)) b d) :
    ∃ q', I.twin h' = some q' ∧ Relation.ReflTransGen (AdjOff I X) u (I.owner q') := by
  obtain ⟨y, hpy, hyd⟩ := Relation.TransGen.tail'_iff.1 hp
  obtain ⟨_, hdS, hlt, i, s, i', s', hoy, hod', hor⟩ := hyd
  obtain ⟨z, sz, hoz, hzX, hwalk⟩ := lap_walk hI h hown hstay hb hob huX y hpy hlt
  have hzs := Option.some_inj.1 (hoz.symm.trans hoy)
  have hzi : i = z := (Prod.ext_iff.1 hzs).1.symm
  have hszs : s = sz := (Prod.ext_iff.1 hzs).2.symm
  have hds := Option.some_inj.1 (hod.symm.trans hod')
  have hi' : i' = X := (Prod.ext_iff.1 hds).1.symm
  have hs' : s' = h' := (Prod.ext_iff.1 hds).2.symm
  rw [hzi, hszs, hi', hs'] at hor
  have hdL : d < L := (mem_lapKept.1 hdS).1
  have hmy := h y (by omega)
  rw [hoz] at hmy
  rcases hor with e | e | e
  · exact absurd e hzX
  · exact ⟨conf y z, e, by rw [hown y (by omega) z]; exact hwalk⟩
  · exact ⟨sz, hI _ _ e, by rw [hmy.1.2.1]; exact hwalk⟩

/-- **Cut-vertex lemma, connectivity form.**  In a cheapest run, let `X` enter `hs` at `a₁` and
again at `a₂`, and leave it at its next move `d`, towards `h′`.  Then `hs` and `h′` have twins `q`
and `q′`, and their owners are connected in the token graph without `X`. -/
theorem lap_connects_of_shortest {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) {X : Fin k} {hs h' : Fin m} {a₁ a₂ d : ℕ}
    (ha : a₁ < a₂) (ho₁ : o a₁ = some (X, hs)) (ho₂ : o a₂ = some (X, hs)) (had : a₂ < d)
    (hdL : d < L) (hod : o d = some (X, h'))
    (hstay : ∀ t, a₂ < t → t < d → ∀ s, o t ≠ some (X, s)) :
    ∃ q q', I.twin hs = some q ∧ I.twin h' = some q' ∧
      Relation.ReflTransGen (AdjOff I X) (I.owner q) (I.owner q') := by
  obtain ⟨q, b, hq, hqX, h1, _, hob, hp⟩ := lap_support_stays hI h ha ho₁ ho₂ had hdL hod
  obtain ⟨q', hq', hw⟩ := lap_connects hI h.1 (owner_conf h.1 hown) (T₁ := a₁ + 1)
    (T₂ := a₂ + 1) (fun t ht1 ht2 s => hstay t (by omega) ht2 s) hod (b := b) (by omega) hob hqX
    hp
  exact ⟨q, q', hq, hq', hw⟩

/-- A walk in the token graph without `X` does not leave a set of tokens that touches the rest
only through `X`. -/
lemma adjOff_closed {I : Inst k m} {X : Fin k} {S : Finset (Fin k)}
    (hS : ∀ s s', I.twin s = some s' → I.owner s ∈ S → I.owner s' ∈ S ∨ I.owner s' = X)
    {u w : Fin k} (hu : u ∈ S) (hw : Relation.ReflTransGen (AdjOff I X) u w) : w ∈ S := by
  induction hw with
  | refl => exact hu
  | tail _ hadj ih =>
    obtain ⟨_, hz'X, s, s', htw, hos, hos'⟩ := hadj
    rcases hS s s' htw (by rw [hos]; exact ih) with h1 | h1
    · rw [hos'] at h1; exact h1
    · exact absurd (hos'.symm.trans h1) hz'X

/-- **Cut-vertex lemma (B side).**  Let the tokens of `S` touch the rest only through `X`, let the
twin of `hs` be owned in `S`, and the twin of `h′` (if any) outside `S`.  In a cheapest run, `X`
cannot enter `hs` at `a₁` and `a₂` and then, at its next move `d`, leave it towards `h′`. -/
theorem cut_vertex_depart {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (S : Finset (Fin k)) {X : Fin k}
    (hS : ∀ s s', I.twin s = some s' → I.owner s ∈ S → I.owner s' ∈ S ∨ I.owner s' = X)
    {hs h' : Fin m} (hh : ∀ q, I.twin hs = some q → I.owner q ∈ S)
    (hh' : ∀ q', I.twin h' = some q' → I.owner q' ∉ S) {a₁ a₂ d : ℕ}
    (ha : a₁ < a₂) (ho₁ : o a₁ = some (X, hs)) (ho₂ : o a₂ = some (X, hs)) (had : a₂ < d)
    (hdL : d < L) (hod : o d = some (X, h'))
    (hstay : ∀ t, a₂ < t → t < d → ∀ s, o t ≠ some (X, s)) : False := by
  obtain ⟨q, q', hq, hq', hw⟩ := lap_connects_of_shortest hI h hown ha ho₁ ho₂ had hdL hod hstay
  exact hh' q' hq' (adjOff_closed hS (hh q hq) hw)

/-- **Cut-vertex corollary (separating exits).**  If every arc out of `hs` leads to a state whose
twin (if any) is not owned in `S`, while the twin of `hs` is owned in `S`, then in a cheapest run
`X` does not move after its second entry into `hs`.  So `X` enters `hs` at most once, apart from a
final entry. -/
theorem cut_vertex_once {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (S : Finset (Fin k)) {X : Fin k}
    (hS : ∀ s s', I.twin s = some s' → I.owner s ∈ S → I.owner s' ∈ S ∨ I.owner s' = X)
    {hs : Fin m} (hh : ∀ q, I.twin hs = some q → I.owner q ∈ S)
    (hout : ∀ h', I.edge hs h' → ∀ q', I.twin h' = some q' → I.owner q' ∉ S)
    {a₁ a₂ : ℕ} (ha : a₁ < a₂) (ho₁ : o a₁ = some (X, hs)) (ho₂ : o a₂ = some (X, hs)) :
    ∀ t, a₂ < t → t < L → ∀ s, o t ≠ some (X, s) := by
  classical
  intro t ht htL s hot
  have hex : ∃ d, a₂ < d ∧ d < L ∧ ∃ s, o d = some (X, s) := ⟨t, ht, htL, s, hot⟩
  obtain ⟨had, hdL, h', hod⟩ := Nat.find_spec hex
  have hstay : ∀ t, a₂ < t → t < Nat.find hex → ∀ s, o t ≠ some (X, s) :=
    fun t h1 h2 s hot' => Nat.find_min hex h2 ⟨h1, by omega, s, hot'⟩
  have hconf : conf (Nat.find hex) X = hs := by
    rw [conf_const h.1 (z := X) (a := a₂ + 1) (b := Nat.find hex) (by omega) hdL.le
      (fun t h1 h2 s => hstay t (by omega) h2 s)]
    have hm := h.1 a₂ (by omega)
    rw [ho₂] at hm
    rw [hm.2, Function.update_self]
  have hm := h.1 (Nat.find hex) hdL
  rw [hod] at hm
  have hedge : I.edge hs h' := by rw [← hconf]; exact hm.1.1
  exact cut_vertex_depart hI h hown S hS hh (hout h' hedge) ha ho₁ ho₂ had hdL hod hstay

/-- **Cut-vertex corollary (separating entries, the mirror case).**  If every arc into `hs` comes
from a state whose twin (if any) is not owned in `S` (`X ∉ S`), while the twin of `hs` is owned in
`S`, then in a cheapest run `X` enters `hs` at most once.  This is the preponement side (A); it
follows from the separating-arc lemma `sep_no_return`. -/
theorem cut_vertex_enter {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    {o : ℕ → Option (Fin k × Fin m)} {L : ℕ} (h : IsShortest I conf o L)
    (hown : ∀ j, I.owner (conf 0 j) = j) (S : Finset (Fin k)) {X : Fin k} (hX : X ∉ S)
    (hS : ∀ s s', I.twin s = some s' → I.owner s ∈ S → I.owner s' ∈ S ∨ I.owner s' = X)
    {hs : Fin m} (hh : ∀ q, I.twin hs = some q → I.owner q ∈ S)
    (hin : ∀ g, I.edge g hs → ∀ q, I.twin g = some q → I.owner q ∉ S)
    {a₁ a₂ : ℕ} (ha : a₁ < a₂) (ha₂ : a₂ < L) (ho₁ : o a₁ = some (X, hs)) :
    o a₂ ≠ some (X, hs) := by
  have hm := h.1 a₁ (by omega)
  rw [ho₁] at hm
  exact sep_no_return h hown hI S X hX hS ha ha₂ ho₁ (hin _ hm.1.1) hh

end MX
