/-
  **THE WINDOW BOUND OF ADDENDUM 114 IS A THEOREM** — the prose step is gone
  (swarm smw7s0noz, member m7; addendum 179).

      window_shorten :  classes pairwise VARIABLE-DISJOINT; every step of pi has BOTH literals in
                        ONE class of C; T.Valid s pi; every class has <= c variables
                        ==>  exists pi' with  |pi'| <= |C| * 2^c,
                                              T.Valid s pi',
                                              and run s pi' = run s pi on EVERY variable of EVERY class
      minLen_le_card_mul_two_pow       :  minLen T <= |C| * 2^c   (actions and goals inside the classes)
      minLen_le_card_mul_two_pow_fin   :  the same for the tree's `Witness.minLen` on `Fin n`
      minLen_le_two_pow_card           :  one class  ->  minLen <= 2^|C|   (at C = univ: `Bounds.minLen_le_two_pow`)

  Stated over an ARBITRARY variable type with NO SCC, token-game, rank or potential machinery, so it is
  independent of the rest of the tree and freely reusable.  The conjunct `run s pi' = run s pi` on every
  variable of every class is what makes it usable (a shortening that changed the wrong variables would be
  worthless) and it is the part to preserve in any restatement.

  WHAT THIS SETTLES AND WHAT IT DOES NOT.  It converts addendum 114's window step, previously prose
  (`addendum 178` item 3 records `2^k(2n+1)` as "conceded prose in 113"), into a theorem.  What is left
  of that route is the BOUNDARY COUNT `#boundary <= 2n^2+n` (token game, monotone SCC) and the `-1` in
  `K(2^c - 1)`; with those, `minLen <= (2n^2+n+1)(K*2^c*+1)` follows by applying this file window by
  window.  It does NOT settle `PolyPlans`: that route needs `c* = O(log n)`, which is KNOWN FALSE in
  spirit at the extremal families -- `P_n` and the closed track are ONE class of size `n` (`c* = n`), so
  the bound is vacuous exactly where it matters.  The engine's hub is `c* = 5`, which is the only family
  the route covers.

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  THE WINDOW BOUND FOR STRIPS-1-1 (machine-checked).

  `HANDOFF` §48 addendum 114 reduces the whole question to the **core cut-down**: a step is
  *boundary* if its precondition and effect literals lie in different SCCs of the literal digraph;
  between two boundary steps every step has both literals in one SCC, hence acts inside one
  *variable class*, and different classes are variable-disjoint, so their steps commute.  The
  addendum's theorem

      minLen T  <=  (2 n^2 + n + 1) * (K * 2^c* + 1)

  was left as *prose plus a re-simulating verifier*: "the crux to machine-check is the window bound
  `window length <= K * (2^c* - 1)` after regrouping, which is a short induction from
  `run_swap`/`valid_swap`".  This file machine-checks that window bound.

  The content is two plan-word rewrites, both for an ARBITRARY task on an arbitrary variable type:

  * `exists_short_block` — a valid plan whose every step acts inside a set `C` of variables can be
    replaced by a valid plan of length `<= 2 ^ |C|` with the same effect on every variable of `C`
    (cut out the excursion between two moments at which the `C`-part of the state agrees).
  * `minLen_le_card_mul_two_pow` — if every action and every goal literal of a solvable task lies
    inside one of `K` pairwise disjoint variable classes of size `<= c`, then

        minLen T  <=  K * 2 ^ c .

  Nothing is assumed about SCCs, guard signs or acyclicity: the class decomposition is a parameter.
  The two facts used are that a step changes only its effect variable (`run_agree`) and that
  validity depends on the guards only (`valid_congr`).

  What is NOT here: the count of boundary steps (`<= 2n^2 + n`), which needs the token game and the
  monotonicity of a token's SCC; that is the other half of addendum 114.  With it, the theorem above
  follows from this file's `minLen_le_card_mul_two_pow` applied to the windows.

  No `sorry`; every result uses only `propext`, `Classical.choice`, `Quot.sound`.
-/
import Strips11.Sum2
import Strips11.Residual

set_option linter.unusedSectionVars false

namespace Strips11
namespace Window

open Classical

variable {V : Type u} [DecidableEq V]

/-! ### Agreement on a set of variables -/

/-- Every action of the list acts inside `C`: both its literals' variables lie in `C`. -/
def ActsIn (C : Finset V) (π : List (Action V)) : Prop :=
  ∀ a ∈ π, a.pre.var ∈ C ∧ a.eff.var ∈ C

theorem actsIn_tail {C : Finset V} {a : Action V} {t : List (Action V)} (h : ActsIn C (a :: t)) :
    ActsIn C t := fun b hb => h b (List.mem_cons_of_mem a hb)

/-- A step preserves agreement on a single variable. -/
theorem step_agree_var {s s' : State V} (a : Action V) {v : V} (h : s v = s' v) :
    step s a v = step s' a v := by
  by_cases hva : v = a.eff.var
  · subst hva
    show State.set s a.eff a.eff.var = State.set s' a.eff a.eff.var
    rw [State.set_same, State.set_same]
  · show State.set s a.eff v = State.set s' a.eff v
    rw [State.set_other s a.eff hva, State.set_other s' a.eff hva]
    exact h

/-- A step preserves agreement on a set of variables. -/
theorem step_agree {C : Finset V} {s s' : State V} (a : Action V)
    (h : ∀ v ∈ C, s v = s' v) {v : V} (hv : v ∈ C) : step s a v = step s' a v :=
  step_agree_var a (h v hv)

/-- **Agreement is preserved by any run** (no hypothesis on the plan). -/
theorem run_agree {C : Finset V} {s s' : State V} (h : ∀ v ∈ C, s v = s' v) :
    ∀ (π : List (Action V)) {v : V}, v ∈ C → run s π v = run s' π v
  | [], _, hv => h _ hv
  | _ :: t, v, hv => run_agree (fun w hw => step_agree _ h hw) t hv

/-- A plan whose steps act inside `C` leaves every variable outside `C` alone. -/
theorem run_agree_out {C : Finset V} :
    ∀ {π : List (Action V)}, ActsIn C π → ∀ (s : State V) {v : V}, v ∉ C → run s π v = s v
  | [], _, _, _, _ => rfl
  | a :: t, h, s, v, hv => by
    have ha : a.pre.var ∈ C ∧ a.eff.var ∈ C := h a (List.mem_cons_self ..)
    have hrest : ActsIn C t := actsIn_tail h
    have hstep : step s a v = s v := by
      show State.set s a.eff v = s v
      by_cases hve : v = a.eff.var
      · exact absurd (hve ▸ ha.2) hv
      · exact State.set_other s a.eff hve
    rw [show run s (a :: t) = run (step s a) t from rfl, run_agree_out hrest (step s a) hv, hstep]

/-- The dual: a plan whose steps all write outside `C` leaves `C` alone. -/
theorem run_outside {C : Finset V} :
    ∀ {π : List (Action V)}, (∀ a ∈ π, a.eff.var ∉ C) →
      ∀ (s : State V) {v : V}, v ∈ C → run s π v = s v
  | [], _, _, _, _ => rfl
  | a :: t, h, s, v, hv => by
    have hstep : step s a v = s v := by
      show State.set s a.eff v = s v
      exact State.set_other s a.eff (fun hve => h a (List.mem_cons_self ..) (hve ▸ hv))
    rw [show run s (a :: t) = run (step s a) t from rfl,
      run_outside (fun b hb => h b (List.mem_cons_of_mem a hb)) (step s a) hv, hstep]

/-- **Validity only looks at the guards**: two states that agree on every variable read by the plan
enable the same plan. -/
theorem valid_congr {T : Task V} :
    ∀ {π : List (Action V)} {s s' : State V}, T.Valid s π →
      (∀ a ∈ π, s a.pre.var = s' a.pre.var) → T.Valid s' π
  | [], _, _, _, _ => trivial
  | a :: t, s, s', h, hg => by
    obtain ⟨ha, hp, ht⟩ := h
    refine ⟨ha, ?_, valid_congr ht (fun b hb => step_agree_var a (hg b (List.mem_cons_of_mem a hb)))⟩
    simp only [State.Sat] at hp ⊢
    rw [← hg a (List.mem_cons_self ..)]
    exact hp

/-! ### Deleting an excursion that is invisible on `C` -/

/-- **Deleting an invisible excursion.**  If every step of a valid plan acts inside `C` and the
states after `k₁ < k₂` steps agree on `C`, then cutting the excursion out gives a valid plan, with
the same effect on `C`, that is strictly shorter. -/
theorem exists_short_of_agree (T : Task V) {C : Finset V} {s : State V} {π : List (Action V)}
    (hacts : ActsIn C π) (hval : T.Valid s π) {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (hk : k₂ ≤ π.length)
    (heq : ∀ v ∈ C, run s (π.take k₁) v = run s (π.take k₂) v) :
    ∃ σ : List (Action V), ActsIn C σ ∧ T.Valid s σ ∧ σ.length < π.length ∧
      ∀ v ∈ C, run s σ v = run s π v := by
  set σ := π.take k₁ ++ π.drop k₂ with hσdef
  have hsplit₁ : T.Valid s (π.take k₁) ∧ T.Valid (run s (π.take k₁)) (π.drop k₁) :=
    (SumTask.valid_append T s (π.take k₁) (π.drop k₁)).1 (by rw [List.take_append_drop]; exact hval)
  have hsplit₂ : T.Valid s (π.take k₂) ∧ T.Valid (run s (π.take k₂)) (π.drop k₂) :=
    (SumTask.valid_append T s (π.take k₂) (π.drop k₂)).1 (by rw [List.take_append_drop]; exact hval)
  have hguard : ∀ a ∈ π.drop k₂, run s (π.take k₂) a.pre.var = run s (π.take k₁) a.pre.var := by
    intro a ha
    exact (heq a.pre.var (hacts a (List.mem_of_mem_drop ha)).1).symm
  have hvalσ : T.Valid s σ :=
    (SumTask.valid_append T s (π.take k₁) (π.drop k₂)).2
      ⟨hsplit₁.1, valid_congr hsplit₂.2 hguard⟩
  have hagree : ∀ v ∈ C, run s σ v = run s π v := by
    intro v hv
    have h1 : run s σ = run (run s (π.take k₁)) (π.drop k₂) :=
      SumTask.run_append s (π.take k₁) (π.drop k₂)
    have h2 : run s π = run (run s (π.take k₂)) (π.drop k₂) := by
      conv_lhs => rw [← List.take_append_drop k₂ π]
      exact SumTask.run_append s (π.take k₂) (π.drop k₂)
    rw [h1, h2]
    exact run_agree heq (π.drop k₂) hv
  refine ⟨σ, ?_, hvalσ, ?_, hagree⟩
  · intro a ha
    refine hacts a ?_
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  · rw [hσdef]
    simp only [List.length_append, List.length_take, List.length_drop]
    omega

/-! ### The block bound -/

/-- **A `C`-internal valid plan shortens to at most `2 ^ |C|` steps**, with the same effect on `C`.
Strong induction on the length, cutting an invisible excursion whenever the `C`-states repeat. -/
theorem exists_short_block (T : Task V) {C : Finset V} :
    ∀ (m : ℕ) (s : State V) (π : List (Action V)), π.length = m → ActsIn C π → T.Valid s π →
      ∃ π' : List (Action V), π'.length ≤ 2 ^ C.card ∧ ActsIn C π' ∧ T.Valid s π' ∧
        ∀ v ∈ C, run s π' v = run s π v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s π hlen hacts hval
    by_cases hsmall : π.length ≤ 2 ^ C.card
    · exact ⟨π, hsmall, hacts, hval, fun _ _ => rfl⟩
    push_neg at hsmall
    let g : Fin (π.length + 1) → (↥C → Bool) := fun k v => run s (π.take (k : ℕ)) v.1
    have hcard : Fintype.card (↥C → Bool) < Fintype.card (Fin (π.length + 1)) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
      omega
    obtain ⟨p, q, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
    have hp : (p : ℕ) ≤ π.length := by have := p.2; omega
    have hq : (q : ℕ) ≤ π.length := by have := q.2; omega
    have key : ∀ (k₁ k₂ : ℕ), k₁ < k₂ → k₂ ≤ π.length →
        (∀ v ∈ C, run s (π.take k₁) v = run s (π.take k₂) v) →
        ∃ π' : List (Action V), π'.length ≤ 2 ^ C.card ∧ ActsIn C π' ∧ T.Valid s π' ∧
          ∀ v ∈ C, run s π' v = run s π v := by
      intro k₁ k₂ h12 h2 heqC
      obtain ⟨σ, hσacts, hσval, hσlen, hσagree⟩ := exists_short_of_agree T hacts hval h12 h2 heqC
      have hlt : σ.length < m := by omega
      obtain ⟨π', h1, h2', h3, h4⟩ := ih σ.length hlt s σ rfl hσacts hσval
      exact ⟨π', h1, h2', h3, fun v hv => by rw [h4 v hv, hσagree v hv]⟩
    rcases lt_trichotomy (p : ℕ) (q : ℕ) with h | h | h
    · exact key _ _ h hq (fun v hv => congrFun heq ⟨v, hv⟩)
    · exact absurd (Fin.ext h) hne
    · exact key _ _ h hp (fun v hv => (congrFun heq ⟨v, hv⟩).symm)

/-- **One class costs at most `2 ^ |C|`**: if all actions act inside `C` and every goal literal's
variable is in `C`, a solvable task has a plan of length at most `2 ^ |C|`. -/
theorem minLen_le_two_pow_card (T : Task V) (h : T.Solvable) {C : Finset V}
    (hacts : ∀ a ∈ T.acts, a.pre.var ∈ C ∧ a.eff.var ∈ C)
    (hgoal : ∀ l ∈ T.goal, l.var ∈ C) :
    SumTask.minLen T ≤ 2 ^ C.card := by
  obtain ⟨π, hπ, hlen⟩ := SumTask.minLen_spec h
  have hacts : ActsIn C π := fun a ha => hacts a (SumTask.valid_mem hπ.1 a ha)
  obtain ⟨π', hlen', -, hval', hagree⟩ := exists_short_block T π.length T.init π rfl hacts hπ.1
  have hsolves : T.Solves π' := by
    refine ⟨hval', ?_⟩
    intro l hl
    show run T.init π' l.var = l.val
    rw [hagree l.var (hgoal l hl)]
    exact hπ.2 l hl
  have := SumTask.minLen_le hsolves
  omega

/-! ### Splitting a plan into the blocks of pairwise disjoint classes -/

/-- Membership in the `C`-block of a plan. -/
theorem mem_filter_pre {C : Finset V} {π : List (Action V)} {a : Action V} :
    a ∈ π.filter (fun a => a.pre.var ∈ C) ↔ a ∈ π ∧ a.pre.var ∈ C := by
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩

/-- **The `C`-block of a plan is valid and reproduces the plan's effect on `C`.**  Needs the
classes of the plan's steps to be pairwise disjoint, so that a step outside `C` cannot write `C`. -/
theorem filter_valid_agree (T : Task V) {𝒞 : Finset (Finset V)}
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ∀ x, x ∈ C → x ∈ C' → False)
    (C : Finset V) (hC : C ∈ 𝒞) :
    ∀ {s : State V} {π : List (Action V)},
      (∀ a ∈ π, ∃ C ∈ 𝒞, a.pre.var ∈ C ∧ a.eff.var ∈ C) → T.Valid s π →
      T.Valid s (π.filter (fun a => a.pre.var ∈ C)) ∧
        ∀ v ∈ C, run s (π.filter (fun a => a.pre.var ∈ C)) v = run s π v := by
  intro s π
  induction π generalizing s with
  | nil => intro _ _; exact ⟨trivial, fun _ _ => rfl⟩
  | cons a t ih =>
      intro hcls hval
      have hcls_t : ∀ b ∈ t, ∃ C ∈ 𝒞, b.pre.var ∈ C ∧ b.eff.var ∈ C :=
        fun b hb => hcls b (List.mem_cons_of_mem a hb)
      obtain ⟨Ca, hCa, hprea, heffa⟩ := hcls a (List.mem_cons_self ..)
      by_cases hina : a.pre.var ∈ C
      · have hfilter : (a :: t).filter (fun a => a.pre.var ∈ C)
            = a :: t.filter (fun a => a.pre.var ∈ C) := by
          rw [List.filter_cons, if_pos (by simpa using hina)]
        rw [hfilter]
        obtain ⟨ihv, ihg⟩ := ih hcls_t hval.2.2
        refine ⟨⟨hval.1, hval.2.1, ihv⟩, ?_⟩
        intro v hv
        show run (step s a) (t.filter (fun a => a.pre.var ∈ C)) v = run (step s a) t v
        exact ihg v hv
      · have hCne : Ca ≠ C := fun hce => hina (hce ▸ hprea)
        have hnotEff : a.eff.var ∉ C :=
          fun hc => hdisj Ca hCa C hC hCne a.eff.var heffa hc
        have hfilter : (a :: t).filter (fun a => a.pre.var ∈ C)
            = t.filter (fun a => a.pre.var ∈ C) := by
          rw [List.filter_cons, if_neg (by simpa using hina)]
        rw [hfilter]
        obtain ⟨ihv, ihg⟩ := ih hcls_t hval.2.2
        have h1 : ∀ w ∈ C, step s a w = s w := by
          intro w hw
          show State.set s a.eff w = s w
          exact State.set_other s a.eff (fun hve => hnotEff (hve ▸ hw))
        have ihv' : T.Valid s (t.filter (fun a => a.pre.var ∈ C)) :=
          valid_congr ihv (fun b hb => h1 b.pre.var (mem_filter_pre.mp hb).2)
        refine ⟨ihv', ?_⟩
        intro v hv
        rw [show run s (a :: t) = run (step s a) t from rfl,
          run_agree (fun w hw => (h1 w hw).symm) (t.filter (fun a => a.pre.var ∈ C)) hv,
          ihg v hv]

/-- Membership in the concatenation of blocks. -/
theorem mem_concat {𝒞 : Finset (Finset V)} {τ : ∀ C, C ∈ 𝒞 → List (Action V)} {l : List ↥𝒞}
    {a : Action V} : a ∈ (l.map (fun p => τ p.1 p.2)).flatten ↔ ∃ p ∈ l, a ∈ τ p.1 p.2 := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨b, hb, hab⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact ⟨p, hp, hab⟩
  · rintro ⟨p, hp, hap⟩
    exact ⟨_, List.mem_map_of_mem hp, hap⟩

/-- Every step of a concatenation of blocks lies outside any class that is not one of them. -/
theorem flatten_notIn {𝒞 : Finset (Finset V)} {τ : ∀ C, C ∈ 𝒞 → List (Action V)} {l : List ↥𝒞}
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ∀ x, x ∈ C → x ∈ C' → False)
    (hacts : ∀ p ∈ l, ActsIn p.1 (τ p.1 p.2))
    {C : Finset V} (hC : C ∈ 𝒞) (hne : ∀ p ∈ l, p.1 ≠ C) {a : Action V}
    (ha : a ∈ (l.map (fun p => τ p.1 p.2)).flatten) : a.pre.var ∉ C ∧ a.eff.var ∉ C := by
  obtain ⟨p, hp, hap⟩ := mem_concat.mp ha
  obtain ⟨h1, h2⟩ := hacts p hp a hap
  exact ⟨fun h => hdisj p.1 p.2 C hC (hne p hp) a.pre.var h1 h,
    fun h => hdisj p.1 p.2 C hC (hne p hp) a.eff.var h2 h⟩

/-- **Running blocks of pairwise disjoint classes is valid**, provided each block is valid from the
same initial state and acts inside its own class. -/
theorem valid_concat (T : Task V) {𝒞 : Finset (Finset V)} {τ : ∀ C, C ∈ 𝒞 → List (Action V)}
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ∀ x, x ∈ C → x ∈ C' → False) :
    ∀ (l : List ↥𝒞) (s : State V), l.Nodup →
      (∀ p ∈ l, ActsIn p.1 (τ p.1 p.2)) →
      (∀ p ∈ l, T.Valid s (τ p.1 p.2)) →
      T.Valid s (l.map (fun p => τ p.1 p.2)).flatten
  | [], s, _, _, _ => trivial
  | C :: rest, s, hnd, hacts, hval => by
    rw [List.map_cons, List.flatten_cons]
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hCnotin : C ∉ rest := (List.nodup_cons.mp hnd).1
    have hne : ∀ p ∈ rest, p.1 ≠ C.1 := by
      intro p hp hpe
      exact hCnotin (by rwa [Subtype.ext hpe] at hp)
    have hout : ∀ {a : Action V}, a ∈ (rest.map (fun p => τ p.1 p.2)).flatten →
        a.pre.var ∉ C.1 := fun ha =>
      (flatten_notIn hdisj (fun p hp => hacts p (List.mem_cons_of_mem C hp)) C.2 hne ha).1
    refine (SumTask.valid_append T s (τ C.1 C.2) _).2
      ⟨hval C (List.mem_cons_self ..), ?_⟩
    refine valid_congr
      (valid_concat T hdisj rest s hnd' (fun p hp => hacts p (List.mem_cons_of_mem C hp))
        (fun p hp => hval p (List.mem_cons_of_mem C hp))) ?_
    intro a ha
    exact (run_agree_out (hacts C (List.mem_cons_self ..)) s (hout ha)).symm

/-- **After running all the blocks, each class sees its own block's result.** -/
theorem run_concat_agree (T : Task V) {𝒞 : Finset (Finset V)} {τ : ∀ C, C ∈ 𝒞 → List (Action V)}
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ∀ x, x ∈ C → x ∈ C' → False) :
    ∀ (l : List ↥𝒞) (s : State V), l.Nodup →
      (∀ p ∈ l, ActsIn p.1 (τ p.1 p.2)) →
      ∀ (p : ↥𝒞), p ∈ l → ∀ v ∈ p.1,
        run s (l.map (fun p => τ p.1 p.2)).flatten v = run s (τ p.1 p.2) v
  | [], s, _, _, p, hp, v, hv => absurd hp (List.not_mem_nil)
  | C :: rest, s, hnd, hacts, p, hp, v, hv => by
    rw [List.map_cons, List.flatten_cons, SumTask.run_append]
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hCnotin : C ∉ rest := (List.nodup_cons.mp hnd).1
    have hne : ∀ q ∈ rest, q.1 ≠ C.1 := by
      intro q hq hqe
      exact hCnotin (by rwa [Subtype.ext hqe] at hq)
    rcases List.mem_cons.mp hp with hpc | hp'
    · rw [hpc] at hv ⊢
      have hout : ∀ {a : Action V}, a ∈ (rest.map (fun q => τ q.1 q.2)).flatten →
          a.eff.var ∉ C.1 := fun ha =>
        (flatten_notIn hdisj (fun q hq => hacts q (List.mem_cons_of_mem C hq)) C.2 hne ha).2
      exact run_outside (fun _ ha => hout ha) (run s (τ C.1 C.2)) hv
    · have hpne : p.1 ≠ C.1 := by
        intro hpe
        exact hCnotin (by rwa [Subtype.ext hpe] at hp')
      have h1 : ∀ w ∈ p.1, run s (τ C.1 C.2) w = s w := by
        intro w hw
        exact run_agree_out (hacts C (List.mem_cons_self ..)) s
          (fun hwc => hdisj p.1 p.2 C.1 C.2 hpne w hw hwc)
      have h2 : run (run s (τ C.1 C.2)) (rest.map (fun q => τ q.1 q.2)).flatten v
          = run s (rest.map (fun q => τ q.1 q.2)).flatten v :=
        (run_agree (fun w hw => (h1 w hw).symm) _ hv).symm
      rw [h2,
        run_concat_agree T hdisj rest s hnd' (fun q hq => hacts q (List.mem_cons_of_mem C hq))
          p hp' v hv]

/-! ### The window bound -/

/-- **THE WINDOW BOUND, plan-segment form.**  A valid plan segment whose every step acts inside one
of `K` pairwise disjoint variable classes, each of at most `c` variables, can be replaced by a valid
segment of length at most `K * 2 ^ c` with the same effect on every variable of every class.

This is addendum 114's window bound `window length <= K * (2^c* - 1)` after regrouping, in the only
form the window argument needs: within a window, the classes are the variable classes of the literal
digraph's SCCs and are pairwise disjoint, `K` is their number and `c*` their maximum size.  Nothing
is assumed about the rest of the task, and no goal is mentioned. -/
theorem window_shorten (T : Task V) (𝒞 : Finset (Finset V))
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ∀ x, x ∈ C → x ∈ C' → False)
    (s : State V) (π : List (Action V))
    (hcls : ∀ a ∈ π, ∃ C ∈ 𝒞, a.pre.var ∈ C ∧ a.eff.var ∈ C)
    (hval : T.Valid s π) (c : ℕ) (hcard : ∀ C ∈ 𝒞, C.card ≤ c) :
    ∃ π' : List (Action V), π'.length ≤ 𝒞.card * 2 ^ c ∧ T.Valid s π' ∧
      ∀ C ∈ 𝒞, ∀ v ∈ C, run s π' v = run s π v := by
  -- the block of each class, shortened
  have hblock : ∀ C, C ∈ 𝒞 → ∃ τ : List (Action V), τ.length ≤ 2 ^ C.card ∧ ActsIn C τ ∧
      T.Valid s τ ∧ ∀ v ∈ C, run s τ v = run s π v := by
    intro C hC
    have hbActs : ActsIn C (π.filter (fun a => a.pre.var ∈ C)) := by
      intro a ha
      obtain ⟨haπ, hpre⟩ := mem_filter_pre.mp ha
      obtain ⟨Ca, hCa, hprea, heffa⟩ := hcls a haπ
      refine ⟨hpre, ?_⟩
      by_contra hneff
      exact hdisj C hC Ca hCa (fun hce => hneff (hce ▸ heffa)) a.pre.var hpre hprea
    obtain ⟨hbVal, hbAgree⟩ := filter_valid_agree T hdisj C hC hcls hval
    obtain ⟨τ, hτlen, hτacts, hτval, hτagree⟩ :=
      exists_short_block T _ s (π.filter (fun a => a.pre.var ∈ C)) rfl hbActs hbVal
    exact ⟨τ, hτlen, hτacts, hτval, fun v hv => by rw [hτagree v hv, hbAgree v hv]⟩
  choose τ hτlen hτActs hτVal hτAgree using hblock
  -- regroup
  set l : List ↥𝒞 := 𝒞.attach.toList with hl
  have hnd : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ p : ↥𝒞, p ∈ l := fun p =>
    Finset.mem_toList.mpr (Finset.mem_attach 𝒞 p)
  have hactsL : ∀ p ∈ l, ActsIn p.1 (τ p.1 p.2) := fun p _ => hτActs p p.2
  have hvalidL : T.Valid s (l.map (fun p => τ p.1 p.2)).flatten :=
    valid_concat T hdisj l s hnd hactsL (fun p _ => hτVal p p.2)
  have hagreeL : ∀ C ∈ 𝒞, ∀ v ∈ C, run s (l.map (fun p => τ p.1 p.2)).flatten v
      = run s π v := by
    intro C hC v hv
    have h1 := run_concat_agree T hdisj l s hnd hactsL (⟨C, hC⟩ : ↥𝒞) (hmem ⟨C, hC⟩) v hv
    rw [h1, hτAgree C hC v hv]
  -- length
  have hstep1 : (l.map (fun p => τ p.1 p.2)).flatten.length
      = (l.map (fun p => (τ p.1 p.2).length)).sum := by
    rw [List.length_flatten, List.map_map]
    rfl
  have hstep2 : (l.map (fun p => (τ p.1 p.2).length)).sum
      ≤ (l.map (fun p => 2 ^ p.1.card)).sum :=
    List.sum_le_sum (fun p _ => hτlen p p.2)
  have hstep3 : (l.map (fun p => 2 ^ p.1.card)).sum ≤ (l.map (fun _ => 2 ^ c)).sum :=
    List.sum_le_sum (fun p _ => Nat.pow_le_pow_right (by norm_num) (hcard p p.2))
  have hstep4 : (l.map (fun _ => 2 ^ c)).sum = 𝒞.card * 2 ^ c := by
    have h1 : ∀ (m : List ↥𝒞), (m.map (fun _ => 2 ^ c)).sum = m.length * 2 ^ c := by
      intro m
      induction m with
      | nil => simp
      | cons a t ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega
    rw [h1, hl, Finset.length_toList, Finset.card_attach]
  exact ⟨_, le_trans (le_of_eq hstep1) (le_trans hstep2 (le_trans hstep3 (le_of_eq hstep4))),
    hvalidL, hagreeL⟩

/-- **THE WINDOW BOUND.**  If every action of a solvable task acts inside one of `K` pairwise
disjoint variable classes, every class has at most `c` variables, and every goal literal's variable
lies in one of them, then

    minLen T  <=  K * 2 ^ c .

This is the machine-checked form of addendum 114's "window length `<= K * (2^c* - 1)` after
regrouping": regroup the plan by class, shorten each block to `2 ^ c`, concatenate. -/
theorem minLen_le_card_mul_two_pow (T : Task V) (h : T.Solvable) (𝒞 : Finset (Finset V))
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ∀ x, x ∈ C → x ∈ C' → False)
    (hacts : ∀ a ∈ T.acts, ∃ C ∈ 𝒞, a.pre.var ∈ C ∧ a.eff.var ∈ C)
    (hgoal : ∀ l ∈ T.goal, ∃ C ∈ 𝒞, l.var ∈ C)
    (c : ℕ) (hcard : ∀ C ∈ 𝒞, C.card ≤ c) :
    SumTask.minLen T ≤ 𝒞.card * 2 ^ c := by
  obtain ⟨π, hπ, hlen⟩ := SumTask.minLen_spec h
  have hcls : ∀ a ∈ π, ∃ C ∈ 𝒞, a.pre.var ∈ C ∧ a.eff.var ∈ C :=
    fun a ha => hacts a (SumTask.valid_mem hπ.1 a ha)
  obtain ⟨π', hlen', hval', hagree'⟩ := window_shorten T 𝒞 hdisj T.init π hcls hπ.1 c hcard
  have hsolves : T.Solves π' := by
    refine ⟨hval', ?_⟩
    intro lit hlit
    obtain ⟨C, hC, hv⟩ := hgoal lit hlit
    show run T.init π' lit.var = lit.val
    rw [hagree' C hC lit.var hv]
    exact hπ.2 lit hlit
  have := SumTask.minLen_le hsolves
  omega

/-- **The window bound in the tree's own `Witness.minLen`** (the two `minLen` definitions on `Fin n`
are the same `Nat.find` term, so this is a rewriting of the previous theorem). -/
theorem minLen_le_card_mul_two_pow_fin {n : ℕ} (T : Task (Fin n)) (h : T.Solvable)
    (𝒞 : Finset (Finset (Fin n)))
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ∀ x, x ∈ C → x ∈ C' → False)
    (hacts : ∀ a ∈ T.acts, ∃ C ∈ 𝒞, a.pre.var ∈ C ∧ a.eff.var ∈ C)
    (hgoal : ∀ l ∈ T.goal, ∃ C ∈ 𝒞, l.var ∈ C)
    (c : ℕ) (hcard : ∀ C ∈ 𝒞, C.card ≤ c) :
    Witness.minLen T ≤ 𝒞.card * 2 ^ c := by
  have h1 : SumTask.minLen T = Witness.minLen T := rfl
  rw [← h1]
  exact minLen_le_card_mul_two_pow T h 𝒞 hdisj hacts hgoal c hcard

end Window
end Strips11

#print axioms Strips11.Window.run_agree
#print axioms Strips11.Window.valid_congr
#print axioms Strips11.Window.exists_short_block
#print axioms Strips11.Window.minLen_le_two_pow_card
#print axioms Strips11.Window.window_shorten
#print axioms Strips11.Window.minLen_le_card_mul_two_pow
#print axioms Strips11.Window.minLen_le_card_mul_two_pow_fin
