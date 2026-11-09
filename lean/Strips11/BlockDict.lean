/-
The **subcube-blocking dictionary** for STRIPS-1-1, machine-checked.

A STRIPS-1-1 task on `n` variables is a set of actions, each with one precondition literal and
one effect literal.  The effect literal `(v,c)` alone decides the state change: it sets `v` to `c`
and changes nothing else.  So the task's transition relation is described by, for each effect
literal `e = (v,c)`, the *set of precondition literals* that trigger it:

    preLit T e  =  { l | the action (l, e) belongs to T.acts }.

That is the whole of the data, and this file makes the identification exact
(`mem_acts_iff_preLit`, `ofPre_preLit`, `preLit_ofPre`).

The point of the reformulation is the **blocked set**: for a state `S` the toggle `v := c` is
*possible* iff some `l ∈ preLit T e` holds at `S`, so it is *impossible* (blocked) iff **no**
`l ∈ preLit T e` holds, i.e. iff every `twin l` holds, `twin l` being the complementary literal.
So the blocked set is

    B(T, e)  =  { S | S ⊨ l  for every l ∈ preLit T e with the polarity flipped },

which is a **subcube** of `{0,1}^n` (`blocked_iff_lits`), and it is empty exactly when two
precondition literals of the same variable, of opposite polarity, are both present
(`exists_blocked_iff_disjoint`): an empty blocked set means "the toggle is always possible".
Conversely **every** family of subcubes arises this way from a task (`exists_task_blocking`,
`exists_task_digraph`), so the class of STRIPS-1-1 transition digraphs is exactly the class of
"guarded toggle" digraphs.  The empty blocked set is the one case not named by a partial
assignment (a `Cfg` always describes a nonempty subcube): it is characterised by
`exists_blocked_iff_disjoint` and comes from realising both `(u,0) → e` and `(u,1) → e`.

Contents:

* §1  the profile `preLit`, and the round trip task ↔ profile
      (`mem_acts_iff_preLit`, `preLit_ofPre`, `ofPre_preLit`, `ext_preLit`);
* §2  the blocking subcube, in literal form and in the "frozen variables" form of the notes,
      with the emptiness criterion and the converse realisation;
* §3  the toggle semantics (`togStep`, `togRun`, `TogValid`) and the exact restatement of
      solvability and of `minLen` in it (`solvable_iff_exists_tog`, `minLen_le_of_tog`,
      `exists_tog_of_minLen`), i.e. `minLen` is the shortest length of a legal toggle sequence;
* §4  the class bound `minLen ≤ 2^n - 1` re-proved *inside* the toggle language, from the
      toggle no-repeat argument (`exists_tog_le_two_pow_sub_one`), so that the trivial bound is
      available in the vocabulary a diameter proof has to use;
* §5  the transition digraph (`edge_iff_acts`, `reach_iff_exists_tog`) and monotonicity in the
      profile (`togValid_mono`, `preLit_subset_iff_acts_subset`, `minLen_le_of_preLit_subset`):
      the profile order is the action-inclusion order, and relaxing a block can only shorten the
      optimum — the same statement as `Gauge.minLen_acts_mono`, re-derived here inside the
      toggle semantics.

**Prior art crossed** (checked by grep over the 244 modules).  Nothing in the tree has `preLit`,
`Enabled`/`Blocked`, or this subcube characterisation; the only `Sub`-as-subcube in the tree is
`M1Cert.Sub` (CertChain), which is about token-game configurations, a different object.  Two
statements here are restatements of existing theorems, and are marked as such where they occur:
§4's bound is `ClassMax.minLen_le_two_pow_sub_one`, and §5's monotonicity is
`Gauge.minLen_acts_mono` (`preLit_subset_iff_acts_subset` shows the hypotheses coincide).  Both
are re-proved here through the toggle semantics, which makes them available in the new
vocabulary and checks that the two formalisations agree.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`.
-/
import Strips11.ClassMax

set_option linter.unusedSectionVars false

namespace Strips11

namespace BlockDict

open Strips11.Witness

variable {n : ℕ}

/-! ### §1  The profile: precondition literals per effect literal -/

/-- The precondition literals of the actions of `T` whose effect is the literal `e`. -/
def preLit (T : Task (Fin n)) (e : Lit (Fin n)) : Finset (Lit (Fin n)) :=
  (T.acts.filter (fun a => a.eff = e)).image (fun a => a.pre)

theorem mem_preLit {T : Task (Fin n)} {e l : Lit (Fin n)} :
    l ∈ preLit T e ↔ ∃ a ∈ T.acts, a.eff = e ∧ a.pre = l := by
  simp only [preLit, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨a, ⟨ha, he⟩, hp⟩ => ⟨a, ha, he, hp⟩, fun ⟨a, ha, he, hp⟩ => ⟨a, ⟨ha, he⟩, hp⟩⟩

/-- A member of the task contributes its precondition literal to the profile of its effect. -/
theorem preLit_mem_of_mem_acts {T : Task (Fin n)} {a : Action (Fin n)} (ha : a ∈ T.acts) :
    a.pre ∈ preLit T a.eff :=
  mem_preLit.2 ⟨a, ha, rfl, rfl⟩

/-- A precondition literal of the profile belongs to an action of the task. -/
theorem exists_act_of_mem_preLit {T : Task (Fin n)} {e l : Lit (Fin n)}
    (h : l ∈ preLit T e) : (⟨l, e⟩ : Action (Fin n)) ∈ T.acts := by
  obtain ⟨a, ha, he, hp⟩ := mem_preLit.1 h
  obtain ⟨p, eff⟩ := a
  simp only at he hp
  subst hp
  subst he
  exact ha

/-- **The profile is a faithful encoding of the action set.** -/
theorem mem_acts_iff_preLit (T : Task (Fin n)) (a : Action (Fin n)) :
    a ∈ T.acts ↔ a.pre ∈ preLit T a.eff :=
  ⟨preLit_mem_of_mem_acts, exists_act_of_mem_preLit⟩

/-- The task built from a profile: one action `(l, e)` for every effect literal `e` and every
precondition literal `l` of `e`'s block. -/
def ofPre (init : State (Fin n)) (goal : Finset (Lit (Fin n)))
    (L : Lit (Fin n) → Finset (Lit (Fin n))) : Task (Fin n) where
  init := init
  goal := goal
  acts := (Finset.univ : Finset (Lit (Fin n))).biUnion
    (fun e => (L e).image (fun l => (⟨l, e⟩ : Action (Fin n))))

theorem mem_acts_ofPre {init : State (Fin n)} {goal : Finset (Lit (Fin n))}
    {L : Lit (Fin n) → Finset (Lit (Fin n))} {a : Action (Fin n)} :
    a ∈ (ofPre init goal L).acts ↔ a.pre ∈ L a.eff := by
  constructor
  · intro h
    simp only [ofPre, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨e, l, hl, hle⟩ := h
    obtain ⟨p, e'⟩ := a
    simp only [Action.mk.injEq] at hle
    obtain ⟨rfl, rfl⟩ := hle
    exact hl
  · intro h
    simp only [ofPre, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨a.eff, a.pre, h, rfl⟩

/-- **Surjectivity of the profile**: every literal family is the profile of a task. -/
theorem preLit_ofPre (init : State (Fin n)) (goal : Finset (Lit (Fin n)))
    (L : Lit (Fin n) → Finset (Lit (Fin n))) (e : Lit (Fin n)) :
    preLit (ofPre init goal L) e = L e := by
  ext l
  rw [mem_preLit]
  constructor
  · rintro ⟨a, ha, he, hp⟩
    rw [mem_acts_ofPre] at ha
    rw [← hp, ← he]
    exact ha
  · intro hl
    exact ⟨⟨l, e⟩, mem_acts_ofPre.2 hl, rfl, rfl⟩

/-- Task extensionality (the structure has no `@[ext]` attribute in `Basic`). -/
theorem task_mk_ext {T T' : Task (Fin n)} (h₁ : T.init = T'.init) (h₂ : T.goal = T'.goal)
    (h₃ : T.acts = T'.acts) : T = T' := by
  obtain ⟨i, g, A⟩ := T
  obtain ⟨i', g', A'⟩ := T'
  simp only at h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- The profile maps `init`, `goal` and the profile itself back to the task. -/
theorem ofPre_preLit (T : Task (Fin n)) : ofPre T.init T.goal (preLit T) = T := by
  refine task_mk_ext rfl rfl ?_
  refine Finset.ext fun a => ?_
  rw [mem_acts_ofPre]
  exact (mem_acts_iff_preLit T a).symm

/-- Two tasks with the same initial state, the same goal and the same profile are equal. -/
theorem ext_preLit {T T' : Task (Fin n)} (hi : T.init = T'.init) (hg : T.goal = T'.goal)
    (hp : ∀ e, preLit T e = preLit T' e) : T = T' := by
  obtain ⟨i, g, A⟩ := T
  obtain ⟨i', g', A'⟩ := T'
  have hi' : i = i' := hi
  have hg' : g = g' := hg
  have hA : A = A' := by
    refine Finset.ext fun a => ?_
    rw [mem_acts_iff_preLit (T := (⟨i, g, A⟩ : Task (Fin n))),
        mem_acts_iff_preLit (T := (⟨i', g', A'⟩ : Task (Fin n))), hp]
  subst hi'
  subst hg'
  subst hA
  rfl

/-! ### §2  The blocking subcube -/

/-- The toggle with effect literal `e` is **possible** at `S`: some action with that effect has
its precondition satisfied. -/
def Enabled (T : Task (Fin n)) (e : Lit (Fin n)) (S : State (Fin n)) : Prop :=
  ∃ l ∈ preLit T e, S.Sat l

/-- The toggle with effect literal `e` is **blocked** at `S`: no action with that effect is
enabled. -/
def Blocked (T : Task (Fin n)) (e : Lit (Fin n)) (S : State (Fin n)) : Prop :=
  ∀ l ∈ preLit T e, ¬ S.Sat l

theorem enabled_iff_acts (T : Task (Fin n)) (e : Lit (Fin n)) (S : State (Fin n)) :
    Enabled T e S ↔ ∃ a ∈ T.acts, a.eff = e ∧ S.Sat a.pre := by
  constructor
  · rintro ⟨l, hl, hs⟩
    exact ⟨⟨l, e⟩, exists_act_of_mem_preLit hl, rfl, hs⟩
  · rintro ⟨a, ha, he, hs⟩
    have h := preLit_mem_of_mem_acts ha
    rw [he] at h
    exact ⟨a.pre, h, hs⟩

theorem not_enabled_iff_blocked (T : Task (Fin n)) (e : Lit (Fin n)) (S : State (Fin n)) :
    ¬ Enabled T e S ↔ Blocked T e S := by
  constructor
  · intro h l hl hs
    exact h ⟨l, hl, hs⟩
  · rintro h ⟨l, hl, hs⟩
    exact h l hl hs

/-- The **blocking subcube** of the effect literal `e`, in literal form: the complementary
literals of the profile.  (`Blocked` = a state is in this subcube.) -/
def blockLits (T : Task (Fin n)) (e : Lit (Fin n)) : Finset (Lit (Fin n)) :=
  (preLit T e).image Lit.twin

theorem mem_blockLits {T : Task (Fin n)} {e l : Lit (Fin n)} :
    l ∈ blockLits T e ↔ Lit.twin l ∈ preLit T e := by
  constructor
  · intro h
    simp only [blockLits, Finset.mem_image] at h
    obtain ⟨l', hl', hll⟩ := h
    rw [← hll, Lit.twin_twin]
    exact hl'
  · intro h
    exact Finset.mem_image.2 ⟨Lit.twin l, h, Lit.twin_twin l⟩

/-- **The dictionary, literal form**: the blocked set is the subcube of states satisfying every
complementary literal. -/
theorem blocked_iff_lits (T : Task (Fin n)) (e : Lit (Fin n)) (S : State (Fin n)) :
    Blocked T e S ↔ ∀ l ∈ blockLits T e, S.Sat l := by
  constructor
  · intro h l hl
    have hl' : Lit.twin l ∈ preLit T e := mem_blockLits.1 hl
    have hnot := h _ hl'
    obtain ⟨u, b⟩ := l
    simp only [State.Sat, Lit.twin] at hnot ⊢
    revert hnot
    cases S u <;> cases b <;> simp
  · intro h l hl hl'
    have h1 : Lit.twin l ∈ blockLits T e :=
      (mem_blockLits (l := Lit.twin l)).2 (by rwa [Lit.twin_twin])
    have h2 := h _ h1
    obtain ⟨u, b⟩ := l
    simp only [State.Sat, Lit.twin] at h2 hl'
    rw [hl'] at h2
    cases b <;> simp at h2

/-- Variables whose `false` precondition triggers the effect literal `e` (the set `R` of the
notes: the toggle is blocked only at states where all of them are `true`). -/
def src0 (T : Task (Fin n)) (e : Lit (Fin n)) : Finset (Fin n) :=
  ((preLit T e).filter (fun l => l.val = false)).image Lit.var

/-- Variables whose `true` precondition triggers the effect literal `e` (the set `R'` of the
notes: the toggle is blocked only at states where none of them is `true`). -/
def src1 (T : Task (Fin n)) (e : Lit (Fin n)) : Finset (Fin n) :=
  ((preLit T e).filter (fun l => l.val = true)).image Lit.var

theorem mem_src0 {T : Task (Fin n)} {e : Lit (Fin n)} {u : Fin n} :
    u ∈ src0 T e ↔ (⟨u, false⟩ : Lit (Fin n)) ∈ preLit T e := by
  constructor
  · intro h
    simp only [src0, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨l, ⟨hl, hv⟩, hlv⟩ := h
    obtain ⟨v, b⟩ := l
    simp only at hlv
    simp only at hv hlv
    rw [← hlv, ← hv]
    exact hl
  · intro h
    exact Finset.mem_image.2 ⟨⟨u, false⟩, Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩

theorem mem_src1 {T : Task (Fin n)} {e : Lit (Fin n)} {u : Fin n} :
    u ∈ src1 T e ↔ (⟨u, true⟩ : Lit (Fin n)) ∈ preLit T e := by
  constructor
  · intro h
    simp only [src1, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨l, ⟨hl, hv⟩, hlv⟩ := h
    obtain ⟨v, b⟩ := l
    simp only at hlv
    simp only at hv hlv
    rw [← hlv, ← hv]
    exact hl
  · intro h
    exact Finset.mem_image.2 ⟨⟨u, true⟩, Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩

/-- **The dictionary, variable form**: `e = (v,c)` is blocked at `S` iff every variable of
`src0` is `true` at `S` and every variable of `src1` is `false` at `S`. -/
theorem blocked_iff_vars (T : Task (Fin n)) (e : Lit (Fin n)) (S : State (Fin n)) :
    Blocked T e S ↔ (∀ u ∈ src0 T e, S u = true) ∧ (∀ u ∈ src1 T e, S u = false) := by
  rw [blocked_iff_lits]
  constructor
  · intro h
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have hmem : (⟨u, true⟩ : Lit (Fin n)) ∈ blockLits T e :=
        (mem_blockLits (l := ⟨u, true⟩)).2 (by simpa [Lit.twin] using mem_src0.1 hu)
      show S u = true
      exact h ⟨u, true⟩ hmem
    · have hmem : (⟨u, false⟩ : Lit (Fin n)) ∈ blockLits T e :=
        (mem_blockLits (l := ⟨u, false⟩)).2 (by simpa [Lit.twin] using mem_src1.1 hu)
      show S u = false
      exact h ⟨u, false⟩ hmem
  · rintro ⟨h0, h1⟩ l hl
    obtain ⟨u, b⟩ := l
    have hmem := (mem_blockLits (l := (⟨u, b⟩ : Lit (Fin n)))).1 hl
    cases b
    · have hu : u ∈ src1 T e := mem_src1.2 (by simpa [Lit.twin] using hmem)
      simp [State.Sat, h1 u hu]
    · have hu : u ∈ src0 T e := mem_src0.2 (by simpa [Lit.twin] using hmem)
      simp [State.Sat, h0 u hu]

/-- The blocked set is empty exactly when a variable occurs in the profile with both
polarities — i.e. when the two "blocking conditions" contradict each other.  In that case the
toggle is possible at **every** state. -/
theorem exists_blocked_iff_disjoint (T : Task (Fin n)) (e : Lit (Fin n)) :
    (∃ S : State (Fin n), Blocked T e S) ↔ Disjoint (src0 T e) (src1 T e) := by
  constructor
  · rintro ⟨S, hS⟩
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    obtain ⟨h0, h1⟩ := (blocked_iff_vars T e S).1 hS
    have htrue : S u = true := h0 u hu0
    have hfalse : S u = false := h1 u hu1
    rw [htrue] at hfalse
    exact absurd hfalse (by simp)
  · intro hd
    classical
    refine ⟨fun u => if u ∈ src0 T e then true else false, ?_⟩
    rw [blocked_iff_vars]
    constructor
    · intro u hu
      simp [hu]
    · intro u hu
      have hu' : u ∉ src0 T e := Finset.disjoint_left.1 hd.symm hu
      simp [hu']

/-- The blocking subcube as a **partial assignment** (`Cfg`).  This is the form the notes use:
"the toggle is blocked inside a subcube". -/
def blockCfg (T : Task (Fin n)) (e : Lit (Fin n)) : Cfg (Fin n) :=
  fun u => if u ∈ src0 T e then some true else if u ∈ src1 T e then some false else none

/-- When the blocking conditions are consistent, `blockCfg` describes the blocked set exactly. -/
theorem agrees_blockCfg_iff (T : Task (Fin n)) (e : Lit (Fin n))
    (hd : Disjoint (src0 T e) (src1 T e)) (S : State (Fin n)) :
    (blockCfg T e).agrees S ↔ Blocked T e S := by
  rw [blocked_iff_vars]
  constructor
  · intro h
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · exact h u true (by simp [blockCfg, hu])
    · have hu' : u ∉ src0 T e := Finset.disjoint_left.1 hd.symm hu
      exact h u false (by simp [blockCfg, hu', hu])
  · rintro ⟨h0, h1⟩ u b hb
    by_cases hu0 : u ∈ src0 T e
    · rw [show blockCfg T e u = some true from by simp [blockCfg, hu0]] at hb
      have : b = true := (Option.some.inj hb).symm
      rw [this]
      exact h0 u hu0
    · rw [show blockCfg T e u = if u ∈ src1 T e then some false else none from by simp [blockCfg, hu0]] at hb
      by_cases hu1 : u ∈ src1 T e
      · rw [if_pos hu1] at hb
        have : b = false := (Option.some.inj hb).symm
        rw [this]
        exact h1 u hu1
      · rw [if_neg hu1] at hb
        exact absurd hb (by simp)

/-- The states satisfying a set of literals: a subcube (possibly empty). -/
def Sub (L : Finset (Lit (Fin n))) : Set (State (Fin n)) := {S | ∀ l ∈ L, S.Sat l}

theorem blocked_mem_sub (T : Task (Fin n)) (e : Lit (Fin n)) (S : State (Fin n)) :
    Blocked T e S ↔ S ∈ Sub (blockLits T e) := blocked_iff_lits T e S

/-- **Nonempty blocks are subcubes.** -/
theorem exists_cfg_of_blocked (T : Task (Fin n)) (e : Lit (Fin n))
    (h : ∃ S : State (Fin n), Blocked T e S) :
    ∃ P : Cfg (Fin n), ∀ S : State (Fin n), Blocked T e S ↔ P.agrees S :=
  ⟨blockCfg T e, fun S => (agrees_blockCfg_iff T e (exists_blocked_iff_disjoint T e |>.1 h) S).symm⟩

/-- The literal set of a partial assignment. -/
def cfgLits (P : Cfg (Fin n)) : Finset (Lit (Fin n)) :=
  Finset.univ.filter (fun l => P l.var = some l.val)

theorem agrees_iff_cfgLits (P : Cfg (Fin n)) (S : State (Fin n)) :
    P.agrees S ↔ S ∈ Sub (cfgLits P) := by
  constructor
  · intro h l hl
    simp only [cfgLits, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    show S l.var = l.val
    exact h l.var l.val hl
  · intro h v b hv
    exact h ⟨v, b⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)

/-- **Converse of the dictionary**: every family of subcubes (one per effect literal) is the
blocking structure of a task.  So the class of STRIPS-1-1 transition relations is exactly the
class of "guarded toggle" relations. -/
theorem exists_task_blocking (init : State (Fin n)) (goal : Finset (Lit (Fin n)))
    (B : Lit (Fin n) → Cfg (Fin n)) :
    ∃ T : Task (Fin n), T.init = init ∧ T.goal = goal ∧
      ∀ (e : Lit (Fin n)) (S : State (Fin n)), Blocked T e S ↔ (B e).agrees S := by
  refine ⟨ofPre init goal (fun e => (cfgLits (B e)).image Lit.twin), rfl, rfl, ?_⟩
  intro e S
  rw [blocked_iff_lits]
  have hl : blockLits (ofPre init goal (fun e => (cfgLits (B e)).image Lit.twin)) e
      = cfgLits (B e) := by
    simp only [blockLits, preLit_ofPre, Finset.image_image]
    rw [show Lit.twin ∘ Lit.twin = id from funext Lit.twin_twin, Finset.image_id]
  rw [hl]
  exact (agrees_iff_cfgLits (B e) S).symm

/-- **Converse of the dictionary, digraph form**: every choice of one subcube per effect literal
is realised, as the *possible-toggle* structure of a task, on all states simultaneously. -/
theorem exists_task_digraph (init : State (Fin n)) (goal : Finset (Lit (Fin n)))
    (B : Lit (Fin n) → Cfg (Fin n)) :
    ∃ T : Task (Fin n), T.init = init ∧ T.goal = goal ∧
      ∀ (e : Lit (Fin n)) (S : State (Fin n)), Enabled T e S ↔ ¬ (B e).agrees S := by
  obtain ⟨T, h1, h2, h3⟩ := exists_task_blocking init goal B
  refine ⟨T, h1, h2, fun e S => ?_⟩
  rw [← h3]
  exact ⟨fun hen hb => (not_enabled_iff_blocked T e S).2 hb hen,
    fun hnb => by_contra fun hen => hnb ((not_enabled_iff_blocked T e S).1 hen)⟩

/-! ### §3  The toggle semantics, and `minLen` restated -/

/-- The toggle with effect literal `e`: set its variable to its value. -/
def togStep (S : State (Fin n)) (e : Lit (Fin n)) : State (Fin n) := S.set e

/-- Run a sequence of toggles. -/
def togRun : State (Fin n) → List (Lit (Fin n)) → State (Fin n)
  | S, [] => S
  | S, e :: t => togRun (togStep S e) t

/-- A **legal toggle sequence**: each toggle is possible at the running state. -/
def TogValid (T : Task (Fin n)) : State (Fin n) → List (Lit (Fin n)) → Prop
  | _, [] => True
  | S, e :: t => Enabled T e S ∧ TogValid T (togStep S e) t

@[simp] theorem togStep_def (S : State (Fin n)) (e : Lit (Fin n)) : togStep S e = S.set e := rfl

/-- A toggle is one action of the task, applied. -/
theorem step_eq_togStep (S : State (Fin n)) (l e : Lit (Fin n)) :
    step S (⟨l, e⟩ : Action (Fin n)) = togStep S e := rfl

theorem togRun_append (S : State (Fin n)) (l₁ l₂ : List (Lit (Fin n))) :
    togRun S (l₁ ++ l₂) = togRun (togRun S l₁) l₂ := by
  induction l₁ generalizing S with
  | nil => rfl
  | cons e t ih => exact ih (togStep S e)

theorem togValid_append (T : Task (Fin n)) (S : State (Fin n)) (l₁ l₂ : List (Lit (Fin n))) :
    TogValid T S (l₁ ++ l₂) ↔ TogValid T S l₁ ∧ TogValid T (togRun S l₁) l₂ := by
  induction l₁ generalizing S with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons e t ih =>
    simp only [List.cons_append, TogValid, togRun]
    rw [ih (togStep S e)]
    tauto

/-- A legal toggle sequence is realised by a legal plan of the same length, with the same final
state (the action chosen is the one whose precondition justifies the toggle). -/
theorem exists_plan_of_tog (T : Task (Fin n)) :
    ∀ (L : List (Lit (Fin n))) (S : State (Fin n)), TogValid T S L →
      ∃ π : List (Action (Fin n)), π.length = L.length ∧ T.Valid S π ∧ run S π = togRun S L := by
  intro L
  induction L with
  | nil => intro S _; exact ⟨[], rfl, trivial, rfl⟩
  | cons e t ih =>
    intro S h
    obtain ⟨hen, htl⟩ := h
    obtain ⟨l, hl, hsat⟩ := hen
    obtain ⟨π, hlen, hval, hrun⟩ := ih (togStep S e) htl
    refine ⟨⟨l, e⟩ :: π, by simp [hlen], ?_, ?_⟩
    · exact ⟨exists_act_of_mem_preLit hl, hsat, by rw [step_eq_togStep]; exact hval⟩
    · show run (step S (⟨l, e⟩ : Action (Fin n))) π = togRun (togStep S e) t
      rw [step_eq_togStep, hrun]

/-- A legal plan is a legal toggle sequence of the same length, with the same final state (the
toggles are its effect literals). -/
theorem tog_of_plan (T : Task (Fin n)) :
    ∀ (π : List (Action (Fin n))) (S : State (Fin n)), T.Valid S π →
      TogValid T S (π.map (fun a => a.eff)) ∧ togRun S (π.map (fun a => a.eff)) = run S π := by
  intro π
  induction π with
  | nil => intro S _; exact ⟨trivial, rfl⟩
  | cons a t ih =>
    intro S h
    obtain ⟨ha, hsat, htl⟩ := h
    obtain ⟨h1, h2⟩ := ih (step S a) htl
    refine ⟨⟨⟨a.pre, preLit_mem_of_mem_acts ha, hsat⟩, h1⟩, ?_⟩
    show togRun (step S a) (t.map fun a => a.eff) = run (step S a) t
    exact h2

/-- **Solvability in the toggle language.** -/
theorem solvable_iff_exists_tog (T : Task (Fin n)) :
    T.Solvable ↔ ∃ L : List (Lit (Fin n)),
      TogValid T T.init L ∧ ∀ l ∈ T.goal, (togRun T.init L).Sat l := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨h1, h2⟩ := tog_of_plan T π T.init hπ.1
    exact ⟨_, h1, by rw [h2]; exact hπ.2⟩
  · rintro ⟨L, hL, hgoal⟩
    obtain ⟨π, -, hval, hrun⟩ := exists_plan_of_tog T L T.init hL
    exact ⟨π, hval, by rw [hrun]; exact hgoal⟩

/-- **`minLen` bounded from below in the toggle language**: no legal toggle sequence that
reaches the goal is shorter than a plan. -/
theorem minLen_le_of_tog (T : Task (Fin n)) (L : List (Lit (Fin n))) (h : TogValid T T.init L)
    (hg : ∀ l ∈ T.goal, (togRun T.init L).Sat l) : minLen T ≤ L.length := by
  obtain ⟨π, hlen, hval, hrun⟩ := exists_plan_of_tog T L T.init h
  exact hlen ▸ minLen_le ⟨hval, by rw [hrun]; exact hg⟩

/-- **`minLen` is attained in the toggle language**: a shortest plan is a legal toggle sequence. -/
theorem exists_tog_of_minLen (T : Task (Fin n)) (h : T.Solvable) :
    ∃ L : List (Lit (Fin n)), TogValid T T.init L ∧
      (∀ l ∈ T.goal, (togRun T.init L).Sat l) ∧ L.length = minLen T := by
  obtain ⟨π, hπ, hlen⟩ := minLen_spec h
  obtain ⟨h1, h2⟩ := tog_of_plan T π T.init hπ.1
  exact ⟨_, h1, by rw [h2]; exact hπ.2, by simp [hlen]⟩

/-- **`minLen` restated**: it is the least length of a legal toggle sequence that reaches the
goal.  (The right-hand set is the set of lengths of solving plans, transported to the dictionary:
this is the form in which the class maximum *is* a directed diameter.) -/
theorem minLen_isLeast_tog (T : Task (Fin n)) (h : T.Solvable) :
    IsLeast {m : ℕ | ∃ L : List (Lit (Fin n)), TogValid T T.init L ∧
      (∀ l ∈ T.goal, (togRun T.init L).Sat l) ∧ L.length = m} (minLen T) := by
  constructor
  · obtain ⟨L, hL, hg, hlen⟩ := exists_tog_of_minLen T h
    exact ⟨L, hL, hg, hlen⟩
  · rintro m ⟨L, hL, hg, rfl⟩
    exact minLen_le_of_tog T L hL hg

/-! ### §4  The class bound `minLen ≤ 2^n - 1` inside the toggle language -/

/-- Splitting a legal toggle sequence at any point. -/
theorem togValid_prefix (T : Task (Fin n)) (S : State (Fin n)) (L : List (Lit (Fin n)))
    (h : TogValid T S L) (k : ℕ) :
    TogValid T S (L.take k) ∧ TogValid T (togRun S (L.take k)) (L.drop k) := by
  rw [← List.take_append_drop k L] at h
  exact (togValid_append T S (L.take k) (L.drop k)).1 h

/-- **A shortest toggle sequence visits no state twice**, hence has length at most `2^n - 1`.
This is `ClassMax.minLen_le_two_pow_sub_one` re-proved in the dictionary's vocabulary: the
argument is that cutting a repeated state out of a legal toggle sequence leaves a legal, shorter
toggle sequence with the same final state. -/
theorem exists_tog_le_two_pow_sub_one (T : Task (Fin n)) (h : T.Solvable) :
    ∃ L : List (Lit (Fin n)), TogValid T T.init L ∧
      (∀ l ∈ T.goal, (togRun T.init L).Sat l) ∧ L.length ≤ 2 ^ n - 1 := by
  obtain ⟨L, hL, hgL, hLlen⟩ := exists_tog_of_minLen T h
  have cut : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ≤ L.length →
      togRun T.init (L.take k₁) = togRun T.init (L.take k₂) → False := by
    intro k₁ k₂ hlt _ heq
    obtain ⟨hv1, -⟩ := togValid_prefix T T.init L hL k₁
    obtain ⟨-, hv2'⟩ := togValid_prefix T T.init L hL k₂
    rw [← heq] at hv2'
    have hv : TogValid T T.init (L.take k₁ ++ L.drop k₂) :=
      (togValid_append T T.init (L.take k₁) (L.drop k₂)).2 ⟨hv1, hv2'⟩
    have hrun : togRun T.init (L.take k₁ ++ L.drop k₂) = togRun T.init L := by
      rw [togRun_append, heq, ← togRun_append, List.take_append_drop]
    have hle := minLen_le_of_tog T _ hv (by rw [hrun]; exact hgL)
    have hlen : (L.take k₁ ++ L.drop k₂).length < L.length := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    omega
  let g : Fin (L.length + 1) → State (Fin n) := fun k => togRun T.init (L.take (k : ℕ))
  have hg : Function.Injective g := by
    intro k₁ k₂ heq
    have h1 : (k₁ : ℕ) ≤ L.length := by have := k₁.2; omega
    have h2 : (k₂ : ℕ) ≤ L.length := by have := k₂.2; omega
    rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with hlt | hlt | hlt
    · exact absurd heq (cut _ _ hlt h2)
    · exact Fin.ext hlt
    · exact absurd heq.symm (cut _ _ hlt h1)
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact ⟨L, hL, hgL, by omega⟩

/-! ### §5  The transition digraph, and monotonicity in the profile -/

/-- The transition relation of the task in the dictionary's language: an edge from `S` to `S'`
for every **possible** toggle, `S'` being the state it produces. -/
def Edge (T : Task (Fin n)) (S S' : State (Fin n)) : Prop :=
  ∃ e : Lit (Fin n), Enabled T e S ∧ S' = togStep S e

theorem edge_iff_acts (T : Task (Fin n)) (S S' : State (Fin n)) :
    Edge T S S' ↔ ∃ a ∈ T.acts, S.Sat a.pre ∧ S' = step S a := by
  constructor
  · rintro ⟨e, hen, rfl⟩
    obtain ⟨l, hl, hsat⟩ := hen
    exact ⟨⟨l, e⟩, exists_act_of_mem_preLit hl, hsat, (step_eq_togStep S l e).symm⟩
  · rintro ⟨a, ha, hsat, rfl⟩
    refine ⟨a.eff, ?_, ?_⟩
    · refine ⟨a.pre, preLit_mem_of_mem_acts ha, hsat⟩
    · obtain ⟨l, e⟩ := a
      rfl

/-- **Legal toggle sequences are exactly paths of the transition digraph.**  (So `minLen` is the
directed distance from `init` into the goal set, i.e. the quantity whose class maximum is the
directed diameter.) -/
theorem reach_iff_exists_tog (T : Task (Fin n)) (S S' : State (Fin n)) :
    Relation.ReflTransGen (Edge T) S S' ↔ ∃ L : List (Lit (Fin n)), TogValid T S L ∧ togRun S L = S' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], trivial, rfl⟩
    | tail _ hedge ih =>
      obtain ⟨L, hL, hLr⟩ := ih
      obtain ⟨e, hen, hc⟩ := hedge
      refine ⟨L ++ [e], ?_, ?_⟩
      · rw [togValid_append]
        exact ⟨hL, by rw [hLr]; exact ⟨hen, trivial⟩⟩
      · rw [togRun_append, hLr]
        exact hc.symm
  · rintro ⟨L, hL, rfl⟩
    induction L generalizing S with
    | nil => exact Relation.ReflTransGen.refl
    | cons e t ih =>
      obtain ⟨hen, htl⟩ := hL
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨e, hen, rfl⟩)
        (ih (togStep S e) htl)

/-- **Monotonicity of the dictionary.**  If every block of `T'` is contained in the corresponding
block of `T`, then `T` is a relaxation of `T'`: every legal toggle sequence of `T'` is one of
`T`, so `T` is solvable whenever `T'` is and is no longer. -/
theorem togValid_mono {T T' : Task (Fin n)} (h : ∀ e, preLit T' e ⊆ preLit T e) :
    ∀ (L : List (Lit (Fin n))) (S : State (Fin n)), TogValid T' S L → TogValid T S L
  | [], _, _ => trivial
  | e :: t, S, hL => by
    obtain ⟨⟨l, hl, hsat⟩, htl⟩ := hL
    exact ⟨⟨l, h e hl, hsat⟩, togValid_mono h t (togStep S e) htl⟩

/-- The profile order **is** the action-inclusion order. -/
theorem preLit_subset_iff_acts_subset {T T' : Task (Fin n)} :
    (∀ e, preLit T' e ⊆ preLit T e) ↔ T'.acts ⊆ T.acts := by
  constructor
  · intro h a ha
    rw [mem_acts_iff_preLit]
    exact h a.eff (preLit_mem_of_mem_acts ha)
  · intro h e l hl
    rw [mem_preLit] at hl
    obtain ⟨a, ha, he, hp⟩ := hl
    rw [mem_preLit]
    exact ⟨a, h ha, he, hp⟩

/-- **Relaxing the profile can only shorten the optimum.**  By `preLit_subset_iff_acts_subset`
the hypothesis is literally `T'.acts ⊆ T.acts`, so this is `Gauge.minLen_acts_mono` restated in
the dictionary's language and re-proved through the toggle semantics: it is a consistency check
between the two vocabularies, not new mathematics. -/
theorem minLen_le_of_preLit_subset {T T' : Task (Fin n)} (hi : T'.init = T.init)
    (hg : T'.goal = T.goal) (h : ∀ e, preLit T' e ⊆ preLit T e) (hT : T'.Solvable) :
    T.Solvable ∧ minLen T ≤ minLen T' := by
  obtain ⟨L, hL, hgoal, hlen⟩ := exists_tog_of_minLen T' hT
  have hL' : TogValid T T.init L := togValid_mono h L T.init (by rwa [hi] at hL)
  have hgoal' : ∀ l ∈ T.goal, (togRun T.init L).Sat l := by
    have h2 := hgoal
    rw [hi] at h2
    rw [← hg]
    exact h2
  refine ⟨(solvable_iff_exists_tog T).2 ⟨L, hL', hgoal'⟩, ?_⟩
  have := minLen_le_of_tog T L hL' hgoal'
  omega

end BlockDict

end Strips11

/-! ### Axiom audit (moved into the file: the standing rule is that the audit lives here) -/

#print axioms Strips11.BlockDict.mem_acts_iff_preLit
#print axioms Strips11.BlockDict.blocked_iff_vars
#print axioms Strips11.BlockDict.exists_blocked_iff_disjoint
#print axioms Strips11.BlockDict.exists_task_blocking
#print axioms Strips11.BlockDict.exists_task_digraph
#print axioms Strips11.BlockDict.solvable_iff_exists_tog
#print axioms Strips11.BlockDict.reach_iff_exists_tog
#print axioms Strips11.BlockDict.minLen_isLeast_tog
#print axioms Strips11.BlockDict.exists_tog_of_minLen
#print axioms Strips11.BlockDict.minLen_le_of_tog
#print axioms Strips11.BlockDict.exists_tog_le_two_pow_sub_one
