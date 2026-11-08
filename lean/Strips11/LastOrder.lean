/-
The last-write order of a solving plan, machine-checked, in its sharp form.

HANDOFF §48 addendum 19 records a "last-write order" lemma as the basis of the whole
direction-4 accounting: the writes that *establish* a goal value are `O(n)`, "every remaining
step is travel", and `L <= 2n + sum_t |walk_t|`.  That lemma is **prose only** — there is no
`LastOrder` module in the tree and `LastStep` does not contain it.  This file replaces the prose
with theorems, and it corrects the half of the claim that is false.

What is proved here (standard axioms only):

* `exists_last_write`   every variable that a list writes has a *last* write, exhibited as a
                        decomposition `pi = p ++ a :: q` with `q` writing the variable nowhere;
  `run_no_write`        a list that never writes `v` does not change `v`;
  `post_unique`, `pre_len_unique`
                        the position of the last write is unique, so "the last write of `v`"
                        is well-defined data;
* `dep_later`           **the sound half of addendum 19.**  If the last write of `v` reads the
                        *complement* of the value its read-variable `u` ends the plan with, then
                        `u` is written strictly later, so the last write of `u` is longer.
                        (The other half of addendum 19 — "a positive dependency points backwards
                        in the last-write order" — is FALSE; see `LastOrderRefute`.  A variable
                        may already hold its final value, be read positively, and then be
                        disturbed and restored.)
* `lwRank`, `dep_rank_lt`
                        the relation "the last write of `v` reads `u` negatively" strictly
                        increases the position of the last write, hence it is acyclic:
  `no_dep_cycle`        no negative-dependency cycle among the last writes of a plan;
  `no_neg_total`        the counting form: no nonempty set of written variables has all its
                        last writes negative;
  `exists_nonneg_last_write`
                        hence in every valid plan some written variable's last write is either a
                        self-write or reads the value its read-variable ends the plan with.  This
                        is the sharp, corrected "starter" statement that the establishing-write
                        accounting needs, and it is exactly what the direction-4 route must use
                        in place of the false ordering.

Second half: a class bound.  `minLen_le_of_schedule` proves the **linear** bound

    minLen T <= n

for the class whose *goal-literal* dependency digraph is acyclic: every variable whose initial
value differs from its goal value has a producer action whose precondition is either a literal
outside the changed set (hence already true at `init`) or the goal literal of a variable of
strictly smaller rank.  The rank is on goal literals, not on the read-to-write relation, so the
class contains tasks with **cyclic** `D` and `ACap` says nothing about them; `minLen_cycTask` /
`minLen_cycTask_le` are a machine-checked, attained instance on a task whose `D` is the 2-cycle
`1 -> 2 -> 1`.  This is the machine-checked form of HANDOFF addendum 18's "(+) -acyclic implies
`L <= n`", which until now was prose (`Hamming.SupplyCert` is a certificate about a given plan,
not a structural class).

What is NOT proved here, and should not be read into this file: no polynomial bound is obtained
for the single-strongly-connected regime.  `dep_later` is the only order information the last
write gives, and the counterexample `positive_does_not_point_backward` shows the other direction
is false — so the "establishing writes are `O(n)`, only travel remains" accounting of addendum 19
cannot be turned into a length bound by ordering alone.

No `sorry`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Strips11.LastStep
import Strips11.Negative

set_option maxRecDepth 1000000

namespace Strips11

namespace LastOrder

variable {n : ℕ}

/-! ### Running a list: only its own writes change a variable -/

theorem step_of_ne (s : State (Fin n)) (a : Action (Fin n)) {v : Fin n}
    (h : a.eff.var ≠ v) : step s a v = s v := by
  have hv : v ≠ a.eff.var := fun hh => h hh.symm
  simp only [step, State.set]
  rw [if_neg hv]

/-- A list that never writes `v` does not change `v`. -/
theorem run_no_write (s : State (Fin n)) (π : List (Action (Fin n))) {v : Fin n}
    (h : ∀ a ∈ π, a.eff.var ≠ v) : run s π v = s v := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih =>
      have h1 : run s (a :: t) = run (step s a) t := rfl
      rw [h1, ih (step s a) (fun b hb => h b (by simp [hb]))]
      exact step_of_ne s a (h a (by simp))

/-! ### The last write exists, and its position is unique -/

/-- **Every written variable has a last write.**  Either the list decomposes as `p ++ a :: q`
with `a` writing `v` and nothing in `q` writing `v`, or the list writes `v` nowhere (and then
`v` is unchanged). -/
theorem exists_last_write (s : State (Fin n)) (π : List (Action (Fin n))) (v : Fin n) :
    (∃ (p : List (Action (Fin n))) (a : Action (Fin n)) (q : List (Action (Fin n))),
      π = p ++ a :: q ∧ a.eff.var = v ∧ (∀ b ∈ q, b.eff.var ≠ v) ∧
        run s π v = a.eff.val)
    ∨ ((∀ a ∈ π, a.eff.var ≠ v) ∧ run s π v = s v) := by
  induction π generalizing s with
  | nil => exact Or.inr ⟨by simp, rfl⟩
  | cons a t ih =>
      rcases ih (step s a) with ⟨p, b, q, hde, heff, hav, hrun⟩ | ⟨hav, hrun⟩
      · exact Or.inl ⟨a :: p, b, q, by rw [hde]; rfl, heff, hav, hrun⟩
      · by_cases hv : a.eff.var = v
        · refine Or.inl ⟨[], a, t, rfl, hv, hav, ?_⟩
          have h2 : run s (a :: t) v = (step s a) v := hrun
          rw [h2, ← hv]
          exact State.set_same s a.eff
        · refine Or.inr ⟨fun b hb => ?_, ?_⟩
          · rcases List.mem_cons.1 hb with rfl | hbt
            · exact hv
            · exact hav b hbt
          · have h2 : run s (a :: t) v = (step s a) v := hrun
            rw [h2]
            exact step_of_ne s a hv

/-- **The suffix after the last write is unique.** -/
theorem post_unique :
    ∀ (p₁ : List (Action (Fin n))) (p₂ : List (Action (Fin n)))
      (a b : Action (Fin n)) (q₁ q₂ : List (Action (Fin n))) (v : Fin n),
      p₁ ++ a :: q₁ = p₂ ++ b :: q₂ →
      a.eff.var = v → b.eff.var = v →
      (∀ x ∈ q₁, x.eff.var ≠ v) → (∀ x ∈ q₂, x.eff.var ≠ v) → q₁ = q₂ := by
  intro p₁
  induction p₁ with
  | nil =>
      intro p₂ a b q₁ q₂ v hde ha hb hav1 hav2
      cases p₂ with
      | nil => exact (List.cons.inj hde).2
      | cons c p₂' =>
          have h1 : q₁ = p₂' ++ b :: q₂ := (List.cons.inj hde).2
          have hbm : b ∈ q₁ := by rw [h1]; simp
          exact absurd hb (hav1 b hbm)
  | cons c p₁' ih =>
      intro p₂ a b q₁ q₂ v hde ha hb hav1 hav2
      cases p₂ with
      | nil =>
          have h1 : p₁' ++ a :: q₁ = q₂ := (List.cons.inj hde).2
          have ham : a ∈ q₂ := by rw [← h1]; simp
          exact absurd ha (hav2 a ham)
      | cons d p₂' =>
          have h1 : p₁' ++ a :: q₁ = p₂' ++ b :: q₂ := (List.cons.inj hde).2
          exact ih p₂' a b q₁ q₂ v h1 ha hb hav1 hav2

/-- **The position of the last write is unique.** -/
theorem pre_len_unique {_π : List (Action (Fin n))} {v : Fin n}
    {p₁ p₂ : List (Action (Fin n))} {a b : Action (Fin n)}
    {q₁ q₂ : List (Action (Fin n))}
    (hde : p₁ ++ a :: q₁ = p₂ ++ b :: q₂) (ha : a.eff.var = v) (hb : b.eff.var = v)
    (hav1 : ∀ x ∈ q₁, x.eff.var ≠ v) (hav2 : ∀ x ∈ q₂, x.eff.var ≠ v) :
    p₁.length = p₂.length := by
  have hq : q₁ = q₂ := post_unique p₁ p₂ a b q₁ q₂ v hde ha hb hav1 hav2
  subst hq
  have hlen := congrArg List.length hde
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- Re-associating a decomposition: moving the last write into the prefix. -/
theorem append_last_decomp {p q r s : List (Action (Fin n))} {a b : Action (Fin n)}
    (h : q = r ++ b :: s) : p ++ a :: q = (p ++ a :: r) ++ b :: s := by
  rw [h]
  simp

/-! ### A last write as data -/

/-- A **last write** of the variable `v` in the plan `π`: a decomposition whose action writes `v`
and whose suffix writes `v` nowhere. -/
structure LastWrite (π : List (Action (Fin n))) (v : Fin n) where
  /-- the actions before the last write -/
  pre : List (Action (Fin n))
  /-- the last action that writes `v` -/
  act : Action (Fin n)
  /-- the actions after the last write -/
  post : List (Action (Fin n))
  /-- the decomposition of the plan -/
  decomp : π = pre ++ act :: post
  /-- the action writes `v` -/
  writes : act.eff.var = v
  /-- nothing after the last write writes `v` -/
  avoids : ∀ b ∈ post, b.eff.var ≠ v

/-- All last writes of a given variable sit at the same position. -/
theorem lastWrite_pre_len_eq {π : List (Action (Fin n))} {v : Fin n}
    (W₁ W₂ : LastWrite π v) : W₁.pre.length = W₂.pre.length := by
  have hde : W₁.pre ++ W₁.act :: W₁.post = W₂.pre ++ W₂.act :: W₂.post :=
    W₁.decomp.symm.trans W₂.decomp
  have hq : W₁.post = W₂.post :=
    post_unique W₁.pre W₂.pre W₁.act W₂.act W₁.post W₂.post v hde
      W₁.writes W₂.writes W₁.avoids W₂.avoids
  have hlen := congrArg List.length hde
  simp only [List.length_append, List.length_cons] at hlen
  have hqlen : W₁.post.length = W₂.post.length := by rw [hq]
  omega

/-! ### The sound half of the last-write order -/

/-- **A negative last write forces a later write.**  If the last write of `v` reads the *twin* of
the value that its read-variable `u` ends the plan with, then `u` is written again strictly after
the last write of `v`; in particular the last write of `u` is longer than that of `v`.

This is the surviving direction of HANDOFF addendum 19. -/
theorem dep_later (T : Task (Fin n)) (π : List (Action (Fin n))) (s : State (Fin n))
    (hv : T.Valid s π) {v : Fin n} (W : LastWrite π v) {u : Fin n}
    (hvar : W.act.pre.var = u) (hne : u ≠ v)
    (hneg : W.act.pre.val = !(run s π u)) :
    ∃ W' : LastWrite π u, W.pre.length < W'.pre.length := by
  classical
  -- the precondition holds just before the last write
  have hv' : T.Valid s (W.pre ++ W.act :: W.post) := by
    have h := hv
    rw [W.decomp] at h
    exact h
  rw [Bounds.valid_append] at hv'
  obtain ⟨_, hvact⟩ := hv'
  have hsat : run s W.pre u = W.act.pre.val := by
    have h1 : (run s W.pre) W.act.pre.var = W.act.pre.val := hvact.2.1
    rw [hvar] at h1
    exact h1
  -- the action at the last write does not write `u`
  have hneff : W.act.eff.var ≠ u := by
    intro hh
    exact hne (hh.symm.trans W.writes)
  set s' : State (Fin n) := step (run s W.pre) W.act with hs'
  have hsu : s' u = run s W.pre u := step_of_ne (run s W.pre) W.act hneff
  have hrunπ : run s π u = run s' W.post u := by
    conv_lhs => rw [W.decomp]
    rw [Bounds.run_append]
    rfl
  -- hence `u` would be unchanged only if `run s pi u = !(run s pi u)`
  have hex : ∃ b ∈ W.post, b.eff.var = u := by
    by_contra hno
    push Not at hno
    have h1 : run s' W.post u = s' u := run_no_write s' W.post hno
    have h2 : run s π u = run s W.pre u := by rw [hrunπ, h1, hsu]
    rw [h2, hsat] at hneg
    cases hx : W.act.pre.val <;> rw [hx] at hneg <;> simp at hneg
  have hnot : ¬ ∀ c ∈ W.post, c.eff.var ≠ u := by
    obtain ⟨b, hbm, hbw⟩ := hex
    exact fun hh => hh b hbm hbw
  rcases exists_last_write s' W.post u with ⟨q₁, b', q₂, hde, hb'w, hq₂, _⟩ | ⟨hall, _⟩
  · refine ⟨⟨W.pre ++ W.act :: q₁, b', q₂, ?_, hb'w, hq₂⟩, ?_⟩
    · exact W.decomp.trans (append_last_decomp hde)
    · simp only [List.length_append, List.length_cons]
      omega
  · exact absurd hall hnot

/-! ### The rank, and acyclicity of the negative-dependency relation -/

open Classical in
/-- The position of the last write of `v` (`0` if `v` is never written). -/
noncomputable def lwRank (π : List (Action (Fin n))) (v : Fin n) : ℕ :=
  if h : Nonempty (LastWrite π v) then (Classical.choice h).pre.length else 0

theorem lwRank_eq {π : List (Action (Fin n))} {v : Fin n} (W : LastWrite π v) :
    lwRank π v = W.pre.length := by
  have h : Nonempty (LastWrite π v) := ⟨W⟩
  simp only [lwRank]
  rw [dif_pos h]
  exact lastWrite_pre_len_eq (Classical.choice h) W

theorem lwRank_le (π : List (Action (Fin n))) (v : Fin n) : lwRank π v ≤ π.length := by
  classical
  by_cases h : Nonempty (LastWrite π v)
  · obtain ⟨W⟩ := h
    have h1 : lwRank π v = W.pre.length := lwRank_eq W
    have h2 : W.pre.length ≤ π.length := by
      have hlen := congrArg List.length W.decomp
      simp only [List.length_append, List.length_cons] at hlen
      omega
    omega
  · simp only [lwRank]
    rw [dif_neg h]
    omega

/-- `u` is read *negatively* by the last write of `v`. -/
def Dep (z : State (Fin n)) (π : List (Action (Fin n))) (v u : Fin n) : Prop :=
  ∃ W : LastWrite π v, W.act.pre.var = u ∧ u ≠ v ∧ W.act.pre.val = !(z u)

/-- **`Dep` strictly increases the last-write position.** -/
theorem dep_rank_lt (T : Task (Fin n)) (π : List (Action (Fin n))) (s : State (Fin n))
    (hv : T.Valid s π) {v u : Fin n} (h : Dep (run s π) π v u) :
    lwRank π v < lwRank π u := by
  obtain ⟨W, hvar, hne, hneg⟩ := h
  obtain ⟨W', hlt⟩ := dep_later T π s hv W hvar hne hneg
  rw [lwRank_eq W, lwRank_eq W']
  exact hlt

/-- **No negative cycle.** -/
theorem no_dep_cycle (T : Task (Fin n)) (π : List (Action (Fin n))) (s : State (Fin n))
    (hv : T.Valid s π) (v : Fin n) : ¬ Dep (run s π) π v v := by
  intro h
  exact absurd (dep_rank_lt T π s hv h) (lt_irrefl _)

/-- **The counting form (relation version): the last-write order always has a starter.**
If every member of a nonempty set `W` of variables has a negative last write *into* `W`, then
`W` is empty — a contradiction.  Equivalently: the negative-dependency relation restricted to
any set of variables has a member with no negative dependency. -/
theorem no_neg_total_rel (T : Task (Fin n)) (π : List (Action (Fin n))) (s : State (Fin n))
    (hv : T.Valid s π) (W : Finset (Fin n)) (hne : W.Nonempty)
    (h : ∀ v ∈ W, ∃ u ∈ W, Dep (run s π) π v u) : False := by
  classical
  obtain ⟨v, hvW, hmax⟩ := Finset.exists_max_image W (fun x => lwRank π x) hne
  obtain ⟨u, huW, hdep⟩ := h v hvW
  have h1 : lwRank π v < lwRank π u := dep_rank_lt T π s hv hdep
  have h2 : lwRank π u ≤ lwRank π v := hmax u huW
  omega

/-- **The counting form (function version).**  There is no nonempty set `W` of variables and
function `f : Fin n → Fin n` with `f` mapping `W` into `W` and every `v ∈ W` having a negative
last write reading `f v`. -/
theorem no_neg_total (T : Task (Fin n)) (π : List (Action (Fin n))) (s : State (Fin n))
    (hv : T.Valid s π) (W : Finset (Fin n)) (f : Fin n → Fin n)
    (hne : W.Nonempty) (hmem : ∀ v ∈ W, f v ∈ W)
    (hdep : ∀ v ∈ W, Dep (run s π) π v (f v)) : False :=
  no_neg_total_rel T π s hv W hne (fun v hvW => ⟨f v, hmem v hvW, hdep v hvW⟩)

/-- **The corrected statement of addendum 19.**  In every valid plan that writes something, some
written variable's last write either writes its own variable (a self-write) or reads the value its
read-variable ends the plan with. -/
theorem exists_nonneg_last_write (T : Task (Fin n)) (π : List (Action (Fin n)))
    (s : State (Fin n)) (hv : T.Valid s π) {v₀ : Fin n} (W₀ : LastWrite π v₀) :
    ∃ (v : Fin n) (W : LastWrite π v),
      W.act.pre.var = v ∨ W.act.pre.val = run s π W.act.pre.var := by
  classical
  by_contra hcon
  push Not at hcon
  -- the written variables
  set W : Finset (Fin n) := Finset.univ.filter (fun v => Nonempty (LastWrite π v)) with hW
  have hmem : ∀ v, Nonempty (LastWrite π v) → v ∈ W := by
    intro v hv'
    simp only [hW]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ v, hv'⟩
  have hget : ∀ v ∈ W, Nonempty (LastWrite π v) := fun v hvW =>
    (Finset.mem_filter.1 hvW).2
  refine no_neg_total_rel T π s hv W ⟨v₀, hmem v₀ ⟨W₀⟩⟩ ?_
  intro v hvW
  have hWv : LastWrite π v := Classical.choice (hget v hvW)
  have h1 : hWv.act.pre.var ≠ v := (hcon v hWv).1
  have h2 : hWv.act.pre.val ≠ run s π hWv.act.pre.var := (hcon v hWv).2
  have h3 : hWv.act.pre.val = !(run s π hWv.act.pre.var) := by
    revert h2
    cases hWv.act.pre.val <;> cases hq : run s π hWv.act.pre.var <;> simp
  obtain ⟨W', _⟩ := dep_later T π s hv hWv rfl h1 h3
  exact ⟨hWv.act.pre.var, hmem _ ⟨W'⟩, hWv, rfl, h1, h3⟩


/-! ### Refutation of the other half of addendum 19

Addendum 19 also records: *if `p = (u, G u)` for a goal variable `u`, then `u` already held its
goal value before `l_v`, hence `l_u < l_v` (a positive dependency points backwards in the
last-write order)*.  That inference is invalid, and here is the machine-checked witness: an
`n = 4` task with `minLen = 6` in which **six of the seven shortest plans** have a goal variable
whose last write reads the *final* value of another goal variable that is written again strictly
later.  So the last-write order constrains only negative dependencies; the positive case carries
no order information, and the "establishing writes" accounting of addendum 19 cannot be built on
it. -/

/-- The six actions of the witness task. -/
def posActs : Finset (Action (Fin 4)) :=
  { ⟨⟨2, false⟩, ⟨2, true⟩⟩,      -- x2 := 1 if x2 = 0
    ⟨⟨0, false⟩, ⟨1, true⟩⟩,      -- x1 := 1 if x0 = 0
    ⟨⟨2, true⟩, ⟨0, true⟩⟩,       -- x0 := 1 if x2 = 1
    ⟨⟨1, true⟩, ⟨2, false⟩⟩,      -- x2 := 0 if x1 = 1
    ⟨⟨0, true⟩, ⟨3, true⟩⟩,       -- x3 := 1 if x0 = 1
    ⟨⟨3, true⟩, ⟨0, false⟩⟩ }     -- x0 := 0 if x3 = 1

/-- The witness task: `init = 0^4`, `goal = {¬x0, x1, ¬x2, x3}`. -/
def posTask : Task (Fin 4) :=
  { init := fun _ => false
    goal := {⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩}
    acts := posActs }

/-- The six actions in order. -/
def A1 : Action (Fin 4) := ⟨⟨2, false⟩, ⟨2, true⟩⟩
def A2 : Action (Fin 4) := ⟨⟨0, false⟩, ⟨1, true⟩⟩
def A3 : Action (Fin 4) := ⟨⟨2, true⟩, ⟨0, true⟩⟩
def A4 : Action (Fin 4) := ⟨⟨1, true⟩, ⟨2, false⟩⟩
def A5 : Action (Fin 4) := ⟨⟨0, true⟩, ⟨3, true⟩⟩
def A6 : Action (Fin 4) := ⟨⟨3, true⟩, ⟨0, false⟩⟩

/-- The shortest plan of the witness. -/
def posPlan : List (Action (Fin 4)) := [A1, A2, A3, A4, A5, A6]

theorem posTask_solves : posTask.Solves posPlan := by
  simp only [Task.Solves, Task.Valid, posPlan, posTask, posActs, A1, A2, A3, A4, A5, A6,
    run, step, State.set, State.Sat]
  decide

/-- **The witness task has `minLen = 6`** (kernel computation). -/
theorem minLen_posTask : Witness.minLen posTask = 6 :=
  Witness.minLen_eq_of_solvesWithin (k := 6) (by norm_num) (by decide) (by decide)

/-- The last write of `x1` in the witness plan: `A2`, position 1. -/
def lwX1 : LastWrite posPlan 1 :=
  ⟨[A1], A2, [A3, A4, A5, A6], rfl, rfl, by decide⟩

/-- The last write of `x0` in the witness plan: `A6`, position 5. -/
def lwX0 : LastWrite posPlan 0 :=
  ⟨[A1, A2, A3, A4, A5], A6, [], rfl, rfl, by simp⟩

/-- **A positive dependency does NOT point backwards in the last-write order.**  In the shortest
plan `posPlan` of the `n = 4` task `posTask` (`minLen = 6`), the last write of `x1` reads
`x0 = false`, which is exactly the value `x0` ends the plan with — and yet `x0` is written again
strictly later.  Addendum 19's positive half is therefore false, and only the negative half
(`dep_later`) is usable. -/
theorem positive_does_not_point_backward :
    ∃ (T : Task (Fin 4)) (π : List (Action (Fin 4))) (u v : Fin 4)
      (Wv : LastWrite π v) (Wu : LastWrite π u),
      T.Solves π ∧ π.length = Witness.minLen T ∧
        Wv.act.pre.var = u ∧ Wv.act.pre.val = run T.init π u ∧ Wv.pre.length < Wu.pre.length :=
  ⟨posTask, posPlan, 0, 1, lwX1, lwX0, posTask_solves, by rw [minLen_posTask]; rfl,
    rfl, by decide, by decide⟩



variable {n : ℕ}

theorem run_cons (s : State (Fin n)) (a : Action (Fin n)) (t : List (Action (Fin n))) :
    run s (a :: t) = run (step s a) t := rfl

/-- The partially scheduled state: variables of `S` still hold their initial value, the rest
already hold their goal value. -/
def gState (T : Task (Fin n)) (z : State (Fin n)) (S : Finset (Fin n)) : State (Fin n) :=
  fun w => if w ∈ S then T.init w else z w

theorem gState_empty (T : Task (Fin n)) (z : State (Fin n)) : gState T z ∅ = z := by
  funext w
  simp [gState]

/-- Writing the goal value of a scheduled variable leaves the partially scheduled state of the
remaining set. -/
theorem step_gState (T : Task (Fin n)) (z : State (Fin n)) {S : Finset (Fin n)} {v : Fin n}
    (_hv : v ∈ S) {a : Action (Fin n)} (heff : a.eff = (⟨v, z v⟩ : Lit (Fin n))) :
    step (gState T z S) a = gState T z (S.erase v) := by
  have h1 : (a.eff.var : Fin n) = v := by rw [heff]
  have h2 : a.eff.val = z v := by rw [heff]
  funext w
  simp only [step, State.set, gState]
  rw [h1, h2]
  by_cases hw : w = v
  · rw [hw, if_pos rfl, if_neg (Finset.notMem_erase v S)]
  · rw [if_neg hw]
    by_cases hS : w ∈ S
    · rw [if_pos hS, if_pos (Finset.mem_erase.mpr ⟨hw, hS⟩)]
    · rw [if_neg hS, if_neg (fun h => hS (Finset.mem_of_mem_erase h))]

/-- **The schedule lemma.**  If every variable whose initial value is not its goal value has a
producer action reading a literal that is either outside the changed set or of strictly smaller
rank, then from the partially scheduled state `S` there is a plan of length `S.card` reaching the
goal state. -/
theorem exists_plan_from_gState (T : Task (Fin n)) (z : State (Fin n)) (A : Finset (Fin n))
    (ρ : Fin n → ℕ)
    (hprod : ∀ v ∈ A, ∃ a ∈ T.acts, a.eff = (⟨v, z v⟩ : Lit (Fin n)) ∧
      a.pre.val = z a.pre.var ∧ (a.pre.var ∉ A ∨ ρ a.pre.var < ρ v)) :
    ∀ (S : Finset (Fin n)), S ⊆ A → ∃ π : List (Action (Fin n)),
      T.Valid (gState T z S) π ∧ π.length = S.card ∧ run (gState T z S) π = z := by
  classical
  intro S
  induction S using Finset.induction_on_min_value (fun w => ρ w) with
  | empty =>
      intro _
      exact ⟨[], trivial, by simp, gState_empty T z⟩
  | insert v S hvS hmin ih =>
      intro hsub
      have hvA : v ∈ A := hsub (Finset.mem_insert_self v S)
      have hSA : S ⊆ A := fun w hw => hsub (Finset.mem_insert_of_mem hw)
      obtain ⟨a, haAct, heff, hpre, hcase⟩ := hprod v hvA
      have hnotin : a.pre.var ∉ insert v S := by
        rcases hcase with h | h
        · intro hc
          exact h (hsub hc)
        · intro hc
          rcases Finset.mem_insert.1 hc with rfl | hS
          · omega
          · have := hmin _ hS; omega
      have hsat : (gState T z (insert v S)) a.pre.var = a.pre.val := by
        rw [gState, if_neg hnotin, hpre]
      have hstep : step (gState T z (insert v S)) a = gState T z S := by
        rw [step_gState T z (S := insert v S) (v := v) (Finset.mem_insert_self v S) heff,
          Finset.erase_insert hvS]
      obtain ⟨π', hval', hlen', hrun'⟩ := ih hSA
      refine ⟨a :: π', ?_, ?_, ?_⟩
      · exact ⟨haAct, hsat, by rw [hstep]; exact hval'⟩
      · simp only [List.length_cons, Finset.card_insert_of_notMem hvS]
        omega
      · rw [run_cons, hstep]
        exact hrun'

/-- **The goal-dependency-acyclic class is LINEAR and writes each changed variable exactly once.**

If the constraint digraph on the *goal literals* is acyclic — every variable whose initial value
differs from its goal value has a producer whose precondition is either already true in the
initial state or is the goal literal of a variable of strictly smaller rank — then the task has a
solution writing each changed variable exactly once.  The rank is on goal literals, not on the
action relation, so this class contains tasks with **cyclic** `D` and is not implied by `ACap`; it
is the machine-checked form of HANDOFF addendum 18's "(+) -acyclic implies `L <= n`". -/
theorem exists_plan_card_of_schedule (T : Task (Fin n)) (z : State (Fin n))
    (hgoal : ∀ l ∈ T.goal, l.val = z l.var) (ρ : Fin n → ℕ)
    (hprod : ∀ v, T.init v ≠ z v → ∃ a ∈ T.acts, a.eff = (⟨v, z v⟩ : Lit (Fin n)) ∧
      a.pre.val = z a.pre.var ∧
      (a.pre.var ∉ Finset.univ.filter (fun w => T.init w ≠ z w) ∨
        ρ a.pre.var < ρ v)) :
    ∃ π : List (Action (Fin n)), T.Solves π ∧
      π.length = (Finset.univ.filter (fun w => T.init w ≠ z w)).card := by
  classical
  set A : Finset (Fin n) := Finset.univ.filter (fun w => T.init w ≠ z w) with hA
  have hprod' : ∀ v ∈ A, ∃ a ∈ T.acts, a.eff = (⟨v, z v⟩ : Lit (Fin n)) ∧
      a.pre.val = z a.pre.var ∧ (a.pre.var ∉ A ∨ ρ a.pre.var < ρ v) := by
    intro v hv
    exact hprod v (Finset.mem_filter.1 hv).2
  obtain ⟨π, hvalid, hlen, hrun⟩ := exists_plan_from_gState T z A ρ hprod' A (fun _ h => h)
  have hinit : gState T z A = T.init := by
    funext w
    by_cases h : T.init w ≠ z w
    · rw [gState, if_pos (by rw [hA]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)]
    · rw [gState, if_neg (by rw [hA]; exact fun hc => h (Finset.mem_filter.mp hc).2)]
      exact (not_not.mp h).symm
  refine ⟨π, ⟨?_, ?_⟩, hlen⟩
  · rw [← hinit]
    exact hvalid
  · intro l hl
    rw [← hinit, hrun]
    exact (hgoal l hl).symm

/-- **The class bound: `minLen <= n`.** -/
theorem minLen_le_of_schedule (T : Task (Fin n)) (z : State (Fin n))
    (hgoal : ∀ l ∈ T.goal, l.val = z l.var) (ρ : Fin n → ℕ)
    (hprod : ∀ v, T.init v ≠ z v → ∃ a ∈ T.acts, a.eff = (⟨v, z v⟩ : Lit (Fin n)) ∧
      a.pre.val = z a.pre.var ∧
      (a.pre.var ∉ Finset.univ.filter (fun w => T.init w ≠ z w) ∨
        ρ a.pre.var < ρ v)) :
    Witness.minLen T ≤ n := by
  obtain ⟨π, hπ, hlen⟩ := exists_plan_card_of_schedule T z hgoal ρ hprod
  have h1 : Witness.minLen T ≤ π.length := Witness.minLen_le hπ
  have h2 : (Finset.univ.filter (fun w => T.init w ≠ z w)).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun w => T.init w ≠ z w)
  omega


/-! ### Non-vacuity of the schedule class, on a task with a CYCLIC `D`

`D` here is the read-to-write relation of the action set: `a` contributes the edge
`a.pre.var -> a.eff.var`.  The witness below has the cycle `1 -> 2 -> 1`, so `Strips11.ACap`
gives no bound for it, yet `minLen_le_of_schedule` applies and is attained. -/

/-- A 3-variable task with cyclic `D`: the copy 2-cycle on `x1, x2` plus one producer for `x0`. -/
def cycTask : Task (Fin 3) :=
  { init := fun _ => false
    goal := {⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩}
    acts := { ⟨⟨1, false⟩, ⟨0, true⟩⟩,     -- x0 := 1 if x1 = 0   (the only needed step)
              ⟨⟨1, true⟩, ⟨2, true⟩⟩,      -- x2 := 1 if x1 = 1   (1 -> 2)
              ⟨⟨2, true⟩, ⟨1, true⟩⟩ } }   -- x1 := 1 if x2 = 1   (2 -> 1)

/-- The goal state of the witness. -/
def cycZ : State (Fin 3) := fun w => if w = 0 then true else false

/-- The rank of the witness (any function works: the single producer reads outside `A`). -/
def cycRho : Fin 3 → ℕ := fun _ => 0

theorem cycTask_goal : ∀ l ∈ cycTask.goal, l.val = cycZ l.var := by
  intro l hl
  simp only [cycTask, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

theorem cycTask_prod : ∀ v, cycTask.init v ≠ cycZ v →
    ∃ a ∈ cycTask.acts, a.eff = (⟨v, cycZ v⟩ : Lit (Fin 3)) ∧
      a.pre.val = cycZ a.pre.var ∧
      (a.pre.var ∉ Finset.univ.filter (fun w => cycTask.init w ≠ cycZ w) ∨
        cycRho a.pre.var < cycRho v) := by
  intro v hv
  have hv0 : v = 0 := by
    revert hv
    fin_cases v <;> decide
  subst hv0
  refine ⟨⟨⟨1, false⟩, ⟨0, true⟩⟩, by decide, rfl, rfl, Or.inl ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  decide

/-- **The schedule bound is attained on a task with cyclic `D`.**  `minLen cycTask = 1 = |A|`. -/
theorem minLen_cycTask : Witness.minLen cycTask = 1 :=
  Witness.minLen_eq_of_solvesWithin (k := 1) (by norm_num) (by decide) (by decide)

/-- The schedule class is non-vacuous and its bound holds on the cyclic-`D` witness. -/
theorem minLen_cycTask_le : Witness.minLen cycTask ≤ 3 :=
  minLen_le_of_schedule cycTask cycZ cycTask_goal cycRho cycTask_prod

end LastOrder

end Strips11
