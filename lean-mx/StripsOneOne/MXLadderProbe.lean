import StripsOneOne.MXSlideProbe

/-!
# Ladder probe: star routers, gain, and why residue absorption fails (§47, HD round 2)

**Formal results.**
* `nExit`: moves of `z` out of `s` in `[a, b)`.
* **`flow_conservation`**: without loops in the digraphs, for every token `z` and state `s`,
  `#enter(s) + [z on s at a] = #exit(s) + [z on s at b]`: the visit counts of a token's walk in its
  digraph are a flow with source/sink at the start/end state.
* **`hub_exit`** / **`star_count`** (**star router = adder**): if every arc of `z` touches a hub
  state `e` (e.g. `D_z = e ↔ f, e ↔ g`), then the moves of `z` into non-hub states are exactly its
  exits from `e`, so `#enter(non-hub) + [z on e at b] = #enter(e) + [z on e at a]`.  For a closed
  walk the hub count is the *sum* of the petal counts: the gain element of a doubling ladder.
* **`swap_moves`** (diamond): consecutive moves of different tokens that do not enter each
  other's twins commute.  Persistence (`ret_persist`) + diamond = a concurrent hole system without
  intra-token choice is one trace; any order ideal of it is reachable, which is how a cheapest
  run *stops early* by deferring pending holes.

**Paper analysis (ro/sec47/paths.md HD-3, HD-4).**
* *Router as a delay element*: a router emits on its old pointer and stores the arrival wire, so
  its output word is its input word delayed by one; `D_u` constrains the input word to be a walk.
  Star (`e ↔ f, e ↔ g`): petal arrivals are sent down `e`, an `e`-arrival is sent back along the
  last petal (depth-one return stack).  Rotor (`f → g → h → f`): accepts `h, f, g, h, …`.
* *Pipelined doubler* (level `i` = star `u_i` with petals `f_i, g_i` into rotor `v_i`, rotor's
  third wire `h_i = e_{i+1}`; rest: `u@e, v@g`, hole `f` parked at `v`).  A call on `h` produces
  an immediate acknowledgement up `h` and two sequential subcalls down `e`; with `star_count` and
  the rotor's equal counts the level maps `x` calls to `2x` subcalls exactly when it returns to
  rest.  It is concurrent (no single control), so `det_exact` does not apply, and it fails for a
  deeper reason: **pending holes are invisible**.  After the first subcall returns, the level is
  back in its rest *configuration* with the hole `f` now heading `u` (the pending second subcall);
  a configuration does not record headings, so the all-rest target is reached by the order ideal
  "one subcall per level" in `O(n)` moves.  In counting terms this is the free `±1` of the
  hole `f` (initial/final hole wires are the only places where `nEnt_twin_le` is not an equality),
  giving `x_i = 2 x_{i+1} − 1`, fixed point `1`.
* *Gain = slack*: a petal router of gain `a` closes `a − 1` cycles, i.e. brings `a − 1` holes,
  i.e. `a − 1` free `±1`'s: `x = a x' − (a − 1)` has fixed point `1`.  Any doubling needs a
  second, *pending* unit of work stored somewhere; in MX it can only be stored as a hole heading
  a router, which the configuration cannot distinguish from a finished unit.  Sequentialising
  (single control, as `det_exact` needs) turns the pending unit into the D3 residue.

No exponential family is known; nothing here contradicts the polynomial conjecture.
-/

namespace MX
namespace LadderProbe

variable {k m : ℕ}

open Classical in
/-- The number of moves of `z` out of state `s` at times in `[a, b)`. -/
noncomputable def nExit (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k)
    (s : Fin m) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun t => conf t z = s ∧ ∃ x, x ≠ s ∧ o t = some (z, x))).card

open Classical in
/-- The number of moves of `z` into states other than `e` at times in `[a, b)`. -/
noncomputable def nEntOff (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (e : Fin m) (a b : ℕ) :
    ℕ :=
  ((Finset.Ico a b).filter (fun t => ∃ x, x ≠ e ∧ o t = some (z, x))).card

lemma card_Ico_succ (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ico a (b + 1)).filter P).card =
      ((Finset.Ico a b).filter P).card + (if P b then 1 else 0) := by
  rw [Nat.Ico_succ_right_eq_insert_Ico hab, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma nEnt_succ (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (s : Fin m) {a b : ℕ}
    (hab : a ≤ b) :
    nEnt o z s a (b + 1) = nEnt o z s a b + (if o b = some (z, s) then 1 else 0) := by
  classical
  unfold nEnt entSet
  rw [card_Ico_succ _ hab]

lemma nExit_succ (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (z : Fin k) (s : Fin m)
    {a b : ℕ} (hab : a ≤ b) :
    nExit conf o z s a (b + 1) = nExit conf o z s a b +
      (if conf b z = s ∧ ∃ x, x ≠ s ∧ o b = some (z, x) then 1 else 0) := by
  classical
  unfold nExit
  rw [card_Ico_succ _ hab]

/-- **Flow conservation** for one token: entries into `s` plus "start on `s`" equal exits from
`s` plus "end on `s`" (no loops). -/
theorem flow_conservation {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)}
    {L : ℕ} (h : IsRun I conf o L) (hloop : ∀ s, ¬ I.edge s s) (z : Fin k) (s : Fin m) (a : ℕ) :
    ∀ b, a ≤ b → b ≤ L →
      nEnt o z s a b + (if conf a z = s then 1 else 0) =
        nExit conf o z s a b + (if conf b z = s then 1 else 0) := by
  classical
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; simp [nEnt, entSet, nExit]
  | succ b hab ih =>
    intro hbL
    have ih := ih (by omega)
    rw [nEnt_succ o z s hab, nExit_succ conf o z s hab]
    have hstep := h b (by omega)
    cases hot : o b with
    | none =>
      rw [hot] at hstep
      simp only [hstep, reduceCtorEq, exists_false, and_false, ite_false]
      omega
    | some p =>
      obtain ⟨i, x⟩ := p
      rw [hot] at hstep
      obtain ⟨hcan, hc⟩ := hstep
      by_cases hiz : i = z
      · subst hiz
        have hx : conf b i ≠ x := by
          intro e; apply hloop x; have := hcan.1; rwa [e] at this
        have hc' : conf (b + 1) i = x := by rw [hc, Function.update_self]
        rw [hc']
        by_cases hxs : x = s
        · subst hxs
          simp only [ite_true, hx, false_and, ite_false]
          simp only [hx, ite_false] at ih
          omega
        · have e1 : ¬ (some (i, x) = some (i, s)) := by simp [hxs]
          have e2 : (∃ y, y ≠ s ∧ some (i, x) = some (i, y)) := ⟨x, hxs, rfl⟩
          simp only [e1, ite_false, hxs, add_zero, e2, and_true]
          by_cases hbs : conf b i = s
          · simp only [hbs, ite_true] at ih ⊢; omega
          · simp only [hbs, ite_false] at ih ⊢; omega
      · have hc' : conf (b + 1) z = conf b z := by
          rw [hc, Function.update_of_ne (Ne.symm hiz)]
        rw [hc']
        have e1 : ¬ (some (i, x) = some (z, s)) := by simp [hiz]
        have e2 : ¬ (∃ y, y ≠ s ∧ some (i, x) = some (z, y)) := by
          rintro ⟨y, -, hy⟩; simp at hy; exact hiz hy.1
        simp only [e1, ite_false, e2, and_false]
        omega

/-- **Hub lemma.**  If every arc into a state of `z` touches the hub `e`, then the moves of `z`
into non-hub states are exactly its exits from `e`. -/
theorem hub_exit {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (z : Fin k) (e : Fin m)
    (hhub : ∀ x y, I.owner y = z → I.edge x y → x = e ∨ y = e) (a b : ℕ) (hb : b ≤ L) :
    nEntOff o z e a b = nExit conf o z e a b := by
  classical
  unfold nEntOff nExit
  congr 1
  apply Finset.filter_congr
  intro t ht
  rw [Finset.mem_Ico] at ht
  constructor
  · rintro ⟨x, hxe, hot⟩
    refine ⟨?_, x, hxe, hot⟩
    have hstep := h t (by omega)
    rw [hot] at hstep
    obtain ⟨⟨hed, how, -⟩, -⟩ := hstep
    rcases hhub _ _ how hed with h1 | h1
    · exact h1
    · exact absurd h1 hxe
  · rintro ⟨-, x, hxe, hot⟩
    exact ⟨x, hxe, hot⟩

/-- **Star router = adder.**  For a hub token (no loops), the moves into non-hub states plus
"end on the hub" equal the entries into the hub plus "start on the hub".  On a closed walk the hub
count is the sum of the petal counts. -/
theorem star_count {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hloop : ∀ s, ¬ I.edge s s) (z : Fin k) (e : Fin m)
    (hhub : ∀ x y, I.owner y = z → I.edge x y → x = e ∨ y = e) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ L) :
    nEntOff o z e a b + (if conf b z = e then 1 else 0) =
      nEnt o z e a b + (if conf a z = e then 1 else 0) := by
  rw [hub_exit h z e hhub a b hb, flow_conservation h hloop z e a b hab hb]

/-- **Independent moves commute** (the diamond behind "a concurrent hole system is one trace";
the deferral of a pending move is what lets a cheapest run stop early).  Two consecutive moves of
different tokens can be swapped when neither enters the twin of what the other one uses. -/
theorem swap_moves {I : Inst k m} {c : Conf k m} {i i' : Fin k} {s s' : Fin m} (hii : i ≠ i')
    (h1 : I.CanMove c i s) (h2 : I.CanMove (Function.update c i s) i' s')
    (ht1 : I.twin s' ≠ some (c i)) (ht2 : I.twin s ≠ some s') :
    I.CanMove c i' s' ∧ I.CanMove (Function.update c i' s') i s ∧
      Function.update (Function.update c i s) i' s' =
        Function.update (Function.update c i' s') i s := by
  refine ⟨⟨?_, h2.2.1, ?_⟩, ⟨?_, h1.2.1, ?_⟩, Function.update_comm hii _ _ _⟩
  · have := h2.1; rwa [Function.update_of_ne (Ne.symm hii)] at this
  · intro j hj
    by_cases hji : j = i
    · subst hji; exact ht1
    · have := h2.2.2 j hj; rwa [Function.update_of_ne hji] at this
  · rw [Function.update_of_ne hii]; exact h1.1
  · intro j hj
    by_cases hji : j = i'
    · subst hji; rw [Function.update_self]; exact ht2
    · rw [Function.update_of_ne hji]; exact h1.2.2 j hj

end LadderProbe
end MX
