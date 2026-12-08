/-
  **M4 — THE LITERAL-LEVEL JUSTIFICATION CALCULUS** (swarm `smwf8s5kq`, member m4).

  THE GAP THIS FILE ADDRESSES.  The record's chain technology (`Strips11.Justify`,
  `Strips11.M7Chain`, `Strips11.M16Fiber`) works at the level of *variables*: `justR π i = some j`
  is proved only to give `preAt π j = some (wvar π i)`, i.e. "step `j` reads the *variable* that step
  `i` wrote" (`Justify.justR_spec`, `M10Cycle.dep'_of_justR`).  All three standing targets
  (T1 sum-of-laps, T2 `DepthBound 4`, T3 `wcnt ≤ c·n`) are bounds on `lev`/`laps`/`wcnt`, and the
  charging arguments that try to pay a lap stop at the variable level, because a lap is NOT paid by
  the variable it repeats.

  WHAT IS PROVED HERE — the chain sharpened to LITERALS:

  * `pre_eq_eff_of_justR` : a justification link reads **exactly the literal** the justified step
    wrote, not merely the same variable.  (`SelfRank.chain_val` supplies the value half; this file
    packages the literal statement, which is the form every later argument needs.)
  * `LitDep` : the LITERAL dependency relation of a task; `litDep_of_justR` shows every chain link is
    a `LitDep` edge, and `dep'_of_litDep` shows it projects onto the tree's `Dep'`.  This is the
    object P2 subcube-uniformity lives on: an action is *determined* by the ordered pair
    (guard literal, effect literal) (`action_det`), so the literal graph has at most `|T.acts|`
    edges, and repeated traversal of one edge is the entire content of `laps`.
  * `chainLitAt` / `chainLits` : the chain's literal sequence; `chainLits_length`, `chainLits_map_var`
    (its `Lit.var` projection is the tree's `chainVars`), `chainLitAt_succ_dep` (consecutive chain
    literals are `LitDep`-related), `chainLitAt_succ_var_ne` / `chainLitAt_succ_ne` (consecutive
    chain literals differ, indeed on different variables — the `NoSelf` normal form at literal level).
  * `nxt_wlit_twin` : in a no-op-free plan, the next write of a variable writes the TWIN literal.
  * `twin_written_between` : two chain occurrences of the same literal have a write of the twin
    literal strictly between them.
  * `card_occ_le_twin` : `#{chain positions writing ℓ} ≤ 1 + #{writes of twin ℓ in π}` — the
    counting form, with the payments at DISTINCT steps (`k ↦ nxt (chainStep k)` is monotone).
  * `occ_le_twin_of_singlePolarity`, `occ_le_offchain_twin` : if the chain draws all its
    `v`-occurrences from one polarity `ℓ`, then its occurrences of `v` are at most
    `1 + #{writes of twin ℓ}`, and the paying writes lie strictly OFF the chain.
    `chainLitAt_inj_of_noTwin` is the extreme case (no twin write at all ⟹ each literal once).

  WHY IT MATTERS FOR THE TARGETS (the mechanism, in the record's own numbers).  On the certified
  champion `EngCert10.plan` (`n = 10`, `minLen = 80`, profile `wcnt 4 = 27 = 4n − 13`) the chain
  through step `0` writes, at literal level,

      (4,T), (1,T), (4,T), (2,F), (4,T), (1,T), (4,T), (2,F), …   (27 links)

  — the literal `(4,T)` fourteen times and the literal `(4,F)` NEVER.  The thirteen `(4,F)` writes
  that make the fourteen `(4,T)` writes possible are all **off** the chain (VERIFIED BY COMPUTATION
  on `EngCert10.plan`, full `2^10` BFS reproducing `minLen = 80`; the profile is
  `[6,13,13,6,27,5,4,3,2,1]`).  So a lap is paid by a write of the *twin literal*, not by the
  repeated variable.  That is why a variable-level (polarity-blind) charging scheme cannot close T1
  and a literal-level one can; `LitDep` is that interface.  This file does NOT prove T1.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`, no `decide`.
-/
import Strips11.M16Fiber
import Strips11.SelfRank
import Strips11.M10Cycle
import Strips11.DetEffect
import Strips11.M1Geo

set_option maxHeartbeats 1000000

namespace Strips11
namespace M4Lit

open Strips11.Justify

variable {n : ℕ}

/-! ### §0  Two structural eta lemmas (`Lit` and `Action` carry no `@[ext]` attribute in the tree) -/

theorem lit_eq_of {ℓ ℓ' : Lit (Fin n)} (h1 : ℓ.var = ℓ'.var) (h2 : ℓ.val = ℓ'.val) : ℓ = ℓ' := by
  obtain ⟨a, b⟩ := ℓ
  obtain ⟨c, d⟩ := ℓ'
  simp only [Lit.mk.injEq]
  exact ⟨h1, h2⟩

theorem action_eq_of {a b : Action (Fin n)} (h1 : a.pre = b.pre) (h2 : a.eff = b.eff) : a = b := by
  obtain ⟨p, e⟩ := a
  obtain ⟨q, f⟩ := b
  simp only [Action.mk.injEq]
  exact ⟨h1, h2⟩

/-! ### §1  The literals written and read by a step -/

/-- The literal written (effected) by the step at index `i`. -/
def wlit (π : List (Action (Fin n))) (i : Fin π.length) : Lit (Fin n) := (π[i.1]'i.2).eff

@[simp] theorem wlit_var (π : List (Action (Fin n))) (i : Fin π.length) :
    (wlit π i).var = wvar π i := rfl

/-- The literal read (required) by the step at index `i`. -/
def rlit (π : List (Action (Fin n))) (i : Fin π.length) : Lit (Fin n) := (π[i.1]'i.2).pre

@[simp] theorem rlit_var (π : List (Action (Fin n))) (i : Fin π.length) :
    (rlit π i).var = rvar π i := rfl

/-- **AT MOST ONE ACTION PER (guard literal, effect literal) PAIR.**  This is the P2 fact that makes
the literal graph a *simple* digraph: the pair of literals determines the action. -/
theorem action_det {a b : Action (Fin n)} (hp : a.pre = b.pre) (he : a.eff = b.eff) : a = b :=
  action_eq_of hp he

/-! ### §2  The literal sharpening of a justification link -/

/-- **THE LITERAL SHARPENING.**  In a valid plan, the justification witness of step `i` reads
*exactly the literal* that step `i` wrote.  `justR_spec` gives only the variable; the value half is
`SelfRank.chain_val` ("nothing rewrites the variable between the two indices"). -/
theorem pre_eq_eff_of_justR {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i j : Fin π.length} (h : justR π i = some j) :
    (π[j.1]'j.2).pre = (π[i.1]'i.2).eff := by
  obtain ⟨h1, h2, h3⟩ := justR_spec h
  have hc : (π[j.1]'j.2).pre.val = (π[i.1]'i.2).eff.val := SelfRank.chain_val hval h1 h2 h3
  have h3' : preAt π j.1 = some (wvar π i) := h3
  rw [preAt_getElem j.2] at h3'
  have hv : (π[j.1]'j.2).pre.var = (π[i.1]'i.2).eff.var := Option.some.inj h3'
  exact lit_eq_of hv hc

/-! ### §3  The literal dependency relation -/

/-- **The literal dependency relation of a task**: `ℓ` is a guard literal of an action whose effect
literal is `ℓ'`.  `LitDep` is where P2 lives — its edge set is the task's action set, hence has at
most `|T.acts|` elements (`action_det`), which the variable-level `Dep'` does not see. -/
def LitDep (T : Task (Fin n)) (ℓ ℓ' : Lit (Fin n)) : Prop :=
  ∃ a ∈ T.acts, a.pre = ℓ ∧ a.eff = ℓ'

/-- **Every justification link is a literal dependency edge.**  Companion of
`M10Cycle.dep'_of_justR` (which gives only the variable-level `Dep'`): here the *values* travel with
the edge. -/
theorem litDep_of_justR {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) {i j : Fin π.length} (h : justR π i = some j) :
    LitDep T (wlit π i) (wlit π j) :=
  ⟨(π[j.1]'j.2), M10Cycle.acts_of_valid hval _ (List.getElem_mem j.2),
    pre_eq_eff_of_justR hval h, rfl⟩

/-- **`LitDep` projects onto the tree's variable-level `Dep'`** — so every literal-level statement
here specialises to, and is at least as strong as, the record's `Dep'` statements. -/
theorem dep'_of_litDep {T : Task (Fin n)} {u v : Fin n} {p q : Bool}
    (h : LitDep T ⟨u, p⟩ ⟨v, q⟩) (hne : u ≠ v) : SelfRank.Dep' T u v := by
  obtain ⟨a, ha, hpre, heff⟩ := h
  have h1 : a.pre.var = u := by rw [hpre]
  have h2 : a.eff.var = v := by rw [heff]
  exact ⟨hne, a, ha, h1, h2⟩

/-! ### §4  The chain at literal level -/

/-- The step at chain position `k`, as an element of `Fin π.length`. -/
noncomputable def chainStep (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    Fin π.length :=
  (rIter π k.1 i).get (Option.isSome_iff_ne_none.mpr (lev_min π i k.2))

theorem chainStep_spec (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    rIter π k.1 i = some (chainStep π i k) := by
  unfold chainStep
  exact (Option.some_get _).symm

/-- The literal at chain position `k` of the chain through `i`. -/
noncomputable def chainLitAt (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    Lit (Fin n) :=
  wlit π (chainStep π i k)

/-- **The literals written along the justification chain through `i`, in order.**  `chainVars` is its
variable projection (`chainLits_map_var`). -/
noncomputable def chainLits (π : List (Action (Fin n))) (i : Fin π.length) : List (Lit (Fin n)) :=
  List.ofFn (chainLitAt π i)

theorem chainLits_length (π : List (Action (Fin n))) (i : Fin π.length) :
    (chainLits π i).length = lev π i := by
  unfold chainLits
  rw [List.length_ofFn]

/-- The variable projection of the literal chain is the tree's `chainVars`. -/
theorem chainLits_map_var (π : List (Action (Fin n))) (i : Fin π.length) :
    (chainLits π i).map Lit.var = chainVars π i := by
  unfold chainLits chainVars chainLitAt chainStep
  rw [List.map_ofFn]
  rfl

/-- **CONSECUTIVE CHAIN LITERALS ARE A LITERAL DEPENDENCY EDGE.**  The chain is a walk in the literal
graph of the task: `chainLits π i` is a `LitDep`-walk. -/
theorem chainLitAt_succ_dep {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hval : T.Valid T.init π) (i : Fin π.length) (k : Fin (lev π i - 1)) :
    LitDep T (chainLitAt π i ⟨k.1, by omega⟩) (chainLitAt π i ⟨k.1 + 1, by omega⟩) := by
  have hn2 : (rIter π (k.1 + 1) i).isSome = true := by
    rw [Option.isSome_iff_ne_none]
    exact lev_min π i (by omega)
  have ha : rIter π k.1 i = some (chainStep π i ⟨k.1, by omega⟩) :=
    chainStep_spec π i ⟨k.1, by omega⟩
  have hsucc : rIter π (k.1 + 1) i
      = justR π (chainStep π i ⟨k.1, by omega⟩) := by
    rw [rIter_succ, ha]
    rfl
  have h2 : rIter π (k.1 + 1) i = some (chainStep π i ⟨k.1 + 1, by omega⟩) :=
    chainStep_spec π i ⟨k.1 + 1, by omega⟩
  rw [hsucc] at h2
  exact litDep_of_justR hval h2

/-- **CONSECUTIVE CHAIN LITERALS LIVE ON DIFFERENT VARIABLES** (`NoSelf` at literal level): the
witness of a write reads the written literal and writes a *different* variable's literal. -/
theorem chainLitAt_succ_var_ne {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hnoSelf : M2Delta.NoSelf T) (hval : T.Valid T.init π) (i : Fin π.length)
    (k : Fin (lev π i - 1)) :
    (chainLitAt π i ⟨k.1, by omega⟩).var ≠ (chainLitAt π i ⟨k.1 + 1, by omega⟩).var := by
  obtain ⟨a, ha, hpre, heff⟩ := chainLitAt_succ_dep (T := T) hval i k
  have h := hnoSelf a ha
  rw [hpre, heff] at h
  exact h

/-- Consecutive chain literals are distinct even as literals. -/
theorem chainLitAt_succ_ne {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hnoSelf : M2Delta.NoSelf T) (hval : T.Valid T.init π) (i : Fin π.length)
    (k : Fin (lev π i - 1)) :
    chainLitAt π i ⟨k.1, by omega⟩ ≠ chainLitAt π i ⟨k.1 + 1, by omega⟩ := by
  intro hc
  exact chainLitAt_succ_var_ne hnoSelf hval i k (by rw [hc])

/-! ### §5  The twin-payment lemma: a repeated literal is paid by the opposite polarity -/

/-- **CONSECUTIVE WRITES OF A VARIABLE WRITE THE TWIN LITERAL.**  In a no-op-free valid plan, if
`nxt π a = m < |π|` then step `m` writes `Lit.twin (wlit π a)`: the variable matches (`nxt_spec`) and
the value must differ, because the coordinate still carries `a`'s value at `m` (nothing between
writes it) while `m` is not a no-op. -/
theorem nxt_wlit_twin {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree T.init π) {a : Fin π.length} (hn : nxt π a < π.length) :
    wlit π ⟨nxt π a, hn⟩ = Lit.twin (wlit π a) := by
  have hvar : (π[nxt π a]'hn).eff.var = (π[a.1]'a.2).eff.var := by
    have h := nxt_spec π a hn
    rw [effAt_getElem hn] at h
    exact Option.some.inj h
  -- no step strictly between the two writes writes the variable
  have hno : ∀ z ∈ (π.drop (a.1 + 1)).take (nxt π a - (a.1 + 1)),
      z.eff.var ≠ (π[a.1]'a.2).eff.var := by
    intro z hz hzv
    obtain ⟨k, hk1, hk2, hk3⟩ :=
      exists_index_of_mem_take_drop (π := π) (i := a.1) (j := nxt π a) hz
    have heff : effAt π k = some (wvar π a) := by
      show Option.map (fun x => x.eff.var) (π[k]?) = some (wvar π a)
      rw [hk3]
      simp [hzv, wvar]
    exact nxt_min π a hk1 hk2 heff
  -- hence the coordinate still carries `a`'s value at index `nxt π a`
  have hrun1 : (run T.init (π.take (nxt π a))) (π[a.1]'a.2).eff.var = (π[a.1]'a.2).eff.val := by
    have hsplit : π.take (a.1 + 1) ++ (π.drop (a.1 + 1)).take (nxt π a - (a.1 + 1))
        = π.take (nxt π a) := by
      rw [← List.take_add]
      have hge : a.1 + 1 ≤ nxt π a := nxt_gt π a
      congr 1
      omega
    rw [← hsplit, Bounds.run_append, M1Geo.run_const_of_nowrite _ _ _ hno,
      SelfRank.run_take_succ_val a.2]
  -- and step `nxt π a` is not a no-op
  have hsat : ¬ (run T.init (π.take (nxt π a))).Sat (π[nxt π a]'hn).eff := by
    have hdec : π = π.take (nxt π a) ++ (π[nxt π a]'hn) :: π.drop (nxt π a + 1) := by
      conv_lhs => rw [← List.take_append_drop (nxt π a) π]
      rw [List.drop_eq_getElem_cons hn]
    exact hnoop _ _ _ hdec
  have hval : (π[nxt π a]'hn).eff.val ≠ (π[a.1]'a.2).eff.val := by
    intro heq
    apply hsat
    show (run T.init (π.take (nxt π a))) (π[nxt π a]'hn).eff.var = (π[nxt π a]'hn).eff.val
    rw [hvar, hrun1, heq]
  have hval' : (π[nxt π a]'hn).eff.val = !(π[a.1]'a.2).eff.val := by
    revert hval
    cases (π[a.1]'a.2).eff.val <;> simp
  refine lit_eq_of ?_ ?_
  · show (π[nxt π a]'hn).eff.var = (Lit.twin (wlit π a)).var
    rw [Lit.twin_var]
    exact hvar
  · show (π[nxt π a]'hn).eff.val = (Lit.twin (wlit π a)).val
    rw [Lit.twin_val]
    exact hval'

/-- **THE TWIN-PAYMENT LEMMA.**  On any justification chain, two occurrences of the SAME literal have
a write of the TWIN literal strictly between them (at `nxt` of the first occurrence, which is the very
next write of the variable).  So a repeated literal is paid for by the opposite polarity — on the
`n = 10` champion, fourteen `(4,T)` links and thirteen off-chain `(4,F)` writes. -/
theorem twin_written_between {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree T.init π) (i : Fin π.length) {k k' : Fin (lev π i)} (hkk' : k.1 < k'.1)
    (h : chainLitAt π i k = chainLitAt π i k') :
    ∃ m, (chainStep π i k).1 < m ∧ m < (chainStep π i k').1 ∧
      (π[m]?).map (fun a => a.eff) = some (Lit.twin (chainLitAt π i k)) := by
  have hlit : wlit π (chainStep π i k) = wlit π (chainStep π i k') := h
  have hstrict : (chainStep π i k).1 < (chainStep π i k').1 := by
    have hadd : rIter π (k'.1 - k.1) (chainStep π i k) = some (chainStep π i k') := by
      have h1 : rIter π (k.1 + (k'.1 - k.1)) i
          = (rIter π k.1 i).bind (rIter π (k'.1 - k.1)) :=
        rIter_add π k.1 (k'.1 - k.1) i
      rw [Nat.add_sub_cancel' (le_of_lt hkk'), chainStep_spec π i k, Option.bind_some] at h1
      rw [← h1, chainStep_spec π i k']
    have hle := rIter_le (π := π) (k := k'.1 - k.1) hadd
    omega
  have hbvar : (π[(chainStep π i k').1]'(chainStep π i k').2).eff.var
      = (π[(chainStep π i k).1]'(chainStep π i k).2).eff.var := by
    have h2 := congrArg Lit.var hlit.symm
    simpa only [wlit] using h2
  have hnxt_le : nxt π (chainStep π i k) ≤ (chainStep π i k').1 := by
    refine nxt_le_of π (chainStep π i k) hstrict ?_
    rw [effAt_getElem (chainStep π i k').2, hbvar]
    rfl
  have hnxt_lt : nxt π (chainStep π i k) < π.length := by
    have h2 := (chainStep π i k').2
    omega
  refine ⟨nxt π (chainStep π i k), nxt_gt π (chainStep π i k), ?_, ?_⟩
  · rcases lt_or_eq_of_le hnxt_le with hlt | heq
    · exact hlt
    · exfalso
      have h2 : (⟨nxt π (chainStep π i k), hnxt_lt⟩ : Fin π.length) = chainStep π i k' :=
        Fin.ext heq
      have h1 := nxt_wlit_twin (T := T) hnoop hnxt_lt
      rw [h2] at h1
      rw [← hlit] at h1
      exact Lit.twin_ne _ h1.symm
  · have h1 := nxt_wlit_twin (T := T) hnoop hnxt_lt
    rw [List.getElem?_eq_getElem hnxt_lt]
    exact congrArg some h1

/-- The twin-payment lemma on a **shortest** plan, where no-op-freeness is automatic
(`DetEffect.noOpFree_of_shortest`). -/
theorem twin_written_between_of_shortest {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hsol : T.Solves π) (hlen : π.length = Witness.minLen T) (i : Fin π.length)
    {k k' : Fin (lev π i)} (hkk' : k.1 < k'.1) (h : chainLitAt π i k = chainLitAt π i k') :
    ∃ m, (chainStep π i k).1 < m ∧ m < (chainStep π i k').1 ∧
      (π[m]?).map (fun a => a.eff) = some (Lit.twin (chainLitAt π i k)) :=
  twin_written_between (DetEffect.noOpFree_of_shortest hsol hlen) i hkk' h

/-- **NO TWIN WRITE ⇒ EACH LITERAL OCCURS AT MOST ONCE ON A CHAIN.**  Contrapositive of the
twin-payment lemma, in the form a charging argument uses: if the plan never writes `twin ℓ`, then a
justification chain writes the literal `ℓ` at most once. -/
theorem chainLitAt_inj_of_noTwin {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree T.init π) (i : Fin π.length) {ℓ : Lit (Fin n)}
    (hno : ∀ a : Fin π.length, wlit π a ≠ Lit.twin ℓ) :
    ∀ k k' : Fin (lev π i), chainLitAt π i k = ℓ → chainLitAt π i k' = ℓ → k = k' := by
  intro k k' hk hk'
  rcases lt_trichotomy k.1 k'.1 with h | h | h
  · obtain ⟨m, _, hm2, hm⟩ := twin_written_between hnoop i h (by rw [hk, hk'])
    have hm_len : m < π.length := by
      have h2 := (chainStep π i k').2
      omega
    have h1 : (π[m]?).map (fun a => a.eff) = some (Lit.twin ℓ) := by
      rw [hm, hk]
    rw [List.getElem?_eq_getElem hm_len] at h1
    exact absurd (Option.some.inj h1) (hno ⟨m, hm_len⟩)
  · exact Fin.ext h
  · obtain ⟨m, _, hm2, hm⟩ := twin_written_between hnoop i h (by rw [hk', hk])
    have hm_len : m < π.length := by
      have h2 := (chainStep π i k).2
      omega
    have h1 : (π[m]?).map (fun a => a.eff) = some (Lit.twin ℓ) := by
      rw [hm, hk']
    rw [List.getElem?_eq_getElem hm_len] at h1
    exact absurd (Option.some.inj h1) (hno ⟨m, hm_len⟩)

/-- `effAt` of a chain step, in `wvar` form. -/
theorem effAt_chainStep (π : List (Action (Fin n))) (i : Fin π.length) (k : Fin (lev π i)) :
    effAt π (chainStep π i k).1 = some (wvar π (chainStep π i k)) := by
  rw [effAt_getElem (chainStep π i k).2]
  rfl

/-- Chain positions advance strictly along the plan. -/
theorem chainStep_lt {π : List (Action (Fin n))} {i : Fin π.length} {k k' : Fin (lev π i)}
    (h : k.1 < k'.1) : (chainStep π i k).1 < (chainStep π i k').1 := by
  have hadd : rIter π (k'.1 - k.1) (chainStep π i k) = some (chainStep π i k') := by
    have h1 : rIter π (k.1 + (k'.1 - k.1)) i
        = (rIter π k.1 i).bind (rIter π (k'.1 - k.1)) :=
      rIter_add π k.1 (k'.1 - k.1) i
    rw [Nat.add_sub_cancel' (le_of_lt h), chainStep_spec π i k, Option.bind_some] at h1
    rw [← h1, chainStep_spec π i k']
  have hle := rIter_le (π := π) (k := k'.1 - k.1) hadd
  omega

/-- **THE COUNTING FORM OF THE TWIN-PAYMENT LEMMA (T1's charging shape).**  On any justification
chain of a no-op-free plan, the number of chain positions writing a fixed literal `ℓ` is at most
`1 + #(writes of twin ℓ in the plan)`.  The `+1` is the first occurrence; every later one is paid by
its own write of the opposite polarity, and those payments are at *distinct* steps because
`k ↦ nxt (chainStep k)` is strictly monotone on the occurrences.

SHARPNESS.  On the certified champion `EngCert10.plan` this is an EQUALITY for `ℓ = (4,T)`:
fourteen chain links and thirteen `(4,F)` writes in the plan, *all thirteen off the chain* (exact
computation, `eng_lit_chain.py`, full `2^10` BFS).  So the lemma is the exact mechanism of the
`n = 10` laps: `laps = 24 = 14 − 3 + 13`, i.e. the chain's repeats are the twin's writes. -/
theorem card_occ_le_twin {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree T.init π) (i : Fin π.length) (ℓ : Lit (Fin n)) :
    (Finset.univ.filter (fun k : Fin (lev π i) => chainLitAt π i k = ℓ)).card
      ≤ 1 + (Finset.univ.filter (fun a : Fin π.length => wlit π a = Lit.twin ℓ)).card := by
  classical
  set S := Finset.univ.filter (fun k : Fin (lev π i) => chainLitAt π i k = ℓ) with hS
  set W := Finset.univ.filter (fun a : Fin π.length => wlit π a = Lit.twin ℓ) with hW
  have hmemS : ∀ k : Fin (lev π i), k ∈ S ↔ chainLitAt π i k = ℓ := by
    intro k; rw [hS]; simp
  set g : Fin (lev π i) → ℕ := fun k => nxt π (chainStep π i k) with hg
  have hinj : Set.InjOn g ↑S := by
    intro k hk k' hk' heq
    simp only [Finset.mem_coe, hmemS] at hk hk'
    rcases lt_trichotomy k.1 k'.1 with h | h | h
    · exfalso
      have hlt := chainStep_lt (π := π) (i := i) h
      have hl : wlit π (chainStep π i k) = wlit π (chainStep π i k') := hk.trans hk'.symm
      have hv : wvar π (chainStep π i k') = wvar π (chainStep π i k) := by
        have h2 := congrArg Lit.var hl
        simp only [wlit_var] at h2
        exact h2.symm
      have hle : nxt π (chainStep π i k) ≤ (chainStep π i k').1 := by
        refine nxt_le_of π (chainStep π i k) hlt ?_
        rw [effAt_chainStep, hv]
      have h2 : (chainStep π i k').1 < g k' := nxt_gt π (chainStep π i k')
      have hgk : g k = nxt π (chainStep π i k) := rfl
      have hgk' : g k' = nxt π (chainStep π i k') := rfl
      omega
    · exact Fin.ext h
    · exfalso
      have hlt := chainStep_lt (π := π) (i := i) h
      have hl : wlit π (chainStep π i k') = wlit π (chainStep π i k) := hk'.trans hk.symm
      have hv : wvar π (chainStep π i k) = wvar π (chainStep π i k') := by
        have h2 := congrArg Lit.var hl
        simp only [wlit_var] at h2
        exact h2.symm
      have hle : nxt π (chainStep π i k') ≤ (chainStep π i k).1 := by
        refine nxt_le_of π (chainStep π i k') hlt ?_
        rw [effAt_chainStep, hv]
      have h2 : (chainStep π i k).1 < g k := nxt_gt π (chainStep π i k)
      have hgk : g k = nxt π (chainStep π i k) := rfl
      have hgk' : g k' = nxt π (chainStep π i k') := rfl
      omega
  have hmaps : Set.MapsTo g ↑S ↑(insert π.length (W.image (fun a : Fin π.length => a.1))) := by
    intro k hk
    simp only [Finset.mem_coe, hmemS] at hk
    rw [Finset.mem_coe, Finset.mem_insert]
    have hle := nxt_le π (chainStep π i k)
    by_cases hlt : g k < π.length
    · right
      rw [Finset.mem_image]
      refine ⟨⟨g k, hlt⟩, ?_, rfl⟩
      rw [hW]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := nxt_wlit_twin (T := T) hnoop hlt
      rw [h1]
      exact congrArg Lit.twin hk
    · left
      have hgk : g k = nxt π (chainStep π i k) := rfl
      omega
  have hstep1 : S.card ≤ (insert π.length (W.image (fun a : Fin π.length => a.1))).card :=
    Finset.card_le_card_of_injOn g hmaps hinj
  have hnotmem : π.length ∉ W.image (fun a : Fin π.length => a.1) := by
    rw [Finset.mem_image]
    rintro ⟨a, _, ha⟩
    exact absurd ha (by omega)
  have hcard : (insert π.length (W.image (fun a : Fin π.length => a.1))).card
      = W.card + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext h)]
  omega

/-- A literal on a given variable is that variable's literal or its twin. -/
theorem lit_eq_or_twin {l l' : Lit (Fin n)} (h : l.var = l'.var) : l = l' ∨ l = Lit.twin l' := by
  obtain ⟨v, b⟩ := l
  obtain ⟨w, c⟩ := l'
  simp only at h
  subst h
  cases b <;> cases c <;> simp [Lit.twin]

/-- **THE SHARP PER-VARIABLE FORM (tight on the champion).**  If a chain writes only ONE polarity
`ℓ` of a variable, then the number of its occurrences of that variable is at most
`1 + #(writes of twin ℓ in the plan)`.  On `EngCert10.plan` with `ℓ = (4,T)` this reads
`14 ≤ 1 + 13 = 14` — an equality, with all thirteen `(4,F)` writes **off** the chain
(exact computation, `eng_lit_chain.py`).  So a lap of `v` is paid by a write of the *opposite
polarity* of `v`, and nothing else. -/
theorem occ_le_twin_of_singlePolarity {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree T.init π) (i : Fin π.length) {ℓ : Lit (Fin n)}
    (h0 : ∀ k : Fin (lev π i), chainLitAt π i k ≠ Lit.twin ℓ) :
    (Finset.univ.filter (fun k : Fin (lev π i) => (chainLitAt π i k).var = ℓ.var)).card
      ≤ 1 + (Finset.univ.filter (fun a : Fin π.length => wlit π a = Lit.twin ℓ)).card := by
  have hset : (Finset.univ.filter (fun k : Fin (lev π i) => (chainLitAt π i k).var = ℓ.var))
      = (Finset.univ.filter (fun k : Fin (lev π i) => chainLitAt π i k = ℓ)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      rcases lit_eq_or_twin hv with h | h
      · exact h
      · exact absurd h (h0 k)
    · intro h; rw [h]
  rw [hset]
  exact card_occ_le_twin hnoop i ℓ

/-- **THE OFF-CHAIN FORM (the structural step a T1 charging needs).**  If a chain draws all its
`v`-occurrences from a SINGLE polarity `ℓ`, then the payments for those occurrences are writes of
`twin ℓ` that lie **strictly off** the chain: the number of the chain's occurrences of `v` is at most
`1 + #{steps writing twin ℓ that are on no chain position}`.

WHY THIS IS THE RIGHT STATEMENT.  A lap of `v` cannot be paid by anything on the chain (every chain
step writing `v` writes `ℓ`, by the hypothesis), and it cannot be paid by `v` alone (the twin write is
forced by no-op-freeness).  On `EngCert10.plan` with `v = 4`, `ℓ = (4,T)` this reads `14 ≤ 1 + 13`,
and the thirteen `(4,F)` writes are all off the chain at plan indices
`[2,7,12,18,23,30,35,43,48,57,62,72,77]` (exact computation, `eng_lit_chain.py`). -/
theorem occ_le_offchain_twin {T : Task (Fin n)} {π : List (Action (Fin n))}
    (hnoop : NoOpFree T.init π) (i : Fin π.length) {ℓ : Lit (Fin n)}
    (hpol : ∀ k : Fin (lev π i), (chainLitAt π i k).var = ℓ.var → chainLitAt π i k = ℓ) :
    (Finset.univ.filter (fun k : Fin (lev π i) => (chainLitAt π i k).var = ℓ.var)).card
      ≤ 1 + (Finset.univ.filter (fun a : Fin π.length =>
            wlit π a = Lit.twin ℓ ∧ ∀ j : Fin (lev π i), chainStep π i j ≠ a)).card := by
  classical
  set S := Finset.univ.filter (fun k : Fin (lev π i) => (chainLitAt π i k).var = ℓ.var) with hS
  set W := Finset.univ.filter (fun a : Fin π.length =>
    wlit π a = Lit.twin ℓ ∧ ∀ j : Fin (lev π i), chainStep π i j ≠ a) with hW
  have hmemS : ∀ k : Fin (lev π i), k ∈ S ↔ (chainLitAt π i k).var = ℓ.var := by
    intro k; rw [hS]; simp
  set g : Fin (lev π i) → ℕ := fun k => nxt π (chainStep π i k) with hg
  have hinj : Set.InjOn g ↑S := by
    intro k hk k' hk' heq
    simp only [Finset.mem_coe, hmemS] at hk hk'
    rcases lt_trichotomy k.1 k'.1 with h | h | h
    · exfalso
      have hlt := chainStep_lt (π := π) (i := i) h
      have hl : wlit π (chainStep π i k) = wlit π (chainStep π i k') :=
        (hpol k hk).trans (hpol k' hk').symm
      have hv : wvar π (chainStep π i k') = wvar π (chainStep π i k) := by
        have h2 := congrArg Lit.var hl
        simp only [wlit_var] at h2
        exact h2.symm
      have hle : nxt π (chainStep π i k) ≤ (chainStep π i k').1 := by
        refine nxt_le_of π (chainStep π i k) hlt ?_
        rw [effAt_chainStep, hv]
      have h2 : (chainStep π i k').1 < g k' := nxt_gt π (chainStep π i k')
      have hgk : g k = nxt π (chainStep π i k) := rfl
      have hgk' : g k' = nxt π (chainStep π i k') := rfl
      omega
    · exact Fin.ext h
    · exfalso
      have hlt := chainStep_lt (π := π) (i := i) h
      have hl : wlit π (chainStep π i k') = wlit π (chainStep π i k) :=
        (hpol k' hk').trans (hpol k hk).symm
      have hv : wvar π (chainStep π i k) = wvar π (chainStep π i k') := by
        have h2 := congrArg Lit.var hl
        simp only [wlit_var] at h2
        exact h2.symm
      have hle : nxt π (chainStep π i k') ≤ (chainStep π i k).1 := by
        refine nxt_le_of π (chainStep π i k') hlt ?_
        rw [effAt_chainStep, hv]
      have h2 : (chainStep π i k).1 < g k := nxt_gt π (chainStep π i k)
      have hgk : g k = nxt π (chainStep π i k) := rfl
      have hgk' : g k' = nxt π (chainStep π i k') := rfl
      omega
  have hmaps : Set.MapsTo g ↑S ↑(insert π.length (W.image (fun a : Fin π.length => a.1))) := by
    intro k hk
    simp only [Finset.mem_coe, hmemS] at hk
    rw [Finset.mem_coe, Finset.mem_insert]
    have hle := nxt_le π (chainStep π i k)
    have hlit : wlit π (chainStep π i k) = ℓ := hpol k hk
    by_cases hlt : g k < π.length
    · right
      rw [Finset.mem_image]
      refine ⟨⟨g k, hlt⟩, ?_, rfl⟩
      rw [hW]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := nxt_wlit_twin (T := T) hnoop hlt
      refine ⟨?_, ?_⟩
      · rw [h1]
        exact congrArg Lit.twin hlit
      · intro j hj
        have h2 : wlit π (chainStep π i j) = Lit.twin ℓ := by
          rw [hj, h1]
          exact congrArg Lit.twin hlit
        have h3 : (wlit π (chainStep π i j)).var = ℓ.var := by rw [h2]; rfl
        have h4 : wlit π (chainStep π i j) = ℓ := hpol j h3
        rw [h4] at h2
        exact Lit.twin_ne ℓ h2.symm
    · left
      have hgk : g k = nxt π (chainStep π i k) := rfl
      omega
  have hstep1 : S.card ≤ (insert π.length (W.image (fun a : Fin π.length => a.1))).card :=
    Finset.card_le_card_of_injOn g hmaps hinj
  have hnotmem : π.length ∉ W.image (fun a : Fin π.length => a.1) := by
    rw [Finset.mem_image]
    rintro ⟨a, _, ha⟩
    exact absurd ha (by omega)
  have hcard : (insert π.length (W.image (fun a : Fin π.length => a.1))).card = W.card + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext h)]
  omega

/-! ### §6  Audit -/

#check @occ_le_offchain_twin
#print axioms occ_le_offchain_twin
#check @chainLitAt_inj_of_noTwin
#print axioms chainLitAt_inj_of_noTwin
#check @card_occ_le_twin
#print axioms card_occ_le_twin
#check @chainStep_lt
#print axioms chainStep_lt
#check @occ_le_twin_of_singlePolarity
#print axioms occ_le_twin_of_singlePolarity
#print axioms lit_eq_or_twin



#check @twin_written_between
#check @twin_written_between_of_shortest

#print axioms nxt_wlit_twin
#print axioms twin_written_between
#print axioms twin_written_between_of_shortest

#check @litDep_of_justR
#check @dep'_of_litDep
#check @chainLitAt_succ_dep
#check @chainLitAt_succ_var_ne
#check @chainLits_map_var
#check @SelfRank.chain_val
#check @M10Cycle.dep'_of_justR

#print axioms lit_eq_of
#print axioms action_det
#print axioms pre_eq_eff_of_justR
#print axioms litDep_of_justR
#print axioms dep'_of_litDep
#print axioms chainLits_length
#print axioms chainLits_map_var
#print axioms chainStep_spec
#print axioms chainLitAt_succ_dep
#print axioms chainLitAt_succ_var_ne
#print axioms chainLitAt_succ_ne

end M4Lit
end Strips11
