/-
Unconditional plan-length bounds for STRIPS-1-1.

Two machine-checked bounds:

* every solvable `n`-variable task has a plan of length at most `2 ^ n` (a shortest plan
  visits no state twice — the state space is `2^n`), and
* if the goal has `c` literals, a plan of length at most `(2 * n + 1) ^ c` exists: in the
  token game a solving run holds at most `c` tokens, a shortest run repeats no
  configuration, and there are at most `(2n+1)^c` configurations with at most `c` tokens.

The second is the machine-checked form of "fixed goal size is polynomial": for `c = 1` it
gives `2n + 1`, and for fixed `c` it makes plan existence decidable in polynomial time on
that class.  It complements the acyclic class of `Strips11/Acyclic.lean`.
-/
import Strips11.Residual

namespace Strips11

open Strips11.Witness

namespace Bounds

open Classical

variable {n : ℕ}

/-! ### Tokens of a configuration -/

/-- The support of a configuration: the variables carrying a token. -/
def supp (P : Cfg (Fin n)) : Finset (Fin n) := Finset.univ.filter (fun v => P v ≠ none)

/-- The number of tokens of a configuration. -/
def tcount (P : Cfg (Fin n)) : ℕ := (supp P).card

theorem mem_supp {P : Cfg (Fin n)} {v : Fin n} : v ∈ supp P ↔ P v ≠ none := by
  simp [supp]

theorem holds_ne {P : Cfg (Fin n)} {l : Lit (Fin n)} (h : P.holds l) : P l.var ≠ none := by
  rw [show P l.var = some l.val from h]; simp

theorem supp_set (P : Cfg (Fin n)) (l : Lit (Fin n)) (h : P l.var = none) :
    supp (P.set l) = insert l.var (supp P) := by
  ext v
  simp only [mem_supp, Cfg.set, Finset.mem_insert]
  by_cases hv : v = l.var
  · subst hv
    simp [h]
  · simp [hv]

theorem supp_clear (P : Cfg (Fin n)) (v : Fin n) :
    supp (P.clear v) = (supp P).erase v := by
  ext w
  simp only [mem_supp, Cfg.clear, Finset.mem_erase]
  by_cases hw : w = v
  · subst hw
    simp
  · simp [hw]

theorem supp_set_of_mem (P : Cfg (Fin n)) (l : Lit (Fin n)) (h : P l.var ≠ none) :
    supp (P.set l) = supp P := by
  ext v
  simp only [mem_supp, Cfg.set]
  by_cases hv : v = l.var
  · subst hv
    simp [h]
  · simp [hv]

theorem tcount_set_free (P : Cfg (Fin n)) (l : Lit (Fin n)) (h : P l.var = none) :
    tcount (P.set l) = tcount P + 1 := by
  simp only [tcount]
  rw [supp_set P l h, Finset.card_insert_of_notMem (by simp [mem_supp, h])]

theorem tcount_set_of_mem (P : Cfg (Fin n)) (l : Lit (Fin n)) (h : P l.var ≠ none) :
    tcount (P.set l) = tcount P := by
  simp only [tcount]
  rw [supp_set_of_mem P l h]

theorem tcount_clear_of_mem {P : Cfg (Fin n)} {v : Fin n} (h : P v ≠ none) :
    tcount (P.clear v) + 1 = tcount P := by
  have h1 : (supp (P.clear v)).card = (supp P).card - 1 := by
    rw [supp_clear, Finset.card_erase_of_mem (mem_supp.2 h)]
  have h2 : 1 ≤ (supp P).card := Finset.card_pos.2 ⟨v, mem_supp.2 h⟩
  simp only [tcount] at *
  omega

theorem tcount_clear_of_eq_none {P : Cfg (Fin n)} {v : Fin n} (h : P v = none) :
    tcount (P.clear v) = tcount P := by
  simp only [tcount]
  rw [supp_clear, Finset.erase_eq_of_notMem (by simp [mem_supp, h])]

/-- The token count never decreases in a token-game step: a MOVE keeps it, a SPLIT raises it. -/
theorem tcount_step {T : Task (Fin n)} {P P' : Cfg (Fin n)} {a : Action (Fin n)}
    (h : TGStep T P a P') : tcount P ≤ tcount P' := by
  cases h with
  | move ha hp hfree hP' =>
      subst hP'
      have hpre : P a.pre.var ≠ none := holds_ne hp
      have h1 : tcount (P.clear a.pre.var) + 1 = tcount P := tcount_clear_of_mem hpre
      rcases hfree with hsame | hfree
      · have h2 : tcount ((P.clear a.pre.var).set a.eff)
            = tcount (P.clear a.pre.var) + 1 := by
          apply tcount_set_free
          rw [hsame, Cfg.clear_apply_same]
        omega
      · have hne : a.eff.var ≠ a.pre.var := by
          intro hh
          rw [hh] at hfree
          exact hpre hfree
        have h2 : (P.clear a.pre.var) a.eff.var = none := by
          rw [Cfg.clear_apply_of_ne _ hne]
          exact hfree
        have h3 : tcount ((P.clear a.pre.var).set a.eff)
            = tcount (P.clear a.pre.var) + 1 := tcount_set_free _ _ h2
        omega
  | split ha hp hfree hP' =>
      subst hP'
      have h1 : tcount (P.set a.eff) = tcount P + 1 := tcount_set_free _ _ hfree
      omega

/-- The token count never decreases along a run. -/
theorem tcount_run {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))}
    (h : TGRun T P π Pf) : tcount P ≤ tcount Pf := by
  induction h with
  | nil P => exact le_rfl
  | cons hstep hrest ih => exact le_trans (tcount_step hstep) ih

/-- Regression does not increase the token count. -/
theorem tcount_regress_le (P : Cfg (Fin n)) (a : Action (Fin n)) :
    tcount (regress P a) ≤ tcount P := by
  by_cases he : P.holds a.eff
  · rw [regress_of_holds he]
    have hmem : P a.eff.var ≠ none := holds_ne he
    by_cases hsame : a.pre.var = a.eff.var
    · have h1 : tcount (P.clear a.pre.var) + 1 = tcount P := tcount_clear_of_mem (by
        rw [hsame]; exact hmem)
      have h2 : tcount ((P.clear a.pre.var).set a.pre) = tcount (P.clear a.pre.var) + 1 :=
        tcount_set_free _ _ (by rw [hsame, Cfg.clear_apply_same])
      have hclear : P.clear a.eff.var = P.clear a.pre.var := by rw [hsame]
      rw [hclear]
      omega
    · have h1 : tcount (P.clear a.eff.var) + 1 = tcount P := tcount_clear_of_mem hmem
      have hcl : (P.clear a.eff.var) a.pre.var = P a.pre.var :=
        Cfg.clear_apply_of_ne _ hsame
      by_cases hpre : P a.pre.var = none
      · have h2 : tcount ((P.clear a.eff.var).set a.pre)
            = tcount (P.clear a.eff.var) + 1 := by
          apply tcount_set_free
          rw [hcl]; exact hpre
        omega
      · have h2 : tcount ((P.clear a.eff.var).set a.pre) = tcount (P.clear a.eff.var) := by
          apply tcount_set_of_mem
          rw [hcl]; exact hpre
        omega
  · rw [regress_of_not_holds he]




/-! ### Chains of configurations -/

/-- The one-step relation of the token game on configurations. -/
def stepRel (T : Task (Fin n)) : Cfg (Fin n) → Cfg (Fin n) → Prop :=
  fun P Q => ∃ a ∈ T.acts, TGStep T P a Q

theorem stepRel_of_tgStep {T : Task (Fin n)} {P P' : Cfg (Fin n)} {a : Action (Fin n)}
    (h : TGStep T P a P') : stepRel T P P' := by
  cases h with
  | move ha hp hfree hP' => exact ⟨a, ha, TGStep.move ha hp hfree hP'⟩
  | split ha hp hfree hP' => exact ⟨a, ha, TGStep.split ha hp hfree hP'⟩

/-- A chain of configurations is a run: it has an action list with the same endpoints and one
step per configuration transition. -/
theorem exists_run_of_chain (T : Task (Fin n)) :
    ∀ (l : List (Cfg (Fin n))) (P : Cfg (Fin n)), l.head? = some P →
      l.IsChain (stepRel T) →
      ∃ (Q : Cfg (Fin n)) (π : List (Action (Fin n))),
        TGRun T P π Q ∧ l.getLast? = some Q ∧ l.length = π.length + 1
  | [], P, h, _ => by simp at h
  | a :: l', P, h, hchain => by
      have hPa : P = a := by simpa using h.symm
      rw [hPa]
      cases l' with
      | nil => exact ⟨a, [], TGRun.nil a, rfl, rfl⟩
      | cons b rest =>
          have hcons := List.isChain_cons.mp hchain
          have hstep : stepRel T a b := hcons.1 b (by simp)
          obtain ⟨act, hact, htg⟩ := hstep
          obtain ⟨Q, π, hrun, hlast, hlen⟩ :=
            exists_run_of_chain T (b :: rest) b (by simp) hcons.2
          exact ⟨Q, act :: π, TGRun.cons htg hrun, by simpa using hlast, by simp [hlen]⟩

/-- Repeated-element decomposition: a list that is not `Nodup` has two occurrences of one
element, with the whole list split as `(p ++ a :: q) ++ a :: r`. -/
theorem exists_repeat {α : Type*} :
    ∀ (l : List α), ¬ l.Nodup → ∃ (p : List α) (a : α) (q r : List α),
      l = (p ++ a :: q) ++ a :: r
  | [], h => absurd List.nodup_nil h
  | a :: rest, h => by
      by_cases hmem : a ∈ rest
      · obtain ⟨s, t, ht⟩ := List.append_of_mem hmem
        exact ⟨[], a, s, t, by rw [ht]; simp⟩
      · have hrest : ¬ rest.Nodup := fun hr => h (List.nodup_cons.mpr ⟨hmem, hr⟩)
        obtain ⟨p, b, q, r, hq⟩ := exists_repeat rest hrest
        exact ⟨a :: p, b, q, r, by rw [hq]; simp⟩

/-- **Splice.**  A chain that returns to the same element can drop the excursion. -/
theorem isChain_splice {α : Type*} {R : α → α → Prop} {p : List α} {a : α} {q r : List α}
    (h : ((p ++ a :: q) ++ a :: r).IsChain R) : (p ++ a :: r).IsChain R := by
  obtain ⟨hX, hY, hjunc⟩ :=
    (List.isChain_append (R := R) (l₁ := p ++ a :: q) (l₂ := a :: r)).mp h
  have hY' := List.isChain_cons.mp hY
  have hX' : (p ++ [a]).IsChain R := by
    have hpre : (p ++ a :: q) = (p ++ [a]) ++ q := by simp
    rw [hpre] at hX
    exact hX.left_of_append
  have hlast : (p ++ [a]).getLast? = some a := by simp
  have hjunc' : ∀ x ∈ (p ++ [a]).getLast?, ∀ y ∈ r.head?, R x y := by
    intro x hx y hy
    rw [hlast] at hx
    have hxa : x = a := (Option.mem_some_iff.mp hx).symm
    subst hxa
    exact hY'.1 y hy
  have : (p ++ a :: r) = (p ++ [a]) ++ r := by simp
  rw [this]
  exact List.isChain_append.mpr ⟨hX', hY'.2, hjunc'⟩

/-- A run has a chain of configurations with the same endpoints and one configuration per step. -/
theorem exists_chain_of_run {T : Task (Fin n)} {P Pf : Cfg (Fin n)} {π : List (Action (Fin n))}
    (h : TGRun T P π Pf) :
    ∃ l : List (Cfg (Fin n)), l.head? = some P ∧ l.getLast? = some Pf ∧
      l.length = π.length + 1 ∧ l.IsChain (stepRel T) := by
  induction h with
  | nil P => exact ⟨[P], rfl, rfl, rfl, by simp⟩
  | @cons P P' Pf a π hstep hrest ih =>
      obtain ⟨l, hh, hl, hlen, hchain⟩ := ih
      have hstep' : stepRel T P P' := stepRel_of_tgStep hstep
      have hchain' : (P :: l).IsChain (stepRel T) := by
        rw [List.isChain_cons]
        refine ⟨?_, hchain⟩
        intro y hy
        rw [hh] at hy
        simp only [Option.mem_some_iff] at hy
        subst hy
        exact hstep'
      refine ⟨P :: l, rfl, ?_, by simp [hlen], hchain'⟩
      cases l with
      | nil => simp at hl
      | cons x xs => simpa using hl

/-- **A chain can be made repetition-free** without changing its first and last element. -/
theorem exists_nodup_chain {α : Type*} {R : α → α → Prop} (l : List α) (h : l.IsChain R) :
    ∃ l' : List α, l'.IsChain R ∧ l'.Nodup ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? := by
  suffices H : ∀ m : ℕ, ∀ (l : List α), l.length ≤ m → l.IsChain R →
      ∃ l' : List α, l'.IsChain R ∧ l'.Nodup ∧ l'.head? = l.head? ∧
        l'.getLast? = l.getLast? from H l.length l le_rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro l hlen hchain
      by_cases hnodup : l.Nodup
      · exact ⟨l, hchain, hnodup, rfl, rfl⟩
      · obtain ⟨p, a, q, r, hl⟩ := exists_repeat l hnodup
        subst hl
        have hchain' : (p ++ a :: r).IsChain R := isChain_splice hchain
        have hlt : (p ++ a :: r).length < m := by
          have h2 : (p ++ a :: r).length < ((p ++ a :: q) ++ a :: r).length := by
            simp only [List.length_append, List.length_cons]
            omega
          omega
        obtain ⟨l', h1, h2, h3, h4⟩ := ih _ hlt (p ++ a :: r) le_rfl hchain'
        have hh : (p ++ a :: r).head? = ((p ++ a :: q) ++ a :: r).head? := by
          simp [List.head?_append]
        have hg : (p ++ a :: r).getLast? = ((p ++ a :: q) ++ a :: r).getLast? := by
          rw [List.getLast?_append, List.getLast?_append]
          cases h : (a :: r).getLast? with
          | none => simp at h
          | some x => simp
        refine ⟨l', h1, h2, ?_, ?_⟩
        · rw [h3, hh]
        · rw [h4, hg]




/-! ### Counting configurations with few tokens -/

/-- The canonical enumeration of the tokens of a configuration, padded with `none` to length
`c`: two configurations with the same code agree. -/
noncomputable def enc (c : ℕ) (P : Cfg (Fin n)) (i : Fin c) : Option (Fin n × Bool) :=
  if h : (i : ℕ) < (supp P).card then
    let v : Fin n := ((Finset.equivFin (supp P)).symm ⟨(i : ℕ), h⟩ : ↥(supp P)).val
    some (v, (P v).getD false)
  else none

theorem enc_apply_of_lt {c : ℕ} {P : Cfg (Fin n)} {i : Fin c} (h : (i : ℕ) < (supp P).card) :
    enc c P i = some ((((Finset.equivFin (supp P)).symm ⟨(i : ℕ), h⟩ : ↥(supp P))).val,
      (P (((Finset.equivFin (supp P)).symm ⟨(i : ℕ), h⟩ : ↥(supp P))).val).getD false) := by
  simp only [enc, dif_pos h]

/-- Every occupied variable of a configuration appears in its code. -/
theorem exists_enc_index {c : ℕ} {P : Cfg (Fin n)} {v : Fin n} (hv : v ∈ supp P)
    (hc : (supp P).card ≤ c) :
    ∃ i : Fin c, enc c P i = some (v, (P v).getD false) := by
  let j : Fin (supp P).card := Finset.equivFin (supp P) ⟨v, hv⟩
  have hjlt : (j : ℕ) < c := lt_of_lt_of_le j.2 hc
  refine ⟨⟨(j : ℕ), hjlt⟩, ?_⟩
  have hlt : ((⟨(j : ℕ), hjlt⟩ : Fin c) : ℕ) < (supp P).card := j.2
  rw [enc_apply_of_lt hlt]
  have hidx : (⟨((⟨(j : ℕ), hjlt⟩ : Fin c) : ℕ), hlt⟩ : Fin (supp P).card) = j := rfl
  rw [hidx]
  have hsymm : ((Finset.equivFin (supp P)).symm j : ↥(supp P)).val = v := by
    rw [show (Finset.equivFin (supp P)).symm j = ⟨v, hv⟩ from Equiv.symm_apply_apply _ _]
  rw [hsymm]

/-- Unoccupied variables do not appear in the code. -/
theorem enc_ne_of_not_mem {c : ℕ} {P : Cfg (Fin n)} {v : Fin n} (hv : v ∉ supp P) (i : Fin c)
    (b : Bool) : enc c P i ≠ some (v, b) := by
  intro h
  by_cases hi : (i : ℕ) < (supp P).card
  · rw [enc_apply_of_lt hi] at h
    have h3 : (((Finset.equivFin (supp P)).symm ⟨(i : ℕ), hi⟩ : ↥(supp P))).val = v := by
      simpa using congrArg Prod.fst (Option.some.inj h)
    have h4 : (((Finset.equivFin (supp P)).symm ⟨(i : ℕ), hi⟩ : ↥(supp P))).val ∈ supp P :=
      (((Finset.equivFin (supp P)).symm ⟨(i : ℕ), hi⟩ : ↥(supp P))).2
    rw [h3] at h4
    exact hv h4
  · rw [enc, dif_neg hi] at h
    simp at h

theorem enc_injective (c : ℕ) :
    Function.Injective (fun P : {P : Cfg (Fin n) // tcount P ≤ c} => enc c P.1) := by
  intro P Q hPQ
  have hPQ' : enc c P.1 = enc c Q.1 := hPQ
  have hcP : (supp P.1).card ≤ c := P.2
  have hcQ : (supp Q.1).card ≤ c := Q.2
  have key : ∀ v : Fin n, P.1 v = Q.1 v := by
    intro v
    by_cases hv : v ∈ supp P.1
    · obtain ⟨i, hi⟩ := exists_enc_index hv hcP
      have h2 : enc c Q.1 i = some (v, (P.1 v).getD false) := by
        rw [← hPQ']; exact hi
      have hvQ : v ∈ supp Q.1 := by
        by_contra hnot
        exact enc_ne_of_not_mem hnot i _ h2
      have hQvne : Q.1 v ≠ none := mem_supp.1 hvQ
      have hlt : (i : ℕ) < (supp Q.1).card := by
        by_contra hge
        rw [enc, dif_neg hge] at h2
        exact absurd h2 (by simp)
      have h3 := enc_apply_of_lt (c := c) (P := Q.1) (i := i) hlt
      rw [h3] at h2
      have hp := Option.some.inj h2
      have hfst : (((Finset.equivFin (supp Q.1)).symm ⟨(i : ℕ), hlt⟩ : ↥(supp Q.1))).val = v := by
        simpa using congrArg Prod.fst hp
      have hsnd : (Q.1 (((Finset.equivFin (supp Q.1)).symm ⟨(i : ℕ), hlt⟩ : ↥(supp Q.1))).val).getD
          false = (P.1 v).getD false := by
        simpa using congrArg Prod.snd hp
      rw [hfst] at hsnd
      have hPvne : P.1 v ≠ none := mem_supp.1 hv
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hPvne
      obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.mp hQvne
      rw [hb, hb'] at hsnd
      simp only [Option.getD_some] at hsnd
      rw [hb, hb', hsnd]
    · have hvP : P.1 v = none := by
        by_contra hne
        exact hv (mem_supp.2 hne)
      have hQnone : Q.1 v = none := by
        by_contra hne
        have hvQ : v ∈ supp Q.1 := mem_supp.2 hne
        obtain ⟨i, hi⟩ := exists_enc_index hvQ hcQ
        have h2 : enc c P.1 i = some (v, (Q.1 v).getD false) := by
          rw [hPQ']; exact hi
        exact enc_ne_of_not_mem hv i _ h2
      rw [hvP, hQnone]
  exact Subtype.ext (funext key)

/-- **Few tokens, few configurations.**  There are at most `(2n+1)^c` configurations with at
most `c` tokens. -/
theorem card_cfg_le (c : ℕ) :
    Fintype.card {P : Cfg (Fin n) // tcount P ≤ c} ≤ (2 * n + 1) ^ c := by
  have hcard : Fintype.card (Fin c → Option (Fin n × Bool)) = (2 * n + 1) ^ c := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fin]
    ring
  rw [← hcard]
  exact Fintype.card_le_of_injective _ (enc_injective c)


/-! ### The token count of the goal configuration -/

theorem supp_goalCfg (T : Task (Fin n))
    (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') :
    supp (goalCfg T) = T.goal.image Lit.var := by
  ext v
  rw [mem_supp, Finset.mem_image]
  constructor
  · intro h
    cases hv : goalCfg T v with
    | none => rw [hv] at h; exact absurd rfl h
    | some b =>
        exact ⟨⟨v, b⟩, (goalCfg_spec T hc v b).1 hv, rfl⟩
  · rintro ⟨l, hl, hlv⟩
    rw [← hlv]
    show goalCfg T l.var ≠ none
    rw [(goalCfg_spec T hc l.var l.val).2 hl]
    simp

theorem tcount_goalCfg (T : Task (Fin n))
    (hc : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b') :
    tcount (goalCfg T) = T.goal.card := by
  rw [tcount, supp_goalCfg T hc, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  have hy' : (⟨x.var, y.val⟩ : Lit (Fin n)) ∈ T.goal := by rw [hxy]; exact hy
  have h1 : x.val = y.val := hc x.var x.val y.val hx hy'
  cases x
  cases y
  simp_all

/-! ### The token count is bounded by the goal size along a solving run -/

theorem tcount_chain_le_last {T : Task (Fin n)} :
    ∀ (l : List (Cfg (Fin n))), l.IsChain (stepRel T) → ∀ x ∈ l, ∀ y,
      l.getLast? = some y → tcount x ≤ tcount y
  | [], _, x, hx, y, _ => by simp at hx
  | [a], _, x, hx, y, hy => by
      simp only [List.mem_singleton] at hx
      rw [hx]
      have hya : a = y := Option.some.inj (by simpa using hy)
      rw [hya]
  | a :: b :: rest, hchain, x, hx, y, hy => by
      have hcons := List.isChain_cons.mp hchain
      have hstep : stepRel T a b := hcons.1 b (by simp)
      obtain ⟨act, hact, htg⟩ := hstep
      have hab : tcount a ≤ tcount b := tcount_step htg
      have hlast : (b :: rest).getLast? = (a :: b :: rest).getLast? := by simp
      have hy' : (b :: rest).getLast? = some y := by rw [hlast]; exact hy
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans hab (tcount_chain_le_last (b :: rest) hcons.2 b (by simp) y hy')
      · exact tcount_chain_le_last (b :: rest) hcons.2 x hx' y hy'

/-! ### The plan-length bound for fixed goal size -/

/-- **Fixed goal size is polynomial.**  A solvable task with `c` goal literals has a plan of
length at most `(2n+1)^c`: a solving token-game run holds at most `c` tokens, a shortest such
run repeats no configuration, and there are at most `(2n+1)^c` configurations with `c` tokens. -/
theorem minLen_le_pow_goal_card (T : Task (Fin n)) (h : T.Solvable) :
    minLen T ≤ (2 * n + 1) ^ T.goal.card := by
  -- a shortest plan and its regressed token-game run
  obtain ⟨π, hπ, hπlen⟩ := minLen_spec h
  obtain ⟨hv, hgoal⟩ := hπ
  obtain ⟨π', P₀, hag, hrun, hπ'len⟩ := exists_tgRun_of_solves ⟨hv, hgoal⟩
  have hcons : ∀ (v : Fin n) (b b' : Bool), (⟨v, b⟩ : Lit (Fin n)) ∈ T.goal →
      (⟨v, b'⟩ : Lit (Fin n)) ∈ T.goal → b = b' := Task.goal_consistent hgoal
  -- its chain of configurations
  obtain ⟨l, hhead, hlast, hlenl, hchain⟩ := exists_chain_of_run hrun
  have hheadP₀ : l.head? = some P₀ := hhead
  -- every configuration of the chain carries at most `|goal|` tokens
  have hcnt : ∀ x ∈ l, tcount x ≤ T.goal.card := by
    intro x hx
    have h1 : tcount x ≤ tcount (goalCfg T) :=
      tcount_chain_le_last l hchain x hx (goalCfg T) hlast
    rw [tcount_goalCfg T hcons] at h1
    exact h1
  -- make the chain repetition-free
  obtain ⟨l', hchain', hnodup', hhead', hlast'⟩ := exists_nodup_chain l hchain
  have hcnt' : ∀ x ∈ l', tcount x ≤ T.goal.card := by
    intro x hx
    have h3 : l'.getLast? = some (goalCfg T) := by rw [hlast']; exact hlast
    have h1 : tcount x ≤ tcount (goalCfg T) :=
      tcount_chain_le_last l' hchain' x hx (goalCfg T) h3
    rw [tcount_goalCfg T hcons] at h1
    exact h1
  -- counting configurations
  have hbound : l'.length ≤ (2 * n + 1) ^ T.goal.card := by
    rw [← List.toFinset_card_of_nodup hnodup']
    have hsub : l'.toFinset ⊆
        Finset.univ.filter (fun P : Cfg (Fin n) => tcount P ≤ T.goal.card) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcnt' x (List.mem_toFinset.mp hx)
    calc l'.toFinset.card
        ≤ (Finset.univ.filter (fun P : Cfg (Fin n) => tcount P ≤ T.goal.card)).card :=
          Finset.card_le_card hsub
      _ = Fintype.card {P : Cfg (Fin n) // tcount P ≤ T.goal.card} := by
          rw [Fintype.card_subtype]
      _ ≤ (2 * n + 1) ^ T.goal.card := card_cfg_le _
  -- reconstruct a run, hence a plan, from the repetition-free chain
  have hhead'' : l'.head? = some P₀ := by rw [hhead']; exact hhead
  obtain ⟨Q, π'', hrun', hlastQ, hlen''⟩ := exists_run_of_chain T l' P₀ hhead'' hchain'
  have hQ : Q = goalCfg T := by
    rw [hlast'] at hlastQ
    rw [hlast] at hlastQ
    exact (Option.some.inj hlastQ).symm
  subst hQ
  have hlen''le : π''.length ≤ (2 * n + 1) ^ T.goal.card := by omega
  obtain ⟨σ, hσ, hσlen⟩ := (exists_plan_le_iff_exists_run_le T π''.length).2
    ⟨π'', P₀, goalCfg T, hag, hrun', isGoal_goalCfg T hcons, le_rfl⟩
  have := minLen_le hσ
  omega


/-! ### Composition of plans -/

theorem run_append (s : State (Fin n)) (π σ : List (Action (Fin n))) :
    run s (π ++ σ) = run (run s π) σ := by
  induction π generalizing s with
  | nil => rfl
  | cons a t ih => exact ih (step s a)

theorem valid_append (T : Task (Fin n)) (s : State (Fin n)) (π σ : List (Action (Fin n))) :
    T.Valid s (π ++ σ) ↔ T.Valid s π ∧ T.Valid (run s π) σ := by
  induction π generalizing s with
  | nil =>
      rw [show run s ([] : List (Action (Fin n))) = s from rfl]
      exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons a t ih =>
      have hstep : run s (a :: t) = run (step s a) t := rfl
      simp only [List.cons_append, Task.Valid, hstep]
      rw [ih (step s a)]
      tauto

/-! ### The state-space bound: at most `2^n` steps -/

/-- **Shortest plans are shorter than the state space.**  A shortest plan visits no state twice,
so it has at most `2^n` actions. -/
theorem minLen_le_two_pow (T : Task (Fin n)) (h : T.Solvable) : minLen T ≤ 2 ^ n := by
  obtain ⟨π, hπ, hπlen⟩ := minLen_spec h
  -- cutting a loop out of a plan
  have cut : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ≤ π.length →
      run T.init (π.take k₁) = run T.init (π.take k₂) → False := by
    intro k₁ k₂ hlt hk₂ heq
    have hv1 : T.Valid T.init (π.take k₁) ∧ T.Valid (run T.init (π.take k₁)) (π.drop k₁) :=
      (valid_append T T.init (π.take k₁) (π.drop k₁)).1 (by rw [List.take_append_drop]; exact hπ.1)
    have hv2 : T.Valid (run T.init (π.take k₂)) (π.drop k₂) :=
      ((valid_append T T.init (π.take k₂) (π.drop k₂)).1
        (by rw [List.take_append_drop]; exact hπ.1)).2
    have hval : T.Valid T.init (π.take k₁ ++ π.drop k₂) :=
      (valid_append T T.init (π.take k₁) (π.drop k₂)).2 ⟨hv1.1, by rw [heq]; exact hv2⟩
    have hrun_eq : run T.init (π.take k₁ ++ π.drop k₂) = run T.init π := by
      rw [run_append, heq, ← run_append, List.take_append_drop]
    have hsolves : T.Solves (π.take k₁ ++ π.drop k₂) :=
      ⟨hval, by rw [hrun_eq]; exact hπ.2⟩
    have hlen_lt : (π.take k₁ ++ π.drop k₂).length < π.length := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have hle := minLen_le hsolves
    omega
  -- the prefix-state map is injective
  let g : Fin (π.length + 1) → State (Fin n) := fun k => run T.init (π.take (k : ℕ))
  have hg : Function.Injective g := by
    intro k₁ k₂ heq
    have h1 : (k₁ : ℕ) ≤ π.length := by have := k₁.2; omega
    have h2 : (k₂ : ℕ) ≤ π.length := by have := k₂.2; omega
    rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with h | h | h
    · exact absurd heq (cut _ _ h h2)
    · exact Fin.ext h
    · exact absurd heq.symm (cut _ _ h h1)
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  omega

/-! ### Corollaries: one goal literal, fixed goal size, and NP membership of the class -/

/-- **One goal literal.**  A solvable task whose goal is a single literal has a plan of length
at most `2n+1`. -/
theorem minLen_le_two_n_add_one (T : Task (Fin n)) (h : T.Solvable) (hcard : T.goal.card ≤ 1) :
    minLen T ≤ 2 * n + 1 := by
  have h1 := minLen_le_pow_goal_card T h
  have h2 : (2 * n + 1) ^ T.goal.card ≤ 2 * n + 1 := by
    rcases Nat.eq_zero_or_pos T.goal.card with h0 | hpos
    · rw [h0]; simp
    · have h1' : T.goal.card = 1 := by omega
      rw [h1']
      simp
  omega

/-- **Fixed goal size is a polynomial class.**  For every `c` there is a polynomial `p` with
`minLen T ≤ p n` for every solvable task whose goal has at most `c` literals. -/
theorem exists_poly_of_goal_card_le (c : ℕ) :
    ∃ p : ℕ → ℕ, Witness.IsPoly p ∧ ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.card ≤ c →
      minLen T ≤ p n := by
  refine ⟨fun m => (2 * m + 1) ^ c, ⟨3 ^ c, c, fun m => ?_⟩, fun n T h hc => ?_⟩
  · rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) c
  · have h1 := minLen_le_pow_goal_card T h
    have h2 : (2 * n + 1) ^ T.goal.card ≤ (2 * n + 1) ^ c :=
      Nat.pow_le_pow_right (by omega) hc
    exact le_trans h1 h2

/-- The plan verifier of `Strips11/Cost.lean`, restricted to tasks whose goal has at most `c`
literals (a decidable side condition that costs one step). -/
def verifySmall (c : ℕ) (n : ℕ) (T : Task (Fin n)) (π : List (Action (Fin n))) : Bool × ℕ :=
  if T.goal.card ≤ c then verify n T π else (false, 1)

/-- **Plan existence is in NP on the class of bounded goal size.**  For fixed `c`, solvability
of an `n`-variable task with at most `c` goal literals is decided by guessing a plan of the
polynomial length `(2n+1)^c` and checking it.  This is `Witness.InNP` with the verifier that
also checks the side condition `|goal| ≤ c`. -/
theorem inNP_of_goal_card_le (c : ℕ) :
    ∃ q : ℕ → ℕ, Witness.IsPoly q ∧ ∀ (n : ℕ) (T : Task (Fin n)),
      (T.Solvable ∧ T.goal.card ≤ c) ↔
        ∃ π : List (Action (Fin n)), π.length ≤ q n ∧ (verifySmall c n T π).2 ≤ q n ∧
          (verifySmall c n T π).1 = true := by
  have hpoly : Witness.IsPoly (fun m => (2 * m + 1) ^ c) :=
    ⟨3 ^ c, c, fun m => by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) c⟩
  refine ⟨fun m => ((2 * m + 1) ^ c + 1) * (2 * m + 2) + 1, Witness.IsPoly.mul_linear hpoly,
    fun n T => ?_⟩
  constructor
  · rintro ⟨hT, hcard⟩
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec hT
    have hvs : verifySmall c n T σ = verify n T σ := by
      simp only [verifySmall, if_pos hcard]
    have hplan : σ.length ≤ (2 * n + 1) ^ c := by
      have h1 := minLen_le_pow_goal_card T hT
      have h2 : (2 * n + 1) ^ T.goal.card ≤ (2 * n + 1) ^ c :=
        Nat.pow_le_pow_right (by omega) hcard
      omega
    have hcost : (verifySmall c n T σ).2 ≤ ((2 * n + 1) ^ c + 1) * (2 * n + 2) + 1 := by
      rw [hvs]
      have h1 := verify_cost n T σ
      have h2 : (σ.length + 1) * (2 * n + 2) ≤ ((2 * n + 1) ^ c + 1) * (2 * n + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hlen : σ.length ≤ ((2 * n + 1) ^ c + 1) * (2 * n + 2) + 1 := by
      have h0 : (1 : ℕ) ≤ (2 * n + 2) := by omega
      have h3 : (2 * n + 1) ^ c + 1 ≤ ((2 * n + 1) ^ c + 1) * (2 * n + 2) := by
        calc (2 * n + 1) ^ c + 1 = ((2 * n + 1) ^ c + 1) * 1 := by ring
          _ ≤ ((2 * n + 1) ^ c + 1) * (2 * n + 2) := Nat.mul_le_mul_left _ h0
      omega
    exact ⟨σ, hlen, hcost, by rw [hvs]; exact (verify_spec n T σ).2 hσ⟩
  · rintro ⟨σ, _, _, hok⟩
    by_cases hgs : T.goal.card ≤ c
    · have hvs : verifySmall c n T σ = verify n T σ := by simp only [verifySmall, if_pos hgs]
      rw [hvs] at hok
      exact ⟨⟨σ, (verify_spec n T σ).1 hok⟩, hgs⟩
    · simp only [verifySmall, if_neg hgs] at hok
      exact absurd hok (by simp)



/-! ### Write counts ("flip identity") -/

/-- **Write counts add up to the plan length.**  Every action of a STRIPS-1-1 plan writes exactly
one variable, so the length of an action list is the sum over variables of the number of times
it writes that variable.  (HANDOFF §48 addendum 3: the "flip identity".) -/
theorem plan_length_eq_sum_writes (π : List (Action (Fin n))) :
    π.length = ∑ v : Fin n, (π.filter (fun a => a.eff.var = v)).length := by
  induction π with
  | nil => simp
  | cons a t ih =>
      have h1 : ∀ v : Fin n, ((a :: t).filter (fun a => a.eff.var = v)).length
          = (t.filter (fun a => a.eff.var = v)).length + (if a.eff.var = v then 1 else 0) := by
        intro v
        rw [List.filter_cons]
        by_cases hv : a.eff.var = v <;> simp [hv]
      rw [List.length_cons, ih,
        Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => h1 v), Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq]
      simp

/-- No variable is written more often than the plan is long. -/
theorem writes_le_length (π : List (Action (Fin n))) (v : Fin n) :
    (π.filter (fun a => a.eff.var = v)).length ≤ π.length := by
  have := plan_length_eq_sum_writes π
  have h1 : (π.filter (fun a => a.eff.var = v)).length
      ≤ ∑ w : Fin n, (π.filter (fun a => a.eff.var = w)).length :=
    Finset.single_le_sum (f := fun w => (π.filter (fun a => a.eff.var = w)).length)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ v)
  omega

/-- Some variable is written at least `|π| / n` times: the plan length is at most `n` times the
largest write count.  Together with `writes_le_length`, the maximal write count and the plan
length agree within a factor `n`. -/
theorem exists_writes_mul_ge (π : List (Action (Fin n))) (hn : 0 < n) :
    ∃ v : Fin n, π.length ≤ n * (π.filter (fun a => a.eff.var = v)).length := by
  by_contra hcon
  rw [not_exists] at hcon
  simp only [not_le] at hcon
  have hlt : ∑ v : Fin n, n * (π.filter (fun a => a.eff.var = v)).length
      < ∑ _v : Fin n, π.length := by
    apply Finset.sum_lt_sum
    · intro v _
      exact le_of_lt (hcon v)
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _, hcon _⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
    ← plan_length_eq_sum_writes π] at hlt
  exact absurd hlt (lt_irrefl _)

/-! ### Two exact laws for `minLen` -/

/-- `minLen T = 0` exactly when the empty plan solves `T` or `T` is unsolvable. -/
theorem minLen_eq_zero_iff (T : Task (Fin n)) :
    minLen T = 0 ↔ T.Solves [] ∨ ¬ T.Solvable := by
  constructor
  · intro h
    by_cases hsol : T.Solvable
    · left
      obtain ⟨π, hπ, hlen⟩ := minLen_spec hsol
      have : π.length = 0 := by omega
      rw [List.length_eq_zero_iff] at this
      subst this
      exact hπ
    · right; exact hsol
  · rintro (h | h)
    · have hle := minLen_le h
      simpa using hle
    · exact minLen_eq_zero_of_not_solvable h

/-! ### The loop-deletion lemma, and shortest plans have no no-op step -/

/-- **Cutting a loop.**  If a solving plan returns to the same state after `k₁` and after `k₂ > k₁`
steps, deleting the excursion gives a strictly shorter solving plan. -/
theorem exists_shorter_of_run_eq (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (hk : k₂ ≤ π.length)
    (heq : run T.init (π.take k₁) = run T.init (π.take k₂)) :
    ∃ σ : List (Action (Fin n)), T.Solves σ ∧ σ.length < π.length := by
  have hv1 : T.Valid T.init (π.take k₁) ∧ T.Valid (run T.init (π.take k₁)) (π.drop k₁) :=
    (valid_append T T.init (π.take k₁) (π.drop k₁)).1 (by rw [List.take_append_drop]; exact hπ.1)
  have hv2 : T.Valid (run T.init (π.take k₂)) (π.drop k₂) :=
    ((valid_append T T.init (π.take k₂) (π.drop k₂)).1
      (by rw [List.take_append_drop]; exact hπ.1)).2
  have hval : T.Valid T.init (π.take k₁ ++ π.drop k₂) :=
    (valid_append T T.init (π.take k₁) (π.drop k₂)).2 ⟨hv1.1, by rw [heq]; exact hv2⟩
  have hrun_eq : run T.init (π.take k₁ ++ π.drop k₂) = run T.init π := by
    rw [run_append, heq, ← run_append, List.take_append_drop]
  refine ⟨π.take k₁ ++ π.drop k₂, ⟨hval, by rw [hrun_eq]; exact hπ.2⟩, ?_⟩
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- **No no-op step in a shortest plan.**  A shortest plan never applies an action that leaves the
state unchanged (HANDOFF §48 addendum 10 uses this to show that consecutive writes of a variable
alternate). -/
theorem shortest_plan_no_noop (T : Task (Fin n)) {π : List (Action (Fin n))} (hπ : T.Solves π)
    (hlen : π.length = minLen T) :
    ∀ (i : ℕ) (hi : i < π.length), step (run T.init (π.take i)) π[i] ≠ run T.init (π.take i) := by
  intro i hi hstep
  have htake : π.take (i + 1) = π.take i ++ [π[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have heq : run T.init (π.take i) = run T.init (π.take (i + 1)) := by
    rw [htake, run_append]
    simp only [run, hstep]
  obtain ⟨σ, hσ, hσlen⟩ := exists_shorter_of_run_eq T hπ (Nat.lt_succ_self i) (by omega) heq
  have := minLen_le hσ
  omega


/-! ### The repair criterion for the deletion increment -/

/-- `Task.Valid` does not depend on the goal. -/
theorem valid_restrictTask_iff (T : Task (Fin n)) (l : Lit (Fin n)) (s : State (Fin n))
    (π : List (Action (Fin n))) : (restrictTask T l).Valid s π ↔ T.Valid s π := by
  induction π generalizing s with
  | nil => exact Iff.rfl
  | cons a t ih =>
      exact ⟨fun h => ⟨h.1, h.2.1, (ih (step s a)).1 h.2.2⟩,
        fun h => ⟨h.1, h.2.1, (ih (step s a)).2 h.2.2⟩⟩

/-- **Repair criterion.**  If every state that satisfies all goal literals except `l` can be
repaired to a state satisfying the whole goal in at most `k` applicable steps (preserving the
other goal literals), then deleting `l` shortens a shortest plan by at most `k`:

    minLen T ≤ minLen (T - l) + k.

This is the general form of the observation that a *usable producer* of `l` costs one step, and
it is the step that turns the residual hypothesis `GRne C` into a statement about repair
distances from almost-goal states. -/
theorem minLen_le_of_repair (T : Task (Fin n)) (l : Lit (Fin n)) (_hl : l ∈ T.goal) (k : ℕ)
    (hrep : ∀ z : State (Fin n), (∀ m ∈ T.goal, m ≠ l → z.Sat m) →
      ∃ τ : List (Action (Fin n)), T.Valid z τ ∧ τ.length ≤ k ∧
        (run z τ).Sat l ∧ ∀ m ∈ T.goal, m ≠ l → (run z τ).Sat m) :
    minLen T ≤ minLen (restrictTask T l) + k := by
  by_cases hT : T.Solvable
  · have hsol' : (restrictTask T l).Solvable := by
      obtain ⟨π, hπ⟩ := hT
      exact ⟨π, restrict_solves hπ⟩
    obtain ⟨σ, hσ, hσlen⟩ := minLen_spec hsol'
    have hz : ∀ m ∈ T.goal, m ≠ l → (run T.init σ).Sat m := by
      intro m hm hne
      exact hσ.2 m (Finset.mem_erase.mpr ⟨hne, hm⟩)
    obtain ⟨τ, hvalid, hlen, hsat, hpres⟩ := hrep (run T.init σ) hz
    have hvalσ : T.Valid T.init σ := (valid_restrictTask_iff T l T.init σ).1 hσ.1
    have hsol : T.Solves (σ ++ τ) := by
      refine ⟨(valid_append T T.init σ τ).2 ⟨hvalσ, hvalid⟩, ?_⟩
      intro m hm
      by_cases hml : m = l
      · rw [run_append, hml]; exact hsat
      · rw [run_append]; exact hpres m hm hml
    have h1 := minLen_le hsol
    simp only [List.length_append] at h1
    omega
  · rw [minLen_eq_zero_of_not_solvable hT]
    omega

/-- **A usable producer costs one step.**  If some task action has effect `l` and a precondition
that is itself a goal literal on another variable, then deleting `l` shortens a shortest plan by
at most one.  (The mechanical half of the localisation: only *trapped* goal literals can be
expensive.) -/
theorem minLen_le_succ_of_usable_producer (T : Task (Fin n)) (l : Lit (Fin n)) (hl : l ∈ T.goal)
    (a : Action (Fin n)) (ha : a ∈ T.acts) (heff : a.eff = l)
    (hpre : a.pre ∈ T.goal) (hne : a.pre.var ≠ l.var)
    (hcons : ∀ m ∈ T.goal, m.var = l.var → m = l) :
    minLen T ≤ minLen (restrictTask T l) + 1 := by
  refine minLen_le_of_repair T l hl 1 (fun z hz => ?_)
  have hzpre : z.Sat a.pre := hz a.pre hpre (fun h => hne (by rw [h]))
  refine ⟨[a], ⟨ha, hzpre, trivial⟩, by simp, ?_, ?_⟩
  · rw [← heff]
    exact State.sat_set z a.eff
  · intro m hm hml
    have hvar : m.var ≠ a.eff.var := by
      intro h
      rw [heff] at h
      exact hml (hcons m hm h)
    have hrun : run z [a] = step z a := rfl
    rw [hrun]
    show (z.set a.eff) m.var = m.val
    rw [State.set_other z a.eff hvar]
    exact hz m hm hml


/-! ### The residual in repair form -/

/-- **The repair form of the residual.**  Every solvable task with a nonempty goal has a goal
literal `l` such that *every* state satisfying the other goal literals can be repaired to a state
satisfying all of them in at most `C * n` applicable steps, each repair preserving the other goal
literals.  By `minLen_le_of_repair` this is a sufficient condition for `GRne C` (and it is the form
in which the trap analysis produces its bounds: a repair distance, not a deletion increment). -/
def GRrep (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Task (Fin n)), T.Solvable → T.goal.Nonempty →
    ∃ l ∈ T.goal, ∀ z : State (Fin n), (∀ m ∈ T.goal, m ≠ l → z.Sat m) →
      ∃ τ : List (Action (Fin n)), T.Valid z τ ∧ τ.length ≤ C * n ∧
        (run z τ).Sat l ∧ ∀ m ∈ T.goal, m ≠ l → (run z τ).Sat m

/-- **The deletion chain, in repair form.** -/
theorem minLen_le_of_GRrep (C : ℕ) (h : GRrep C) (n : ℕ) :
    ∀ (k : ℕ) (T : Task (Fin n)), T.goal.card = k → T.Solvable →
      minLen T ≤ C * n * T.goal.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk hT
    by_cases hemp : T.goal = ∅
    · have h0 : T.Solves [] := by
        refine ⟨trivial, ?_⟩
        intro l hl
        rw [hemp] at hl
        exact absurd hl (by simp)
      have h1 := minLen_le h0
      rw [hemp] at *
      simp at h1 ⊢
      omega
    · have hne : T.goal.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨l, hl, hrep⟩ := h n T hT hne
      have hstep : minLen T ≤ minLen (restrictTask T l) + C * n :=
        minLen_le_of_repair T l hl (C * n) hrep
      have hcard : (restrictTask T l).goal.card = T.goal.card - 1 := by
        show (T.goal.erase l).card = T.goal.card - 1
        rw [Finset.card_erase_of_mem hl]
      have hpos : 1 ≤ T.goal.card := Finset.card_pos.mpr ⟨l, hl⟩
      have hlt : (restrictTask T l).goal.card < k := by omega
      have hsol' : (restrictTask T l).Solvable := by
        obtain ⟨π, hπ⟩ := hT
        exact ⟨π, restrict_solves hπ⟩
      have hih := ih _ hlt (restrictTask T l) rfl hsol'
      calc minLen T ≤ minLen (restrictTask T l) + C * n := hstep
        _ ≤ C * n * (restrictTask T l).goal.card + C * n := by linarith
        _ = C * n * T.goal.card := by
            rw [hcard]
            have h1 : T.goal.card - 1 + 1 = T.goal.card := Nat.sub_add_cancel hpos
            calc C * n * (T.goal.card - 1) + C * n = C * n * ((T.goal.card - 1) + 1) := by ring
              _ = C * n * T.goal.card := by rw [h1]

/-- **The repair form implies polynomial plans.** -/
theorem polyPlans_of_GRrep (C : ℕ) (h : GRrep C) : Witness.PolyPlans := by
  refine ⟨fun m => C * m * m, ⟨C, 2, fun m => ?_⟩, fun n T hT => ?_⟩
  · have h1 : m * m ≤ (m + 1) ^ 2 := by nlinarith
    calc C * m * m = C * (m * m) := by ring
      _ ≤ C * (m + 1) ^ 2 := Nat.mul_le_mul_left C h1
  · obtain ⟨π, hπ, hlen⟩ := minLen_spec hT
    refine ⟨π, hπ, ?_⟩
    have h1 : minLen T ≤ C * n * T.goal.card := minLen_le_of_GRrep C h n T.goal.card T rfl hT
    have hcons : ∀ l ∈ T.goal, ∀ l' ∈ T.goal, l.var = l'.var → l = l' := by
      intro l hl l' hl' h
      obtain ⟨σ, hσ, _⟩ := minLen_spec hT
      have hsat := hσ.2
      have e1 : (run T.init σ) l.var = l.val := hsat l hl
      have e2 : (run T.init σ) l'.var = l'.val := hsat l' hl'
      rw [← h] at e2
      rw [e1] at e2
      cases l; cases l'
      simp_all
    have h2 : T.goal.card ≤ n := Witness.goal_card_le_of_consistent T hcons
    rw [hlen]
    calc minLen T ≤ C * n * T.goal.card := h1
      _ ≤ C * n * n := Nat.mul_le_mul_left (C * n) h2

/-- **The repair form implies NP membership.** -/
theorem inNP_of_GRrep (C : ℕ) (h : GRrep C) :
    Witness.InNP (fun n => {T : Task (Fin n) | T.Solvable}) :=
  Witness.inNP_of_polyPlans (polyPlans_of_GRrep C h)

/-! ### Axiom check -/

#print axioms Bounds.valid_restrictTask_iff
#print axioms Bounds.minLen_le_of_GRrep
#print axioms Bounds.polyPlans_of_GRrep
#print axioms Bounds.inNP_of_GRrep
#print axioms Bounds.minLen_le_of_repair
#print axioms Bounds.minLen_le_succ_of_usable_producer
#print axioms Bounds.plan_length_eq_sum_writes
#print axioms Bounds.exists_writes_mul_ge
#print axioms Bounds.minLen_eq_zero_iff
#print axioms Bounds.shortest_plan_no_noop
#print axioms Bounds.tcount_step
#print axioms Bounds.tcount_run
#print axioms Bounds.exists_nodup_chain
#print axioms Bounds.card_cfg_le
#print axioms Bounds.minLen_le_pow_goal_card
#print axioms Bounds.minLen_le_two_n_add_one
#print axioms Bounds.exists_poly_of_goal_card_le
#print axioms Bounds.inNP_of_goal_card_le
#print axioms Bounds.minLen_le_two_pow

end Bounds

end Strips11
