import Strips11.Laps

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Strips11
namespace M6Boundary

open Strips11 M4Laps M4Laps.LConf

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

/-- The literal digraph: one arc `pre → eff` per action of the task. -/
def LDArc (T : Task V) (l l' : Lit V) : Prop := ∃ a ∈ T.acts, a.pre = l ∧ a.eff = l'

/-- The literals reachable from `l` in the literal digraph. -/
noncomputable def LReach (T : Task V) (l : Lit V) : Finset (Lit V) := by
  classical
  exact Finset.univ.filter (fun l' => Relation.ReflTransGen (LDArc T) l l')

/-- The SCC rank of a literal: the number of literals reachable from it. -/
noncomputable def lrank (T : Task V) (l : Lit V) : ℕ := (LReach T l).card

theorem mem_LReach {T : Task V} {l l' : Lit V} :
    l' ∈ LReach T l ↔ Relation.ReflTransGen (LDArc T) l l' := by
  classical
  simp [LReach]

theorem card_lit_le : Fintype.card (Lit V) ≤ 2 * Fintype.card V := by
  have h : (Finset.univ : Finset (Lit V)).card ≤ (Finset.univ : Finset (V × Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun l : Lit V => (l.var, l.val)) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a _ b _ hab
      have h1 : a.var = b.var := congrArg Prod.fst hab
      have h2 : a.val = b.val := congrArg Prod.snd hab
      cases a; cases b; simp_all
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h
  omega

theorem lrank_le (T : Task V) (l : Lit V) : lrank T l ≤ 2 * Fintype.card V := by
  have h1 : (LReach T l).card ≤ Fintype.card (Lit V) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have h2 : Fintype.card (Lit V) ≤ 2 * Fintype.card V := card_lit_le
  unfold lrank
  omega

theorem LReach_mono {T : Task V} {l l' : Lit V} (h : LDArc T l l') :
    LReach T l' ⊆ LReach T l := by
  intro x hx
  rw [mem_LReach] at hx ⊢
  exact Relation.ReflTransGen.head h hx

theorem lrank_arc_le {T : Task V} {l l' : Lit V} (h : LDArc T l l') :
    lrank T l' ≤ lrank T l := by
  unfold lrank
  exact Finset.card_le_card (LReach_mono h)

theorem lrank_arc_lt {T : Task V} {l l' : Lit V} (h : LDArc T l l')
    (hne : ¬ Relation.ReflTransGen (LDArc T) l' l) : lrank T l' < lrank T l := by
  unfold lrank
  refine Finset.card_lt_card ?_
  refine ⟨LReach_mono h, ?_⟩
  intro hsub
  have hl : l ∈ LReach T l := by rw [mem_LReach]
  have h2 := hsub hl
  rw [mem_LReach] at h2
  exact hne h2

/-- Two literals lie in one strongly connected component of the literal digraph. -/
def LitRel (T : Task V) (l l' : Lit V) : Prop :=
  Relation.ReflTransGen (LDArc T) l l' ∧ Relation.ReflTransGen (LDArc T) l' l

/-- A **boundary step**: the two literals sit on different variables and in different SCCs. -/
def Boundary (T : Task V) (a : Action V) : Prop :=
  a.pre.var ≠ a.eff.var ∧ ¬ LitRel T a.pre a.eff

theorem boundary_strict {T : Task V} {a : Action V} (ha : a ∈ T.acts) (hb : Boundary T a) :
    lrank T a.eff < lrank T a.pre := by
  obtain ⟨hne, hnr⟩ := hb
  refine lrank_arc_lt ⟨a, ha, rfl, rfl⟩ ?_
  exact fun h => hnr ⟨Relation.ReflTransGen.single ⟨a, ha, rfl, rfl⟩, h⟩

theorem lit_mk {l : Lit V} {b : Bool} (h : b = l.val) : (⟨l.var, b⟩ : Lit V) = l := by
  subst h; cases l; rfl

/-- The rank weight of the token standing at `v`. -/
noncomputable def term (T : Task V) (L : LConf V) (v : V) : ℕ :=
  match L v with
  | some (b, _) => lrank T ⟨v, b⟩
  | none => 0

theorem term_some {T : Task V} {L : LConf V} {v : V} {b : Bool} {t : ℕ}
    (h : L v = some (b, t)) : term T L v = lrank T ⟨v, b⟩ := by
  simp [term, h]

theorem term_none {T : Task V} {L : LConf V} {v : V} (h : L v = none) : term T L v = 0 := by
  simp [term, h]

theorem term_congr {T : Task V} {L L' : LConf V} {v : V} (h : L v = L' v) :
    term T L v = term T L' v := by simp [term, h]

theorem term_le (T : Task V) (L : LConf V) (v : V) : term T L v ≤ 2 * Fintype.card V := by
  unfold term
  cases h : L v with
  | none => exact Nat.zero_le _
  | some p => exact lrank_le T _

/-- The potential: the sum over the tokens of the SCC rank of their literals. -/
noncomputable def Phi (T : Task V) (L : LConf V) : ℕ := Finset.univ.sum (term T L)

theorem Phi_univ (T : Task V) (L : LConf V) : Phi T L = ∑ v : V, term T L v := rfl

theorem Phi_le (T : Task V) (L : LConf V) :
    Phi T L ≤ Fintype.card V * (2 * Fintype.card V) := by
  rw [Phi_univ]
  calc ∑ v : V, term T L v ≤ ∑ _v : V, 2 * Fintype.card V :=
        Finset.sum_le_sum (fun v _ => term_le T L v)
    _ = Fintype.card V * (2 * Fintype.card V) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### §3  The two step identities -/

theorem Phi_nxtMove {T : Task V} {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) (hbv : b = a.pre.val)
    (huv : a.pre.var ≠ a.eff.var) (hfree : L a.eff.var = none) :
    Phi T L + lrank T a.eff = Phi T (nxtMove L a) + lrank T a.pre := by
  classical
  have hu : a.pre.var ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have hv : a.eff.var ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have hvu : a.eff.var ∈ (Finset.univ : Finset V).erase a.pre.var :=
    Finset.mem_erase.2 ⟨huv.symm, hv⟩
  have hL1 : Phi T L = term T L a.pre.var
      + Finset.sum ((Finset.univ : Finset V).erase a.pre.var) (term T L) :=
    (Finset.add_sum_erase _ (term T L) hu).symm
  have hL2 : Finset.sum ((Finset.univ : Finset V).erase a.pre.var) (term T L)
      = term T L a.eff.var
        + Finset.sum (((Finset.univ : Finset V).erase a.pre.var).erase a.eff.var) (term T L) :=
    (Finset.add_sum_erase _ (term T L) hvu).symm
  have hM1 : Phi T (nxtMove L a) = term T (nxtMove L a) a.pre.var
      + Finset.sum ((Finset.univ : Finset V).erase a.pre.var) (term T (nxtMove L a)) :=
    (Finset.add_sum_erase _ (term T (nxtMove L a)) hu).symm
  have hM2 : Finset.sum ((Finset.univ : Finset V).erase a.pre.var) (term T (nxtMove L a))
      = term T (nxtMove L a) a.eff.var
        + Finset.sum (((Finset.univ : Finset V).erase a.pre.var).erase a.eff.var)
            (term T (nxtMove L a)) :=
    (Finset.add_sum_erase _ (term T (nxtMove L a)) hvu).symm
  have hE : Finset.sum (((Finset.univ : Finset V).erase a.pre.var).erase a.eff.var)
        (term T (nxtMove L a))
      = Finset.sum (((Finset.univ : Finset V).erase a.pre.var).erase a.eff.var) (term T L) := by
    refine Finset.sum_congr rfl ?_
    intro w hw
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    obtain ⟨hwv, hwu, -⟩ := hw
    refine term_congr ?_
    rw [LConf.nxtMove_apply hb, if_neg hwv, if_neg hwu]
  have h1 : term T L a.pre.var = lrank T a.pre := by
    rw [term_some hb, lit_mk hbv]
  have h2 : term T L a.eff.var = 0 := term_none hfree
  have h3 : term T (nxtMove L a) a.pre.var = 0 := by
    refine term_none ?_
    rw [LConf.nxtMove_apply hb, if_neg huv, if_pos rfl]
  have h4 : term T (nxtMove L a) a.eff.var = lrank T a.eff := by
    rw [term_some (v := a.eff.var) (b := a.eff.val) (t := t) ?_, lit_mk rfl]
    rw [LConf.nxtMove_apply hb, if_pos rfl]
  rw [hL1, hL2, hM1, hM2, hE, h1, h2, h3, h4]
  omega

theorem Phi_nxtSplit {T : Task V} {L : LConf V} {a : Action V} {b : Bool} {t : ℕ}
    (hb : L a.pre.var = some (b, t)) (hfree : L a.eff.var = none) :
    Phi T (nxtSplit L a) = Phi T L + lrank T a.eff := by
  classical
  have hv : a.eff.var ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have hL1 : Phi T L = term T L a.eff.var
      + Finset.sum ((Finset.univ : Finset V).erase a.eff.var) (term T L) :=
    (Finset.add_sum_erase _ (term T L) hv).symm
  have hM1 : Phi T (nxtSplit L a) = term T (nxtSplit L a) a.eff.var
      + Finset.sum ((Finset.univ : Finset V).erase a.eff.var) (term T (nxtSplit L a)) :=
    (Finset.add_sum_erase _ (term T (nxtSplit L a)) hv).symm
  have hE : Finset.sum ((Finset.univ : Finset V).erase a.eff.var) (term T (nxtSplit L a))
      = Finset.sum ((Finset.univ : Finset V).erase a.eff.var) (term T L) := by
    refine Finset.sum_congr rfl ?_
    intro w hw
    rw [Finset.mem_erase] at hw
    obtain ⟨hwv, -⟩ := hw
    refine term_congr ?_
    rw [LConf.nxtSplit_apply hb, if_neg hwv]
  have h2 : term T L a.eff.var = 0 := term_none hfree
  have h4 : term T (nxtSplit L a) a.eff.var = lrank T a.eff := by
    rw [term_some (v := a.eff.var) (b := a.eff.val) (t := LConf.fresh L) ?_, lit_mk rfl]
    rw [LConf.nxtSplit_apply hb, if_pos rfl]
  rw [hL1, hM1, hE, h2, h4]
  omega


/-! ### §4  Counts along a script -/

/-- The number of boundary steps of a script. -/
noncomputable def bcnt (T : Task V) : Script V → ℕ
  | [] => 0
  | (a, _) :: rest => (if Boundary T a then 1 else 0) + bcnt T rest

/-- The budget the splits of a script allow. -/
noncomputable def ssum (T : Task V) : Script V → ℕ
  | [] => 0
  | (a, true) :: rest => lrank T a.eff + 1 + ssum T rest
  | (a, false) :: rest => ssum T rest

/-- The number of splits of a script. -/
noncomputable def nsp : Script V → ℕ
  | [] => 0
  | (_, true) :: rest => 1 + nsp rest
  | (_, false) :: rest => nsp rest

/-- **THE ACCOUNTING.**  Every boundary step is paid for by the potential, up to the budget the
splits allow.  Only NoSelf steps are treated: a self-guarded action keeps its token on the same
variable, so its literal is not an arc of the literal digraph and the potential can rise.  The
tree's normal form `minLen_ext` removes self-flips at no cost, which is what makes that enough. -/
theorem bcnt_le_Phi (T : Task V) :
    ∀ (s : Script V) (L : LConf V), (∀ p ∈ s, p.1.pre.var ≠ p.1.eff.var) →
      RunOk T L s → bcnt T s + Phi T (lfinal L s) ≤ Phi T L + ssum T s := by
  intro s
  induction s with
  | nil =>
      intro L _ _
      simp [bcnt, ssum, lfinal]
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      intro L hns hrun
      obtain ⟨hstep, hrest⟩ := hrun
      obtain ⟨ha, hpre, hmove, hsplit⟩ := hstep
      have hnsa : a.pre.var ≠ a.eff.var := hns (a, sp) (by simp)
      have hnsrest : ∀ p ∈ rest, p.1.pre.var ≠ p.1.eff.var :=
        fun p hp => hns p (List.mem_cons_of_mem _ hp)
      obtain ⟨b, t, hb⟩ := has_some_of_holds hpre
      have hbv : b = a.pre.val := by
        have h1 : (L a.pre.var).map Prod.fst = some a.pre.val := hpre
        rw [hb] at h1
        simpa using h1
      have hIH := ih (nxt L a sp) hnsrest hrest
      cases sp with
      | false =>
          have hfree : L a.eff.var = none := by
            rcases hmove rfl with h | h
            · exact absurd h hnsa
            · exact LConf.val_eq_none.1 h
          have hid := Phi_nxtMove (T := T) hb hbv hnsa hfree
          have hle := lrank_arc_le (T := T) (l := a.pre) (l' := a.eff) ⟨a, ha, rfl, rfl⟩
          simp only [bcnt, ssum, lfinal]
          rw [LConf.nxt_false] at hIH ⊢
          by_cases hB : Boundary T a
          · rw [if_pos hB]
            have hlt := boundary_strict ha hB
            omega
          · rw [if_neg hB]
            omega
      | true =>
          have hfree : L a.eff.var = none := LConf.val_eq_none.1 (hsplit rfl)
          have hid := Phi_nxtSplit (T := T) (L := L) hb hfree
          simp only [bcnt, ssum, lfinal]
          rw [LConf.nxt_true] at hIH ⊢
          by_cases hB : Boundary T a <;> simp only [hB, if_true, if_false] <;> omega

/-- The fresh label of a labelling was not present before, so a split really adds a token. -/
theorem fresh_not_mem (L : LConf V) : LConf.fresh L ∉ LConf.labels L := by
  classical
  intro h
  rw [mem_labels] at h
  obtain ⟨v, b, hv⟩ := h
  have hsum : ((L v).map Prod.snd).getD 0
      ≤ Finset.univ.sum (fun w : V => ((L w).map Prod.snd).getD 0) :=
    Finset.single_le_sum (f := fun w : V => ((L w).map Prod.snd).getD 0)
      (fun w _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [hv] at hsum
  simp only [Option.map_some, Option.getD_some] at hsum
  have hdef : LConf.fresh L
      = 1 + Finset.univ.sum (fun w : V => ((L w).map Prod.snd).getD 0) := rfl
  omega

/-- A legal move does not change the label set. -/
theorem labels_nxt_false {T : Task V} {L : LConf V} {a : Action V}
    (h : StepOk T L a false) :
    (LConf.labels (nxt L a false)).card = (LConf.labels L).card := by
  obtain ⟨ha, hpre, hmove, hsplit⟩ := h
  obtain ⟨b, t, hb⟩ := has_some_of_holds hpre
  rw [LConf.nxt_false]
  rcases hmove rfl with h' | h'
  · rw [labels_nxtMove hb (Or.inl h')]
  · rw [labels_nxtMove hb (Or.inr (LConf.val_eq_none.1 h'))]

/-- A legal split adds exactly one label, the fresh one. -/
theorem labels_nxt_true {T : Task V} {L : LConf V} {a : Action V}
    (h : StepOk T L a true) :
    (LConf.labels (nxt L a true)).card = (LConf.labels L).card + 1 := by
  obtain ⟨ha, hpre, hmove, hsplit⟩ := h
  obtain ⟨b, t, hb⟩ := has_some_of_holds hpre
  rw [LConf.nxt_true, labels_nxtSplit hb (LConf.val_eq_none.1 (hsplit rfl)),
    Finset.card_insert_of_notMem (fresh_not_mem L)]

/-- Along a legal script the number of labels grows by exactly the number of splits. -/
theorem labels_lfinal (T : Task V) (L : LConf V) (s : Script V) (h : RunOk T L s) :
    (LConf.labels (lfinal L s)).card = (LConf.labels L).card + nsp s := by
  induction s generalizing L with
  | nil => simp [lfinal, nsp]
  | cons hd rest ihr =>
      obtain ⟨a, sp⟩ := hd
      obtain ⟨hstep, hrest⟩ := h
      cases sp with
      | false =>
          simp only [lfinal, nsp]
          rw [ihr (nxt L a false) hrest, labels_nxt_false (T := T) hstep]
      | true =>
          simp only [lfinal, nsp]
          rw [ihr (nxt L a true) hrest, labels_nxt_true (T := T) hstep]
          ring

theorem ssum_le (T : Task V) (s : Script V) :
    ssum T s ≤ nsp s * (2 * Fintype.card V + 1) := by
  induction s with
  | nil => simp [ssum, nsp]
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      have hK : lrank T a.eff + 1 ≤ 2 * Fintype.card V + 1 := by
        have := lrank_le T a.eff; omega
      cases sp with
      | false =>
          simp only [ssum, nsp]
          omega
      | true =>
          simp only [ssum, nsp]
          calc lrank T a.eff + 1 + ssum T rest
              ≤ (2 * Fintype.card V + 1) + nsp rest * (2 * Fintype.card V + 1) :=
                Nat.add_le_add hK ih
            _ = (1 + nsp rest) * (2 * Fintype.card V + 1) := by ring

/-- **THE BOUNDARY COUNT.**  In a legal labelled run all of whose actions are NoSelf (the tree's
normal form for shortest plans), at most `4n² + n` steps are boundary steps -- steps whose two
literals lie on different variables and in different SCCs of the literal digraph.  This is the
missing piece of the `c⋆` route of addendum 114/179; the record's sharp accounting gives
`2n² + n`, and the leading constant is irrelevant for the class theorem. -/
theorem boundary_count (T : Task V) (L : LConf V) (s : Script V)
    (hns : ∀ p ∈ s, p.1.pre.var ≠ p.1.eff.var) (h : RunOk T L s) :
    bcnt T s ≤ 4 * (Fintype.card V) ^ 2 + Fintype.card V := by
  have h1 := bcnt_le_Phi T s L hns h
  have h3 : Phi T L ≤ Fintype.card V * (2 * Fintype.card V) := Phi_le T L
  have h4 : ssum T s ≤ nsp s * (2 * Fintype.card V + 1) := ssum_le T s
  have h5 : nsp s ≤ Fintype.card V := by
    have hc := labels_lfinal T L s h
    have hb := labels_card_le (lfinal L s)
    omega
  have h4' : ssum T s ≤ Fintype.card V * (2 * Fintype.card V + 1) :=
    le_trans h4 (Nat.mul_le_mul_right _ h5)
  have h6 : bcnt T s ≤ Fintype.card V * (2 * Fintype.card V)
      + Fintype.card V * (2 * Fintype.card V + 1) := by omega
  have h7 : Fintype.card V * (2 * Fintype.card V)
      + Fintype.card V * (2 * Fintype.card V + 1)
      = 4 * (Fintype.card V) ^ 2 + Fintype.card V := by ring
  omega

/-- Every step of a legal run uses an action of the task. -/
theorem acts_of_runOk {T : Task V} {L : LConf V} {s : Script V} (h : RunOk T L s) :
    ∀ p ∈ s, p.1 ∈ T.acts := by
  induction s generalizing L with
  | nil => intro p hp; simp at hp
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      intro p hp
      obtain ⟨hstep, hrest⟩ := h
      rcases List.mem_cons.1 hp with rfl | hmem
      · exact hstep.1
      · exact ih hrest p hmem

/-- Two literals are **classmates** when one SCC of the literal digraph contains literals of both
their variables.  This is the record's `c⋆` relation before its transitive closure. -/
def SameClass (T : Task V) (u v : V) : Prop :=
  ∃ p q : Lit V, p.var = u ∧ q.var = v ∧
    Relation.ReflTransGen (LDArc T) p q ∧ Relation.ReflTransGen (LDArc T) q p

/-- A step whose two literals are not classmates is a boundary step in the sense used here, so the
bound below is an upper bound for the record's `c⋆` boundary count as well (its classes are the
transitive closure of `SameClass`, so they only ever merge). -/
theorem boundary_of_not_sameClass {T : Task V} {a : Action V}
    (h : ¬ SameClass T a.pre.var a.eff.var) : Boundary T a := by
  refine ⟨?_, ?_⟩
  · intro hv
    refine h ?_
    rw [hv]
    exact ⟨⟨a.eff.var, true⟩, ⟨a.eff.var, true⟩, rfl, rfl,
      Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · intro hrel
    exact h ⟨a.pre, a.eff, rfl, rfl, hrel.1, hrel.2⟩

/-- When no arc of the literal digraph closes a cycle, every action of a NoSelf task is a boundary
step. -/
theorem boundary_of_acyclic {T : Task V}
    (hns : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    (hac : ∀ l l', LDArc T l l' → ¬ Relation.ReflTransGen (LDArc T) l' l)
    {a : Action V} (ha : a ∈ T.acts) : Boundary T a := by
  refine ⟨hns a ha, ?_⟩
  intro hrel
  exact hac a.pre a.eff ⟨a, ha, rfl, rfl⟩ hrel.2

theorem bcnt_eq_length {T : Task V}
    (hns : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    (hac : ∀ l l', LDArc T l l' → ¬ Relation.ReflTransGen (LDArc T) l' l) :
    ∀ (s : Script V) (L : LConf V), RunOk T L s → bcnt T s = s.length := by
  intro s
  induction s with
  | nil => intro L _; simp [bcnt]
  | cons hd rest ih =>
      obtain ⟨a, sp⟩ := hd
      intro L hr
      obtain ⟨hstep, hrest⟩ := hr
      have hB : Boundary T a := boundary_of_acyclic hns hac hstep.1
      simp only [bcnt, List.length_cons]
      rw [if_pos hB, ih (nxt L a sp) hrest]
      omega

/-- **A quadratic LENGTH bound for acyclic literal digraphs.**  If no arc of the literal digraph
closes a cycle and the task is NoSelf, every legal labelled run has length at most `4n² + n`.
(Acyclic *literal* digraphs are a class incomparable with the tree's acyclic *dependency* digraph,
which `ACap` covers at `n(n−1)/2`.) -/
theorem length_le_of_acyclic_literal {T : Task V}
    (hns : ∀ a ∈ T.acts, a.pre.var ≠ a.eff.var)
    (hac : ∀ l l', LDArc T l l' → ¬ Relation.ReflTransGen (LDArc T) l' l) :
    ∀ (L : LConf V) (s : Script V), RunOk T L s →
      s.length ≤ 4 * (Fintype.card V) ^ 2 + Fintype.card V := by
  intro L s hr
  have hns' : ∀ p ∈ s, p.1.pre.var ≠ p.1.eff.var :=
    fun p hp => hns p.1 (acts_of_runOk hr p hp)
  have h1 : bcnt T s = s.length := bcnt_eq_length hns hac s L hr
  have h2 := boundary_count T L s hns' hr
  omega

/-! ### §6  Non-vacuity: a concrete boundary step -/

/-- A literal with no outgoing arc reaches only itself. -/
theorem reflTransGen_eq_of_no_arc {T : Task V} {l : Lit V}
    (h : ∀ b : Lit V, ¬ LDArc T l b) {l' : Lit V}
    (hrt : Relation.ReflTransGen (LDArc T) l l') : l' = l := by
  induction hrt with
  | refl => rfl
  | tail _ hlast ih => exact absurd (ih ▸ hlast) (h _)

/-- The two-variable task with the single action `(x₀ = 0) → (x₁ := 1)`. -/
def exTask : Task (Fin 2) := ⟨fun _ => false, ∅, {⟨⟨0, false⟩, ⟨1, true⟩⟩}⟩

/-- **Non-vacuity.**  The single action of `exTask` is a boundary step: its precondition and effect
lie on different variables and in different SCCs of the literal digraph.  So the count of
`boundary_count` is not a count of the empty set. -/
theorem exTask_boundary : Boundary exTask ⟨⟨0, false⟩, ⟨1, true⟩⟩ := by
  refine ⟨by decide, ?_⟩
  rintro ⟨-, h2⟩
  have key : ∀ b : Lit (Fin 2), ¬ LDArc exTask ⟨1, true⟩ b := by
    rintro b ⟨a, ha, hpre, heff⟩
    simp only [exTask, Finset.mem_singleton] at ha
    subst ha
    simp at hpre
  have h3 := reflTransGen_eq_of_no_arc key h2
  exact absurd h3 (by decide : ¬ ((⟨0, false⟩ : Lit (Fin 2)) = ⟨1, true⟩))

end M6Boundary
end Strips11

#print axioms Strips11.M6Boundary.boundary_count
#print axioms Strips11.M6Boundary.bcnt_le_Phi
#print axioms Strips11.M6Boundary.Phi_nxtMove
#print axioms Strips11.M6Boundary.Phi_nxtSplit
#print axioms Strips11.M6Boundary.boundary_strict
#print axioms Strips11.M6Boundary.lrank_arc_lt
#print axioms Strips11.M6Boundary.fresh_not_mem
#print axioms Strips11.M6Boundary.length_le_of_acyclic_literal
#print axioms Strips11.M6Boundary.boundary_of_not_sameClass
#print axioms Strips11.M6Boundary.exTask_boundary
#print axioms Strips11.M6Boundary.reflTransGen_eq_of_no_arc
#print axioms Strips11.M6Boundary.mem_LReach
#print axioms Strips11.M6Boundary.card_lit_le
#print axioms Strips11.M6Boundary.lrank_le
#print axioms Strips11.M6Boundary.LReach_mono
#print axioms Strips11.M6Boundary.lrank_arc_le
#print axioms Strips11.M6Boundary.lit_mk
#print axioms Strips11.M6Boundary.term_some
#print axioms Strips11.M6Boundary.term_none
#print axioms Strips11.M6Boundary.term_congr
#print axioms Strips11.M6Boundary.term_le
#print axioms Strips11.M6Boundary.Phi_univ
#print axioms Strips11.M6Boundary.Phi_le
#print axioms Strips11.M6Boundary.labels_nxt_false
#print axioms Strips11.M6Boundary.labels_nxt_true
#print axioms Strips11.M6Boundary.labels_lfinal
#print axioms Strips11.M6Boundary.ssum_le
#print axioms Strips11.M6Boundary.acts_of_runOk
#print axioms Strips11.M6Boundary.boundary_of_acyclic
#print axioms Strips11.M6Boundary.bcnt_eq_length
