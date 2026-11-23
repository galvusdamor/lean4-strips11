import StripsOneOne.MXConcurrent

/-!
# Lap deletion beyond functional walks (§47, UB round 14)

Round 14 of the upper-bound path.  `fun_shortest` (MXConcurrent) bounds cheapest runs whose walks
never re-make a choice, by deleting the last lap of every token with many final-state entries.  Round
13 asked to extend this lap deletion to arbitrary walks via families of windows ending at the final
states.  This file gives the general criterion, a lap deletion for a strictly larger class of walks,
and a new polynomial bound that needs no lap structure at all (snapshot anchors on partner orbits).

**Formal results** (namespace `MX.ZeroPlayer`, no `sorry`, standard axioms; any MX instance with
symmetric twins — any concurrency, locks, free states, re-made choices).
* *Partner orbits.*  `nextP` (partner of `j`: owner of the twin of its state), `OrbLe` (the partner
  orbit `z, π z, π² z, …` has length `≤ r`), `orbSet`, `orbSeq` (the states of the first `r` orbit
  members), `orbSet_closed` (an orbit is closed in the sense of `closed_no_repeat`), `orbSeq_iter`
  (the state sequence determines the orbit), **`orbSeq_ne`** (in a cheapest run the orbit state
  sequence of `z` never recurs at a later time after a move of `z`), **`orbit_moves`** (a token whose
  partner orbit has length `≤ r` at each of its moves makes `≤ m ^ r` moves) and
  **`orbit_shortest`**: *if every move is made by a token whose partner orbit has length `≤ r`, a
  cheapest run has at most `k · m ^ r` moves.*  Hence a super-polynomial cheapest run needs moves
  whose partner orbits have length `> log_m (L / k)`: long partner chains are necessary.
* *Window criteria.*  **`final_delete`** (the round-13 family: windows `[T z, L)` on the final
  states, every entry into the twin of a final state covered by the partner's window ⇒ nothing in the
  windows moves) and **`snap_delete`** (the same with anchors at an arbitrary snapshot `conf q`, i.e.
  final windows of the prefix `[0, q]`).
* *Lap deletion from two lap properties.*  `Recur` (between two entries of a state the walk enters its
  final state: every closed sub-walk passes the final state), `LastLap` (a twin of a final state
  entered twice is entered again in the last lap); `FunList.recur`, `FunList.lastLap` (functional
  walks have both), `rec_ent_le_final`, **`lap_threshold`**, **`lap_shortest`**: *a cheapest run in
  which every walk is recurrent and has the last-lap property has at most `m·(2k + 3)` moves* — laps
  may be different simple paths (re-made choices allowed); `rec_final_le` (`N z ≤ N (π z) + 2`).

**Paper (ro/sec47/paths.md, UB-28, UB-29).**  Lockstep algebra on final-partner cycles and the
*winding* `κ`: a family of final-anchored `d`-lap windows on a skip-free stretch exists iff `κ = 0`;
an explicit two-token pattern with `κ = −1` has unboundedly many final entries and no deletable
final-anchored family (it satisfies `Recur`, not `LastLap`), so the round-13 target cannot follow
from lock alternation and lap structure alone; anchors must be snapshots (`snap_delete`), which is
what `orbit_shortest` exploits.
-/

namespace MX
namespace ZeroPlayer

open SlideProbe

variable {k m : ℕ}

/-! ### Partner orbits

The *partner* of a token `j` in a configuration `c` is the owner of the twin of `j`'s state (or `j`
itself if that state has no twin).  The partner orbit of `z` is `z, π z, π² z, …`.  It is determined
by the states of its members, and it is closed in the sense of `closed_no_repeat`. -/

section Orbit

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- The partner of `j` in configuration `c`: the owner of the twin of its state. -/
def nextP (I : Inst k m) (c : Conf k m) (j : Fin k) : Fin k :=
  match I.twin (c j) with
  | some x => I.owner x
  | none => j

/-- The partner orbit of `z` in `c` has length at most `r`: its `r`-th member is an earlier one. -/
def OrbLe (I : Inst k m) (c : Conf k m) (z : Fin k) (r : ℕ) : Prop :=
  ∃ i, i < r ∧ (nextP I c)^[r] z = (nextP I c)^[i] z

/-- The first `r` members of the partner orbit. -/
def orbSet (I : Inst k m) (c : Conf k m) (z : Fin k) (r : ℕ) : Finset (Fin k) :=
  (Finset.range r).image (fun i => (nextP I c)^[i] z)

/-- The states of the first `r` members of the partner orbit. -/
def orbSeq (I : Inst k m) (c : Conf k m) (z : Fin k) (r : ℕ) : Fin r → Fin m :=
  fun i => c ((nextP I c)^[i.val] z)

lemma nextP_of_twin {c : Conf k m} {j : Fin k} {x : Fin m} (h : I.twin (c j) = some x) :
    nextP I c j = I.owner x := by
  unfold nextP; rw [h]

lemma nextP_congr {c c' : Conf k m} {j : Fin k} (h : c j = c' j) : nextP I c j = nextP I c' j := by
  unfold nextP; rw [h]

/-- A closed orbit is closed under twins: the owner of a state twinned with a member's state is a
member. -/
lemma orbSet_closed (hI : I.SymmTwin) {c : Conf k m} {z : Fin k} {r : ℕ} (hr : OrbLe I c z r) :
    ∀ j ∈ orbSet I c z r, ∀ s, I.twin s = some (c j) → I.owner s ∈ orbSet I c z r := by
  intro j hj s hs
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
  rw [Finset.mem_range] at hi
  have hn : nextP I c ((nextP I c)^[i] z) = I.owner s := nextP_of_twin (hI _ _ hs)
  rw [← hn, ← Function.iterate_succ_apply' (nextP I c) i z]
  by_cases hlt : i + 1 < r
  · exact Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 hlt, rfl⟩
  · obtain ⟨i', hi', he⟩ := hr
    obtain rfl : r = i + 1 := by omega
    rw [he]
    exact Finset.mem_image.2 ⟨i', Finset.mem_range.2 hi', rfl⟩

/-- Equal state sequences give equal orbits. -/
lemma orbSeq_iter {c c' : Conf k m} {z : Fin k} {r : ℕ}
    (he : orbSeq I c z r = orbSeq I c' z r) :
    ∀ i, i ≤ r → (nextP I c)^[i] z = (nextP I c')^[i] z := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : c ((nextP I c)^[i] z) = c' ((nextP I c')^[i] z) :=
      congrFun he ⟨i, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
    rw [h1] at h2
    exact nextP_congr h2

/-- The move times of `z`. -/
noncomputable def movT (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (z : Fin k) : Finset ℕ :=
  open Classical in (Finset.range L).filter (fun t => ∃ s, o t = some (z, s))

lemma mem_movT {z : Fin k} {t : ℕ} : t ∈ movT o L z ↔ t < L ∧ ∃ s, o t = some (z, s) := by
  classical
  unfold movT; simp

/-- **Partner orbits never recur at move times.**  In a cheapest run of an instance with symmetric
twins, if `z` moves at `p < q` and its partner orbit has length `≤ r` at `p`, then the states of the
first `r` orbit members differ at `p` and `q` (else park the whole orbit on `[p, q]`:
`closed_no_repeat`). -/
theorem orbSeq_ne (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k} {r : ℕ}
    {p q : ℕ} (hpq : p < q) (hqL : q ≤ L) {s : Fin m} (hop : o p = some (z, s))
    (hr : OrbLe I (conf p) z r) : orbSeq I (conf p) z r ≠ orbSeq I (conf q) z r := by
  intro he
  have hr0 : 0 < r := by obtain ⟨i, hi, -⟩ := hr; omega
  have hit := orbSeq_iter he
  refine closed_no_repeat hsh (orbSet I (conf p) z r) hqL ?_ (orbSet_closed hI hr)
    le_rfl hpq hop (Finset.mem_image.2 ⟨0, Finset.mem_range.2 hr0, rfl⟩)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
  rw [Finset.mem_range] at hi
  have h2 : conf p ((nextP I (conf p))^[i] z) = conf q ((nextP I (conf q))^[i] z) :=
    congrFun he ⟨i, hi⟩
  rw [h2, hit i hi.le]

/-- **Short partner orbits bound the moves of a token.**  In a cheapest run (any MX instance with
symmetric twins; any concurrency, any re-made choices), a token whose partner orbit has length
`≤ r` at each of its move times makes at most `m ^ r` moves. -/
theorem orbit_moves (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (z : Fin k) (r : ℕ)
    (hr : ∀ t, t < L → (∃ s, o t = some (z, s)) → OrbLe I (conf t) z r) :
    (movT o L z).card ≤ m ^ r := by
  classical
  have hinj : Set.InjOn (fun t => orbSeq I (conf t) z r) (movT o L z) := by
    intro p hp q hq he
    rw [Finset.mem_coe, mem_movT] at hp hq
    obtain ⟨hpL, s, hps⟩ := hp
    obtain ⟨hqL, s', hqs⟩ := hq
    rcases Nat.lt_trichotomy p q with hlt | heq | hgt
    · exact absurd he (orbSeq_ne hI hsh hlt hqL.le hps (hr p hpL ⟨s, hps⟩))
    · exact heq
    · exact absurd he.symm (orbSeq_ne hI hsh hgt hpL.le hqs (hr q hqL ⟨s', hqs⟩))
  have := Finset.card_le_card_of_injOn (fun t => orbSeq I (conf t) z r)
    (fun t _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  simpa using this

/-- **Cheapest runs with short partner orbits are polynomial.**  If at every move the mover's
partner orbit has length `≤ r`, a cheapest run has at most `k · m ^ r` moves. -/
theorem orbit_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L) (r : ℕ)
    (hr : ∀ t z, t < L → (∃ s, o t = some (z, s)) → OrbLe I (conf t) z r) :
    nMoves o L ≤ k * m ^ r := by
  classical
  have hsub : (Finset.range L).filter (fun t => o t ≠ none) ⊆
      Finset.univ.biUnion (fun z : Fin k => movT o L z) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htL, hne⟩ := ht
    obtain ⟨⟨i, s⟩, hp⟩ := Option.ne_none_iff_exists'.1 hne
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, mem_movT.2 ⟨htL, s, hp⟩⟩
  unfold nMoves
  calc ((Finset.range L).filter (fun t => o t ≠ none)).card
      ≤ (Finset.univ.biUnion (fun z : Fin k => movT o L z)).card := Finset.card_le_card hsub
    _ ≤ ∑ z : Fin k, (movT o L z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z : Fin k, m ^ r :=
        Finset.sum_le_sum (fun z _ => orbit_moves hI hsh z r (fun t ht hm => hr t z ht hm))
    _ = k * m ^ r := by simp

end Orbit

/-! ### Final-anchored window families -/

section Final

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **The final-window criterion.**  In a cheapest run let every token `z ∈ K` sit on its final state
at `T z`.  If every entry of another token into the twin of `z`'s final state during `[T z, L)` is
made by a token of `K` inside its own window, then no token of `K` moves after its `T`. -/
theorem final_delete (hsh : IsShortest I conf o L) (K : Finset (Fin k)) (T : Fin k → ℕ)
    (hT : ∀ z ∈ K, conf (T z) z = conf L z)
    (hcov : ∀ z ∈ K, ∀ t, T z ≤ t → t < L → ∀ i s, o t = some (i, s) → i ≠ z →
      I.twin s = some (conf L z) → i ∈ K ∧ T i ≤ t) :
    ∀ z ∈ K, ∀ t, T z ≤ t → t < L → ∀ s, o t ≠ some (z, s) := by
  intro z₀ hz₀ t₀ h1 h2 s₀ ho₀
  obtain ⟨t, htL, i, s, hos, hrem, z, hzK, hzi, hTz, -, htw⟩ :=
    hsh.delFree.2 K T (fun _ => L) (fun z hz => ⟨le_rfl, (hT z hz).symm⟩)
      t₀ h2 z₀ s₀ ho₀ ⟨hz₀, h1, h2⟩
  rw [hT z hzK] at htw
  obtain ⟨hiK, hTi⟩ := hcov z hzK t hTz htL i s hos (Ne.symm hzi) htw
  exact hrem ⟨hiK, hTi, htL⟩

/-- **Snapshot-anchored windows** (the corrected target of round 13).  Final windows of the prefix
`[0, q]`: in a cheapest run let every `z ∈ K` sit at `T z ≤ q` on its state at time `q`.  If every
entry of another token into the twin of that state during `[T z, q)` is made by a token of `K` inside
its own window, then no token of `K` moves in `[T z, q)`. -/
theorem snap_delete (hsh : IsShortest I conf o L) {q : ℕ} (hq : q ≤ L) (K : Finset (Fin k))
    (T : Fin k → ℕ) (hT : ∀ z ∈ K, conf (T z) z = conf q z)
    (hcov : ∀ z ∈ K, ∀ t, T z ≤ t → t < q → ∀ i s, o t = some (i, s) → i ≠ z →
      I.twin s = some (conf q z) → i ∈ K ∧ T i ≤ t) :
    ∀ z ∈ K, ∀ t, T z ≤ t → t < q → ∀ s, o t ≠ some (z, s) := by
  intro z₀ hz₀ t₀ h1 h2 s₀ ho₀
  obtain ⟨t, htL, i, s, hos, hrem, z, hzK, hzi, hTz, htq, htw⟩ :=
    hsh.delFree.2 K T (fun _ => q) (fun z hz => ⟨hq, (hT z hz).symm⟩)
      t₀ (by omega) z₀ s₀ ho₀ ⟨hz₀, h1, h2⟩
  rw [hT z hzK] at htw
  obtain ⟨hiK, hTi⟩ := hcov z hzK t hTz htq i s hos (Ne.symm hzi) htw
  exact hrem ⟨hiK, hTi, htq⟩

end Final


/-! ### Lap deletion from two lap properties

`fun_shortest` uses functionality only through two properties of each walk, which also hold for many
walks with re-made choices: (i) **recurrence** — between two entries of a state the final state is
entered (every closed sub-walk passes through the final state: the walk is a chain of *laps*, each a
simple path through the final state), and (ii) **last lap** — a twin of a final state that the walk
enters twice is entered again in its last lap.  Laps may differ arbitrarily otherwise. -/

section Lap

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- Recurrence (lap property (i)): between two entries of a state, `w` enters `f`. -/
def Recur (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (f : Fin m) (w : Fin k) : Prop :=
  ∀ x t1 t2, t1 < t2 → t2 < L → o t1 = some (w, x) → o t2 = some (w, x) →
    ∃ t, t1 < t ∧ t ≤ t2 ∧ o t = some (w, f)

/-- Last lap (lap property (ii)): a twin `x` of a final state that `w` enters twice is entered
after every final entry of `w` that is followed by a move. -/
def LastLap (I : Inst k m) (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ)
    (w : Fin k) : Prop :=
  ∀ z x, I.twin (conf L z) = some x → ∀ t1 t2 e' e'' y'', t1 < t2 → t2 < L →
    o t1 = some (w, x) → o t2 = some (w, x) → o e' = some (w, conf L w) → e' < e'' → e'' < L →
    o e'' = some (w, y'') → ∃ t, e' < t ∧ t < L ∧ o t = some (w, x)

/-- Functional walks are recurrent. -/
lemma FunList.recur (h : IsRun I conf o L) {w : Fin k} (hf : FunList (walkOf o L w)) :
    Recur o L (conf L w) w :=
  fun _ _ _ h12 h2L ho1 ho2 => fun_between h hf h12 h2L ho1 ho2

/-- Functional walks have the last-lap property. -/
lemma FunList.lastLap (h : IsRun I conf o L) {w : Fin k} (hf : FunList (walkOf o L w)) :
    LastLap I conf o L w :=
  fun _ _ _ _ _ _ _ _ h12 h2L ho1 ho2 ho' he heL ho'' =>
    fun_lap h hf h12 h2L ho1 ho2 ho' he heL ho''

/-- Entries of a state by a recurrent walk: at most one more than the final-state entries. -/
lemma rec_ent_le_final (hR : ∀ z, Recur o L (conf L z) z) (z : Fin k) (y : Fin m) :
    (entT o L z y).card ≤ (entT o L z (conf L z)).card + 1 := by
  refine card_between _ _ (fun a ha a' ha' haa => ?_)
  rw [mem_entT] at ha ha'
  obtain ⟨t, h1, h2, h3⟩ := hR z y a a' haa ha'.1 ha.2 ha'.2
  exact ⟨t, mem_entT.2 ⟨by omega, h3⟩, h1, h2⟩

/-- **The threshold step from the two lap properties** (as `fun_threshold`). -/
theorem lap_threshold (hI : I.SymmTwin) (hsh : IsShortest I conf o L)
    (hR : ∀ z, Recur o L (conf L z) z) (hLL : ∀ z, LastLap I conf o L z) {j : ℕ} (hj : 3 ≤ j)
    (hex : ∃ z, j ≤ (entT o L z (conf L z)).card) :
    ∃ z, j ≤ (entT o L z (conf L z)).card ∧ (entT o L z (conf L z)).card ≤ j + 1 := by
  classical
  have h := hsh.1
  have hret := hsh.retProp
  set N : Fin k → ℕ := fun z => (entT o L z (conf L z)).card with hN
  by_contra hall
  push Not at hall
  set C := Finset.univ.filter (fun z => j ≤ N z) with hC
  have hmemC : ∀ z, z ∈ C ↔ j ≤ N z := fun z => by simp [hC]
  -- the last two entries of the final state
  have hlast2 : ∀ z, z ∈ C → ∃ e1 e2, e1 < e2 ∧ e2 < L ∧ o e1 = some (z, conf L z) ∧
      o e2 = some (z, conf L z) ∧ (∀ t, e1 < t → t < L → t ≠ e2 → o t ≠ some (z, conf L z)) := by
    intro z hz
    have hcard : 2 ≤ (entT o L z (conf L z)).card := by
      have := (hmemC z).1 hz; simp only [hN] at this; omega
    set E := entT o L z (conf L z)
    have hne : E.Nonempty := Finset.card_pos.1 (by omega)
    set e2 := E.max' hne
    have he2 : e2 ∈ E := E.max'_mem hne
    have hne' : (E.erase e2).Nonempty := by
      apply Finset.card_pos.1; rw [Finset.card_erase_of_mem he2]; omega
    set e1 := (E.erase e2).max' hne'
    have he1 : e1 ∈ E.erase e2 := (E.erase e2).max'_mem hne'
    have he1E := Finset.mem_of_mem_erase he1
    have h12 : e1 < e2 := lt_of_le_of_ne (E.le_max' e1 he1E) (Finset.ne_of_mem_erase he1)
    rw [mem_entT] at he2 he1E
    refine ⟨e1, e2, h12, he2.1, he1E.2, he2.2, fun t h1 h2 h3 hot => ?_⟩
    have htE : t ∈ E.erase e2 := Finset.mem_erase.2 ⟨h3, mem_entT.2 ⟨h2, hot⟩⟩
    have := (E.erase e2).le_max' t htE
    omega
  choose! e1 e2 he using hlast2
  -- after its last entry a token stays on its final state
  have hstay : ∀ z, z ∈ C → ∀ t, e2 z < t → t ≤ L → conf t z = conf L z := by
    intro z hz t h1 h2
    obtain ⟨-, hL2, -, ho2, hno⟩ := he z hz
    by_contra hc
    obtain ⟨t₁, b1, b2, b3⟩ := exists_entry h (z := z) (x := conf L z) h2 le_rfl hc rfl
    exact hno t₁ (by have := (he z hz).1; omega) b2 (by omega) b3
  obtain ⟨z₀, hz₀⟩ := hex
  have hz₀C : z₀ ∈ C := (hmemC z₀).2 hz₀
  obtain ⟨-, hL0, -, ho0, -⟩ := he z₀ hz₀C
  obtain ⟨t, htL, i, s, hos, hrem, z, hzK, hzi, hTz, -, htw⟩ :=
    hsh.delFree.2 C (fun z => e1 z + 1) (fun _ => L)
      (fun z hz => ⟨le_rfl, by
        obtain ⟨h12, hL2, ho1, -, -⟩ := he z hz
        rw [conf_succ_mover h (by omega) ho1]⟩)
      (e2 z₀) hL0 z₀ (conf L z₀) ho0 ⟨hz₀C, by have := (he z₀ hz₀C).1; omega, hL0⟩
  obtain ⟨h12, hL2, ho1, ho2, hno⟩ := he z hzK
  rw [conf_succ_mover h (by omega) ho1] at htw
  -- the blocking move is the far end entering the twin `s` of `z`'s final state
  have hsf : I.twin (conf L z) = some s := hI _ _ htw
  have hown_s : I.owner s = i := owner_mover h htL hos
  have hzoff : conf t z ≠ conf L z := by
    have hcan := h t htL
    rw [hos] at hcan
    intro e
    exact hcan.1.2.2 z hzi (by rw [htw, e])
  have hte2 : t < e2 z := by
    rcases Nat.lt_or_ge (e2 z) t with hlt | hge
    · exact absurd (hstay z hzK t hlt htL.le) hzoff
    · rcases Nat.eq_or_lt_of_le hge with e | hlt
      · exfalso; rw [e, ho2] at hos; exact hzi (Prod.mk.inj (Option.some.inj hos)).1
      · exact hlt
  -- `t` is the last entry of `i` into `s`
  have hlastI : ∀ t', t < t' → t' < L → o t' ≠ some (i, s) := by
    intro t' h1 h2 ho'
    obtain ⟨t'', d1, d2, i', s', hos', hi', hts'⟩ :=
      hret i (t + 1) (t' + 1) (by omega)
        (by rw [conf_succ_mover h htL hos, conf_succ_mover h h2 ho']) t' (by omega) (by omega) s ho'
    rw [conf_succ_mover h htL hos] at hts'
    have hs' : s' = conf L z := by
      have := hI _ _ hts'
      rw [htw] at this
      exact (Option.some.inj this).symm
    have hi'z : i' = z := by rw [← owner_mover h (by omega) hos', hs', owner_mover h hL2 ho2]
    rw [hi'z, hs'] at hos'
    have ht''e : t'' = e2 z := by
      by_contra hc
      exact hno t'' (by omega) (by omega) hc hos'
    have ht'e : e2 z < t' := by
      rcases Nat.lt_or_ge (e2 z) t' with hlt | hge
      · exact hlt
      · exfalso
        have : t' = e2 z := by omega
        rw [this, ho2] at ho'
        exact hzi (Prod.mk.inj (Option.some.inj ho')).1
    have hcan := h t' h2
    rw [ho'] at hcan
    exact hcan.1.2.2 z hzi (by rw [hstay z hzK t' ht'e h2.le]; exact htw)
  -- counts: the far end is in `C` and enters `s` at least twice
  have hc1 := final_le_twin hI h hret hsf
  rw [hown_s] at hc1
  have hc2 := rec_ent_le_final hR i s
  have hNz : j + 1 < N z := hall z ((hmemC z).1 hzK)
  simp only [hN] at hNz
  have hiC : i ∈ C := (hmemC i).2 (by simp only [hN]; omega)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (entT o L i s).card by omega)
  rw [mem_entT] at ha hb
  obtain ⟨h12i, hL2i, ho1i, ho2i, -⟩ := he i hiC
  have key : ∀ t1 t2, t1 < t2 → t1 < L ∧ o t1 = some (i, s) → t2 < L ∧ o t2 = some (i, s) →
      False := by
    intro t1 t2 h12 h1 h2
    obtain ⟨t', ht'1, ht'2, ho'⟩ := hLL i z s hsf t1 t2 _ _ _ h12 h2.1 h1.2 h2.2 ho1i h12i hL2i ho2i
    have ht't : t' ≤ t := by
      by_contra hc; push Not at hc
      exact hlastI t' hc ht'2 ho'
    exact hrem ⟨hiC, by omega, htL⟩
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b hlt ha hb
  · exact key b a hlt hb ha

/-- **Cheapest runs with functional walks are linear.**  In a cheapest run of any MX instance with
symmetric twins, if every token's walk is functional (whenever a token leaves a state it entered
earlier, it always moves to the same next state — no re-made choices), then the run has at most
`m·(2k + 3)` moves.  Concurrency is unrestricted. -/
theorem lap_shortest (hI : I.SymmTwin) (hsh : IsShortest I conf o L)
    (hR : ∀ z, Recur o L (conf L z) z) (hLL : ∀ z, LastLap I conf o L z) : nMoves o L ≤ m * (2 * k + 3) := by
  classical
  have h := hsh.1
  set N : Fin k → ℕ := fun z => (entT o L z (conf L z)).card with hN
  have hNb : ∀ z, N z ≤ 2 * k + 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨z₀, hz₀⟩ := hc
    have hthr : ∀ i, i < k + 1 → ∃ z, 3 + 2 * i ≤ N z ∧ N z ≤ 3 + 2 * i + 1 := fun i hi =>
      lap_threshold hI hsh hR hLL (j := 3 + 2 * i) (by omega) ⟨z₀, by simp only [hN] at hz₀; omega⟩
    have : Nonempty (Fin k) := ⟨z₀⟩
    choose! g hg using hthr
    have hinj : Set.InjOn g (Finset.range (k + 1)) := by
      intro a ha b hb e
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have h1 := hg a ha
      have h2 := hg b hb
      rw [e] at h1
      omega
    have := Finset.card_le_card_of_injOn g (fun a _ => Finset.mem_univ (g a)) hinj
    simp at this
  have hst : ∀ s : Fin m, (entT o L (I.owner s) s).card ≤ 2 * k + 3 := by
    intro s
    have := rec_ent_le_final hR (I.owner s) s
    have := hNb (I.owner s)
    simp only [hN] at this
    omega
  have hsub : (Finset.range L).filter (fun t => o t ≠ none) ⊆
      Finset.univ.biUnion (fun s : Fin m => entT o L (I.owner s) s) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htL, hne⟩ := ht
    obtain ⟨⟨i, s⟩, hp⟩ := Option.ne_none_iff_exists'.1 hne
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_univ _, mem_entT.2 ⟨htL, ?_⟩⟩
    rw [hp, owner_mover h htL hp]
  unfold nMoves
  calc ((Finset.range L).filter (fun t => o t ≠ none)).card
      ≤ (Finset.univ.biUnion (fun s : Fin m => entT o L (I.owner s) s)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s : Fin m, (entT o L (I.owner s) s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s : Fin m, (2 * k + 3) := Finset.sum_le_sum (fun s _ => hst s)
    _ = m * (2 * k + 3) := by simp


/-- **Recurrent partners keep up.**  If the final partner `w` of `z` (owner of the twin of `z`'s final
state) has a recurrent walk, `z` enters its final state at most twice more often than `w`. -/
theorem rec_final_le (hI : I.SymmTwin) (hsh : IsShortest I conf o L)
    (hR : ∀ z, Recur o L (conf L z) z) {z : Fin k} {x : Fin m}
    (htw : I.twin (conf L z) = some x) :
    (entT o L z (conf L z)).card ≤ (entT o L (I.owner x) (conf L (I.owner x))).card + 2 := by
  have h1 := final_le_twin hI hsh.1 hsh.retProp htw
  have h2 := rec_ent_le_final hR (I.owner x) x
  omega

end Lap

end ZeroPlayer
end MX
