import StripsOneOne.MXRepeat

/-!
# Gears at a lock (§47, HD round 16)

Hardness side, round 16 (with the relays of UB rounds 16–19).  Question: can one upper event / lap
force TWO laps of a lower token at its centre (a "gear"), and what pays for the laps of a locked
pair?

**Laps at a lock are paid from outside (formal, any instance with symmetric twins, cheapest runs).**
* **`pair_recur`**: if two tokens `w`, `z` are on the same states at `a < b` and one of them moves
  in between, a THIRD token enters, in `[a, b)`, the twin of `w`'s or `z`'s state at `a` (window
  deletion with `K = {w, z}`; the pair form of UB's `group_ret` / `eight_pair`).
* `outT` (third-party moves into twins of `z`'s states), **`lock_pay`**: if `w` owns `p'` and `z`
  owns `p = twin p'`, then `#departures(w, p') ≤ m + #outT(w, z)` (departure form of UB's
  `lock_ent_card`; group the departures by `z`'s state, consecutive ones in a group are separated by
  a third-party entry into the twin of that state — never into `twin p' = p`, which `z` owns).
* `owned_all`, `dep_le_ent1` (`#dep ≤ 1 + #ent`), and **`lock_min`**: across the lock both sides
  pay, `#departures(w, p') ≤ m + 2 + min(#outT(w, z), #outT(z, w))` (via `reent_card`).
* **`remade_out`**: the re-made choices of `z` at `p` are `≤ m + 2 + min(…)` — the non-circular
  replacement of `remade_gain` / `remade_chain` (whose `R(w, p')` term charges back along the same
  lock, UB's `charge_back`): re-made choices at a lock are paid by THIRD tokens disturbing BOTH
  partners.  Consequence for gears: per level, a locked pair laps at most as often as its
  less-disturbed partner is evicted from outside; with 2-move upper excursions the gain is `≤ 1`.

**A certified switch gear (`decide +kernel`).**  `sgI`, 4 tokens, 12 states: pair `z`
(`y1 ↔ P ↔ y2`), `w` (`P' ↔ x`), holder `v` (`X ↔ R1`, `X ↔ R2`), tooth token `u` (path
`U0 → Y1 → T1 → Y2`), locks `P ~ P'`, `x ~ X`, `y_i ~ Y_i`, `R1 ~ T1`, `R2 ~ U0`; start
`(y1, P', X, U0)`, target `(y1, P', X, Y2)`.  `sg_legal`, `sg_ref_end`, `sg_far`, `sg_len`
(every cheapest run: 15 moves), move counts `cz`/`cw`/`cv`/`cu` read off the configuration
(`sg_moves` on every corridor layer, `sg_pattern`, `sg_count`), and **`sg_forced`**: in every cheapest
run the pair makes two full traversals of its configuration path (`z`, `w`: 4 moves each; `w` laps
twice at `P'`, `z` re-makes its choice at `P`: towards `y2`, then `y1`), the holder enters `X`
exactly twice and each time pins the pair at an END (`w` on `P'`; first `y2`-end, second `y1`-end),
it leaves `X` towards `R1` while `u` blocks `R2` and towards `R2` while `u` blocks `R1`, and `u`
evicts the holder at `T1` only while the pair is pinned at the `y2`-end.  The first traversal is forced by the tooth
`Y1` plus the pending eviction of the holder at `T1`; the second by the tooth `Y2` plus the target.

**Verdict (paper, ro/sec47/paths.md HD-31/32).**  Single-event gears (upper token makes one move)
collapse by laziness (the upper token moves first, `branch_hold`); switch/holder gears survive every
exchange but, by `lock_min`, multiply laps only if the upper group evicts BOTH partners of each lower
pair twice per upper lap — so a stack needs, per level, a holder hub with its own evictors (UB-39's
hub gear); certifying a 2-level stack is the open next step.
-/

namespace MX
namespace Gear

open SlideProbe ZeroPlayer Choice Gain Repeat

variable {k m : ℕ}

section Pair

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}

/-- **Pair recurrence.**  In a cheapest run, if two tokens `w`, `z` are on the same states at `a`
and at `b` and one of them moves in between, then a THIRD token enters, during `[a, b)`, the twin of
`w`'s or of `z`'s state at `a`. -/
theorem pair_recur (hsh : IsShortest I conf o L) {w z : Fin k} {a b : ℕ} (hb : b ≤ L)
    (hw : conf b w = conf a w) (hz : conf b z = conf a z)
    {t₀ : ℕ} (h1 : a ≤ t₀) (h2 : t₀ < b) {i₀ : Fin k} {s₀ : Fin m} (hot : o t₀ = some (i₀, s₀))
    (hi₀ : i₀ = w ∨ i₀ = z) :
    ∃ t, a ≤ t ∧ t < b ∧ ∃ i s, o t = some (i, s) ∧ i ≠ w ∧ i ≠ z ∧
      (I.twin s = some (conf a w) ∨ I.twin s = some (conf a z)) := by
  classical
  obtain ⟨t, -, i, s, hot', hnot, z', hz', hzi, ha, hb', htw⟩ :=
    hsh.delFree.2 {w, z} (fun _ => a) (fun _ => b)
      (by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact ⟨hb, hw⟩
        · exact ⟨hb, hz⟩)
      t₀ (by omega) i₀ s₀ hot
      ⟨by rw [Finset.mem_insert, Finset.mem_singleton]; exact hi₀, h1, h2⟩
  have hiK : ¬ (i = w ∨ i = z) := by
    intro hm
    exact hnot ⟨by rw [Finset.mem_insert, Finset.mem_singleton]; exact hm, ha, hb'⟩
  rw [not_or] at hiK
  rw [Finset.mem_insert, Finset.mem_singleton] at hz'
  refine ⟨t, ha, hb', i, s, hot', hiK.1, hiK.2, ?_⟩
  rcases hz' with rfl | rfl
  · exact Or.inl htw
  · exact Or.inr htw

open Classical in
/-- Moves of third tokens (neither `w` nor `z`) into a state whose twin is owned by `z`. -/
noncomputable def outT (I : Inst k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (w z : Fin k) :
    Finset ℕ :=
  (Finset.range L).filter
    (fun t => ∃ i s y, o t = some (i, s) ∧ i ≠ w ∧ i ≠ z ∧ I.twin s = some y ∧ I.owner y = z)

/-- **Lock laps are paid from outside.**  Let `w` own `p'` and `z` own `p = twin p'`.  In a cheapest
run, the departures of `w` from `p'` are at most `m` plus the moves of THIRD tokens into twins of
`z`'s states.  (Group the departures by `z`'s state; within a group, consecutive departures see the
pair `{w, z}` on the same states, so `pair_recur` gives a third-token entry into the twin of `z`'s
state — the twin of `p'` is `p`, owned by `z`, so no third token enters it.) -/
theorem lock_pay (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z : Fin k} {p' p : Fin m}
    (htw : I.twin p' = some p) (hp : I.owner p = z)
    (hown : ∀ t ≤ L, I.owner (conf t z) = z) :
    (depT conf o w p' L).card ≤ m + (outT I o L w z).card := by
  classical
  have h := hsh.1
  -- the first departure in each group
  set F := (depT conf o w p' L).filter
    (fun d => ¬ ∃ d₀ < d, d₀ ∈ depT conf o w p' L ∧ conf d₀ z = conf d z) with hF
  set G := (depT conf o w p' L).filter
    (fun d => ∃ d₀ < d, d₀ ∈ depT conf o w p' L ∧ conf d₀ z = conf d z) with hG
  have hsplit : depT conf o w p' L = F ∪ G := by
    ext d
    simp only [hF, hG, Finset.mem_union, Finset.mem_filter]
    tauto
  have hFc : F.card ≤ m := by
    have : F.card ≤ (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_le_card_of_injOn (fun d => conf d z) (fun _ _ => Finset.mem_univ _) ?_
      intro a ha b hb hab
      simp only [hF, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      rcases Nat.lt_trichotomy a b with hlt | heq | hgt
      · exact absurd ⟨a, hlt, ha.1, hab⟩ hb.2
      · exact heq
      · exact absurd ⟨b, hgt, hb.1, hab.symm⟩ ha.2
    simpa using this
  have hGc : G.card ≤ (outT I o L w z).card := by
    refine card_le_of_charge
      (P := fun d t => d ∈ G ∧ ∃ d₀ < d, d₀ ∈ depT conf o w p' L ∧ conf d₀ z = conf d z ∧
        (∀ d₁, d₀ < d₁ → d₁ < d → d₁ ∈ depT conf o w p' L → conf d₁ z ≠ conf d z) ∧
        d₀ ≤ t ∧ t < d ∧ ∃ i s, o t = some (i, s) ∧ I.twin s = some (conf d z)) ?_ ?_
    · intro d hd
      have hd' := hd
      simp only [hG, Finset.mem_filter] at hd'
      obtain ⟨hdD, hex⟩ := hd'
      obtain ⟨d₀, hd₀, ⟨hd₀D, hcz⟩, hlast⟩ :=
        prev_of (P := fun t => t ∈ depT conf o w p' L ∧ conf t z = conf d z)
          (by obtain ⟨d₀, h1, h2, h3⟩ := hex; exact ⟨d₀, h1, h2, h3⟩)
      have mD := hdD
      have m0 := hd₀D
      simp only [depT, Finset.mem_filter, Finset.mem_range] at mD m0
      obtain ⟨hdL, y, hc1, ho1, -⟩ := mD
      obtain ⟨-, y₀, hc0, ho0, -⟩ := m0
      obtain ⟨t, ht1, ht2, i, s, hot, hiw, hiz, htw'⟩ :=
        pair_recur hsh (w := w) (z := z) (a := d₀) (b := d) (by omega) (by rw [hc1, hc0])
          hcz.symm le_rfl hd₀ ho0 (Or.inl rfl)
      have hos : I.owner s = i := owner_mover h (by omega) hot
      have hs2 : I.twin s = some (conf d z) := by
        rcases htw' with e | e
        · rw [hc0] at e
          have e2 : I.twin p' = some s := hI _ _ e
          rw [htw] at e2
          cases Option.some.inj e2
          exact absurd (hos.symm.trans hp) hiz
        · rw [e, hcz]
      refine ⟨t, ?_, hd, d₀, hd₀, hd₀D, hcz, fun d₁ q1 q2 q3 q4 => hlast d₁ q1 q2 ⟨q3, q4⟩,
        ht1, ht2, i, s, hot, hs2⟩
      simp only [outT, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, i, s, conf d z, hot, hiw, hiz, hs2, hown d (by omega)⟩
    · rintro d₁ d₂ t ⟨g₁, e₁, -, -, -, hl₁, a₁, b₁, i₁, s₁, ho₁, ht₁⟩
        ⟨g₂, e₂, -, -, -, hl₂, a₂, b₂, i₂, s₂, ho₂, ht₂⟩
      rw [ho₁] at ho₂
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ho₂)
      rw [ht₁] at ht₂
      have hyy := Option.some.inj ht₂
      have m₁ : d₁ ∈ depT conf o w p' L := (Finset.mem_filter.1 g₁).1
      have m₂ : d₂ ∈ depT conf o w p' L := (Finset.mem_filter.1 g₂).1
      rcases Nat.lt_trichotomy d₁ d₂ with hlt | heq | hgt
      · by_cases hc : e₂ < d₁
        · exact absurd hyy (hl₂ d₁ hc hlt m₁)
        · omega
      · exact heq
      · by_cases hc : e₁ < d₂
        · exact absurd hyy.symm (hl₁ d₂ hc hgt m₂)
        · omega
  rw [hsplit]
  exact (Finset.card_union_le _ _).trans (by omega)

/-- Owners are respected along a run that starts owned. -/
lemma owned_all (h : IsRun I conf o L) (h0 : ∀ j, I.owner (conf 0 j) = j) :
    ∀ t ≤ L, ∀ j, I.owner (conf t j) = j := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht j
    have hs := h t (by omega)
    rcases hot : o t with _ | ⟨i, s⟩
    · rw [hot] at hs; rw [hs]; exact ih (by omega) j
    · rw [hot] at hs
      rw [hs.2]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hs.1.2.1
      · rw [Function.update_of_ne hj]; exact ih (by omega) j

/-- Departures are at most one more than entries. -/
lemma dep_le_ent1 (h : IsRun I conf o L) (w : Fin k) (p : Fin m) :
    (depT conf o w p L).card ≤ 1 + (entT o L w p).card := by
  classical
  set F := (depT conf o w p L).filter (fun d => ¬ ∃ t < d, ∃ y, Gain.Dep conf o w p t y) with hF
  set G := (depT conf o w p L).filter (fun d => ∃ t < d, ∃ y, Gain.Dep conf o w p t y) with hG
  have hsplit : depT conf o w p L = F ∪ G := by
    ext d; simp only [hF, hG, Finset.mem_union, Finset.mem_filter]; tauto
  have hF1 : F.card ≤ 1 := by
    refine Finset.card_le_one.2 (fun a ha b hb => ?_)
    simp only [hF, depT, Finset.mem_filter, Finset.mem_range] at ha hb
    obtain ⟨⟨-, ya, hya⟩, hna⟩ := ha
    obtain ⟨⟨-, yb, hyb⟩, hnb⟩ := hb
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact absurd ⟨a, hlt, ya, hya⟩ hnb
    · exact heq
    · exact absurd ⟨b, hgt, yb, hyb⟩ hna
  have hGc : G.card ≤ (entT o L w p).card := by
    refine card_le_of_charge (P := fun d e => (∃ y, Gain.Dep conf o w p d y) ∧
      ∃ d₀ < d, Gain.NoDep conf o w p d₀ d ∧ (∃ y, Gain.Dep conf o w p d₀ y) ∧ d₀ < e ∧ e < d) ?_ ?_
    · intro d hd
      simp only [hG, depT, Finset.mem_filter, Finset.mem_range] at hd
      obtain ⟨⟨hdL, y, hy⟩, hex⟩ := hd
      obtain ⟨d₀, hd₀, hno, y₀, hy₀⟩ := prev_dep hex
      obtain ⟨c0, o0, n0⟩ := hy₀
      have a0 : conf (d₀ + 1) w ≠ p := by
        rw [conf_succ_mover h (by omega) o0]; exact n0
      obtain ⟨e, he1, he2, he3, -⟩ :=
        last_entry h (show d₀ + 1 ≤ d by omega) (by omega) a0 hy.1
      refine ⟨e, ?_, ⟨y, hy⟩, d₀, hd₀, hno, ⟨y₀, c0, o0, n0⟩, by omega, he2⟩
      rw [mem_entT]; exact ⟨by omega, he3⟩
    · rintro d₁ d₂ e ⟨⟨y₁, hy₁⟩, a₁, -, hno₁, -, q₁, r₁⟩ ⟨⟨y₂, hy₂⟩, a₂, -, hno₂, -, q₂, r₂⟩
      rcases Nat.lt_trichotomy d₁ d₂ with hlt | heq | hgt
      · have := dep_le_of_noDep hno₂ hy₁ hlt; omega
      · exact heq
      · have := dep_le_of_noDep hno₁ hy₂ hgt; omega
  rw [hsplit]
  exact (Finset.card_union_le _ _).trans (by omega)

/-- **The pair bound at a lock.**  Let `w` own `p'`, `z` own `p`, `twin p' = p`.  In a cheapest run
from an owned start, the departures of `w` from `p'` are bounded by `m + 2` plus the SMALLER of the
two third-party counts: entries of third tokens into twins of `z`'s states, and into twins of `w`'s
states.  A locked pair laps at its lock only as often as BOTH partners are disturbed from
outside. -/
theorem lock_min (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {w z : Fin k} {p' p : Fin m}
    (htw : I.twin p' = some p) (hp : I.owner p = z) (hp' : I.owner p' = w)
    (h0 : ∀ j, I.owner (conf 0 j) = j) :
    (depT conf o w p' L).card ≤
      m + 2 + min (outT I o L w z).card (outT I o L z w).card := by
  have h := hsh.1
  have hown := owned_all h h0
  have a1 := lock_pay (w := w) hI hsh htw hp (fun t ht => hown t ht z)
  have a2 := lock_pay (w := z) hI hsh (hI _ _ htw) hp' (fun t ht => hown t ht w)
  have a3 := dep_le_ent1 h w p'
  have a4 := entT_le_reent (o := o) (L := L) w p'
  have a5 := reent_card hI h hsh.retProp (w := w) htw
  rw [hp] at a5
  rcases le_total (outT I o L w z).card (outT I o L z w).card with hm | hm
  · rw [min_eq_left hm]; omega
  · rw [min_eq_right hm]; omega

/-- **Re-made choices are paid from outside** (non-circular form of `remade_gain`).  In a cheapest
run from an owned start, the re-made choices of `z` at `p` (twin `p'`) are at most `m + 2` plus the
smaller of the third-party entry counts into twins of the two lock partners' states. -/
theorem remade_out (hI : I.SymmTwin) (hsh : IsShortest I conf o L) {z : Fin k} {p p' : Fin m}
    (htw : I.twin p = some p') (h0 : ∀ j, I.owner (conf 0 j) = j) :
    (remT conf o z p L).card ≤ m + 2 +
      min (outT I o L (I.owner p') (I.owner p)).card (outT I o L (I.owner p) (I.owner p')).card :=
  (remade_card hI hsh htw).trans (lock_min hI hsh (hI _ _ htw) rfl rfl h0)

end Pair


/-! ### A certified switch gear -/

section Switch

set_option maxRecDepth 100000

def sgTw (s : Fin 12) : Option (Fin 12) :=
  ([some 9, some 3, some 11, some 1, some 5, some 4, some 10, some 8, some 7, some 0, some 6,
    some 2] : List _).getD s.val none

abbrev sgI : Inst 4 12 where
  owner := fun s => if s.val < 3 then 0 else if s.val < 5 then 1 else if s.val < 8 then 2 else 3
  twin := sgTw
  edge := fun a b => (a, b) ∈ ([(0, 1), (1, 0), (1, 2), (2, 1), (3, 4), (4, 3), (5, 6), (6, 5),
    (5, 7), (7, 5), (8, 9), (9, 10), (10, 11)] : List (Fin 12 × Fin 12))

instance sgCanMove_dec (c : Conf 4 12) (i : Fin 4) (s : Fin 12) :
    Decidable (sgI.CanMove c i s) := by
  unfold Inst.CanMove; infer_instance

def sgC₀ : Conf 4 12 := ![0, 3, 5, 8]
def sgC₁ : Conf 4 12 := ![0, 3, 5, 11]

def sgRef : ℕ → Fin 4 × Fin 12
  | 0 => (2, 6) | 1 => (1, 4) | 2 => (0, 1) | 3 => (3, 9) | 4 => (0, 2) | 5 => (1, 3)
  | 6 => (2, 5) | 7 => (3, 10) | 8 => (2, 7) | 9 => (1, 4) | 10 => (0, 1) | 11 => (3, 11)
  | 12 => (0, 0) | 13 => (1, 3) | _ => (2, 5)

theorem sg_legal : ∀ j < 15, sgI.CanMove (refConf sgC₀ sgRef j) (sgRef j).1 (sgRef j).2 := by
  decide

theorem sg_ref_end : refConf sgC₀ sgRef 15 = sgC₁ := by decide

theorem sg_far : sgC₁ ∉ fball sgI sgC₀ 14 := by decide +kernel


/-- `z`'s move count as a function of the configuration (on the cheapest corridor). -/
def cz (c : Conf 4 12) : ℕ :=
  if c 0 = 0 then (if c 3 = 8 then 0 else 4) else if c 0 = 2 then 2
  else (if (c 3).val ≤ 9 then 1 else 3)

/-- `w`'s move count. -/
def cw (c : Conf 4 12) : ℕ :=
  if c 1 = 3 then (if c 0 = 0 then (if c 3 = 8 then 0 else 4) else 2)
  else (if (c 3).val ≤ 9 then 1 else 3)

/-- `v`'s move count. -/
def cv (c : Conf 4 12) : ℕ :=
  if c 2 = 5 then (if c 0 = 2 then 2 else if c 3 = 8 then 0 else 4) else if c 2 = 6 then 1 else 3

/-- `u`'s move count. -/
def cu (c : Conf 4 12) : ℕ := (c 3).val - 8

/-- The move pattern of every cheapest run of `sgI`. -/
def SgP (c : Conf 4 12) (i : Fin 4) (s : Fin 12) : Prop :=
  cz (Function.update c i s) = cz c + (if i = 0 then 1 else 0) ∧
  cw (Function.update c i s) = cw c + (if i = 1 then 1 else 0) ∧
  cv (Function.update c i s) = cv c + (if i = 2 then 1 else 0) ∧
  cu (Function.update c i s) = cu c + (if i = 3 then 1 else 0) ∧
  (i = 0 → cz c = 1 → c 0 = 1 ∧ s = 2) ∧
  (i = 0 → cz c = 3 → c 0 = 1 ∧ s = 0) ∧
  (i = 0 → c 0 = 1 → cz c = 1 ∨ cz c = 3) ∧
  (i = 2 → s = 5 → (c 0 = 2 ∧ c 1 = 3 ∧ cv c = 1 ∧ (c 3 = 8 ∨ c 3 = 9)) ∨
    (c 0 = 0 ∧ c 1 = 3 ∧ cv c = 3 ∧ (c 3 = 10 ∨ c 3 = 11))) ∧
  (i = 2 → c 2 = 5 → (cv c = 0 ∧ s = 6 ∧ c 3 = 8) ∨ (cv c = 2 ∧ s = 7 ∧ c 3 = 10)) ∧
  (i = 3 → s = 10 → c 2 = 5 ∧ c 0 = 2 ∧ c 1 = 3)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- The pattern, checked on every layer of the cheapest corridor (stated unfolded). -/
theorem sg_moves' : ∀ j : Fin 15, ∀ c ∈ fball sgI sgC₀ j.val, c ∈ bball sgI sgC₁ (15 - j.val) →
    ∀ i s, sgI.CanMove c i s → Function.update c i s ∈ bball sgI sgC₁ (15 - (j.val + 1)) →
      (cz (Function.update c i s) = cz c + (if i = 0 then 1 else 0) ∧
  cw (Function.update c i s) = cw c + (if i = 1 then 1 else 0) ∧
  cv (Function.update c i s) = cv c + (if i = 2 then 1 else 0) ∧
  cu (Function.update c i s) = cu c + (if i = 3 then 1 else 0) ∧
  (i = 0 → cz c = 1 → c 0 = 1 ∧ s = 2) ∧
  (i = 0 → cz c = 3 → c 0 = 1 ∧ s = 0) ∧
  (i = 0 → c 0 = 1 → cz c = 1 ∨ cz c = 3) ∧
  (i = 2 → s = 5 → (c 0 = 2 ∧ c 1 = 3 ∧ cv c = 1 ∧ (c 3 = 8 ∨ c 3 = 9)) ∨
    (c 0 = 0 ∧ c 1 = 3 ∧ cv c = 3 ∧ (c 3 = 10 ∨ c 3 = 11))) ∧
  (i = 2 → c 2 = 5 → (cv c = 0 ∧ s = 6 ∧ c 3 = 8) ∨ (cv c = 2 ∧ s = 7 ∧ c 3 = 10)) ∧
  (i = 3 → s = 10 → c 2 = 5 ∧ c 0 = 2 ∧ c 1 = 3)) := by
  decide +kernel

theorem sg_moves : ∀ j : Fin 15, ∀ c ∈ fball sgI sgC₀ j.val, c ∈ bball sgI sgC₁ (15 - j.val) →
    ∀ i s, sgI.CanMove c i s → Function.update c i s ∈ bball sgI sgC₁ (15 - (j.val + 1)) →
      SgP c i s :=
  sg_moves'

theorem sg_symm : sgI.SymmTwin := by
  have key : ∀ a b : Fin 12, sgTw a = some b → sgTw b = some a := by decide
  exact key

/-- The moves of token `i` only. -/
def oK (o : ℕ → Option (Fin 4 × Fin 12)) (i : Fin 4) (t : ℕ) : Option (Fin 4 × Fin 12) :=
  match o t with
  | some (j, s) => if j = i then some (j, s) else none
  | none => none

lemma oK_some {o : ℕ → Option (Fin 4 × Fin 12)} {i : Fin 4} {t : ℕ} (h : oK o i t ≠ none) :
    ∃ s, o t = some (i, s) := by
  unfold oK at h
  rcases ho : o t with _ | ⟨j, s⟩
  · rw [ho] at h; exact absurd rfl h
  · rw [ho] at h
    by_cases hj : j = i
    · exact ⟨s, by rw [hj]⟩
    · simp [hj] at h

lemma oK_of {o : ℕ → Option (Fin 4 × Fin 12)} {i : Fin 4} {t : ℕ} {s : Fin 12}
    (h : o t = some (i, s)) : oK o i t ≠ none := by
  unfold oK; rw [h]; simp

lemma kcnt_lt {o' : ℕ → Option (Fin 4 × Fin 12)} {t t' : ℕ} (htt : t < t') (hm : o' t ≠ none) :
    nMoves o' t < nMoves o' t' := by
  have := nMoves_succ o' t
  simp only [hm, ite_false] at this
  have := nMoves_mono o' (show t + 1 ≤ t' by omega)
  omega

variable {conf : ℕ → Conf 4 12} {o : ℕ → Option (Fin 4 × Fin 12)} {L : ℕ}

theorem sg_len (hs : IsShortest sgI conf o L) (h0 : conf 0 = sgC₀) (hL : conf L = sgC₁) :
    nMoves o L = 15 := by
  have hle := hs.2 15 (by rw [h0, hL, ← sg_ref_end]; exact ref_reach sg_legal)
  have hgt := run_gt hs.1 (n := 14) (by rw [h0, hL]; exact sg_far)
  omega

/-- Every move of a cheapest run satisfies the pattern `SgP`. -/
theorem sg_pattern (hs : IsShortest sgI conf o L) (h0 : conf 0 = sgC₀) (hL : conf L = sgC₁)
    {t : ℕ} (htL : t < L) {i : Fin 4} {s : Fin 12} (hot : o t = some (i, s)) :
    SgP (conf t) i s := by
  have h := hs.1
  have hlen := sg_len hs h0 hL
  have hn : nMoves o (t + 1) = nMoves o t + 1 := by
    have := nMoves_succ o t
    simp only [hot, reduceCtorEq, ite_false] at this
    exact this
  have hlt : nMoves o t < 15 := by
    have := nMoves_mono o (show t + 1 ≤ L by omega)
    omega
  have p1 := run_pin h htL.le
  have p2 := (run_pin h (show t + 1 ≤ L by omega)).2
  rw [h0, hL, hlen] at p1
  rw [hL, hlen, hn] at p2
  have hst := h t htL
  rw [hot] at hst
  rw [hst.2] at p2
  exact sg_moves ⟨nMoves o t, hlt⟩ _ p1.1 p1.2 i s hst.1 p2

/-- The configuration determines every token's move count along every cheapest run. -/
theorem sg_count (hs : IsShortest sgI conf o L) (h0 : conf 0 = sgC₀) (hL : conf L = sgC₁) :
    ∀ t ≤ L, cz (conf t) = nMoves (oK o 0) t ∧ cw (conf t) = nMoves (oK o 1) t ∧
      cv (conf t) = nMoves (oK o 2) t ∧ cu (conf t) = nMoves (oK o 3) t := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [h0]
    simp only [nMoves, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    decide
  | succ t ih =>
    intro ht
    obtain ⟨ih0, ih1, ih2, ih3⟩ := ih (by omega)
    have hst := hs.1 t (by omega)
    have e0 := nMoves_succ (oK o 0) t
    have e1 := nMoves_succ (oK o 1) t
    have e2 := nMoves_succ (oK o 2) t
    have e3 := nMoves_succ (oK o 3) t
    rcases hot : o t with _ | ⟨i, s⟩
    · rw [hot] at hst
      have a : ∀ j, oK o j t = none := fun j => by unfold oK; rw [hot]
      rw [a] at e0 e1 e2 e3
      simp only [ite_true, add_zero] at e0 e1 e2 e3
      rw [hst, e0, e1, e2, e3]; exact ⟨ih0, ih1, ih2, ih3⟩
    · rw [hot] at hst
      have hP := sg_pattern hs h0 hL (by omega) hot
      rw [hst.2, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, e0, e1, e2, e3, ih0, ih1, ih2, ih3]
      have a : ∀ j, oK o j t = if i = j then some (i, s) else none := fun j => by
        unfold oK; rw [hot]
      rw [a, a, a, a]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> simp_all

/-- **A certified switch gear.**  Tokens `z` (`y1 ↔ P ↔ y2`), `w` (`P' ↔ x`), holder `v`
(`X ↔ R1`, `X ↔ R2`), tooth token `u` (path `U0 → Y1 → T1 → Y2`); locks `P ~ P'`, `x ~ X`,
`y_i ~ Y_i`, `R1 ~ T1`, `R2 ~ U0`.  In every cheapest run from `(y1, P', X, U0)` to
`(y1, P', X, Y2)` (exactly 15 moves): `z` and `w` make 4 moves each — two full traversals of the
pair's configuration path `(P', y1) – … – (P', y2) – … – (P', y1)`, so `w` laps twice at `P'` and
`z` re-makes its choice at `P` (towards `y2`, then `y1`) — `v` makes 4 moves, `u` 3; every entry of
the holder into `X` pins the pair at an END (`w` on `P'`), the first at the `y2`-end before `u`
has passed `Y1` (its eviction from `R1` by `u`'s next tooth `T1` is pending), the second at the
`y1`-end; `v` leaves `X` towards `R1` while `u` is on `U0` (which blocks `R2`) and towards `R2`
while `u` is on `T1` (which blocks `R1`); and `u` evicts at `T1` only while the pair is pinned at
the `y2`-end. -/
theorem sg_forced (hs : IsShortest sgI conf o L) (h0 : conf 0 = sgC₀) (hL : conf L = sgC₁) :
    nMoves o L = 15 ∧
    nMoves (oK o 0) L = 4 ∧ nMoves (oK o 1) L = 4 ∧ nMoves (oK o 2) L = 4 ∧
    nMoves (oK o 3) L = 3 ∧
    (∀ t < L, o t = some (2, 5) →
      (conf t 0 = 2 ∧ conf t 1 = 3 ∧ (conf t 3 = 8 ∨ conf t 3 = 9)) ∨
      (conf t 0 = 0 ∧ conf t 1 = 3 ∧ (conf t 3 = 10 ∨ conf t 3 = 11))) ∧
    (∀ t < L, ∀ s, o t = some (2, s) → conf t 2 = 5 →
      (s = 6 ∧ conf t 3 = 8) ∨ (s = 7 ∧ conf t 3 = 10)) ∧
    (∀ t < L, o t = some (3, 10) → conf t 2 = 5 ∧ conf t 0 = 2 ∧ conf t 1 = 3) ∧
    ∃ d' d, d < L ∧ Gain.Remade conf o 0 1 d' d ∧ Gain.Dep conf o 0 1 d' 2 ∧
      Gain.Dep conf o 0 1 d 0 := by
  have hlen := sg_len hs h0 hL
  have hc := sg_count hs h0 hL
  have hzL : nMoves (oK o 0) L = 4 := by rw [← (hc L le_rfl).1, hL]; decide
  have hwL : nMoves (oK o 1) L = 4 := by rw [← (hc L le_rfl).2.1, hL]; decide
  have hvL : nMoves (oK o 2) L = 4 := by rw [← (hc L le_rfl).2.2.1, hL]; decide
  have huL : nMoves (oK o 3) L = 3 := by rw [← (hc L le_rfl).2.2.2, hL]; decide
  have P : ∀ {t}, t < L → ∀ {i s}, o t = some (i, s) → SgP (conf t) i s :=
    fun {_} htL {_ _} hot => sg_pattern hs h0 hL htL hot
  refine ⟨hlen, hzL, hwL, hvL, huL, ?_, ?_, ?_, ?_⟩
  · intro t htL hot
    have q := (P htL hot).2.2.2.2.2.2.2.1 rfl rfl
    rcases q with ⟨a, b, -, c⟩ | ⟨a, b, -, c⟩
    · exact Or.inl ⟨a, b, c⟩
    · exact Or.inr ⟨a, b, c⟩
  · intro t htL s hot hv
    have q := (P htL hot).2.2.2.2.2.2.2.2.1 rfl hv
    rcases q with ⟨-, a, b⟩ | ⟨-, a, b⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩
  · intro t htL hot
    exact (P htL hot).2.2.2.2.2.2.2.2.2 rfl rfl
  · obtain ⟨d', hd'L, hn1, hm1⟩ := exists_move_time (oK o 0) (L := L) (j := 1) (by omega)
    obtain ⟨d, hdL, hn3, hm3⟩ := exists_move_time (oK o 0) (L := L) (j := 3) (by omega)
    obtain ⟨s1, ho1⟩ := oK_some hm1
    obtain ⟨s3, ho3⟩ := oK_some hm3
    have c1 := (hc d' hd'L.le).1
    have c3 := (hc d hdL.le).1
    obtain ⟨a1, b1⟩ := (P hd'L ho1).2.2.2.2.1 rfl (by rw [c1, hn1])
    obtain ⟨a3, b3⟩ := (P hdL ho3).2.2.2.2.2.1 rfl (by rw [c3, hn3])
    subst b1 b3
    have hlt : d' < d := by
      by_contra hc'
      push Not at hc'
      have := nMoves_mono (oK o 0) hc'
      omega
    have D1 : Gain.Dep conf o 0 1 d' 2 := ⟨a1, ho1, by decide⟩
    have D3 : Gain.Dep conf o 0 1 d 0 := ⟨a3, ho3, by decide⟩
    refine ⟨d', d, hdL, ⟨hlt, fun t q1 q2 y ⟨g1, g2, _⟩ => ?_, 2, 0, D1, D3, by decide⟩, D1, D3⟩
    have ct := (hc t (by omega)).1
    have l1 := kcnt_lt (o' := oK o 0) q1 hm1
    have l2 := kcnt_lt (o' := oK o 0) q2 (oK_of g2)
    rcases (P (by omega) g2).2.2.2.2.2.2.1 rfl g1 with g | g <;> omega

end Switch

end Gear
end MX
