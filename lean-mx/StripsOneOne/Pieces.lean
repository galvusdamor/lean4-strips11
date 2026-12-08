import StripsOneOne.Functional
import Mathlib.Tactic.Linarith

/-!
# Pieces with a fixed exit function

If every step in `[a, b)` of a shortest solution is a move `l → F l` for a fixed partial exit
function `F` whose arcs are actions without self-flips, then
`b - a ≤ Φ a + (Φ a + 1) * (2n)²`, where `Φ k = Σ_{x ∈ C k} tailPot F x ≤ n · 2n`.
Tail moves (from non-cycle literals) lower `Φ`; stretches of cycle moves are bounded by
`segment_bound`.
-/

namespace STRIPS.OneOne

variable {n : ℕ}

/-- A consistent configuration has at most `n` tokens. -/
lemma card_le_of_consistent {C : Finset (Lit n)} (hC : Consistent C) : C.card ≤ n := by
  classical
  have : C.card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card_of_injOn (fun l => l.var) (fun _ _ => Finset.mem_univ _)
      (fun x hx y hy hxy => hC x hx y hy hxy)
  simpa using this

open Classical in
/-- The cycle actions of an exit function. -/
noncomputable def cycActs (F : Lit n → Option (Lit n)) : Finset (Act n) :=
  ((Finset.univ : Finset (Lit n × Lit n)).filter (fun p => OnCycle F p.1 ∧ F p.1 = some p.2)).image
    (fun p => (⟨p.1, p.2⟩ : Act n))

lemma mem_cycActs {F : Lit n → Option (Lit n)} {a : Act n} :
    a ∈ cycActs F ↔ OnCycle F a.pre ∧ F a.pre = some a.eff := by
  classical
  simp only [cycActs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨l, m⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  · intro h; exact ⟨(a.pre, a.eff), h, rfl⟩

lemma cyclic_cycActs {F : Lit n → Option (Lit n)}
    (hflip : ∀ l m, F l = some m → l.var ≠ m.var) : Cyclic (cycActs F) where
  pre_inj := by
    intro a ha b hb h
    rw [mem_cycActs] at ha hb
    rw [h] at ha
    have : a.eff = b.eff := Option.some_injective _ (ha.2.symm.trans hb.2)
    cases a; cases b; simp_all
  eff_inj := by
    intro a ha b hb h
    rw [mem_cycActs] at ha hb
    have := OnCycle.inj ha.1 hb.1 ha.2 (h ▸ hb.2)
    cases a; cases b; simp_all
  eff_pre := by
    intro a ha
    rw [mem_cycActs] at ha
    obtain ⟨m, hm, hmc⟩ := OnCycle.exit ha.1
    rw [ha.2] at hm; cases hm
    obtain ⟨m₂, hm₂, _⟩ := OnCycle.exit hmc
    exact ⟨⟨a.eff, m₂⟩, mem_cycActs.2 ⟨hmc, hm₂⟩, rfl⟩
  noflip := by
    intro a ha
    rw [mem_cycActs] at ha
    exact hflip _ _ ha.2

lemma card_cycActs (F : Lit n → Option (Lit n)) : (cycActs F).card ≤ 2 * n := by
  classical
  have : (cycActs F).card ≤ (Finset.univ : Finset (Lit n)).card :=
    Finset.card_le_card_of_injOn (fun a => a.pre) (fun _ _ => Finset.mem_univ _) (by
      intro a ha b hb h
      simp only [Finset.mem_coe, mem_cycActs] at ha hb
      have h' : a.pre = b.pre := h
      rw [h'] at ha
      have : a.eff = b.eff := Option.some_injective _ (ha.2.symm.trans hb.2)
      cases a; cases b; simp_all)
  simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using this

/-- **Piece bound.** -/
theorem piece_bound {T : Task n} {P₀ : Finset (Lit n)} {ss : List (Step n)} (h : IsShortest T P₀ ss)
    {F : Lit n → Option (Lit n)} (hflip : ∀ l m, F l = some m → l.var ≠ m.var) :
    ∀ (Φ₀ a b : ℕ), a ≤ b → b ≤ ss.length →
      (∀ k (hk : k < ss.length), a ≤ k → k < b →
        ss[k].split = false ∧ F ss[k].act.pre = some ss[k].act.eff) →
      ∑ x ∈ conf P₀ ss a, tailPot F x ≤ Φ₀ →
      b - a ≤ Φ₀ + (Φ₀ + 1) * ((2 * n) * (2 * n)) := by
  classical
  have hrun := h.1.2
  have hcons := consistent_conf hrun (consistent_of_subset_lits h.1.1)
  set K := (2 * n) * (2 * n) with hK
  intro Φ₀
  induction Φ₀ using Nat.strong_induction_on with
  | _ Φ₀ ih =>
  intro a b hab hb hpiece hΦ
  by_cases htail : ∃ t, a ≤ t ∧ t < b ∧ ∃ ht : t < ss.length, ¬ OnCycle F ss[t].act.pre
  · -- the first tail move
    set t := Nat.find htail with htdef
    obtain ⟨hat, htb, htL, htc⟩ := Nat.find_spec htail
    have hbefore : ∀ k (hk : k < ss.length), a ≤ k → k < t → OnCycle F ss[k].act.pre := by
      intro k hk h1 h2
      by_contra hc
      exact Nat.find_min htail h2 ⟨h1, by omega, hk, hc⟩
    -- the cycle stretch [a, t)
    have hseg : t - a ≤ K := by
      have := segment_bound h (cyclic_cycActs hflip) hat (by omega) (fun k hk h1 h2 =>
        ⟨(hpiece k hk h1 (by omega)).1, mem_cycActs.2 ⟨hbefore k hk h1 h2, (hpiece k hk h1 (by omega)).2⟩⟩)
      have hc := card_cycActs F
      calc t - a ≤ (cycActs F).card * (cycActs F).card := this
        _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hc hc
    -- the potential is constant on [a, t] and drops at the tail move
    have hconst : ∀ k, a ≤ k → k ≤ t →
        ∑ x ∈ conf P₀ ss k, tailPot F x = ∑ x ∈ conf P₀ ss a, tailPot F x := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [← ih (by omega)]
        have hkL : k < ss.length := by omega
        have hval := (valid_conf hrun k hkL).2
        obtain ⟨hsp, hF⟩ := hpiece k hkL hk (by omega)
        have hcyc := hbefore k hkL hk (by omega)
        obtain ⟨m, hm, hmc⟩ := OnCycle.exit hcyc
        rw [hF] at hm; cases hm
        rw [conf_succ P₀ ss k hkL, Step.next, Step.base, if_neg (by simp [hsp]),
          Finset.sum_insert (by have := Step.eff_notMem_base hval; simpa [Step.base, hsp] using this),
          tailPot_cycle hmc, zero_add]
        rw [← Finset.add_sum_erase _ _ hval.1, tailPot_cycle hcyc, zero_add]
    have hdrop : ∑ x ∈ conf P₀ ss (t + 1), tailPot F x < ∑ x ∈ conf P₀ ss a, tailPot F x := by
      rw [← hconst t hat le_rfl]
      have hval := (valid_conf hrun t htL).2
      obtain ⟨hsp, hF⟩ := hpiece t htL hat htb
      rw [conf_succ P₀ ss t htL, Step.next, Step.base, if_neg (by simp [hsp]),
        Finset.sum_insert (by have := Step.eff_notMem_base hval; simpa [Step.base, hsp] using this)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ hval.1]
      have := tailPot_lt hF htc
      omega
    have hrest := ih (∑ x ∈ conf P₀ ss (t + 1), tailPot F x) (by omega) (t + 1) b (by omega) hb
      (fun k hk h1 h2 => hpiece k hk (by omega) h2) le_rfl
    set Φ₁ := ∑ x ∈ conf P₀ ss (t + 1), tailPot F x
    have hΦ₁ : Φ₁ + 1 ≤ Φ₀ := by omega
    calc b - a = (t - a) + 1 + (b - (t + 1)) := by omega
      _ ≤ K + 1 + (Φ₁ + (Φ₁ + 1) * K) := by omega
      _ ≤ Φ₀ + (Φ₀ + 1) * K := by nlinarith
  · -- no tail move: one cycle stretch
    have hall : ∀ k (hk : k < ss.length), a ≤ k → k < b → OnCycle F ss[k].act.pre := by
      intro k hk h1 h2
      by_contra hc
      exact htail ⟨k, h1, h2, hk, hc⟩
    have := segment_bound h (cyclic_cycActs hflip) hab hb (fun k hk h1 h2 =>
      ⟨(hpiece k hk h1 h2).1, mem_cycActs.2 ⟨hall k hk h1 h2, (hpiece k hk h1 h2).2⟩⟩)
    have hc := card_cycActs F
    calc b - a ≤ (cycActs F).card * (cycActs F).card := this
      _ ≤ K := Nat.mul_le_mul hc hc
      _ ≤ Φ₀ + (Φ₀ + 1) * K := by nlinarith

end STRIPS.OneOne
