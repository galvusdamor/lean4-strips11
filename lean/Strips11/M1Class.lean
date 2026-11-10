/-
  Classification of the engine's actions (needed for the provenance/skeleton half).
-/
import Mathlib
import Strips11.EngineFamily

set_option maxRecDepth 100000

namespace Strips11
namespace M1Class

open M10Engine

variable {L : ℕ} (hL : 0 < L)

/-- A hub action writes no track cell. -/
theorem hAct_eff {p : HA} : (hAct (L := L) p).eff.var = Sum.inl p.ei := rfl

theorem hAct_pre {p : HA} : (hAct (L := L) p).pre.var = Sum.inl p.pi := rfl

/-- `emitP` writes track cell 0 with value `true`, and its precondition is `hub 0 = true`. -/
theorem emitP_eff : (emitP hL).eff = tb (L := L) ⟨0, hL⟩ true := rfl

theorem emitP_pre : (emitP hL).pre = hb (L := L) 0 true := rfl

theorem emitM_eff : (emitM hL).eff = tb (L := L) ⟨0, hL⟩ false := rfl

theorem emitM_pre : (emitM hL).pre = hb (L := L) 3 false := rfl

/-- Any action of the engine writes either a hub cell, or track cell 0 (emitters), or is a shift
`i → i+1` copying the value. -/
theorem classify {a : Action (V L)} (ha : a ∈ (engTask L hL).acts) :
    (∃ p ∈ hubList, a = hAct p) ∨ a = emitP hL ∨ a = emitM hL ∨
      (∃ (i : Fin L) (b : Bool) (h : i.val + 1 < L), a = tAct i b ⟨i.val + 1, h⟩ b) := by
  simp only [engTask, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with (⟨p, hp, rfl⟩ | rfl | rfl) | ht
  · exact Or.inl ⟨p, hp, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · simp only [trackActs, List.mem_flatMap, List.mem_finRange, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    obtain ⟨k, -, ht | ht⟩ := ht
    · have hkL : k.val < L := by have := k.isLt; omega
      have hk1 : k.val + 1 < L := by have := k.isLt; omega
      refine Or.inr (Or.inr (Or.inr ⟨⟨k.val, hkL⟩, false, hk1, ?_⟩))
      rw [ht]
    · have hkL : k.val < L := by have := k.isLt; omega
      have hk1 : k.val + 1 < L := by have := k.isLt; omega
      refine Or.inr (Or.inr (Or.inr ⟨⟨k.val, hkL⟩, true, hk1, ?_⟩))
      rw [ht]

/-- An action writing a track cell `> 0` is a shift from the previous cell, copying the value. -/
theorem shift_spec {a : Action (V L)} (ha : a ∈ (engTask L hL).acts)
    {j : Fin L} (hev : a.eff.var = Sum.inr j) (hj : (j : ℕ) ≠ 0) :
    ∃ (i : Fin L) (b : Bool), a.pre.var = Sum.inr i ∧ a.pre.val = b ∧ a.eff.val = b ∧
      (i : ℕ) + 1 = (j : ℕ) := by
  rcases classify hL ha with ⟨p, -, rfl⟩ | rfl | rfl | ⟨i, b, h, rfl⟩
  · exact absurd hev (by simp [hAct, hb])
  · have hv := hev
    simp only [emitP, htAct, tb, Lit.mk, Sum.inr.injEq] at hv
    rw [← hv] at hj
    simp at hj
  · have hv := hev
    simp only [emitM, htAct, tb, Lit.mk, Sum.inr.injEq] at hv
    rw [← hv] at hj
    simp at hj
  · have hv := hev
    simp only [tAct, tb, Sum.inr.injEq] at hv
    exact ⟨i, b, rfl, rfl, rfl, by rw [← hv]⟩

/-- An action writing track cell 0 is an emitter. -/
theorem emit_spec {a : Action (V L)} (ha : a ∈ (engTask L hL).acts)
    {j : Fin L} (hev : a.eff.var = Sum.inr j) (hj : (j : ℕ) = 0) :
    (a = emitP hL ∧ a.eff.val = true ∧ a.pre = hb (L := L) 0 true) ∨
      (a = emitM hL ∧ a.eff.val = false ∧ a.pre = hb (L := L) 3 false) := by
  rcases classify hL ha with ⟨p, -, rfl⟩ | rfl | rfl | ⟨i, b, h, rfl⟩
  · exact absurd hev (by simp [hAct, hb])
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exfalso
    have hv := hev
    simp only [tAct, tb, Sum.inr.injEq] at hv
    rw [← hv] at hj
    simp only [Fin.val_mk] at hj
    omega

/-- A hub action leaves every track cell unchanged. -/
theorem hAct_track {p : HA} (s : State (V L)) (j : Fin L) :
    step s (hAct (L := L) p) (Sum.inr j) = s (Sum.inr j) := by
  simp [step, hAct, hb, State.set]

/-- An emitter writes only track cell 0. -/
theorem emitP_track (s : State (V L)) (j : Fin L) :
    step s (emitP hL) (Sum.inr j) = s.set (tb (L := L) ⟨0, hL⟩ true) (Sum.inr j) := rfl

/-! ## Audit lines (in-file) -/

#print axioms M1Class.hAct_eff
#print axioms M1Class.emitP_pre
#print axioms M1Class.emitM_pre
#print axioms M1Class.classify
#print axioms M1Class.shift_spec
#print axioms M1Class.emit_spec
#print axioms M1Class.hAct_track

end M1Class
end Strips11
