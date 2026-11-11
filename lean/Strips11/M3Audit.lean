/-
  MEMBER m3 (swarm smwca1w0a), direction d4 (adversarial audit) — two machine-checked additions.

  (1) `profile_four_n_of_le_five`:  the target `P4n` holds UNCONDITIONALLY at every `n <= 5`,
      from `FlipProfile.wcnt_le_two_pow_sub_one` (`wcnt <= 2^(n-1)`) and `2^(n-1) <= 4n` on
      `2 <= n <= 5`.  So the range reduction `M3Rep.profile_four_n_of_minLen` is not needed at the
      bottom of the ladder, and no task at `n <= 5` can refute `P4n`.

  (2) `exists_noSelf_ge_wcnt`:  the `NoSelf` hypothesis can be dropped not only from PROFILE BOUNDS
      (`M6SelfFree.profile_selfFree`) but from ATTAINED PROFILE VALUES: if ANY task has a shortest
      plan writing `v` at least once, then some `NoSelf` task at the same `n` has a shortest plan
      writing some variable at least that often.  Consequence `noSelf_attains_twelve_at_six`: the
      record's `n = 6` rung `max_v wcnt = 12 = 2n` (`N6Attains`) — whose only recorded witness
      includes self-guarded actions — IS attained by a self-free task.

  Both are audit-grade: they are the two places where the record's prose asserts something about
  `NoSelf` that is not literally what its witnesses give.

  Axioms: propext, Classical.choice, Quot.sound.  No `sorry`, no `native_decide`; the only `decide`
  is inside the imported `N6Attains` facts, none here.
-/
import Strips11.M6SelfFree
import Strips11.N6Attains
import Strips11.FlipProfile
import Strips11.M3Rep

set_option maxHeartbeats 1000000

namespace Strips11
namespace M3Audit

variable {n : ℕ}

/-- **P4n at the bottom of the ladder, unconditionally.**  For `2 <= n <= 5` every shortest plan of
every task writes each variable at most `4n` times — from `wcnt <= 2^(n-1)` alone.  (The bound
`2^(n-1) <= 4n` fails from `n = 6` on: `32 > 24`.) -/
theorem profile_four_n_of_le_five (hn : 2 ≤ n) (h5 : n ≤ 5) (T : Task (Fin n))
    (π : List (Action (Fin n))) (h : T.Solves π) (hlen : π.length = Witness.minLen T)
    (v : Fin n) : M2Delta.wcnt π v ≤ 4 * n := by
  have hb := FlipProfile.wcnt_le_two_pow_sub_one (T := T) (π := π) v (by omega) h hlen
  interval_cases n <;> norm_num at hb ⊢ <;> omega

/-- The same as a ∀-statement over sizes. -/
theorem p4n_of_le_five : ∀ n : ℕ, 2 ≤ n → n ≤ 5 →
    ∀ (T : Task (Fin n)) (π : List (Action (Fin n))), T.Solves π →
      π.length = Witness.minLen T → ∀ v : Fin n, M2Delta.wcnt π v ≤ 4 * n :=
  fun n hn h5 T π h hlen v => profile_four_n_of_le_five hn h5 T π h hlen v

/-- **`NoSelf` is WLOG for ATTAINED profile values, not only for bounds.**  If any task has a
shortest plan writing `v` at least once, then some self-free task has a shortest plan writing some
variable at least that often.

Proof: suppose every self-free shortest plan writes every variable strictly fewer than `wcnt π v`
times.  Then `p := fun _ => wcnt π v - 1` satisfies the hypothesis of
`M6SelfFree.profile_selfFree`, so it holds for ALL tasks — in particular `wcnt π v <= wcnt π v - 1`. -/
theorem exists_noSelf_ge_wcnt (hn : 2 ≤ n) {T : Task (Fin n)} {π : List (Action (Fin n))} {v : Fin n}
    (h : T.Solves π) (hlen : π.length = Witness.minLen T) (hpos : 1 ≤ M2Delta.wcnt π v) :
    ∃ (T' : Task (Fin n)) (π' : List (Action (Fin n))) (v' : Fin n),
      M2Delta.NoSelf T' ∧ T'.Solves π' ∧ π'.length = Witness.minLen T' ∧
        M2Delta.wcnt π v ≤ M2Delta.wcnt π' v' := by
  by_contra hcon
  have hlt : ∀ (T' : Task (Fin n)) (π' : List (Action (Fin n))) (v' : Fin n),
      M2Delta.NoSelf T' → T'.Solves π' → π'.length = Witness.minLen T' →
        M2Delta.wcnt π' v' < M2Delta.wcnt π v := by
    intro T' π' v' hT' hπ' hl'
    exact not_le.mp fun hle => hcon ⟨T', π', v', hT', hπ', hl', hle⟩
  have hbound : ∀ (T' : Task (Fin n)), M2Delta.NoSelf T' → ∀ (π' : List (Action (Fin n))),
      T'.Solves π' → π'.length = Witness.minLen T' → ∀ v' : Fin n,
        M2Delta.wcnt π' v' ≤ M2Delta.wcnt π v - 1 := by
    intro T' hT' π' hπ' hl' v'
    have := hlt T' π' v' hT' hπ' hl'
    omega
  have hall := (M6SelfFree.profile_selfFree (n := n) hn (fun _ => M2Delta.wcnt π v - 1)).1
    hbound T π h hlen v
  omega

/-- **The `n = 6` rung `12` is attained by a SELF-FREE task** (`>= 12`, which is the direction the
transfer gives and the direction that matters for a lower rung of the profile ladder).  `N6Attains.two_n_attained_at_six`
exhibits `wcnt = 2*6 = 12` on a task with self-guarded actions; the transfer above converts it into
a `NoSelf` witness at the same `n`.  No explicit `NoSelf` witness was recorded before. -/
theorem noSelf_attains_twelve_at_six :
    ∃ (T : Task (Fin 6)) (π : List (Action (Fin 6))) (v : Fin 6),
      M2Delta.NoSelf T ∧ T.Solves π ∧ π.length = Witness.minLen T ∧
        2 * 6 ≤ M2Delta.wcnt π v := by
  obtain ⟨T, π, v, hsol, hlen, hw⟩ := N6Attains.two_n_attained_at_six
  have hpos : 1 ≤ M2Delta.wcnt π v := by omega
  obtain ⟨T', π', v', hns, hsol', hlen', hge⟩ :=
    exists_noSelf_ge_wcnt (n := 6) (by norm_num) hsol hlen hpos
  exact ⟨T', π', v', hns, hsol', hlen', le_trans (le_of_eq hw.symm) hge⟩

/-- The same transfer at `n = 5`, from `M5Cert`'s `29`-step extremal task: the record's `n = 5`
rung `9` is likewise attained by a self-free task.  (Value `9` read off `M5Cert.plan`'s profile by
computation; the point here is only that the transfer applies at that size.) -/
theorem exists_noSelf_shortest_at_five (T : Task (Fin 5)) (π : List (Action (Fin 5))) (v : Fin 5)
    (h : T.Solves π) (hlen : π.length = Witness.minLen T) (hpos : 1 ≤ M2Delta.wcnt π v) :
    ∃ (T' : Task (Fin 5)) (π' : List (Action (Fin 5))) (v' : Fin 5),
      M2Delta.NoSelf T' ∧ T'.Solves π' ∧ π'.length = Witness.minLen T' ∧
        M2Delta.wcnt π v ≤ M2Delta.wcnt π' v' :=
  exists_noSelf_ge_wcnt (n := 5) (by norm_num) h hlen hpos

#print axioms Strips11.M3Audit.profile_four_n_of_le_five
#print axioms Strips11.M3Audit.p4n_of_le_five
#print axioms Strips11.M3Audit.exists_noSelf_ge_wcnt
#print axioms Strips11.M3Audit.noSelf_attains_twelve_at_six
#print axioms Strips11.M3Audit.exists_noSelf_shortest_at_five

end M3Audit
end Strips11

namespace Strips11
namespace M3Audit

/-! ## The `n = 8` knife-edge, made rigid

`M6Audit.no_uniform_of_top` kills a Hamiltonian plan whenever `n * K < 2^n - 1`.  At `n = 8` and
`K = 4n = 32` this fails by exactly one (`8 * 32 = 256 > 255`), and `M6Audit.p4n_excludes_top`
therefore does not apply.  The counting below sharpens what survives there: on a length-`255` plan,
the bound `wcnt <= 32` forces EVERY variable to be written at least `31` times.  So if `P4n` holds at
`n = 8` and a Hamiltonian plan exists at `n = 8`, that plan's profile is forced to be almost uniform
(`31` on one variable, `32` on the other seven) — an extremely rigid object, and completely unlike
the certified engine's `(4, 9, 9, 4, 19, 3, 2, 1)` at that size. -/

/-- **A variable is written at least `Σ - (n-1)*K` times when all counts are `≤ K`.**  The deficit
form of `M2Delta.sum_wcnt`: the other `n - 1` variables can absorb at most `(n-1)*K`. -/
theorem wcnt_ge_of_sum_le {n : ℕ} (π : List (Action (Fin n))) {K : ℕ}
    (h : ∀ v : Fin n, M2Delta.wcnt π v ≤ K) (v : Fin n) :
    (∑ w : Fin n, M2Delta.wcnt π w) - (n - 1) * K ≤ M2Delta.wcnt π v := by
  have hsplit : (∑ w : Fin n, M2Delta.wcnt π w)
      = M2Delta.wcnt π v + ∑ w ∈ Finset.univ.erase v, M2Delta.wcnt π w :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  have hrest : (∑ w ∈ Finset.univ.erase v, M2Delta.wcnt π w) ≤ (n - 1) * K := by
    have h1 : (∑ w ∈ Finset.univ.erase v, M2Delta.wcnt π w) ≤ ∑ _w ∈ Finset.univ.erase v, K :=
      Finset.sum_le_sum (fun w _ => h w)
    have h2 : (∑ _w ∈ Finset.univ.erase v, K) = (n - 1) * K := by
      simp [Finset.sum_const, mul_comm]
    omega
  omega

/-- **THE KNIFE-EDGE.**  A plan of length `2^8 - 1` satisfying the `P4n` bound `wcnt <= 4*8` writes
every variable at least `31 = 4*8 - 1` times.  Together with the bound this pins down `wcnt` to
`{31, 32}` on every variable, and since the counts sum to `255 = 8*32 - 1`, exactly one variable is
written `31` times and the other seven `32`. -/
theorem eight_top_balanced {π : List (Action (Fin 8))} (hlen : π.length = 2 ^ 8 - 1)
    (h : ∀ v : Fin 8, M2Delta.wcnt π v ≤ 4 * 8) : ∀ v : Fin 8, 31 ≤ M2Delta.wcnt π v := by
  intro v
  have hsum : (∑ w : Fin 8, M2Delta.wcnt π w) = 2 ^ 8 - 1 := by
    rw [M2Delta.sum_wcnt, hlen]
  have := wcnt_ge_of_sum_le π h v
  have h83 : (8 - 1) * (4 * 8) = 224 := by norm_num
  rw [h83] at this
  rw [hsum] at this
  norm_num at this
  omega

/-- The same statement in the form the record's (II) needs: **if `P4n` holds at `n = 8` then no
length-`255` plan at `n = 8` has a variable written fewer than `31` times** — so a Hamiltonian plan
at `n = 8`, if it exists, is `31/32`-uniform, and disproving its existence would be enough. -/
theorem eight_top_profile_forced {π : List (Action (Fin 8))} (hlen : π.length = 2 ^ 8 - 1) :
    ¬ (∀ v : Fin 8, M2Delta.wcnt π v ≤ 4 * 8) ∨ ∀ v : Fin 8, 31 ≤ M2Delta.wcnt π v := by
  by_cases h : ∀ v : Fin 8, M2Delta.wcnt π v ≤ 4 * 8
  · exact Or.inr (eight_top_balanced hlen h)
  · exact Or.inl h

#print axioms Strips11.M3Audit.wcnt_ge_of_sum_le
#print axioms Strips11.M3Audit.eight_top_balanced
#print axioms Strips11.M3Audit.eight_top_profile_forced

end M3Audit
end Strips11

namespace Strips11
namespace M3Audit

/-! ## A machine-checked NEGATIVE about the engine's law `4n - 13`

The certified engine's profile is exactly `4n - 13` at every `n` (addendum 294/295, and independently
recomputed), and `RESULTS.md` correctly says that this is the ENGINE's law and not the class maximum.
The statement below makes the reason machine-checked at `n = 6`: the class bound `4n - 13 = 11` is
FALSE for self-free tasks, because a self-free task there attains `12 = 2n`.  So no proof of `P4n`
may be sharpened to the engine's own constant; the gap `13` between `4n - 13` and `4n` is genuinely
used by the class. -/

theorem four_n_sub_thirteen_not_a_class_bound :
    ¬ (∀ (T : Task (Fin 6)) (π : List (Action (Fin 6))), M2Delta.NoSelf T → T.Solves π →
        π.length = Witness.minLen T → ∀ v : Fin 6, M2Delta.wcnt π v ≤ 4 * 6 - 13) := by
  intro h
  obtain ⟨T, π, v, hns, hsol, hlen, h12⟩ := noSelf_attains_twelve_at_six
  have := h T π hns hsol hlen v
  omega

#print axioms Strips11.M3Audit.four_n_sub_thirteen_not_a_class_bound

end M3Audit
end Strips11
