import StripsOneOne.MXChoice

/-!
# The bridge lemma (HANDOFF.md §42)

Let `X` and `Y` be two tokens with lobes `lam` (states of `X`) and `mu` (states of `Y`).  A *bridge*
is a set `C` of cycle tokens, joined inside `C` within `δ`, whose states are twinned only to states
of `C`, of `lam` or of `mu` (`IsBridge`).  In HANDOFF §42, `X ~ Y` is a mutual top with hubs `x ~ y`,
and `lam`, `mu` are lobes.  The hubs play no role in the proof.

A *joint presence* at time `T₀`: `X` and `Y` both sit on states twinned into `C` (`Present`).  The
lobes must be *visible* from `T₀` (`LobeVis`): before `X` returns to its time-`T₀` state, it enters
every other state of `lam`.  The same holds for `Y` and `mu`.

* **`bridge_anchor`**: some token of `K = {X, Y} ∪ C` never returns to its time-`T₀` state.
  * `K` is closed.  `X` and `Y` are watched by `C`.  `C` is watched by `C`, `X` (in `lam`) or
    `Y` (in `mu`).
  * `K` is visible.  Cycle tokens see everything before they return (`cycle_vis`).  `X` sees `lam`
    and `Y` sees `mu` by assumption.
  * So `anchor_vis` applies.
* **`bridge_bound`**: after `T₀`, every state of every `C`-token is entered at most `2δ + 2` times.
  * If the anchor is in `C`, relative Lipschitz (`nEnt_within_rel`) bounds `C` by `2δ + 1`.
  * If the anchor is `X`, `X` never re-enters `a = conf T₀ X`.  By twin alternation
    (`nEnt_twin_le`) the owner of `twin a` enters `twin a` at most once, and Lipschitz bounds `C`.
  * `Y` is symmetric.
* **`bridge_twin_bound`**, **`bridge_lobe_bound`**: every state twinned into `C`, in particular
  every `C`-twinned state of `lam` and of `mu`, is entered at most `2δ + 3` times after `T₀`.
* `IsLobe`: `lam` is a path of `X`'s digraph, numbered `1, …, r`.  `X` enters it only at `1`,
  leaves it only from `r`, and walks it one step at a time.  This is the cycle
  `x → ℓ₁ → … → ℓ_r → x` of a lobe without its hub.  **`lobe_vis`**: a lobe is visible from every
  time at which `X` is on it.  The proof uses a potential: the order "after `a'`, outside, up to
  `a'`" cannot be undone without entering `a'`.
* **`bridge_lobe_moves`**: for lobes, every state of `lam` is entered at most `2δ + 4` times after
  `T₀`, and `X` makes at most `|lam|·(2δ + 4)` moves into `lam` (`bridge_lobe_sum`).  Likewise `Y`
  and `mu`.

Interpretation: a joint presence on a bridge ends its activity.  After it, `lam` and `mu` get only
`O(δ)` further trips.  This is why two-bridge stars are bounded (HANDOFF §42).  Before the first
same-bridge adjacency `X` is constant.  After it, that bridge allows only `O(δ)` more trips.
-/

namespace MX

variable {k m : ℕ}

/-- A token that never enters `s` during `[a, b)` has no entries there. -/
lemma nEnt_zero_of_avoid {o : ℕ → Option (Fin k × Fin m)} {z : Fin k} {s : Fin m} {a b : ℕ}
    (hno : ∀ t, a ≤ t → t < b → o t ≠ some (z, s)) : nEnt o z s a b = 0 := by
  unfold nEnt entSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  rw [Finset.mem_Ico] at ht
  exact hno t ht.1 ht.2

/-! ### Bridges, presence and visibility -/

/-- `C` is a *bridge* between the lobe `lam` of `X` and the lobe `mu` of `Y`.  It is a set of cycle
tokens without `X` and `Y`, joined inside `C` within `δ`.  Its states are twinned only to states of
`C`, of `lam` or of `mu`. -/
structure IsBridge (I : Inst k m) (X Y : Fin k) (lam mu : Finset (Fin m)) (C : Finset (Fin k))
    (nxt : Fin k → Fin m → Fin m) (δ : ℕ) : Prop where
  lamX : ∀ s ∈ lam, I.owner s = X
  muY : ∀ s ∈ mu, I.owner s = Y
  XC : X ∉ C
  YC : Y ∉ C
  cyc : ∀ z ∈ C, I.CycleTok z (nxt z)
  conn : ∀ a ∈ C, ∀ z ∈ C, ∃ d ≤ δ, Within I (ownStates I) C a z d
  cl : ∀ s s', I.owner s ∈ C → I.twin s = some s' → I.owner s' ∈ C ∨ s' ∈ lam ∨ s' ∈ mu

/-- `X` sits on a state twinned into `C` at time `T₀`. -/
def Present (I : Inst k m) (conf : ℕ → Conf k m) (C : Finset (Fin k)) (X : Fin k) (T₀ : ℕ) :
    Prop :=
  ∃ b, I.twin (conf T₀ X) = some b ∧ I.owner b ∈ C

/-- `X` sees `lam` from time `T₀`: before it re-enters its time-`T₀` state, it enters every other
state of `lam`. -/
def LobeVis (conf : ℕ → Conf k m) (o : ℕ → Option (Fin k × Fin m)) (L : ℕ) (X : Fin k)
    (lam : Finset (Fin m)) (T₀ : ℕ) : Prop :=
  ∀ a' ∈ lam, a' ≠ conf T₀ X → ∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (X, conf T₀ X) →
    ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (X, a')

/-- A present `X` sits in its lobe. -/
lemma IsBridge.mem_lam {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    (hown : ∀ t z, I.owner (conf t z) = z) {X Y : Fin k} {lam mu : Finset (Fin m)}
    {C : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m} {δ : ℕ}
    (hB : IsBridge I X Y lam mu C nxt δ) (hXY : X ≠ Y) {T₀ : ℕ} (hX : Present I conf C X T₀) :
    conf T₀ X ∈ lam := by
  obtain ⟨b, hb, hbC⟩ := hX
  rcases hB.cl b _ hbC (hI _ _ hb) with hC | hl | hm
  · rw [hown] at hC; exact absurd hC hB.XC
  · exact hl
  · have := hB.muY _ hm; rw [hown] at this; exact absurd this hXY

/-- A present `Y` sits in its lobe. -/
lemma IsBridge.mem_mu {I : Inst k m} (hI : I.SymmTwin) {conf : ℕ → Conf k m}
    (hown : ∀ t z, I.owner (conf t z) = z) {X Y : Fin k} {lam mu : Finset (Fin m)}
    {C : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m} {δ : ℕ}
    (hB : IsBridge I X Y lam mu C nxt δ) (hXY : X ≠ Y) {T₀ : ℕ} (hY : Present I conf C Y T₀) :
    conf T₀ Y ∈ mu := by
  obtain ⟨b, hb, hbC⟩ := hY
  rcases hB.cl b _ hbC (hI _ _ hb) with hC | hl | hm
  · rw [hown] at hC; exact absurd hC hB.YC
  · have := hB.lamX _ hl; rw [hown] at this; exact absurd this.symm hXY
  · exact hm

/-! ### The anchor and the bounds -/

section Bridge

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {X Y : Fin k} {lam mu : Finset (Fin m)} {C : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m}
  {δ T₀ : ℕ}

/-- **Anchor on a bridge.**  At a joint presence with visible lobes, some token of `{X, Y} ∪ C`
never returns to its time-`T₀` state. -/
theorem bridge_anchor (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (hB : IsBridge I X Y lam mu C nxt δ) (hX : Present I conf C X T₀)
    (hY : Present I conf C Y T₀) (hvX : LobeVis conf o L X lam T₀)
    (hvY : LobeVis conf o L Y mu T₀) :
    ∃ z ∈ insert X (insert Y C), ∀ t, T₀ ≤ t → t < L → o t ≠ some (z, conf T₀ z) := by
  apply anchor_vis hI h hown _ ⟨X, Finset.mem_insert_self _ _⟩
  intro z hz s' hs' hne
  left
  have hne' : s' ≠ conf T₀ (I.owner s') := fun e =>
    hval T₀ z (I.owner s') (Ne.symm hne) (hs'.trans (congrArg some e))
  -- a watched cycle token sees `s'`
  have hcyc : I.owner s' ∈ C → I.owner s' ∈ insert X (insert Y C) ∧
      ∀ t₂, T₀ ≤ t₂ → t₂ < L → o t₂ = some (I.owner s', conf T₀ (I.owner s')) →
        ∃ t₁, T₀ ≤ t₁ ∧ t₁ < t₂ ∧ o t₁ = some (I.owner s', s') := fun hC =>
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC),
      cycle_vis h.1 hown (hB.cyc _ hC) rfl hne'⟩
  rcases Finset.mem_insert.1 hz with hzX | hz
  · -- `X` is watched by `C`
    obtain ⟨b, hb, hbC⟩ := hX
    rw [hzX, hb, Option.some_inj] at hs'
    subst hs'
    exact hcyc hbC
  rcases Finset.mem_insert.1 hz with hzY | hzC
  · -- `Y` is watched by `C`
    obtain ⟨b, hb, hbC⟩ := hY
    rw [hzY, hb, Option.some_inj] at hs'
    subst hs'
    exact hcyc hbC
  -- `C` is watched by `C`, by `X` in `lam` or by `Y` in `mu`
  rcases hB.cl _ s' (by rw [hown]; exact hzC) hs' with hC | hl | hm
  · exact hcyc hC
  · have hoX := hB.lamX s' hl
    rw [hoX] at hne' ⊢
    exact ⟨Finset.mem_insert_self _ _, hvX s' hl hne'⟩
  · have hoY := hB.muY s' hm
    rw [hoY] at hne' ⊢
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hvY s' hm hne'⟩

/-- **Bridge lemma.**  After a joint presence with visible lobes, every state of every token of the
bridge is entered at most `2δ + 2` times. -/
theorem bridge_bound (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (hB : IsBridge I X Y lam mu C nxt δ) (hX : Present I conf C X T₀)
    (hY : Present I conf C Y T₀) (hvX : LobeVis conf o L X lam T₀)
    (hvY : LobeVis conf o L Y mu T₀) :
    ∀ z ∈ C, ∀ s, I.owner s = z → nEnt o z s T₀ L ≤ 2 * δ + 2 := by
  -- a state of `C` entered at most once after `T₀`
  have hbase : ∃ c ∈ C, ∃ s₀, I.owner s₀ = c ∧ nEnt o c s₀ T₀ L ≤ 1 := by
    obtain ⟨w, hwK, hw⟩ := bridge_anchor hI h hown hval hB hX hY hvX hvY
    have h0 := nEnt_zero_of_avoid hw
    -- an anchor outside `C` passes to the owner of its twin
    have hside : ∀ W, W ∉ C → Present I conf C W T₀ → nEnt o W (conf T₀ W) T₀ L = 0 →
        ∃ c ∈ C, ∃ s₀, I.owner s₀ = c ∧ nEnt o c s₀ T₀ L ≤ 1 := by
      intro W hWC hP hW0
      obtain ⟨b, hb, hbC⟩ := hP
      refine ⟨_, hbC, b, rfl, ?_⟩
      have := nEnt_twin_le hI h (hI _ _ hb) (hown T₀ W) (u := I.owner b)
        (fun e => hWC (e ▸ hbC)) T₀ L le_rfl
      omega
    rcases Finset.mem_insert.1 hwK with hwX | hwK
    · subst hwX; exact hside _ hB.XC hX h0
    rcases Finset.mem_insert.1 hwK with hwY | hwC
    · subst hwY; exact hside _ hB.YC hY h0
    · exact ⟨w, hwC, conf T₀ w, hown T₀ w, by omega⟩
  intro z hz s hs
  obtain ⟨c, hc, s₀, hs₀, hle⟩ := hbase
  obtain ⟨d, hd, hw⟩ := hB.conn c hc z hz
  have := nEnt_within_rel hI h hown hB.cyc T₀ hc hs₀ z d hw s hs
  omega

/-- **States twinned into the bridge.**  After a joint presence with visible lobes, every state
twinned into `C` is entered at most `2δ + 3` times. -/
theorem bridge_twin_bound (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (hB : IsBridge I X Y lam mu C nxt δ) (hX : Present I conf C X T₀)
    (hY : Present I conf C Y T₀) (hvX : LobeVis conf o L X lam T₀)
    (hvY : LobeVis conf o L Y mu T₀) :
    ∀ s s', I.twin s = some s' → I.owner s' ∈ C → nEnt o (I.owner s) s T₀ L ≤ 2 * δ + 3 := by
  intro s s' hss hs'C
  have hb := bridge_bound hI h hown hval hB hX hY hvX hvY
  by_cases hsC : I.owner s ∈ C
  · have := hb _ hsC s rfl
    omega
  · have e1 := nEnt_twin_le hI h hss rfl (u := I.owner s) (fun e => hsC (e ▸ hs'C)) T₀ L le_rfl
    have e2 := hb _ hs'C s' rfl
    omega

/-- **Lobe states twinned into the bridge.**  After a joint presence with visible lobes, `X` enters
every `C`-twinned state of `lam` at most `2δ + 3` times, and `Y` every `C`-twinned state of `mu`. -/
theorem bridge_lobe_bound (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (hB : IsBridge I X Y lam mu C nxt δ) (hX : Present I conf C X T₀)
    (hY : Present I conf C Y T₀) (hvX : LobeVis conf o L X lam T₀)
    (hvY : LobeVis conf o L Y mu T₀) :
    (∀ a ∈ lam, ∀ b, I.twin a = some b → I.owner b ∈ C → nEnt o X a T₀ L ≤ 2 * δ + 3) ∧
    (∀ c ∈ mu, ∀ b, I.twin c = some b → I.owner b ∈ C → nEnt o Y c T₀ L ≤ 2 * δ + 3) := by
  have ht := bridge_twin_bound hI h hown hval hB hX hY hvX hvY
  refine ⟨fun a ha b hab hbC => ?_, fun c hc b hcb hbC => ?_⟩
  · have := ht a b hab hbC
    rwa [hB.lamX a ha] at this
  · have := ht c b hcb hbC
    rwa [hB.muY c hc] at this

end Bridge

/-! ### Lobes are visible -/

/-- `lam` is a *lobe* of `X`: a path of `X`'s digraph, numbered `1, …, r` by `pos`.  `X` enters it
only at `1`, leaves it only from `r`, and inside it moves one step along the path. -/
structure IsLobe (I : Inst k m) (X : Fin k) (lam : Finset (Fin m)) (pos : Fin m → ℕ) (r : ℕ) :
    Prop where
  range : ∀ s ∈ lam, 1 ≤ pos s ∧ pos s ≤ r
  inj : ∀ s ∈ lam, ∀ s' ∈ lam, pos s = pos s' → s = s'
  step : ∀ s s', I.owner s = X → I.edge s s' → s ∈ lam → s' ∈ lam → pos s' = pos s + 1
  exit : ∀ s s', I.owner s = X → I.edge s s' → s ∈ lam → s' ∉ lam → pos s = r
  entry : ∀ s s', I.owner s = X → I.edge s s' → s ∉ lam → s' ∈ lam → pos s' = 1

/-- The potential of `lobe_vis`.  States of the lobe after position `p` count `pos`, states outside
the lobe count `r + 1`, and states of the lobe up to `p` count `pos + r + 1`. -/
def lobePot (lam : Finset (Fin m)) (pos : Fin m → ℕ) (r p : ℕ) (s : Fin m) : ℕ :=
  if s ∈ lam then (if p < pos s then pos s else pos s + r + 1) else r + 1

/-- An arc of `X` that avoids `a'` does not lower the potential, and raises it if it ends in the
lobe. -/
lemma lobePot_step {I : Inst k m} {X : Fin k} {lam : Finset (Fin m)} {pos : Fin m → ℕ} {r : ℕ}
    (hl : IsLobe I X lam pos r) {a' : Fin m} (ha' : a' ∈ lam) {s s' : Fin m}
    (hs : I.owner s = X) (he : I.edge s s') (hsa : s ≠ a') (hsa' : s' ≠ a') :
    lobePot lam pos r (pos a') s ≤ lobePot lam pos r (pos a') s' ∧
      (s' ∈ lam → lobePot lam pos r (pos a') s < lobePot lam pos r (pos a') s') := by
  have hpa := hl.range a' ha'
  by_cases hsl : s ∈ lam <;> by_cases hsl' : s' ∈ lam
  · -- a step inside the lobe
    have h1 := hl.step s s' hs he hsl hsl'
    have h2 : pos s ≠ pos a' := fun e => hsa (hl.inj s hsl a' ha' e)
    have h3 : pos s' ≠ pos a' := fun e => hsa' (hl.inj s' hsl' a' ha' e)
    have hp : lobePot lam pos r (pos a') s < lobePot lam pos r (pos a') s' := by
      simp only [lobePot, hsl, hsl', ↓reduceIte]
      split_ifs <;> omega
    exact ⟨hp.le, fun _ => hp⟩
  · -- leaving the lobe from `r`
    have h1 := hl.exit s s' hs he hsl hsl'
    have h2 : pos s ≠ pos a' := fun e => hsa (hl.inj s hsl a' ha' e)
    have hp : lobePot lam pos r (pos a') s ≤ lobePot lam pos r (pos a') s' := by
      simp only [lobePot, hsl, hsl', ↓reduceIte]
      split_ifs <;> omega
    exact ⟨hp, fun h => absurd h hsl'⟩
  · -- entering the lobe at `1`
    have h1 := hl.entry s s' hs he hsl hsl'
    have h3 : pos s' ≠ pos a' := fun e => hsa' (hl.inj s' hsl' a' ha' e)
    have hp : lobePot lam pos r (pos a') s < lobePot lam pos r (pos a') s' := by
      simp only [lobePot, hsl, hsl', ↓reduceIte]
      split_ifs <;> omega
    exact ⟨hp.le, fun _ => hp⟩
  · -- outside the lobe
    have hp : lobePot lam pos r (pos a') s = lobePot lam pos r (pos a') s' := by
      simp only [lobePot, hsl, hsl', ↓reduceIte]
    exact ⟨hp.le, fun h => absurd h hsl'⟩

/-- **Lobes are visible.**  If `X` is on its lobe `lam` at time `T₀`, it enters every other state of
`lam` before it re-enters its time-`T₀` state. -/
theorem lobe_vis {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {X : Fin k}
    {lam : Finset (Fin m)} {pos : Fin m → ℕ} {r : ℕ} (hl : IsLobe I X lam pos r) {T₀ : ℕ}
    (ha : conf T₀ X ∈ lam) : LobeVis conf o L X lam T₀ := by
  intro a' ha' hne t₂ h1 h2 h3
  by_contra hno
  push Not at hno
  -- `X` is not on `a'` during `[T₀, t₂]`
  have hnot : ∀ t, T₀ ≤ t → t ≤ t₂ → conf t X ≠ a' := by
    intro t ht1 ht2 he
    obtain ⟨u, u1, u2, u3⟩ := exists_entry h (by omega) (Ne.symm hne) he ht1
    exact hno u u1 (by omega) u3
  -- the potential does not decrease on `[T₀, t₂]`
  have hmono : ∀ t, T₀ ≤ t → t ≤ t₂ →
      lobePot lam pos r (pos a') (conf T₀ X) ≤ lobePot lam pos r (pos a') (conf t X) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ t ht ih =>
      intro ht'
      have ih' := ih (by omega)
      have hst := h t (by omega)
      cases hot : o t with
      | none => rw [hot] at hst; rw [hst]; exact ih'
      | some p =>
        obtain ⟨i, s⟩ := p
        rw [hot] at hst
        by_cases hiX : i = X
        · rw [hiX] at hst
          have hs1 : conf (t + 1) X = s := by rw [hst.2, Function.update_self]
          rw [hs1]
          exact le_trans ih' (lobePot_step hl ha' (hown t X) hst.1.1 (hnot t ht (by omega))
            (by rw [← hs1]; exact hnot (t + 1) (by omega) ht')).1
        · rw [hst.2, Function.update_of_ne (Ne.symm hiX)]; exact ih'
  -- the entry into `conf T₀ X` at `t₂` raises the potential above its value at `T₀`
  have hst := h t₂ h2
  rw [h3] at hst
  have hlt := (lobePot_step hl ha' (hown t₂ X) hst.1.1 (hnot t₂ h1 le_rfl) (Ne.symm hne)).2 ha
  have := hmono t₂ h1 le_rfl
  omega

/-- **Between two entries into a lobe state, `X` enters every other lobe state.**  So the states of
a lobe are entered equally often, up to one. -/
theorem lobe_ent_le {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
    (h : IsRun I conf o L) (hown : ∀ t z, I.owner (conf t z) = z) {X : Fin k}
    {lam : Finset (Fin m)} {pos : Fin m → ℕ} {r : ℕ} (hl : IsLobe I X lam pos r) {a a' : Fin m}
    (ha : a ∈ lam) (ha' : a' ∈ lam) (T₀ : ℕ) :
    nEnt o X a' T₀ L ≤ nEnt o X a T₀ L + 1 := by
  by_cases he : a = a'
  · subst he; omega
  unfold nEnt
  apply card_le_of_between
  intro t ht t' ht' hlt
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico] at ht ht'
  have hc : conf (t + 1) X = a' := by
    have := h t (by omega); rw [ht.2] at this; rw [this.2, Function.update_self]
  obtain ⟨t₁, a1, a2, a3⟩ := lobe_vis h hown hl (T₀ := t + 1) (by rw [hc]; exact ha') a ha
    (by rw [hc]; exact he) t' (by omega) ht'.1.2 (by rw [hc]; exact ht'.2)
  refine ⟨t₁, ?_, by omega, a2⟩
  simp only [entSet, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, by omega⟩, a3⟩

/-! ### Lobes after a joint presence -/

section Lobes

variable {I : Inst k m} {conf : ℕ → Conf k m} {o : ℕ → Option (Fin k × Fin m)} {L : ℕ}
  {X Y : Fin k} {lam mu : Finset (Fin m)} {C : Finset (Fin k)} {nxt : Fin k → Fin m → Fin m}
  {δ T₀ : ℕ} {posX posY : Fin m → ℕ} {rX rY : ℕ}

/-- **Lobe moves after a joint presence.**  If `lam` and `mu` are lobes, then after a joint presence
on a bridge every state of `lam` and of `mu` is entered at most `2δ + 4` times. -/
theorem bridge_lobe_moves (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (hB : IsBridge I X Y lam mu C nxt δ) (hXY : X ≠ Y) (hlX : IsLobe I X lam posX rX)
    (hlY : IsLobe I Y mu posY rY) (hX : Present I conf C X T₀) (hY : Present I conf C Y T₀) :
    (∀ a ∈ lam, nEnt o X a T₀ L ≤ 2 * δ + 4) ∧ (∀ c ∈ mu, nEnt o Y c T₀ L ≤ 2 * δ + 4) := by
  have haX := hB.mem_lam hI hown hXY hX
  have haY := hB.mem_mu hI hown hXY hY
  have ht := bridge_twin_bound hI h hown hval hB hX hY (lobe_vis h.1 hown hlX haX)
    (lobe_vis h.1 hown hlY haY)
  obtain ⟨b, hb, hbC⟩ := hX
  obtain ⟨c, hc, hcC⟩ := hY
  have eX := ht _ _ hb hbC
  have eY := ht _ _ hc hcC
  rw [hown] at eX eY
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have := lobe_ent_le h.1 hown hlX haX ha T₀
    omega
  · have := lobe_ent_le h.1 hown hlY haY ha T₀
    omega

/-- **Lobe trips after a joint presence.**  `X` makes at most `|lam|·(2δ + 4)` moves into `lam`
after `T₀`, and `Y` at most `|mu|·(2δ + 4)` moves into `mu`. -/
theorem bridge_lobe_sum (hI : I.SymmTwin) (h : IsShortest I conf o L)
    (hown : ∀ t z, I.owner (conf t z) = z)
    (hval : ∀ t z z', z ≠ z' → I.twin (conf t z) ≠ some (conf t z'))
    (hB : IsBridge I X Y lam mu C nxt δ) (hXY : X ≠ Y) (hlX : IsLobe I X lam posX rX)
    (hlY : IsLobe I Y mu posY rY) (hX : Present I conf C X T₀) (hY : Present I conf C Y T₀) :
    ∑ a ∈ lam, nEnt o X a T₀ L ≤ lam.card * (2 * δ + 4) ∧
      ∑ c ∈ mu, nEnt o Y c T₀ L ≤ mu.card * (2 * δ + 4) := by
  obtain ⟨hl, hm⟩ := bridge_lobe_moves hI h hown hval hB hXY hlX hlY hX hY
  exact ⟨by simpa [smul_eq_mul] using Finset.sum_le_card_nsmul lam _ _ hl,
    by simpa [smul_eq_mul] using Finset.sum_le_card_nsmul mu _ _ hm⟩

end Lobes

end MX
