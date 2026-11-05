/-
  THE ENGINE FAMILY AT EVERY n, MACHINE-CHECKED (swarm smw41nhmq, member m10).

  For the engine task of `engine.py` on `n = 5 + L` variables (5-variable hub, two emitters, two-lane
  one-way track) and EVERY `L >= 1`:

      engine_solves     :  the explicit block-structured plan solves the task
      engine_len_even   :  L = 2m   ->  |plan| = 2m^2 + 21m + 15
      engine_len_odd    :  L = 2m+1 ->  |plan| = 2m^2 + 23m + 16
      engine_n_even/odd :  2|plan| = n^2 + 11n - 50 (n odd) / n^2 + 11n - 70 (n even)
      engine_headline   :  Solves and |plan| <= 2L^2 + 23L + 16

  So the closed form is a machine-checked UPPER bound for all n; it coincides with the BFS optimum for
  n = 6..14 (the lower bound there is BFS, not Lean).  The `#eval` values (16, 38, 41, 65, 70, 96, 103,
  131, 140 for L = 1..9) match the independently computed optima.

  MECHANISM: block j shifts the track one slot up top-down and emits e_j into c1; the hub returns to
  11111 after each block, needing 10 + 10 extra steps iff j is even.  Hence
      hub       = 15 + 20*floor(L/2)  = Theta(n)     (the CYCLIC core)
      track     = L(L-1)/2            = Theta(n^2)   (the acyclic triangular cap, SATURATED)
      emissions = L
  The engine is quadratic purely through a FILL-ONCE acyclic shift register.
-/
import Strips11.Basic

namespace Strips11
namespace M10Engine

/-! ## Variables: hub (`Fin 5`) ⊕ track (`Fin L`) -/

abbrev V (L : ℕ) : Type := Fin 5 ⊕ Fin L

def hb {L : ℕ} (i : Fin 5) (b : Bool) : Lit (V L) := ⟨Sum.inl i, b⟩
def tb {L : ℕ} (i : Fin L) (b : Bool) : Lit (V L) := ⟨Sum.inr i, b⟩

structure HA where
  pi : Fin 5
  pv : Bool
  ei : Fin 5
  ev : Bool
  deriving DecidableEq, Repr, Fintype

def hAct {L : ℕ} (p : HA) : Action (V L) := ⟨hb p.pi p.pv, hb p.ei p.ev⟩
def tAct {L : ℕ} (i : Fin L) (b : Bool) (j : Fin L) (c : Bool) : Action (V L) := ⟨tb i b, tb j c⟩
def htAct {L : ℕ} (i : Fin 5) (b : Bool) (j : Fin L) (c : Bool) : Action (V L) := ⟨hb i b, tb j c⟩

/-! ## The hub automaton -/

def hstep (s : Fin 5 → Bool) (p : HA) : Fin 5 → Bool := Function.update s p.ei p.ev

def hrun (s : Fin 5 → Bool) : List HA → (Fin 5 → Bool)
  | [] => s
  | p :: l => hrun (hstep s p) l

def HOk (s : Fin 5 → Bool) : List HA → Prop
  | [] => True
  | p :: l => (s p.pi = p.pv) ∧ HOk (hstep s p) l

instance decHOk (s : Fin 5 → Bool) : (l : List HA) → Decidable (HOk s l)
  | [] => isTrue trivial
  | p :: l =>
      match decHOk (hstep s p) l with
      | isTrue hrest =>
          match decEq (s p.pi) p.pv with
          | isTrue h => isTrue ⟨h, hrest⟩
          | isFalse h => isFalse fun hh => h hh.1
      | isFalse hrest => isFalse fun hh => hrest hh.2

def hubList : List HA :=
  [⟨2, true, 0, false⟩, ⟨1, true, 4, true⟩, ⟨4, true, 2, false⟩, ⟨3, true, 4, false⟩,
   ⟨4, true, 1, true⟩, ⟨0, false, 4, false⟩, ⟨4, false, 1, false⟩, ⟨2, false, 4, true⟩,
   ⟨4, false, 2, true⟩, ⟨2, true, 3, true⟩, ⟨1, false, 0, true⟩, ⟨1, false, 3, false⟩]

def W0 : List HA :=
  [⟨2, false, 4, true⟩, ⟨4, true, 1, true⟩, ⟨0, false, 4, false⟩, ⟨4, false, 2, true⟩,
   ⟨1, true, 4, true⟩, ⟨2, true, 3, true⟩, ⟨4, true, 2, false⟩, ⟨3, true, 4, false⟩,
   ⟨4, false, 1, false⟩, ⟨2, false, 4, true⟩, ⟨1, false, 0, true⟩, ⟨4, true, 1, true⟩,
   ⟨3, true, 4, false⟩, ⟨4, false, 2, true⟩, ⟨1, true, 4, true⟩]

def H1 : List HA :=
  [⟨2, true, 0, false⟩, ⟨4, true, 2, false⟩, ⟨3, true, 4, false⟩, ⟨4, false, 1, false⟩,
   ⟨2, false, 4, true⟩, ⟨1, false, 3, false⟩, ⟨4, true, 1, true⟩, ⟨0, false, 4, false⟩,
   ⟨4, false, 2, true⟩, ⟨1, true, 4, true⟩]

def H2 : List HA :=
  [⟨2, true, 3, true⟩, ⟨4, true, 2, false⟩, ⟨3, true, 4, false⟩, ⟨4, false, 1, false⟩,
   ⟨2, false, 4, true⟩, ⟨1, false, 0, true⟩, ⟨4, true, 1, true⟩, ⟨3, true, 4, false⟩,
   ⟨4, false, 2, true⟩, ⟨1, true, 4, true⟩]

def hubAll : Fin 5 → Bool := fun _ => true
def hubNone : Fin 5 → Bool := fun _ => false
def hubMid : Fin 5 → Bool := fun i => if i = 0 then false else if i = 3 then false else true

theorem W0_ok : HOk hubNone W0 := by decide
theorem W0_run : hrun hubNone W0 = hubAll := by decide
theorem H1_ok : HOk hubAll H1 := by decide
theorem H1_run : hrun hubAll H1 = hubMid := by decide
theorem H2_ok : HOk hubMid H2 := by decide
theorem H2_run : hrun hubMid H2 = hubAll := by decide
theorem hubMid_three : hubMid 3 = false := by decide
theorem hubAll_zero : hubAll 0 = true := by decide
theorem memW0 : ∀ p ∈ W0, p ∈ hubList := by decide
theorem memH1 : ∀ p ∈ H1, p ∈ hubList := by decide
theorem memH2 : ∀ p ∈ H2, p ∈ hubList := by decide
theorem W0_len : W0.length = 15 := by decide
theorem H1_len : H1.length = 10 := by decide
theorem H2_len : H2.length = 10 := by decide

/-! ## States: hub state plus a total `ℕ`-valued track (only slots `< L` are seen) -/

abbrev St2 (L : ℕ) : Type := (Fin 5 → Bool) × (ℕ → Bool)

def toSt2 {L : ℕ} (p : St2 L) : State (V L) := fun v =>
  match v with
  | Sum.inl i => p.1 i
  | Sum.inr j => p.2 j.val

@[simp] theorem toSt2_inl {L : ℕ} (p : St2 L) (i : Fin 5) : toSt2 p (Sum.inl i) = p.1 i := rfl
@[simp] theorem toSt2_inr {L : ℕ} (p : St2 L) (j : Fin L) : toSt2 p (Sum.inr j) = p.2 j.val := rfl

@[simp] theorem toSt2_sat_hb {L : ℕ} (p : St2 L) (i : Fin 5) (b : Bool) :
    (toSt2 p).Sat (hb i b) ↔ p.1 i = b := Iff.rfl

@[simp] theorem toSt2_sat_tb {L : ℕ} (p : St2 L) (i : Fin L) (b : Bool) :
    (toSt2 p).Sat (tb i b) ↔ p.2 i.val = b := Iff.rfl

theorem step2_hAct {L : ℕ} (p : St2 L) (q : HA) :
    step (toSt2 p) (hAct q) = toSt2 (hstep p.1 q, p.2) := by
  obtain ⟨h, t⟩ := p
  funext v
  rcases v with i | j
  · simp [step, State.set, hAct, hb, hstep, toSt2, Function.update]
  · simp [step, State.set, hAct, hb, hstep, toSt2]

/-- Non-dependent "set slot `i` to `b`" on the track -/
def setAt (t : ℕ → Bool) (i : ℕ) (b : Bool) : ℕ → Bool := fun j => if j = i then b else t j

@[simp] theorem setAt_same (t : ℕ → Bool) (i : ℕ) (b : Bool) : setAt t i b i = b := by
  simp [setAt]

theorem setAt_of_ne {t : ℕ → Bool} {i j : ℕ} (h : j ≠ i) (b : Bool) : setAt t i b j = t j := by
  simp [setAt, h]

theorem step2_tAct {L : ℕ} (p : St2 L) (i : ℕ) (hi : i < L) (b : Bool)
    (i' : ℕ) (hi' : i' < L) (b' : Bool) :
    step (toSt2 p) (tAct ⟨i, hi⟩ b ⟨i', hi'⟩ b') = toSt2 (p.1, setAt p.2 i' b') := by
  obtain ⟨h, t⟩ := p
  funext v
  rcases v with k | j
  · simp [step, State.set, tAct, tb, toSt2]
  · simp only [step, State.set, tAct, tb, toSt2, setAt, Sum.inr.injEq]
    by_cases h : (j : Fin L).val = i'
    · rw [if_pos (Fin.ext h), if_pos h]
    · rw [if_neg (fun hh => h (Fin.ext_iff.1 hh)), if_neg h]

theorem step2_htAct {L : ℕ} (p : St2 L) (i : Fin 5) (b : Bool) (j : ℕ) (hj : j < L) (c : Bool) :
    step (toSt2 p) (htAct i b ⟨j, hj⟩ c) = toSt2 (p.1, setAt p.2 j c) := by
  obtain ⟨h, t⟩ := p
  funext v
  rcases v with k | j'
  · simp [step, State.set, htAct, hb, tb, toSt2]
  · simp only [step, State.set, htAct, hb, tb, toSt2, setAt, Sum.inr.injEq]
    by_cases h : (j' : Fin L).val = j
    · rw [if_pos (Fin.ext h), if_pos h]
    · rw [if_neg (fun hh => h (Fin.ext_iff.1 hh)), if_neg h]

/-! ## The track pattern, track actions, emitters, task -/

def patB (m i : ℕ) : Bool := (m - i) % 2 == 1

def Tn (j : ℕ) : ℕ → Bool := fun i => if i < j then patB j i else false

def trackActs {L : ℕ} : List (Action (V L)) :=
  (List.finRange (L - 1)).flatMap (fun k =>
    let i : Fin L := ⟨k.val, by omega⟩
    let j : Fin L := ⟨k.val + 1, by omega⟩
    [tAct i false j false, tAct i true j true])

def emitP {L : ℕ} (hL : 0 < L) : Action (V L) := htAct 0 true ⟨0, hL⟩ true
def emitM {L : ℕ} (hL : 0 < L) : Action (V L) := htAct 3 false ⟨0, hL⟩ false

def hubGoal {L : ℕ} : Finset (Lit (V L)) :=
  (Finset.univ : Finset (Fin 5)).image (fun i => hb i true)

def trackGoal {L : ℕ} : Finset (Lit (V L)) :=
  (Finset.univ : Finset (Fin L)).image (fun i => tb i (patB L i.val))

def engTask (L : ℕ) (hL : 0 < L) : Task (V L) where
  init := fun _ => false
  goal := hubGoal ∪ trackGoal
  acts := (hubList.map (fun p => hAct p) ++ [emitP hL, emitM hL] ++ trackActs).toFinset

theorem mem_acts_hub {L : ℕ} (hL : 0 < L) {p : HA} (hp : p ∈ hubList) :
    hAct p ∈ (engTask L hL).acts := by
  simp only [engTask, List.mem_toFinset, List.mem_append]
  exact Or.inl (Or.inl (List.mem_map.2 ⟨p, hp, rfl⟩))

theorem mem_acts_emitP {L : ℕ} (hL : 0 < L) : emitP hL ∈ (engTask L hL).acts := by
  simp only [engTask, List.mem_toFinset, List.mem_append]
  exact Or.inl (Or.inr (by simp))

theorem mem_acts_emitM {L : ℕ} (hL : 0 < L) : emitM hL ∈ (engTask L hL).acts := by
  simp only [engTask, List.mem_toFinset, List.mem_append]
  exact Or.inl (Or.inr (by simp))

theorem mem_trackActs {L : ℕ} {i : Fin L} {b : Bool} (h : i.val + 1 < L) :
    tAct i b ⟨i.val + 1, h⟩ b ∈ trackActs := by
  have hi : i.val < L - 1 := by omega
  have hL' : i.val < L := by omega
  have hstep : tAct i b ⟨i.val + 1, h⟩ b
      = tAct ⟨i.val, hL'⟩ b ⟨i.val + 1, by omega⟩ b := by
    simp [tAct]
  rw [hstep]
  simp only [trackActs, List.mem_flatMap, List.mem_finRange]
  refine ⟨⟨i.val, hi⟩, trivial, ?_⟩
  cases b with
  | false => simp
  | true => simp

theorem mem_acts_track {L : ℕ} (hL : 0 < L) {i : Fin L} {b : Bool} (h : i.val + 1 < L) :
    tAct i b ⟨i.val + 1, h⟩ b ∈ (engTask L hL).acts := by
  simp only [engTask, List.mem_toFinset, List.mem_append]
  exact Or.inr (mem_trackActs h)

theorem mem_acts_track' {L : ℕ} (hL : 0 < L) {i : ℕ} (hi : i < L) {b : Bool}
    (h : i + 1 < L) :
    tAct ⟨i, hi⟩ b ⟨i + 1, h⟩ b ∈ (engTask L hL).acts :=
  mem_acts_track hL (i := ⟨i, hi⟩) (b := b) h

/-! ## List lemmas -/

@[simp] theorem run_cons {L : ℕ} (s : State (V L)) (a : Action (V L))
    (l : List (Action (V L))) : run s (a :: l) = run (step s a) l := rfl

theorem run_append {L : ℕ} (s : State (V L)) : ∀ (l₁ l₂ : List (Action (V L))),
    run s (l₁ ++ l₂) = run (run s l₁) l₂
  | [], _ => rfl
  | _ :: l₁, l₂ => run_append (step s _) l₁ l₂

theorem valid_append {L : ℕ} (T : Task (V L)) (s : State (V L)) :
    ∀ (l₁ l₂ : List (Action (V L))), T.Valid s (l₁ ++ l₂) → T.Valid s l₁ ∧ T.Valid (run s l₁) l₂
  | [], l₂ => fun h => ⟨trivial, h⟩
  | a :: l₁, l₂ => fun h => by
      have h' := valid_append T (step s a) l₁ l₂ h.2.2
      exact ⟨⟨h.1, h.2.1, h'.1⟩, h'.2⟩

/-! ## Hub words: legal, hub-only -/

theorem hubrun_valid {L : ℕ} (hL : 0 < L) (l : List HA) (h : Fin 5 → Bool) (t : ℕ → Bool)
    (hok : HOk h l) (hmem : ∀ p ∈ l, p ∈ hubList) :
    (engTask L hL).Valid (toSt2 (L := L) (h, t)) (l.map (fun p => hAct (L := L) p)) ∧
      run (toSt2 (L := L) (h, t)) (l.map (fun p => hAct (L := L) p))
        = toSt2 (L := L) (hrun h l, t) := by
  induction l generalizing h with
  | nil => exact ⟨trivial, rfl⟩
  | cons p l ih =>
      obtain ⟨hpv, hok'⟩ := hok
      obtain ⟨ihv, ihrun⟩ := ih (hstep h p) hok' (fun q hq => hmem q (by simp [hq]))
      refine ⟨⟨mem_acts_hub hL (hmem p (by simp)), ?_, ?_⟩, ?_⟩
      · show h p.pi = p.pv
        exact hpv
      · rwa [step2_hAct]
      · have hmap : List.map (fun p => hAct (L := L) p) (p :: l)
            = hAct (L := L) p :: List.map (fun p => hAct (L := L) p) l := rfl
        rw [hmap, run_cons, step2_hAct]
        exact ihrun

/-! ## The emitters -/

theorem emitP_valid {L : ℕ} (hL : 0 < L) (h : Fin 5 → Bool) (t : ℕ → Bool)
    (h0 : h 0 = true) :
    (engTask L hL).Valid (toSt2 (h, t)) [emitP hL] ∧
      run (toSt2 (h, t)) [emitP hL] = toSt2 (h, setAt t 0 true) := by
  refine ⟨⟨mem_acts_emitP hL, ?_, trivial⟩, ?_⟩
  · show h 0 = true
    exact h0
  · exact step2_htAct (h, t) 0 true 0 hL true

theorem emitM_valid {L : ℕ} (hL : 0 < L) (h : Fin 5 → Bool) (t : ℕ → Bool)
    (h3 : h 3 = false) :
    (engTask L hL).Valid (toSt2 (h, t)) [emitM hL] ∧
      run (toSt2 (h, t)) [emitM hL] = toSt2 (h, setAt t 0 false) := by
  refine ⟨⟨mem_acts_emitM hL, ?_, trivial⟩, ?_⟩
  · show h 3 = false
    exact h3
  · exact step2_htAct (h, t) 3 false 0 hL false

/-! ## The shift word -/

def shiftW {L : ℕ} (f : ℕ → Bool) : (k : ℕ) → k ≤ L → List (Action (V L))
  | 0, _ => []
  | 1, _ => []
  | (k+2), h => tAct ⟨k, by omega⟩ (f k) ⟨k+1, by omega⟩ (f k) :: shiftW f (k+1) (by omega)

def copyState (f : ℕ → Bool) (t : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
  fun i => if 1 ≤ i ∧ i + 1 ≤ k then f (i - 1) else t i

theorem shiftW_len {L : ℕ} (f : ℕ → Bool) : ∀ (k : ℕ) (hk : k ≤ L),
    (shiftW f k hk).length = k - 1
  | 0, hk => rfl
  | 1, hk => rfl
  | (k+2), hk => by
      have h1 : k + 1 ≤ L := by omega
      have h2 : (shiftW f (k+2) hk)
          = tAct ⟨k, by omega⟩ (f k) ⟨k+1, by omega⟩ (f k) :: shiftW f (k+1) h1 := rfl
      rw [h2, List.length_cons, shiftW_len f (k+1) h1]
      omega



theorem valid_append' {L : ℕ} (T : Task (V L)) (s : State (V L)) :
    ∀ (l₁ l₂ : List (Action (V L))), T.Valid s l₁ → T.Valid (run s l₁) l₂ → T.Valid s (l₁ ++ l₂)
  | [], _, _, h2 => h2
  | a :: l₁, l₂, h1, h2 => ⟨h1.1, h1.2.1, valid_append' T (step s a) l₁ l₂ h1.2.2 h2⟩

/-! ## The shift lemma -/

theorem shiftW_valid {L : ℕ} (hL : 0 < L) (f : ℕ → Bool) :
    ∀ (k : ℕ) (hk : k ≤ L) (h : Fin 5 → Bool) (t : ℕ → Bool),
      (∀ (i : ℕ), i < k → t i = f i) →
      (engTask L hL).Valid (toSt2 (h, t)) (shiftW f k hk) ∧
        run (toSt2 (h, t)) (shiftW f k hk) = toSt2 (h, copyState f t k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk h t hag
    rcases k with _ | k
    · have hc : copyState f t 0 = t := by
        funext i
        simp only [copyState]
        rw [if_neg (by omega : ¬ (1 ≤ i ∧ i + 1 ≤ 0))]
      refine ⟨trivial, ?_⟩
      simp only [shiftW]
      rw [hc]
      rfl
    · rcases k with _ | k'
      · have hc : copyState f t 1 = t := by
          funext i
          simp only [copyState]
          rw [if_neg (by omega : ¬ (1 ≤ i ∧ i + 1 ≤ 1))]
        refine ⟨trivial, ?_⟩
        simp only [shiftW]
        rw [hc]
        rfl
      · have hk1 : k' + 1 ≤ L := by omega
        have hkL : k' + 1 < L := by omega
        have hk'L : k' < L := by omega
        have hval : t k' = f k' := hag k' (by omega)
        have hword : shiftW f (k' + 2) hk
            = tAct ⟨k', hk'L⟩ (f k') ⟨k' + 1, hkL⟩ (f k') :: shiftW f (k' + 1) hk1 := rfl
        have hag' : ∀ (i : ℕ), i < k' + 1 → setAt t (k' + 1) (f k') i = f i := by
          intro i hi
          rw [setAt_of_ne (by omega : i ≠ k' + 1)]
          exact hag i (by omega)
        obtain ⟨ihv, ihrun⟩ := ih (k' + 1) (by omega) hk1 h (setAt t (k' + 1) (f k')) hag'
        rw [hword, run_cons, step2_tAct]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact mem_acts_track' hL hk'L hkL
        · show t k' = f k'
          exact hval
        · rw [step2_tAct]
          exact ihv
        · rw [ihrun]
          have hc : copyState f (setAt t (k' + 1) (f k')) (k' + 1) = copyState f t (k' + 2) := by
            funext i
            simp only [copyState]
            by_cases hi : i = k' + 1
            · subst hi
              rw [if_neg (by omega : ¬ (1 ≤ k' + 1 ∧ k' + 1 + 1 ≤ k' + 1)),
                if_pos (by omega : 1 ≤ k' + 1 ∧ k' + 1 + 1 ≤ k' + 2), setAt_same]
              rfl
            · rw [setAt_of_ne (by omega : i ≠ k' + 1)]
              have hcond : (1 ≤ i ∧ i + 1 ≤ k' + 1) ↔ (1 ≤ i ∧ i + 1 ≤ k' + 2) := by
                constructor
                · intro ⟨a, b⟩; exact ⟨a, by omega⟩
                · intro ⟨a, b⟩; exact ⟨a, by omega⟩
              exact if_congr hcond rfl rfl
          rw [hc]

/-! ## The blocks -/

def hubK (k : ℕ) : Fin 5 → Bool := if k = 0 then hubNone else hubAll

theorem hubK_zero : hubK 0 = hubNone := rfl
theorem hubK_pos {k : ℕ} (h : k ≠ 0) : hubK k = hubAll := by simp [hubK, h]

def block1 {L : ℕ} (hL : 0 < L) : List (Action (V L)) := W0.map (fun p => hAct p) ++ [emitP hL]

def blockEven {L : ℕ} (hL : 0 < L) (j : ℕ) (hjL : j ≤ L) : List (Action (V L)) :=
  H1.map (fun p => hAct p) ++ shiftW (patB (j-1)) j hjL ++ [emitM hL] ++ H2.map (fun p => hAct p)

def blockOdd {L : ℕ} (hL : 0 < L) (j : ℕ) (hjL : j ≤ L) : List (Action (V L)) :=
  shiftW (patB (j-1)) j hjL ++ [emitP hL]

def blockAt {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) : List (Action (V L)) :=
  if j = 1 then block1 hL
  else if j % 2 = 0 then blockEven hL j hjL
  else blockOdd hL j hjL

def planFrom {L : ℕ} (hL : 0 < L) : (k : ℕ) → k ≤ L → List (Action (V L))
  | 0, _ => []
  | (k+1), hk => planFrom hL k (by omega) ++ blockAt hL (k+1) (by omega) hk

def plan {L : ℕ} (hL : 0 < L) : List (Action (V L)) := planFrom hL L le_rfl

theorem patB0_even {j : ℕ} (h : j % 2 = 0) : patB j 0 = false := by
  simp [patB, h]

theorem patB0_odd {j : ℕ} (h : j % 2 ≠ 0) : patB j 0 = true := by
  have h1 : j % 2 = 1 := by omega
  simp [patB, h1]

theorem update_copy_Tn {j : ℕ} (hj : 1 ≤ j) :
    setAt (copyState (patB (j-1)) (Tn (j-1)) j) 0 (patB j 0) = Tn j := by
  funext i
  simp only [setAt, copyState, Tn]
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos rfl, if_pos (show 0 < j by omega)]
  · rw [if_neg h0]
    by_cases h1 : 1 ≤ i ∧ i + 1 ≤ j
    · rw [if_pos h1, if_pos (show i < j by omega)]
      simp only [patB]
      congr 1
      omega
    · rw [if_neg h1, if_neg (show ¬ i < j by omega), if_neg (show ¬ i < j - 1 by omega)]

theorem Tn_zero : Tn 0 = fun _ => false := by
  funext i
  simp [Tn]

theorem Tn_succ_self {j : ℕ} : Tn j j = false := by
  simp [Tn]

theorem hag_Tn {j : ℕ} : ∀ i < j, Tn (j-1) i = patB (j-1) i := by
  intro i hi
  simp only [Tn]
  by_cases h : i < j - 1
  · rw [if_pos h]
  · rw [if_neg h]
    have hh : i = j - 1 := by omega
    subst hh
    simp [patB]

theorem setAt_Tn0 : setAt (Tn 0) 0 true = Tn 1 := by
  funext i
  by_cases h : i = 0
  · subst h
    simp [setAt, Tn, patB]
  · have h1 : ¬ i < 1 := by omega
    simp [setAt, Tn, h, h1]

theorem block1_run {L : ℕ} (hL : 0 < L) :
    (engTask L hL).Valid (toSt2 (hubK 0, Tn 0)) (block1 hL) ∧
      run (toSt2 (hubK 0, Tn 0)) (block1 hL) = toSt2 (hubAll, Tn 1) := by
  rw [hubK_zero]
  obtain ⟨hWv, hWr⟩ := hubrun_valid hL W0 hubNone (Tn 0) W0_ok memW0
  obtain ⟨hEv, hEr⟩ := emitP_valid hL hubAll (Tn 0) hubAll_zero
  refine ⟨?_, ?_⟩
  · rw [block1]
    exact valid_append' _ _ _ _ hWv (by rw [hWr, W0_run]; exact hEv)
  · rw [block1, run_append, hWr, W0_run, hEr, setAt_Tn0]

theorem blockEven_run {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 2 ≤ j) (hjL : j ≤ L)
    (hev : j % 2 = 0) :
    (engTask L hL).Valid (toSt2 (hubK (j-1), Tn (j-1))) (blockEven hL j hjL) ∧
      run (toSt2 (hubK (j-1), Tn (j-1))) (blockEven hL j hjL) = toSt2 (hubAll, Tn j) := by
  rw [hubK_pos (by omega : j - 1 ≠ 0)]
  obtain ⟨h1v, h1r⟩ := hubrun_valid hL H1 hubAll (Tn (j-1)) H1_ok memH1
  obtain ⟨hsv, hsr⟩ := shiftW_valid hL (patB (j-1)) j hjL hubMid (Tn (j-1)) (fun i hi => hag_Tn (j := j) i hi)
  obtain ⟨h2v, h2r⟩ := emitM_valid hL hubMid (copyState (patB (j-1)) (Tn (j-1)) j) hubMid_three
  obtain ⟨h3v, h3r⟩ := hubrun_valid hL H2 hubMid
    (setAt (copyState (patB (j-1)) (Tn (j-1)) j) 0 false) H2_ok memH2
  have hup : setAt (copyState (patB (j-1)) (Tn (j-1)) j) 0 false = Tn j := by
    rw [← patB0_even hev]
    exact update_copy_Tn (by omega)
  have hv1 : (engTask L hL).Valid (toSt2 (hubAll, Tn (j-1)))
      (H1.map (fun p => hAct p) ++ shiftW (patB (j-1)) j hjL) :=
    valid_append' _ _ _ _ h1v (by rw [h1r, H1_run]; exact hsv)
  have hv2 : (engTask L hL).Valid (toSt2 (hubAll, Tn (j-1)))
      (H1.map (fun p => hAct p) ++ shiftW (patB (j-1)) j hjL ++ [emitM hL]) :=
    valid_append' _ _ _ _ hv1 (by rw [run_append, h1r, H1_run, hsr]; exact h2v)
  refine ⟨?_, ?_⟩
  · rw [blockEven]
    exact valid_append' _ _ _ _ hv2 (by rw [run_append, run_append, h1r, H1_run, hsr, h2r]; exact h3v)
  · rw [blockEven, run_append, run_append, run_append, h1r, H1_run, hsr, h2r, h3r, H2_run, hup]

theorem blockOdd_run {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 3 ≤ j) (hjL : j ≤ L)
    (hod : j % 2 ≠ 0) :
    (engTask L hL).Valid (toSt2 (hubK (j-1), Tn (j-1))) (blockOdd hL j hjL) ∧
      run (toSt2 (hubK (j-1), Tn (j-1))) (blockOdd hL j hjL) = toSt2 (hubAll, Tn j) := by
  rw [hubK_pos (by omega : j - 1 ≠ 0)]
  obtain ⟨hsv, hsr⟩ := shiftW_valid hL (patB (j-1)) j hjL hubAll (Tn (j-1)) (fun i hi => hag_Tn (j := j) i hi)
  obtain ⟨hEv, hEr⟩ := emitP_valid hL hubAll (copyState (patB (j-1)) (Tn (j-1)) j) hubAll_zero
  have hup : setAt (copyState (patB (j-1)) (Tn (j-1)) j) 0 true = Tn j := by
    rw [← patB0_odd hod]
    exact update_copy_Tn (by omega)
  refine ⟨?_, ?_⟩
  · rw [blockOdd]
    exact valid_append' _ _ _ _ hsv (by rw [hsr]; exact hEv)
  · rw [blockOdd, run_append, hsr, hEr, hup]

theorem blockAt_run {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) :
    (engTask L hL).Valid (toSt2 (hubK (j-1), Tn (j-1))) (blockAt hL j hj hjL) ∧
      run (toSt2 (hubK (j-1), Tn (j-1))) (blockAt hL j hj hjL) = toSt2 (hubAll, Tn j) := by
  unfold blockAt
  by_cases h1 : j = 1
  · subst h1
    exact block1_run hL
  · by_cases h2 : j % 2 = 0
    · rw [if_neg h1, if_pos h2]
      exact blockEven_run hL j (by omega) hjL h2
    · rw [if_neg h1, if_neg h2]
      exact blockOdd_run hL j (by omega) hjL h2

/-! ## The whole plan -/

theorem planFrom_run {L : ℕ} (hL : 0 < L) (k : ℕ) (hk : k ≤ L) :
    (engTask L hL).Valid (toSt2 (hubK 0, Tn 0)) (planFrom hL k hk) ∧
      run (toSt2 (hubK 0, Tn 0)) (planFrom hL k hk) = toSt2 (hubK k, Tn k) := by
  induction k with
  | zero => exact ⟨trivial, rfl⟩
  | succ k ih =>
      obtain ⟨ihv, ihr⟩ := ih (by omega : k ≤ L)
      obtain ⟨hbv, hbr⟩ := blockAt_run hL (k+1) (by omega) hk
      have hsplit : planFrom hL (k+1) hk
          = planFrom hL k (by omega) ++ blockAt hL (k+1) (by omega) hk := rfl
      refine ⟨?_, ?_⟩
      · rw [hsplit]
        exact valid_append' _ _ _ _ ihv (by rw [ihr]; exact hbv)
      · rw [hsplit, run_append, ihr]
        rw [show (k + 1) - 1 = k from by omega] at hbr
        exact hbr

theorem init_eq {L : ℕ} : toSt2 (hubK 0, Tn 0) = (fun _ : V L => false) := by
  funext v
  rcases v with i | j
  · rfl
  · show Tn 0 j.val = false
    simp [Tn]

theorem plan_valid {L : ℕ} (hL : 0 < L) : (engTask L hL).Valid (fun _ => false) (plan hL) := by
  rw [← init_eq]
  exact (planFrom_run hL L le_rfl).1

theorem plan_final {L : ℕ} (hL : 0 < L) :
    run (fun _ : V L => false) (plan hL) = toSt2 (hubAll, Tn L) := by
  rw [← init_eq]
  have h := (planFrom_run hL L le_rfl).2
  rw [hubK_pos (by omega : L ≠ 0)] at h
  exact h

theorem plan_goal {L : ℕ} (hL : 0 < L) :
    ∀ l ∈ (engTask L hL).goal, (run (fun _ : V L => false) (plan hL)).Sat l := by
  intro l hl
  rw [plan_final hL]
  simp only [engTask, Finset.mem_union, hubGoal, trackGoal, Finset.mem_image,
    Finset.mem_univ, true_and] at hl
  rcases hl with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show hubAll i = true
    rfl
  · show Tn L i.val = patB L i.val
    simp only [Tn]
    rw [if_pos i.isLt]

theorem engine_solves {L : ℕ} (hL : 0 < L) : (engTask L hL).Solves (plan hL) :=
  ⟨plan_valid hL, plan_goal hL⟩



theorem block1_len {L : ℕ} (hL : 0 < L) : (block1 hL).length = 16 := by
  rw [block1, List.length_append, List.length_singleton, List.length_map, W0_len]

theorem blockEven_len {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 2 ≤ j) (hjL : j ≤ L) :
    (blockEven hL j hjL).length = j + 20 := by
  rw [blockEven, List.length_append, List.length_append, List.length_append,
    List.length_singleton, List.length_map, List.length_map, H1_len, H2_len, shiftW_len]
  omega

theorem blockOdd_len {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 3 ≤ j) (hjL : j ≤ L) :
    (blockOdd hL j hjL).length = j := by
  rw [blockOdd, List.length_append, List.length_singleton, shiftW_len]
  omega

theorem blockAt_len {L : ℕ} (hL : 0 < L) (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) :
    (blockAt hL j hj hjL).length = if j = 1 then 16 else j + (if j % 2 = 0 then 20 else 0) := by
  unfold blockAt
  by_cases h1 : j = 1
  · subst h1
    rw [if_pos rfl, if_pos rfl]
    exact block1_len hL
  · by_cases h2 : j % 2 = 0
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      exact blockEven_len hL j (by omega) hjL
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      exact blockOdd_len hL j (by omega) hjL

/-- Length of the plan for `k` blocks. -/
def blen : ℕ → ℕ
  | 0 => 0
  | 1 => 16
  | (k+2) => blen (k+1) + (k+2) + (if (k+2) % 2 = 0 then 20 else 0)

theorem planFrom_len {L : ℕ} (hL : 0 < L) (k : ℕ) (hk : k ≤ L) :
    (planFrom hL k hk).length = blen k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rfl
    · rcases k with _ | k'
      · have hsplit : planFrom hL 1 hk = planFrom hL 0 (by omega) ++ blockAt hL 1 (by omega) hk := rfl
        rw [hsplit, List.length_append, blockAt_len, if_pos rfl]
        rfl
      · have hsplit : planFrom hL (k'+2) hk
            = planFrom hL (k'+1) (by omega) ++ blockAt hL (k'+2) (by omega) hk := rfl
        rw [hsplit, List.length_append, ih (k'+1) (by omega) (by omega), blockAt_len,
          if_neg (by omega : ¬ (k'+2 = 1)), ← Nat.add_assoc]
        rfl

theorem blen_step {k : ℕ} (hk : 1 ≤ k) :
    blen (k+1) = blen k + (k+1) + (if (k+1) % 2 = 0 then 20 else 0) := by
  rcases k with _ | k'
  · omega
  · rfl

theorem blen_pair (m : ℕ) :
    blen (2*m+1) = 2*m^2 + 23*m + 16 ∧ blen (2*m+2) = 2*m^2 + 25*m + 38 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have h3 : blen (2*m+3) = blen (2*m+2) + (2*m+3) + (if (2*m+3) % 2 = 0 then 20 else 0) := by
        have h := blen_step (k := 2*m+2) (by omega)
        rwa [show 2*m+2+1 = 2*m+3 from by ring] at h
      have h4 : blen (2*m+4) = blen (2*m+3) + (2*m+4) + (if (2*m+4) % 2 = 0 then 20 else 0) := by
        have h := blen_step (k := 2*m+3) (by omega)
        rwa [show 2*m+3+1 = 2*m+4 from by ring] at h
      have p3 : (2*m+3) % 2 ≠ 0 := by omega
      have p4 : (2*m+4) % 2 = 0 := by omega
      constructor
      · rw [show 2*(m+1)+1 = 2*m+3 from by ring, h3, if_neg p3, ih2]
        ring
      · rw [show 2*(m+1)+2 = 2*m+4 from by ring, h4, if_pos p4, h3, if_neg p3, ih2]
        ring

theorem blen_odd (m : ℕ) : blen (2*m+1) = 2*m^2 + 23*m + 16 := (blen_pair m).1

theorem blen_even {m : ℕ} (hm : 1 ≤ m) : blen (2*m) = 2*m^2 + 21*m + 15 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := (blen_pair m').2
  have e : 2*(m'+1) = 2*m'+2 := by ring
  rw [e, h]
  ring

theorem plan_len {L : ℕ} (hL : 0 < L) : (plan hL).length = blen L := planFrom_len hL L le_rfl

/-- **The engine family at every even `L = 2m`**: the plan has exactly `2m² + 21m + 15` steps. -/
theorem engine_len_even (m : ℕ) (hm : 1 ≤ m) (hL : 0 < 2*m) :
    (plan hL).length = 2*m^2 + 21*m + 15 := by
  rw [plan_len, blen_even hm]

/-- **The engine family at every odd `L = 2m+1`**: the plan has exactly `2m² + 23m + 16` steps. -/
theorem engine_len_odd (m : ℕ) (hL : 0 < 2*m+1) :
    (plan hL).length = 2*m^2 + 23*m + 16 := by
  rw [plan_len, blen_odd]

/-- In terms of the number of variables `n = 2m + 5` (odd): `n² + 11n - 50 = 2·|plan|`. -/
theorem engine_n_even (m : ℕ) (hm : 1 ≤ m) (hL : 0 < 2*m) :
    2 * (plan hL).length = (2*m+5)^2 + 11*(2*m+5) - 50 := by
  rw [engine_len_even m hm hL]
  ring_nf
  omega

/-- In terms of the number of variables `n = 2m + 6` (even): `n² + 11n - 70 = 2·|plan|`. -/
theorem engine_n_odd (m : ℕ) (hL : 0 < 2*m+1) :
    2 * (plan hL).length = (2*m+6)^2 + 11*(2*m+6) - 70 := by
  rw [engine_len_odd m hL]
  ring_nf
  omega

/-- **Headline.**  For every `L ≥ 1` the engine task on `n = 5 + L` variables is solved by the
explicit plan `plan`, whose length is the quadratic `2m² + 21m + 15` (`L = 2m`) or
`2m² + 23m + 16` (`L = 2m+1`). -/
theorem engine_headline (L : ℕ) (hL : 0 < L) :
    (engTask L hL).Solves (plan hL) ∧
      ∃ b : ℕ, (plan hL).length = b ∧ b ≤ 2*L^2 + 23*L + 16 := by
  refine ⟨engine_solves hL, (plan hL).length, rfl, ?_⟩
  rw [plan_len]
  have h1 : ∀ k, blen k ≤ 2*k^2 + 23*k + 16 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | k
      · simp [blen]
      · rcases k with _ | k'
        · simp [blen]
        · have hstep : blen (k'+2) = blen (k'+1) + (k'+2) + (if (k'+2) % 2 = 0 then 20 else 0) := rfl
          have ih1 : blen (k'+1) ≤ 2*(k'+1)^2 + 23*(k'+1) + 16 := ih (k'+1) (by omega)
          have hif : (if (k'+2) % 2 = 0 then 20 else 0) ≤ 20 := by split <;> omega
          rw [hstep]
          nlinarith
  exact h1 L


/-! ## Numeric cross-checks against the BFS values of `engine.py` (sanity, not proofs) -/

#eval (blen 1, blen 2, blen 3, blen 4, blen 5, blen 6, blen 7, blen 8, blen 9)
#eval ((plan (L := 1) (by decide)).length, (plan (L := 2) (by decide)).length,
       (plan (L := 3) (by decide)).length, (plan (L := 4) (by decide)).length,
       (plan (L := 5) (by decide)).length, (plan (L := 6) (by decide)).length)

/-! ## Axiom audit -/

#print axioms M10Engine.engine_solves
#print axioms M10Engine.engine_len_even
#print axioms M10Engine.engine_len_odd
#print axioms M10Engine.engine_n_even
#print axioms M10Engine.engine_n_odd
#print axioms M10Engine.engine_headline

end M10Engine
end Strips11
