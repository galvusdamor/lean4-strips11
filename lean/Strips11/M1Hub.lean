/-
  PART 1 of the engine profile law: the hub-table potential (swarm smw9w3cld, member m1).

  For the engine family `M10Engine.engTask` (n = 5 + L, track length L): any hub trajectory
  from `hubNone` to `hubAll` which realises the alternating emitter pattern
  (emitP, emitM, emitP, ...) of length L writes hub cell `Sum.inl 4` at least
  7 + 8*(L/2) times.  Table argument over the 32 hub states; no search; all L.
-/
import Mathlib
import Strips11.EngineFamily

set_option maxRecDepth 100000

namespace Strips11
namespace M1Hub

open M10Engine

abbrev Hub := Fin 5 → Bool

/-- Bit encoding of a hub state. -/
def henc (h : Hub) : ℕ :=
  (if h 0 then 1 else 0) + (if h 1 then 2 else 0) + (if h 2 then 4 else 0) +
  (if h 3 then 8 else 0) + (if h 4 then 16 else 0)

/-- Potential table `a`: hub-only distance to `hubAll` (capped on states from which it is
unreachable). -/
def aT (h : Hub) : ℕ := match henc h with
  | 0 => 7 | 2 => 5 | 3 => 0 | 6 => 5 | 7 => 0 | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 1
  | 14 => 5 | 15 => 1 | 16 => 6 | 18 => 6 | 20 => 0 | 21 => 0 | 22 => 4 | 23 => 0
  | 24 => 2 | 25 => 2 | 26 => 4 | 27 => 2 | 28 => 0 | 29 => 0 | 30 => 4 | 31 => 0
  | _ => 7

/-- Potential table `b`: cost with one outstanding `emitM` requirement. -/
def bT (h : Hub) : ℕ := match henc h with
  | 0 => 7 | 1 => 11 | 2 => 5 | 3 => 0 | 4 => 11 | 5 => 11 | 6 => 5 | 7 => 0
  | 8 => 7 | 9 => 11 | 10 => 7 | 11 => 9 | 12 => 11 | 13 => 11 | 14 => 9 | 15 => 9
  | 16 => 6 | 17 => 10 | 18 => 6 | 19 => 10 | 20 => 0 | 21 => 0 | 22 => 4 | 23 => 0
  | 24 => 6 | 25 => 10 | 26 => 8 | 27 => 10 | 28 => 0 | 29 => 0 | 30 => 8 | _ => 8

/-- States satisfying both emitter gates (`hub0 = true`, `hub3 = false`): arbitrarily many
emitter requirements can be discharged there without moving the hub. -/
def freeB (h : Hub) : Bool :=
  henc h = 3 || henc h = 7 || henc h = 20 || henc h = 21 || henc h = 23 || henc h = 28 ||
  henc h = 29

/-- The closed set `{1,4,5,12,13,17,19}`, from which `hubAll` is unreachable. -/
def deadB (h : Hub) : Bool := (667698 >>> henc h) &&& 1 = 1

/-- Is the hub action applicable at `h`? -/
def appB (h : Hub) (a : HA) : Bool := h a.pi == a.pv

/-- Cost of a hub action: 1 if it writes hub cell 4, else 0. -/
def wt (a : HA) : ℕ := if a.ei = 4 then 1 else 0

/-- Gate requirement `s = 0`: `emitP` (needs `hub0 = true`); `s = 1`: `emitM` (needs `hub3 = false`). -/
def gateOK (h : Hub) (s : ℕ) : Bool := if s = 0 then h 0 else !(h 3)

/-- The other gate. -/
def flip (s : ℕ) : ℕ := if s = 0 then 1 else 0

/-- The potential: `m` emitter requirements outstanding, the next one being gate `s`. -/
def Psi (h : Hub) (m s : ℕ) : ℕ :=
  if freeB h then aT h
  else if s = 0 then aT h + 8 * (m / 2)
  else if m = 0 then aT h
  else bT h + 8 * ((m - 1) / 2)

/-- Greedy discharge of emitter requirements at hub state `h`. -/
def advM (h : Hub) : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0, s)
  | (m + 1), s => if gateOK h s then advM h m (flip s) else (m + 1, s)

/-- The phase reached by running the hub word `l` from `h`, discharging at every state. -/
def phGo (h : Hub) : List HA → ℕ → ℕ → ℕ × ℕ
  | [], m, s => advM h m s
  | a :: l, m, s => phGo (hstep h a) l (advM h m s).1 (advM h m s).2

/-- Total hub-4 write count of a hub word. -/
def hcost (l : List HA) : ℕ := (l.map wt).sum

/-! ## Reading the potential -/

theorem Psi_free (h : Hub) (m s : ℕ) (hf : freeB h = true) : Psi h m s = aT h := by
  simp [Psi, hf]

theorem Psi_g0 (h : Hub) (m : ℕ) (hf : freeB h = false) : Psi h m 0 = aT h + 8 * (m / 2) := by
  simp [Psi, hf]

theorem Psi_g1_zero (h : Hub) (hf : freeB h = false) : Psi h 0 1 = aT h := by
  simp [Psi, hf]

theorem Psi_g1_pos (h : Hub) (m : ℕ) (hf : freeB h = false) (hm : m ≠ 0) :
    Psi h m 1 = bT h + 8 * ((m - 1) / 2) := by
  simp [Psi, hf, hm]

/-! ## The finite table facts (all by evaluation over the 32 hub states) -/

theorem aT_none : aT hubNone = 7 := by decide

theorem aT_all : aT hubAll = 0 := by decide

theorem free_none : freeB hubNone = false := by decide

theorem free_all : freeB hubAll = false := by decide

theorem dead_all : deadB hubAll = false := by decide

theorem flip_zero : flip 0 = 1 := by decide

theorem flip_one : flip 1 = 0 := by decide

theorem flip_le : ∀ s ≤ 1, flip s ≤ 1 := by decide

/-- `aT` is a subsolution of the hub-only problem. -/
theorem a_step : ∀ (h : Hub) (a : HA), a ∈ hubList → appB h a = true →
    aT h ≤ wt a + aT (hstep h a) := by decide

/-- Same for `bT`. -/
theorem b_step : ∀ (h : Hub) (a : HA), a ∈ hubList → appB h a = true → freeB h = false →
    bT h ≤ wt a + bT (hstep h a) := by decide

/-- From a free state the `bT` bound suffices as well. -/
theorem free_b_step : ∀ (h : Hub) (a : HA), a ∈ hubList → appB h a = true → freeB h = true →
    aT h ≤ wt a + bT (hstep h a) := by decide

/-- No applicable move takes a live non-free state to a free one. -/
theorem nofree : ∀ (h : Hub) (a : HA), a ∈ hubList → appB h a = true → deadB h = false →
    freeB h = false → freeB (hstep h a) = false := by decide

/-- At an `emitP`-gate state (live, non-free) one more `emitM` costs 8. -/
theorem gateP : ∀ (h : Hub), deadB h = false → freeB h = false → h 0 = true →
    aT h + 8 ≤ bT h := by decide

/-- At an `emitM`-gate state (live, non-free) the `bT` table is dominated by `aT`. -/
theorem gateM : ∀ (h : Hub), deadB h = false → freeB h = false → h 3 = false →
    bT h ≤ aT h := by decide

/-- The dead set is closed under applicable hub moves. -/
theorem dead_closed : ∀ (h : Hub) (a : HA), a ∈ hubList → appB h a = true →
    deadB h = true → deadB (hstep h a) = true := by decide

/-- Arithmetic: dropping two requirements lowers `m/2` by at most one. -/
theorem div2_drop (m : ℕ) (hm : 2 ≤ m) : m / 2 ≤ (m - 2) / 2 + 1 := by
  have h : m = (m - 2) + 2 := by omega
  nth_rewrite 1 [h]
  rw [Nat.add_div_right _ (by norm_num : (0:ℕ) < 2)]

/-! ## The one-step inequalities -/

/-- Discharging one emitter requirement at a gate state does not decrease the potential. -/
theorem Psi_disch (h : Hub) (m s : ℕ) (hl : deadB h = false) (hm : 1 ≤ m) (hs : s ≤ 1)
    (hg : gateOK h s = true) : Psi h m s ≤ Psi h (m - 1) (flip s) := by
  by_cases hf : freeB h = true
  · rw [Psi_free h m s hf, Psi_free h (m - 1) (flip s) hf]
  · have hff : freeB h = false := by rwa [Bool.eq_false_iff]
    interval_cases s
    · rw [Psi_g0 h m hff, flip_zero]
      by_cases hm1 : m = 1
      · subst hm1; rw [Psi_g1_zero h hff]; simp
      · have hm2 : 2 ≤ m := by omega
        have hne : m - 1 ≠ 0 := by omega
        rw [Psi_g1_pos h (m - 1) hff hne]
        have hb := gateP h hl hff (by simpa [gateOK] using hg)
        have hd := div2_drop m hm2
        have he : m - 1 - 1 = m - 2 := by omega
        rw [he]
        omega
    · rw [Psi_g1_pos h m hff (by omega), flip_one]
      have hb := gateM h hl hff (by simpa [gateOK] using hg)
      rw [Psi_g0 h (m - 1) hff]
      omega

/-- The step inequality: moving the hub costs at most the potential difference. -/
theorem Psi_step (h : Hub) (m s : ℕ) (a : HA) (hmem : a ∈ hubList) (hl : deadB h = false)
    (ha : appB h a = true) (hs : s ≤ 1) :
    Psi h m s ≤ wt a + Psi (hstep h a) m s := by
  have hA := a_step h a hmem ha
  by_cases hf : freeB h = true
  · rw [Psi_free h m s hf]
    by_cases hf' : freeB (hstep h a) = true
    · rw [Psi_free (hstep h a) m s hf']; omega
    · have hf'f : freeB (hstep h a) = false := by rwa [Bool.eq_false_iff]
      have hB := free_b_step h a hmem ha hf
      interval_cases s
      · rw [Psi_g0 _ m hf'f]; omega
      · by_cases hm : m = 0
        · subst hm; rw [Psi_g1_zero _ hf'f]; omega
        · rw [Psi_g1_pos _ m hf'f hm]; omega
  · have hff : freeB h = false := by rwa [Bool.eq_false_iff]
    have hnf : freeB (hstep h a) = false := nofree h a hmem ha hl hff
    have hB := b_step h a hmem ha hff
    interval_cases s
    · rw [Psi_g0 h m hff, Psi_g0 (hstep h a) m hnf]; omega
    · by_cases hm : m = 0
      · subst hm
        rw [Psi_g1_zero h hff, Psi_g1_zero (hstep h a) hnf]; omega
      · rw [Psi_g1_pos h m hff hm, Psi_g1_pos (hstep h a) m hnf hm]; omega

/-- Repeating the discharge keeps the potential below its value at the reduced phase. -/
theorem advM_correct (h : Hub) (hl : deadB h = false) :
    ∀ (m s : ℕ), s ≤ 1 → Psi h m s ≤ Psi h (advM h m s).1 (advM h m s).2 := by
  intro m
  induction m with
  | zero => intro s hs; simp [advM]
  | succ k ih =>
    intro s hs
    rw [advM]
    by_cases hg : gateOK h s = true
    · rw [if_pos hg]
      exact le_trans (Psi_disch h (k + 1) s hl (by omega) hs hg) (ih (flip s) (flip_le s hs))
    · rw [if_neg hg]


/-- The gate index stays `0` or `1`. -/
theorem advM_snd_le (h : Hub) : ∀ (m s : ℕ), s ≤ 1 → (advM h m s).2 ≤ 1
  | 0, s, hs => hs
  | (m + 1), s, hs => by
      rw [advM]
      by_cases hg : gateOK h s = true
      · rw [if_pos hg]
        exact advM_snd_le h m (flip s) (flip_le s hs)
      · rw [if_neg hg]
        exact hs

/-! ## Walks inside the dead set -/

/-- A hub word starting in the dead set stays there. -/
theorem dead_stays : ∀ (l : List HA) (h : Hub), (∀ a ∈ l, a ∈ hubList) → HOk h l →
    deadB h = true → deadB (hrun h l) = true
  | [], h, _, _, hd => by simpa [hrun] using hd
  | a :: l, h, hmem, hok, hd => by
      obtain ⟨happ', hok'⟩ := hok
      have happ : appB h a = true := by simpa [appB] using happ'
      have hmem' : ∀ b ∈ l, b ∈ hubList := fun b hb => hmem b (List.mem_cons_of_mem a hb)
      have hmem0 : a ∈ hubList := hmem a ((by simp : a ∈ a :: l))
      exact dead_stays l (hstep h a) hmem' hok' (dead_closed h a hmem0 happ hd)

/-- No hub word from a dead state reaches `hubAll`. -/
theorem dead_not_goal (h : Hub) (hd : deadB h = true) (l : List HA)
    (hmem : ∀ a ∈ l, a ∈ hubList) (hok : HOk h l) : hrun h l ≠ hubAll := by
  intro hend
  have h1 := dead_stays l h hmem hok hd
  rw [hend] at h1
  have h2 : deadB hubAll = false := dead_all
  rw [h2] at h1
  exact Bool.noConfusion h1

/-- The potential at the goal with no requirements outstanding vanishes. -/
theorem Psi_end (s : ℕ) (hs : s ≤ 1) : Psi hubAll 0 s = 0 := by
  interval_cases s
  · rw [Psi_g0 _ 0 free_all, aT_all]
  · rw [Psi_g1_zero _ free_all, aT_all]

/-! ## The walk bound -/

/-- Along any hub word from `h` that ends at `hubAll`, the potential decreases by at most the
hub-4 write count, provided the phase at `h` is reduced (`m`, `s`). -/
theorem walk_lower : ∀ (l : List HA) (h : Hub), (∀ a ∈ l, a ∈ hubList) → HOk h l →
    hrun h l = hubAll → deadB h = false → ∀ (m s : ℕ), s ≤ 1 →
    Psi h m s ≤ hcost l + Psi (hrun h l) (phGo h l m s).1 (phGo h l m s).2
  | [], h, _, _, _, hd, m, s, hs => by
      have := advM_correct h hd m s hs
      simpa [phGo, hcost, hrun] using this
  | a :: l, h, hmem, hok, hend, hd, m, s, hs => by
      obtain ⟨happ', hok'⟩ := hok
      have happ : appB h a = true := by simpa [appB] using happ'
      have hmem0 : a ∈ hubList := hmem a ((by simp : a ∈ a :: l))
      have hmem' : ∀ b ∈ l, b ∈ hubList := fun b hb => hmem b (List.mem_cons_of_mem a hb)
      have hend' : hrun (hstep h a) l = hubAll := hend
      have hdn : deadB (hstep h a) = false := by
        by_contra hc
        have ht : deadB (hstep h a) = true := by simpa using hc
        exact dead_not_goal (hstep h a) ht l hmem' hok' hend'
      have hsp : (advM h m s).2 ≤ 1 := advM_snd_le h m s hs
      have h2 : Psi h m s ≤ Psi h (advM h m s).1 (advM h m s).2 := advM_correct h hd m s hs
      have h1 : Psi h (advM h m s).1 (advM h m s).2 ≤
          wt a + Psi (hstep h a) (advM h m s).1 (advM h m s).2 :=
        Psi_step h (advM h m s).1 (advM h m s).2 a hmem0 hd happ hsp
      have h3 := walk_lower l (hstep h a) hmem' hok' hend' hdn (advM h m s).1 (advM h m s).2 hsp
      have key : Psi h m s ≤ wt a + (hcost l + Psi (hrun (hstep h a) l)
            (phGo (hstep h a) l (advM h m s).1 (advM h m s).2).1
            (phGo (hstep h a) l (advM h m s).1 (advM h m s).2).2) := by omega
      have hfin : wt a + (hcost l + Psi (hrun (hstep h a) l)
            (phGo (hstep h a) l (advM h m s).1 (advM h m s).2).1
            (phGo (hstep h a) l (advM h m s).1 (advM h m s).2).2)
          = hcost (a :: l) + Psi (hrun h (a :: l)) (phGo h (a :: l) m s).1
              (phGo h (a :: l) m s).2 := by
        simp only [hcost, phGo, hrun, List.map_cons, List.sum_cons]
        omega
      rw [hfin] at key
      exact key


/-- **PART 1** (the hub table, all `L`).  Any hub trajectory that starts at `hubNone`, ends at
`hubAll`, and discharges the whole alternating emitter pattern (`emitP, emitM, emitP, ...`) of
length `L` writes hub cell 4 at least `7 + 8*(L/2)` times. -/
theorem hub_lower (l : List HA) (hmem : ∀ a ∈ l, a ∈ hubList) (hok : HOk hubNone l)
    (hend : hrun hubNone l = hubAll) (L : ℕ) (hs : (phGo hubNone l L 0).2 ≤ 1)
    (hph : (phGo hubNone l L 0).1 = 0) :
    7 + 8 * (L / 2) ≤ hcost l := by
  have hw := walk_lower l hubNone hmem hok hend (by decide : deadB hubNone = false) L 0
    (by decide : (0 : ℕ) ≤ 1)
  rw [hend, hph, Psi_end (phGo hubNone l L 0).2 hs] at hw
  have hL : Psi hubNone L 0 = 7 + 8 * (L / 2) := by
    rw [Psi_g0 hubNone L free_none, aT_none]
  rw [hL] at hw
  omega

/-! ## Audit lines (in-file, as required) -/

#print axioms M1Hub.aT_none
#print axioms M1Hub.a_step
#print axioms M1Hub.b_step
#print axioms M1Hub.nofree
#print axioms M1Hub.gateP
#print axioms M1Hub.gateM
#print axioms M1Hub.dead_closed
#print axioms M1Hub.Psi_disch
#print axioms M1Hub.Psi_step
#print axioms M1Hub.advM_correct
#print axioms M1Hub.dead_stays
#print axioms M1Hub.dead_not_goal
#print axioms M1Hub.walk_lower
#print axioms M1Hub.hub_lower

end M1Hub
end Strips11
