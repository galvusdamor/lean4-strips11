/-
  A SELF-CONTAINED machine-checked certificate for the Path6 witness run, and the death of the
  "separation" idea (swarm smw3zfbu4, member m12).

  `INTUITIONS.md` §4 proposed: "a revisit of `v` by token `t` is separated from `t`'s previous visit
  by a write of `v` by another token", and every charging scheme in this project's dead-route table
  that used a linear resource rested on it.  It is FALSE, and the mechanism is a SELF-RETURN: the
  token leaves `v`, `v` stays FREE the whole time, and the same token comes back -- so there is no
  other write of `v` to charge to, and no split is consumed either.

  Machine-checked here, all by `decide` on concrete data (no imports, hence no axioms at all):
  the optimal `Path6` labelled run -- 39 steps, ONE-token start `{x5 = 0}`, goal values reached,
  21 distinct (token,variable) incidences, excess `39 - 21 = 18`, **19 returning moves of which 4
  are self-returns**.  So `excess = #(separated returns) + #(self-returns) - k0` with a self term
  that is not a bounded correction.

  Exhaustive companion (member's `ex4.py`, `sep_only=True`, 0-1 Dijkstra over labelled
  configurations): on `Path6` there is NO legal run at all in which every return is separated, and on
  the engine the separated-only optimum is 16 at `n = 7` (14 unrestricted) and 15 at `n = 8` (14).
  So any proof must also charge single-token closed walks, for which "splits + variables" is not a
  resource.

  The declarations are in `Strips11.M12Sep` and are INDEPENDENT of the tree's framework on purpose:
  this is a second implementation, so the numbers are certified without trusting `Laps.lean`.
-/
namespace Strips11
namespace M12Sep

/-- `(pre.var, pre.val, eff.var, eff.val)` -/
abbrev Act := Nat × Bool × Nat × Bool
/-- `(action, isSplit)` -/
abbrev Step := Act × Bool
/-- A labelling: list of `(variable, value, token label)`. -/
abbrev Lab := List (Nat × Bool × Nat)

def pv (a : Act) : Nat := a.1
def pb (a : Act) : Bool := a.2.1
def ev (a : Act) : Nat := a.2.2.1
def eb (a : Act) : Bool := a.2.2.2

def get? (L : Lab) (v : Nat) : Option (Bool × Nat) :=
  (L.find? (fun e => e.1 == v)).map (fun e => (e.2.1, e.2.2))

def erase (L : Lab) (v : Nat) : Lab := L.filter (fun e => e.1 != v)

def lastOf (last : List (Nat × Nat)) (v : Nat) : Option Nat :=
  (last.find? (fun p => p.1 == v)).map (fun p => p.2)

def updLast (last : List (Nat × Nat)) (v : Nat) (t : Nat) : List (Nat × Nat) :=
  (v, t) :: last.filter (fun p => p.1 != v)

def dedupAux (acc : List (Nat × Nat)) : List (Nat × Nat) → List (Nat × Nat)
  | [] => acc
  | x :: xs => dedupAux (if acc.elem x then acc else x :: acc) xs

def dedup (l : List (Nat × Nat)) : List (Nat × Nat) := dedupAux [] l

/-- Replay state: labelling, `(token, variable)` incidences seen, last occupant of every
variable, next fresh label, and the two counters. -/
structure St where
  lab : Lab
  vis : List (Nat × Nat)
  last : List (Nat × Nat)
  nxt : Nat
  rets : Nat
  selfs : Nat

def St.step (s : St) (a : Act) (sp : Bool) : Option St :=
  match get? s.lab (pv a) with
  | none => none
  | some p =>
    if p.1 != pb a then none
    else if sp then
      match get? s.lab (ev a) with
      | some _ => none
      | none =>
        some { lab := (ev a, eb a, s.nxt) :: s.lab
               vis := (s.nxt, ev a) :: s.vis
               last := updLast s.last (ev a) s.nxt
               nxt := s.nxt + 1, rets := s.rets, selfs := s.selfs }
    else
      match get? s.lab (ev a) with
      | some _ =>
        if pv a == ev a then
          some { lab := (ev a, eb a, p.2) :: erase s.lab (pv a)
                 vis := (p.2, ev a) :: s.vis
                 last := updLast s.last (ev a) p.2
                 nxt := s.nxt, rets := s.rets + 1, selfs := s.selfs + 1 }
        else none
      | none =>
        some { lab := (ev a, eb a, p.2) :: erase s.lab (pv a)
               vis := (p.2, ev a) :: s.vis
               last := updLast s.last (ev a) p.2
               nxt := s.nxt
               rets := s.rets + (if s.vis.elem (p.2, ev a) then 1 else 0)
               selfs := s.selfs + (if lastOf s.last (ev a) == some p.2 then 1 else 0) }

def replay (s : St) : List Step → Option St
  | [] => some s
  | (a, sp) :: rest =>
      match St.step s a sp with
      | none => none
      | some s' => replay s' rest

/-- The run: 39 steps, `true` = SPLIT. -/
def run : List Step := [
  ((5,false,0,true),false),
  ((0,true,4,true),false),
  ((4,true,2,true),false),
  ((2,true,1,true),true),
  ((1,true,3,true),false),
  ((3,true,5,true),false),
  ((2,true,0,false),false),
  ((0,false,3,false),false),
  ((3,false,1,false),false),
  ((1,false,2,false),false),
  ((2,false,4,false),false),
  ((5,true,2,true),true),
  ((2,true,1,true),false),
  ((1,true,3,true),false),
  ((4,false,2,false),false),
  ((2,false,1,false),false),
  ((5,true,2,true),false),
  ((2,true,4,true),false),
  ((4,true,5,false),false),
  ((5,false,0,true),false),
  ((3,true,5,true),false),
  ((1,false,2,false),false),
  ((2,false,4,false),false),
  ((5,true,2,true),false),
  ((2,true,1,true),false),
  ((4,false,2,false),false),
  ((0,true,4,true),false),
  ((4,true,5,false),false),
  ((2,false,4,false),false),
  ((1,true,2,true),true),
  ((2,true,0,false),false),
  ((0,false,3,false),false),
  ((4,false,2,false),false),
  ((5,false,0,true),false),
  ((0,true,4,true),false),
  ((3,false,0,false),false),
  ((1,true,3,true),true),
  ((3,true,5,true),false),
  ((0,false,3,false),false)
]

/-- The start labelling: one token at `x5 = 0`, labelled 1. -/
def start : St :=
  { lab := [(5,false,1)], vis := [(1,5)],
    last := [(5,1)], nxt := 2, rets := 0, selfs := 0 }

/-- The goal values. -/
def goalLab : Lab := [(1,true,1), (2,false,2), (3,false,3), (4,true,4), (5,true,5)]

def valsOf (L : Lab) (v : Nat) : Option Bool := (get? L v).map (fun p => p.1)

def sameVals (A B : Lab) : Bool :=
  (List.range 6).all (fun v => valsOf A v == valsOf B v)

/-- Read a counter out of the replay. -/
def out (f : St → Nat) : Nat :=
  match replay start run with
  | none => 0
  | some s => f s

theorem legal : (replay start run).isSome = true := by decide

/-- The run ends on the goal values. -/
theorem goal : (replay start run).map (fun s => sameVals s.lab goalLab) = some true := by decide

/-- 19 returning moves. -/
theorem rets : out (fun s => s.rets) = 19 := by decide

/-- **4 of them are self-returns.** -/
theorem selfs : out (fun s => s.selfs) = 4 := by decide

/-- 21 distinct `(token, variable)` incidences, hence excess `39 - 21 = 18`. -/
theorem excess : (39 : Nat) - out (fun s => (dedup s.vis).length) = 18 := by decide

theorem summary : (out (fun s => s.rets), out (fun s => s.selfs),
    out (fun s => (dedup s.vis).length)) = (19, 4, 21) := by decide

end M12Sep
end Strips11
