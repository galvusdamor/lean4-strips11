import Strips11.Bellman
import Strips11.SCCReduction

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Strips11
namespace M9Cert

open Witness

local instance : Fintype (Action (Fin 9)) :=
  Fintype.ofEquiv (Lit (Fin 9) × Lit (Fin 9))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The total goal: one literal per variable. -/
def goalL : List (Lit (Fin 9)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨4, false⟩, ⟨5, false⟩, ⟨6, true⟩, ⟨7, true⟩, ⟨8, false⟩]

/-- The 30 actions. -/
def actL : List (Action (Fin 9)) := [
  ⟨⟨0, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, false⟩, ⟨8, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨8, false⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨3, false⟩, ⟨6, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨3, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨7, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, true⟩, ⟨4, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨5, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨6, true⟩, ⟨3, true⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨6, true⟩, ⟨6, true⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩,
  ⟨⟨7, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨8, false⟩, ⟨0, false⟩⟩,
  ⟨⟨8, false⟩, ⟨2, false⟩⟩,
  ⟨⟨8, false⟩, ⟨8, false⟩⟩,
  ⟨⟨8, true⟩, ⟨0, true⟩⟩
  ]

/-- The task: all-false start, total goal, 30 actions. -/
def T : Task (Fin 9) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 9)) : ℕ := ∑ v : Fin 9, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 9)) : encv s < 512 := by
  have h : ∀ t : State (Fin 9), encv t < 512 := by decide
  exact h s

def enc (s : State (Fin 9)) : Fin 512 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state (`1000` if there is none).

`rho` is a balanced binary decision tree over the `512` codes, so one evaluation costs `log2`
steps, not `512` (a flat `match` at this size makes the kernel evaluations OOM). -/
def rhoN_512 (_ : ℕ) : ℕ := 62
def rhoN_513 (_ : ℕ) : ℕ := 49
def rhoN_256 (i : ℕ) : ℕ := if i < 1 then rhoN_512 i else rhoN_513 i
def rhoN_514 (_ : ℕ) : ℕ := 45
def rhoN_515 (_ : ℕ) : ℕ := 32
def rhoN_257 (i : ℕ) : ℕ := if i < 3 then rhoN_514 i else rhoN_515 i
def rhoN_128 (i : ℕ) : ℕ := if i < 2 then rhoN_256 i else rhoN_257 i
def rhoN_516 (_ : ℕ) : ℕ := 53
def rhoN_517 (_ : ℕ) : ℕ := 40
def rhoN_258 (i : ℕ) : ℕ := if i < 5 then rhoN_516 i else rhoN_517 i
def rhoN_518 (_ : ℕ) : ℕ := 36
def rhoN_519 (_ : ℕ) : ℕ := 23
def rhoN_259 (i : ℕ) : ℕ := if i < 7 then rhoN_518 i else rhoN_519 i
def rhoN_129 (i : ℕ) : ℕ := if i < 6 then rhoN_258 i else rhoN_259 i
def rhoN_64 (i : ℕ) : ℕ := if i < 4 then rhoN_128 i else rhoN_129 i
def rhoN_520 (_ : ℕ) : ℕ := 55
def rhoN_521 (_ : ℕ) : ℕ := 42
def rhoN_260 (i : ℕ) : ℕ := if i < 9 then rhoN_520 i else rhoN_521 i
def rhoN_522 (_ : ℕ) : ℕ := 38
def rhoN_523 (_ : ℕ) : ℕ := 25
def rhoN_261 (i : ℕ) : ℕ := if i < 11 then rhoN_522 i else rhoN_523 i
def rhoN_130 (i : ℕ) : ℕ := if i < 10 then rhoN_260 i else rhoN_261 i
def rhoN_524 (_ : ℕ) : ℕ := 54
def rhoN_525 (_ : ℕ) : ℕ := 41
def rhoN_262 (i : ℕ) : ℕ := if i < 13 then rhoN_524 i else rhoN_525 i
def rhoN_526 (_ : ℕ) : ℕ := 37
def rhoN_527 (_ : ℕ) : ℕ := 24
def rhoN_263 (i : ℕ) : ℕ := if i < 15 then rhoN_526 i else rhoN_527 i
def rhoN_131 (i : ℕ) : ℕ := if i < 14 then rhoN_262 i else rhoN_263 i
def rhoN_65 (i : ℕ) : ℕ := if i < 12 then rhoN_130 i else rhoN_131 i
def rhoN_32 (i : ℕ) : ℕ := if i < 8 then rhoN_64 i else rhoN_65 i
def rhoN_528 (_ : ℕ) : ℕ := 47
def rhoN_529 (_ : ℕ) : ℕ := 48
def rhoN_264 (i : ℕ) : ℕ := if i < 17 then rhoN_528 i else rhoN_529 i
def rhoN_530 (_ : ℕ) : ℕ := 46
def rhoN_531 (_ : ℕ) : ℕ := 47
def rhoN_265 (i : ℕ) : ℕ := if i < 19 then rhoN_530 i else rhoN_531 i
def rhoN_132 (i : ℕ) : ℕ := if i < 18 then rhoN_264 i else rhoN_265 i
def rhoN_532 (_ : ℕ) : ℕ := 38
def rhoN_533 (_ : ℕ) : ℕ := 39
def rhoN_266 (i : ℕ) : ℕ := if i < 21 then rhoN_532 i else rhoN_533 i
def rhoN_534 (_ : ℕ) : ℕ := 37
def rhoN_535 (_ : ℕ) : ℕ := 38
def rhoN_267 (i : ℕ) : ℕ := if i < 23 then rhoN_534 i else rhoN_535 i
def rhoN_133 (i : ℕ) : ℕ := if i < 22 then rhoN_266 i else rhoN_267 i
def rhoN_66 (i : ℕ) : ℕ := if i < 20 then rhoN_132 i else rhoN_133 i
def rhoN_536 (_ : ℕ) : ℕ := 40
def rhoN_537 (_ : ℕ) : ℕ := 41
def rhoN_268 (i : ℕ) : ℕ := if i < 25 then rhoN_536 i else rhoN_537 i
def rhoN_538 (_ : ℕ) : ℕ := 39
def rhoN_539 (_ : ℕ) : ℕ := 40
def rhoN_269 (i : ℕ) : ℕ := if i < 27 then rhoN_538 i else rhoN_539 i
def rhoN_134 (i : ℕ) : ℕ := if i < 26 then rhoN_268 i else rhoN_269 i
def rhoN_540 (_ : ℕ) : ℕ := 39
def rhoN_541 (_ : ℕ) : ℕ := 40
def rhoN_270 (i : ℕ) : ℕ := if i < 29 then rhoN_540 i else rhoN_541 i
def rhoN_542 (_ : ℕ) : ℕ := 38
def rhoN_543 (_ : ℕ) : ℕ := 39
def rhoN_271 (i : ℕ) : ℕ := if i < 31 then rhoN_542 i else rhoN_543 i
def rhoN_135 (i : ℕ) : ℕ := if i < 30 then rhoN_270 i else rhoN_271 i
def rhoN_67 (i : ℕ) : ℕ := if i < 28 then rhoN_134 i else rhoN_135 i
def rhoN_33 (i : ℕ) : ℕ := if i < 24 then rhoN_66 i else rhoN_67 i
def rhoN_16 (i : ℕ) : ℕ := if i < 16 then rhoN_32 i else rhoN_33 i
def rhoN_544 (_ : ℕ) : ℕ := 59
def rhoN_545 (_ : ℕ) : ℕ := 46
def rhoN_272 (i : ℕ) : ℕ := if i < 33 then rhoN_544 i else rhoN_545 i
def rhoN_546 (_ : ℕ) : ℕ := 42
def rhoN_547 (_ : ℕ) : ℕ := 29
def rhoN_273 (i : ℕ) : ℕ := if i < 35 then rhoN_546 i else rhoN_547 i
def rhoN_136 (i : ℕ) : ℕ := if i < 34 then rhoN_272 i else rhoN_273 i
def rhoN_548 (_ : ℕ) : ℕ := 50
def rhoN_549 (_ : ℕ) : ℕ := 3
def rhoN_274 (i : ℕ) : ℕ := if i < 37 then rhoN_548 i else rhoN_549 i
def rhoN_550 (_ : ℕ) : ℕ := 33
def rhoN_551 (_ : ℕ) : ℕ := 20
def rhoN_275 (i : ℕ) : ℕ := if i < 39 then rhoN_550 i else rhoN_551 i
def rhoN_137 (i : ℕ) : ℕ := if i < 38 then rhoN_274 i else rhoN_275 i
def rhoN_68 (i : ℕ) : ℕ := if i < 36 then rhoN_136 i else rhoN_137 i
def rhoN_552 (_ : ℕ) : ℕ := 52
def rhoN_553 (_ : ℕ) : ℕ := 5
def rhoN_276 (i : ℕ) : ℕ := if i < 41 then rhoN_552 i else rhoN_553 i
def rhoN_554 (_ : ℕ) : ℕ := 35
def rhoN_555 (_ : ℕ) : ℕ := 22
def rhoN_277 (i : ℕ) : ℕ := if i < 43 then rhoN_554 i else rhoN_555 i
def rhoN_138 (i : ℕ) : ℕ := if i < 42 then rhoN_276 i else rhoN_277 i
def rhoN_556 (_ : ℕ) : ℕ := 51
def rhoN_557 (_ : ℕ) : ℕ := 4
def rhoN_278 (i : ℕ) : ℕ := if i < 45 then rhoN_556 i else rhoN_557 i
def rhoN_558 (_ : ℕ) : ℕ := 34
def rhoN_559 (_ : ℕ) : ℕ := 21
def rhoN_279 (i : ℕ) : ℕ := if i < 47 then rhoN_558 i else rhoN_559 i
def rhoN_139 (i : ℕ) : ℕ := if i < 46 then rhoN_278 i else rhoN_279 i
def rhoN_69 (i : ℕ) : ℕ := if i < 44 then rhoN_138 i else rhoN_139 i
def rhoN_34 (i : ℕ) : ℕ := if i < 40 then rhoN_68 i else rhoN_69 i
def rhoN_560 (_ : ℕ) : ℕ := 44
def rhoN_561 (_ : ℕ) : ℕ := 45
def rhoN_280 (i : ℕ) : ℕ := if i < 49 then rhoN_560 i else rhoN_561 i
def rhoN_562 (_ : ℕ) : ℕ := 43
def rhoN_563 (_ : ℕ) : ℕ := 44
def rhoN_281 (i : ℕ) : ℕ := if i < 51 then rhoN_562 i else rhoN_563 i
def rhoN_140 (i : ℕ) : ℕ := if i < 50 then rhoN_280 i else rhoN_281 i
def rhoN_564 (_ : ℕ) : ℕ := 35
def rhoN_565 (_ : ℕ) : ℕ := 36
def rhoN_282 (i : ℕ) : ℕ := if i < 53 then rhoN_564 i else rhoN_565 i
def rhoN_566 (_ : ℕ) : ℕ := 34
def rhoN_567 (_ : ℕ) : ℕ := 35
def rhoN_283 (i : ℕ) : ℕ := if i < 55 then rhoN_566 i else rhoN_567 i
def rhoN_141 (i : ℕ) : ℕ := if i < 54 then rhoN_282 i else rhoN_283 i
def rhoN_70 (i : ℕ) : ℕ := if i < 52 then rhoN_140 i else rhoN_141 i
def rhoN_568 (_ : ℕ) : ℕ := 37
def rhoN_569 (_ : ℕ) : ℕ := 38
def rhoN_284 (i : ℕ) : ℕ := if i < 57 then rhoN_568 i else rhoN_569 i
def rhoN_570 (_ : ℕ) : ℕ := 36
def rhoN_571 (_ : ℕ) : ℕ := 37
def rhoN_285 (i : ℕ) : ℕ := if i < 59 then rhoN_570 i else rhoN_571 i
def rhoN_142 (i : ℕ) : ℕ := if i < 58 then rhoN_284 i else rhoN_285 i
def rhoN_572 (_ : ℕ) : ℕ := 36
def rhoN_573 (_ : ℕ) : ℕ := 37
def rhoN_286 (i : ℕ) : ℕ := if i < 61 then rhoN_572 i else rhoN_573 i
def rhoN_574 (_ : ℕ) : ℕ := 35
def rhoN_575 (_ : ℕ) : ℕ := 36
def rhoN_287 (i : ℕ) : ℕ := if i < 63 then rhoN_574 i else rhoN_575 i
def rhoN_143 (i : ℕ) : ℕ := if i < 62 then rhoN_286 i else rhoN_287 i
def rhoN_71 (i : ℕ) : ℕ := if i < 60 then rhoN_142 i else rhoN_143 i
def rhoN_35 (i : ℕ) : ℕ := if i < 56 then rhoN_70 i else rhoN_71 i
def rhoN_17 (i : ℕ) : ℕ := if i < 48 then rhoN_34 i else rhoN_35 i
def rhoN_8 (i : ℕ) : ℕ := if i < 32 then rhoN_16 i else rhoN_17 i
def rhoN_576 (_ : ℕ) : ℕ := 57
def rhoN_577 (_ : ℕ) : ℕ := 44
def rhoN_288 (i : ℕ) : ℕ := if i < 65 then rhoN_576 i else rhoN_577 i
def rhoN_578 (_ : ℕ) : ℕ := 40
def rhoN_579 (_ : ℕ) : ℕ := 27
def rhoN_289 (i : ℕ) : ℕ := if i < 67 then rhoN_578 i else rhoN_579 i
def rhoN_144 (i : ℕ) : ℕ := if i < 66 then rhoN_288 i else rhoN_289 i
def rhoN_580 (_ : ℕ) : ℕ := 48
def rhoN_581 (_ : ℕ) : ℕ := 1
def rhoN_290 (i : ℕ) : ℕ := if i < 69 then rhoN_580 i else rhoN_581 i
def rhoN_582 (_ : ℕ) : ℕ := 31
def rhoN_583 (_ : ℕ) : ℕ := 18
def rhoN_291 (i : ℕ) : ℕ := if i < 71 then rhoN_582 i else rhoN_583 i
def rhoN_145 (i : ℕ) : ℕ := if i < 70 then rhoN_290 i else rhoN_291 i
def rhoN_72 (i : ℕ) : ℕ := if i < 68 then rhoN_144 i else rhoN_145 i
def rhoN_584 (_ : ℕ) : ℕ := 56
def rhoN_585 (_ : ℕ) : ℕ := 43
def rhoN_292 (i : ℕ) : ℕ := if i < 73 then rhoN_584 i else rhoN_585 i
def rhoN_586 (_ : ℕ) : ℕ := 39
def rhoN_587 (_ : ℕ) : ℕ := 26
def rhoN_293 (i : ℕ) : ℕ := if i < 75 then rhoN_586 i else rhoN_587 i
def rhoN_146 (i : ℕ) : ℕ := if i < 74 then rhoN_292 i else rhoN_293 i
def rhoN_588 (_ : ℕ) : ℕ := 55
def rhoN_589 (_ : ℕ) : ℕ := 42
def rhoN_294 (i : ℕ) : ℕ := if i < 77 then rhoN_588 i else rhoN_589 i
def rhoN_590 (_ : ℕ) : ℕ := 38
def rhoN_591 (_ : ℕ) : ℕ := 25
def rhoN_295 (i : ℕ) : ℕ := if i < 79 then rhoN_590 i else rhoN_591 i
def rhoN_147 (i : ℕ) : ℕ := if i < 78 then rhoN_294 i else rhoN_295 i
def rhoN_73 (i : ℕ) : ℕ := if i < 76 then rhoN_146 i else rhoN_147 i
def rhoN_36 (i : ℕ) : ℕ := if i < 72 then rhoN_72 i else rhoN_73 i
def rhoN_592 (_ : ℕ) : ℕ := 42
def rhoN_593 (_ : ℕ) : ℕ := 43
def rhoN_296 (i : ℕ) : ℕ := if i < 81 then rhoN_592 i else rhoN_593 i
def rhoN_594 (_ : ℕ) : ℕ := 41
def rhoN_595 (_ : ℕ) : ℕ := 42
def rhoN_297 (i : ℕ) : ℕ := if i < 83 then rhoN_594 i else rhoN_595 i
def rhoN_148 (i : ℕ) : ℕ := if i < 82 then rhoN_296 i else rhoN_297 i
def rhoN_596 (_ : ℕ) : ℕ := 33
def rhoN_597 (_ : ℕ) : ℕ := 34
def rhoN_298 (i : ℕ) : ℕ := if i < 85 then rhoN_596 i else rhoN_597 i
def rhoN_598 (_ : ℕ) : ℕ := 32
def rhoN_599 (_ : ℕ) : ℕ := 33
def rhoN_299 (i : ℕ) : ℕ := if i < 87 then rhoN_598 i else rhoN_599 i
def rhoN_149 (i : ℕ) : ℕ := if i < 86 then rhoN_298 i else rhoN_299 i
def rhoN_74 (i : ℕ) : ℕ := if i < 84 then rhoN_148 i else rhoN_149 i
def rhoN_600 (_ : ℕ) : ℕ := 41
def rhoN_601 (_ : ℕ) : ℕ := 42
def rhoN_300 (i : ℕ) : ℕ := if i < 89 then rhoN_600 i else rhoN_601 i
def rhoN_602 (_ : ℕ) : ℕ := 40
def rhoN_603 (_ : ℕ) : ℕ := 41
def rhoN_301 (i : ℕ) : ℕ := if i < 91 then rhoN_602 i else rhoN_603 i
def rhoN_150 (i : ℕ) : ℕ := if i < 90 then rhoN_300 i else rhoN_301 i
def rhoN_604 (_ : ℕ) : ℕ := 40
def rhoN_605 (_ : ℕ) : ℕ := 41
def rhoN_302 (i : ℕ) : ℕ := if i < 93 then rhoN_604 i else rhoN_605 i
def rhoN_606 (_ : ℕ) : ℕ := 39
def rhoN_607 (_ : ℕ) : ℕ := 40
def rhoN_303 (i : ℕ) : ℕ := if i < 95 then rhoN_606 i else rhoN_607 i
def rhoN_151 (i : ℕ) : ℕ := if i < 94 then rhoN_302 i else rhoN_303 i
def rhoN_75 (i : ℕ) : ℕ := if i < 92 then rhoN_150 i else rhoN_151 i
def rhoN_37 (i : ℕ) : ℕ := if i < 88 then rhoN_74 i else rhoN_75 i
def rhoN_18 (i : ℕ) : ℕ := if i < 80 then rhoN_36 i else rhoN_37 i
def rhoN_608 (_ : ℕ) : ℕ := 58
def rhoN_609 (_ : ℕ) : ℕ := 45
def rhoN_304 (i : ℕ) : ℕ := if i < 97 then rhoN_608 i else rhoN_609 i
def rhoN_610 (_ : ℕ) : ℕ := 41
def rhoN_611 (_ : ℕ) : ℕ := 28
def rhoN_305 (i : ℕ) : ℕ := if i < 99 then rhoN_610 i else rhoN_611 i
def rhoN_152 (i : ℕ) : ℕ := if i < 98 then rhoN_304 i else rhoN_305 i
def rhoN_612 (_ : ℕ) : ℕ := 49
def rhoN_613 (_ : ℕ) : ℕ := 2
def rhoN_306 (i : ℕ) : ℕ := if i < 101 then rhoN_612 i else rhoN_613 i
def rhoN_614 (_ : ℕ) : ℕ := 32
def rhoN_615 (_ : ℕ) : ℕ := 19
def rhoN_307 (i : ℕ) : ℕ := if i < 103 then rhoN_614 i else rhoN_615 i
def rhoN_153 (i : ℕ) : ℕ := if i < 102 then rhoN_306 i else rhoN_307 i
def rhoN_76 (i : ℕ) : ℕ := if i < 100 then rhoN_152 i else rhoN_153 i
def rhoN_616 (_ : ℕ) : ℕ := 57
def rhoN_617 (_ : ℕ) : ℕ := 44
def rhoN_308 (i : ℕ) : ℕ := if i < 105 then rhoN_616 i else rhoN_617 i
def rhoN_618 (_ : ℕ) : ℕ := 40
def rhoN_619 (_ : ℕ) : ℕ := 27
def rhoN_309 (i : ℕ) : ℕ := if i < 107 then rhoN_618 i else rhoN_619 i
def rhoN_154 (i : ℕ) : ℕ := if i < 106 then rhoN_308 i else rhoN_309 i
def rhoN_620 (_ : ℕ) : ℕ := 56
def rhoN_621 (_ : ℕ) : ℕ := 43
def rhoN_310 (i : ℕ) : ℕ := if i < 109 then rhoN_620 i else rhoN_621 i
def rhoN_622 (_ : ℕ) : ℕ := 39
def rhoN_623 (_ : ℕ) : ℕ := 26
def rhoN_311 (i : ℕ) : ℕ := if i < 111 then rhoN_622 i else rhoN_623 i
def rhoN_155 (i : ℕ) : ℕ := if i < 110 then rhoN_310 i else rhoN_311 i
def rhoN_77 (i : ℕ) : ℕ := if i < 108 then rhoN_154 i else rhoN_155 i
def rhoN_38 (i : ℕ) : ℕ := if i < 104 then rhoN_76 i else rhoN_77 i
def rhoN_624 (_ : ℕ) : ℕ := 43
def rhoN_625 (_ : ℕ) : ℕ := 44
def rhoN_312 (i : ℕ) : ℕ := if i < 113 then rhoN_624 i else rhoN_625 i
def rhoN_626 (_ : ℕ) : ℕ := 42
def rhoN_627 (_ : ℕ) : ℕ := 43
def rhoN_313 (i : ℕ) : ℕ := if i < 115 then rhoN_626 i else rhoN_627 i
def rhoN_156 (i : ℕ) : ℕ := if i < 114 then rhoN_312 i else rhoN_313 i
def rhoN_628 (_ : ℕ) : ℕ := 34
def rhoN_629 (_ : ℕ) : ℕ := 35
def rhoN_314 (i : ℕ) : ℕ := if i < 117 then rhoN_628 i else rhoN_629 i
def rhoN_630 (_ : ℕ) : ℕ := 33
def rhoN_631 (_ : ℕ) : ℕ := 34
def rhoN_315 (i : ℕ) : ℕ := if i < 119 then rhoN_630 i else rhoN_631 i
def rhoN_157 (i : ℕ) : ℕ := if i < 118 then rhoN_314 i else rhoN_315 i
def rhoN_78 (i : ℕ) : ℕ := if i < 116 then rhoN_156 i else rhoN_157 i
def rhoN_632 (_ : ℕ) : ℕ := 42
def rhoN_633 (_ : ℕ) : ℕ := 43
def rhoN_316 (i : ℕ) : ℕ := if i < 121 then rhoN_632 i else rhoN_633 i
def rhoN_634 (_ : ℕ) : ℕ := 41
def rhoN_635 (_ : ℕ) : ℕ := 42
def rhoN_317 (i : ℕ) : ℕ := if i < 123 then rhoN_634 i else rhoN_635 i
def rhoN_158 (i : ℕ) : ℕ := if i < 122 then rhoN_316 i else rhoN_317 i
def rhoN_636 (_ : ℕ) : ℕ := 41
def rhoN_637 (_ : ℕ) : ℕ := 42
def rhoN_318 (i : ℕ) : ℕ := if i < 125 then rhoN_636 i else rhoN_637 i
def rhoN_638 (_ : ℕ) : ℕ := 40
def rhoN_639 (_ : ℕ) : ℕ := 41
def rhoN_319 (i : ℕ) : ℕ := if i < 127 then rhoN_638 i else rhoN_639 i
def rhoN_159 (i : ℕ) : ℕ := if i < 126 then rhoN_318 i else rhoN_319 i
def rhoN_79 (i : ℕ) : ℕ := if i < 124 then rhoN_158 i else rhoN_159 i
def rhoN_39 (i : ℕ) : ℕ := if i < 120 then rhoN_78 i else rhoN_79 i
def rhoN_19 (i : ℕ) : ℕ := if i < 112 then rhoN_38 i else rhoN_39 i
def rhoN_9 (i : ℕ) : ℕ := if i < 96 then rhoN_18 i else rhoN_19 i
def rhoN_4 (i : ℕ) : ℕ := if i < 64 then rhoN_8 i else rhoN_9 i
def rhoN_640 (_ : ℕ) : ℕ := 61
def rhoN_641 (_ : ℕ) : ℕ := 48
def rhoN_320 (i : ℕ) : ℕ := if i < 129 then rhoN_640 i else rhoN_641 i
def rhoN_642 (_ : ℕ) : ℕ := 44
def rhoN_643 (_ : ℕ) : ℕ := 31
def rhoN_321 (i : ℕ) : ℕ := if i < 131 then rhoN_642 i else rhoN_643 i
def rhoN_160 (i : ℕ) : ℕ := if i < 130 then rhoN_320 i else rhoN_321 i
def rhoN_644 (_ : ℕ) : ℕ := 52
def rhoN_645 (_ : ℕ) : ℕ := 39
def rhoN_322 (i : ℕ) : ℕ := if i < 133 then rhoN_644 i else rhoN_645 i
def rhoN_646 (_ : ℕ) : ℕ := 35
def rhoN_647 (_ : ℕ) : ℕ := 22
def rhoN_323 (i : ℕ) : ℕ := if i < 135 then rhoN_646 i else rhoN_647 i
def rhoN_161 (i : ℕ) : ℕ := if i < 134 then rhoN_322 i else rhoN_323 i
def rhoN_80 (i : ℕ) : ℕ := if i < 132 then rhoN_160 i else rhoN_161 i
def rhoN_648 (_ : ℕ) : ℕ := 54
def rhoN_649 (_ : ℕ) : ℕ := 41
def rhoN_324 (i : ℕ) : ℕ := if i < 137 then rhoN_648 i else rhoN_649 i
def rhoN_650 (_ : ℕ) : ℕ := 37
def rhoN_651 (_ : ℕ) : ℕ := 24
def rhoN_325 (i : ℕ) : ℕ := if i < 139 then rhoN_650 i else rhoN_651 i
def rhoN_162 (i : ℕ) : ℕ := if i < 138 then rhoN_324 i else rhoN_325 i
def rhoN_652 (_ : ℕ) : ℕ := 53
def rhoN_653 (_ : ℕ) : ℕ := 40
def rhoN_326 (i : ℕ) : ℕ := if i < 141 then rhoN_652 i else rhoN_653 i
def rhoN_654 (_ : ℕ) : ℕ := 36
def rhoN_655 (_ : ℕ) : ℕ := 23
def rhoN_327 (i : ℕ) : ℕ := if i < 143 then rhoN_654 i else rhoN_655 i
def rhoN_163 (i : ℕ) : ℕ := if i < 142 then rhoN_326 i else rhoN_327 i
def rhoN_81 (i : ℕ) : ℕ := if i < 140 then rhoN_162 i else rhoN_163 i
def rhoN_40 (i : ℕ) : ℕ := if i < 136 then rhoN_80 i else rhoN_81 i
def rhoN_656 (_ : ℕ) : ℕ := 46
def rhoN_657 (_ : ℕ) : ℕ := 47
def rhoN_328 (i : ℕ) : ℕ := if i < 145 then rhoN_656 i else rhoN_657 i
def rhoN_658 (_ : ℕ) : ℕ := 45
def rhoN_659 (_ : ℕ) : ℕ := 46
def rhoN_329 (i : ℕ) : ℕ := if i < 147 then rhoN_658 i else rhoN_659 i
def rhoN_164 (i : ℕ) : ℕ := if i < 146 then rhoN_328 i else rhoN_329 i
def rhoN_660 (_ : ℕ) : ℕ := 37
def rhoN_661 (_ : ℕ) : ℕ := 38
def rhoN_330 (i : ℕ) : ℕ := if i < 149 then rhoN_660 i else rhoN_661 i
def rhoN_662 (_ : ℕ) : ℕ := 36
def rhoN_663 (_ : ℕ) : ℕ := 37
def rhoN_331 (i : ℕ) : ℕ := if i < 151 then rhoN_662 i else rhoN_663 i
def rhoN_165 (i : ℕ) : ℕ := if i < 150 then rhoN_330 i else rhoN_331 i
def rhoN_82 (i : ℕ) : ℕ := if i < 148 then rhoN_164 i else rhoN_165 i
def rhoN_664 (_ : ℕ) : ℕ := 39
def rhoN_665 (_ : ℕ) : ℕ := 40
def rhoN_332 (i : ℕ) : ℕ := if i < 153 then rhoN_664 i else rhoN_665 i
def rhoN_666 (_ : ℕ) : ℕ := 38
def rhoN_667 (_ : ℕ) : ℕ := 39
def rhoN_333 (i : ℕ) : ℕ := if i < 155 then rhoN_666 i else rhoN_667 i
def rhoN_166 (i : ℕ) : ℕ := if i < 154 then rhoN_332 i else rhoN_333 i
def rhoN_668 (_ : ℕ) : ℕ := 38
def rhoN_669 (_ : ℕ) : ℕ := 39
def rhoN_334 (i : ℕ) : ℕ := if i < 157 then rhoN_668 i else rhoN_669 i
def rhoN_670 (_ : ℕ) : ℕ := 37
def rhoN_671 (_ : ℕ) : ℕ := 38
def rhoN_335 (i : ℕ) : ℕ := if i < 159 then rhoN_670 i else rhoN_671 i
def rhoN_167 (i : ℕ) : ℕ := if i < 158 then rhoN_334 i else rhoN_335 i
def rhoN_83 (i : ℕ) : ℕ := if i < 156 then rhoN_166 i else rhoN_167 i
def rhoN_41 (i : ℕ) : ℕ := if i < 152 then rhoN_82 i else rhoN_83 i
def rhoN_20 (i : ℕ) : ℕ := if i < 144 then rhoN_40 i else rhoN_41 i
def rhoN_672 (_ : ℕ) : ℕ := 60
def rhoN_673 (_ : ℕ) : ℕ := 47
def rhoN_336 (i : ℕ) : ℕ := if i < 161 then rhoN_672 i else rhoN_673 i
def rhoN_674 (_ : ℕ) : ℕ := 43
def rhoN_675 (_ : ℕ) : ℕ := 30
def rhoN_337 (i : ℕ) : ℕ := if i < 163 then rhoN_674 i else rhoN_675 i
def rhoN_168 (i : ℕ) : ℕ := if i < 162 then rhoN_336 i else rhoN_337 i
def rhoN_676 (_ : ℕ) : ℕ := 51
def rhoN_677 (_ : ℕ) : ℕ := 38
def rhoN_338 (i : ℕ) : ℕ := if i < 165 then rhoN_676 i else rhoN_677 i
def rhoN_678 (_ : ℕ) : ℕ := 34
def rhoN_679 (_ : ℕ) : ℕ := 21
def rhoN_339 (i : ℕ) : ℕ := if i < 167 then rhoN_678 i else rhoN_679 i
def rhoN_169 (i : ℕ) : ℕ := if i < 166 then rhoN_338 i else rhoN_339 i
def rhoN_84 (i : ℕ) : ℕ := if i < 164 then rhoN_168 i else rhoN_169 i
def rhoN_680 (_ : ℕ) : ℕ := 53
def rhoN_681 (_ : ℕ) : ℕ := 40
def rhoN_340 (i : ℕ) : ℕ := if i < 169 then rhoN_680 i else rhoN_681 i
def rhoN_682 (_ : ℕ) : ℕ := 36
def rhoN_683 (_ : ℕ) : ℕ := 23
def rhoN_341 (i : ℕ) : ℕ := if i < 171 then rhoN_682 i else rhoN_683 i
def rhoN_170 (i : ℕ) : ℕ := if i < 170 then rhoN_340 i else rhoN_341 i
def rhoN_684 (_ : ℕ) : ℕ := 52
def rhoN_685 (_ : ℕ) : ℕ := 39
def rhoN_342 (i : ℕ) : ℕ := if i < 173 then rhoN_684 i else rhoN_685 i
def rhoN_686 (_ : ℕ) : ℕ := 35
def rhoN_687 (_ : ℕ) : ℕ := 22
def rhoN_343 (i : ℕ) : ℕ := if i < 175 then rhoN_686 i else rhoN_687 i
def rhoN_171 (i : ℕ) : ℕ := if i < 174 then rhoN_342 i else rhoN_343 i
def rhoN_85 (i : ℕ) : ℕ := if i < 172 then rhoN_170 i else rhoN_171 i
def rhoN_42 (i : ℕ) : ℕ := if i < 168 then rhoN_84 i else rhoN_85 i
def rhoN_688 (_ : ℕ) : ℕ := 45
def rhoN_689 (_ : ℕ) : ℕ := 46
def rhoN_344 (i : ℕ) : ℕ := if i < 177 then rhoN_688 i else rhoN_689 i
def rhoN_690 (_ : ℕ) : ℕ := 44
def rhoN_691 (_ : ℕ) : ℕ := 45
def rhoN_345 (i : ℕ) : ℕ := if i < 179 then rhoN_690 i else rhoN_691 i
def rhoN_172 (i : ℕ) : ℕ := if i < 178 then rhoN_344 i else rhoN_345 i
def rhoN_692 (_ : ℕ) : ℕ := 36
def rhoN_693 (_ : ℕ) : ℕ := 37
def rhoN_346 (i : ℕ) : ℕ := if i < 181 then rhoN_692 i else rhoN_693 i
def rhoN_694 (_ : ℕ) : ℕ := 35
def rhoN_695 (_ : ℕ) : ℕ := 36
def rhoN_347 (i : ℕ) : ℕ := if i < 183 then rhoN_694 i else rhoN_695 i
def rhoN_173 (i : ℕ) : ℕ := if i < 182 then rhoN_346 i else rhoN_347 i
def rhoN_86 (i : ℕ) : ℕ := if i < 180 then rhoN_172 i else rhoN_173 i
def rhoN_696 (_ : ℕ) : ℕ := 38
def rhoN_697 (_ : ℕ) : ℕ := 39
def rhoN_348 (i : ℕ) : ℕ := if i < 185 then rhoN_696 i else rhoN_697 i
def rhoN_698 (_ : ℕ) : ℕ := 37
def rhoN_699 (_ : ℕ) : ℕ := 38
def rhoN_349 (i : ℕ) : ℕ := if i < 187 then rhoN_698 i else rhoN_699 i
def rhoN_174 (i : ℕ) : ℕ := if i < 186 then rhoN_348 i else rhoN_349 i
def rhoN_700 (_ : ℕ) : ℕ := 37
def rhoN_701 (_ : ℕ) : ℕ := 38
def rhoN_350 (i : ℕ) : ℕ := if i < 189 then rhoN_700 i else rhoN_701 i
def rhoN_702 (_ : ℕ) : ℕ := 36
def rhoN_703 (_ : ℕ) : ℕ := 37
def rhoN_351 (i : ℕ) : ℕ := if i < 191 then rhoN_702 i else rhoN_703 i
def rhoN_175 (i : ℕ) : ℕ := if i < 190 then rhoN_350 i else rhoN_351 i
def rhoN_87 (i : ℕ) : ℕ := if i < 188 then rhoN_174 i else rhoN_175 i
def rhoN_43 (i : ℕ) : ℕ := if i < 184 then rhoN_86 i else rhoN_87 i
def rhoN_21 (i : ℕ) : ℕ := if i < 176 then rhoN_42 i else rhoN_43 i
def rhoN_10 (i : ℕ) : ℕ := if i < 160 then rhoN_20 i else rhoN_21 i
def rhoN_704 (_ : ℕ) : ℕ := 56
def rhoN_705 (_ : ℕ) : ℕ := 43
def rhoN_352 (i : ℕ) : ℕ := if i < 193 then rhoN_704 i else rhoN_705 i
def rhoN_706 (_ : ℕ) : ℕ := 39
def rhoN_707 (_ : ℕ) : ℕ := 26
def rhoN_353 (i : ℕ) : ℕ := if i < 195 then rhoN_706 i else rhoN_707 i
def rhoN_176 (i : ℕ) : ℕ := if i < 194 then rhoN_352 i else rhoN_353 i
def rhoN_708 (_ : ℕ) : ℕ := 47
def rhoN_709 (_ : ℕ) : ℕ := 0
def rhoN_354 (i : ℕ) : ℕ := if i < 197 then rhoN_708 i else rhoN_709 i
def rhoN_710 (_ : ℕ) : ℕ := 30
def rhoN_711 (_ : ℕ) : ℕ := 17
def rhoN_355 (i : ℕ) : ℕ := if i < 199 then rhoN_710 i else rhoN_711 i
def rhoN_177 (i : ℕ) : ℕ := if i < 198 then rhoN_354 i else rhoN_355 i
def rhoN_88 (i : ℕ) : ℕ := if i < 196 then rhoN_176 i else rhoN_177 i
def rhoN_712 (_ : ℕ) : ℕ := 55
def rhoN_713 (_ : ℕ) : ℕ := 42
def rhoN_356 (i : ℕ) : ℕ := if i < 201 then rhoN_712 i else rhoN_713 i
def rhoN_714 (_ : ℕ) : ℕ := 38
def rhoN_715 (_ : ℕ) : ℕ := 25
def rhoN_357 (i : ℕ) : ℕ := if i < 203 then rhoN_714 i else rhoN_715 i
def rhoN_178 (i : ℕ) : ℕ := if i < 202 then rhoN_356 i else rhoN_357 i
def rhoN_716 (_ : ℕ) : ℕ := 54
def rhoN_717 (_ : ℕ) : ℕ := 41
def rhoN_358 (i : ℕ) : ℕ := if i < 205 then rhoN_716 i else rhoN_717 i
def rhoN_718 (_ : ℕ) : ℕ := 37
def rhoN_719 (_ : ℕ) : ℕ := 24
def rhoN_359 (i : ℕ) : ℕ := if i < 207 then rhoN_718 i else rhoN_719 i
def rhoN_179 (i : ℕ) : ℕ := if i < 206 then rhoN_358 i else rhoN_359 i
def rhoN_89 (i : ℕ) : ℕ := if i < 204 then rhoN_178 i else rhoN_179 i
def rhoN_44 (i : ℕ) : ℕ := if i < 200 then rhoN_88 i else rhoN_89 i
def rhoN_720 (_ : ℕ) : ℕ := 41
def rhoN_721 (_ : ℕ) : ℕ := 42
def rhoN_360 (i : ℕ) : ℕ := if i < 209 then rhoN_720 i else rhoN_721 i
def rhoN_722 (_ : ℕ) : ℕ := 40
def rhoN_723 (_ : ℕ) : ℕ := 41
def rhoN_361 (i : ℕ) : ℕ := if i < 211 then rhoN_722 i else rhoN_723 i
def rhoN_180 (i : ℕ) : ℕ := if i < 210 then rhoN_360 i else rhoN_361 i
def rhoN_724 (_ : ℕ) : ℕ := 16
def rhoN_725 (_ : ℕ) : ℕ := 17
def rhoN_362 (i : ℕ) : ℕ := if i < 213 then rhoN_724 i else rhoN_725 i
def rhoN_726 (_ : ℕ) : ℕ := 15
def rhoN_727 (_ : ℕ) : ℕ := 16
def rhoN_363 (i : ℕ) : ℕ := if i < 215 then rhoN_726 i else rhoN_727 i
def rhoN_181 (i : ℕ) : ℕ := if i < 214 then rhoN_362 i else rhoN_363 i
def rhoN_90 (i : ℕ) : ℕ := if i < 212 then rhoN_180 i else rhoN_181 i
def rhoN_728 (_ : ℕ) : ℕ := 40
def rhoN_729 (_ : ℕ) : ℕ := 41
def rhoN_364 (i : ℕ) : ℕ := if i < 217 then rhoN_728 i else rhoN_729 i
def rhoN_730 (_ : ℕ) : ℕ := 39
def rhoN_731 (_ : ℕ) : ℕ := 40
def rhoN_365 (i : ℕ) : ℕ := if i < 219 then rhoN_730 i else rhoN_731 i
def rhoN_182 (i : ℕ) : ℕ := if i < 218 then rhoN_364 i else rhoN_365 i
def rhoN_732 (_ : ℕ) : ℕ := 39
def rhoN_733 (_ : ℕ) : ℕ := 40
def rhoN_366 (i : ℕ) : ℕ := if i < 221 then rhoN_732 i else rhoN_733 i
def rhoN_734 (_ : ℕ) : ℕ := 38
def rhoN_735 (_ : ℕ) : ℕ := 39
def rhoN_367 (i : ℕ) : ℕ := if i < 223 then rhoN_734 i else rhoN_735 i
def rhoN_183 (i : ℕ) : ℕ := if i < 222 then rhoN_366 i else rhoN_367 i
def rhoN_91 (i : ℕ) : ℕ := if i < 220 then rhoN_182 i else rhoN_183 i
def rhoN_45 (i : ℕ) : ℕ := if i < 216 then rhoN_90 i else rhoN_91 i
def rhoN_22 (i : ℕ) : ℕ := if i < 208 then rhoN_44 i else rhoN_45 i
def rhoN_736 (_ : ℕ) : ℕ := 59
def rhoN_737 (_ : ℕ) : ℕ := 46
def rhoN_368 (i : ℕ) : ℕ := if i < 225 then rhoN_736 i else rhoN_737 i
def rhoN_738 (_ : ℕ) : ℕ := 42
def rhoN_739 (_ : ℕ) : ℕ := 29
def rhoN_369 (i : ℕ) : ℕ := if i < 227 then rhoN_738 i else rhoN_739 i
def rhoN_184 (i : ℕ) : ℕ := if i < 226 then rhoN_368 i else rhoN_369 i
def rhoN_740 (_ : ℕ) : ℕ := 50
def rhoN_741 (_ : ℕ) : ℕ := 37
def rhoN_370 (i : ℕ) : ℕ := if i < 229 then rhoN_740 i else rhoN_741 i
def rhoN_742 (_ : ℕ) : ℕ := 33
def rhoN_743 (_ : ℕ) : ℕ := 20
def rhoN_371 (i : ℕ) : ℕ := if i < 231 then rhoN_742 i else rhoN_743 i
def rhoN_185 (i : ℕ) : ℕ := if i < 230 then rhoN_370 i else rhoN_371 i
def rhoN_92 (i : ℕ) : ℕ := if i < 228 then rhoN_184 i else rhoN_185 i
def rhoN_744 (_ : ℕ) : ℕ := 58
def rhoN_745 (_ : ℕ) : ℕ := 45
def rhoN_372 (i : ℕ) : ℕ := if i < 233 then rhoN_744 i else rhoN_745 i
def rhoN_746 (_ : ℕ) : ℕ := 41
def rhoN_747 (_ : ℕ) : ℕ := 28
def rhoN_373 (i : ℕ) : ℕ := if i < 235 then rhoN_746 i else rhoN_747 i
def rhoN_186 (i : ℕ) : ℕ := if i < 234 then rhoN_372 i else rhoN_373 i
def rhoN_748 (_ : ℕ) : ℕ := 57
def rhoN_749 (_ : ℕ) : ℕ := 44
def rhoN_374 (i : ℕ) : ℕ := if i < 237 then rhoN_748 i else rhoN_749 i
def rhoN_750 (_ : ℕ) : ℕ := 40
def rhoN_751 (_ : ℕ) : ℕ := 27
def rhoN_375 (i : ℕ) : ℕ := if i < 239 then rhoN_750 i else rhoN_751 i
def rhoN_187 (i : ℕ) : ℕ := if i < 238 then rhoN_374 i else rhoN_375 i
def rhoN_93 (i : ℕ) : ℕ := if i < 236 then rhoN_186 i else rhoN_187 i
def rhoN_46 (i : ℕ) : ℕ := if i < 232 then rhoN_92 i else rhoN_93 i
def rhoN_752 (_ : ℕ) : ℕ := 44
def rhoN_753 (_ : ℕ) : ℕ := 45
def rhoN_376 (i : ℕ) : ℕ := if i < 241 then rhoN_752 i else rhoN_753 i
def rhoN_754 (_ : ℕ) : ℕ := 43
def rhoN_755 (_ : ℕ) : ℕ := 44
def rhoN_377 (i : ℕ) : ℕ := if i < 243 then rhoN_754 i else rhoN_755 i
def rhoN_188 (i : ℕ) : ℕ := if i < 242 then rhoN_376 i else rhoN_377 i
def rhoN_756 (_ : ℕ) : ℕ := 35
def rhoN_757 (_ : ℕ) : ℕ := 36
def rhoN_378 (i : ℕ) : ℕ := if i < 245 then rhoN_756 i else rhoN_757 i
def rhoN_758 (_ : ℕ) : ℕ := 34
def rhoN_759 (_ : ℕ) : ℕ := 35
def rhoN_379 (i : ℕ) : ℕ := if i < 247 then rhoN_758 i else rhoN_759 i
def rhoN_189 (i : ℕ) : ℕ := if i < 246 then rhoN_378 i else rhoN_379 i
def rhoN_94 (i : ℕ) : ℕ := if i < 244 then rhoN_188 i else rhoN_189 i
def rhoN_760 (_ : ℕ) : ℕ := 43
def rhoN_761 (_ : ℕ) : ℕ := 44
def rhoN_380 (i : ℕ) : ℕ := if i < 249 then rhoN_760 i else rhoN_761 i
def rhoN_762 (_ : ℕ) : ℕ := 42
def rhoN_763 (_ : ℕ) : ℕ := 43
def rhoN_381 (i : ℕ) : ℕ := if i < 251 then rhoN_762 i else rhoN_763 i
def rhoN_190 (i : ℕ) : ℕ := if i < 250 then rhoN_380 i else rhoN_381 i
def rhoN_764 (_ : ℕ) : ℕ := 42
def rhoN_765 (_ : ℕ) : ℕ := 43
def rhoN_382 (i : ℕ) : ℕ := if i < 253 then rhoN_764 i else rhoN_765 i
def rhoN_766 (_ : ℕ) : ℕ := 41
def rhoN_767 (_ : ℕ) : ℕ := 42
def rhoN_383 (i : ℕ) : ℕ := if i < 255 then rhoN_766 i else rhoN_767 i
def rhoN_191 (i : ℕ) : ℕ := if i < 254 then rhoN_382 i else rhoN_383 i
def rhoN_95 (i : ℕ) : ℕ := if i < 252 then rhoN_190 i else rhoN_191 i
def rhoN_47 (i : ℕ) : ℕ := if i < 248 then rhoN_94 i else rhoN_95 i
def rhoN_23 (i : ℕ) : ℕ := if i < 240 then rhoN_46 i else rhoN_47 i
def rhoN_11 (i : ℕ) : ℕ := if i < 224 then rhoN_22 i else rhoN_23 i
def rhoN_5 (i : ℕ) : ℕ := if i < 192 then rhoN_10 i else rhoN_11 i
def rhoN_2 (i : ℕ) : ℕ := if i < 128 then rhoN_4 i else rhoN_5 i
def rhoN_768 (_ : ℕ) : ℕ := 51
def rhoN_769 (_ : ℕ) : ℕ := 50
def rhoN_384 (i : ℕ) : ℕ := if i < 257 then rhoN_768 i else rhoN_769 i
def rhoN_770 (_ : ℕ) : ℕ := 34
def rhoN_771 (_ : ℕ) : ℕ := 33
def rhoN_385 (i : ℕ) : ℕ := if i < 259 then rhoN_770 i else rhoN_771 i
def rhoN_192 (i : ℕ) : ℕ := if i < 258 then rhoN_384 i else rhoN_385 i
def rhoN_772 (_ : ℕ) : ℕ := 52
def rhoN_773 (_ : ℕ) : ℕ := 51
def rhoN_386 (i : ℕ) : ℕ := if i < 261 then rhoN_772 i else rhoN_773 i
def rhoN_774 (_ : ℕ) : ℕ := 35
def rhoN_775 (_ : ℕ) : ℕ := 34
def rhoN_387 (i : ℕ) : ℕ := if i < 263 then rhoN_774 i else rhoN_775 i
def rhoN_193 (i : ℕ) : ℕ := if i < 262 then rhoN_386 i else rhoN_387 i
def rhoN_96 (i : ℕ) : ℕ := if i < 260 then rhoN_192 i else rhoN_193 i
def rhoN_776 (_ : ℕ) : ℕ := 44
def rhoN_777 (_ : ℕ) : ℕ := 43
def rhoN_388 (i : ℕ) : ℕ := if i < 265 then rhoN_776 i else rhoN_777 i
def rhoN_778 (_ : ℕ) : ℕ := 27
def rhoN_779 (_ : ℕ) : ℕ := 26
def rhoN_389 (i : ℕ) : ℕ := if i < 267 then rhoN_778 i else rhoN_779 i
def rhoN_194 (i : ℕ) : ℕ := if i < 266 then rhoN_388 i else rhoN_389 i
def rhoN_780 (_ : ℕ) : ℕ := 53
def rhoN_781 (_ : ℕ) : ℕ := 52
def rhoN_390 (i : ℕ) : ℕ := if i < 269 then rhoN_780 i else rhoN_781 i
def rhoN_782 (_ : ℕ) : ℕ := 36
def rhoN_783 (_ : ℕ) : ℕ := 35
def rhoN_391 (i : ℕ) : ℕ := if i < 271 then rhoN_782 i else rhoN_783 i
def rhoN_195 (i : ℕ) : ℕ := if i < 270 then rhoN_390 i else rhoN_391 i
def rhoN_97 (i : ℕ) : ℕ := if i < 268 then rhoN_194 i else rhoN_195 i
def rhoN_48 (i : ℕ) : ℕ := if i < 264 then rhoN_96 i else rhoN_97 i
def rhoN_784 (_ : ℕ) : ℕ := 36
def rhoN_785 (_ : ℕ) : ℕ := 49
def rhoN_392 (i : ℕ) : ℕ := if i < 273 then rhoN_784 i else rhoN_785 i
def rhoN_786 (_ : ℕ) : ℕ := 35
def rhoN_787 (_ : ℕ) : ℕ := 48
def rhoN_393 (i : ℕ) : ℕ := if i < 275 then rhoN_786 i else rhoN_787 i
def rhoN_196 (i : ℕ) : ℕ := if i < 274 then rhoN_392 i else rhoN_393 i
def rhoN_788 (_ : ℕ) : ℕ := 37
def rhoN_789 (_ : ℕ) : ℕ := 50
def rhoN_394 (i : ℕ) : ℕ := if i < 277 then rhoN_788 i else rhoN_789 i
def rhoN_790 (_ : ℕ) : ℕ := 36
def rhoN_791 (_ : ℕ) : ℕ := 49
def rhoN_395 (i : ℕ) : ℕ := if i < 279 then rhoN_790 i else rhoN_791 i
def rhoN_197 (i : ℕ) : ℕ := if i < 278 then rhoN_394 i else rhoN_395 i
def rhoN_98 (i : ℕ) : ℕ := if i < 276 then rhoN_196 i else rhoN_197 i
def rhoN_792 (_ : ℕ) : ℕ := 29
def rhoN_793 (_ : ℕ) : ℕ := 42
def rhoN_396 (i : ℕ) : ℕ := if i < 281 then rhoN_792 i else rhoN_793 i
def rhoN_794 (_ : ℕ) : ℕ := 28
def rhoN_795 (_ : ℕ) : ℕ := 41
def rhoN_397 (i : ℕ) : ℕ := if i < 283 then rhoN_794 i else rhoN_795 i
def rhoN_198 (i : ℕ) : ℕ := if i < 282 then rhoN_396 i else rhoN_397 i
def rhoN_796 (_ : ℕ) : ℕ := 38
def rhoN_797 (_ : ℕ) : ℕ := 51
def rhoN_398 (i : ℕ) : ℕ := if i < 285 then rhoN_796 i else rhoN_797 i
def rhoN_798 (_ : ℕ) : ℕ := 37
def rhoN_799 (_ : ℕ) : ℕ := 50
def rhoN_399 (i : ℕ) : ℕ := if i < 287 then rhoN_798 i else rhoN_799 i
def rhoN_199 (i : ℕ) : ℕ := if i < 286 then rhoN_398 i else rhoN_399 i
def rhoN_99 (i : ℕ) : ℕ := if i < 284 then rhoN_198 i else rhoN_199 i
def rhoN_49 (i : ℕ) : ℕ := if i < 280 then rhoN_98 i else rhoN_99 i
def rhoN_24 (i : ℕ) : ℕ := if i < 272 then rhoN_48 i else rhoN_49 i
def rhoN_800 (_ : ℕ) : ℕ := 48
def rhoN_801 (_ : ℕ) : ℕ := 47
def rhoN_400 (i : ℕ) : ℕ := if i < 289 then rhoN_800 i else rhoN_801 i
def rhoN_802 (_ : ℕ) : ℕ := 31
def rhoN_803 (_ : ℕ) : ℕ := 30
def rhoN_401 (i : ℕ) : ℕ := if i < 291 then rhoN_802 i else rhoN_803 i
def rhoN_200 (i : ℕ) : ℕ := if i < 290 then rhoN_400 i else rhoN_401 i
def rhoN_804 (_ : ℕ) : ℕ := 49
def rhoN_805 (_ : ℕ) : ℕ := 48
def rhoN_402 (i : ℕ) : ℕ := if i < 293 then rhoN_804 i else rhoN_805 i
def rhoN_806 (_ : ℕ) : ℕ := 32
def rhoN_807 (_ : ℕ) : ℕ := 31
def rhoN_403 (i : ℕ) : ℕ := if i < 295 then rhoN_806 i else rhoN_807 i
def rhoN_201 (i : ℕ) : ℕ := if i < 294 then rhoN_402 i else rhoN_403 i
def rhoN_100 (i : ℕ) : ℕ := if i < 292 then rhoN_200 i else rhoN_201 i
def rhoN_808 (_ : ℕ) : ℕ := 7
def rhoN_809 (_ : ℕ) : ℕ := 6
def rhoN_404 (i : ℕ) : ℕ := if i < 297 then rhoN_808 i else rhoN_809 i
def rhoN_810 (_ : ℕ) : ℕ := 24
def rhoN_811 (_ : ℕ) : ℕ := 23
def rhoN_405 (i : ℕ) : ℕ := if i < 299 then rhoN_810 i else rhoN_811 i
def rhoN_202 (i : ℕ) : ℕ := if i < 298 then rhoN_404 i else rhoN_405 i
def rhoN_812 (_ : ℕ) : ℕ := 50
def rhoN_813 (_ : ℕ) : ℕ := 49
def rhoN_406 (i : ℕ) : ℕ := if i < 301 then rhoN_812 i else rhoN_813 i
def rhoN_814 (_ : ℕ) : ℕ := 33
def rhoN_815 (_ : ℕ) : ℕ := 32
def rhoN_407 (i : ℕ) : ℕ := if i < 303 then rhoN_814 i else rhoN_815 i
def rhoN_203 (i : ℕ) : ℕ := if i < 302 then rhoN_406 i else rhoN_407 i
def rhoN_101 (i : ℕ) : ℕ := if i < 300 then rhoN_202 i else rhoN_203 i
def rhoN_50 (i : ℕ) : ℕ := if i < 296 then rhoN_100 i else rhoN_101 i
def rhoN_816 (_ : ℕ) : ℕ := 33
def rhoN_817 (_ : ℕ) : ℕ := 46
def rhoN_408 (i : ℕ) : ℕ := if i < 305 then rhoN_816 i else rhoN_817 i
def rhoN_818 (_ : ℕ) : ℕ := 32
def rhoN_819 (_ : ℕ) : ℕ := 45
def rhoN_409 (i : ℕ) : ℕ := if i < 307 then rhoN_818 i else rhoN_819 i
def rhoN_204 (i : ℕ) : ℕ := if i < 306 then rhoN_408 i else rhoN_409 i
def rhoN_820 (_ : ℕ) : ℕ := 34
def rhoN_821 (_ : ℕ) : ℕ := 47
def rhoN_410 (i : ℕ) : ℕ := if i < 309 then rhoN_820 i else rhoN_821 i
def rhoN_822 (_ : ℕ) : ℕ := 33
def rhoN_823 (_ : ℕ) : ℕ := 46
def rhoN_411 (i : ℕ) : ℕ := if i < 311 then rhoN_822 i else rhoN_823 i
def rhoN_205 (i : ℕ) : ℕ := if i < 310 then rhoN_410 i else rhoN_411 i
def rhoN_102 (i : ℕ) : ℕ := if i < 308 then rhoN_204 i else rhoN_205 i
def rhoN_824 (_ : ℕ) : ℕ := 8
def rhoN_825 (_ : ℕ) : ℕ := 39
def rhoN_412 (i : ℕ) : ℕ := if i < 313 then rhoN_824 i else rhoN_825 i
def rhoN_826 (_ : ℕ) : ℕ := 9
def rhoN_827 (_ : ℕ) : ℕ := 38
def rhoN_413 (i : ℕ) : ℕ := if i < 315 then rhoN_826 i else rhoN_827 i
def rhoN_206 (i : ℕ) : ℕ := if i < 314 then rhoN_412 i else rhoN_413 i
def rhoN_828 (_ : ℕ) : ℕ := 35
def rhoN_829 (_ : ℕ) : ℕ := 48
def rhoN_414 (i : ℕ) : ℕ := if i < 317 then rhoN_828 i else rhoN_829 i
def rhoN_830 (_ : ℕ) : ℕ := 34
def rhoN_831 (_ : ℕ) : ℕ := 47
def rhoN_415 (i : ℕ) : ℕ := if i < 319 then rhoN_830 i else rhoN_831 i
def rhoN_207 (i : ℕ) : ℕ := if i < 318 then rhoN_414 i else rhoN_415 i
def rhoN_103 (i : ℕ) : ℕ := if i < 316 then rhoN_206 i else rhoN_207 i
def rhoN_51 (i : ℕ) : ℕ := if i < 312 then rhoN_102 i else rhoN_103 i
def rhoN_25 (i : ℕ) : ℕ := if i < 304 then rhoN_50 i else rhoN_51 i
def rhoN_12 (i : ℕ) : ℕ := if i < 288 then rhoN_24 i else rhoN_25 i
def rhoN_832 (_ : ℕ) : ℕ := 46
def rhoN_833 (_ : ℕ) : ℕ := 45
def rhoN_416 (i : ℕ) : ℕ := if i < 321 then rhoN_832 i else rhoN_833 i
def rhoN_834 (_ : ℕ) : ℕ := 29
def rhoN_835 (_ : ℕ) : ℕ := 28
def rhoN_417 (i : ℕ) : ℕ := if i < 323 then rhoN_834 i else rhoN_835 i
def rhoN_208 (i : ℕ) : ℕ := if i < 322 then rhoN_416 i else rhoN_417 i
def rhoN_836 (_ : ℕ) : ℕ := 47
def rhoN_837 (_ : ℕ) : ℕ := 46
def rhoN_418 (i : ℕ) : ℕ := if i < 325 then rhoN_836 i else rhoN_837 i
def rhoN_838 (_ : ℕ) : ℕ := 30
def rhoN_839 (_ : ℕ) : ℕ := 29
def rhoN_419 (i : ℕ) : ℕ := if i < 327 then rhoN_838 i else rhoN_839 i
def rhoN_209 (i : ℕ) : ℕ := if i < 326 then rhoN_418 i else rhoN_419 i
def rhoN_104 (i : ℕ) : ℕ := if i < 324 then rhoN_208 i else rhoN_209 i
def rhoN_840 (_ : ℕ) : ℕ := 45
def rhoN_841 (_ : ℕ) : ℕ := 44
def rhoN_420 (i : ℕ) : ℕ := if i < 329 then rhoN_840 i else rhoN_841 i
def rhoN_842 (_ : ℕ) : ℕ := 28
def rhoN_843 (_ : ℕ) : ℕ := 27
def rhoN_421 (i : ℕ) : ℕ := if i < 331 then rhoN_842 i else rhoN_843 i
def rhoN_210 (i : ℕ) : ℕ := if i < 330 then rhoN_420 i else rhoN_421 i
def rhoN_844 (_ : ℕ) : ℕ := 54
def rhoN_845 (_ : ℕ) : ℕ := 53
def rhoN_422 (i : ℕ) : ℕ := if i < 333 then rhoN_844 i else rhoN_845 i
def rhoN_846 (_ : ℕ) : ℕ := 37
def rhoN_847 (_ : ℕ) : ℕ := 36
def rhoN_423 (i : ℕ) : ℕ := if i < 335 then rhoN_846 i else rhoN_847 i
def rhoN_211 (i : ℕ) : ℕ := if i < 334 then rhoN_422 i else rhoN_423 i
def rhoN_105 (i : ℕ) : ℕ := if i < 332 then rhoN_210 i else rhoN_211 i
def rhoN_52 (i : ℕ) : ℕ := if i < 328 then rhoN_104 i else rhoN_105 i
def rhoN_848 (_ : ℕ) : ℕ := 31
def rhoN_849 (_ : ℕ) : ℕ := 44
def rhoN_424 (i : ℕ) : ℕ := if i < 337 then rhoN_848 i else rhoN_849 i
def rhoN_850 (_ : ℕ) : ℕ := 30
def rhoN_851 (_ : ℕ) : ℕ := 43
def rhoN_425 (i : ℕ) : ℕ := if i < 339 then rhoN_850 i else rhoN_851 i
def rhoN_212 (i : ℕ) : ℕ := if i < 338 then rhoN_424 i else rhoN_425 i
def rhoN_852 (_ : ℕ) : ℕ := 32
def rhoN_853 (_ : ℕ) : ℕ := 45
def rhoN_426 (i : ℕ) : ℕ := if i < 341 then rhoN_852 i else rhoN_853 i
def rhoN_854 (_ : ℕ) : ℕ := 31
def rhoN_855 (_ : ℕ) : ℕ := 44
def rhoN_427 (i : ℕ) : ℕ := if i < 343 then rhoN_854 i else rhoN_855 i
def rhoN_213 (i : ℕ) : ℕ := if i < 342 then rhoN_426 i else rhoN_427 i
def rhoN_106 (i : ℕ) : ℕ := if i < 340 then rhoN_212 i else rhoN_213 i
def rhoN_856 (_ : ℕ) : ℕ := 30
def rhoN_857 (_ : ℕ) : ℕ := 43
def rhoN_428 (i : ℕ) : ℕ := if i < 345 then rhoN_856 i else rhoN_857 i
def rhoN_858 (_ : ℕ) : ℕ := 29
def rhoN_859 (_ : ℕ) : ℕ := 42
def rhoN_429 (i : ℕ) : ℕ := if i < 347 then rhoN_858 i else rhoN_859 i
def rhoN_214 (i : ℕ) : ℕ := if i < 346 then rhoN_428 i else rhoN_429 i
def rhoN_860 (_ : ℕ) : ℕ := 39
def rhoN_861 (_ : ℕ) : ℕ := 52
def rhoN_430 (i : ℕ) : ℕ := if i < 349 then rhoN_860 i else rhoN_861 i
def rhoN_862 (_ : ℕ) : ℕ := 38
def rhoN_863 (_ : ℕ) : ℕ := 51
def rhoN_431 (i : ℕ) : ℕ := if i < 351 then rhoN_862 i else rhoN_863 i
def rhoN_215 (i : ℕ) : ℕ := if i < 350 then rhoN_430 i else rhoN_431 i
def rhoN_107 (i : ℕ) : ℕ := if i < 348 then rhoN_214 i else rhoN_215 i
def rhoN_53 (i : ℕ) : ℕ := if i < 344 then rhoN_106 i else rhoN_107 i
def rhoN_26 (i : ℕ) : ℕ := if i < 336 then rhoN_52 i else rhoN_53 i
def rhoN_864 (_ : ℕ) : ℕ := 47
def rhoN_865 (_ : ℕ) : ℕ := 46
def rhoN_432 (i : ℕ) : ℕ := if i < 353 then rhoN_864 i else rhoN_865 i
def rhoN_866 (_ : ℕ) : ℕ := 30
def rhoN_867 (_ : ℕ) : ℕ := 29
def rhoN_433 (i : ℕ) : ℕ := if i < 355 then rhoN_866 i else rhoN_867 i
def rhoN_216 (i : ℕ) : ℕ := if i < 354 then rhoN_432 i else rhoN_433 i
def rhoN_868 (_ : ℕ) : ℕ := 48
def rhoN_869 (_ : ℕ) : ℕ := 47
def rhoN_434 (i : ℕ) : ℕ := if i < 357 then rhoN_868 i else rhoN_869 i
def rhoN_870 (_ : ℕ) : ℕ := 31
def rhoN_871 (_ : ℕ) : ℕ := 30
def rhoN_435 (i : ℕ) : ℕ := if i < 359 then rhoN_870 i else rhoN_871 i
def rhoN_217 (i : ℕ) : ℕ := if i < 358 then rhoN_434 i else rhoN_435 i
def rhoN_108 (i : ℕ) : ℕ := if i < 356 then rhoN_216 i else rhoN_217 i
def rhoN_872 (_ : ℕ) : ℕ := 46
def rhoN_873 (_ : ℕ) : ℕ := 45
def rhoN_436 (i : ℕ) : ℕ := if i < 361 then rhoN_872 i else rhoN_873 i
def rhoN_874 (_ : ℕ) : ℕ := 29
def rhoN_875 (_ : ℕ) : ℕ := 28
def rhoN_437 (i : ℕ) : ℕ := if i < 363 then rhoN_874 i else rhoN_875 i
def rhoN_218 (i : ℕ) : ℕ := if i < 362 then rhoN_436 i else rhoN_437 i
def rhoN_876 (_ : ℕ) : ℕ := 55
def rhoN_877 (_ : ℕ) : ℕ := 54
def rhoN_438 (i : ℕ) : ℕ := if i < 365 then rhoN_876 i else rhoN_877 i
def rhoN_878 (_ : ℕ) : ℕ := 38
def rhoN_879 (_ : ℕ) : ℕ := 37
def rhoN_439 (i : ℕ) : ℕ := if i < 367 then rhoN_878 i else rhoN_879 i
def rhoN_219 (i : ℕ) : ℕ := if i < 366 then rhoN_438 i else rhoN_439 i
def rhoN_109 (i : ℕ) : ℕ := if i < 364 then rhoN_218 i else rhoN_219 i
def rhoN_54 (i : ℕ) : ℕ := if i < 360 then rhoN_108 i else rhoN_109 i
def rhoN_880 (_ : ℕ) : ℕ := 32
def rhoN_881 (_ : ℕ) : ℕ := 45
def rhoN_440 (i : ℕ) : ℕ := if i < 369 then rhoN_880 i else rhoN_881 i
def rhoN_882 (_ : ℕ) : ℕ := 31
def rhoN_883 (_ : ℕ) : ℕ := 44
def rhoN_441 (i : ℕ) : ℕ := if i < 371 then rhoN_882 i else rhoN_883 i
def rhoN_220 (i : ℕ) : ℕ := if i < 370 then rhoN_440 i else rhoN_441 i
def rhoN_884 (_ : ℕ) : ℕ := 33
def rhoN_885 (_ : ℕ) : ℕ := 46
def rhoN_442 (i : ℕ) : ℕ := if i < 373 then rhoN_884 i else rhoN_885 i
def rhoN_886 (_ : ℕ) : ℕ := 32
def rhoN_887 (_ : ℕ) : ℕ := 45
def rhoN_443 (i : ℕ) : ℕ := if i < 375 then rhoN_886 i else rhoN_887 i
def rhoN_221 (i : ℕ) : ℕ := if i < 374 then rhoN_442 i else rhoN_443 i
def rhoN_110 (i : ℕ) : ℕ := if i < 372 then rhoN_220 i else rhoN_221 i
def rhoN_888 (_ : ℕ) : ℕ := 31
def rhoN_889 (_ : ℕ) : ℕ := 44
def rhoN_444 (i : ℕ) : ℕ := if i < 377 then rhoN_888 i else rhoN_889 i
def rhoN_890 (_ : ℕ) : ℕ := 30
def rhoN_891 (_ : ℕ) : ℕ := 43
def rhoN_445 (i : ℕ) : ℕ := if i < 379 then rhoN_890 i else rhoN_891 i
def rhoN_222 (i : ℕ) : ℕ := if i < 378 then rhoN_444 i else rhoN_445 i
def rhoN_892 (_ : ℕ) : ℕ := 40
def rhoN_893 (_ : ℕ) : ℕ := 53
def rhoN_446 (i : ℕ) : ℕ := if i < 381 then rhoN_892 i else rhoN_893 i
def rhoN_894 (_ : ℕ) : ℕ := 39
def rhoN_895 (_ : ℕ) : ℕ := 52
def rhoN_447 (i : ℕ) : ℕ := if i < 383 then rhoN_894 i else rhoN_895 i
def rhoN_223 (i : ℕ) : ℕ := if i < 382 then rhoN_446 i else rhoN_447 i
def rhoN_111 (i : ℕ) : ℕ := if i < 380 then rhoN_222 i else rhoN_223 i
def rhoN_55 (i : ℕ) : ℕ := if i < 376 then rhoN_110 i else rhoN_111 i
def rhoN_27 (i : ℕ) : ℕ := if i < 368 then rhoN_54 i else rhoN_55 i
def rhoN_13 (i : ℕ) : ℕ := if i < 352 then rhoN_26 i else rhoN_27 i
def rhoN_6 (i : ℕ) : ℕ := if i < 320 then rhoN_12 i else rhoN_13 i
def rhoN_896 (_ : ℕ) : ℕ := 50
def rhoN_897 (_ : ℕ) : ℕ := 49
def rhoN_448 (i : ℕ) : ℕ := if i < 385 then rhoN_896 i else rhoN_897 i
def rhoN_898 (_ : ℕ) : ℕ := 33
def rhoN_899 (_ : ℕ) : ℕ := 32
def rhoN_449 (i : ℕ) : ℕ := if i < 387 then rhoN_898 i else rhoN_899 i
def rhoN_224 (i : ℕ) : ℕ := if i < 386 then rhoN_448 i else rhoN_449 i
def rhoN_900 (_ : ℕ) : ℕ := 51
def rhoN_901 (_ : ℕ) : ℕ := 50
def rhoN_450 (i : ℕ) : ℕ := if i < 389 then rhoN_900 i else rhoN_901 i
def rhoN_902 (_ : ℕ) : ℕ := 34
def rhoN_903 (_ : ℕ) : ℕ := 33
def rhoN_451 (i : ℕ) : ℕ := if i < 391 then rhoN_902 i else rhoN_903 i
def rhoN_225 (i : ℕ) : ℕ := if i < 390 then rhoN_450 i else rhoN_451 i
def rhoN_112 (i : ℕ) : ℕ := if i < 388 then rhoN_224 i else rhoN_225 i
def rhoN_904 (_ : ℕ) : ℕ := 43
def rhoN_905 (_ : ℕ) : ℕ := 42
def rhoN_452 (i : ℕ) : ℕ := if i < 393 then rhoN_904 i else rhoN_905 i
def rhoN_906 (_ : ℕ) : ℕ := 26
def rhoN_907 (_ : ℕ) : ℕ := 25
def rhoN_453 (i : ℕ) : ℕ := if i < 395 then rhoN_906 i else rhoN_907 i
def rhoN_226 (i : ℕ) : ℕ := if i < 394 then rhoN_452 i else rhoN_453 i
def rhoN_908 (_ : ℕ) : ℕ := 52
def rhoN_909 (_ : ℕ) : ℕ := 51
def rhoN_454 (i : ℕ) : ℕ := if i < 397 then rhoN_908 i else rhoN_909 i
def rhoN_910 (_ : ℕ) : ℕ := 35
def rhoN_911 (_ : ℕ) : ℕ := 34
def rhoN_455 (i : ℕ) : ℕ := if i < 399 then rhoN_910 i else rhoN_911 i
def rhoN_227 (i : ℕ) : ℕ := if i < 398 then rhoN_454 i else rhoN_455 i
def rhoN_113 (i : ℕ) : ℕ := if i < 396 then rhoN_226 i else rhoN_227 i
def rhoN_56 (i : ℕ) : ℕ := if i < 392 then rhoN_112 i else rhoN_113 i
def rhoN_912 (_ : ℕ) : ℕ := 35
def rhoN_913 (_ : ℕ) : ℕ := 48
def rhoN_456 (i : ℕ) : ℕ := if i < 401 then rhoN_912 i else rhoN_913 i
def rhoN_914 (_ : ℕ) : ℕ := 34
def rhoN_915 (_ : ℕ) : ℕ := 47
def rhoN_457 (i : ℕ) : ℕ := if i < 403 then rhoN_914 i else rhoN_915 i
def rhoN_228 (i : ℕ) : ℕ := if i < 402 then rhoN_456 i else rhoN_457 i
def rhoN_916 (_ : ℕ) : ℕ := 36
def rhoN_917 (_ : ℕ) : ℕ := 49
def rhoN_458 (i : ℕ) : ℕ := if i < 405 then rhoN_916 i else rhoN_917 i
def rhoN_918 (_ : ℕ) : ℕ := 35
def rhoN_919 (_ : ℕ) : ℕ := 48
def rhoN_459 (i : ℕ) : ℕ := if i < 407 then rhoN_918 i else rhoN_919 i
def rhoN_229 (i : ℕ) : ℕ := if i < 406 then rhoN_458 i else rhoN_459 i
def rhoN_114 (i : ℕ) : ℕ := if i < 404 then rhoN_228 i else rhoN_229 i
def rhoN_920 (_ : ℕ) : ℕ := 12
def rhoN_921 (_ : ℕ) : ℕ := 41
def rhoN_460 (i : ℕ) : ℕ := if i < 409 then rhoN_920 i else rhoN_921 i
def rhoN_922 (_ : ℕ) : ℕ := 11
def rhoN_923 (_ : ℕ) : ℕ := 40
def rhoN_461 (i : ℕ) : ℕ := if i < 411 then rhoN_922 i else rhoN_923 i
def rhoN_230 (i : ℕ) : ℕ := if i < 410 then rhoN_460 i else rhoN_461 i
def rhoN_924 (_ : ℕ) : ℕ := 37
def rhoN_925 (_ : ℕ) : ℕ := 50
def rhoN_462 (i : ℕ) : ℕ := if i < 413 then rhoN_924 i else rhoN_925 i
def rhoN_926 (_ : ℕ) : ℕ := 36
def rhoN_927 (_ : ℕ) : ℕ := 49
def rhoN_463 (i : ℕ) : ℕ := if i < 415 then rhoN_926 i else rhoN_927 i
def rhoN_231 (i : ℕ) : ℕ := if i < 414 then rhoN_462 i else rhoN_463 i
def rhoN_115 (i : ℕ) : ℕ := if i < 412 then rhoN_230 i else rhoN_231 i
def rhoN_57 (i : ℕ) : ℕ := if i < 408 then rhoN_114 i else rhoN_115 i
def rhoN_28 (i : ℕ) : ℕ := if i < 400 then rhoN_56 i else rhoN_57 i
def rhoN_928 (_ : ℕ) : ℕ := 49
def rhoN_929 (_ : ℕ) : ℕ := 48
def rhoN_464 (i : ℕ) : ℕ := if i < 417 then rhoN_928 i else rhoN_929 i
def rhoN_930 (_ : ℕ) : ℕ := 32
def rhoN_931 (_ : ℕ) : ℕ := 31
def rhoN_465 (i : ℕ) : ℕ := if i < 419 then rhoN_930 i else rhoN_931 i
def rhoN_232 (i : ℕ) : ℕ := if i < 418 then rhoN_464 i else rhoN_465 i
def rhoN_932 (_ : ℕ) : ℕ := 50
def rhoN_933 (_ : ℕ) : ℕ := 49
def rhoN_466 (i : ℕ) : ℕ := if i < 421 then rhoN_932 i else rhoN_933 i
def rhoN_934 (_ : ℕ) : ℕ := 33
def rhoN_935 (_ : ℕ) : ℕ := 32
def rhoN_467 (i : ℕ) : ℕ := if i < 423 then rhoN_934 i else rhoN_935 i
def rhoN_233 (i : ℕ) : ℕ := if i < 422 then rhoN_466 i else rhoN_467 i
def rhoN_116 (i : ℕ) : ℕ := if i < 420 then rhoN_232 i else rhoN_233 i
def rhoN_936 (_ : ℕ) : ℕ := 42
def rhoN_937 (_ : ℕ) : ℕ := 41
def rhoN_468 (i : ℕ) : ℕ := if i < 425 then rhoN_936 i else rhoN_937 i
def rhoN_938 (_ : ℕ) : ℕ := 25
def rhoN_939 (_ : ℕ) : ℕ := 24
def rhoN_469 (i : ℕ) : ℕ := if i < 427 then rhoN_938 i else rhoN_939 i
def rhoN_234 (i : ℕ) : ℕ := if i < 426 then rhoN_468 i else rhoN_469 i
def rhoN_940 (_ : ℕ) : ℕ := 51
def rhoN_941 (_ : ℕ) : ℕ := 50
def rhoN_470 (i : ℕ) : ℕ := if i < 429 then rhoN_940 i else rhoN_941 i
def rhoN_942 (_ : ℕ) : ℕ := 34
def rhoN_943 (_ : ℕ) : ℕ := 33
def rhoN_471 (i : ℕ) : ℕ := if i < 431 then rhoN_942 i else rhoN_943 i
def rhoN_235 (i : ℕ) : ℕ := if i < 430 then rhoN_470 i else rhoN_471 i
def rhoN_117 (i : ℕ) : ℕ := if i < 428 then rhoN_234 i else rhoN_235 i
def rhoN_58 (i : ℕ) : ℕ := if i < 424 then rhoN_116 i else rhoN_117 i
def rhoN_944 (_ : ℕ) : ℕ := 34
def rhoN_945 (_ : ℕ) : ℕ := 47
def rhoN_472 (i : ℕ) : ℕ := if i < 433 then rhoN_944 i else rhoN_945 i
def rhoN_946 (_ : ℕ) : ℕ := 33
def rhoN_947 (_ : ℕ) : ℕ := 46
def rhoN_473 (i : ℕ) : ℕ := if i < 435 then rhoN_946 i else rhoN_947 i
def rhoN_236 (i : ℕ) : ℕ := if i < 434 then rhoN_472 i else rhoN_473 i
def rhoN_948 (_ : ℕ) : ℕ := 35
def rhoN_949 (_ : ℕ) : ℕ := 48
def rhoN_474 (i : ℕ) : ℕ := if i < 437 then rhoN_948 i else rhoN_949 i
def rhoN_950 (_ : ℕ) : ℕ := 34
def rhoN_951 (_ : ℕ) : ℕ := 47
def rhoN_475 (i : ℕ) : ℕ := if i < 439 then rhoN_950 i else rhoN_951 i
def rhoN_237 (i : ℕ) : ℕ := if i < 438 then rhoN_474 i else rhoN_475 i
def rhoN_118 (i : ℕ) : ℕ := if i < 436 then rhoN_236 i else rhoN_237 i
def rhoN_952 (_ : ℕ) : ℕ := 11
def rhoN_953 (_ : ℕ) : ℕ := 40
def rhoN_476 (i : ℕ) : ℕ := if i < 441 then rhoN_952 i else rhoN_953 i
def rhoN_954 (_ : ℕ) : ℕ := 10
def rhoN_955 (_ : ℕ) : ℕ := 39
def rhoN_477 (i : ℕ) : ℕ := if i < 443 then rhoN_954 i else rhoN_955 i
def rhoN_238 (i : ℕ) : ℕ := if i < 442 then rhoN_476 i else rhoN_477 i
def rhoN_956 (_ : ℕ) : ℕ := 36
def rhoN_957 (_ : ℕ) : ℕ := 49
def rhoN_478 (i : ℕ) : ℕ := if i < 445 then rhoN_956 i else rhoN_957 i
def rhoN_958 (_ : ℕ) : ℕ := 35
def rhoN_959 (_ : ℕ) : ℕ := 48
def rhoN_479 (i : ℕ) : ℕ := if i < 447 then rhoN_958 i else rhoN_959 i
def rhoN_239 (i : ℕ) : ℕ := if i < 446 then rhoN_478 i else rhoN_479 i
def rhoN_119 (i : ℕ) : ℕ := if i < 444 then rhoN_238 i else rhoN_239 i
def rhoN_59 (i : ℕ) : ℕ := if i < 440 then rhoN_118 i else rhoN_119 i
def rhoN_29 (i : ℕ) : ℕ := if i < 432 then rhoN_58 i else rhoN_59 i
def rhoN_14 (i : ℕ) : ℕ := if i < 416 then rhoN_28 i else rhoN_29 i
def rhoN_960 (_ : ℕ) : ℕ := 45
def rhoN_961 (_ : ℕ) : ℕ := 44
def rhoN_480 (i : ℕ) : ℕ := if i < 449 then rhoN_960 i else rhoN_961 i
def rhoN_962 (_ : ℕ) : ℕ := 28
def rhoN_963 (_ : ℕ) : ℕ := 27
def rhoN_481 (i : ℕ) : ℕ := if i < 451 then rhoN_962 i else rhoN_963 i
def rhoN_240 (i : ℕ) : ℕ := if i < 450 then rhoN_480 i else rhoN_481 i
def rhoN_964 (_ : ℕ) : ℕ := 46
def rhoN_965 (_ : ℕ) : ℕ := 45
def rhoN_482 (i : ℕ) : ℕ := if i < 453 then rhoN_964 i else rhoN_965 i
def rhoN_966 (_ : ℕ) : ℕ := 29
def rhoN_967 (_ : ℕ) : ℕ := 28
def rhoN_483 (i : ℕ) : ℕ := if i < 455 then rhoN_966 i else rhoN_967 i
def rhoN_241 (i : ℕ) : ℕ := if i < 454 then rhoN_482 i else rhoN_483 i
def rhoN_120 (i : ℕ) : ℕ := if i < 452 then rhoN_240 i else rhoN_241 i
def rhoN_968 (_ : ℕ) : ℕ := 44
def rhoN_969 (_ : ℕ) : ℕ := 43
def rhoN_484 (i : ℕ) : ℕ := if i < 457 then rhoN_968 i else rhoN_969 i
def rhoN_970 (_ : ℕ) : ℕ := 27
def rhoN_971 (_ : ℕ) : ℕ := 26
def rhoN_485 (i : ℕ) : ℕ := if i < 459 then rhoN_970 i else rhoN_971 i
def rhoN_242 (i : ℕ) : ℕ := if i < 458 then rhoN_484 i else rhoN_485 i
def rhoN_972 (_ : ℕ) : ℕ := 53
def rhoN_973 (_ : ℕ) : ℕ := 52
def rhoN_486 (i : ℕ) : ℕ := if i < 461 then rhoN_972 i else rhoN_973 i
def rhoN_974 (_ : ℕ) : ℕ := 36
def rhoN_975 (_ : ℕ) : ℕ := 35
def rhoN_487 (i : ℕ) : ℕ := if i < 463 then rhoN_974 i else rhoN_975 i
def rhoN_243 (i : ℕ) : ℕ := if i < 462 then rhoN_486 i else rhoN_487 i
def rhoN_121 (i : ℕ) : ℕ := if i < 460 then rhoN_242 i else rhoN_243 i
def rhoN_60 (i : ℕ) : ℕ := if i < 456 then rhoN_120 i else rhoN_121 i
def rhoN_976 (_ : ℕ) : ℕ := 14
def rhoN_977 (_ : ℕ) : ℕ := 43
def rhoN_488 (i : ℕ) : ℕ := if i < 465 then rhoN_976 i else rhoN_977 i
def rhoN_978 (_ : ℕ) : ℕ := 13
def rhoN_979 (_ : ℕ) : ℕ := 42
def rhoN_489 (i : ℕ) : ℕ := if i < 467 then rhoN_978 i else rhoN_979 i
def rhoN_244 (i : ℕ) : ℕ := if i < 466 then rhoN_488 i else rhoN_489 i
def rhoN_980 (_ : ℕ) : ℕ := 15
def rhoN_981 (_ : ℕ) : ℕ := 44
def rhoN_490 (i : ℕ) : ℕ := if i < 469 then rhoN_980 i else rhoN_981 i
def rhoN_982 (_ : ℕ) : ℕ := 14
def rhoN_983 (_ : ℕ) : ℕ := 43
def rhoN_491 (i : ℕ) : ℕ := if i < 471 then rhoN_982 i else rhoN_983 i
def rhoN_245 (i : ℕ) : ℕ := if i < 470 then rhoN_490 i else rhoN_491 i
def rhoN_122 (i : ℕ) : ℕ := if i < 468 then rhoN_244 i else rhoN_245 i
def rhoN_984 (_ : ℕ) : ℕ := 13
def rhoN_985 (_ : ℕ) : ℕ := 42
def rhoN_492 (i : ℕ) : ℕ := if i < 473 then rhoN_984 i else rhoN_985 i
def rhoN_986 (_ : ℕ) : ℕ := 12
def rhoN_987 (_ : ℕ) : ℕ := 41
def rhoN_493 (i : ℕ) : ℕ := if i < 475 then rhoN_986 i else rhoN_987 i
def rhoN_246 (i : ℕ) : ℕ := if i < 474 then rhoN_492 i else rhoN_493 i
def rhoN_988 (_ : ℕ) : ℕ := 38
def rhoN_989 (_ : ℕ) : ℕ := 51
def rhoN_494 (i : ℕ) : ℕ := if i < 477 then rhoN_988 i else rhoN_989 i
def rhoN_990 (_ : ℕ) : ℕ := 37
def rhoN_991 (_ : ℕ) : ℕ := 50
def rhoN_495 (i : ℕ) : ℕ := if i < 479 then rhoN_990 i else rhoN_991 i
def rhoN_247 (i : ℕ) : ℕ := if i < 478 then rhoN_494 i else rhoN_495 i
def rhoN_123 (i : ℕ) : ℕ := if i < 476 then rhoN_246 i else rhoN_247 i
def rhoN_61 (i : ℕ) : ℕ := if i < 472 then rhoN_122 i else rhoN_123 i
def rhoN_30 (i : ℕ) : ℕ := if i < 464 then rhoN_60 i else rhoN_61 i
def rhoN_992 (_ : ℕ) : ℕ := 48
def rhoN_993 (_ : ℕ) : ℕ := 47
def rhoN_496 (i : ℕ) : ℕ := if i < 481 then rhoN_992 i else rhoN_993 i
def rhoN_994 (_ : ℕ) : ℕ := 31
def rhoN_995 (_ : ℕ) : ℕ := 30
def rhoN_497 (i : ℕ) : ℕ := if i < 483 then rhoN_994 i else rhoN_995 i
def rhoN_248 (i : ℕ) : ℕ := if i < 482 then rhoN_496 i else rhoN_497 i
def rhoN_996 (_ : ℕ) : ℕ := 49
def rhoN_997 (_ : ℕ) : ℕ := 48
def rhoN_498 (i : ℕ) : ℕ := if i < 485 then rhoN_996 i else rhoN_997 i
def rhoN_998 (_ : ℕ) : ℕ := 32
def rhoN_999 (_ : ℕ) : ℕ := 31
def rhoN_499 (i : ℕ) : ℕ := if i < 487 then rhoN_998 i else rhoN_999 i
def rhoN_249 (i : ℕ) : ℕ := if i < 486 then rhoN_498 i else rhoN_499 i
def rhoN_124 (i : ℕ) : ℕ := if i < 484 then rhoN_248 i else rhoN_249 i
def rhoN_1000 (_ : ℕ) : ℕ := 47
def rhoN_1001 (_ : ℕ) : ℕ := 46
def rhoN_500 (i : ℕ) : ℕ := if i < 489 then rhoN_1000 i else rhoN_1001 i
def rhoN_1002 (_ : ℕ) : ℕ := 30
def rhoN_1003 (_ : ℕ) : ℕ := 29
def rhoN_501 (i : ℕ) : ℕ := if i < 491 then rhoN_1002 i else rhoN_1003 i
def rhoN_250 (i : ℕ) : ℕ := if i < 490 then rhoN_500 i else rhoN_501 i
def rhoN_1004 (_ : ℕ) : ℕ := 56
def rhoN_1005 (_ : ℕ) : ℕ := 55
def rhoN_502 (i : ℕ) : ℕ := if i < 493 then rhoN_1004 i else rhoN_1005 i
def rhoN_1006 (_ : ℕ) : ℕ := 39
def rhoN_1007 (_ : ℕ) : ℕ := 38
def rhoN_503 (i : ℕ) : ℕ := if i < 495 then rhoN_1006 i else rhoN_1007 i
def rhoN_251 (i : ℕ) : ℕ := if i < 494 then rhoN_502 i else rhoN_503 i
def rhoN_125 (i : ℕ) : ℕ := if i < 492 then rhoN_250 i else rhoN_251 i
def rhoN_62 (i : ℕ) : ℕ := if i < 488 then rhoN_124 i else rhoN_125 i
def rhoN_1008 (_ : ℕ) : ℕ := 33
def rhoN_1009 (_ : ℕ) : ℕ := 46
def rhoN_504 (i : ℕ) : ℕ := if i < 497 then rhoN_1008 i else rhoN_1009 i
def rhoN_1010 (_ : ℕ) : ℕ := 32
def rhoN_1011 (_ : ℕ) : ℕ := 45
def rhoN_505 (i : ℕ) : ℕ := if i < 499 then rhoN_1010 i else rhoN_1011 i
def rhoN_252 (i : ℕ) : ℕ := if i < 498 then rhoN_504 i else rhoN_505 i
def rhoN_1012 (_ : ℕ) : ℕ := 34
def rhoN_1013 (_ : ℕ) : ℕ := 47
def rhoN_506 (i : ℕ) : ℕ := if i < 501 then rhoN_1012 i else rhoN_1013 i
def rhoN_1014 (_ : ℕ) : ℕ := 33
def rhoN_1015 (_ : ℕ) : ℕ := 46
def rhoN_507 (i : ℕ) : ℕ := if i < 503 then rhoN_1014 i else rhoN_1015 i
def rhoN_253 (i : ℕ) : ℕ := if i < 502 then rhoN_506 i else rhoN_507 i
def rhoN_126 (i : ℕ) : ℕ := if i < 500 then rhoN_252 i else rhoN_253 i
def rhoN_1016 (_ : ℕ) : ℕ := 32
def rhoN_1017 (_ : ℕ) : ℕ := 45
def rhoN_508 (i : ℕ) : ℕ := if i < 505 then rhoN_1016 i else rhoN_1017 i
def rhoN_1018 (_ : ℕ) : ℕ := 31
def rhoN_1019 (_ : ℕ) : ℕ := 44
def rhoN_509 (i : ℕ) : ℕ := if i < 507 then rhoN_1018 i else rhoN_1019 i
def rhoN_254 (i : ℕ) : ℕ := if i < 506 then rhoN_508 i else rhoN_509 i
def rhoN_1020 (_ : ℕ) : ℕ := 41
def rhoN_1021 (_ : ℕ) : ℕ := 54
def rhoN_510 (i : ℕ) : ℕ := if i < 509 then rhoN_1020 i else rhoN_1021 i
def rhoN_1022 (_ : ℕ) : ℕ := 40
def rhoN_1023 (_ : ℕ) : ℕ := 53
def rhoN_511 (i : ℕ) : ℕ := if i < 511 then rhoN_1022 i else rhoN_1023 i
def rhoN_255 (i : ℕ) : ℕ := if i < 510 then rhoN_510 i else rhoN_511 i
def rhoN_127 (i : ℕ) : ℕ := if i < 508 then rhoN_254 i else rhoN_255 i
def rhoN_63 (i : ℕ) : ℕ := if i < 504 then rhoN_126 i else rhoN_127 i
def rhoN_31 (i : ℕ) : ℕ := if i < 496 then rhoN_62 i else rhoN_63 i
def rhoN_15 (i : ℕ) : ℕ := if i < 480 then rhoN_30 i else rhoN_31 i
def rhoN_7 (i : ℕ) : ℕ := if i < 448 then rhoN_14 i else rhoN_15 i
def rhoN_3 (i : ℕ) : ℕ := if i < 384 then rhoN_6 i else rhoN_7 i
def rhoN_1 (i : ℕ) : ℕ := if i < 256 then rhoN_2 i else rhoN_3 i

def rho (i : Fin 512) : ℕ := rhoN_1 (i : ℕ)

theorem rho_init : rho (enc T.init) = 62 := by decide

theorem rho_goal : ∀ s : State (Fin 9), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step_0 : ∀ s : State (Fin 9),
    s.Sat (⟨0, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, false⟩, ⟨0, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_1 : ∀ s : State (Fin 9),
    s.Sat (⟨0, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, false⟩, ⟨4, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_2 : ∀ s : State (Fin 9),
    s.Sat (⟨0, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, false⟩, ⟨8, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_3 : ∀ s : State (Fin 9),
    s.Sat (⟨0, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, true⟩, ⟨4, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_4 : ∀ s : State (Fin 9),
    s.Sat (⟨1, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨7, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_5 : ∀ s : State (Fin 9),
    s.Sat (⟨2, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, false⟩, ⟨3, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_6 : ∀ s : State (Fin 9),
    s.Sat (⟨2, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, false⟩, ⟨8, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_7 : ∀ s : State (Fin 9),
    s.Sat (⟨2, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨8, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_8 : ∀ s : State (Fin 9),
    s.Sat (⟨3, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, false⟩, ⟨2, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_9 : ∀ s : State (Fin 9),
    s.Sat (⟨3, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, false⟩, ⟨6, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_10 : ∀ s : State (Fin 9),
    s.Sat (⟨3, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, true⟩, ⟨2, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_11 : ∀ s : State (Fin 9),
    s.Sat (⟨3, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, true⟩, ⟨3, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_12 : ∀ s : State (Fin 9),
    s.Sat (⟨4, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨7, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_13 : ∀ s : State (Fin 9),
    s.Sat (⟨4, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨1, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_14 : ∀ s : State (Fin 9),
    s.Sat (⟨4, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨1, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_15 : ∀ s : State (Fin 9),
    s.Sat (⟨4, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨4, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_16 : ∀ s : State (Fin 9),
    s.Sat (⟨5, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, false⟩, ⟨6, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_17 : ∀ s : State (Fin 9),
    s.Sat (⟨5, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, true⟩, ⟨5, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_18 : ∀ s : State (Fin 9),
    s.Sat (⟨5, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, true⟩, ⟨6, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_19 : ∀ s : State (Fin 9),
    s.Sat (⟨6, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, false⟩, ⟨3, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_20 : ∀ s : State (Fin 9),
    s.Sat (⟨6, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨3, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_21 : ∀ s : State (Fin 9),
    s.Sat (⟨6, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨5, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_22 : ∀ s : State (Fin 9),
    s.Sat (⟨6, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨6, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_23 : ∀ s : State (Fin 9),
    s.Sat (⟨7, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, false⟩, ⟨5, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_24 : ∀ s : State (Fin 9),
    s.Sat (⟨7, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, false⟩, ⟨7, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_25 : ∀ s : State (Fin 9),
    s.Sat (⟨7, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, true⟩, ⟨5, true⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_26 : ∀ s : State (Fin 9),
    s.Sat (⟨8, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨8, false⟩, ⟨0, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_27 : ∀ s : State (Fin 9),
    s.Sat (⟨8, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨8, false⟩, ⟨2, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_28 : ∀ s : State (Fin 9),
    s.Sat (⟨8, false⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨8, false⟩, ⟨8, false⟩⟩ : Action (Fin 9)))) := by decide

theorem rho_step_29 : ∀ s : State (Fin 9),
    s.Sat (⟨8, true⟩ : Lit (Fin 9)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨8, true⟩, ⟨0, true⟩⟩ : Action (Fin 9)))) := by decide

theorem mem_actL : ∀ a : Action (Fin 9), a ∈ actL ↔
    a = (⟨⟨0, false⟩, ⟨0, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨0, false⟩, ⟨4, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨0, false⟩, ⟨8, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨0, true⟩, ⟨4, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨1, true⟩, ⟨7, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨2, false⟩, ⟨3, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨2, false⟩, ⟨8, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨2, true⟩, ⟨8, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨3, false⟩, ⟨2, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨3, false⟩, ⟨6, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨3, true⟩, ⟨2, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨3, true⟩, ⟨3, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨4, false⟩, ⟨7, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨4, true⟩, ⟨1, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨4, true⟩, ⟨1, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨4, true⟩, ⟨4, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨5, false⟩, ⟨6, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨5, true⟩, ⟨5, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨5, true⟩, ⟨6, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨6, false⟩, ⟨3, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨6, true⟩, ⟨3, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨6, true⟩, ⟨5, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨6, true⟩, ⟨6, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨7, false⟩, ⟨5, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨7, false⟩, ⟨7, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨7, true⟩, ⟨5, true⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨8, false⟩, ⟨0, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨8, false⟩, ⟨2, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨8, false⟩, ⟨8, false⟩⟩ : Action (Fin 9)) ∨
    a = (⟨⟨8, true⟩, ⟨0, true⟩⟩ : Action (Fin 9)) := by
  intro a; simp [actL]

theorem rho_step : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by
  intro s a ha hp
  rw [mem_actL] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rho_step_0 s hp
  · exact rho_step_1 s hp
  · exact rho_step_2 s hp
  · exact rho_step_3 s hp
  · exact rho_step_4 s hp
  · exact rho_step_5 s hp
  · exact rho_step_6 s hp
  · exact rho_step_7 s hp
  · exact rho_step_8 s hp
  · exact rho_step_9 s hp
  · exact rho_step_10 s hp
  · exact rho_step_11 s hp
  · exact rho_step_12 s hp
  · exact rho_step_13 s hp
  · exact rho_step_14 s hp
  · exact rho_step_15 s hp
  · exact rho_step_16 s hp
  · exact rho_step_17 s hp
  · exact rho_step_18 s hp
  · exact rho_step_19 s hp
  · exact rho_step_20 s hp
  · exact rho_step_21 s hp
  · exact rho_step_22 s hp
  · exact rho_step_23 s hp
  · exact rho_step_24 s hp
  · exact rho_step_25 s hp
  · exact rho_step_26 s hp
  · exact rho_step_27 s hp
  · exact rho_step_28 s hp
  · exact rho_step_29 s hp

/-- The potential induction for the length. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 9)) (π : List (Action (Fin 9))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], _, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- An explicit `62`-step plan. -/
def plan : List (Action (Fin 9)) := [
  ⟨⟨4, false⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨8, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨8, false⟩⟩,
  ⟨⟨8, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, false⟩, ⟨7, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, false⟩, ⟨7, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, false⟩⟩,
  ⟨⟨8, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨8, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, false⟩, ⟨7, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨8, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨6, true⟩, ⟨3, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨8, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨8, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨7, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, false⟩, ⟨7, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 62 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 62 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 62 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 62` on `9` variables.** -/
theorem T_minLen : minLen T = 62 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 9 := by decide

/-! ### `T` is single-`D`-SCC (`SCCRed.OneClass`)

`D` has no Hamiltonian cycle, so we exhibit a DEP-edge path `u -> 0` and `0 -> v` for every
variable `u`, `v`: then `u -> 0 -> v` is a `DepReach`.  The `13` edge lemmas below are the
`D`-edges used; each is one action of `actL` (`by decide`).
-/

theorem edge_0_4 : ACap.Dep T 0 4 := ⟨⟨⟨0, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_0_8 : ACap.Dep T 0 8 := ⟨⟨⟨0, false⟩, ⟨8, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_1_7 : ACap.Dep T 1 7 := ⟨⟨⟨1, true⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_2_3 : ACap.Dep T 2 3 := ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_2_8 : ACap.Dep T 2 8 := ⟨⟨⟨2, false⟩, ⟨8, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_3_2 : ACap.Dep T 3 2 := ⟨⟨⟨3, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_1 : ACap.Dep T 4 1 := ⟨⟨⟨4, true⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_7 : ACap.Dep T 4 7 := ⟨⟨⟨4, false⟩, ⟨7, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_5_6 : ACap.Dep T 5 6 := ⟨⟨⟨5, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_6_3 : ACap.Dep T 6 3 := ⟨⟨⟨6, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_7_5 : ACap.Dep T 7 5 := ⟨⟨⟨7, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_8_0 : ACap.Dep T 8 0 := ⟨⟨⟨8, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_8_2 : ACap.Dep T 8 2 := ⟨⟨⟨8, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩

theorem reach_to_root : ∀ u : Fin 9, ACap.DepReach T u 0 := by
  intro u
  fin_cases u
  · exact ACap.depReach_refl _ _
  · exact (ACap.dep_single (edge_1_7)).trans ((ACap.dep_single (edge_7_5)).trans ((ACap.dep_single (edge_5_6)).trans ((ACap.dep_single (edge_6_3)).trans ((ACap.dep_single (edge_3_2)).trans ((ACap.dep_single (edge_2_8)).trans (ACap.dep_single (edge_8_0)))))))
  · exact (ACap.dep_single (edge_2_8)).trans (ACap.dep_single (edge_8_0))
  · exact (ACap.dep_single (edge_3_2)).trans ((ACap.dep_single (edge_2_8)).trans (ACap.dep_single (edge_8_0)))
  · exact (ACap.dep_single (edge_4_7)).trans ((ACap.dep_single (edge_7_5)).trans ((ACap.dep_single (edge_5_6)).trans ((ACap.dep_single (edge_6_3)).trans ((ACap.dep_single (edge_3_2)).trans ((ACap.dep_single (edge_2_8)).trans (ACap.dep_single (edge_8_0)))))))
  · exact (ACap.dep_single (edge_5_6)).trans ((ACap.dep_single (edge_6_3)).trans ((ACap.dep_single (edge_3_2)).trans ((ACap.dep_single (edge_2_8)).trans (ACap.dep_single (edge_8_0)))))
  · exact (ACap.dep_single (edge_6_3)).trans ((ACap.dep_single (edge_3_2)).trans ((ACap.dep_single (edge_2_8)).trans (ACap.dep_single (edge_8_0))))
  · exact (ACap.dep_single (edge_7_5)).trans ((ACap.dep_single (edge_5_6)).trans ((ACap.dep_single (edge_6_3)).trans ((ACap.dep_single (edge_3_2)).trans ((ACap.dep_single (edge_2_8)).trans (ACap.dep_single (edge_8_0))))))
  · exact ACap.dep_single (edge_8_0)

theorem reach_from_root : ∀ v : Fin 9, ACap.DepReach T 0 v := by
  intro v
  fin_cases v
  · exact ACap.depReach_refl _ _
  · exact (ACap.dep_single (edge_0_4)).trans (ACap.dep_single (edge_4_1))
  · exact (ACap.dep_single (edge_0_8)).trans (ACap.dep_single (edge_8_2))
  · exact (ACap.dep_single (edge_0_8)).trans ((ACap.dep_single (edge_8_2)).trans (ACap.dep_single (edge_2_3)))
  · exact ACap.dep_single (edge_0_4)
  · exact (ACap.dep_single (edge_0_4)).trans ((ACap.dep_single (edge_4_7)).trans (ACap.dep_single (edge_7_5)))
  · exact (ACap.dep_single (edge_0_4)).trans ((ACap.dep_single (edge_4_7)).trans ((ACap.dep_single (edge_7_5)).trans (ACap.dep_single (edge_5_6))))
  · exact (ACap.dep_single (edge_0_4)).trans (ACap.dep_single (edge_4_7))
  · exact ACap.dep_single (edge_0_8)

/-- **`T` is in the one open case**: `D` is strongly connected on the effect variables. -/
theorem T_oneClass : SCCRed.OneClass T := by
  intro u _ v _
  exact (reach_to_root u).trans (reach_from_root v)

/-! ### What the instance forces of the run-bound parameter `p`

`SCCRed.minLen_le_of_oneClass` says every solvable single-class task has `minLen <= n * p n`, so
`minLen T = 62` on `9` variables forces `p 9 >= 7` — one more than the structural floor
`p n >= n - 1` (`Strips11.RunParamGround.shortRunBound_ge_succ`) whenever `7 > 9 - 1`.
-/

theorem runBound_at {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 7 ≤ p 9 := by
  have hb := SCCRed.minLen_le_of_oneClass (p := p) h T_oneClass T_solvable
  rw [T_minLen] at hb
  omega

end M9Cert
end Strips11

#print axioms Strips11.M9Cert.T_minLen
#print axioms Strips11.M9Cert.T_oneClass
#print axioms Strips11.M9Cert.runBound_at

#check @Strips11.M9Cert.T_minLen
#check @Strips11.M9Cert.T_oneClass
#check @Strips11.M9Cert.runBound_at
