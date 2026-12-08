import Strips11.Bellman
import Strips11.SCCReduction

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Strips11
namespace M10Cert

open Witness

local instance : Fintype (Action (Fin 10)) :=
  Fintype.ofEquiv (Lit (Fin 10) × Lit (Fin 10))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The total goal: one literal per variable. -/
def goalL : List (Lit (Fin 10)) := [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, false⟩, ⟨7, false⟩, ⟨8, true⟩, ⟨9, true⟩]

/-- The 39 actions. -/
def actL : List (Action (Fin 10)) := [
  ⟨⟨0, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨7, false⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, false⟩, ⟨7, false⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨2, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨2, true⟩, ⟨9, true⟩⟩,
  ⟨⟨3, false⟩, ⟨8, false⟩⟩,
  ⟨⟨3, true⟩, ⟨8, true⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨9, false⟩⟩,
  ⟨⟨6, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, true⟩, ⟨9, true⟩⟩,
  ⟨⟨7, false⟩, ⟨0, false⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨7, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, true⟩, ⟨1, true⟩⟩,
  ⟨⟨7, true⟩, ⟨7, true⟩⟩,
  ⟨⟨8, false⟩, ⟨6, false⟩⟩,
  ⟨⟨8, true⟩, ⟨6, true⟩⟩,
  ⟨⟨8, true⟩, ⟨8, true⟩⟩,
  ⟨⟨9, false⟩, ⟨2, false⟩⟩,
  ⟨⟨9, false⟩, ⟨9, false⟩⟩,
  ⟨⟨9, true⟩, ⟨2, true⟩⟩,
  ⟨⟨9, true⟩, ⟨6, true⟩⟩
  ]

/-- The task: all-false start, total goal, 39 actions. -/
def T : Task (Fin 10) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 10)) : ℕ := ∑ v : Fin 10, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 10)) : encv s < 1024 := by
  have h : ∀ t : State (Fin 10), encv t < 1024 := by decide
  exact h s

def enc (s : State (Fin 10)) : Fin 1024 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state (`1000` if there is none).

`rho` is a balanced binary decision tree over the `1024` codes, so one evaluation costs `log2`
steps, not `1024` (a flat `match` at this size makes the kernel evaluations OOM). -/
def rhoN_1024 (_ : ℕ) : ℕ := 77
def rhoN_1025 (_ : ℕ) : ℕ := 76
def rhoN_512 (i : ℕ) : ℕ := if i < 1 then rhoN_1024 i else rhoN_1025 i
def rhoN_1026 (_ : ℕ) : ℕ := 64
def rhoN_1027 (_ : ℕ) : ℕ := 63
def rhoN_513 (i : ℕ) : ℕ := if i < 3 then rhoN_1026 i else rhoN_1027 i
def rhoN_256 (i : ℕ) : ℕ := if i < 2 then rhoN_512 i else rhoN_513 i
def rhoN_1028 (_ : ℕ) : ℕ := 58
def rhoN_1029 (_ : ℕ) : ℕ := 49
def rhoN_514 (i : ℕ) : ℕ := if i < 5 then rhoN_1028 i else rhoN_1029 i
def rhoN_1030 (_ : ℕ) : ℕ := 45
def rhoN_1031 (_ : ℕ) : ℕ := 36
def rhoN_515 (i : ℕ) : ℕ := if i < 7 then rhoN_1030 i else rhoN_1031 i
def rhoN_257 (i : ℕ) : ℕ := if i < 6 then rhoN_514 i else rhoN_515 i
def rhoN_128 (i : ℕ) : ℕ := if i < 4 then rhoN_256 i else rhoN_257 i
def rhoN_1032 (_ : ℕ) : ℕ := 58
def rhoN_1033 (_ : ℕ) : ℕ := 57
def rhoN_516 (i : ℕ) : ℕ := if i < 9 then rhoN_1032 i else rhoN_1033 i
def rhoN_1034 (_ : ℕ) : ℕ := 45
def rhoN_1035 (_ : ℕ) : ℕ := 44
def rhoN_517 (i : ℕ) : ℕ := if i < 11 then rhoN_1034 i else rhoN_1035 i
def rhoN_258 (i : ℕ) : ℕ := if i < 10 then rhoN_516 i else rhoN_517 i
def rhoN_1036 (_ : ℕ) : ℕ := 59
def rhoN_1037 (_ : ℕ) : ℕ := 50
def rhoN_518 (i : ℕ) : ℕ := if i < 13 then rhoN_1036 i else rhoN_1037 i
def rhoN_1038 (_ : ℕ) : ℕ := 46
def rhoN_1039 (_ : ℕ) : ℕ := 37
def rhoN_519 (i : ℕ) : ℕ := if i < 15 then rhoN_1038 i else rhoN_1039 i
def rhoN_259 (i : ℕ) : ℕ := if i < 14 then rhoN_518 i else rhoN_519 i
def rhoN_129 (i : ℕ) : ℕ := if i < 12 then rhoN_258 i else rhoN_259 i
def rhoN_64 (i : ℕ) : ℕ := if i < 8 then rhoN_128 i else rhoN_129 i
def rhoN_1040 (_ : ℕ) : ℕ := 60
def rhoN_1041 (_ : ℕ) : ℕ := 59
def rhoN_520 (i : ℕ) : ℕ := if i < 17 then rhoN_1040 i else rhoN_1041 i
def rhoN_1042 (_ : ℕ) : ℕ := 47
def rhoN_1043 (_ : ℕ) : ℕ := 46
def rhoN_521 (i : ℕ) : ℕ := if i < 19 then rhoN_1042 i else rhoN_1043 i
def rhoN_260 (i : ℕ) : ℕ := if i < 18 then rhoN_520 i else rhoN_521 i
def rhoN_1044 (_ : ℕ) : ℕ := 41
def rhoN_1045 (_ : ℕ) : ℕ := 32
def rhoN_522 (i : ℕ) : ℕ := if i < 21 then rhoN_1044 i else rhoN_1045 i
def rhoN_1046 (_ : ℕ) : ℕ := 28
def rhoN_1047 (_ : ℕ) : ℕ := 19
def rhoN_523 (i : ℕ) : ℕ := if i < 23 then rhoN_1046 i else rhoN_1047 i
def rhoN_261 (i : ℕ) : ℕ := if i < 22 then rhoN_522 i else rhoN_523 i
def rhoN_130 (i : ℕ) : ℕ := if i < 20 then rhoN_260 i else rhoN_261 i
def rhoN_1048 (_ : ℕ) : ℕ := 59
def rhoN_1049 (_ : ℕ) : ℕ := 58
def rhoN_524 (i : ℕ) : ℕ := if i < 25 then rhoN_1048 i else rhoN_1049 i
def rhoN_1050 (_ : ℕ) : ℕ := 46
def rhoN_1051 (_ : ℕ) : ℕ := 45
def rhoN_525 (i : ℕ) : ℕ := if i < 27 then rhoN_1050 i else rhoN_1051 i
def rhoN_262 (i : ℕ) : ℕ := if i < 26 then rhoN_524 i else rhoN_525 i
def rhoN_1052 (_ : ℕ) : ℕ := 60
def rhoN_1053 (_ : ℕ) : ℕ := 51
def rhoN_526 (i : ℕ) : ℕ := if i < 29 then rhoN_1052 i else rhoN_1053 i
def rhoN_1054 (_ : ℕ) : ℕ := 47
def rhoN_1055 (_ : ℕ) : ℕ := 38
def rhoN_527 (i : ℕ) : ℕ := if i < 31 then rhoN_1054 i else rhoN_1055 i
def rhoN_263 (i : ℕ) : ℕ := if i < 30 then rhoN_526 i else rhoN_527 i
def rhoN_131 (i : ℕ) : ℕ := if i < 28 then rhoN_262 i else rhoN_263 i
def rhoN_65 (i : ℕ) : ℕ := if i < 24 then rhoN_130 i else rhoN_131 i
def rhoN_32 (i : ℕ) : ℕ := if i < 16 then rhoN_64 i else rhoN_65 i
def rhoN_1056 (_ : ℕ) : ℕ := 62
def rhoN_1057 (_ : ℕ) : ℕ := 61
def rhoN_528 (i : ℕ) : ℕ := if i < 33 then rhoN_1056 i else rhoN_1057 i
def rhoN_1058 (_ : ℕ) : ℕ := 63
def rhoN_1059 (_ : ℕ) : ℕ := 62
def rhoN_529 (i : ℕ) : ℕ := if i < 35 then rhoN_1058 i else rhoN_1059 i
def rhoN_264 (i : ℕ) : ℕ := if i < 34 then rhoN_528 i else rhoN_529 i
def rhoN_1060 (_ : ℕ) : ℕ := 43
def rhoN_1061 (_ : ℕ) : ℕ := 34
def rhoN_530 (i : ℕ) : ℕ := if i < 37 then rhoN_1060 i else rhoN_1061 i
def rhoN_1062 (_ : ℕ) : ℕ := 44
def rhoN_1063 (_ : ℕ) : ℕ := 35
def rhoN_531 (i : ℕ) : ℕ := if i < 39 then rhoN_1062 i else rhoN_1063 i
def rhoN_265 (i : ℕ) : ℕ := if i < 38 then rhoN_530 i else rhoN_531 i
def rhoN_132 (i : ℕ) : ℕ := if i < 36 then rhoN_264 i else rhoN_265 i
def rhoN_1064 (_ : ℕ) : ℕ := 43
def rhoN_1065 (_ : ℕ) : ℕ := 42
def rhoN_532 (i : ℕ) : ℕ := if i < 41 then rhoN_1064 i else rhoN_1065 i
def rhoN_1066 (_ : ℕ) : ℕ := 44
def rhoN_1067 (_ : ℕ) : ℕ := 43
def rhoN_533 (i : ℕ) : ℕ := if i < 43 then rhoN_1066 i else rhoN_1067 i
def rhoN_266 (i : ℕ) : ℕ := if i < 42 then rhoN_532 i else rhoN_533 i
def rhoN_1068 (_ : ℕ) : ℕ := 44
def rhoN_1069 (_ : ℕ) : ℕ := 35
def rhoN_534 (i : ℕ) : ℕ := if i < 45 then rhoN_1068 i else rhoN_1069 i
def rhoN_1070 (_ : ℕ) : ℕ := 45
def rhoN_1071 (_ : ℕ) : ℕ := 36
def rhoN_535 (i : ℕ) : ℕ := if i < 47 then rhoN_1070 i else rhoN_1071 i
def rhoN_267 (i : ℕ) : ℕ := if i < 46 then rhoN_534 i else rhoN_535 i
def rhoN_133 (i : ℕ) : ℕ := if i < 44 then rhoN_266 i else rhoN_267 i
def rhoN_66 (i : ℕ) : ℕ := if i < 40 then rhoN_132 i else rhoN_133 i
def rhoN_1072 (_ : ℕ) : ℕ := 61
def rhoN_1073 (_ : ℕ) : ℕ := 60
def rhoN_536 (i : ℕ) : ℕ := if i < 49 then rhoN_1072 i else rhoN_1073 i
def rhoN_1074 (_ : ℕ) : ℕ := 62
def rhoN_1075 (_ : ℕ) : ℕ := 61
def rhoN_537 (i : ℕ) : ℕ := if i < 51 then rhoN_1074 i else rhoN_1075 i
def rhoN_268 (i : ℕ) : ℕ := if i < 50 then rhoN_536 i else rhoN_537 i
def rhoN_1076 (_ : ℕ) : ℕ := 42
def rhoN_1077 (_ : ℕ) : ℕ := 33
def rhoN_538 (i : ℕ) : ℕ := if i < 53 then rhoN_1076 i else rhoN_1077 i
def rhoN_1078 (_ : ℕ) : ℕ := 43
def rhoN_1079 (_ : ℕ) : ℕ := 34
def rhoN_539 (i : ℕ) : ℕ := if i < 55 then rhoN_1078 i else rhoN_1079 i
def rhoN_269 (i : ℕ) : ℕ := if i < 54 then rhoN_538 i else rhoN_539 i
def rhoN_134 (i : ℕ) : ℕ := if i < 52 then rhoN_268 i else rhoN_269 i
def rhoN_1080 (_ : ℕ) : ℕ := 60
def rhoN_1081 (_ : ℕ) : ℕ := 59
def rhoN_540 (i : ℕ) : ℕ := if i < 57 then rhoN_1080 i else rhoN_1081 i
def rhoN_1082 (_ : ℕ) : ℕ := 61
def rhoN_1083 (_ : ℕ) : ℕ := 60
def rhoN_541 (i : ℕ) : ℕ := if i < 59 then rhoN_1082 i else rhoN_1083 i
def rhoN_270 (i : ℕ) : ℕ := if i < 58 then rhoN_540 i else rhoN_541 i
def rhoN_1084 (_ : ℕ) : ℕ := 61
def rhoN_1085 (_ : ℕ) : ℕ := 52
def rhoN_542 (i : ℕ) : ℕ := if i < 61 then rhoN_1084 i else rhoN_1085 i
def rhoN_1086 (_ : ℕ) : ℕ := 62
def rhoN_1087 (_ : ℕ) : ℕ := 53
def rhoN_543 (i : ℕ) : ℕ := if i < 63 then rhoN_1086 i else rhoN_1087 i
def rhoN_271 (i : ℕ) : ℕ := if i < 62 then rhoN_542 i else rhoN_543 i
def rhoN_135 (i : ℕ) : ℕ := if i < 60 then rhoN_270 i else rhoN_271 i
def rhoN_67 (i : ℕ) : ℕ := if i < 56 then rhoN_134 i else rhoN_135 i
def rhoN_33 (i : ℕ) : ℕ := if i < 48 then rhoN_66 i else rhoN_67 i
def rhoN_16 (i : ℕ) : ℕ := if i < 32 then rhoN_32 i else rhoN_33 i
def rhoN_1088 (_ : ℕ) : ℕ := 54
def rhoN_1089 (_ : ℕ) : ℕ := 53
def rhoN_544 (i : ℕ) : ℕ := if i < 65 then rhoN_1088 i else rhoN_1089 i
def rhoN_1090 (_ : ℕ) : ℕ := 41
def rhoN_1091 (_ : ℕ) : ℕ := 40
def rhoN_545 (i : ℕ) : ℕ := if i < 67 then rhoN_1090 i else rhoN_1091 i
def rhoN_272 (i : ℕ) : ℕ := if i < 66 then rhoN_544 i else rhoN_545 i
def rhoN_1092 (_ : ℕ) : ℕ := 55
def rhoN_1093 (_ : ℕ) : ℕ := 46
def rhoN_546 (i : ℕ) : ℕ := if i < 69 then rhoN_1092 i else rhoN_1093 i
def rhoN_1094 (_ : ℕ) : ℕ := 42
def rhoN_1095 (_ : ℕ) : ℕ := 33
def rhoN_547 (i : ℕ) : ℕ := if i < 71 then rhoN_1094 i else rhoN_1095 i
def rhoN_273 (i : ℕ) : ℕ := if i < 70 then rhoN_546 i else rhoN_547 i
def rhoN_136 (i : ℕ) : ℕ := if i < 68 then rhoN_272 i else rhoN_273 i
def rhoN_1096 (_ : ℕ) : ℕ := 55
def rhoN_1097 (_ : ℕ) : ℕ := 54
def rhoN_548 (i : ℕ) : ℕ := if i < 73 then rhoN_1096 i else rhoN_1097 i
def rhoN_1098 (_ : ℕ) : ℕ := 42
def rhoN_1099 (_ : ℕ) : ℕ := 41
def rhoN_549 (i : ℕ) : ℕ := if i < 75 then rhoN_1098 i else rhoN_1099 i
def rhoN_274 (i : ℕ) : ℕ := if i < 74 then rhoN_548 i else rhoN_549 i
def rhoN_1100 (_ : ℕ) : ℕ := 56
def rhoN_1101 (_ : ℕ) : ℕ := 47
def rhoN_550 (i : ℕ) : ℕ := if i < 77 then rhoN_1100 i else rhoN_1101 i
def rhoN_1102 (_ : ℕ) : ℕ := 43
def rhoN_1103 (_ : ℕ) : ℕ := 14
def rhoN_551 (i : ℕ) : ℕ := if i < 79 then rhoN_1102 i else rhoN_1103 i
def rhoN_275 (i : ℕ) : ℕ := if i < 78 then rhoN_550 i else rhoN_551 i
def rhoN_137 (i : ℕ) : ℕ := if i < 76 then rhoN_274 i else rhoN_275 i
def rhoN_68 (i : ℕ) : ℕ := if i < 72 then rhoN_136 i else rhoN_137 i
def rhoN_1104 (_ : ℕ) : ℕ := 37
def rhoN_1105 (_ : ℕ) : ℕ := 36
def rhoN_552 (i : ℕ) : ℕ := if i < 81 then rhoN_1104 i else rhoN_1105 i
def rhoN_1106 (_ : ℕ) : ℕ := 24
def rhoN_1107 (_ : ℕ) : ℕ := 23
def rhoN_553 (i : ℕ) : ℕ := if i < 83 then rhoN_1106 i else rhoN_1107 i
def rhoN_276 (i : ℕ) : ℕ := if i < 82 then rhoN_552 i else rhoN_553 i
def rhoN_1108 (_ : ℕ) : ℕ := 38
def rhoN_1109 (_ : ℕ) : ℕ := 29
def rhoN_554 (i : ℕ) : ℕ := if i < 85 then rhoN_1108 i else rhoN_1109 i
def rhoN_1110 (_ : ℕ) : ℕ := 25
def rhoN_1111 (_ : ℕ) : ℕ := 16
def rhoN_555 (i : ℕ) : ℕ := if i < 87 then rhoN_1110 i else rhoN_1111 i
def rhoN_277 (i : ℕ) : ℕ := if i < 86 then rhoN_554 i else rhoN_555 i
def rhoN_138 (i : ℕ) : ℕ := if i < 84 then rhoN_276 i else rhoN_277 i
def rhoN_1112 (_ : ℕ) : ℕ := 56
def rhoN_1113 (_ : ℕ) : ℕ := 55
def rhoN_556 (i : ℕ) : ℕ := if i < 89 then rhoN_1112 i else rhoN_1113 i
def rhoN_1114 (_ : ℕ) : ℕ := 43
def rhoN_1115 (_ : ℕ) : ℕ := 42
def rhoN_557 (i : ℕ) : ℕ := if i < 91 then rhoN_1114 i else rhoN_1115 i
def rhoN_278 (i : ℕ) : ℕ := if i < 90 then rhoN_556 i else rhoN_557 i
def rhoN_1116 (_ : ℕ) : ℕ := 57
def rhoN_1117 (_ : ℕ) : ℕ := 48
def rhoN_558 (i : ℕ) : ℕ := if i < 93 then rhoN_1116 i else rhoN_1117 i
def rhoN_1118 (_ : ℕ) : ℕ := 44
def rhoN_1119 (_ : ℕ) : ℕ := 15
def rhoN_559 (i : ℕ) : ℕ := if i < 95 then rhoN_1118 i else rhoN_1119 i
def rhoN_279 (i : ℕ) : ℕ := if i < 94 then rhoN_558 i else rhoN_559 i
def rhoN_139 (i : ℕ) : ℕ := if i < 92 then rhoN_278 i else rhoN_279 i
def rhoN_69 (i : ℕ) : ℕ := if i < 88 then rhoN_138 i else rhoN_139 i
def rhoN_34 (i : ℕ) : ℕ := if i < 80 then rhoN_68 i else rhoN_69 i
def rhoN_1120 (_ : ℕ) : ℕ := 39
def rhoN_1121 (_ : ℕ) : ℕ := 38
def rhoN_560 (i : ℕ) : ℕ := if i < 97 then rhoN_1120 i else rhoN_1121 i
def rhoN_1122 (_ : ℕ) : ℕ := 40
def rhoN_1123 (_ : ℕ) : ℕ := 39
def rhoN_561 (i : ℕ) : ℕ := if i < 99 then rhoN_1122 i else rhoN_1123 i
def rhoN_280 (i : ℕ) : ℕ := if i < 98 then rhoN_560 i else rhoN_561 i
def rhoN_1124 (_ : ℕ) : ℕ := 40
def rhoN_1125 (_ : ℕ) : ℕ := 31
def rhoN_562 (i : ℕ) : ℕ := if i < 101 then rhoN_1124 i else rhoN_1125 i
def rhoN_1126 (_ : ℕ) : ℕ := 41
def rhoN_1127 (_ : ℕ) : ℕ := 32
def rhoN_563 (i : ℕ) : ℕ := if i < 103 then rhoN_1126 i else rhoN_1127 i
def rhoN_281 (i : ℕ) : ℕ := if i < 102 then rhoN_562 i else rhoN_563 i
def rhoN_140 (i : ℕ) : ℕ := if i < 100 then rhoN_280 i else rhoN_281 i
def rhoN_1128 (_ : ℕ) : ℕ := 40
def rhoN_1129 (_ : ℕ) : ℕ := 39
def rhoN_564 (i : ℕ) : ℕ := if i < 105 then rhoN_1128 i else rhoN_1129 i
def rhoN_1130 (_ : ℕ) : ℕ := 41
def rhoN_1131 (_ : ℕ) : ℕ := 40
def rhoN_565 (i : ℕ) : ℕ := if i < 107 then rhoN_1130 i else rhoN_1131 i
def rhoN_282 (i : ℕ) : ℕ := if i < 106 then rhoN_564 i else rhoN_565 i
def rhoN_1132 (_ : ℕ) : ℕ := 41
def rhoN_1133 (_ : ℕ) : ℕ := 12
def rhoN_566 (i : ℕ) : ℕ := if i < 109 then rhoN_1132 i else rhoN_1133 i
def rhoN_1134 (_ : ℕ) : ℕ := 42
def rhoN_1135 (_ : ℕ) : ℕ := 13
def rhoN_567 (i : ℕ) : ℕ := if i < 111 then rhoN_1134 i else rhoN_1135 i
def rhoN_283 (i : ℕ) : ℕ := if i < 110 then rhoN_566 i else rhoN_567 i
def rhoN_141 (i : ℕ) : ℕ := if i < 108 then rhoN_282 i else rhoN_283 i
def rhoN_70 (i : ℕ) : ℕ := if i < 104 then rhoN_140 i else rhoN_141 i
def rhoN_1136 (_ : ℕ) : ℕ := 38
def rhoN_1137 (_ : ℕ) : ℕ := 37
def rhoN_568 (i : ℕ) : ℕ := if i < 113 then rhoN_1136 i else rhoN_1137 i
def rhoN_1138 (_ : ℕ) : ℕ := 39
def rhoN_1139 (_ : ℕ) : ℕ := 38
def rhoN_569 (i : ℕ) : ℕ := if i < 115 then rhoN_1138 i else rhoN_1139 i
def rhoN_284 (i : ℕ) : ℕ := if i < 114 then rhoN_568 i else rhoN_569 i
def rhoN_1140 (_ : ℕ) : ℕ := 39
def rhoN_1141 (_ : ℕ) : ℕ := 30
def rhoN_570 (i : ℕ) : ℕ := if i < 117 then rhoN_1140 i else rhoN_1141 i
def rhoN_1142 (_ : ℕ) : ℕ := 40
def rhoN_1143 (_ : ℕ) : ℕ := 31
def rhoN_571 (i : ℕ) : ℕ := if i < 119 then rhoN_1142 i else rhoN_1143 i
def rhoN_285 (i : ℕ) : ℕ := if i < 118 then rhoN_570 i else rhoN_571 i
def rhoN_142 (i : ℕ) : ℕ := if i < 116 then rhoN_284 i else rhoN_285 i
def rhoN_1144 (_ : ℕ) : ℕ := 57
def rhoN_1145 (_ : ℕ) : ℕ := 56
def rhoN_572 (i : ℕ) : ℕ := if i < 121 then rhoN_1144 i else rhoN_1145 i
def rhoN_1146 (_ : ℕ) : ℕ := 58
def rhoN_1147 (_ : ℕ) : ℕ := 57
def rhoN_573 (i : ℕ) : ℕ := if i < 123 then rhoN_1146 i else rhoN_1147 i
def rhoN_286 (i : ℕ) : ℕ := if i < 122 then rhoN_572 i else rhoN_573 i
def rhoN_1148 (_ : ℕ) : ℕ := 58
def rhoN_1149 (_ : ℕ) : ℕ := 49
def rhoN_574 (i : ℕ) : ℕ := if i < 125 then rhoN_1148 i else rhoN_1149 i
def rhoN_1150 (_ : ℕ) : ℕ := 59
def rhoN_1151 (_ : ℕ) : ℕ := 50
def rhoN_575 (i : ℕ) : ℕ := if i < 127 then rhoN_1150 i else rhoN_1151 i
def rhoN_287 (i : ℕ) : ℕ := if i < 126 then rhoN_574 i else rhoN_575 i
def rhoN_143 (i : ℕ) : ℕ := if i < 124 then rhoN_286 i else rhoN_287 i
def rhoN_71 (i : ℕ) : ℕ := if i < 120 then rhoN_142 i else rhoN_143 i
def rhoN_35 (i : ℕ) : ℕ := if i < 112 then rhoN_70 i else rhoN_71 i
def rhoN_17 (i : ℕ) : ℕ := if i < 96 then rhoN_34 i else rhoN_35 i
def rhoN_8 (i : ℕ) : ℕ := if i < 64 then rhoN_16 i else rhoN_17 i
def rhoN_1152 (_ : ℕ) : ℕ := 66
def rhoN_1153 (_ : ℕ) : ℕ := 75
def rhoN_576 (i : ℕ) : ℕ := if i < 129 then rhoN_1152 i else rhoN_1153 i
def rhoN_1154 (_ : ℕ) : ℕ := 65
def rhoN_1155 (_ : ℕ) : ℕ := 74
def rhoN_577 (i : ℕ) : ℕ := if i < 131 then rhoN_1154 i else rhoN_1155 i
def rhoN_288 (i : ℕ) : ℕ := if i < 130 then rhoN_576 i else rhoN_577 i
def rhoN_1156 (_ : ℕ) : ℕ := 47
def rhoN_1157 (_ : ℕ) : ℕ := 48
def rhoN_578 (i : ℕ) : ℕ := if i < 133 then rhoN_1156 i else rhoN_1157 i
def rhoN_1158 (_ : ℕ) : ℕ := 46
def rhoN_1159 (_ : ℕ) : ℕ := 47
def rhoN_579 (i : ℕ) : ℕ := if i < 135 then rhoN_1158 i else rhoN_1159 i
def rhoN_289 (i : ℕ) : ℕ := if i < 134 then rhoN_578 i else rhoN_579 i
def rhoN_144 (i : ℕ) : ℕ := if i < 132 then rhoN_288 i else rhoN_289 i
def rhoN_1160 (_ : ℕ) : ℕ := 47
def rhoN_1161 (_ : ℕ) : ℕ := 56
def rhoN_580 (i : ℕ) : ℕ := if i < 137 then rhoN_1160 i else rhoN_1161 i
def rhoN_1162 (_ : ℕ) : ℕ := 46
def rhoN_1163 (_ : ℕ) : ℕ := 55
def rhoN_581 (i : ℕ) : ℕ := if i < 139 then rhoN_1162 i else rhoN_1163 i
def rhoN_290 (i : ℕ) : ℕ := if i < 138 then rhoN_580 i else rhoN_581 i
def rhoN_1164 (_ : ℕ) : ℕ := 48
def rhoN_1165 (_ : ℕ) : ℕ := 49
def rhoN_582 (i : ℕ) : ℕ := if i < 141 then rhoN_1164 i else rhoN_1165 i
def rhoN_1166 (_ : ℕ) : ℕ := 47
def rhoN_1167 (_ : ℕ) : ℕ := 48
def rhoN_583 (i : ℕ) : ℕ := if i < 143 then rhoN_1166 i else rhoN_1167 i
def rhoN_291 (i : ℕ) : ℕ := if i < 142 then rhoN_582 i else rhoN_583 i
def rhoN_145 (i : ℕ) : ℕ := if i < 140 then rhoN_290 i else rhoN_291 i
def rhoN_72 (i : ℕ) : ℕ := if i < 136 then rhoN_144 i else rhoN_145 i
def rhoN_1168 (_ : ℕ) : ℕ := 49
def rhoN_1169 (_ : ℕ) : ℕ := 58
def rhoN_584 (i : ℕ) : ℕ := if i < 145 then rhoN_1168 i else rhoN_1169 i
def rhoN_1170 (_ : ℕ) : ℕ := 48
def rhoN_1171 (_ : ℕ) : ℕ := 57
def rhoN_585 (i : ℕ) : ℕ := if i < 147 then rhoN_1170 i else rhoN_1171 i
def rhoN_292 (i : ℕ) : ℕ := if i < 146 then rhoN_584 i else rhoN_585 i
def rhoN_1172 (_ : ℕ) : ℕ := 30
def rhoN_1173 (_ : ℕ) : ℕ := 31
def rhoN_586 (i : ℕ) : ℕ := if i < 149 then rhoN_1172 i else rhoN_1173 i
def rhoN_1174 (_ : ℕ) : ℕ := 29
def rhoN_1175 (_ : ℕ) : ℕ := 30
def rhoN_587 (i : ℕ) : ℕ := if i < 151 then rhoN_1174 i else rhoN_1175 i
def rhoN_293 (i : ℕ) : ℕ := if i < 150 then rhoN_586 i else rhoN_587 i
def rhoN_146 (i : ℕ) : ℕ := if i < 148 then rhoN_292 i else rhoN_293 i
def rhoN_1176 (_ : ℕ) : ℕ := 48
def rhoN_1177 (_ : ℕ) : ℕ := 57
def rhoN_588 (i : ℕ) : ℕ := if i < 153 then rhoN_1176 i else rhoN_1177 i
def rhoN_1178 (_ : ℕ) : ℕ := 47
def rhoN_1179 (_ : ℕ) : ℕ := 56
def rhoN_589 (i : ℕ) : ℕ := if i < 155 then rhoN_1178 i else rhoN_1179 i
def rhoN_294 (i : ℕ) : ℕ := if i < 154 then rhoN_588 i else rhoN_589 i
def rhoN_1180 (_ : ℕ) : ℕ := 49
def rhoN_1181 (_ : ℕ) : ℕ := 50
def rhoN_590 (i : ℕ) : ℕ := if i < 157 then rhoN_1180 i else rhoN_1181 i
def rhoN_1182 (_ : ℕ) : ℕ := 48
def rhoN_1183 (_ : ℕ) : ℕ := 49
def rhoN_591 (i : ℕ) : ℕ := if i < 159 then rhoN_1182 i else rhoN_1183 i
def rhoN_295 (i : ℕ) : ℕ := if i < 158 then rhoN_590 i else rhoN_591 i
def rhoN_147 (i : ℕ) : ℕ := if i < 156 then rhoN_294 i else rhoN_295 i
def rhoN_73 (i : ℕ) : ℕ := if i < 152 then rhoN_146 i else rhoN_147 i
def rhoN_36 (i : ℕ) : ℕ := if i < 144 then rhoN_72 i else rhoN_73 i
def rhoN_1184 (_ : ℕ) : ℕ := 51
def rhoN_1185 (_ : ℕ) : ℕ := 60
def rhoN_592 (i : ℕ) : ℕ := if i < 161 then rhoN_1184 i else rhoN_1185 i
def rhoN_1186 (_ : ℕ) : ℕ := 64
def rhoN_1187 (_ : ℕ) : ℕ := 73
def rhoN_593 (i : ℕ) : ℕ := if i < 163 then rhoN_1186 i else rhoN_1187 i
def rhoN_296 (i : ℕ) : ℕ := if i < 162 then rhoN_592 i else rhoN_593 i
def rhoN_1188 (_ : ℕ) : ℕ := 32
def rhoN_1189 (_ : ℕ) : ℕ := 33
def rhoN_594 (i : ℕ) : ℕ := if i < 165 then rhoN_1188 i else rhoN_1189 i
def rhoN_1190 (_ : ℕ) : ℕ := 45
def rhoN_1191 (_ : ℕ) : ℕ := 46
def rhoN_595 (i : ℕ) : ℕ := if i < 167 then rhoN_1190 i else rhoN_1191 i
def rhoN_297 (i : ℕ) : ℕ := if i < 166 then rhoN_594 i else rhoN_595 i
def rhoN_148 (i : ℕ) : ℕ := if i < 164 then rhoN_296 i else rhoN_297 i
def rhoN_1192 (_ : ℕ) : ℕ := 32
def rhoN_1193 (_ : ℕ) : ℕ := 41
def rhoN_596 (i : ℕ) : ℕ := if i < 169 then rhoN_1192 i else rhoN_1193 i
def rhoN_1194 (_ : ℕ) : ℕ := 45
def rhoN_1195 (_ : ℕ) : ℕ := 54
def rhoN_597 (i : ℕ) : ℕ := if i < 171 then rhoN_1194 i else rhoN_1195 i
def rhoN_298 (i : ℕ) : ℕ := if i < 170 then rhoN_596 i else rhoN_597 i
def rhoN_1196 (_ : ℕ) : ℕ := 33
def rhoN_1197 (_ : ℕ) : ℕ := 34
def rhoN_598 (i : ℕ) : ℕ := if i < 173 then rhoN_1196 i else rhoN_1197 i
def rhoN_1198 (_ : ℕ) : ℕ := 46
def rhoN_1199 (_ : ℕ) : ℕ := 47
def rhoN_599 (i : ℕ) : ℕ := if i < 175 then rhoN_1198 i else rhoN_1199 i
def rhoN_299 (i : ℕ) : ℕ := if i < 174 then rhoN_598 i else rhoN_599 i
def rhoN_149 (i : ℕ) : ℕ := if i < 172 then rhoN_298 i else rhoN_299 i
def rhoN_74 (i : ℕ) : ℕ := if i < 168 then rhoN_148 i else rhoN_149 i
def rhoN_1200 (_ : ℕ) : ℕ := 50
def rhoN_1201 (_ : ℕ) : ℕ := 59
def rhoN_600 (i : ℕ) : ℕ := if i < 177 then rhoN_1200 i else rhoN_1201 i
def rhoN_1202 (_ : ℕ) : ℕ := 63
def rhoN_1203 (_ : ℕ) : ℕ := 72
def rhoN_601 (i : ℕ) : ℕ := if i < 179 then rhoN_1202 i else rhoN_1203 i
def rhoN_300 (i : ℕ) : ℕ := if i < 178 then rhoN_600 i else rhoN_601 i
def rhoN_1204 (_ : ℕ) : ℕ := 31
def rhoN_1205 (_ : ℕ) : ℕ := 32
def rhoN_602 (i : ℕ) : ℕ := if i < 181 then rhoN_1204 i else rhoN_1205 i
def rhoN_1206 (_ : ℕ) : ℕ := 44
def rhoN_1207 (_ : ℕ) : ℕ := 45
def rhoN_603 (i : ℕ) : ℕ := if i < 183 then rhoN_1206 i else rhoN_1207 i
def rhoN_301 (i : ℕ) : ℕ := if i < 182 then rhoN_602 i else rhoN_603 i
def rhoN_150 (i : ℕ) : ℕ := if i < 180 then rhoN_300 i else rhoN_301 i
def rhoN_1208 (_ : ℕ) : ℕ := 49
def rhoN_1209 (_ : ℕ) : ℕ := 58
def rhoN_604 (i : ℕ) : ℕ := if i < 185 then rhoN_1208 i else rhoN_1209 i
def rhoN_1210 (_ : ℕ) : ℕ := 62
def rhoN_1211 (_ : ℕ) : ℕ := 71
def rhoN_605 (i : ℕ) : ℕ := if i < 187 then rhoN_1210 i else rhoN_1211 i
def rhoN_302 (i : ℕ) : ℕ := if i < 186 then rhoN_604 i else rhoN_605 i
def rhoN_1212 (_ : ℕ) : ℕ := 50
def rhoN_1213 (_ : ℕ) : ℕ := 51
def rhoN_606 (i : ℕ) : ℕ := if i < 189 then rhoN_1212 i else rhoN_1213 i
def rhoN_1214 (_ : ℕ) : ℕ := 63
def rhoN_1215 (_ : ℕ) : ℕ := 64
def rhoN_607 (i : ℕ) : ℕ := if i < 191 then rhoN_1214 i else rhoN_1215 i
def rhoN_303 (i : ℕ) : ℕ := if i < 190 then rhoN_606 i else rhoN_607 i
def rhoN_151 (i : ℕ) : ℕ := if i < 188 then rhoN_302 i else rhoN_303 i
def rhoN_75 (i : ℕ) : ℕ := if i < 184 then rhoN_150 i else rhoN_151 i
def rhoN_37 (i : ℕ) : ℕ := if i < 176 then rhoN_74 i else rhoN_75 i
def rhoN_18 (i : ℕ) : ℕ := if i < 160 then rhoN_36 i else rhoN_37 i
def rhoN_1216 (_ : ℕ) : ℕ := 43
def rhoN_1217 (_ : ℕ) : ℕ := 52
def rhoN_608 (i : ℕ) : ℕ := if i < 193 then rhoN_1216 i else rhoN_1217 i
def rhoN_1218 (_ : ℕ) : ℕ := 42
def rhoN_1219 (_ : ℕ) : ℕ := 51
def rhoN_609 (i : ℕ) : ℕ := if i < 195 then rhoN_1218 i else rhoN_1219 i
def rhoN_304 (i : ℕ) : ℕ := if i < 194 then rhoN_608 i else rhoN_609 i
def rhoN_1220 (_ : ℕ) : ℕ := 44
def rhoN_1221 (_ : ℕ) : ℕ := 45
def rhoN_610 (i : ℕ) : ℕ := if i < 197 then rhoN_1220 i else rhoN_1221 i
def rhoN_1222 (_ : ℕ) : ℕ := 43
def rhoN_1223 (_ : ℕ) : ℕ := 44
def rhoN_611 (i : ℕ) : ℕ := if i < 199 then rhoN_1222 i else rhoN_1223 i
def rhoN_305 (i : ℕ) : ℕ := if i < 198 then rhoN_610 i else rhoN_611 i
def rhoN_152 (i : ℕ) : ℕ := if i < 196 then rhoN_304 i else rhoN_305 i
def rhoN_1224 (_ : ℕ) : ℕ := 44
def rhoN_1225 (_ : ℕ) : ℕ := 53
def rhoN_612 (i : ℕ) : ℕ := if i < 201 then rhoN_1224 i else rhoN_1225 i
def rhoN_1226 (_ : ℕ) : ℕ := 43
def rhoN_1227 (_ : ℕ) : ℕ := 52
def rhoN_613 (i : ℕ) : ℕ := if i < 203 then rhoN_1226 i else rhoN_1227 i
def rhoN_306 (i : ℕ) : ℕ := if i < 202 then rhoN_612 i else rhoN_613 i
def rhoN_1228 (_ : ℕ) : ℕ := 45
def rhoN_1229 (_ : ℕ) : ℕ := 46
def rhoN_614 (i : ℕ) : ℕ := if i < 205 then rhoN_1228 i else rhoN_1229 i
def rhoN_1230 (_ : ℕ) : ℕ := 44
def rhoN_1231 (_ : ℕ) : ℕ := 45
def rhoN_615 (i : ℕ) : ℕ := if i < 207 then rhoN_1230 i else rhoN_1231 i
def rhoN_307 (i : ℕ) : ℕ := if i < 206 then rhoN_614 i else rhoN_615 i
def rhoN_153 (i : ℕ) : ℕ := if i < 204 then rhoN_306 i else rhoN_307 i
def rhoN_76 (i : ℕ) : ℕ := if i < 200 then rhoN_152 i else rhoN_153 i
def rhoN_1232 (_ : ℕ) : ℕ := 26
def rhoN_1233 (_ : ℕ) : ℕ := 35
def rhoN_616 (i : ℕ) : ℕ := if i < 209 then rhoN_1232 i else rhoN_1233 i
def rhoN_1234 (_ : ℕ) : ℕ := 25
def rhoN_1235 (_ : ℕ) : ℕ := 34
def rhoN_617 (i : ℕ) : ℕ := if i < 211 then rhoN_1234 i else rhoN_1235 i
def rhoN_308 (i : ℕ) : ℕ := if i < 210 then rhoN_616 i else rhoN_617 i
def rhoN_1236 (_ : ℕ) : ℕ := 27
def rhoN_1237 (_ : ℕ) : ℕ := 28
def rhoN_618 (i : ℕ) : ℕ := if i < 213 then rhoN_1236 i else rhoN_1237 i
def rhoN_1238 (_ : ℕ) : ℕ := 26
def rhoN_1239 (_ : ℕ) : ℕ := 27
def rhoN_619 (i : ℕ) : ℕ := if i < 215 then rhoN_1238 i else rhoN_1239 i
def rhoN_309 (i : ℕ) : ℕ := if i < 214 then rhoN_618 i else rhoN_619 i
def rhoN_154 (i : ℕ) : ℕ := if i < 212 then rhoN_308 i else rhoN_309 i
def rhoN_1240 (_ : ℕ) : ℕ := 45
def rhoN_1241 (_ : ℕ) : ℕ := 54
def rhoN_620 (i : ℕ) : ℕ := if i < 217 then rhoN_1240 i else rhoN_1241 i
def rhoN_1242 (_ : ℕ) : ℕ := 44
def rhoN_1243 (_ : ℕ) : ℕ := 53
def rhoN_621 (i : ℕ) : ℕ := if i < 219 then rhoN_1242 i else rhoN_1243 i
def rhoN_310 (i : ℕ) : ℕ := if i < 218 then rhoN_620 i else rhoN_621 i
def rhoN_1244 (_ : ℕ) : ℕ := 46
def rhoN_1245 (_ : ℕ) : ℕ := 47
def rhoN_622 (i : ℕ) : ℕ := if i < 221 then rhoN_1244 i else rhoN_1245 i
def rhoN_1246 (_ : ℕ) : ℕ := 45
def rhoN_1247 (_ : ℕ) : ℕ := 46
def rhoN_623 (i : ℕ) : ℕ := if i < 223 then rhoN_1246 i else rhoN_1247 i
def rhoN_311 (i : ℕ) : ℕ := if i < 222 then rhoN_622 i else rhoN_623 i
def rhoN_155 (i : ℕ) : ℕ := if i < 220 then rhoN_310 i else rhoN_311 i
def rhoN_77 (i : ℕ) : ℕ := if i < 216 then rhoN_154 i else rhoN_155 i
def rhoN_38 (i : ℕ) : ℕ := if i < 208 then rhoN_76 i else rhoN_77 i
def rhoN_1248 (_ : ℕ) : ℕ := 28
def rhoN_1249 (_ : ℕ) : ℕ := 37
def rhoN_624 (i : ℕ) : ℕ := if i < 225 then rhoN_1248 i else rhoN_1249 i
def rhoN_1250 (_ : ℕ) : ℕ := 41
def rhoN_1251 (_ : ℕ) : ℕ := 50
def rhoN_625 (i : ℕ) : ℕ := if i < 227 then rhoN_1250 i else rhoN_1251 i
def rhoN_312 (i : ℕ) : ℕ := if i < 226 then rhoN_624 i else rhoN_625 i
def rhoN_1252 (_ : ℕ) : ℕ := 29
def rhoN_1253 (_ : ℕ) : ℕ := 30
def rhoN_626 (i : ℕ) : ℕ := if i < 229 then rhoN_1252 i else rhoN_1253 i
def rhoN_1254 (_ : ℕ) : ℕ := 42
def rhoN_1255 (_ : ℕ) : ℕ := 43
def rhoN_627 (i : ℕ) : ℕ := if i < 231 then rhoN_1254 i else rhoN_1255 i
def rhoN_313 (i : ℕ) : ℕ := if i < 230 then rhoN_626 i else rhoN_627 i
def rhoN_156 (i : ℕ) : ℕ := if i < 228 then rhoN_312 i else rhoN_313 i
def rhoN_1256 (_ : ℕ) : ℕ := 9
def rhoN_1257 (_ : ℕ) : ℕ := 38
def rhoN_628 (i : ℕ) : ℕ := if i < 233 then rhoN_1256 i else rhoN_1257 i
def rhoN_1258 (_ : ℕ) : ℕ := 42
def rhoN_1259 (_ : ℕ) : ℕ := 51
def rhoN_629 (i : ℕ) : ℕ := if i < 235 then rhoN_1258 i else rhoN_1259 i
def rhoN_314 (i : ℕ) : ℕ := if i < 234 then rhoN_628 i else rhoN_629 i
def rhoN_1260 (_ : ℕ) : ℕ := 10
def rhoN_1261 (_ : ℕ) : ℕ := 11
def rhoN_630 (i : ℕ) : ℕ := if i < 237 then rhoN_1260 i else rhoN_1261 i
def rhoN_1262 (_ : ℕ) : ℕ := 43
def rhoN_1263 (_ : ℕ) : ℕ := 44
def rhoN_631 (i : ℕ) : ℕ := if i < 239 then rhoN_1262 i else rhoN_1263 i
def rhoN_315 (i : ℕ) : ℕ := if i < 238 then rhoN_630 i else rhoN_631 i
def rhoN_157 (i : ℕ) : ℕ := if i < 236 then rhoN_314 i else rhoN_315 i
def rhoN_78 (i : ℕ) : ℕ := if i < 232 then rhoN_156 i else rhoN_157 i
def rhoN_1264 (_ : ℕ) : ℕ := 27
def rhoN_1265 (_ : ℕ) : ℕ := 36
def rhoN_632 (i : ℕ) : ℕ := if i < 241 then rhoN_1264 i else rhoN_1265 i
def rhoN_1266 (_ : ℕ) : ℕ := 40
def rhoN_1267 (_ : ℕ) : ℕ := 49
def rhoN_633 (i : ℕ) : ℕ := if i < 243 then rhoN_1266 i else rhoN_1267 i
def rhoN_316 (i : ℕ) : ℕ := if i < 242 then rhoN_632 i else rhoN_633 i
def rhoN_1268 (_ : ℕ) : ℕ := 28
def rhoN_1269 (_ : ℕ) : ℕ := 29
def rhoN_634 (i : ℕ) : ℕ := if i < 245 then rhoN_1268 i else rhoN_1269 i
def rhoN_1270 (_ : ℕ) : ℕ := 41
def rhoN_1271 (_ : ℕ) : ℕ := 42
def rhoN_635 (i : ℕ) : ℕ := if i < 247 then rhoN_1270 i else rhoN_1271 i
def rhoN_317 (i : ℕ) : ℕ := if i < 246 then rhoN_634 i else rhoN_635 i
def rhoN_158 (i : ℕ) : ℕ := if i < 244 then rhoN_316 i else rhoN_317 i
def rhoN_1272 (_ : ℕ) : ℕ := 46
def rhoN_1273 (_ : ℕ) : ℕ := 55
def rhoN_636 (i : ℕ) : ℕ := if i < 249 then rhoN_1272 i else rhoN_1273 i
def rhoN_1274 (_ : ℕ) : ℕ := 59
def rhoN_1275 (_ : ℕ) : ℕ := 68
def rhoN_637 (i : ℕ) : ℕ := if i < 251 then rhoN_1274 i else rhoN_1275 i
def rhoN_318 (i : ℕ) : ℕ := if i < 250 then rhoN_636 i else rhoN_637 i
def rhoN_1276 (_ : ℕ) : ℕ := 47
def rhoN_1277 (_ : ℕ) : ℕ := 48
def rhoN_638 (i : ℕ) : ℕ := if i < 253 then rhoN_1276 i else rhoN_1277 i
def rhoN_1278 (_ : ℕ) : ℕ := 60
def rhoN_1279 (_ : ℕ) : ℕ := 61
def rhoN_639 (i : ℕ) : ℕ := if i < 255 then rhoN_1278 i else rhoN_1279 i
def rhoN_319 (i : ℕ) : ℕ := if i < 254 then rhoN_638 i else rhoN_639 i
def rhoN_159 (i : ℕ) : ℕ := if i < 252 then rhoN_318 i else rhoN_319 i
def rhoN_79 (i : ℕ) : ℕ := if i < 248 then rhoN_158 i else rhoN_159 i
def rhoN_39 (i : ℕ) : ℕ := if i < 240 then rhoN_78 i else rhoN_79 i
def rhoN_19 (i : ℕ) : ℕ := if i < 224 then rhoN_38 i else rhoN_39 i
def rhoN_9 (i : ℕ) : ℕ := if i < 192 then rhoN_18 i else rhoN_19 i
def rhoN_4 (i : ℕ) : ℕ := if i < 128 then rhoN_8 i else rhoN_9 i
def rhoN_1280 (_ : ℕ) : ℕ := 56
def rhoN_1281 (_ : ℕ) : ℕ := 55
def rhoN_640 (i : ℕ) : ℕ := if i < 257 then rhoN_1280 i else rhoN_1281 i
def rhoN_1282 (_ : ℕ) : ℕ := 43
def rhoN_1283 (_ : ℕ) : ℕ := 42
def rhoN_641 (i : ℕ) : ℕ := if i < 259 then rhoN_1282 i else rhoN_1283 i
def rhoN_320 (i : ℕ) : ℕ := if i < 258 then rhoN_640 i else rhoN_641 i
def rhoN_1284 (_ : ℕ) : ℕ := 57
def rhoN_1285 (_ : ℕ) : ℕ := 48
def rhoN_642 (i : ℕ) : ℕ := if i < 261 then rhoN_1284 i else rhoN_1285 i
def rhoN_1286 (_ : ℕ) : ℕ := 44
def rhoN_1287 (_ : ℕ) : ℕ := 35
def rhoN_643 (i : ℕ) : ℕ := if i < 263 then rhoN_1286 i else rhoN_1287 i
def rhoN_321 (i : ℕ) : ℕ := if i < 262 then rhoN_642 i else rhoN_643 i
def rhoN_160 (i : ℕ) : ℕ := if i < 260 then rhoN_320 i else rhoN_321 i
def rhoN_1288 (_ : ℕ) : ℕ := 57
def rhoN_1289 (_ : ℕ) : ℕ := 56
def rhoN_644 (i : ℕ) : ℕ := if i < 265 then rhoN_1288 i else rhoN_1289 i
def rhoN_1290 (_ : ℕ) : ℕ := 44
def rhoN_1291 (_ : ℕ) : ℕ := 43
def rhoN_645 (i : ℕ) : ℕ := if i < 267 then rhoN_1290 i else rhoN_1291 i
def rhoN_322 (i : ℕ) : ℕ := if i < 266 then rhoN_644 i else rhoN_645 i
def rhoN_1292 (_ : ℕ) : ℕ := 58
def rhoN_1293 (_ : ℕ) : ℕ := 49
def rhoN_646 (i : ℕ) : ℕ := if i < 269 then rhoN_1292 i else rhoN_1293 i
def rhoN_1294 (_ : ℕ) : ℕ := 45
def rhoN_1295 (_ : ℕ) : ℕ := 36
def rhoN_647 (i : ℕ) : ℕ := if i < 271 then rhoN_1294 i else rhoN_1295 i
def rhoN_323 (i : ℕ) : ℕ := if i < 270 then rhoN_646 i else rhoN_647 i
def rhoN_161 (i : ℕ) : ℕ := if i < 268 then rhoN_322 i else rhoN_323 i
def rhoN_80 (i : ℕ) : ℕ := if i < 264 then rhoN_160 i else rhoN_161 i
def rhoN_1296 (_ : ℕ) : ℕ := 39
def rhoN_1297 (_ : ℕ) : ℕ := 38
def rhoN_648 (i : ℕ) : ℕ := if i < 273 then rhoN_1296 i else rhoN_1297 i
def rhoN_1298 (_ : ℕ) : ℕ := 26
def rhoN_1299 (_ : ℕ) : ℕ := 25
def rhoN_649 (i : ℕ) : ℕ := if i < 275 then rhoN_1298 i else rhoN_1299 i
def rhoN_324 (i : ℕ) : ℕ := if i < 274 then rhoN_648 i else rhoN_649 i
def rhoN_1300 (_ : ℕ) : ℕ := 40
def rhoN_1301 (_ : ℕ) : ℕ := 31
def rhoN_650 (i : ℕ) : ℕ := if i < 277 then rhoN_1300 i else rhoN_1301 i
def rhoN_1302 (_ : ℕ) : ℕ := 27
def rhoN_1303 (_ : ℕ) : ℕ := 18
def rhoN_651 (i : ℕ) : ℕ := if i < 279 then rhoN_1302 i else rhoN_1303 i
def rhoN_325 (i : ℕ) : ℕ := if i < 278 then rhoN_650 i else rhoN_651 i
def rhoN_162 (i : ℕ) : ℕ := if i < 276 then rhoN_324 i else rhoN_325 i
def rhoN_1304 (_ : ℕ) : ℕ := 58
def rhoN_1305 (_ : ℕ) : ℕ := 57
def rhoN_652 (i : ℕ) : ℕ := if i < 281 then rhoN_1304 i else rhoN_1305 i
def rhoN_1306 (_ : ℕ) : ℕ := 45
def rhoN_1307 (_ : ℕ) : ℕ := 44
def rhoN_653 (i : ℕ) : ℕ := if i < 283 then rhoN_1306 i else rhoN_1307 i
def rhoN_326 (i : ℕ) : ℕ := if i < 282 then rhoN_652 i else rhoN_653 i
def rhoN_1308 (_ : ℕ) : ℕ := 59
def rhoN_1309 (_ : ℕ) : ℕ := 50
def rhoN_654 (i : ℕ) : ℕ := if i < 285 then rhoN_1308 i else rhoN_1309 i
def rhoN_1310 (_ : ℕ) : ℕ := 46
def rhoN_1311 (_ : ℕ) : ℕ := 37
def rhoN_655 (i : ℕ) : ℕ := if i < 287 then rhoN_1310 i else rhoN_1311 i
def rhoN_327 (i : ℕ) : ℕ := if i < 286 then rhoN_654 i else rhoN_655 i
def rhoN_163 (i : ℕ) : ℕ := if i < 284 then rhoN_326 i else rhoN_327 i
def rhoN_81 (i : ℕ) : ℕ := if i < 280 then rhoN_162 i else rhoN_163 i
def rhoN_40 (i : ℕ) : ℕ := if i < 272 then rhoN_80 i else rhoN_81 i
def rhoN_1312 (_ : ℕ) : ℕ := 41
def rhoN_1313 (_ : ℕ) : ℕ := 40
def rhoN_656 (i : ℕ) : ℕ := if i < 289 then rhoN_1312 i else rhoN_1313 i
def rhoN_1314 (_ : ℕ) : ℕ := 42
def rhoN_1315 (_ : ℕ) : ℕ := 41
def rhoN_657 (i : ℕ) : ℕ := if i < 291 then rhoN_1314 i else rhoN_1315 i
def rhoN_328 (i : ℕ) : ℕ := if i < 290 then rhoN_656 i else rhoN_657 i
def rhoN_1316 (_ : ℕ) : ℕ := 42
def rhoN_1317 (_ : ℕ) : ℕ := 33
def rhoN_658 (i : ℕ) : ℕ := if i < 293 then rhoN_1316 i else rhoN_1317 i
def rhoN_1318 (_ : ℕ) : ℕ := 43
def rhoN_1319 (_ : ℕ) : ℕ := 34
def rhoN_659 (i : ℕ) : ℕ := if i < 295 then rhoN_1318 i else rhoN_1319 i
def rhoN_329 (i : ℕ) : ℕ := if i < 294 then rhoN_658 i else rhoN_659 i
def rhoN_164 (i : ℕ) : ℕ := if i < 292 then rhoN_328 i else rhoN_329 i
def rhoN_1320 (_ : ℕ) : ℕ := 42
def rhoN_1321 (_ : ℕ) : ℕ := 41
def rhoN_660 (i : ℕ) : ℕ := if i < 297 then rhoN_1320 i else rhoN_1321 i
def rhoN_1322 (_ : ℕ) : ℕ := 43
def rhoN_1323 (_ : ℕ) : ℕ := 42
def rhoN_661 (i : ℕ) : ℕ := if i < 299 then rhoN_1322 i else rhoN_1323 i
def rhoN_330 (i : ℕ) : ℕ := if i < 298 then rhoN_660 i else rhoN_661 i
def rhoN_1324 (_ : ℕ) : ℕ := 43
def rhoN_1325 (_ : ℕ) : ℕ := 34
def rhoN_662 (i : ℕ) : ℕ := if i < 301 then rhoN_1324 i else rhoN_1325 i
def rhoN_1326 (_ : ℕ) : ℕ := 44
def rhoN_1327 (_ : ℕ) : ℕ := 35
def rhoN_663 (i : ℕ) : ℕ := if i < 303 then rhoN_1326 i else rhoN_1327 i
def rhoN_331 (i : ℕ) : ℕ := if i < 302 then rhoN_662 i else rhoN_663 i
def rhoN_165 (i : ℕ) : ℕ := if i < 300 then rhoN_330 i else rhoN_331 i
def rhoN_82 (i : ℕ) : ℕ := if i < 296 then rhoN_164 i else rhoN_165 i
def rhoN_1328 (_ : ℕ) : ℕ := 40
def rhoN_1329 (_ : ℕ) : ℕ := 39
def rhoN_664 (i : ℕ) : ℕ := if i < 305 then rhoN_1328 i else rhoN_1329 i
def rhoN_1330 (_ : ℕ) : ℕ := 41
def rhoN_1331 (_ : ℕ) : ℕ := 40
def rhoN_665 (i : ℕ) : ℕ := if i < 307 then rhoN_1330 i else rhoN_1331 i
def rhoN_332 (i : ℕ) : ℕ := if i < 306 then rhoN_664 i else rhoN_665 i
def rhoN_1332 (_ : ℕ) : ℕ := 41
def rhoN_1333 (_ : ℕ) : ℕ := 32
def rhoN_666 (i : ℕ) : ℕ := if i < 309 then rhoN_1332 i else rhoN_1333 i
def rhoN_1334 (_ : ℕ) : ℕ := 42
def rhoN_1335 (_ : ℕ) : ℕ := 33
def rhoN_667 (i : ℕ) : ℕ := if i < 311 then rhoN_1334 i else rhoN_1335 i
def rhoN_333 (i : ℕ) : ℕ := if i < 310 then rhoN_666 i else rhoN_667 i
def rhoN_166 (i : ℕ) : ℕ := if i < 308 then rhoN_332 i else rhoN_333 i
def rhoN_1336 (_ : ℕ) : ℕ := 59
def rhoN_1337 (_ : ℕ) : ℕ := 58
def rhoN_668 (i : ℕ) : ℕ := if i < 313 then rhoN_1336 i else rhoN_1337 i
def rhoN_1338 (_ : ℕ) : ℕ := 60
def rhoN_1339 (_ : ℕ) : ℕ := 59
def rhoN_669 (i : ℕ) : ℕ := if i < 315 then rhoN_1338 i else rhoN_1339 i
def rhoN_334 (i : ℕ) : ℕ := if i < 314 then rhoN_668 i else rhoN_669 i
def rhoN_1340 (_ : ℕ) : ℕ := 60
def rhoN_1341 (_ : ℕ) : ℕ := 51
def rhoN_670 (i : ℕ) : ℕ := if i < 317 then rhoN_1340 i else rhoN_1341 i
def rhoN_1342 (_ : ℕ) : ℕ := 61
def rhoN_1343 (_ : ℕ) : ℕ := 52
def rhoN_671 (i : ℕ) : ℕ := if i < 319 then rhoN_1342 i else rhoN_1343 i
def rhoN_335 (i : ℕ) : ℕ := if i < 318 then rhoN_670 i else rhoN_671 i
def rhoN_167 (i : ℕ) : ℕ := if i < 316 then rhoN_334 i else rhoN_335 i
def rhoN_83 (i : ℕ) : ℕ := if i < 312 then rhoN_166 i else rhoN_167 i
def rhoN_41 (i : ℕ) : ℕ := if i < 304 then rhoN_82 i else rhoN_83 i
def rhoN_20 (i : ℕ) : ℕ := if i < 288 then rhoN_40 i else rhoN_41 i
def rhoN_1344 (_ : ℕ) : ℕ := 55
def rhoN_1345 (_ : ℕ) : ℕ := 54
def rhoN_672 (i : ℕ) : ℕ := if i < 321 then rhoN_1344 i else rhoN_1345 i
def rhoN_1346 (_ : ℕ) : ℕ := 42
def rhoN_1347 (_ : ℕ) : ℕ := 41
def rhoN_673 (i : ℕ) : ℕ := if i < 323 then rhoN_1346 i else rhoN_1347 i
def rhoN_336 (i : ℕ) : ℕ := if i < 322 then rhoN_672 i else rhoN_673 i
def rhoN_1348 (_ : ℕ) : ℕ := 56
def rhoN_1349 (_ : ℕ) : ℕ := 47
def rhoN_674 (i : ℕ) : ℕ := if i < 325 then rhoN_1348 i else rhoN_1349 i
def rhoN_1350 (_ : ℕ) : ℕ := 43
def rhoN_1351 (_ : ℕ) : ℕ := 34
def rhoN_675 (i : ℕ) : ℕ := if i < 327 then rhoN_1350 i else rhoN_1351 i
def rhoN_337 (i : ℕ) : ℕ := if i < 326 then rhoN_674 i else rhoN_675 i
def rhoN_168 (i : ℕ) : ℕ := if i < 324 then rhoN_336 i else rhoN_337 i
def rhoN_1352 (_ : ℕ) : ℕ := 56
def rhoN_1353 (_ : ℕ) : ℕ := 55
def rhoN_676 (i : ℕ) : ℕ := if i < 329 then rhoN_1352 i else rhoN_1353 i
def rhoN_1354 (_ : ℕ) : ℕ := 43
def rhoN_1355 (_ : ℕ) : ℕ := 42
def rhoN_677 (i : ℕ) : ℕ := if i < 331 then rhoN_1354 i else rhoN_1355 i
def rhoN_338 (i : ℕ) : ℕ := if i < 330 then rhoN_676 i else rhoN_677 i
def rhoN_1356 (_ : ℕ) : ℕ := 57
def rhoN_1357 (_ : ℕ) : ℕ := 48
def rhoN_678 (i : ℕ) : ℕ := if i < 333 then rhoN_1356 i else rhoN_1357 i
def rhoN_1358 (_ : ℕ) : ℕ := 44
def rhoN_1359 (_ : ℕ) : ℕ := 35
def rhoN_679 (i : ℕ) : ℕ := if i < 335 then rhoN_1358 i else rhoN_1359 i
def rhoN_339 (i : ℕ) : ℕ := if i < 334 then rhoN_678 i else rhoN_679 i
def rhoN_169 (i : ℕ) : ℕ := if i < 332 then rhoN_338 i else rhoN_339 i
def rhoN_84 (i : ℕ) : ℕ := if i < 328 then rhoN_168 i else rhoN_169 i
def rhoN_1360 (_ : ℕ) : ℕ := 38
def rhoN_1361 (_ : ℕ) : ℕ := 37
def rhoN_680 (i : ℕ) : ℕ := if i < 337 then rhoN_1360 i else rhoN_1361 i
def rhoN_1362 (_ : ℕ) : ℕ := 25
def rhoN_1363 (_ : ℕ) : ℕ := 24
def rhoN_681 (i : ℕ) : ℕ := if i < 339 then rhoN_1362 i else rhoN_1363 i
def rhoN_340 (i : ℕ) : ℕ := if i < 338 then rhoN_680 i else rhoN_681 i
def rhoN_1364 (_ : ℕ) : ℕ := 39
def rhoN_1365 (_ : ℕ) : ℕ := 30
def rhoN_682 (i : ℕ) : ℕ := if i < 341 then rhoN_1364 i else rhoN_1365 i
def rhoN_1366 (_ : ℕ) : ℕ := 26
def rhoN_1367 (_ : ℕ) : ℕ := 17
def rhoN_683 (i : ℕ) : ℕ := if i < 343 then rhoN_1366 i else rhoN_1367 i
def rhoN_341 (i : ℕ) : ℕ := if i < 342 then rhoN_682 i else rhoN_683 i
def rhoN_170 (i : ℕ) : ℕ := if i < 340 then rhoN_340 i else rhoN_341 i
def rhoN_1368 (_ : ℕ) : ℕ := 57
def rhoN_1369 (_ : ℕ) : ℕ := 56
def rhoN_684 (i : ℕ) : ℕ := if i < 345 then rhoN_1368 i else rhoN_1369 i
def rhoN_1370 (_ : ℕ) : ℕ := 44
def rhoN_1371 (_ : ℕ) : ℕ := 43
def rhoN_685 (i : ℕ) : ℕ := if i < 347 then rhoN_1370 i else rhoN_1371 i
def rhoN_342 (i : ℕ) : ℕ := if i < 346 then rhoN_684 i else rhoN_685 i
def rhoN_1372 (_ : ℕ) : ℕ := 58
def rhoN_1373 (_ : ℕ) : ℕ := 49
def rhoN_686 (i : ℕ) : ℕ := if i < 349 then rhoN_1372 i else rhoN_1373 i
def rhoN_1374 (_ : ℕ) : ℕ := 45
def rhoN_1375 (_ : ℕ) : ℕ := 36
def rhoN_687 (i : ℕ) : ℕ := if i < 351 then rhoN_1374 i else rhoN_1375 i
def rhoN_343 (i : ℕ) : ℕ := if i < 350 then rhoN_686 i else rhoN_687 i
def rhoN_171 (i : ℕ) : ℕ := if i < 348 then rhoN_342 i else rhoN_343 i
def rhoN_85 (i : ℕ) : ℕ := if i < 344 then rhoN_170 i else rhoN_171 i
def rhoN_42 (i : ℕ) : ℕ := if i < 336 then rhoN_84 i else rhoN_85 i
def rhoN_1376 (_ : ℕ) : ℕ := 40
def rhoN_1377 (_ : ℕ) : ℕ := 39
def rhoN_688 (i : ℕ) : ℕ := if i < 353 then rhoN_1376 i else rhoN_1377 i
def rhoN_1378 (_ : ℕ) : ℕ := 41
def rhoN_1379 (_ : ℕ) : ℕ := 40
def rhoN_689 (i : ℕ) : ℕ := if i < 355 then rhoN_1378 i else rhoN_1379 i
def rhoN_344 (i : ℕ) : ℕ := if i < 354 then rhoN_688 i else rhoN_689 i
def rhoN_1380 (_ : ℕ) : ℕ := 41
def rhoN_1381 (_ : ℕ) : ℕ := 32
def rhoN_690 (i : ℕ) : ℕ := if i < 357 then rhoN_1380 i else rhoN_1381 i
def rhoN_1382 (_ : ℕ) : ℕ := 42
def rhoN_1383 (_ : ℕ) : ℕ := 33
def rhoN_691 (i : ℕ) : ℕ := if i < 359 then rhoN_1382 i else rhoN_1383 i
def rhoN_345 (i : ℕ) : ℕ := if i < 358 then rhoN_690 i else rhoN_691 i
def rhoN_172 (i : ℕ) : ℕ := if i < 356 then rhoN_344 i else rhoN_345 i
def rhoN_1384 (_ : ℕ) : ℕ := 41
def rhoN_1385 (_ : ℕ) : ℕ := 40
def rhoN_692 (i : ℕ) : ℕ := if i < 361 then rhoN_1384 i else rhoN_1385 i
def rhoN_1386 (_ : ℕ) : ℕ := 42
def rhoN_1387 (_ : ℕ) : ℕ := 41
def rhoN_693 (i : ℕ) : ℕ := if i < 363 then rhoN_1386 i else rhoN_1387 i
def rhoN_346 (i : ℕ) : ℕ := if i < 362 then rhoN_692 i else rhoN_693 i
def rhoN_1388 (_ : ℕ) : ℕ := 42
def rhoN_1389 (_ : ℕ) : ℕ := 33
def rhoN_694 (i : ℕ) : ℕ := if i < 365 then rhoN_1388 i else rhoN_1389 i
def rhoN_1390 (_ : ℕ) : ℕ := 43
def rhoN_1391 (_ : ℕ) : ℕ := 34
def rhoN_695 (i : ℕ) : ℕ := if i < 367 then rhoN_1390 i else rhoN_1391 i
def rhoN_347 (i : ℕ) : ℕ := if i < 366 then rhoN_694 i else rhoN_695 i
def rhoN_173 (i : ℕ) : ℕ := if i < 364 then rhoN_346 i else rhoN_347 i
def rhoN_86 (i : ℕ) : ℕ := if i < 360 then rhoN_172 i else rhoN_173 i
def rhoN_1392 (_ : ℕ) : ℕ := 39
def rhoN_1393 (_ : ℕ) : ℕ := 38
def rhoN_696 (i : ℕ) : ℕ := if i < 369 then rhoN_1392 i else rhoN_1393 i
def rhoN_1394 (_ : ℕ) : ℕ := 40
def rhoN_1395 (_ : ℕ) : ℕ := 39
def rhoN_697 (i : ℕ) : ℕ := if i < 371 then rhoN_1394 i else rhoN_1395 i
def rhoN_348 (i : ℕ) : ℕ := if i < 370 then rhoN_696 i else rhoN_697 i
def rhoN_1396 (_ : ℕ) : ℕ := 40
def rhoN_1397 (_ : ℕ) : ℕ := 31
def rhoN_698 (i : ℕ) : ℕ := if i < 373 then rhoN_1396 i else rhoN_1397 i
def rhoN_1398 (_ : ℕ) : ℕ := 41
def rhoN_1399 (_ : ℕ) : ℕ := 32
def rhoN_699 (i : ℕ) : ℕ := if i < 375 then rhoN_1398 i else rhoN_1399 i
def rhoN_349 (i : ℕ) : ℕ := if i < 374 then rhoN_698 i else rhoN_699 i
def rhoN_174 (i : ℕ) : ℕ := if i < 372 then rhoN_348 i else rhoN_349 i
def rhoN_1400 (_ : ℕ) : ℕ := 58
def rhoN_1401 (_ : ℕ) : ℕ := 57
def rhoN_700 (i : ℕ) : ℕ := if i < 377 then rhoN_1400 i else rhoN_1401 i
def rhoN_1402 (_ : ℕ) : ℕ := 59
def rhoN_1403 (_ : ℕ) : ℕ := 58
def rhoN_701 (i : ℕ) : ℕ := if i < 379 then rhoN_1402 i else rhoN_1403 i
def rhoN_350 (i : ℕ) : ℕ := if i < 378 then rhoN_700 i else rhoN_701 i
def rhoN_1404 (_ : ℕ) : ℕ := 59
def rhoN_1405 (_ : ℕ) : ℕ := 50
def rhoN_702 (i : ℕ) : ℕ := if i < 381 then rhoN_1404 i else rhoN_1405 i
def rhoN_1406 (_ : ℕ) : ℕ := 60
def rhoN_1407 (_ : ℕ) : ℕ := 51
def rhoN_703 (i : ℕ) : ℕ := if i < 383 then rhoN_1406 i else rhoN_1407 i
def rhoN_351 (i : ℕ) : ℕ := if i < 382 then rhoN_702 i else rhoN_703 i
def rhoN_175 (i : ℕ) : ℕ := if i < 380 then rhoN_350 i else rhoN_351 i
def rhoN_87 (i : ℕ) : ℕ := if i < 376 then rhoN_174 i else rhoN_175 i
def rhoN_43 (i : ℕ) : ℕ := if i < 368 then rhoN_86 i else rhoN_87 i
def rhoN_21 (i : ℕ) : ℕ := if i < 352 then rhoN_42 i else rhoN_43 i
def rhoN_10 (i : ℕ) : ℕ := if i < 320 then rhoN_20 i else rhoN_21 i
def rhoN_1408 (_ : ℕ) : ℕ := 45
def rhoN_1409 (_ : ℕ) : ℕ := 54
def rhoN_704 (i : ℕ) : ℕ := if i < 385 then rhoN_1408 i else rhoN_1409 i
def rhoN_1410 (_ : ℕ) : ℕ := 44
def rhoN_1411 (_ : ℕ) : ℕ := 53
def rhoN_705 (i : ℕ) : ℕ := if i < 387 then rhoN_1410 i else rhoN_1411 i
def rhoN_352 (i : ℕ) : ℕ := if i < 386 then rhoN_704 i else rhoN_705 i
def rhoN_1412 (_ : ℕ) : ℕ := 46
def rhoN_1413 (_ : ℕ) : ℕ := 47
def rhoN_706 (i : ℕ) : ℕ := if i < 389 then rhoN_1412 i else rhoN_1413 i
def rhoN_1414 (_ : ℕ) : ℕ := 45
def rhoN_1415 (_ : ℕ) : ℕ := 46
def rhoN_707 (i : ℕ) : ℕ := if i < 391 then rhoN_1414 i else rhoN_1415 i
def rhoN_353 (i : ℕ) : ℕ := if i < 390 then rhoN_706 i else rhoN_707 i
def rhoN_176 (i : ℕ) : ℕ := if i < 388 then rhoN_352 i else rhoN_353 i
def rhoN_1416 (_ : ℕ) : ℕ := 46
def rhoN_1417 (_ : ℕ) : ℕ := 55
def rhoN_708 (i : ℕ) : ℕ := if i < 393 then rhoN_1416 i else rhoN_1417 i
def rhoN_1418 (_ : ℕ) : ℕ := 45
def rhoN_1419 (_ : ℕ) : ℕ := 54
def rhoN_709 (i : ℕ) : ℕ := if i < 395 then rhoN_1418 i else rhoN_1419 i
def rhoN_354 (i : ℕ) : ℕ := if i < 394 then rhoN_708 i else rhoN_709 i
def rhoN_1420 (_ : ℕ) : ℕ := 47
def rhoN_1421 (_ : ℕ) : ℕ := 48
def rhoN_710 (i : ℕ) : ℕ := if i < 397 then rhoN_1420 i else rhoN_1421 i
def rhoN_1422 (_ : ℕ) : ℕ := 46
def rhoN_1423 (_ : ℕ) : ℕ := 47
def rhoN_711 (i : ℕ) : ℕ := if i < 399 then rhoN_1422 i else rhoN_1423 i
def rhoN_355 (i : ℕ) : ℕ := if i < 398 then rhoN_710 i else rhoN_711 i
def rhoN_177 (i : ℕ) : ℕ := if i < 396 then rhoN_354 i else rhoN_355 i
def rhoN_88 (i : ℕ) : ℕ := if i < 392 then rhoN_176 i else rhoN_177 i
def rhoN_1424 (_ : ℕ) : ℕ := 28
def rhoN_1425 (_ : ℕ) : ℕ := 37
def rhoN_712 (i : ℕ) : ℕ := if i < 401 then rhoN_1424 i else rhoN_1425 i
def rhoN_1426 (_ : ℕ) : ℕ := 27
def rhoN_1427 (_ : ℕ) : ℕ := 36
def rhoN_713 (i : ℕ) : ℕ := if i < 403 then rhoN_1426 i else rhoN_1427 i
def rhoN_356 (i : ℕ) : ℕ := if i < 402 then rhoN_712 i else rhoN_713 i
def rhoN_1428 (_ : ℕ) : ℕ := 29
def rhoN_1429 (_ : ℕ) : ℕ := 30
def rhoN_714 (i : ℕ) : ℕ := if i < 405 then rhoN_1428 i else rhoN_1429 i
def rhoN_1430 (_ : ℕ) : ℕ := 28
def rhoN_1431 (_ : ℕ) : ℕ := 29
def rhoN_715 (i : ℕ) : ℕ := if i < 407 then rhoN_1430 i else rhoN_1431 i
def rhoN_357 (i : ℕ) : ℕ := if i < 406 then rhoN_714 i else rhoN_715 i
def rhoN_178 (i : ℕ) : ℕ := if i < 404 then rhoN_356 i else rhoN_357 i
def rhoN_1432 (_ : ℕ) : ℕ := 47
def rhoN_1433 (_ : ℕ) : ℕ := 56
def rhoN_716 (i : ℕ) : ℕ := if i < 409 then rhoN_1432 i else rhoN_1433 i
def rhoN_1434 (_ : ℕ) : ℕ := 46
def rhoN_1435 (_ : ℕ) : ℕ := 55
def rhoN_717 (i : ℕ) : ℕ := if i < 411 then rhoN_1434 i else rhoN_1435 i
def rhoN_358 (i : ℕ) : ℕ := if i < 410 then rhoN_716 i else rhoN_717 i
def rhoN_1436 (_ : ℕ) : ℕ := 48
def rhoN_1437 (_ : ℕ) : ℕ := 49
def rhoN_718 (i : ℕ) : ℕ := if i < 413 then rhoN_1436 i else rhoN_1437 i
def rhoN_1438 (_ : ℕ) : ℕ := 47
def rhoN_1439 (_ : ℕ) : ℕ := 48
def rhoN_719 (i : ℕ) : ℕ := if i < 415 then rhoN_1438 i else rhoN_1439 i
def rhoN_359 (i : ℕ) : ℕ := if i < 414 then rhoN_718 i else rhoN_719 i
def rhoN_179 (i : ℕ) : ℕ := if i < 412 then rhoN_358 i else rhoN_359 i
def rhoN_89 (i : ℕ) : ℕ := if i < 408 then rhoN_178 i else rhoN_179 i
def rhoN_44 (i : ℕ) : ℕ := if i < 400 then rhoN_88 i else rhoN_89 i
def rhoN_1440 (_ : ℕ) : ℕ := 30
def rhoN_1441 (_ : ℕ) : ℕ := 39
def rhoN_720 (i : ℕ) : ℕ := if i < 417 then rhoN_1440 i else rhoN_1441 i
def rhoN_1442 (_ : ℕ) : ℕ := 43
def rhoN_1443 (_ : ℕ) : ℕ := 52
def rhoN_721 (i : ℕ) : ℕ := if i < 419 then rhoN_1442 i else rhoN_1443 i
def rhoN_360 (i : ℕ) : ℕ := if i < 418 then rhoN_720 i else rhoN_721 i
def rhoN_1444 (_ : ℕ) : ℕ := 31
def rhoN_1445 (_ : ℕ) : ℕ := 32
def rhoN_722 (i : ℕ) : ℕ := if i < 421 then rhoN_1444 i else rhoN_1445 i
def rhoN_1446 (_ : ℕ) : ℕ := 44
def rhoN_1447 (_ : ℕ) : ℕ := 45
def rhoN_723 (i : ℕ) : ℕ := if i < 423 then rhoN_1446 i else rhoN_1447 i
def rhoN_361 (i : ℕ) : ℕ := if i < 422 then rhoN_722 i else rhoN_723 i
def rhoN_180 (i : ℕ) : ℕ := if i < 420 then rhoN_360 i else rhoN_361 i
def rhoN_1448 (_ : ℕ) : ℕ := 31
def rhoN_1449 (_ : ℕ) : ℕ := 40
def rhoN_724 (i : ℕ) : ℕ := if i < 425 then rhoN_1448 i else rhoN_1449 i
def rhoN_1450 (_ : ℕ) : ℕ := 44
def rhoN_1451 (_ : ℕ) : ℕ := 53
def rhoN_725 (i : ℕ) : ℕ := if i < 427 then rhoN_1450 i else rhoN_1451 i
def rhoN_362 (i : ℕ) : ℕ := if i < 426 then rhoN_724 i else rhoN_725 i
def rhoN_1452 (_ : ℕ) : ℕ := 32
def rhoN_1453 (_ : ℕ) : ℕ := 33
def rhoN_726 (i : ℕ) : ℕ := if i < 429 then rhoN_1452 i else rhoN_1453 i
def rhoN_1454 (_ : ℕ) : ℕ := 45
def rhoN_1455 (_ : ℕ) : ℕ := 46
def rhoN_727 (i : ℕ) : ℕ := if i < 431 then rhoN_1454 i else rhoN_1455 i
def rhoN_363 (i : ℕ) : ℕ := if i < 430 then rhoN_726 i else rhoN_727 i
def rhoN_181 (i : ℕ) : ℕ := if i < 428 then rhoN_362 i else rhoN_363 i
def rhoN_90 (i : ℕ) : ℕ := if i < 424 then rhoN_180 i else rhoN_181 i
def rhoN_1456 (_ : ℕ) : ℕ := 29
def rhoN_1457 (_ : ℕ) : ℕ := 38
def rhoN_728 (i : ℕ) : ℕ := if i < 433 then rhoN_1456 i else rhoN_1457 i
def rhoN_1458 (_ : ℕ) : ℕ := 42
def rhoN_1459 (_ : ℕ) : ℕ := 51
def rhoN_729 (i : ℕ) : ℕ := if i < 435 then rhoN_1458 i else rhoN_1459 i
def rhoN_364 (i : ℕ) : ℕ := if i < 434 then rhoN_728 i else rhoN_729 i
def rhoN_1460 (_ : ℕ) : ℕ := 30
def rhoN_1461 (_ : ℕ) : ℕ := 31
def rhoN_730 (i : ℕ) : ℕ := if i < 437 then rhoN_1460 i else rhoN_1461 i
def rhoN_1462 (_ : ℕ) : ℕ := 43
def rhoN_1463 (_ : ℕ) : ℕ := 44
def rhoN_731 (i : ℕ) : ℕ := if i < 439 then rhoN_1462 i else rhoN_1463 i
def rhoN_365 (i : ℕ) : ℕ := if i < 438 then rhoN_730 i else rhoN_731 i
def rhoN_182 (i : ℕ) : ℕ := if i < 436 then rhoN_364 i else rhoN_365 i
def rhoN_1464 (_ : ℕ) : ℕ := 48
def rhoN_1465 (_ : ℕ) : ℕ := 57
def rhoN_732 (i : ℕ) : ℕ := if i < 441 then rhoN_1464 i else rhoN_1465 i
def rhoN_1466 (_ : ℕ) : ℕ := 61
def rhoN_1467 (_ : ℕ) : ℕ := 70
def rhoN_733 (i : ℕ) : ℕ := if i < 443 then rhoN_1466 i else rhoN_1467 i
def rhoN_366 (i : ℕ) : ℕ := if i < 442 then rhoN_732 i else rhoN_733 i
def rhoN_1468 (_ : ℕ) : ℕ := 49
def rhoN_1469 (_ : ℕ) : ℕ := 50
def rhoN_734 (i : ℕ) : ℕ := if i < 445 then rhoN_1468 i else rhoN_1469 i
def rhoN_1470 (_ : ℕ) : ℕ := 62
def rhoN_1471 (_ : ℕ) : ℕ := 63
def rhoN_735 (i : ℕ) : ℕ := if i < 447 then rhoN_1470 i else rhoN_1471 i
def rhoN_367 (i : ℕ) : ℕ := if i < 446 then rhoN_734 i else rhoN_735 i
def rhoN_183 (i : ℕ) : ℕ := if i < 444 then rhoN_366 i else rhoN_367 i
def rhoN_91 (i : ℕ) : ℕ := if i < 440 then rhoN_182 i else rhoN_183 i
def rhoN_45 (i : ℕ) : ℕ := if i < 432 then rhoN_90 i else rhoN_91 i
def rhoN_22 (i : ℕ) : ℕ := if i < 416 then rhoN_44 i else rhoN_45 i
def rhoN_1472 (_ : ℕ) : ℕ := 44
def rhoN_1473 (_ : ℕ) : ℕ := 53
def rhoN_736 (i : ℕ) : ℕ := if i < 449 then rhoN_1472 i else rhoN_1473 i
def rhoN_1474 (_ : ℕ) : ℕ := 43
def rhoN_1475 (_ : ℕ) : ℕ := 52
def rhoN_737 (i : ℕ) : ℕ := if i < 451 then rhoN_1474 i else rhoN_1475 i
def rhoN_368 (i : ℕ) : ℕ := if i < 450 then rhoN_736 i else rhoN_737 i
def rhoN_1476 (_ : ℕ) : ℕ := 45
def rhoN_1477 (_ : ℕ) : ℕ := 46
def rhoN_738 (i : ℕ) : ℕ := if i < 453 then rhoN_1476 i else rhoN_1477 i
def rhoN_1478 (_ : ℕ) : ℕ := 44
def rhoN_1479 (_ : ℕ) : ℕ := 45
def rhoN_739 (i : ℕ) : ℕ := if i < 455 then rhoN_1478 i else rhoN_1479 i
def rhoN_369 (i : ℕ) : ℕ := if i < 454 then rhoN_738 i else rhoN_739 i
def rhoN_184 (i : ℕ) : ℕ := if i < 452 then rhoN_368 i else rhoN_369 i
def rhoN_1480 (_ : ℕ) : ℕ := 45
def rhoN_1481 (_ : ℕ) : ℕ := 54
def rhoN_740 (i : ℕ) : ℕ := if i < 457 then rhoN_1480 i else rhoN_1481 i
def rhoN_1482 (_ : ℕ) : ℕ := 44
def rhoN_1483 (_ : ℕ) : ℕ := 53
def rhoN_741 (i : ℕ) : ℕ := if i < 459 then rhoN_1482 i else rhoN_1483 i
def rhoN_370 (i : ℕ) : ℕ := if i < 458 then rhoN_740 i else rhoN_741 i
def rhoN_1484 (_ : ℕ) : ℕ := 46
def rhoN_1485 (_ : ℕ) : ℕ := 47
def rhoN_742 (i : ℕ) : ℕ := if i < 461 then rhoN_1484 i else rhoN_1485 i
def rhoN_1486 (_ : ℕ) : ℕ := 45
def rhoN_1487 (_ : ℕ) : ℕ := 46
def rhoN_743 (i : ℕ) : ℕ := if i < 463 then rhoN_1486 i else rhoN_1487 i
def rhoN_371 (i : ℕ) : ℕ := if i < 462 then rhoN_742 i else rhoN_743 i
def rhoN_185 (i : ℕ) : ℕ := if i < 460 then rhoN_370 i else rhoN_371 i
def rhoN_92 (i : ℕ) : ℕ := if i < 456 then rhoN_184 i else rhoN_185 i
def rhoN_1488 (_ : ℕ) : ℕ := 27
def rhoN_1489 (_ : ℕ) : ℕ := 36
def rhoN_744 (i : ℕ) : ℕ := if i < 465 then rhoN_1488 i else rhoN_1489 i
def rhoN_1490 (_ : ℕ) : ℕ := 26
def rhoN_1491 (_ : ℕ) : ℕ := 35
def rhoN_745 (i : ℕ) : ℕ := if i < 467 then rhoN_1490 i else rhoN_1491 i
def rhoN_372 (i : ℕ) : ℕ := if i < 466 then rhoN_744 i else rhoN_745 i
def rhoN_1492 (_ : ℕ) : ℕ := 28
def rhoN_1493 (_ : ℕ) : ℕ := 29
def rhoN_746 (i : ℕ) : ℕ := if i < 469 then rhoN_1492 i else rhoN_1493 i
def rhoN_1494 (_ : ℕ) : ℕ := 27
def rhoN_1495 (_ : ℕ) : ℕ := 28
def rhoN_747 (i : ℕ) : ℕ := if i < 471 then rhoN_1494 i else rhoN_1495 i
def rhoN_373 (i : ℕ) : ℕ := if i < 470 then rhoN_746 i else rhoN_747 i
def rhoN_186 (i : ℕ) : ℕ := if i < 468 then rhoN_372 i else rhoN_373 i
def rhoN_1496 (_ : ℕ) : ℕ := 46
def rhoN_1497 (_ : ℕ) : ℕ := 55
def rhoN_748 (i : ℕ) : ℕ := if i < 473 then rhoN_1496 i else rhoN_1497 i
def rhoN_1498 (_ : ℕ) : ℕ := 45
def rhoN_1499 (_ : ℕ) : ℕ := 54
def rhoN_749 (i : ℕ) : ℕ := if i < 475 then rhoN_1498 i else rhoN_1499 i
def rhoN_374 (i : ℕ) : ℕ := if i < 474 then rhoN_748 i else rhoN_749 i
def rhoN_1500 (_ : ℕ) : ℕ := 47
def rhoN_1501 (_ : ℕ) : ℕ := 48
def rhoN_750 (i : ℕ) : ℕ := if i < 477 then rhoN_1500 i else rhoN_1501 i
def rhoN_1502 (_ : ℕ) : ℕ := 46
def rhoN_1503 (_ : ℕ) : ℕ := 47
def rhoN_751 (i : ℕ) : ℕ := if i < 479 then rhoN_1502 i else rhoN_1503 i
def rhoN_375 (i : ℕ) : ℕ := if i < 478 then rhoN_750 i else rhoN_751 i
def rhoN_187 (i : ℕ) : ℕ := if i < 476 then rhoN_374 i else rhoN_375 i
def rhoN_93 (i : ℕ) : ℕ := if i < 472 then rhoN_186 i else rhoN_187 i
def rhoN_46 (i : ℕ) : ℕ := if i < 464 then rhoN_92 i else rhoN_93 i
def rhoN_1504 (_ : ℕ) : ℕ := 29
def rhoN_1505 (_ : ℕ) : ℕ := 38
def rhoN_752 (i : ℕ) : ℕ := if i < 481 then rhoN_1504 i else rhoN_1505 i
def rhoN_1506 (_ : ℕ) : ℕ := 42
def rhoN_1507 (_ : ℕ) : ℕ := 51
def rhoN_753 (i : ℕ) : ℕ := if i < 483 then rhoN_1506 i else rhoN_1507 i
def rhoN_376 (i : ℕ) : ℕ := if i < 482 then rhoN_752 i else rhoN_753 i
def rhoN_1508 (_ : ℕ) : ℕ := 30
def rhoN_1509 (_ : ℕ) : ℕ := 31
def rhoN_754 (i : ℕ) : ℕ := if i < 485 then rhoN_1508 i else rhoN_1509 i
def rhoN_1510 (_ : ℕ) : ℕ := 43
def rhoN_1511 (_ : ℕ) : ℕ := 44
def rhoN_755 (i : ℕ) : ℕ := if i < 487 then rhoN_1510 i else rhoN_1511 i
def rhoN_377 (i : ℕ) : ℕ := if i < 486 then rhoN_754 i else rhoN_755 i
def rhoN_188 (i : ℕ) : ℕ := if i < 484 then rhoN_376 i else rhoN_377 i
def rhoN_1512 (_ : ℕ) : ℕ := 30
def rhoN_1513 (_ : ℕ) : ℕ := 39
def rhoN_756 (i : ℕ) : ℕ := if i < 489 then rhoN_1512 i else rhoN_1513 i
def rhoN_1514 (_ : ℕ) : ℕ := 43
def rhoN_1515 (_ : ℕ) : ℕ := 52
def rhoN_757 (i : ℕ) : ℕ := if i < 491 then rhoN_1514 i else rhoN_1515 i
def rhoN_378 (i : ℕ) : ℕ := if i < 490 then rhoN_756 i else rhoN_757 i
def rhoN_1516 (_ : ℕ) : ℕ := 31
def rhoN_1517 (_ : ℕ) : ℕ := 32
def rhoN_758 (i : ℕ) : ℕ := if i < 493 then rhoN_1516 i else rhoN_1517 i
def rhoN_1518 (_ : ℕ) : ℕ := 44
def rhoN_1519 (_ : ℕ) : ℕ := 45
def rhoN_759 (i : ℕ) : ℕ := if i < 495 then rhoN_1518 i else rhoN_1519 i
def rhoN_379 (i : ℕ) : ℕ := if i < 494 then rhoN_758 i else rhoN_759 i
def rhoN_189 (i : ℕ) : ℕ := if i < 492 then rhoN_378 i else rhoN_379 i
def rhoN_94 (i : ℕ) : ℕ := if i < 488 then rhoN_188 i else rhoN_189 i
def rhoN_1520 (_ : ℕ) : ℕ := 28
def rhoN_1521 (_ : ℕ) : ℕ := 37
def rhoN_760 (i : ℕ) : ℕ := if i < 497 then rhoN_1520 i else rhoN_1521 i
def rhoN_1522 (_ : ℕ) : ℕ := 41
def rhoN_1523 (_ : ℕ) : ℕ := 50
def rhoN_761 (i : ℕ) : ℕ := if i < 499 then rhoN_1522 i else rhoN_1523 i
def rhoN_380 (i : ℕ) : ℕ := if i < 498 then rhoN_760 i else rhoN_761 i
def rhoN_1524 (_ : ℕ) : ℕ := 29
def rhoN_1525 (_ : ℕ) : ℕ := 30
def rhoN_762 (i : ℕ) : ℕ := if i < 501 then rhoN_1524 i else rhoN_1525 i
def rhoN_1526 (_ : ℕ) : ℕ := 42
def rhoN_1527 (_ : ℕ) : ℕ := 43
def rhoN_763 (i : ℕ) : ℕ := if i < 503 then rhoN_1526 i else rhoN_1527 i
def rhoN_381 (i : ℕ) : ℕ := if i < 502 then rhoN_762 i else rhoN_763 i
def rhoN_190 (i : ℕ) : ℕ := if i < 500 then rhoN_380 i else rhoN_381 i
def rhoN_1528 (_ : ℕ) : ℕ := 47
def rhoN_1529 (_ : ℕ) : ℕ := 56
def rhoN_764 (i : ℕ) : ℕ := if i < 505 then rhoN_1528 i else rhoN_1529 i
def rhoN_1530 (_ : ℕ) : ℕ := 60
def rhoN_1531 (_ : ℕ) : ℕ := 69
def rhoN_765 (i : ℕ) : ℕ := if i < 507 then rhoN_1530 i else rhoN_1531 i
def rhoN_382 (i : ℕ) : ℕ := if i < 506 then rhoN_764 i else rhoN_765 i
def rhoN_1532 (_ : ℕ) : ℕ := 48
def rhoN_1533 (_ : ℕ) : ℕ := 49
def rhoN_766 (i : ℕ) : ℕ := if i < 509 then rhoN_1532 i else rhoN_1533 i
def rhoN_1534 (_ : ℕ) : ℕ := 61
def rhoN_1535 (_ : ℕ) : ℕ := 62
def rhoN_767 (i : ℕ) : ℕ := if i < 511 then rhoN_1534 i else rhoN_1535 i
def rhoN_383 (i : ℕ) : ℕ := if i < 510 then rhoN_766 i else rhoN_767 i
def rhoN_191 (i : ℕ) : ℕ := if i < 508 then rhoN_382 i else rhoN_383 i
def rhoN_95 (i : ℕ) : ℕ := if i < 504 then rhoN_190 i else rhoN_191 i
def rhoN_47 (i : ℕ) : ℕ := if i < 496 then rhoN_94 i else rhoN_95 i
def rhoN_23 (i : ℕ) : ℕ := if i < 480 then rhoN_46 i else rhoN_47 i
def rhoN_11 (i : ℕ) : ℕ := if i < 448 then rhoN_22 i else rhoN_23 i
def rhoN_5 (i : ℕ) : ℕ := if i < 384 then rhoN_10 i else rhoN_11 i
def rhoN_2 (i : ℕ) : ℕ := if i < 256 then rhoN_4 i else rhoN_5 i
def rhoN_1536 (_ : ℕ) : ℕ := 52
def rhoN_1537 (_ : ℕ) : ℕ := 51
def rhoN_768 (i : ℕ) : ℕ := if i < 513 then rhoN_1536 i else rhoN_1537 i
def rhoN_1538 (_ : ℕ) : ℕ := 39
def rhoN_1539 (_ : ℕ) : ℕ := 38
def rhoN_769 (i : ℕ) : ℕ := if i < 515 then rhoN_1538 i else rhoN_1539 i
def rhoN_384 (i : ℕ) : ℕ := if i < 514 then rhoN_768 i else rhoN_769 i
def rhoN_1540 (_ : ℕ) : ℕ := 59
def rhoN_1541 (_ : ℕ) : ℕ := 50
def rhoN_770 (i : ℕ) : ℕ := if i < 517 then rhoN_1540 i else rhoN_1541 i
def rhoN_1542 (_ : ℕ) : ℕ := 46
def rhoN_1543 (_ : ℕ) : ℕ := 37
def rhoN_771 (i : ℕ) : ℕ := if i < 519 then rhoN_1542 i else rhoN_1543 i
def rhoN_385 (i : ℕ) : ℕ := if i < 518 then rhoN_770 i else rhoN_771 i
def rhoN_192 (i : ℕ) : ℕ := if i < 516 then rhoN_384 i else rhoN_385 i
def rhoN_1544 (_ : ℕ) : ℕ := 53
def rhoN_1545 (_ : ℕ) : ℕ := 52
def rhoN_772 (i : ℕ) : ℕ := if i < 521 then rhoN_1544 i else rhoN_1545 i
def rhoN_1546 (_ : ℕ) : ℕ := 40
def rhoN_1547 (_ : ℕ) : ℕ := 39
def rhoN_773 (i : ℕ) : ℕ := if i < 523 then rhoN_1546 i else rhoN_1547 i
def rhoN_386 (i : ℕ) : ℕ := if i < 522 then rhoN_772 i else rhoN_773 i
def rhoN_1548 (_ : ℕ) : ℕ := 60
def rhoN_1549 (_ : ℕ) : ℕ := 51
def rhoN_774 (i : ℕ) : ℕ := if i < 525 then rhoN_1548 i else rhoN_1549 i
def rhoN_1550 (_ : ℕ) : ℕ := 47
def rhoN_1551 (_ : ℕ) : ℕ := 38
def rhoN_775 (i : ℕ) : ℕ := if i < 527 then rhoN_1550 i else rhoN_1551 i
def rhoN_387 (i : ℕ) : ℕ := if i < 526 then rhoN_774 i else rhoN_775 i
def rhoN_193 (i : ℕ) : ℕ := if i < 524 then rhoN_386 i else rhoN_387 i
def rhoN_96 (i : ℕ) : ℕ := if i < 520 then rhoN_192 i else rhoN_193 i
def rhoN_1552 (_ : ℕ) : ℕ := 35
def rhoN_1553 (_ : ℕ) : ℕ := 34
def rhoN_776 (i : ℕ) : ℕ := if i < 529 then rhoN_1552 i else rhoN_1553 i
def rhoN_1554 (_ : ℕ) : ℕ := 22
def rhoN_1555 (_ : ℕ) : ℕ := 21
def rhoN_777 (i : ℕ) : ℕ := if i < 531 then rhoN_1554 i else rhoN_1555 i
def rhoN_388 (i : ℕ) : ℕ := if i < 530 then rhoN_776 i else rhoN_777 i
def rhoN_1556 (_ : ℕ) : ℕ := 42
def rhoN_1557 (_ : ℕ) : ℕ := 33
def rhoN_778 (i : ℕ) : ℕ := if i < 533 then rhoN_1556 i else rhoN_1557 i
def rhoN_1558 (_ : ℕ) : ℕ := 29
def rhoN_1559 (_ : ℕ) : ℕ := 20
def rhoN_779 (i : ℕ) : ℕ := if i < 535 then rhoN_1558 i else rhoN_1559 i
def rhoN_389 (i : ℕ) : ℕ := if i < 534 then rhoN_778 i else rhoN_779 i
def rhoN_194 (i : ℕ) : ℕ := if i < 532 then rhoN_388 i else rhoN_389 i
def rhoN_1560 (_ : ℕ) : ℕ := 54
def rhoN_1561 (_ : ℕ) : ℕ := 53
def rhoN_780 (i : ℕ) : ℕ := if i < 537 then rhoN_1560 i else rhoN_1561 i
def rhoN_1562 (_ : ℕ) : ℕ := 41
def rhoN_1563 (_ : ℕ) : ℕ := 40
def rhoN_781 (i : ℕ) : ℕ := if i < 539 then rhoN_1562 i else rhoN_1563 i
def rhoN_390 (i : ℕ) : ℕ := if i < 538 then rhoN_780 i else rhoN_781 i
def rhoN_1564 (_ : ℕ) : ℕ := 61
def rhoN_1565 (_ : ℕ) : ℕ := 52
def rhoN_782 (i : ℕ) : ℕ := if i < 541 then rhoN_1564 i else rhoN_1565 i
def rhoN_1566 (_ : ℕ) : ℕ := 48
def rhoN_1567 (_ : ℕ) : ℕ := 39
def rhoN_783 (i : ℕ) : ℕ := if i < 543 then rhoN_1566 i else rhoN_1567 i
def rhoN_391 (i : ℕ) : ℕ := if i < 542 then rhoN_782 i else rhoN_783 i
def rhoN_195 (i : ℕ) : ℕ := if i < 540 then rhoN_390 i else rhoN_391 i
def rhoN_97 (i : ℕ) : ℕ := if i < 536 then rhoN_194 i else rhoN_195 i
def rhoN_48 (i : ℕ) : ℕ := if i < 528 then rhoN_96 i else rhoN_97 i
def rhoN_1568 (_ : ℕ) : ℕ := 37
def rhoN_1569 (_ : ℕ) : ℕ := 36
def rhoN_784 (i : ℕ) : ℕ := if i < 545 then rhoN_1568 i else rhoN_1569 i
def rhoN_1570 (_ : ℕ) : ℕ := 38
def rhoN_1571 (_ : ℕ) : ℕ := 37
def rhoN_785 (i : ℕ) : ℕ := if i < 547 then rhoN_1570 i else rhoN_1571 i
def rhoN_392 (i : ℕ) : ℕ := if i < 546 then rhoN_784 i else rhoN_785 i
def rhoN_1572 (_ : ℕ) : ℕ := 44
def rhoN_1573 (_ : ℕ) : ℕ := 35
def rhoN_786 (i : ℕ) : ℕ := if i < 549 then rhoN_1572 i else rhoN_1573 i
def rhoN_1574 (_ : ℕ) : ℕ := 45
def rhoN_1575 (_ : ℕ) : ℕ := 36
def rhoN_787 (i : ℕ) : ℕ := if i < 551 then rhoN_1574 i else rhoN_1575 i
def rhoN_393 (i : ℕ) : ℕ := if i < 550 then rhoN_786 i else rhoN_787 i
def rhoN_196 (i : ℕ) : ℕ := if i < 548 then rhoN_392 i else rhoN_393 i
def rhoN_1576 (_ : ℕ) : ℕ := 38
def rhoN_1577 (_ : ℕ) : ℕ := 37
def rhoN_788 (i : ℕ) : ℕ := if i < 553 then rhoN_1576 i else rhoN_1577 i
def rhoN_1578 (_ : ℕ) : ℕ := 39
def rhoN_1579 (_ : ℕ) : ℕ := 38
def rhoN_789 (i : ℕ) : ℕ := if i < 555 then rhoN_1578 i else rhoN_1579 i
def rhoN_394 (i : ℕ) : ℕ := if i < 554 then rhoN_788 i else rhoN_789 i
def rhoN_1580 (_ : ℕ) : ℕ := 45
def rhoN_1581 (_ : ℕ) : ℕ := 36
def rhoN_790 (i : ℕ) : ℕ := if i < 557 then rhoN_1580 i else rhoN_1581 i
def rhoN_1582 (_ : ℕ) : ℕ := 46
def rhoN_1583 (_ : ℕ) : ℕ := 37
def rhoN_791 (i : ℕ) : ℕ := if i < 559 then rhoN_1582 i else rhoN_1583 i
def rhoN_395 (i : ℕ) : ℕ := if i < 558 then rhoN_790 i else rhoN_791 i
def rhoN_197 (i : ℕ) : ℕ := if i < 556 then rhoN_394 i else rhoN_395 i
def rhoN_98 (i : ℕ) : ℕ := if i < 552 then rhoN_196 i else rhoN_197 i
def rhoN_1584 (_ : ℕ) : ℕ := 36
def rhoN_1585 (_ : ℕ) : ℕ := 35
def rhoN_792 (i : ℕ) : ℕ := if i < 561 then rhoN_1584 i else rhoN_1585 i
def rhoN_1586 (_ : ℕ) : ℕ := 37
def rhoN_1587 (_ : ℕ) : ℕ := 36
def rhoN_793 (i : ℕ) : ℕ := if i < 563 then rhoN_1586 i else rhoN_1587 i
def rhoN_396 (i : ℕ) : ℕ := if i < 562 then rhoN_792 i else rhoN_793 i
def rhoN_1588 (_ : ℕ) : ℕ := 43
def rhoN_1589 (_ : ℕ) : ℕ := 34
def rhoN_794 (i : ℕ) : ℕ := if i < 565 then rhoN_1588 i else rhoN_1589 i
def rhoN_1590 (_ : ℕ) : ℕ := 44
def rhoN_1591 (_ : ℕ) : ℕ := 35
def rhoN_795 (i : ℕ) : ℕ := if i < 567 then rhoN_1590 i else rhoN_1591 i
def rhoN_397 (i : ℕ) : ℕ := if i < 566 then rhoN_794 i else rhoN_795 i
def rhoN_198 (i : ℕ) : ℕ := if i < 564 then rhoN_396 i else rhoN_397 i
def rhoN_1592 (_ : ℕ) : ℕ := 55
def rhoN_1593 (_ : ℕ) : ℕ := 54
def rhoN_796 (i : ℕ) : ℕ := if i < 569 then rhoN_1592 i else rhoN_1593 i
def rhoN_1594 (_ : ℕ) : ℕ := 56
def rhoN_1595 (_ : ℕ) : ℕ := 55
def rhoN_797 (i : ℕ) : ℕ := if i < 571 then rhoN_1594 i else rhoN_1595 i
def rhoN_398 (i : ℕ) : ℕ := if i < 570 then rhoN_796 i else rhoN_797 i
def rhoN_1596 (_ : ℕ) : ℕ := 62
def rhoN_1597 (_ : ℕ) : ℕ := 53
def rhoN_798 (i : ℕ) : ℕ := if i < 573 then rhoN_1596 i else rhoN_1597 i
def rhoN_1598 (_ : ℕ) : ℕ := 63
def rhoN_1599 (_ : ℕ) : ℕ := 54
def rhoN_799 (i : ℕ) : ℕ := if i < 575 then rhoN_1598 i else rhoN_1599 i
def rhoN_399 (i : ℕ) : ℕ := if i < 574 then rhoN_798 i else rhoN_799 i
def rhoN_199 (i : ℕ) : ℕ := if i < 572 then rhoN_398 i else rhoN_399 i
def rhoN_99 (i : ℕ) : ℕ := if i < 568 then rhoN_198 i else rhoN_199 i
def rhoN_49 (i : ℕ) : ℕ := if i < 560 then rhoN_98 i else rhoN_99 i
def rhoN_24 (i : ℕ) : ℕ := if i < 544 then rhoN_48 i else rhoN_49 i
def rhoN_1600 (_ : ℕ) : ℕ := 53
def rhoN_1601 (_ : ℕ) : ℕ := 52
def rhoN_800 (i : ℕ) : ℕ := if i < 577 then rhoN_1600 i else rhoN_1601 i
def rhoN_1602 (_ : ℕ) : ℕ := 40
def rhoN_1603 (_ : ℕ) : ℕ := 39
def rhoN_801 (i : ℕ) : ℕ := if i < 579 then rhoN_1602 i else rhoN_1603 i
def rhoN_400 (i : ℕ) : ℕ := if i < 578 then rhoN_800 i else rhoN_801 i
def rhoN_1604 (_ : ℕ) : ℕ := 60
def rhoN_1605 (_ : ℕ) : ℕ := 51
def rhoN_802 (i : ℕ) : ℕ := if i < 581 then rhoN_1604 i else rhoN_1605 i
def rhoN_1606 (_ : ℕ) : ℕ := 47
def rhoN_1607 (_ : ℕ) : ℕ := 38
def rhoN_803 (i : ℕ) : ℕ := if i < 583 then rhoN_1606 i else rhoN_1607 i
def rhoN_401 (i : ℕ) : ℕ := if i < 582 then rhoN_802 i else rhoN_803 i
def rhoN_200 (i : ℕ) : ℕ := if i < 580 then rhoN_400 i else rhoN_401 i
def rhoN_1608 (_ : ℕ) : ℕ := 54
def rhoN_1609 (_ : ℕ) : ℕ := 53
def rhoN_804 (i : ℕ) : ℕ := if i < 585 then rhoN_1608 i else rhoN_1609 i
def rhoN_1610 (_ : ℕ) : ℕ := 41
def rhoN_1611 (_ : ℕ) : ℕ := 40
def rhoN_805 (i : ℕ) : ℕ := if i < 587 then rhoN_1610 i else rhoN_1611 i
def rhoN_402 (i : ℕ) : ℕ := if i < 586 then rhoN_804 i else rhoN_805 i
def rhoN_1612 (_ : ℕ) : ℕ := 61
def rhoN_1613 (_ : ℕ) : ℕ := 52
def rhoN_806 (i : ℕ) : ℕ := if i < 589 then rhoN_1612 i else rhoN_1613 i
def rhoN_1614 (_ : ℕ) : ℕ := 48
def rhoN_1615 (_ : ℕ) : ℕ := 39
def rhoN_807 (i : ℕ) : ℕ := if i < 591 then rhoN_1614 i else rhoN_1615 i
def rhoN_403 (i : ℕ) : ℕ := if i < 590 then rhoN_806 i else rhoN_807 i
def rhoN_201 (i : ℕ) : ℕ := if i < 588 then rhoN_402 i else rhoN_403 i
def rhoN_100 (i : ℕ) : ℕ := if i < 584 then rhoN_200 i else rhoN_201 i
def rhoN_1616 (_ : ℕ) : ℕ := 36
def rhoN_1617 (_ : ℕ) : ℕ := 35
def rhoN_808 (i : ℕ) : ℕ := if i < 593 then rhoN_1616 i else rhoN_1617 i
def rhoN_1618 (_ : ℕ) : ℕ := 23
def rhoN_1619 (_ : ℕ) : ℕ := 22
def rhoN_809 (i : ℕ) : ℕ := if i < 595 then rhoN_1618 i else rhoN_1619 i
def rhoN_404 (i : ℕ) : ℕ := if i < 594 then rhoN_808 i else rhoN_809 i
def rhoN_1620 (_ : ℕ) : ℕ := 43
def rhoN_1621 (_ : ℕ) : ℕ := 34
def rhoN_810 (i : ℕ) : ℕ := if i < 597 then rhoN_1620 i else rhoN_1621 i
def rhoN_1622 (_ : ℕ) : ℕ := 30
def rhoN_1623 (_ : ℕ) : ℕ := 21
def rhoN_811 (i : ℕ) : ℕ := if i < 599 then rhoN_1622 i else rhoN_1623 i
def rhoN_405 (i : ℕ) : ℕ := if i < 598 then rhoN_810 i else rhoN_811 i
def rhoN_202 (i : ℕ) : ℕ := if i < 596 then rhoN_404 i else rhoN_405 i
def rhoN_1624 (_ : ℕ) : ℕ := 55
def rhoN_1625 (_ : ℕ) : ℕ := 54
def rhoN_812 (i : ℕ) : ℕ := if i < 601 then rhoN_1624 i else rhoN_1625 i
def rhoN_1626 (_ : ℕ) : ℕ := 42
def rhoN_1627 (_ : ℕ) : ℕ := 41
def rhoN_813 (i : ℕ) : ℕ := if i < 603 then rhoN_1626 i else rhoN_1627 i
def rhoN_406 (i : ℕ) : ℕ := if i < 602 then rhoN_812 i else rhoN_813 i
def rhoN_1628 (_ : ℕ) : ℕ := 62
def rhoN_1629 (_ : ℕ) : ℕ := 53
def rhoN_814 (i : ℕ) : ℕ := if i < 605 then rhoN_1628 i else rhoN_1629 i
def rhoN_1630 (_ : ℕ) : ℕ := 49
def rhoN_1631 (_ : ℕ) : ℕ := 40
def rhoN_815 (i : ℕ) : ℕ := if i < 607 then rhoN_1630 i else rhoN_1631 i
def rhoN_407 (i : ℕ) : ℕ := if i < 606 then rhoN_814 i else rhoN_815 i
def rhoN_203 (i : ℕ) : ℕ := if i < 604 then rhoN_406 i else rhoN_407 i
def rhoN_101 (i : ℕ) : ℕ := if i < 600 then rhoN_202 i else rhoN_203 i
def rhoN_50 (i : ℕ) : ℕ := if i < 592 then rhoN_100 i else rhoN_101 i
def rhoN_1632 (_ : ℕ) : ℕ := 38
def rhoN_1633 (_ : ℕ) : ℕ := 37
def rhoN_816 (i : ℕ) : ℕ := if i < 609 then rhoN_1632 i else rhoN_1633 i
def rhoN_1634 (_ : ℕ) : ℕ := 39
def rhoN_1635 (_ : ℕ) : ℕ := 38
def rhoN_817 (i : ℕ) : ℕ := if i < 611 then rhoN_1634 i else rhoN_1635 i
def rhoN_408 (i : ℕ) : ℕ := if i < 610 then rhoN_816 i else rhoN_817 i
def rhoN_1636 (_ : ℕ) : ℕ := 45
def rhoN_1637 (_ : ℕ) : ℕ := 36
def rhoN_818 (i : ℕ) : ℕ := if i < 613 then rhoN_1636 i else rhoN_1637 i
def rhoN_1638 (_ : ℕ) : ℕ := 46
def rhoN_1639 (_ : ℕ) : ℕ := 37
def rhoN_819 (i : ℕ) : ℕ := if i < 615 then rhoN_1638 i else rhoN_1639 i
def rhoN_409 (i : ℕ) : ℕ := if i < 614 then rhoN_818 i else rhoN_819 i
def rhoN_204 (i : ℕ) : ℕ := if i < 612 then rhoN_408 i else rhoN_409 i
def rhoN_1640 (_ : ℕ) : ℕ := 39
def rhoN_1641 (_ : ℕ) : ℕ := 38
def rhoN_820 (i : ℕ) : ℕ := if i < 617 then rhoN_1640 i else rhoN_1641 i
def rhoN_1642 (_ : ℕ) : ℕ := 40
def rhoN_1643 (_ : ℕ) : ℕ := 39
def rhoN_821 (i : ℕ) : ℕ := if i < 619 then rhoN_1642 i else rhoN_1643 i
def rhoN_410 (i : ℕ) : ℕ := if i < 618 then rhoN_820 i else rhoN_821 i
def rhoN_1644 (_ : ℕ) : ℕ := 46
def rhoN_1645 (_ : ℕ) : ℕ := 37
def rhoN_822 (i : ℕ) : ℕ := if i < 621 then rhoN_1644 i else rhoN_1645 i
def rhoN_1646 (_ : ℕ) : ℕ := 47
def rhoN_1647 (_ : ℕ) : ℕ := 38
def rhoN_823 (i : ℕ) : ℕ := if i < 623 then rhoN_1646 i else rhoN_1647 i
def rhoN_411 (i : ℕ) : ℕ := if i < 622 then rhoN_822 i else rhoN_823 i
def rhoN_205 (i : ℕ) : ℕ := if i < 620 then rhoN_410 i else rhoN_411 i
def rhoN_102 (i : ℕ) : ℕ := if i < 616 then rhoN_204 i else rhoN_205 i
def rhoN_1648 (_ : ℕ) : ℕ := 37
def rhoN_1649 (_ : ℕ) : ℕ := 36
def rhoN_824 (i : ℕ) : ℕ := if i < 625 then rhoN_1648 i else rhoN_1649 i
def rhoN_1650 (_ : ℕ) : ℕ := 38
def rhoN_1651 (_ : ℕ) : ℕ := 37
def rhoN_825 (i : ℕ) : ℕ := if i < 627 then rhoN_1650 i else rhoN_1651 i
def rhoN_412 (i : ℕ) : ℕ := if i < 626 then rhoN_824 i else rhoN_825 i
def rhoN_1652 (_ : ℕ) : ℕ := 44
def rhoN_1653 (_ : ℕ) : ℕ := 35
def rhoN_826 (i : ℕ) : ℕ := if i < 629 then rhoN_1652 i else rhoN_1653 i
def rhoN_1654 (_ : ℕ) : ℕ := 45
def rhoN_1655 (_ : ℕ) : ℕ := 36
def rhoN_827 (i : ℕ) : ℕ := if i < 631 then rhoN_1654 i else rhoN_1655 i
def rhoN_413 (i : ℕ) : ℕ := if i < 630 then rhoN_826 i else rhoN_827 i
def rhoN_206 (i : ℕ) : ℕ := if i < 628 then rhoN_412 i else rhoN_413 i
def rhoN_1656 (_ : ℕ) : ℕ := 56
def rhoN_1657 (_ : ℕ) : ℕ := 55
def rhoN_828 (i : ℕ) : ℕ := if i < 633 then rhoN_1656 i else rhoN_1657 i
def rhoN_1658 (_ : ℕ) : ℕ := 57
def rhoN_1659 (_ : ℕ) : ℕ := 56
def rhoN_829 (i : ℕ) : ℕ := if i < 635 then rhoN_1658 i else rhoN_1659 i
def rhoN_414 (i : ℕ) : ℕ := if i < 634 then rhoN_828 i else rhoN_829 i
def rhoN_1660 (_ : ℕ) : ℕ := 63
def rhoN_1661 (_ : ℕ) : ℕ := 54
def rhoN_830 (i : ℕ) : ℕ := if i < 637 then rhoN_1660 i else rhoN_1661 i
def rhoN_1662 (_ : ℕ) : ℕ := 64
def rhoN_1663 (_ : ℕ) : ℕ := 55
def rhoN_831 (i : ℕ) : ℕ := if i < 639 then rhoN_1662 i else rhoN_1663 i
def rhoN_415 (i : ℕ) : ℕ := if i < 638 then rhoN_830 i else rhoN_831 i
def rhoN_207 (i : ℕ) : ℕ := if i < 636 then rhoN_414 i else rhoN_415 i
def rhoN_103 (i : ℕ) : ℕ := if i < 632 then rhoN_206 i else rhoN_207 i
def rhoN_51 (i : ℕ) : ℕ := if i < 624 then rhoN_102 i else rhoN_103 i
def rhoN_25 (i : ℕ) : ℕ := if i < 608 then rhoN_50 i else rhoN_51 i
def rhoN_12 (i : ℕ) : ℕ := if i < 576 then rhoN_24 i else rhoN_25 i
def rhoN_1664 (_ : ℕ) : ℕ := 41
def rhoN_1665 (_ : ℕ) : ℕ := 50
def rhoN_832 (i : ℕ) : ℕ := if i < 641 then rhoN_1664 i else rhoN_1665 i
def rhoN_1666 (_ : ℕ) : ℕ := 40
def rhoN_1667 (_ : ℕ) : ℕ := 49
def rhoN_833 (i : ℕ) : ℕ := if i < 643 then rhoN_1666 i else rhoN_1667 i
def rhoN_416 (i : ℕ) : ℕ := if i < 642 then rhoN_832 i else rhoN_833 i
def rhoN_1668 (_ : ℕ) : ℕ := 48
def rhoN_1669 (_ : ℕ) : ℕ := 49
def rhoN_834 (i : ℕ) : ℕ := if i < 645 then rhoN_1668 i else rhoN_1669 i
def rhoN_1670 (_ : ℕ) : ℕ := 47
def rhoN_1671 (_ : ℕ) : ℕ := 48
def rhoN_835 (i : ℕ) : ℕ := if i < 647 then rhoN_1670 i else rhoN_1671 i
def rhoN_417 (i : ℕ) : ℕ := if i < 646 then rhoN_834 i else rhoN_835 i
def rhoN_208 (i : ℕ) : ℕ := if i < 644 then rhoN_416 i else rhoN_417 i
def rhoN_1672 (_ : ℕ) : ℕ := 42
def rhoN_1673 (_ : ℕ) : ℕ := 51
def rhoN_836 (i : ℕ) : ℕ := if i < 649 then rhoN_1672 i else rhoN_1673 i
def rhoN_1674 (_ : ℕ) : ℕ := 41
def rhoN_1675 (_ : ℕ) : ℕ := 50
def rhoN_837 (i : ℕ) : ℕ := if i < 651 then rhoN_1674 i else rhoN_1675 i
def rhoN_418 (i : ℕ) : ℕ := if i < 650 then rhoN_836 i else rhoN_837 i
def rhoN_1676 (_ : ℕ) : ℕ := 49
def rhoN_1677 (_ : ℕ) : ℕ := 50
def rhoN_838 (i : ℕ) : ℕ := if i < 653 then rhoN_1676 i else rhoN_1677 i
def rhoN_1678 (_ : ℕ) : ℕ := 48
def rhoN_1679 (_ : ℕ) : ℕ := 49
def rhoN_839 (i : ℕ) : ℕ := if i < 655 then rhoN_1678 i else rhoN_1679 i
def rhoN_419 (i : ℕ) : ℕ := if i < 654 then rhoN_838 i else rhoN_839 i
def rhoN_209 (i : ℕ) : ℕ := if i < 652 then rhoN_418 i else rhoN_419 i
def rhoN_104 (i : ℕ) : ℕ := if i < 648 then rhoN_208 i else rhoN_209 i
def rhoN_1680 (_ : ℕ) : ℕ := 24
def rhoN_1681 (_ : ℕ) : ℕ := 33
def rhoN_840 (i : ℕ) : ℕ := if i < 657 then rhoN_1680 i else rhoN_1681 i
def rhoN_1682 (_ : ℕ) : ℕ := 23
def rhoN_1683 (_ : ℕ) : ℕ := 32
def rhoN_841 (i : ℕ) : ℕ := if i < 659 then rhoN_1682 i else rhoN_1683 i
def rhoN_420 (i : ℕ) : ℕ := if i < 658 then rhoN_840 i else rhoN_841 i
def rhoN_1684 (_ : ℕ) : ℕ := 31
def rhoN_1685 (_ : ℕ) : ℕ := 32
def rhoN_842 (i : ℕ) : ℕ := if i < 661 then rhoN_1684 i else rhoN_1685 i
def rhoN_1686 (_ : ℕ) : ℕ := 30
def rhoN_1687 (_ : ℕ) : ℕ := 31
def rhoN_843 (i : ℕ) : ℕ := if i < 663 then rhoN_1686 i else rhoN_1687 i
def rhoN_421 (i : ℕ) : ℕ := if i < 662 then rhoN_842 i else rhoN_843 i
def rhoN_210 (i : ℕ) : ℕ := if i < 660 then rhoN_420 i else rhoN_421 i
def rhoN_1688 (_ : ℕ) : ℕ := 43
def rhoN_1689 (_ : ℕ) : ℕ := 52
def rhoN_844 (i : ℕ) : ℕ := if i < 665 then rhoN_1688 i else rhoN_1689 i
def rhoN_1690 (_ : ℕ) : ℕ := 42
def rhoN_1691 (_ : ℕ) : ℕ := 51
def rhoN_845 (i : ℕ) : ℕ := if i < 667 then rhoN_1690 i else rhoN_1691 i
def rhoN_422 (i : ℕ) : ℕ := if i < 666 then rhoN_844 i else rhoN_845 i
def rhoN_1692 (_ : ℕ) : ℕ := 50
def rhoN_1693 (_ : ℕ) : ℕ := 51
def rhoN_846 (i : ℕ) : ℕ := if i < 669 then rhoN_1692 i else rhoN_1693 i
def rhoN_1694 (_ : ℕ) : ℕ := 49
def rhoN_1695 (_ : ℕ) : ℕ := 50
def rhoN_847 (i : ℕ) : ℕ := if i < 671 then rhoN_1694 i else rhoN_1695 i
def rhoN_423 (i : ℕ) : ℕ := if i < 670 then rhoN_846 i else rhoN_847 i
def rhoN_211 (i : ℕ) : ℕ := if i < 668 then rhoN_422 i else rhoN_423 i
def rhoN_105 (i : ℕ) : ℕ := if i < 664 then rhoN_210 i else rhoN_211 i
def rhoN_52 (i : ℕ) : ℕ := if i < 656 then rhoN_104 i else rhoN_105 i
def rhoN_1696 (_ : ℕ) : ℕ := 26
def rhoN_1697 (_ : ℕ) : ℕ := 35
def rhoN_848 (i : ℕ) : ℕ := if i < 673 then rhoN_1696 i else rhoN_1697 i
def rhoN_1698 (_ : ℕ) : ℕ := 39
def rhoN_1699 (_ : ℕ) : ℕ := 48
def rhoN_849 (i : ℕ) : ℕ := if i < 675 then rhoN_1698 i else rhoN_1699 i
def rhoN_424 (i : ℕ) : ℕ := if i < 674 then rhoN_848 i else rhoN_849 i
def rhoN_1700 (_ : ℕ) : ℕ := 33
def rhoN_1701 (_ : ℕ) : ℕ := 34
def rhoN_850 (i : ℕ) : ℕ := if i < 677 then rhoN_1700 i else rhoN_1701 i
def rhoN_1702 (_ : ℕ) : ℕ := 46
def rhoN_1703 (_ : ℕ) : ℕ := 47
def rhoN_851 (i : ℕ) : ℕ := if i < 679 then rhoN_1702 i else rhoN_1703 i
def rhoN_425 (i : ℕ) : ℕ := if i < 678 then rhoN_850 i else rhoN_851 i
def rhoN_212 (i : ℕ) : ℕ := if i < 676 then rhoN_424 i else rhoN_425 i
def rhoN_1704 (_ : ℕ) : ℕ := 7
def rhoN_1705 (_ : ℕ) : ℕ := 36
def rhoN_852 (i : ℕ) : ℕ := if i < 681 then rhoN_1704 i else rhoN_1705 i
def rhoN_1706 (_ : ℕ) : ℕ := 40
def rhoN_1707 (_ : ℕ) : ℕ := 49
def rhoN_853 (i : ℕ) : ℕ := if i < 683 then rhoN_1706 i else rhoN_1707 i
def rhoN_426 (i : ℕ) : ℕ := if i < 682 then rhoN_852 i else rhoN_853 i
def rhoN_1708 (_ : ℕ) : ℕ := 34
def rhoN_1709 (_ : ℕ) : ℕ := 35
def rhoN_854 (i : ℕ) : ℕ := if i < 685 then rhoN_1708 i else rhoN_1709 i
def rhoN_1710 (_ : ℕ) : ℕ := 47
def rhoN_1711 (_ : ℕ) : ℕ := 48
def rhoN_855 (i : ℕ) : ℕ := if i < 687 then rhoN_1710 i else rhoN_1711 i
def rhoN_427 (i : ℕ) : ℕ := if i < 686 then rhoN_854 i else rhoN_855 i
def rhoN_213 (i : ℕ) : ℕ := if i < 684 then rhoN_426 i else rhoN_427 i
def rhoN_106 (i : ℕ) : ℕ := if i < 680 then rhoN_212 i else rhoN_213 i
def rhoN_1712 (_ : ℕ) : ℕ := 25
def rhoN_1713 (_ : ℕ) : ℕ := 34
def rhoN_856 (i : ℕ) : ℕ := if i < 689 then rhoN_1712 i else rhoN_1713 i
def rhoN_1714 (_ : ℕ) : ℕ := 38
def rhoN_1715 (_ : ℕ) : ℕ := 47
def rhoN_857 (i : ℕ) : ℕ := if i < 691 then rhoN_1714 i else rhoN_1715 i
def rhoN_428 (i : ℕ) : ℕ := if i < 690 then rhoN_856 i else rhoN_857 i
def rhoN_1716 (_ : ℕ) : ℕ := 32
def rhoN_1717 (_ : ℕ) : ℕ := 33
def rhoN_858 (i : ℕ) : ℕ := if i < 693 then rhoN_1716 i else rhoN_1717 i
def rhoN_1718 (_ : ℕ) : ℕ := 45
def rhoN_1719 (_ : ℕ) : ℕ := 46
def rhoN_859 (i : ℕ) : ℕ := if i < 695 then rhoN_1718 i else rhoN_1719 i
def rhoN_429 (i : ℕ) : ℕ := if i < 694 then rhoN_858 i else rhoN_859 i
def rhoN_214 (i : ℕ) : ℕ := if i < 692 then rhoN_428 i else rhoN_429 i
def rhoN_1720 (_ : ℕ) : ℕ := 44
def rhoN_1721 (_ : ℕ) : ℕ := 53
def rhoN_860 (i : ℕ) : ℕ := if i < 697 then rhoN_1720 i else rhoN_1721 i
def rhoN_1722 (_ : ℕ) : ℕ := 57
def rhoN_1723 (_ : ℕ) : ℕ := 66
def rhoN_861 (i : ℕ) : ℕ := if i < 699 then rhoN_1722 i else rhoN_1723 i
def rhoN_430 (i : ℕ) : ℕ := if i < 698 then rhoN_860 i else rhoN_861 i
def rhoN_1724 (_ : ℕ) : ℕ := 51
def rhoN_1725 (_ : ℕ) : ℕ := 52
def rhoN_862 (i : ℕ) : ℕ := if i < 701 then rhoN_1724 i else rhoN_1725 i
def rhoN_1726 (_ : ℕ) : ℕ := 64
def rhoN_1727 (_ : ℕ) : ℕ := 65
def rhoN_863 (i : ℕ) : ℕ := if i < 703 then rhoN_1726 i else rhoN_1727 i
def rhoN_431 (i : ℕ) : ℕ := if i < 702 then rhoN_862 i else rhoN_863 i
def rhoN_215 (i : ℕ) : ℕ := if i < 700 then rhoN_430 i else rhoN_431 i
def rhoN_107 (i : ℕ) : ℕ := if i < 696 then rhoN_214 i else rhoN_215 i
def rhoN_53 (i : ℕ) : ℕ := if i < 688 then rhoN_106 i else rhoN_107 i
def rhoN_26 (i : ℕ) : ℕ := if i < 672 then rhoN_52 i else rhoN_53 i
def rhoN_1728 (_ : ℕ) : ℕ := 42
def rhoN_1729 (_ : ℕ) : ℕ := 51
def rhoN_864 (i : ℕ) : ℕ := if i < 705 then rhoN_1728 i else rhoN_1729 i
def rhoN_1730 (_ : ℕ) : ℕ := 41
def rhoN_1731 (_ : ℕ) : ℕ := 50
def rhoN_865 (i : ℕ) : ℕ := if i < 707 then rhoN_1730 i else rhoN_1731 i
def rhoN_432 (i : ℕ) : ℕ := if i < 706 then rhoN_864 i else rhoN_865 i
def rhoN_1732 (_ : ℕ) : ℕ := 49
def rhoN_1733 (_ : ℕ) : ℕ := 50
def rhoN_866 (i : ℕ) : ℕ := if i < 709 then rhoN_1732 i else rhoN_1733 i
def rhoN_1734 (_ : ℕ) : ℕ := 48
def rhoN_1735 (_ : ℕ) : ℕ := 49
def rhoN_867 (i : ℕ) : ℕ := if i < 711 then rhoN_1734 i else rhoN_1735 i
def rhoN_433 (i : ℕ) : ℕ := if i < 710 then rhoN_866 i else rhoN_867 i
def rhoN_216 (i : ℕ) : ℕ := if i < 708 then rhoN_432 i else rhoN_433 i
def rhoN_1736 (_ : ℕ) : ℕ := 43
def rhoN_1737 (_ : ℕ) : ℕ := 52
def rhoN_868 (i : ℕ) : ℕ := if i < 713 then rhoN_1736 i else rhoN_1737 i
def rhoN_1738 (_ : ℕ) : ℕ := 42
def rhoN_1739 (_ : ℕ) : ℕ := 51
def rhoN_869 (i : ℕ) : ℕ := if i < 715 then rhoN_1738 i else rhoN_1739 i
def rhoN_434 (i : ℕ) : ℕ := if i < 714 then rhoN_868 i else rhoN_869 i
def rhoN_1740 (_ : ℕ) : ℕ := 50
def rhoN_1741 (_ : ℕ) : ℕ := 51
def rhoN_870 (i : ℕ) : ℕ := if i < 717 then rhoN_1740 i else rhoN_1741 i
def rhoN_1742 (_ : ℕ) : ℕ := 49
def rhoN_1743 (_ : ℕ) : ℕ := 50
def rhoN_871 (i : ℕ) : ℕ := if i < 719 then rhoN_1742 i else rhoN_1743 i
def rhoN_435 (i : ℕ) : ℕ := if i < 718 then rhoN_870 i else rhoN_871 i
def rhoN_217 (i : ℕ) : ℕ := if i < 716 then rhoN_434 i else rhoN_435 i
def rhoN_108 (i : ℕ) : ℕ := if i < 712 then rhoN_216 i else rhoN_217 i
def rhoN_1744 (_ : ℕ) : ℕ := 25
def rhoN_1745 (_ : ℕ) : ℕ := 34
def rhoN_872 (i : ℕ) : ℕ := if i < 721 then rhoN_1744 i else rhoN_1745 i
def rhoN_1746 (_ : ℕ) : ℕ := 24
def rhoN_1747 (_ : ℕ) : ℕ := 33
def rhoN_873 (i : ℕ) : ℕ := if i < 723 then rhoN_1746 i else rhoN_1747 i
def rhoN_436 (i : ℕ) : ℕ := if i < 722 then rhoN_872 i else rhoN_873 i
def rhoN_1748 (_ : ℕ) : ℕ := 32
def rhoN_1749 (_ : ℕ) : ℕ := 33
def rhoN_874 (i : ℕ) : ℕ := if i < 725 then rhoN_1748 i else rhoN_1749 i
def rhoN_1750 (_ : ℕ) : ℕ := 31
def rhoN_1751 (_ : ℕ) : ℕ := 32
def rhoN_875 (i : ℕ) : ℕ := if i < 727 then rhoN_1750 i else rhoN_1751 i
def rhoN_437 (i : ℕ) : ℕ := if i < 726 then rhoN_874 i else rhoN_875 i
def rhoN_218 (i : ℕ) : ℕ := if i < 724 then rhoN_436 i else rhoN_437 i
def rhoN_1752 (_ : ℕ) : ℕ := 44
def rhoN_1753 (_ : ℕ) : ℕ := 53
def rhoN_876 (i : ℕ) : ℕ := if i < 729 then rhoN_1752 i else rhoN_1753 i
def rhoN_1754 (_ : ℕ) : ℕ := 43
def rhoN_1755 (_ : ℕ) : ℕ := 52
def rhoN_877 (i : ℕ) : ℕ := if i < 731 then rhoN_1754 i else rhoN_1755 i
def rhoN_438 (i : ℕ) : ℕ := if i < 730 then rhoN_876 i else rhoN_877 i
def rhoN_1756 (_ : ℕ) : ℕ := 51
def rhoN_1757 (_ : ℕ) : ℕ := 52
def rhoN_878 (i : ℕ) : ℕ := if i < 733 then rhoN_1756 i else rhoN_1757 i
def rhoN_1758 (_ : ℕ) : ℕ := 50
def rhoN_1759 (_ : ℕ) : ℕ := 51
def rhoN_879 (i : ℕ) : ℕ := if i < 735 then rhoN_1758 i else rhoN_1759 i
def rhoN_439 (i : ℕ) : ℕ := if i < 734 then rhoN_878 i else rhoN_879 i
def rhoN_219 (i : ℕ) : ℕ := if i < 732 then rhoN_438 i else rhoN_439 i
def rhoN_109 (i : ℕ) : ℕ := if i < 728 then rhoN_218 i else rhoN_219 i
def rhoN_54 (i : ℕ) : ℕ := if i < 720 then rhoN_108 i else rhoN_109 i
def rhoN_1760 (_ : ℕ) : ℕ := 27
def rhoN_1761 (_ : ℕ) : ℕ := 36
def rhoN_880 (i : ℕ) : ℕ := if i < 737 then rhoN_1760 i else rhoN_1761 i
def rhoN_1762 (_ : ℕ) : ℕ := 40
def rhoN_1763 (_ : ℕ) : ℕ := 49
def rhoN_881 (i : ℕ) : ℕ := if i < 739 then rhoN_1762 i else rhoN_1763 i
def rhoN_440 (i : ℕ) : ℕ := if i < 738 then rhoN_880 i else rhoN_881 i
def rhoN_1764 (_ : ℕ) : ℕ := 34
def rhoN_1765 (_ : ℕ) : ℕ := 35
def rhoN_882 (i : ℕ) : ℕ := if i < 741 then rhoN_1764 i else rhoN_1765 i
def rhoN_1766 (_ : ℕ) : ℕ := 47
def rhoN_1767 (_ : ℕ) : ℕ := 48
def rhoN_883 (i : ℕ) : ℕ := if i < 743 then rhoN_1766 i else rhoN_1767 i
def rhoN_441 (i : ℕ) : ℕ := if i < 742 then rhoN_882 i else rhoN_883 i
def rhoN_220 (i : ℕ) : ℕ := if i < 740 then rhoN_440 i else rhoN_441 i
def rhoN_1768 (_ : ℕ) : ℕ := 8
def rhoN_1769 (_ : ℕ) : ℕ := 37
def rhoN_884 (i : ℕ) : ℕ := if i < 745 then rhoN_1768 i else rhoN_1769 i
def rhoN_1770 (_ : ℕ) : ℕ := 41
def rhoN_1771 (_ : ℕ) : ℕ := 50
def rhoN_885 (i : ℕ) : ℕ := if i < 747 then rhoN_1770 i else rhoN_1771 i
def rhoN_442 (i : ℕ) : ℕ := if i < 746 then rhoN_884 i else rhoN_885 i
def rhoN_1772 (_ : ℕ) : ℕ := 35
def rhoN_1773 (_ : ℕ) : ℕ := 36
def rhoN_886 (i : ℕ) : ℕ := if i < 749 then rhoN_1772 i else rhoN_1773 i
def rhoN_1774 (_ : ℕ) : ℕ := 48
def rhoN_1775 (_ : ℕ) : ℕ := 49
def rhoN_887 (i : ℕ) : ℕ := if i < 751 then rhoN_1774 i else rhoN_1775 i
def rhoN_443 (i : ℕ) : ℕ := if i < 750 then rhoN_886 i else rhoN_887 i
def rhoN_221 (i : ℕ) : ℕ := if i < 748 then rhoN_442 i else rhoN_443 i
def rhoN_110 (i : ℕ) : ℕ := if i < 744 then rhoN_220 i else rhoN_221 i
def rhoN_1776 (_ : ℕ) : ℕ := 26
def rhoN_1777 (_ : ℕ) : ℕ := 35
def rhoN_888 (i : ℕ) : ℕ := if i < 753 then rhoN_1776 i else rhoN_1777 i
def rhoN_1778 (_ : ℕ) : ℕ := 39
def rhoN_1779 (_ : ℕ) : ℕ := 48
def rhoN_889 (i : ℕ) : ℕ := if i < 755 then rhoN_1778 i else rhoN_1779 i
def rhoN_444 (i : ℕ) : ℕ := if i < 754 then rhoN_888 i else rhoN_889 i
def rhoN_1780 (_ : ℕ) : ℕ := 33
def rhoN_1781 (_ : ℕ) : ℕ := 34
def rhoN_890 (i : ℕ) : ℕ := if i < 757 then rhoN_1780 i else rhoN_1781 i
def rhoN_1782 (_ : ℕ) : ℕ := 46
def rhoN_1783 (_ : ℕ) : ℕ := 47
def rhoN_891 (i : ℕ) : ℕ := if i < 759 then rhoN_1782 i else rhoN_1783 i
def rhoN_445 (i : ℕ) : ℕ := if i < 758 then rhoN_890 i else rhoN_891 i
def rhoN_222 (i : ℕ) : ℕ := if i < 756 then rhoN_444 i else rhoN_445 i
def rhoN_1784 (_ : ℕ) : ℕ := 45
def rhoN_1785 (_ : ℕ) : ℕ := 54
def rhoN_892 (i : ℕ) : ℕ := if i < 761 then rhoN_1784 i else rhoN_1785 i
def rhoN_1786 (_ : ℕ) : ℕ := 58
def rhoN_1787 (_ : ℕ) : ℕ := 67
def rhoN_893 (i : ℕ) : ℕ := if i < 763 then rhoN_1786 i else rhoN_1787 i
def rhoN_446 (i : ℕ) : ℕ := if i < 762 then rhoN_892 i else rhoN_893 i
def rhoN_1788 (_ : ℕ) : ℕ := 52
def rhoN_1789 (_ : ℕ) : ℕ := 53
def rhoN_894 (i : ℕ) : ℕ := if i < 765 then rhoN_1788 i else rhoN_1789 i
def rhoN_1790 (_ : ℕ) : ℕ := 65
def rhoN_1791 (_ : ℕ) : ℕ := 66
def rhoN_895 (i : ℕ) : ℕ := if i < 767 then rhoN_1790 i else rhoN_1791 i
def rhoN_447 (i : ℕ) : ℕ := if i < 766 then rhoN_894 i else rhoN_895 i
def rhoN_223 (i : ℕ) : ℕ := if i < 764 then rhoN_446 i else rhoN_447 i
def rhoN_111 (i : ℕ) : ℕ := if i < 760 then rhoN_222 i else rhoN_223 i
def rhoN_55 (i : ℕ) : ℕ := if i < 752 then rhoN_110 i else rhoN_111 i
def rhoN_27 (i : ℕ) : ℕ := if i < 736 then rhoN_54 i else rhoN_55 i
def rhoN_13 (i : ℕ) : ℕ := if i < 704 then rhoN_26 i else rhoN_27 i
def rhoN_6 (i : ℕ) : ℕ := if i < 640 then rhoN_12 i else rhoN_13 i
def rhoN_1792 (_ : ℕ) : ℕ := 51
def rhoN_1793 (_ : ℕ) : ℕ := 50
def rhoN_896 (i : ℕ) : ℕ := if i < 769 then rhoN_1792 i else rhoN_1793 i
def rhoN_1794 (_ : ℕ) : ℕ := 38
def rhoN_1795 (_ : ℕ) : ℕ := 37
def rhoN_897 (i : ℕ) : ℕ := if i < 771 then rhoN_1794 i else rhoN_1795 i
def rhoN_448 (i : ℕ) : ℕ := if i < 770 then rhoN_896 i else rhoN_897 i
def rhoN_1796 (_ : ℕ) : ℕ := 58
def rhoN_1797 (_ : ℕ) : ℕ := 49
def rhoN_898 (i : ℕ) : ℕ := if i < 773 then rhoN_1796 i else rhoN_1797 i
def rhoN_1798 (_ : ℕ) : ℕ := 45
def rhoN_1799 (_ : ℕ) : ℕ := 36
def rhoN_899 (i : ℕ) : ℕ := if i < 775 then rhoN_1798 i else rhoN_1799 i
def rhoN_449 (i : ℕ) : ℕ := if i < 774 then rhoN_898 i else rhoN_899 i
def rhoN_224 (i : ℕ) : ℕ := if i < 772 then rhoN_448 i else rhoN_449 i
def rhoN_1800 (_ : ℕ) : ℕ := 52
def rhoN_1801 (_ : ℕ) : ℕ := 51
def rhoN_900 (i : ℕ) : ℕ := if i < 777 then rhoN_1800 i else rhoN_1801 i
def rhoN_1802 (_ : ℕ) : ℕ := 39
def rhoN_1803 (_ : ℕ) : ℕ := 38
def rhoN_901 (i : ℕ) : ℕ := if i < 779 then rhoN_1802 i else rhoN_1803 i
def rhoN_450 (i : ℕ) : ℕ := if i < 778 then rhoN_900 i else rhoN_901 i
def rhoN_1804 (_ : ℕ) : ℕ := 59
def rhoN_1805 (_ : ℕ) : ℕ := 50
def rhoN_902 (i : ℕ) : ℕ := if i < 781 then rhoN_1804 i else rhoN_1805 i
def rhoN_1806 (_ : ℕ) : ℕ := 46
def rhoN_1807 (_ : ℕ) : ℕ := 37
def rhoN_903 (i : ℕ) : ℕ := if i < 783 then rhoN_1806 i else rhoN_1807 i
def rhoN_451 (i : ℕ) : ℕ := if i < 782 then rhoN_902 i else rhoN_903 i
def rhoN_225 (i : ℕ) : ℕ := if i < 780 then rhoN_450 i else rhoN_451 i
def rhoN_112 (i : ℕ) : ℕ := if i < 776 then rhoN_224 i else rhoN_225 i
def rhoN_1808 (_ : ℕ) : ℕ := 34
def rhoN_1809 (_ : ℕ) : ℕ := 33
def rhoN_904 (i : ℕ) : ℕ := if i < 785 then rhoN_1808 i else rhoN_1809 i
def rhoN_1810 (_ : ℕ) : ℕ := 1
def rhoN_1811 (_ : ℕ) : ℕ := 0
def rhoN_905 (i : ℕ) : ℕ := if i < 787 then rhoN_1810 i else rhoN_1811 i
def rhoN_452 (i : ℕ) : ℕ := if i < 786 then rhoN_904 i else rhoN_905 i
def rhoN_1812 (_ : ℕ) : ℕ := 41
def rhoN_1813 (_ : ℕ) : ℕ := 32
def rhoN_906 (i : ℕ) : ℕ := if i < 789 then rhoN_1812 i else rhoN_1813 i
def rhoN_1814 (_ : ℕ) : ℕ := 28
def rhoN_1815 (_ : ℕ) : ℕ := 19
def rhoN_907 (i : ℕ) : ℕ := if i < 791 then rhoN_1814 i else rhoN_1815 i
def rhoN_453 (i : ℕ) : ℕ := if i < 790 then rhoN_906 i else rhoN_907 i
def rhoN_226 (i : ℕ) : ℕ := if i < 788 then rhoN_452 i else rhoN_453 i
def rhoN_1816 (_ : ℕ) : ℕ := 53
def rhoN_1817 (_ : ℕ) : ℕ := 52
def rhoN_908 (i : ℕ) : ℕ := if i < 793 then rhoN_1816 i else rhoN_1817 i
def rhoN_1818 (_ : ℕ) : ℕ := 40
def rhoN_1819 (_ : ℕ) : ℕ := 39
def rhoN_909 (i : ℕ) : ℕ := if i < 795 then rhoN_1818 i else rhoN_1819 i
def rhoN_454 (i : ℕ) : ℕ := if i < 794 then rhoN_908 i else rhoN_909 i
def rhoN_1820 (_ : ℕ) : ℕ := 60
def rhoN_1821 (_ : ℕ) : ℕ := 51
def rhoN_910 (i : ℕ) : ℕ := if i < 797 then rhoN_1820 i else rhoN_1821 i
def rhoN_1822 (_ : ℕ) : ℕ := 47
def rhoN_1823 (_ : ℕ) : ℕ := 38
def rhoN_911 (i : ℕ) : ℕ := if i < 799 then rhoN_1822 i else rhoN_1823 i
def rhoN_455 (i : ℕ) : ℕ := if i < 798 then rhoN_910 i else rhoN_911 i
def rhoN_227 (i : ℕ) : ℕ := if i < 796 then rhoN_454 i else rhoN_455 i
def rhoN_113 (i : ℕ) : ℕ := if i < 792 then rhoN_226 i else rhoN_227 i
def rhoN_56 (i : ℕ) : ℕ := if i < 784 then rhoN_112 i else rhoN_113 i
def rhoN_1824 (_ : ℕ) : ℕ := 36
def rhoN_1825 (_ : ℕ) : ℕ := 35
def rhoN_912 (i : ℕ) : ℕ := if i < 801 then rhoN_1824 i else rhoN_1825 i
def rhoN_1826 (_ : ℕ) : ℕ := 37
def rhoN_1827 (_ : ℕ) : ℕ := 36
def rhoN_913 (i : ℕ) : ℕ := if i < 803 then rhoN_1826 i else rhoN_1827 i
def rhoN_456 (i : ℕ) : ℕ := if i < 802 then rhoN_912 i else rhoN_913 i
def rhoN_1828 (_ : ℕ) : ℕ := 43
def rhoN_1829 (_ : ℕ) : ℕ := 34
def rhoN_914 (i : ℕ) : ℕ := if i < 805 then rhoN_1828 i else rhoN_1829 i
def rhoN_1830 (_ : ℕ) : ℕ := 44
def rhoN_1831 (_ : ℕ) : ℕ := 35
def rhoN_915 (i : ℕ) : ℕ := if i < 807 then rhoN_1830 i else rhoN_1831 i
def rhoN_457 (i : ℕ) : ℕ := if i < 806 then rhoN_914 i else rhoN_915 i
def rhoN_228 (i : ℕ) : ℕ := if i < 804 then rhoN_456 i else rhoN_457 i
def rhoN_1832 (_ : ℕ) : ℕ := 37
def rhoN_1833 (_ : ℕ) : ℕ := 36
def rhoN_916 (i : ℕ) : ℕ := if i < 809 then rhoN_1832 i else rhoN_1833 i
def rhoN_1834 (_ : ℕ) : ℕ := 38
def rhoN_1835 (_ : ℕ) : ℕ := 37
def rhoN_917 (i : ℕ) : ℕ := if i < 811 then rhoN_1834 i else rhoN_1835 i
def rhoN_458 (i : ℕ) : ℕ := if i < 810 then rhoN_916 i else rhoN_917 i
def rhoN_1836 (_ : ℕ) : ℕ := 44
def rhoN_1837 (_ : ℕ) : ℕ := 35
def rhoN_918 (i : ℕ) : ℕ := if i < 813 then rhoN_1836 i else rhoN_1837 i
def rhoN_1838 (_ : ℕ) : ℕ := 45
def rhoN_1839 (_ : ℕ) : ℕ := 36
def rhoN_919 (i : ℕ) : ℕ := if i < 815 then rhoN_1838 i else rhoN_1839 i
def rhoN_459 (i : ℕ) : ℕ := if i < 814 then rhoN_918 i else rhoN_919 i
def rhoN_229 (i : ℕ) : ℕ := if i < 812 then rhoN_458 i else rhoN_459 i
def rhoN_114 (i : ℕ) : ℕ := if i < 808 then rhoN_228 i else rhoN_229 i
def rhoN_1840 (_ : ℕ) : ℕ := 35
def rhoN_1841 (_ : ℕ) : ℕ := 34
def rhoN_920 (i : ℕ) : ℕ := if i < 817 then rhoN_1840 i else rhoN_1841 i
def rhoN_1842 (_ : ℕ) : ℕ := 36
def rhoN_1843 (_ : ℕ) : ℕ := 35
def rhoN_921 (i : ℕ) : ℕ := if i < 819 then rhoN_1842 i else rhoN_1843 i
def rhoN_460 (i : ℕ) : ℕ := if i < 818 then rhoN_920 i else rhoN_921 i
def rhoN_1844 (_ : ℕ) : ℕ := 42
def rhoN_1845 (_ : ℕ) : ℕ := 33
def rhoN_922 (i : ℕ) : ℕ := if i < 821 then rhoN_1844 i else rhoN_1845 i
def rhoN_1846 (_ : ℕ) : ℕ := 43
def rhoN_1847 (_ : ℕ) : ℕ := 34
def rhoN_923 (i : ℕ) : ℕ := if i < 823 then rhoN_1846 i else rhoN_1847 i
def rhoN_461 (i : ℕ) : ℕ := if i < 822 then rhoN_922 i else rhoN_923 i
def rhoN_230 (i : ℕ) : ℕ := if i < 820 then rhoN_460 i else rhoN_461 i
def rhoN_1848 (_ : ℕ) : ℕ := 54
def rhoN_1849 (_ : ℕ) : ℕ := 53
def rhoN_924 (i : ℕ) : ℕ := if i < 825 then rhoN_1848 i else rhoN_1849 i
def rhoN_1850 (_ : ℕ) : ℕ := 55
def rhoN_1851 (_ : ℕ) : ℕ := 54
def rhoN_925 (i : ℕ) : ℕ := if i < 827 then rhoN_1850 i else rhoN_1851 i
def rhoN_462 (i : ℕ) : ℕ := if i < 826 then rhoN_924 i else rhoN_925 i
def rhoN_1852 (_ : ℕ) : ℕ := 61
def rhoN_1853 (_ : ℕ) : ℕ := 52
def rhoN_926 (i : ℕ) : ℕ := if i < 829 then rhoN_1852 i else rhoN_1853 i
def rhoN_1854 (_ : ℕ) : ℕ := 62
def rhoN_1855 (_ : ℕ) : ℕ := 53
def rhoN_927 (i : ℕ) : ℕ := if i < 831 then rhoN_1854 i else rhoN_1855 i
def rhoN_463 (i : ℕ) : ℕ := if i < 830 then rhoN_926 i else rhoN_927 i
def rhoN_231 (i : ℕ) : ℕ := if i < 828 then rhoN_462 i else rhoN_463 i
def rhoN_115 (i : ℕ) : ℕ := if i < 824 then rhoN_230 i else rhoN_231 i
def rhoN_57 (i : ℕ) : ℕ := if i < 816 then rhoN_114 i else rhoN_115 i
def rhoN_28 (i : ℕ) : ℕ := if i < 800 then rhoN_56 i else rhoN_57 i
def rhoN_1856 (_ : ℕ) : ℕ := 54
def rhoN_1857 (_ : ℕ) : ℕ := 53
def rhoN_928 (i : ℕ) : ℕ := if i < 833 then rhoN_1856 i else rhoN_1857 i
def rhoN_1858 (_ : ℕ) : ℕ := 41
def rhoN_1859 (_ : ℕ) : ℕ := 40
def rhoN_929 (i : ℕ) : ℕ := if i < 835 then rhoN_1858 i else rhoN_1859 i
def rhoN_464 (i : ℕ) : ℕ := if i < 834 then rhoN_928 i else rhoN_929 i
def rhoN_1860 (_ : ℕ) : ℕ := 61
def rhoN_1861 (_ : ℕ) : ℕ := 52
def rhoN_930 (i : ℕ) : ℕ := if i < 837 then rhoN_1860 i else rhoN_1861 i
def rhoN_1862 (_ : ℕ) : ℕ := 48
def rhoN_1863 (_ : ℕ) : ℕ := 39
def rhoN_931 (i : ℕ) : ℕ := if i < 839 then rhoN_1862 i else rhoN_1863 i
def rhoN_465 (i : ℕ) : ℕ := if i < 838 then rhoN_930 i else rhoN_931 i
def rhoN_232 (i : ℕ) : ℕ := if i < 836 then rhoN_464 i else rhoN_465 i
def rhoN_1864 (_ : ℕ) : ℕ := 55
def rhoN_1865 (_ : ℕ) : ℕ := 54
def rhoN_932 (i : ℕ) : ℕ := if i < 841 then rhoN_1864 i else rhoN_1865 i
def rhoN_1866 (_ : ℕ) : ℕ := 42
def rhoN_1867 (_ : ℕ) : ℕ := 41
def rhoN_933 (i : ℕ) : ℕ := if i < 843 then rhoN_1866 i else rhoN_1867 i
def rhoN_466 (i : ℕ) : ℕ := if i < 842 then rhoN_932 i else rhoN_933 i
def rhoN_1868 (_ : ℕ) : ℕ := 62
def rhoN_1869 (_ : ℕ) : ℕ := 53
def rhoN_934 (i : ℕ) : ℕ := if i < 845 then rhoN_1868 i else rhoN_1869 i
def rhoN_1870 (_ : ℕ) : ℕ := 49
def rhoN_1871 (_ : ℕ) : ℕ := 40
def rhoN_935 (i : ℕ) : ℕ := if i < 847 then rhoN_1870 i else rhoN_1871 i
def rhoN_467 (i : ℕ) : ℕ := if i < 846 then rhoN_934 i else rhoN_935 i
def rhoN_233 (i : ℕ) : ℕ := if i < 844 then rhoN_466 i else rhoN_467 i
def rhoN_116 (i : ℕ) : ℕ := if i < 840 then rhoN_232 i else rhoN_233 i
def rhoN_1872 (_ : ℕ) : ℕ := 37
def rhoN_1873 (_ : ℕ) : ℕ := 36
def rhoN_936 (i : ℕ) : ℕ := if i < 849 then rhoN_1872 i else rhoN_1873 i
def rhoN_1874 (_ : ℕ) : ℕ := 24
def rhoN_1875 (_ : ℕ) : ℕ := 23
def rhoN_937 (i : ℕ) : ℕ := if i < 851 then rhoN_1874 i else rhoN_1875 i
def rhoN_468 (i : ℕ) : ℕ := if i < 850 then rhoN_936 i else rhoN_937 i
def rhoN_1876 (_ : ℕ) : ℕ := 44
def rhoN_1877 (_ : ℕ) : ℕ := 35
def rhoN_938 (i : ℕ) : ℕ := if i < 853 then rhoN_1876 i else rhoN_1877 i
def rhoN_1878 (_ : ℕ) : ℕ := 31
def rhoN_1879 (_ : ℕ) : ℕ := 22
def rhoN_939 (i : ℕ) : ℕ := if i < 855 then rhoN_1878 i else rhoN_1879 i
def rhoN_469 (i : ℕ) : ℕ := if i < 854 then rhoN_938 i else rhoN_939 i
def rhoN_234 (i : ℕ) : ℕ := if i < 852 then rhoN_468 i else rhoN_469 i
def rhoN_1880 (_ : ℕ) : ℕ := 56
def rhoN_1881 (_ : ℕ) : ℕ := 55
def rhoN_940 (i : ℕ) : ℕ := if i < 857 then rhoN_1880 i else rhoN_1881 i
def rhoN_1882 (_ : ℕ) : ℕ := 43
def rhoN_1883 (_ : ℕ) : ℕ := 42
def rhoN_941 (i : ℕ) : ℕ := if i < 859 then rhoN_1882 i else rhoN_1883 i
def rhoN_470 (i : ℕ) : ℕ := if i < 858 then rhoN_940 i else rhoN_941 i
def rhoN_1884 (_ : ℕ) : ℕ := 63
def rhoN_1885 (_ : ℕ) : ℕ := 54
def rhoN_942 (i : ℕ) : ℕ := if i < 861 then rhoN_1884 i else rhoN_1885 i
def rhoN_1886 (_ : ℕ) : ℕ := 50
def rhoN_1887 (_ : ℕ) : ℕ := 41
def rhoN_943 (i : ℕ) : ℕ := if i < 863 then rhoN_1886 i else rhoN_1887 i
def rhoN_471 (i : ℕ) : ℕ := if i < 862 then rhoN_942 i else rhoN_943 i
def rhoN_235 (i : ℕ) : ℕ := if i < 860 then rhoN_470 i else rhoN_471 i
def rhoN_117 (i : ℕ) : ℕ := if i < 856 then rhoN_234 i else rhoN_235 i
def rhoN_58 (i : ℕ) : ℕ := if i < 848 then rhoN_116 i else rhoN_117 i
def rhoN_1888 (_ : ℕ) : ℕ := 39
def rhoN_1889 (_ : ℕ) : ℕ := 38
def rhoN_944 (i : ℕ) : ℕ := if i < 865 then rhoN_1888 i else rhoN_1889 i
def rhoN_1890 (_ : ℕ) : ℕ := 40
def rhoN_1891 (_ : ℕ) : ℕ := 39
def rhoN_945 (i : ℕ) : ℕ := if i < 867 then rhoN_1890 i else rhoN_1891 i
def rhoN_472 (i : ℕ) : ℕ := if i < 866 then rhoN_944 i else rhoN_945 i
def rhoN_1892 (_ : ℕ) : ℕ := 46
def rhoN_1893 (_ : ℕ) : ℕ := 37
def rhoN_946 (i : ℕ) : ℕ := if i < 869 then rhoN_1892 i else rhoN_1893 i
def rhoN_1894 (_ : ℕ) : ℕ := 47
def rhoN_1895 (_ : ℕ) : ℕ := 38
def rhoN_947 (i : ℕ) : ℕ := if i < 871 then rhoN_1894 i else rhoN_1895 i
def rhoN_473 (i : ℕ) : ℕ := if i < 870 then rhoN_946 i else rhoN_947 i
def rhoN_236 (i : ℕ) : ℕ := if i < 868 then rhoN_472 i else rhoN_473 i
def rhoN_1896 (_ : ℕ) : ℕ := 40
def rhoN_1897 (_ : ℕ) : ℕ := 39
def rhoN_948 (i : ℕ) : ℕ := if i < 873 then rhoN_1896 i else rhoN_1897 i
def rhoN_1898 (_ : ℕ) : ℕ := 41
def rhoN_1899 (_ : ℕ) : ℕ := 40
def rhoN_949 (i : ℕ) : ℕ := if i < 875 then rhoN_1898 i else rhoN_1899 i
def rhoN_474 (i : ℕ) : ℕ := if i < 874 then rhoN_948 i else rhoN_949 i
def rhoN_1900 (_ : ℕ) : ℕ := 47
def rhoN_1901 (_ : ℕ) : ℕ := 38
def rhoN_950 (i : ℕ) : ℕ := if i < 877 then rhoN_1900 i else rhoN_1901 i
def rhoN_1902 (_ : ℕ) : ℕ := 48
def rhoN_1903 (_ : ℕ) : ℕ := 39
def rhoN_951 (i : ℕ) : ℕ := if i < 879 then rhoN_1902 i else rhoN_1903 i
def rhoN_475 (i : ℕ) : ℕ := if i < 878 then rhoN_950 i else rhoN_951 i
def rhoN_237 (i : ℕ) : ℕ := if i < 876 then rhoN_474 i else rhoN_475 i
def rhoN_118 (i : ℕ) : ℕ := if i < 872 then rhoN_236 i else rhoN_237 i
def rhoN_1904 (_ : ℕ) : ℕ := 38
def rhoN_1905 (_ : ℕ) : ℕ := 37
def rhoN_952 (i : ℕ) : ℕ := if i < 881 then rhoN_1904 i else rhoN_1905 i
def rhoN_1906 (_ : ℕ) : ℕ := 39
def rhoN_1907 (_ : ℕ) : ℕ := 38
def rhoN_953 (i : ℕ) : ℕ := if i < 883 then rhoN_1906 i else rhoN_1907 i
def rhoN_476 (i : ℕ) : ℕ := if i < 882 then rhoN_952 i else rhoN_953 i
def rhoN_1908 (_ : ℕ) : ℕ := 45
def rhoN_1909 (_ : ℕ) : ℕ := 36
def rhoN_954 (i : ℕ) : ℕ := if i < 885 then rhoN_1908 i else rhoN_1909 i
def rhoN_1910 (_ : ℕ) : ℕ := 46
def rhoN_1911 (_ : ℕ) : ℕ := 37
def rhoN_955 (i : ℕ) : ℕ := if i < 887 then rhoN_1910 i else rhoN_1911 i
def rhoN_477 (i : ℕ) : ℕ := if i < 886 then rhoN_954 i else rhoN_955 i
def rhoN_238 (i : ℕ) : ℕ := if i < 884 then rhoN_476 i else rhoN_477 i
def rhoN_1912 (_ : ℕ) : ℕ := 57
def rhoN_1913 (_ : ℕ) : ℕ := 56
def rhoN_956 (i : ℕ) : ℕ := if i < 889 then rhoN_1912 i else rhoN_1913 i
def rhoN_1914 (_ : ℕ) : ℕ := 58
def rhoN_1915 (_ : ℕ) : ℕ := 57
def rhoN_957 (i : ℕ) : ℕ := if i < 891 then rhoN_1914 i else rhoN_1915 i
def rhoN_478 (i : ℕ) : ℕ := if i < 890 then rhoN_956 i else rhoN_957 i
def rhoN_1916 (_ : ℕ) : ℕ := 64
def rhoN_1917 (_ : ℕ) : ℕ := 55
def rhoN_958 (i : ℕ) : ℕ := if i < 893 then rhoN_1916 i else rhoN_1917 i
def rhoN_1918 (_ : ℕ) : ℕ := 65
def rhoN_1919 (_ : ℕ) : ℕ := 56
def rhoN_959 (i : ℕ) : ℕ := if i < 895 then rhoN_1918 i else rhoN_1919 i
def rhoN_479 (i : ℕ) : ℕ := if i < 894 then rhoN_958 i else rhoN_959 i
def rhoN_239 (i : ℕ) : ℕ := if i < 892 then rhoN_478 i else rhoN_479 i
def rhoN_119 (i : ℕ) : ℕ := if i < 888 then rhoN_238 i else rhoN_239 i
def rhoN_59 (i : ℕ) : ℕ := if i < 880 then rhoN_118 i else rhoN_119 i
def rhoN_29 (i : ℕ) : ℕ := if i < 864 then rhoN_58 i else rhoN_59 i
def rhoN_14 (i : ℕ) : ℕ := if i < 832 then rhoN_28 i else rhoN_29 i
def rhoN_1920 (_ : ℕ) : ℕ := 40
def rhoN_1921 (_ : ℕ) : ℕ := 49
def rhoN_960 (i : ℕ) : ℕ := if i < 897 then rhoN_1920 i else rhoN_1921 i
def rhoN_1922 (_ : ℕ) : ℕ := 39
def rhoN_1923 (_ : ℕ) : ℕ := 48
def rhoN_961 (i : ℕ) : ℕ := if i < 899 then rhoN_1922 i else rhoN_1923 i
def rhoN_480 (i : ℕ) : ℕ := if i < 898 then rhoN_960 i else rhoN_961 i
def rhoN_1924 (_ : ℕ) : ℕ := 47
def rhoN_1925 (_ : ℕ) : ℕ := 48
def rhoN_962 (i : ℕ) : ℕ := if i < 901 then rhoN_1924 i else rhoN_1925 i
def rhoN_1926 (_ : ℕ) : ℕ := 46
def rhoN_1927 (_ : ℕ) : ℕ := 47
def rhoN_963 (i : ℕ) : ℕ := if i < 903 then rhoN_1926 i else rhoN_1927 i
def rhoN_481 (i : ℕ) : ℕ := if i < 902 then rhoN_962 i else rhoN_963 i
def rhoN_240 (i : ℕ) : ℕ := if i < 900 then rhoN_480 i else rhoN_481 i
def rhoN_1928 (_ : ℕ) : ℕ := 41
def rhoN_1929 (_ : ℕ) : ℕ := 50
def rhoN_964 (i : ℕ) : ℕ := if i < 905 then rhoN_1928 i else rhoN_1929 i
def rhoN_1930 (_ : ℕ) : ℕ := 40
def rhoN_1931 (_ : ℕ) : ℕ := 49
def rhoN_965 (i : ℕ) : ℕ := if i < 907 then rhoN_1930 i else rhoN_1931 i
def rhoN_482 (i : ℕ) : ℕ := if i < 906 then rhoN_964 i else rhoN_965 i
def rhoN_1932 (_ : ℕ) : ℕ := 48
def rhoN_1933 (_ : ℕ) : ℕ := 49
def rhoN_966 (i : ℕ) : ℕ := if i < 909 then rhoN_1932 i else rhoN_1933 i
def rhoN_1934 (_ : ℕ) : ℕ := 47
def rhoN_1935 (_ : ℕ) : ℕ := 48
def rhoN_967 (i : ℕ) : ℕ := if i < 911 then rhoN_1934 i else rhoN_1935 i
def rhoN_483 (i : ℕ) : ℕ := if i < 910 then rhoN_966 i else rhoN_967 i
def rhoN_241 (i : ℕ) : ℕ := if i < 908 then rhoN_482 i else rhoN_483 i
def rhoN_120 (i : ℕ) : ℕ := if i < 904 then rhoN_240 i else rhoN_241 i
def rhoN_1936 (_ : ℕ) : ℕ := 3
def rhoN_1937 (_ : ℕ) : ℕ := 32
def rhoN_968 (i : ℕ) : ℕ := if i < 913 then rhoN_1936 i else rhoN_1937 i
def rhoN_1938 (_ : ℕ) : ℕ := 2
def rhoN_1939 (_ : ℕ) : ℕ := 31
def rhoN_969 (i : ℕ) : ℕ := if i < 915 then rhoN_1938 i else rhoN_1939 i
def rhoN_484 (i : ℕ) : ℕ := if i < 914 then rhoN_968 i else rhoN_969 i
def rhoN_1940 (_ : ℕ) : ℕ := 30
def rhoN_1941 (_ : ℕ) : ℕ := 31
def rhoN_970 (i : ℕ) : ℕ := if i < 917 then rhoN_1940 i else rhoN_1941 i
def rhoN_1942 (_ : ℕ) : ℕ := 29
def rhoN_1943 (_ : ℕ) : ℕ := 30
def rhoN_971 (i : ℕ) : ℕ := if i < 919 then rhoN_1942 i else rhoN_1943 i
def rhoN_485 (i : ℕ) : ℕ := if i < 918 then rhoN_970 i else rhoN_971 i
def rhoN_242 (i : ℕ) : ℕ := if i < 916 then rhoN_484 i else rhoN_485 i
def rhoN_1944 (_ : ℕ) : ℕ := 42
def rhoN_1945 (_ : ℕ) : ℕ := 51
def rhoN_972 (i : ℕ) : ℕ := if i < 921 then rhoN_1944 i else rhoN_1945 i
def rhoN_1946 (_ : ℕ) : ℕ := 41
def rhoN_1947 (_ : ℕ) : ℕ := 50
def rhoN_973 (i : ℕ) : ℕ := if i < 923 then rhoN_1946 i else rhoN_1947 i
def rhoN_486 (i : ℕ) : ℕ := if i < 922 then rhoN_972 i else rhoN_973 i
def rhoN_1948 (_ : ℕ) : ℕ := 49
def rhoN_1949 (_ : ℕ) : ℕ := 50
def rhoN_974 (i : ℕ) : ℕ := if i < 925 then rhoN_1948 i else rhoN_1949 i
def rhoN_1950 (_ : ℕ) : ℕ := 48
def rhoN_1951 (_ : ℕ) : ℕ := 49
def rhoN_975 (i : ℕ) : ℕ := if i < 927 then rhoN_1950 i else rhoN_1951 i
def rhoN_487 (i : ℕ) : ℕ := if i < 926 then rhoN_974 i else rhoN_975 i
def rhoN_243 (i : ℕ) : ℕ := if i < 924 then rhoN_486 i else rhoN_487 i
def rhoN_121 (i : ℕ) : ℕ := if i < 920 then rhoN_242 i else rhoN_243 i
def rhoN_60 (i : ℕ) : ℕ := if i < 912 then rhoN_120 i else rhoN_121 i
def rhoN_1952 (_ : ℕ) : ℕ := 5
def rhoN_1953 (_ : ℕ) : ℕ := 34
def rhoN_976 (i : ℕ) : ℕ := if i < 929 then rhoN_1952 i else rhoN_1953 i
def rhoN_1954 (_ : ℕ) : ℕ := 38
def rhoN_1955 (_ : ℕ) : ℕ := 47
def rhoN_977 (i : ℕ) : ℕ := if i < 931 then rhoN_1954 i else rhoN_1955 i
def rhoN_488 (i : ℕ) : ℕ := if i < 930 then rhoN_976 i else rhoN_977 i
def rhoN_1956 (_ : ℕ) : ℕ := 32
def rhoN_1957 (_ : ℕ) : ℕ := 33
def rhoN_978 (i : ℕ) : ℕ := if i < 933 then rhoN_1956 i else rhoN_1957 i
def rhoN_1958 (_ : ℕ) : ℕ := 45
def rhoN_1959 (_ : ℕ) : ℕ := 46
def rhoN_979 (i : ℕ) : ℕ := if i < 935 then rhoN_1958 i else rhoN_1959 i
def rhoN_489 (i : ℕ) : ℕ := if i < 934 then rhoN_978 i else rhoN_979 i
def rhoN_244 (i : ℕ) : ℕ := if i < 932 then rhoN_488 i else rhoN_489 i
def rhoN_1960 (_ : ℕ) : ℕ := 6
def rhoN_1961 (_ : ℕ) : ℕ := 35
def rhoN_980 (i : ℕ) : ℕ := if i < 937 then rhoN_1960 i else rhoN_1961 i
def rhoN_1962 (_ : ℕ) : ℕ := 39
def rhoN_1963 (_ : ℕ) : ℕ := 48
def rhoN_981 (i : ℕ) : ℕ := if i < 939 then rhoN_1962 i else rhoN_1963 i
def rhoN_490 (i : ℕ) : ℕ := if i < 938 then rhoN_980 i else rhoN_981 i
def rhoN_1964 (_ : ℕ) : ℕ := 33
def rhoN_1965 (_ : ℕ) : ℕ := 34
def rhoN_982 (i : ℕ) : ℕ := if i < 941 then rhoN_1964 i else rhoN_1965 i
def rhoN_1966 (_ : ℕ) : ℕ := 46
def rhoN_1967 (_ : ℕ) : ℕ := 47
def rhoN_983 (i : ℕ) : ℕ := if i < 943 then rhoN_1966 i else rhoN_1967 i
def rhoN_491 (i : ℕ) : ℕ := if i < 942 then rhoN_982 i else rhoN_983 i
def rhoN_245 (i : ℕ) : ℕ := if i < 940 then rhoN_490 i else rhoN_491 i
def rhoN_122 (i : ℕ) : ℕ := if i < 936 then rhoN_244 i else rhoN_245 i
def rhoN_1968 (_ : ℕ) : ℕ := 4
def rhoN_1969 (_ : ℕ) : ℕ := 33
def rhoN_984 (i : ℕ) : ℕ := if i < 945 then rhoN_1968 i else rhoN_1969 i
def rhoN_1970 (_ : ℕ) : ℕ := 37
def rhoN_1971 (_ : ℕ) : ℕ := 46
def rhoN_985 (i : ℕ) : ℕ := if i < 947 then rhoN_1970 i else rhoN_1971 i
def rhoN_492 (i : ℕ) : ℕ := if i < 946 then rhoN_984 i else rhoN_985 i
def rhoN_1972 (_ : ℕ) : ℕ := 31
def rhoN_1973 (_ : ℕ) : ℕ := 32
def rhoN_986 (i : ℕ) : ℕ := if i < 949 then rhoN_1972 i else rhoN_1973 i
def rhoN_1974 (_ : ℕ) : ℕ := 44
def rhoN_1975 (_ : ℕ) : ℕ := 45
def rhoN_987 (i : ℕ) : ℕ := if i < 951 then rhoN_1974 i else rhoN_1975 i
def rhoN_493 (i : ℕ) : ℕ := if i < 950 then rhoN_986 i else rhoN_987 i
def rhoN_246 (i : ℕ) : ℕ := if i < 948 then rhoN_492 i else rhoN_493 i
def rhoN_1976 (_ : ℕ) : ℕ := 43
def rhoN_1977 (_ : ℕ) : ℕ := 52
def rhoN_988 (i : ℕ) : ℕ := if i < 953 then rhoN_1976 i else rhoN_1977 i
def rhoN_1978 (_ : ℕ) : ℕ := 56
def rhoN_1979 (_ : ℕ) : ℕ := 65
def rhoN_989 (i : ℕ) : ℕ := if i < 955 then rhoN_1978 i else rhoN_1979 i
def rhoN_494 (i : ℕ) : ℕ := if i < 954 then rhoN_988 i else rhoN_989 i
def rhoN_1980 (_ : ℕ) : ℕ := 50
def rhoN_1981 (_ : ℕ) : ℕ := 51
def rhoN_990 (i : ℕ) : ℕ := if i < 957 then rhoN_1980 i else rhoN_1981 i
def rhoN_1982 (_ : ℕ) : ℕ := 63
def rhoN_1983 (_ : ℕ) : ℕ := 64
def rhoN_991 (i : ℕ) : ℕ := if i < 959 then rhoN_1982 i else rhoN_1983 i
def rhoN_495 (i : ℕ) : ℕ := if i < 958 then rhoN_990 i else rhoN_991 i
def rhoN_247 (i : ℕ) : ℕ := if i < 956 then rhoN_494 i else rhoN_495 i
def rhoN_123 (i : ℕ) : ℕ := if i < 952 then rhoN_246 i else rhoN_247 i
def rhoN_61 (i : ℕ) : ℕ := if i < 944 then rhoN_122 i else rhoN_123 i
def rhoN_30 (i : ℕ) : ℕ := if i < 928 then rhoN_60 i else rhoN_61 i
def rhoN_1984 (_ : ℕ) : ℕ := 43
def rhoN_1985 (_ : ℕ) : ℕ := 52
def rhoN_992 (i : ℕ) : ℕ := if i < 961 then rhoN_1984 i else rhoN_1985 i
def rhoN_1986 (_ : ℕ) : ℕ := 42
def rhoN_1987 (_ : ℕ) : ℕ := 51
def rhoN_993 (i : ℕ) : ℕ := if i < 963 then rhoN_1986 i else rhoN_1987 i
def rhoN_496 (i : ℕ) : ℕ := if i < 962 then rhoN_992 i else rhoN_993 i
def rhoN_1988 (_ : ℕ) : ℕ := 50
def rhoN_1989 (_ : ℕ) : ℕ := 51
def rhoN_994 (i : ℕ) : ℕ := if i < 965 then rhoN_1988 i else rhoN_1989 i
def rhoN_1990 (_ : ℕ) : ℕ := 49
def rhoN_1991 (_ : ℕ) : ℕ := 50
def rhoN_995 (i : ℕ) : ℕ := if i < 967 then rhoN_1990 i else rhoN_1991 i
def rhoN_497 (i : ℕ) : ℕ := if i < 966 then rhoN_994 i else rhoN_995 i
def rhoN_248 (i : ℕ) : ℕ := if i < 964 then rhoN_496 i else rhoN_497 i
def rhoN_1992 (_ : ℕ) : ℕ := 44
def rhoN_1993 (_ : ℕ) : ℕ := 53
def rhoN_996 (i : ℕ) : ℕ := if i < 969 then rhoN_1992 i else rhoN_1993 i
def rhoN_1994 (_ : ℕ) : ℕ := 43
def rhoN_1995 (_ : ℕ) : ℕ := 52
def rhoN_997 (i : ℕ) : ℕ := if i < 971 then rhoN_1994 i else rhoN_1995 i
def rhoN_498 (i : ℕ) : ℕ := if i < 970 then rhoN_996 i else rhoN_997 i
def rhoN_1996 (_ : ℕ) : ℕ := 51
def rhoN_1997 (_ : ℕ) : ℕ := 52
def rhoN_998 (i : ℕ) : ℕ := if i < 973 then rhoN_1996 i else rhoN_1997 i
def rhoN_1998 (_ : ℕ) : ℕ := 50
def rhoN_1999 (_ : ℕ) : ℕ := 51
def rhoN_999 (i : ℕ) : ℕ := if i < 975 then rhoN_1998 i else rhoN_1999 i
def rhoN_499 (i : ℕ) : ℕ := if i < 974 then rhoN_998 i else rhoN_999 i
def rhoN_249 (i : ℕ) : ℕ := if i < 972 then rhoN_498 i else rhoN_499 i
def rhoN_124 (i : ℕ) : ℕ := if i < 968 then rhoN_248 i else rhoN_249 i
def rhoN_2000 (_ : ℕ) : ℕ := 26
def rhoN_2001 (_ : ℕ) : ℕ := 35
def rhoN_1000 (i : ℕ) : ℕ := if i < 977 then rhoN_2000 i else rhoN_2001 i
def rhoN_2002 (_ : ℕ) : ℕ := 25
def rhoN_2003 (_ : ℕ) : ℕ := 34
def rhoN_1001 (i : ℕ) : ℕ := if i < 979 then rhoN_2002 i else rhoN_2003 i
def rhoN_500 (i : ℕ) : ℕ := if i < 978 then rhoN_1000 i else rhoN_1001 i
def rhoN_2004 (_ : ℕ) : ℕ := 33
def rhoN_2005 (_ : ℕ) : ℕ := 34
def rhoN_1002 (i : ℕ) : ℕ := if i < 981 then rhoN_2004 i else rhoN_2005 i
def rhoN_2006 (_ : ℕ) : ℕ := 32
def rhoN_2007 (_ : ℕ) : ℕ := 33
def rhoN_1003 (i : ℕ) : ℕ := if i < 983 then rhoN_2006 i else rhoN_2007 i
def rhoN_501 (i : ℕ) : ℕ := if i < 982 then rhoN_1002 i else rhoN_1003 i
def rhoN_250 (i : ℕ) : ℕ := if i < 980 then rhoN_500 i else rhoN_501 i
def rhoN_2008 (_ : ℕ) : ℕ := 45
def rhoN_2009 (_ : ℕ) : ℕ := 54
def rhoN_1004 (i : ℕ) : ℕ := if i < 985 then rhoN_2008 i else rhoN_2009 i
def rhoN_2010 (_ : ℕ) : ℕ := 44
def rhoN_2011 (_ : ℕ) : ℕ := 53
def rhoN_1005 (i : ℕ) : ℕ := if i < 987 then rhoN_2010 i else rhoN_2011 i
def rhoN_502 (i : ℕ) : ℕ := if i < 986 then rhoN_1004 i else rhoN_1005 i
def rhoN_2012 (_ : ℕ) : ℕ := 52
def rhoN_2013 (_ : ℕ) : ℕ := 53
def rhoN_1006 (i : ℕ) : ℕ := if i < 989 then rhoN_2012 i else rhoN_2013 i
def rhoN_2014 (_ : ℕ) : ℕ := 51
def rhoN_2015 (_ : ℕ) : ℕ := 52
def rhoN_1007 (i : ℕ) : ℕ := if i < 991 then rhoN_2014 i else rhoN_2015 i
def rhoN_503 (i : ℕ) : ℕ := if i < 990 then rhoN_1006 i else rhoN_1007 i
def rhoN_251 (i : ℕ) : ℕ := if i < 988 then rhoN_502 i else rhoN_503 i
def rhoN_125 (i : ℕ) : ℕ := if i < 984 then rhoN_250 i else rhoN_251 i
def rhoN_62 (i : ℕ) : ℕ := if i < 976 then rhoN_124 i else rhoN_125 i
def rhoN_2016 (_ : ℕ) : ℕ := 28
def rhoN_2017 (_ : ℕ) : ℕ := 37
def rhoN_1008 (i : ℕ) : ℕ := if i < 993 then rhoN_2016 i else rhoN_2017 i
def rhoN_2018 (_ : ℕ) : ℕ := 41
def rhoN_2019 (_ : ℕ) : ℕ := 50
def rhoN_1009 (i : ℕ) : ℕ := if i < 995 then rhoN_2018 i else rhoN_2019 i
def rhoN_504 (i : ℕ) : ℕ := if i < 994 then rhoN_1008 i else rhoN_1009 i
def rhoN_2020 (_ : ℕ) : ℕ := 35
def rhoN_2021 (_ : ℕ) : ℕ := 36
def rhoN_1010 (i : ℕ) : ℕ := if i < 997 then rhoN_2020 i else rhoN_2021 i
def rhoN_2022 (_ : ℕ) : ℕ := 48
def rhoN_2023 (_ : ℕ) : ℕ := 49
def rhoN_1011 (i : ℕ) : ℕ := if i < 999 then rhoN_2022 i else rhoN_2023 i
def rhoN_505 (i : ℕ) : ℕ := if i < 998 then rhoN_1010 i else rhoN_1011 i
def rhoN_252 (i : ℕ) : ℕ := if i < 996 then rhoN_504 i else rhoN_505 i
def rhoN_2024 (_ : ℕ) : ℕ := 29
def rhoN_2025 (_ : ℕ) : ℕ := 38
def rhoN_1012 (i : ℕ) : ℕ := if i < 1001 then rhoN_2024 i else rhoN_2025 i
def rhoN_2026 (_ : ℕ) : ℕ := 42
def rhoN_2027 (_ : ℕ) : ℕ := 51
def rhoN_1013 (i : ℕ) : ℕ := if i < 1003 then rhoN_2026 i else rhoN_2027 i
def rhoN_506 (i : ℕ) : ℕ := if i < 1002 then rhoN_1012 i else rhoN_1013 i
def rhoN_2028 (_ : ℕ) : ℕ := 36
def rhoN_2029 (_ : ℕ) : ℕ := 37
def rhoN_1014 (i : ℕ) : ℕ := if i < 1005 then rhoN_2028 i else rhoN_2029 i
def rhoN_2030 (_ : ℕ) : ℕ := 49
def rhoN_2031 (_ : ℕ) : ℕ := 50
def rhoN_1015 (i : ℕ) : ℕ := if i < 1007 then rhoN_2030 i else rhoN_2031 i
def rhoN_507 (i : ℕ) : ℕ := if i < 1006 then rhoN_1014 i else rhoN_1015 i
def rhoN_253 (i : ℕ) : ℕ := if i < 1004 then rhoN_506 i else rhoN_507 i
def rhoN_126 (i : ℕ) : ℕ := if i < 1000 then rhoN_252 i else rhoN_253 i
def rhoN_2032 (_ : ℕ) : ℕ := 27
def rhoN_2033 (_ : ℕ) : ℕ := 36
def rhoN_1016 (i : ℕ) : ℕ := if i < 1009 then rhoN_2032 i else rhoN_2033 i
def rhoN_2034 (_ : ℕ) : ℕ := 40
def rhoN_2035 (_ : ℕ) : ℕ := 49
def rhoN_1017 (i : ℕ) : ℕ := if i < 1011 then rhoN_2034 i else rhoN_2035 i
def rhoN_508 (i : ℕ) : ℕ := if i < 1010 then rhoN_1016 i else rhoN_1017 i
def rhoN_2036 (_ : ℕ) : ℕ := 34
def rhoN_2037 (_ : ℕ) : ℕ := 35
def rhoN_1018 (i : ℕ) : ℕ := if i < 1013 then rhoN_2036 i else rhoN_2037 i
def rhoN_2038 (_ : ℕ) : ℕ := 47
def rhoN_2039 (_ : ℕ) : ℕ := 48
def rhoN_1019 (i : ℕ) : ℕ := if i < 1015 then rhoN_2038 i else rhoN_2039 i
def rhoN_509 (i : ℕ) : ℕ := if i < 1014 then rhoN_1018 i else rhoN_1019 i
def rhoN_254 (i : ℕ) : ℕ := if i < 1012 then rhoN_508 i else rhoN_509 i
def rhoN_2040 (_ : ℕ) : ℕ := 46
def rhoN_2041 (_ : ℕ) : ℕ := 55
def rhoN_1020 (i : ℕ) : ℕ := if i < 1017 then rhoN_2040 i else rhoN_2041 i
def rhoN_2042 (_ : ℕ) : ℕ := 59
def rhoN_2043 (_ : ℕ) : ℕ := 68
def rhoN_1021 (i : ℕ) : ℕ := if i < 1019 then rhoN_2042 i else rhoN_2043 i
def rhoN_510 (i : ℕ) : ℕ := if i < 1018 then rhoN_1020 i else rhoN_1021 i
def rhoN_2044 (_ : ℕ) : ℕ := 53
def rhoN_2045 (_ : ℕ) : ℕ := 54
def rhoN_1022 (i : ℕ) : ℕ := if i < 1021 then rhoN_2044 i else rhoN_2045 i
def rhoN_2046 (_ : ℕ) : ℕ := 66
def rhoN_2047 (_ : ℕ) : ℕ := 67
def rhoN_1023 (i : ℕ) : ℕ := if i < 1023 then rhoN_2046 i else rhoN_2047 i
def rhoN_511 (i : ℕ) : ℕ := if i < 1022 then rhoN_1022 i else rhoN_1023 i
def rhoN_255 (i : ℕ) : ℕ := if i < 1020 then rhoN_510 i else rhoN_511 i
def rhoN_127 (i : ℕ) : ℕ := if i < 1016 then rhoN_254 i else rhoN_255 i
def rhoN_63 (i : ℕ) : ℕ := if i < 1008 then rhoN_126 i else rhoN_127 i
def rhoN_31 (i : ℕ) : ℕ := if i < 992 then rhoN_62 i else rhoN_63 i
def rhoN_15 (i : ℕ) : ℕ := if i < 960 then rhoN_30 i else rhoN_31 i
def rhoN_7 (i : ℕ) : ℕ := if i < 896 then rhoN_14 i else rhoN_15 i
def rhoN_3 (i : ℕ) : ℕ := if i < 768 then rhoN_6 i else rhoN_7 i
def rhoN_1 (i : ℕ) : ℕ := if i < 512 then rhoN_2 i else rhoN_3 i

def rho (i : Fin 1024) : ℕ := rhoN_1 (i : ℕ)

theorem rho_init : rho (enc T.init) = 77 := by decide

theorem rho_goal : ∀ s : State (Fin 10), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step_0 : ∀ s : State (Fin 10),
    s.Sat (⟨0, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, false⟩, ⟨0, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_1 : ∀ s : State (Fin 10),
    s.Sat (⟨0, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, false⟩, ⟨7, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_2 : ∀ s : State (Fin 10),
    s.Sat (⟨0, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, true⟩, ⟨7, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_3 : ∀ s : State (Fin 10),
    s.Sat (⟨1, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, false⟩, ⟨5, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_4 : ∀ s : State (Fin 10),
    s.Sat (⟨1, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, false⟩, ⟨7, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_5 : ∀ s : State (Fin 10),
    s.Sat (⟨1, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨5, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_6 : ∀ s : State (Fin 10),
    s.Sat (⟨1, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨7, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_7 : ∀ s : State (Fin 10),
    s.Sat (⟨2, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, false⟩, ⟨0, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_8 : ∀ s : State (Fin 10),
    s.Sat (⟨2, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, false⟩, ⟨2, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_9 : ∀ s : State (Fin 10),
    s.Sat (⟨2, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨0, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_10 : ∀ s : State (Fin 10),
    s.Sat (⟨2, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨2, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_11 : ∀ s : State (Fin 10),
    s.Sat (⟨2, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨8, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_12 : ∀ s : State (Fin 10),
    s.Sat (⟨2, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨9, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_13 : ∀ s : State (Fin 10),
    s.Sat (⟨3, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, false⟩, ⟨8, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_14 : ∀ s : State (Fin 10),
    s.Sat (⟨3, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, true⟩, ⟨8, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_15 : ∀ s : State (Fin 10),
    s.Sat (⟨4, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨3, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_16 : ∀ s : State (Fin 10),
    s.Sat (⟨4, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨3, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_17 : ∀ s : State (Fin 10),
    s.Sat (⟨4, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨5, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_18 : ∀ s : State (Fin 10),
    s.Sat (⟨5, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, false⟩, ⟨4, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_19 : ∀ s : State (Fin 10),
    s.Sat (⟨5, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, false⟩, ⟨5, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_20 : ∀ s : State (Fin 10),
    s.Sat (⟨5, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, true⟩, ⟨1, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_21 : ∀ s : State (Fin 10),
    s.Sat (⟨5, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, true⟩, ⟨4, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_22 : ∀ s : State (Fin 10),
    s.Sat (⟨6, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, false⟩, ⟨6, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_23 : ∀ s : State (Fin 10),
    s.Sat (⟨6, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, false⟩, ⟨9, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_24 : ∀ s : State (Fin 10),
    s.Sat (⟨6, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨6, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_25 : ∀ s : State (Fin 10),
    s.Sat (⟨6, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨8, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_26 : ∀ s : State (Fin 10),
    s.Sat (⟨6, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨9, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_27 : ∀ s : State (Fin 10),
    s.Sat (⟨7, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, false⟩, ⟨0, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_28 : ∀ s : State (Fin 10),
    s.Sat (⟨7, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, false⟩, ⟨1, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_29 : ∀ s : State (Fin 10),
    s.Sat (⟨7, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, false⟩, ⟨7, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_30 : ∀ s : State (Fin 10),
    s.Sat (⟨7, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, true⟩, ⟨1, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_31 : ∀ s : State (Fin 10),
    s.Sat (⟨7, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, true⟩, ⟨7, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_32 : ∀ s : State (Fin 10),
    s.Sat (⟨8, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨8, false⟩, ⟨6, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_33 : ∀ s : State (Fin 10),
    s.Sat (⟨8, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨8, true⟩, ⟨6, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_34 : ∀ s : State (Fin 10),
    s.Sat (⟨8, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨8, true⟩, ⟨8, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_35 : ∀ s : State (Fin 10),
    s.Sat (⟨9, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨9, false⟩, ⟨2, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_36 : ∀ s : State (Fin 10),
    s.Sat (⟨9, false⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨9, false⟩, ⟨9, false⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_37 : ∀ s : State (Fin 10),
    s.Sat (⟨9, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨9, true⟩, ⟨2, true⟩⟩ : Action (Fin 10)))) := by decide

theorem rho_step_38 : ∀ s : State (Fin 10),
    s.Sat (⟨9, true⟩ : Lit (Fin 10)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨9, true⟩, ⟨6, true⟩⟩ : Action (Fin 10)))) := by decide

theorem mem_actL : ∀ a : Action (Fin 10), a ∈ actL ↔
    a = (⟨⟨0, false⟩, ⟨0, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨0, false⟩, ⟨7, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨0, true⟩, ⟨7, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨1, false⟩, ⟨5, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨1, false⟩, ⟨7, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨1, true⟩, ⟨5, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨1, true⟩, ⟨7, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨2, false⟩, ⟨0, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨2, false⟩, ⟨2, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨2, true⟩, ⟨0, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨2, true⟩, ⟨2, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨2, true⟩, ⟨8, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨2, true⟩, ⟨9, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨3, false⟩, ⟨8, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨3, true⟩, ⟨8, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨4, false⟩, ⟨3, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨4, true⟩, ⟨3, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨4, true⟩, ⟨5, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨5, false⟩, ⟨4, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨5, false⟩, ⟨5, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨5, true⟩, ⟨1, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨5, true⟩, ⟨4, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨6, false⟩, ⟨6, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨6, false⟩, ⟨9, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨6, true⟩, ⟨6, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨6, true⟩, ⟨8, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨6, true⟩, ⟨9, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨7, false⟩, ⟨0, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨7, false⟩, ⟨1, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨7, false⟩, ⟨7, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨7, true⟩, ⟨1, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨7, true⟩, ⟨7, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨8, false⟩, ⟨6, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨8, true⟩, ⟨6, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨8, true⟩, ⟨8, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨9, false⟩, ⟨2, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨9, false⟩, ⟨9, false⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨9, true⟩, ⟨2, true⟩⟩ : Action (Fin 10)) ∨
    a = (⟨⟨9, true⟩, ⟨6, true⟩⟩ : Action (Fin 10)) := by
  intro a; simp [actL]

theorem rho_step : ∀ (s : State (Fin 10)) (a : Action (Fin 10)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by
  intro s a ha hp
  rw [mem_actL] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact rho_step_30 s hp
  · exact rho_step_31 s hp
  · exact rho_step_32 s hp
  · exact rho_step_33 s hp
  · exact rho_step_34 s hp
  · exact rho_step_35 s hp
  · exact rho_step_36 s hp
  · exact rho_step_37 s hp
  · exact rho_step_38 s hp

/-- The potential induction for the length. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 10)) (π : List (Action (Fin 10))), T.Valid s π →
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

/-- An explicit `77`-step plan. -/
def plan : List (Action (Fin 10)) := [
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨8, true⟩⟩,
  ⟨⟨8, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨9, true⟩⟩,
  ⟨⟨9, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨8, false⟩⟩,
  ⟨⟨8, false⟩, ⟨6, false⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, false⟩, ⟨9, false⟩⟩,
  ⟨⟨8, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨8, false⟩⟩,
  ⟨⟨9, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨6, true⟩, ⟨9, true⟩⟩,
  ⟨⟨7, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨4, true⟩⟩,
  ⟨⟨8, false⟩, ⟨6, false⟩⟩,
  ⟨⟨9, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨7, false⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, false⟩, ⟨9, false⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨8, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨8, false⟩⟩,
  ⟨⟨9, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨6, true⟩, ⟨9, true⟩⟩,
  ⟨⟨7, true⟩, ⟨1, true⟩⟩,
  ⟨⟨8, false⟩, ⟨6, false⟩⟩,
  ⟨⟨9, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨7, false⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, false⟩, ⟨9, false⟩⟩,
  ⟨⟨8, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨8, false⟩⟩,
  ⟨⟨9, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨6, true⟩, ⟨9, true⟩⟩,
  ⟨⟨8, false⟩, ⟨6, false⟩⟩,
  ⟨⟨9, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, false⟩, ⟨9, false⟩⟩,
  ⟨⟨8, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨8, false⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, false⟩⟩,
  ⟨⟨9, false⟩, ⟨2, false⟩⟩,
  ⟨⟨6, true⟩, ⟨9, true⟩⟩,
  ⟨⟨8, false⟩, ⟨6, false⟩⟩,
  ⟨⟨3, true⟩, ⟨8, true⟩⟩,
  ⟨⟨4, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨7, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨7, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 77 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 77 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 77 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 77` on `10` variables.** -/
theorem T_minLen : minLen T = 77 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 10 := by decide

/-! ### `T` is single-`D`-SCC (`SCCRed.OneClass`)

`D` has no Hamiltonian cycle, so we exhibit a DEP-edge path `u -> 0` and `0 -> v` for every
variable `u`, `v`: then `u -> 0 -> v` is a `DepReach`.  The `14` edge lemmas below are the
`D`-edges used; each is one action of `actL` (`by decide`).
-/

theorem edge_0_7 : ACap.Dep T 0 7 := ⟨⟨⟨0, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_1_5 : ACap.Dep T 1 5 := ⟨⟨⟨1, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_1_7 : ACap.Dep T 1 7 := ⟨⟨⟨1, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_2_0 : ACap.Dep T 2 0 := ⟨⟨⟨2, false⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_3_8 : ACap.Dep T 3 8 := ⟨⟨⟨3, false⟩, ⟨8, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_3 : ACap.Dep T 4 3 := ⟨⟨⟨4, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_5 : ACap.Dep T 4 5 := ⟨⟨⟨4, true⟩, ⟨5, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_5_1 : ACap.Dep T 5 1 := ⟨⟨⟨5, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_5_4 : ACap.Dep T 5 4 := ⟨⟨⟨5, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_6_9 : ACap.Dep T 6 9 := ⟨⟨⟨6, false⟩, ⟨9, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_7_0 : ACap.Dep T 7 0 := ⟨⟨⟨7, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_7_1 : ACap.Dep T 7 1 := ⟨⟨⟨7, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_8_6 : ACap.Dep T 8 6 := ⟨⟨⟨8, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_9_2 : ACap.Dep T 9 2 := ⟨⟨⟨9, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩

theorem reach_to_root : ∀ u : Fin 10, ACap.DepReach T u 0 := by
  intro u
  fin_cases u
  · exact ACap.depReach_refl _ _
  · exact (ACap.dep_single (edge_1_7)).trans (ACap.dep_single (edge_7_0))
  · exact ACap.dep_single (edge_2_0)
  · exact (ACap.dep_single (edge_3_8)).trans ((ACap.dep_single (edge_8_6)).trans ((ACap.dep_single (edge_6_9)).trans ((ACap.dep_single (edge_9_2)).trans (ACap.dep_single (edge_2_0)))))
  · exact (ACap.dep_single (edge_4_5)).trans ((ACap.dep_single (edge_5_1)).trans ((ACap.dep_single (edge_1_7)).trans (ACap.dep_single (edge_7_0))))
  · exact (ACap.dep_single (edge_5_1)).trans ((ACap.dep_single (edge_1_7)).trans (ACap.dep_single (edge_7_0)))
  · exact (ACap.dep_single (edge_6_9)).trans ((ACap.dep_single (edge_9_2)).trans (ACap.dep_single (edge_2_0)))
  · exact ACap.dep_single (edge_7_0)
  · exact (ACap.dep_single (edge_8_6)).trans ((ACap.dep_single (edge_6_9)).trans ((ACap.dep_single (edge_9_2)).trans (ACap.dep_single (edge_2_0))))
  · exact (ACap.dep_single (edge_9_2)).trans (ACap.dep_single (edge_2_0))

theorem reach_from_root : ∀ v : Fin 10, ACap.DepReach T 0 v := by
  intro v
  fin_cases v
  · exact ACap.depReach_refl _ _
  · exact (ACap.dep_single (edge_0_7)).trans (ACap.dep_single (edge_7_1))
  · exact (ACap.dep_single (edge_0_7)).trans ((ACap.dep_single (edge_7_1)).trans ((ACap.dep_single (edge_1_5)).trans ((ACap.dep_single (edge_5_4)).trans ((ACap.dep_single (edge_4_3)).trans ((ACap.dep_single (edge_3_8)).trans ((ACap.dep_single (edge_8_6)).trans ((ACap.dep_single (edge_6_9)).trans (ACap.dep_single (edge_9_2)))))))))
  · exact (ACap.dep_single (edge_0_7)).trans ((ACap.dep_single (edge_7_1)).trans ((ACap.dep_single (edge_1_5)).trans ((ACap.dep_single (edge_5_4)).trans (ACap.dep_single (edge_4_3)))))
  · exact (ACap.dep_single (edge_0_7)).trans ((ACap.dep_single (edge_7_1)).trans ((ACap.dep_single (edge_1_5)).trans (ACap.dep_single (edge_5_4))))
  · exact (ACap.dep_single (edge_0_7)).trans ((ACap.dep_single (edge_7_1)).trans (ACap.dep_single (edge_1_5)))
  · exact (ACap.dep_single (edge_0_7)).trans ((ACap.dep_single (edge_7_1)).trans ((ACap.dep_single (edge_1_5)).trans ((ACap.dep_single (edge_5_4)).trans ((ACap.dep_single (edge_4_3)).trans ((ACap.dep_single (edge_3_8)).trans (ACap.dep_single (edge_8_6)))))))
  · exact ACap.dep_single (edge_0_7)
  · exact (ACap.dep_single (edge_0_7)).trans ((ACap.dep_single (edge_7_1)).trans ((ACap.dep_single (edge_1_5)).trans ((ACap.dep_single (edge_5_4)).trans ((ACap.dep_single (edge_4_3)).trans (ACap.dep_single (edge_3_8))))))
  · exact (ACap.dep_single (edge_0_7)).trans ((ACap.dep_single (edge_7_1)).trans ((ACap.dep_single (edge_1_5)).trans ((ACap.dep_single (edge_5_4)).trans ((ACap.dep_single (edge_4_3)).trans ((ACap.dep_single (edge_3_8)).trans ((ACap.dep_single (edge_8_6)).trans (ACap.dep_single (edge_6_9))))))))

/-- **`T` is in the one open case**: `D` is strongly connected on the effect variables. -/
theorem T_oneClass : SCCRed.OneClass T := by
  intro u _ v _
  exact (reach_to_root u).trans (reach_from_root v)

/-! ### What the instance forces of the run-bound parameter `p`

`SCCRed.minLen_le_of_oneClass` says every solvable single-class task has `minLen <= n * p n`, so
`minLen T = 77` on `10` variables forces `p 10 >= 8` — one more than the structural floor
`p n >= n - 1` (`Strips11.RunParamGround.shortRunBound_ge_succ`) whenever `8 > 10 - 1`.
-/

theorem runBound_at {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 8 ≤ p 10 := by
  have hb := SCCRed.minLen_le_of_oneClass (p := p) h T_oneClass T_solvable
  rw [T_minLen] at hb
  omega

end M10Cert
end Strips11

#print axioms Strips11.M10Cert.T_minLen
#print axioms Strips11.M10Cert.T_oneClass
#print axioms Strips11.M10Cert.runBound_at

#check @Strips11.M10Cert.T_minLen
#check @Strips11.M10Cert.T_oneClass
#check @Strips11.M10Cert.runBound_at
