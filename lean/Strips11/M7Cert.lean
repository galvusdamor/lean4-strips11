import Strips11.Bellman
import Strips11.SCCReduction

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Strips11
namespace M7Cert

open Witness

local instance : Fintype (Action (Fin 7)) :=
  Fintype.ofEquiv (Lit (Fin 7) × Lit (Fin 7))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The total goal: one literal per variable. -/
def goalL : List (Lit (Fin 7)) := [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, false⟩]

/-- The 34 actions. -/
def actL : List (Action (Fin 7)) := [
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨6, true⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨1, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, true⟩, ⟨5, false⟩⟩,
  ⟨⟨2, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨3, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨4, true⟩, ⟨4, true⟩⟩,
  ⟨⟨5, false⟩, ⟨3, true⟩⟩,
  ⟨⟨5, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, false⟩, ⟨0, false⟩⟩,
  ⟨⟨6, false⟩, ⟨2, false⟩⟩,
  ⟨⟨6, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, true⟩, ⟨3, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, true⟩, ⟨6, true⟩⟩
  ]

/-- The task: all-false start, total goal, 34 actions. -/
def T : Task (Fin 7) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 7)) : ℕ := ∑ v : Fin 7, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 7)) : encv s < 128 := by
  have h : ∀ t : State (Fin 7), encv t < 128 := by decide
  exact h s

def enc (s : State (Fin 7)) : Fin 128 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state (`1000` if there is none).

`rho` is a balanced binary decision tree over the `128` codes, so one evaluation costs `log2`
steps, not `128` (a flat `match` at this size makes the kernel evaluations OOM). -/
def rhoN_128 (_ : ℕ) : ℕ := 49
def rhoN_129 (_ : ℕ) : ℕ := 10
def rhoN_64 (i : ℕ) : ℕ := if i < 1 then rhoN_128 i else rhoN_129 i
def rhoN_130 (_ : ℕ) : ℕ := 12
def rhoN_131 (_ : ℕ) : ℕ := 11
def rhoN_65 (i : ℕ) : ℕ := if i < 3 then rhoN_130 i else rhoN_131 i
def rhoN_32 (i : ℕ) : ℕ := if i < 2 then rhoN_64 i else rhoN_65 i
def rhoN_132 (_ : ℕ) : ℕ := 46
def rhoN_133 (_ : ℕ) : ℕ := 7
def rhoN_66 (i : ℕ) : ℕ := if i < 5 then rhoN_132 i else rhoN_133 i
def rhoN_134 (_ : ℕ) : ℕ := 5
def rhoN_135 (_ : ℕ) : ℕ := 6
def rhoN_67 (i : ℕ) : ℕ := if i < 7 then rhoN_134 i else rhoN_135 i
def rhoN_33 (i : ℕ) : ℕ := if i < 6 then rhoN_66 i else rhoN_67 i
def rhoN_16 (i : ℕ) : ℕ := if i < 4 then rhoN_32 i else rhoN_33 i
def rhoN_136 (_ : ℕ) : ℕ := 48
def rhoN_137 (_ : ℕ) : ℕ := 9
def rhoN_68 (i : ℕ) : ℕ := if i < 9 then rhoN_136 i else rhoN_137 i
def rhoN_138 (_ : ℕ) : ℕ := 25
def rhoN_139 (_ : ℕ) : ℕ := 10
def rhoN_69 (i : ℕ) : ℕ := if i < 11 then rhoN_138 i else rhoN_139 i
def rhoN_34 (i : ℕ) : ℕ := if i < 10 then rhoN_68 i else rhoN_69 i
def rhoN_140 (_ : ℕ) : ℕ := 47
def rhoN_141 (_ : ℕ) : ℕ := 8
def rhoN_70 (i : ℕ) : ℕ := if i < 13 then rhoN_140 i else rhoN_141 i
def rhoN_142 (_ : ℕ) : ℕ := 26
def rhoN_143 (_ : ℕ) : ℕ := 9
def rhoN_71 (i : ℕ) : ℕ := if i < 15 then rhoN_142 i else rhoN_143 i
def rhoN_35 (i : ℕ) : ℕ := if i < 14 then rhoN_70 i else rhoN_71 i
def rhoN_17 (i : ℕ) : ℕ := if i < 12 then rhoN_34 i else rhoN_35 i
def rhoN_8 (i : ℕ) : ℕ := if i < 8 then rhoN_16 i else rhoN_17 i
def rhoN_144 (_ : ℕ) : ℕ := 10
def rhoN_145 (_ : ℕ) : ℕ := 9
def rhoN_72 (i : ℕ) : ℕ := if i < 17 then rhoN_144 i else rhoN_145 i
def rhoN_146 (_ : ℕ) : ℕ := 11
def rhoN_147 (_ : ℕ) : ℕ := 10
def rhoN_73 (i : ℕ) : ℕ := if i < 19 then rhoN_146 i else rhoN_147 i
def rhoN_36 (i : ℕ) : ℕ := if i < 18 then rhoN_72 i else rhoN_73 i
def rhoN_148 (_ : ℕ) : ℕ := 7
def rhoN_149 (_ : ℕ) : ℕ := 6
def rhoN_74 (i : ℕ) : ℕ := if i < 21 then rhoN_148 i else rhoN_149 i
def rhoN_150 (_ : ℕ) : ℕ := 4
def rhoN_151 (_ : ℕ) : ℕ := 5
def rhoN_75 (i : ℕ) : ℕ := if i < 23 then rhoN_150 i else rhoN_151 i
def rhoN_37 (i : ℕ) : ℕ := if i < 22 then rhoN_74 i else rhoN_75 i
def rhoN_18 (i : ℕ) : ℕ := if i < 20 then rhoN_36 i else rhoN_37 i
def rhoN_152 (_ : ℕ) : ℕ := 9
def rhoN_153 (_ : ℕ) : ℕ := 8
def rhoN_76 (i : ℕ) : ℕ := if i < 25 then rhoN_152 i else rhoN_153 i
def rhoN_154 (_ : ℕ) : ℕ := 24
def rhoN_155 (_ : ℕ) : ℕ := 23
def rhoN_77 (i : ℕ) : ℕ := if i < 27 then rhoN_154 i else rhoN_155 i
def rhoN_38 (i : ℕ) : ℕ := if i < 26 then rhoN_76 i else rhoN_77 i
def rhoN_156 (_ : ℕ) : ℕ := 8
def rhoN_157 (_ : ℕ) : ℕ := 7
def rhoN_78 (i : ℕ) : ℕ := if i < 29 then rhoN_156 i else rhoN_157 i
def rhoN_158 (_ : ℕ) : ℕ := 25
def rhoN_159 (_ : ℕ) : ℕ := 24
def rhoN_79 (i : ℕ) : ℕ := if i < 31 then rhoN_158 i else rhoN_159 i
def rhoN_39 (i : ℕ) : ℕ := if i < 30 then rhoN_78 i else rhoN_79 i
def rhoN_19 (i : ℕ) : ℕ := if i < 28 then rhoN_38 i else rhoN_39 i
def rhoN_9 (i : ℕ) : ℕ := if i < 24 then rhoN_18 i else rhoN_19 i
def rhoN_4 (i : ℕ) : ℕ := if i < 16 then rhoN_8 i else rhoN_9 i
def rhoN_160 (_ : ℕ) : ℕ := 36
def rhoN_161 (_ : ℕ) : ℕ := 9
def rhoN_80 (i : ℕ) : ℕ := if i < 33 then rhoN_160 i else rhoN_161 i
def rhoN_162 (_ : ℕ) : ℕ := 29
def rhoN_163 (_ : ℕ) : ℕ := 10
def rhoN_81 (i : ℕ) : ℕ := if i < 35 then rhoN_162 i else rhoN_163 i
def rhoN_40 (i : ℕ) : ℕ := if i < 34 then rhoN_80 i else rhoN_81 i
def rhoN_164 (_ : ℕ) : ℕ := 37
def rhoN_165 (_ : ℕ) : ℕ := 6
def rhoN_82 (i : ℕ) : ℕ := if i < 37 then rhoN_164 i else rhoN_165 i
def rhoN_166 (_ : ℕ) : ℕ := 4
def rhoN_167 (_ : ℕ) : ℕ := 5
def rhoN_83 (i : ℕ) : ℕ := if i < 39 then rhoN_166 i else rhoN_167 i
def rhoN_41 (i : ℕ) : ℕ := if i < 38 then rhoN_82 i else rhoN_83 i
def rhoN_20 (i : ℕ) : ℕ := if i < 36 then rhoN_40 i else rhoN_41 i
def rhoN_168 (_ : ℕ) : ℕ := 35
def rhoN_169 (_ : ℕ) : ℕ := 8
def rhoN_84 (i : ℕ) : ℕ := if i < 41 then rhoN_168 i else rhoN_169 i
def rhoN_170 (_ : ℕ) : ℕ := 28
def rhoN_171 (_ : ℕ) : ℕ := 9
def rhoN_85 (i : ℕ) : ℕ := if i < 43 then rhoN_170 i else rhoN_171 i
def rhoN_42 (i : ℕ) : ℕ := if i < 42 then rhoN_84 i else rhoN_85 i
def rhoN_172 (_ : ℕ) : ℕ := 36
def rhoN_173 (_ : ℕ) : ℕ := 7
def rhoN_86 (i : ℕ) : ℕ := if i < 45 then rhoN_172 i else rhoN_173 i
def rhoN_174 (_ : ℕ) : ℕ := 27
def rhoN_175 (_ : ℕ) : ℕ := 8
def rhoN_87 (i : ℕ) : ℕ := if i < 47 then rhoN_174 i else rhoN_175 i
def rhoN_43 (i : ℕ) : ℕ := if i < 46 then rhoN_86 i else rhoN_87 i
def rhoN_21 (i : ℕ) : ℕ := if i < 44 then rhoN_42 i else rhoN_43 i
def rhoN_10 (i : ℕ) : ℕ := if i < 40 then rhoN_20 i else rhoN_21 i
def rhoN_176 (_ : ℕ) : ℕ := 29
def rhoN_177 (_ : ℕ) : ℕ := 28
def rhoN_88 (i : ℕ) : ℕ := if i < 49 then rhoN_176 i else rhoN_177 i
def rhoN_178 (_ : ℕ) : ℕ := 28
def rhoN_179 (_ : ℕ) : ℕ := 27
def rhoN_89 (i : ℕ) : ℕ := if i < 51 then rhoN_178 i else rhoN_179 i
def rhoN_44 (i : ℕ) : ℕ := if i < 50 then rhoN_88 i else rhoN_89 i
def rhoN_180 (_ : ℕ) : ℕ := 2
def rhoN_181 (_ : ℕ) : ℕ := 3
def rhoN_90 (i : ℕ) : ℕ := if i < 53 then rhoN_180 i else rhoN_181 i
def rhoN_182 (_ : ℕ) : ℕ := 3
def rhoN_183 (_ : ℕ) : ℕ := 4
def rhoN_91 (i : ℕ) : ℕ := if i < 55 then rhoN_182 i else rhoN_183 i
def rhoN_45 (i : ℕ) : ℕ := if i < 54 then rhoN_90 i else rhoN_91 i
def rhoN_22 (i : ℕ) : ℕ := if i < 52 then rhoN_44 i else rhoN_45 i
def rhoN_184 (_ : ℕ) : ℕ := 0
def rhoN_185 (_ : ℕ) : ℕ := 1
def rhoN_92 (i : ℕ) : ℕ := if i < 57 then rhoN_184 i else rhoN_185 i
def rhoN_186 (_ : ℕ) : ℕ := 27
def rhoN_187 (_ : ℕ) : ℕ := 26
def rhoN_93 (i : ℕ) : ℕ := if i < 59 then rhoN_186 i else rhoN_187 i
def rhoN_46 (i : ℕ) : ℕ := if i < 58 then rhoN_92 i else rhoN_93 i
def rhoN_188 (_ : ℕ) : ℕ := 1
def rhoN_189 (_ : ℕ) : ℕ := 2
def rhoN_94 (i : ℕ) : ℕ := if i < 61 then rhoN_188 i else rhoN_189 i
def rhoN_190 (_ : ℕ) : ℕ := 26
def rhoN_191 (_ : ℕ) : ℕ := 25
def rhoN_95 (i : ℕ) : ℕ := if i < 63 then rhoN_190 i else rhoN_191 i
def rhoN_47 (i : ℕ) : ℕ := if i < 62 then rhoN_94 i else rhoN_95 i
def rhoN_23 (i : ℕ) : ℕ := if i < 60 then rhoN_46 i else rhoN_47 i
def rhoN_11 (i : ℕ) : ℕ := if i < 56 then rhoN_22 i else rhoN_23 i
def rhoN_5 (i : ℕ) : ℕ := if i < 48 then rhoN_10 i else rhoN_11 i
def rhoN_2 (i : ℕ) : ℕ := if i < 32 then rhoN_4 i else rhoN_5 i
def rhoN_192 (_ : ℕ) : ℕ := 18
def rhoN_193 (_ : ℕ) : ℕ := 11
def rhoN_96 (i : ℕ) : ℕ := if i < 65 then rhoN_192 i else rhoN_193 i
def rhoN_194 (_ : ℕ) : ℕ := 13
def rhoN_195 (_ : ℕ) : ℕ := 12
def rhoN_97 (i : ℕ) : ℕ := if i < 67 then rhoN_194 i else rhoN_195 i
def rhoN_48 (i : ℕ) : ℕ := if i < 66 then rhoN_96 i else rhoN_97 i
def rhoN_196 (_ : ℕ) : ℕ := 45
def rhoN_197 (_ : ℕ) : ℕ := 8
def rhoN_98 (i : ℕ) : ℕ := if i < 69 then rhoN_196 i else rhoN_197 i
def rhoN_198 (_ : ℕ) : ℕ := 6
def rhoN_199 (_ : ℕ) : ℕ := 7
def rhoN_99 (i : ℕ) : ℕ := if i < 71 then rhoN_198 i else rhoN_199 i
def rhoN_49 (i : ℕ) : ℕ := if i < 70 then rhoN_98 i else rhoN_99 i
def rhoN_24 (i : ℕ) : ℕ := if i < 68 then rhoN_48 i else rhoN_49 i
def rhoN_200 (_ : ℕ) : ℕ := 19
def rhoN_201 (_ : ℕ) : ℕ := 10
def rhoN_100 (i : ℕ) : ℕ := if i < 73 then rhoN_200 i else rhoN_201 i
def rhoN_202 (_ : ℕ) : ℕ := 20
def rhoN_203 (_ : ℕ) : ℕ := 11
def rhoN_101 (i : ℕ) : ℕ := if i < 75 then rhoN_202 i else rhoN_203 i
def rhoN_50 (i : ℕ) : ℕ := if i < 74 then rhoN_100 i else rhoN_101 i
def rhoN_204 (_ : ℕ) : ℕ := 46
def rhoN_205 (_ : ℕ) : ℕ := 9
def rhoN_102 (i : ℕ) : ℕ := if i < 77 then rhoN_204 i else rhoN_205 i
def rhoN_206 (_ : ℕ) : ℕ := 27
def rhoN_207 (_ : ℕ) : ℕ := 10
def rhoN_103 (i : ℕ) : ℕ := if i < 79 then rhoN_206 i else rhoN_207 i
def rhoN_51 (i : ℕ) : ℕ := if i < 78 then rhoN_102 i else rhoN_103 i
def rhoN_25 (i : ℕ) : ℕ := if i < 76 then rhoN_50 i else rhoN_51 i
def rhoN_12 (i : ℕ) : ℕ := if i < 72 then rhoN_24 i else rhoN_25 i
def rhoN_208 (_ : ℕ) : ℕ := 17
def rhoN_209 (_ : ℕ) : ℕ := 16
def rhoN_104 (i : ℕ) : ℕ := if i < 81 then rhoN_208 i else rhoN_209 i
def rhoN_210 (_ : ℕ) : ℕ := 14
def rhoN_211 (_ : ℕ) : ℕ := 15
def rhoN_105 (i : ℕ) : ℕ := if i < 83 then rhoN_210 i else rhoN_211 i
def rhoN_52 (i : ℕ) : ℕ := if i < 82 then rhoN_104 i else rhoN_105 i
def rhoN_212 (_ : ℕ) : ℕ := 44
def rhoN_213 (_ : ℕ) : ℕ := 43
def rhoN_106 (i : ℕ) : ℕ := if i < 85 then rhoN_212 i else rhoN_213 i
def rhoN_214 (_ : ℕ) : ℕ := 7
def rhoN_215 (_ : ℕ) : ℕ := 42
def rhoN_107 (i : ℕ) : ℕ := if i < 87 then rhoN_214 i else rhoN_215 i
def rhoN_53 (i : ℕ) : ℕ := if i < 86 then rhoN_106 i else rhoN_107 i
def rhoN_26 (i : ℕ) : ℕ := if i < 84 then rhoN_52 i else rhoN_53 i
def rhoN_216 (_ : ℕ) : ℕ := 18
def rhoN_217 (_ : ℕ) : ℕ := 17
def rhoN_108 (i : ℕ) : ℕ := if i < 89 then rhoN_216 i else rhoN_217 i
def rhoN_218 (_ : ℕ) : ℕ := 21
def rhoN_219 (_ : ℕ) : ℕ := 22
def rhoN_109 (i : ℕ) : ℕ := if i < 91 then rhoN_218 i else rhoN_219 i
def rhoN_54 (i : ℕ) : ℕ := if i < 90 then rhoN_108 i else rhoN_109 i
def rhoN_220 (_ : ℕ) : ℕ := 45
def rhoN_221 (_ : ℕ) : ℕ := 44
def rhoN_110 (i : ℕ) : ℕ := if i < 93 then rhoN_220 i else rhoN_221 i
def rhoN_222 (_ : ℕ) : ℕ := 28
def rhoN_223 (_ : ℕ) : ℕ := 1000
def rhoN_111 (i : ℕ) : ℕ := if i < 95 then rhoN_222 i else rhoN_223 i
def rhoN_55 (i : ℕ) : ℕ := if i < 94 then rhoN_110 i else rhoN_111 i
def rhoN_27 (i : ℕ) : ℕ := if i < 92 then rhoN_54 i else rhoN_55 i
def rhoN_13 (i : ℕ) : ℕ := if i < 88 then rhoN_26 i else rhoN_27 i
def rhoN_6 (i : ℕ) : ℕ := if i < 80 then rhoN_12 i else rhoN_13 i
def rhoN_224 (_ : ℕ) : ℕ := 35
def rhoN_225 (_ : ℕ) : ℕ := 10
def rhoN_112 (i : ℕ) : ℕ := if i < 97 then rhoN_224 i else rhoN_225 i
def rhoN_226 (_ : ℕ) : ℕ := 30
def rhoN_227 (_ : ℕ) : ℕ := 11
def rhoN_113 (i : ℕ) : ℕ := if i < 99 then rhoN_226 i else rhoN_227 i
def rhoN_56 (i : ℕ) : ℕ := if i < 98 then rhoN_112 i else rhoN_113 i
def rhoN_228 (_ : ℕ) : ℕ := 38
def rhoN_229 (_ : ℕ) : ℕ := 7
def rhoN_114 (i : ℕ) : ℕ := if i < 101 then rhoN_228 i else rhoN_229 i
def rhoN_230 (_ : ℕ) : ℕ := 5
def rhoN_231 (_ : ℕ) : ℕ := 6
def rhoN_115 (i : ℕ) : ℕ := if i < 103 then rhoN_230 i else rhoN_231 i
def rhoN_57 (i : ℕ) : ℕ := if i < 102 then rhoN_114 i else rhoN_115 i
def rhoN_28 (i : ℕ) : ℕ := if i < 100 then rhoN_56 i else rhoN_57 i
def rhoN_232 (_ : ℕ) : ℕ := 34
def rhoN_233 (_ : ℕ) : ℕ := 9
def rhoN_116 (i : ℕ) : ℕ := if i < 105 then rhoN_232 i else rhoN_233 i
def rhoN_234 (_ : ℕ) : ℕ := 29
def rhoN_235 (_ : ℕ) : ℕ := 10
def rhoN_117 (i : ℕ) : ℕ := if i < 107 then rhoN_234 i else rhoN_235 i
def rhoN_58 (i : ℕ) : ℕ := if i < 106 then rhoN_116 i else rhoN_117 i
def rhoN_236 (_ : ℕ) : ℕ := 37
def rhoN_237 (_ : ℕ) : ℕ := 8
def rhoN_118 (i : ℕ) : ℕ := if i < 109 then rhoN_236 i else rhoN_237 i
def rhoN_238 (_ : ℕ) : ℕ := 28
def rhoN_239 (_ : ℕ) : ℕ := 9
def rhoN_119 (i : ℕ) : ℕ := if i < 111 then rhoN_238 i else rhoN_239 i
def rhoN_59 (i : ℕ) : ℕ := if i < 110 then rhoN_118 i else rhoN_119 i
def rhoN_29 (i : ℕ) : ℕ := if i < 108 then rhoN_58 i else rhoN_59 i
def rhoN_14 (i : ℕ) : ℕ := if i < 104 then rhoN_28 i else rhoN_29 i
def rhoN_240 (_ : ℕ) : ℕ := 34
def rhoN_241 (_ : ℕ) : ℕ := 33
def rhoN_120 (i : ℕ) : ℕ := if i < 113 then rhoN_240 i else rhoN_241 i
def rhoN_242 (_ : ℕ) : ℕ := 31
def rhoN_243 (_ : ℕ) : ℕ := 32
def rhoN_121 (i : ℕ) : ℕ := if i < 115 then rhoN_242 i else rhoN_243 i
def rhoN_60 (i : ℕ) : ℕ := if i < 114 then rhoN_120 i else rhoN_121 i
def rhoN_244 (_ : ℕ) : ℕ := 39
def rhoN_245 (_ : ℕ) : ℕ := 40
def rhoN_122 (i : ℕ) : ℕ := if i < 117 then rhoN_244 i else rhoN_245 i
def rhoN_246 (_ : ℕ) : ℕ := 6
def rhoN_247 (_ : ℕ) : ℕ := 41
def rhoN_123 (i : ℕ) : ℕ := if i < 119 then rhoN_246 i else rhoN_247 i
def rhoN_61 (i : ℕ) : ℕ := if i < 118 then rhoN_122 i else rhoN_123 i
def rhoN_30 (i : ℕ) : ℕ := if i < 116 then rhoN_60 i else rhoN_61 i
def rhoN_248 (_ : ℕ) : ℕ := 33
def rhoN_249 (_ : ℕ) : ℕ := 32
def rhoN_124 (i : ℕ) : ℕ := if i < 121 then rhoN_248 i else rhoN_249 i
def rhoN_250 (_ : ℕ) : ℕ := 30
def rhoN_251 (_ : ℕ) : ℕ := 31
def rhoN_125 (i : ℕ) : ℕ := if i < 123 then rhoN_250 i else rhoN_251 i
def rhoN_62 (i : ℕ) : ℕ := if i < 122 then rhoN_124 i else rhoN_125 i
def rhoN_252 (_ : ℕ) : ℕ := 38
def rhoN_253 (_ : ℕ) : ℕ := 39
def rhoN_126 (i : ℕ) : ℕ := if i < 125 then rhoN_252 i else rhoN_253 i
def rhoN_254 (_ : ℕ) : ℕ := 29
def rhoN_255 (_ : ℕ) : ℕ := 1000
def rhoN_127 (i : ℕ) : ℕ := if i < 127 then rhoN_254 i else rhoN_255 i
def rhoN_63 (i : ℕ) : ℕ := if i < 126 then rhoN_126 i else rhoN_127 i
def rhoN_31 (i : ℕ) : ℕ := if i < 124 then rhoN_62 i else rhoN_63 i
def rhoN_15 (i : ℕ) : ℕ := if i < 120 then rhoN_30 i else rhoN_31 i
def rhoN_7 (i : ℕ) : ℕ := if i < 112 then rhoN_14 i else rhoN_15 i
def rhoN_3 (i : ℕ) : ℕ := if i < 96 then rhoN_6 i else rhoN_7 i
def rhoN_1 (i : ℕ) : ℕ := if i < 64 then rhoN_2 i else rhoN_3 i

def rho (i : Fin 128) : ℕ := rhoN_1 (i : ℕ)

theorem rho_init : rho (enc T.init) = 49 := by decide

theorem rho_goal : ∀ s : State (Fin 7), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step_0 : ∀ s : State (Fin 7),
    s.Sat (⟨0, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, false⟩, ⟨4, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_1 : ∀ s : State (Fin 7),
    s.Sat (⟨0, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_2 : ∀ s : State (Fin 7),
    s.Sat (⟨0, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, true⟩, ⟨6, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_3 : ∀ s : State (Fin 7),
    s.Sat (⟨1, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, false⟩, ⟨0, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_4 : ∀ s : State (Fin 7),
    s.Sat (⟨1, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, false⟩, ⟨1, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_5 : ∀ s : State (Fin 7),
    s.Sat (⟨1, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, false⟩, ⟨3, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_6 : ∀ s : State (Fin 7),
    s.Sat (⟨1, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨1, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_7 : ∀ s : State (Fin 7),
    s.Sat (⟨1, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨3, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_8 : ∀ s : State (Fin 7),
    s.Sat (⟨1, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨4, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_9 : ∀ s : State (Fin 7),
    s.Sat (⟨1, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨5, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_10 : ∀ s : State (Fin 7),
    s.Sat (⟨2, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, false⟩, ⟨0, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_11 : ∀ s : State (Fin 7),
    s.Sat (⟨2, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨2, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_12 : ∀ s : State (Fin 7),
    s.Sat (⟨2, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨3, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_13 : ∀ s : State (Fin 7),
    s.Sat (⟨2, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨5, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_14 : ∀ s : State (Fin 7),
    s.Sat (⟨2, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨6, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_15 : ∀ s : State (Fin 7),
    s.Sat (⟨3, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, false⟩, ⟨1, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_16 : ∀ s : State (Fin 7),
    s.Sat (⟨3, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, true⟩, ⟨2, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_17 : ∀ s : State (Fin 7),
    s.Sat (⟨3, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, true⟩, ⟨3, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_18 : ∀ s : State (Fin 7),
    s.Sat (⟨4, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨0, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_19 : ∀ s : State (Fin 7),
    s.Sat (⟨4, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨1, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_20 : ∀ s : State (Fin 7),
    s.Sat (⟨4, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨3, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_21 : ∀ s : State (Fin 7),
    s.Sat (⟨4, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨6, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_22 : ∀ s : State (Fin 7),
    s.Sat (⟨4, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨0, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_23 : ∀ s : State (Fin 7),
    s.Sat (⟨4, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨4, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_24 : ∀ s : State (Fin 7),
    s.Sat (⟨5, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, false⟩, ⟨3, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_25 : ∀ s : State (Fin 7),
    s.Sat (⟨5, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, false⟩, ⟨5, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_26 : ∀ s : State (Fin 7),
    s.Sat (⟨5, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, true⟩, ⟨5, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_27 : ∀ s : State (Fin 7),
    s.Sat (⟨5, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, true⟩, ⟨6, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_28 : ∀ s : State (Fin 7),
    s.Sat (⟨6, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, false⟩, ⟨0, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_29 : ∀ s : State (Fin 7),
    s.Sat (⟨6, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, false⟩, ⟨2, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_30 : ∀ s : State (Fin 7),
    s.Sat (⟨6, false⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, false⟩, ⟨6, false⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_31 : ∀ s : State (Fin 7),
    s.Sat (⟨6, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨3, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_32 : ∀ s : State (Fin 7),
    s.Sat (⟨6, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨4, true⟩⟩ : Action (Fin 7)))) := by decide

theorem rho_step_33 : ∀ s : State (Fin 7),
    s.Sat (⟨6, true⟩ : Lit (Fin 7)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨6, true⟩⟩ : Action (Fin 7)))) := by decide

theorem mem_actL : ∀ a : Action (Fin 7), a ∈ actL ↔
    a = (⟨⟨0, false⟩, ⟨4, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨0, true⟩, ⟨1, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨0, true⟩, ⟨6, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨1, false⟩, ⟨0, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨1, false⟩, ⟨1, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨1, false⟩, ⟨3, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨1, true⟩, ⟨1, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨1, true⟩, ⟨3, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨1, true⟩, ⟨4, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨1, true⟩, ⟨5, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨2, false⟩, ⟨0, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨2, true⟩, ⟨2, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨2, true⟩, ⟨3, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨2, true⟩, ⟨5, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨2, true⟩, ⟨6, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨3, false⟩, ⟨1, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨3, true⟩, ⟨2, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨3, true⟩, ⟨3, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨4, false⟩, ⟨0, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨4, false⟩, ⟨1, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨4, false⟩, ⟨3, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨4, false⟩, ⟨6, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨4, true⟩, ⟨0, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨4, true⟩, ⟨4, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨5, false⟩, ⟨3, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨5, false⟩, ⟨5, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨5, true⟩, ⟨5, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨5, true⟩, ⟨6, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨6, false⟩, ⟨0, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨6, false⟩, ⟨2, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨6, false⟩, ⟨6, false⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨6, true⟩, ⟨3, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨6, true⟩, ⟨4, true⟩⟩ : Action (Fin 7)) ∨
    a = (⟨⟨6, true⟩, ⟨6, true⟩⟩ : Action (Fin 7)) := by
  intro a; simp [actL]

theorem rho_step : ∀ (s : State (Fin 7)) (a : Action (Fin 7)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by
  intro s a ha hp
  rw [mem_actL] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- The potential induction for the length. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 7)) (π : List (Action (Fin 7))), T.Valid s π →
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

/-- An explicit `49`-step plan. -/
def plan : List (Action (Fin 7)) := [
  ⟨⟨4, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨2, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨5, false⟩⟩,
  ⟨⟨4, false⟩, ⟨6, false⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨6, false⟩, ⟨2, false⟩⟩,
  ⟨⟨0, true⟩, ⟨6, true⟩⟩,
  ⟨⟨2, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨6, false⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, true⟩⟩,
  ⟨⟨5, false⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨0, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨6, false⟩, ⟨2, false⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 49 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 49 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 49 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 49` on `7` variables.** -/
theorem T_minLen : minLen T = 49 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 7 := by decide

/-! ### `T` is single-`D`-SCC (`SCCRed.OneClass`)

`D` has no Hamiltonian cycle, so we exhibit a DEP-edge path `u -> 0` and `0 -> v` for every
variable `u`, `v`: then `u -> 0 -> v` is a `DepReach`.  The `12` edge lemmas below are the
`D`-edges used; each is one action of `actL` (`by decide`).
-/

theorem edge_0_1 : ACap.Dep T 0 1 := ⟨⟨⟨0, true⟩, ⟨1, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_0_4 : ACap.Dep T 0 4 := ⟨⟨⟨0, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_0_6 : ACap.Dep T 0 6 := ⟨⟨⟨0, true⟩, ⟨6, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_1_0 : ACap.Dep T 1 0 := ⟨⟨⟨1, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_1_5 : ACap.Dep T 1 5 := ⟨⟨⟨1, true⟩, ⟨5, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_2_0 : ACap.Dep T 2 0 := ⟨⟨⟨2, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_3_1 : ACap.Dep T 3 1 := ⟨⟨⟨3, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_0 : ACap.Dep T 4 0 := ⟨⟨⟨4, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_3 : ACap.Dep T 4 3 := ⟨⟨⟨4, false⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_5_6 : ACap.Dep T 5 6 := ⟨⟨⟨5, true⟩, ⟨6, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_6_0 : ACap.Dep T 6 0 := ⟨⟨⟨6, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_6_2 : ACap.Dep T 6 2 := ⟨⟨⟨6, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩

theorem reach_to_root : ∀ u : Fin 7, ACap.DepReach T u 0 := by
  intro u
  fin_cases u
  · exact ACap.depReach_refl _ _
  · exact ACap.dep_single (edge_1_0)
  · exact ACap.dep_single (edge_2_0)
  · exact (ACap.dep_single (edge_3_1)).trans (ACap.dep_single (edge_1_0))
  · exact ACap.dep_single (edge_4_0)
  · exact (ACap.dep_single (edge_5_6)).trans (ACap.dep_single (edge_6_0))
  · exact ACap.dep_single (edge_6_0)

theorem reach_from_root : ∀ v : Fin 7, ACap.DepReach T 0 v := by
  intro v
  fin_cases v
  · exact ACap.depReach_refl _ _
  · exact ACap.dep_single (edge_0_1)
  · exact (ACap.dep_single (edge_0_6)).trans (ACap.dep_single (edge_6_2))
  · exact (ACap.dep_single (edge_0_4)).trans (ACap.dep_single (edge_4_3))
  · exact ACap.dep_single (edge_0_4)
  · exact (ACap.dep_single (edge_0_1)).trans (ACap.dep_single (edge_1_5))
  · exact ACap.dep_single (edge_0_6)

/-- **`T` is in the one open case**: `D` is strongly connected on the effect variables. -/
theorem T_oneClass : SCCRed.OneClass T := by
  intro u _ v _
  exact (reach_to_root u).trans (reach_from_root v)

/-! ### What the instance forces of the run-bound parameter `p`

`SCCRed.minLen_le_of_oneClass` says every solvable single-class task has `minLen <= n * p n`, so
`minLen T = 49` on `7` variables forces `p 7 >= 7` — one more than the structural floor
`p n >= n - 1` (`Strips11.RunParamGround.shortRunBound_ge_succ`) whenever `7 > 7 - 1`.
-/

theorem runBound_at {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 7 ≤ p 7 := by
  have hb := SCCRed.minLen_le_of_oneClass (p := p) h T_oneClass T_solvable
  rw [T_minLen] at hb
  omega

end M7Cert
end Strips11

#print axioms Strips11.M7Cert.T_minLen
#print axioms Strips11.M7Cert.T_oneClass
#print axioms Strips11.M7Cert.runBound_at

#check @Strips11.M7Cert.T_minLen
#check @Strips11.M7Cert.T_oneClass
#check @Strips11.M7Cert.runBound_at
