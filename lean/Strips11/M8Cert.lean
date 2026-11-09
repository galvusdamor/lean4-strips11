import Strips11.Bellman
import Strips11.SCCReduction

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Strips11
namespace M8Cert

open Witness

local instance : Fintype (Action (Fin 8)) :=
  Fintype.ofEquiv (Lit (Fin 8) × Lit (Fin 8))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The total goal: one literal per variable. -/
def goalL : List (Lit (Fin 8)) := [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨4, false⟩, ⟨5, false⟩, ⟨6, true⟩, ⟨7, false⟩]

/-- The 31 actions. -/
def actL : List (Action (Fin 8)) := [
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨0, false⟩, ⟨7, false⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨1, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, false⟩, ⟨1, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, true⟩, ⟨1, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨3, true⟩, ⟨7, true⟩⟩,
  ⟨⟨4, false⟩, ⟨0, false⟩⟩,
  ⟨⟨4, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨6, true⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨6, false⟩⟩,
  ⟨⟨5, false⟩, ⟨1, false⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨5, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨7, false⟩, ⟨0, false⟩⟩,
  ⟨⟨7, false⟩, ⟨3, false⟩⟩,
  ⟨⟨7, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, true⟩, ⟨0, true⟩⟩,
  ⟨⟨7, true⟩, ⟨7, true⟩⟩
  ]

/-- The task: all-false start, total goal, 31 actions. -/
def T : Task (Fin 8) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 8)) : ℕ := ∑ v : Fin 8, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 8)) : encv s < 256 := by
  have h : ∀ t : State (Fin 8), encv t < 256 := by decide
  exact h s

def enc (s : State (Fin 8)) : Fin 256 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state (`1000` if there is none).

`rho` is a balanced binary decision tree over the `256` codes, so one evaluation costs `log2`
steps, not `256` (a flat `match` at this size makes the kernel evaluations OOM). -/
def rhoN_256 (_ : ℕ) : ℕ := 52
def rhoN_257 (_ : ℕ) : ℕ := 31
def rhoN_128 (i : ℕ) : ℕ := if i < 1 then rhoN_256 i else rhoN_257 i
def rhoN_258 (_ : ℕ) : ℕ := 39
def rhoN_259 (_ : ℕ) : ℕ := 18
def rhoN_129 (i : ℕ) : ℕ := if i < 3 then rhoN_258 i else rhoN_259 i
def rhoN_64 (i : ℕ) : ℕ := if i < 2 then rhoN_128 i else rhoN_129 i
def rhoN_260 (_ : ℕ) : ℕ := 37
def rhoN_261 (_ : ℕ) : ℕ := 32
def rhoN_130 (i : ℕ) : ℕ := if i < 5 then rhoN_260 i else rhoN_261 i
def rhoN_262 (_ : ℕ) : ℕ := 38
def rhoN_263 (_ : ℕ) : ℕ := 33
def rhoN_131 (i : ℕ) : ℕ := if i < 7 then rhoN_262 i else rhoN_263 i
def rhoN_65 (i : ℕ) : ℕ := if i < 6 then rhoN_130 i else rhoN_131 i
def rhoN_32 (i : ℕ) : ℕ := if i < 4 then rhoN_64 i else rhoN_65 i
def rhoN_264 (_ : ℕ) : ℕ := 35
def rhoN_265 (_ : ℕ) : ℕ := 30
def rhoN_132 (i : ℕ) : ℕ := if i < 9 then rhoN_264 i else rhoN_265 i
def rhoN_266 (_ : ℕ) : ℕ := 22
def rhoN_267 (_ : ℕ) : ℕ := 1
def rhoN_133 (i : ℕ) : ℕ := if i < 11 then rhoN_266 i else rhoN_267 i
def rhoN_66 (i : ℕ) : ℕ := if i < 10 then rhoN_132 i else rhoN_133 i
def rhoN_268 (_ : ℕ) : ℕ := 36
def rhoN_269 (_ : ℕ) : ℕ := 31
def rhoN_134 (i : ℕ) : ℕ := if i < 13 then rhoN_268 i else rhoN_269 i
def rhoN_270 (_ : ℕ) : ℕ := 37
def rhoN_271 (_ : ℕ) : ℕ := 32
def rhoN_135 (i : ℕ) : ℕ := if i < 15 then rhoN_270 i else rhoN_271 i
def rhoN_67 (i : ℕ) : ℕ := if i < 14 then rhoN_134 i else rhoN_135 i
def rhoN_33 (i : ℕ) : ℕ := if i < 12 then rhoN_66 i else rhoN_67 i
def rhoN_16 (i : ℕ) : ℕ := if i < 8 then rhoN_32 i else rhoN_33 i
def rhoN_272 (_ : ℕ) : ℕ := 37
def rhoN_273 (_ : ℕ) : ℕ := 38
def rhoN_136 (i : ℕ) : ℕ := if i < 17 then rhoN_272 i else rhoN_273 i
def rhoN_274 (_ : ℕ) : ℕ := 24
def rhoN_275 (_ : ℕ) : ℕ := 25
def rhoN_137 (i : ℕ) : ℕ := if i < 19 then rhoN_274 i else rhoN_275 i
def rhoN_68 (i : ℕ) : ℕ := if i < 18 then rhoN_136 i else rhoN_137 i
def rhoN_276 (_ : ℕ) : ℕ := 38
def rhoN_277 (_ : ℕ) : ℕ := 39
def rhoN_138 (i : ℕ) : ℕ := if i < 21 then rhoN_276 i else rhoN_277 i
def rhoN_278 (_ : ℕ) : ℕ := 39
def rhoN_279 (_ : ℕ) : ℕ := 40
def rhoN_139 (i : ℕ) : ℕ := if i < 23 then rhoN_278 i else rhoN_279 i
def rhoN_69 (i : ℕ) : ℕ := if i < 22 then rhoN_138 i else rhoN_139 i
def rhoN_34 (i : ℕ) : ℕ := if i < 20 then rhoN_68 i else rhoN_69 i
def rhoN_280 (_ : ℕ) : ℕ := 36
def rhoN_281 (_ : ℕ) : ℕ := 37
def rhoN_140 (i : ℕ) : ℕ := if i < 25 then rhoN_280 i else rhoN_281 i
def rhoN_282 (_ : ℕ) : ℕ := 23
def rhoN_283 (_ : ℕ) : ℕ := 24
def rhoN_141 (i : ℕ) : ℕ := if i < 27 then rhoN_282 i else rhoN_283 i
def rhoN_70 (i : ℕ) : ℕ := if i < 26 then rhoN_140 i else rhoN_141 i
def rhoN_284 (_ : ℕ) : ℕ := 37
def rhoN_285 (_ : ℕ) : ℕ := 38
def rhoN_142 (i : ℕ) : ℕ := if i < 29 then rhoN_284 i else rhoN_285 i
def rhoN_286 (_ : ℕ) : ℕ := 38
def rhoN_287 (_ : ℕ) : ℕ := 39
def rhoN_143 (i : ℕ) : ℕ := if i < 31 then rhoN_286 i else rhoN_287 i
def rhoN_71 (i : ℕ) : ℕ := if i < 30 then rhoN_142 i else rhoN_143 i
def rhoN_35 (i : ℕ) : ℕ := if i < 28 then rhoN_70 i else rhoN_71 i
def rhoN_17 (i : ℕ) : ℕ := if i < 24 then rhoN_34 i else rhoN_35 i
def rhoN_8 (i : ℕ) : ℕ := if i < 16 then rhoN_16 i else rhoN_17 i
def rhoN_288 (_ : ℕ) : ℕ := 41
def rhoN_289 (_ : ℕ) : ℕ := 20
def rhoN_144 (i : ℕ) : ℕ := if i < 33 then rhoN_288 i else rhoN_289 i
def rhoN_290 (_ : ℕ) : ℕ := 40
def rhoN_291 (_ : ℕ) : ℕ := 19
def rhoN_145 (i : ℕ) : ℕ := if i < 35 then rhoN_290 i else rhoN_291 i
def rhoN_72 (i : ℕ) : ℕ := if i < 34 then rhoN_144 i else rhoN_145 i
def rhoN_292 (_ : ℕ) : ℕ := 26
def rhoN_293 (_ : ℕ) : ℕ := 5
def rhoN_146 (i : ℕ) : ℕ := if i < 37 then rhoN_292 i else rhoN_293 i
def rhoN_294 (_ : ℕ) : ℕ := 39
def rhoN_295 (_ : ℕ) : ℕ := 34
def rhoN_147 (i : ℕ) : ℕ := if i < 39 then rhoN_294 i else rhoN_295 i
def rhoN_73 (i : ℕ) : ℕ := if i < 38 then rhoN_146 i else rhoN_147 i
def rhoN_36 (i : ℕ) : ℕ := if i < 36 then rhoN_72 i else rhoN_73 i
def rhoN_296 (_ : ℕ) : ℕ := 24
def rhoN_297 (_ : ℕ) : ℕ := 3
def rhoN_148 (i : ℕ) : ℕ := if i < 41 then rhoN_296 i else rhoN_297 i
def rhoN_298 (_ : ℕ) : ℕ := 23
def rhoN_299 (_ : ℕ) : ℕ := 2
def rhoN_149 (i : ℕ) : ℕ := if i < 43 then rhoN_298 i else rhoN_299 i
def rhoN_74 (i : ℕ) : ℕ := if i < 42 then rhoN_148 i else rhoN_149 i
def rhoN_300 (_ : ℕ) : ℕ := 25
def rhoN_301 (_ : ℕ) : ℕ := 4
def rhoN_150 (i : ℕ) : ℕ := if i < 45 then rhoN_300 i else rhoN_301 i
def rhoN_302 (_ : ℕ) : ℕ := 38
def rhoN_303 (_ : ℕ) : ℕ := 33
def rhoN_151 (i : ℕ) : ℕ := if i < 47 then rhoN_302 i else rhoN_303 i
def rhoN_75 (i : ℕ) : ℕ := if i < 46 then rhoN_150 i else rhoN_151 i
def rhoN_37 (i : ℕ) : ℕ := if i < 44 then rhoN_74 i else rhoN_75 i
def rhoN_18 (i : ℕ) : ℕ := if i < 40 then rhoN_36 i else rhoN_37 i
def rhoN_304 (_ : ℕ) : ℕ := 26
def rhoN_305 (_ : ℕ) : ℕ := 27
def rhoN_152 (i : ℕ) : ℕ := if i < 49 then rhoN_304 i else rhoN_305 i
def rhoN_306 (_ : ℕ) : ℕ := 25
def rhoN_307 (_ : ℕ) : ℕ := 26
def rhoN_153 (i : ℕ) : ℕ := if i < 51 then rhoN_306 i else rhoN_307 i
def rhoN_76 (i : ℕ) : ℕ := if i < 50 then rhoN_152 i else rhoN_153 i
def rhoN_308 (_ : ℕ) : ℕ := 27
def rhoN_309 (_ : ℕ) : ℕ := 28
def rhoN_154 (i : ℕ) : ℕ := if i < 53 then rhoN_308 i else rhoN_309 i
def rhoN_310 (_ : ℕ) : ℕ := 40
def rhoN_311 (_ : ℕ) : ℕ := 41
def rhoN_155 (i : ℕ) : ℕ := if i < 55 then rhoN_310 i else rhoN_311 i
def rhoN_77 (i : ℕ) : ℕ := if i < 54 then rhoN_154 i else rhoN_155 i
def rhoN_38 (i : ℕ) : ℕ := if i < 52 then rhoN_76 i else rhoN_77 i
def rhoN_312 (_ : ℕ) : ℕ := 25
def rhoN_313 (_ : ℕ) : ℕ := 26
def rhoN_156 (i : ℕ) : ℕ := if i < 57 then rhoN_312 i else rhoN_313 i
def rhoN_314 (_ : ℕ) : ℕ := 24
def rhoN_315 (_ : ℕ) : ℕ := 25
def rhoN_157 (i : ℕ) : ℕ := if i < 59 then rhoN_314 i else rhoN_315 i
def rhoN_78 (i : ℕ) : ℕ := if i < 58 then rhoN_156 i else rhoN_157 i
def rhoN_316 (_ : ℕ) : ℕ := 26
def rhoN_317 (_ : ℕ) : ℕ := 27
def rhoN_158 (i : ℕ) : ℕ := if i < 61 then rhoN_316 i else rhoN_317 i
def rhoN_318 (_ : ℕ) : ℕ := 39
def rhoN_319 (_ : ℕ) : ℕ := 40
def rhoN_159 (i : ℕ) : ℕ := if i < 63 then rhoN_318 i else rhoN_319 i
def rhoN_79 (i : ℕ) : ℕ := if i < 62 then rhoN_158 i else rhoN_159 i
def rhoN_39 (i : ℕ) : ℕ := if i < 60 then rhoN_78 i else rhoN_79 i
def rhoN_19 (i : ℕ) : ℕ := if i < 56 then rhoN_38 i else rhoN_39 i
def rhoN_9 (i : ℕ) : ℕ := if i < 48 then rhoN_18 i else rhoN_19 i
def rhoN_4 (i : ℕ) : ℕ := if i < 32 then rhoN_8 i else rhoN_9 i
def rhoN_320 (_ : ℕ) : ℕ := 51
def rhoN_321 (_ : ℕ) : ℕ := 30
def rhoN_160 (i : ℕ) : ℕ := if i < 65 then rhoN_320 i else rhoN_321 i
def rhoN_322 (_ : ℕ) : ℕ := 38
def rhoN_323 (_ : ℕ) : ℕ := 17
def rhoN_161 (i : ℕ) : ℕ := if i < 67 then rhoN_322 i else rhoN_323 i
def rhoN_80 (i : ℕ) : ℕ := if i < 66 then rhoN_160 i else rhoN_161 i
def rhoN_324 (_ : ℕ) : ℕ := 36
def rhoN_325 (_ : ℕ) : ℕ := 31
def rhoN_162 (i : ℕ) : ℕ := if i < 69 then rhoN_324 i else rhoN_325 i
def rhoN_326 (_ : ℕ) : ℕ := 37
def rhoN_327 (_ : ℕ) : ℕ := 32
def rhoN_163 (i : ℕ) : ℕ := if i < 71 then rhoN_326 i else rhoN_327 i
def rhoN_81 (i : ℕ) : ℕ := if i < 70 then rhoN_162 i else rhoN_163 i
def rhoN_40 (i : ℕ) : ℕ := if i < 68 then rhoN_80 i else rhoN_81 i
def rhoN_328 (_ : ℕ) : ℕ := 34
def rhoN_329 (_ : ℕ) : ℕ := 29
def rhoN_164 (i : ℕ) : ℕ := if i < 73 then rhoN_328 i else rhoN_329 i
def rhoN_330 (_ : ℕ) : ℕ := 21
def rhoN_331 (_ : ℕ) : ℕ := 0
def rhoN_165 (i : ℕ) : ℕ := if i < 75 then rhoN_330 i else rhoN_331 i
def rhoN_82 (i : ℕ) : ℕ := if i < 74 then rhoN_164 i else rhoN_165 i
def rhoN_332 (_ : ℕ) : ℕ := 35
def rhoN_333 (_ : ℕ) : ℕ := 30
def rhoN_166 (i : ℕ) : ℕ := if i < 77 then rhoN_332 i else rhoN_333 i
def rhoN_334 (_ : ℕ) : ℕ := 36
def rhoN_335 (_ : ℕ) : ℕ := 31
def rhoN_167 (i : ℕ) : ℕ := if i < 79 then rhoN_334 i else rhoN_335 i
def rhoN_83 (i : ℕ) : ℕ := if i < 78 then rhoN_166 i else rhoN_167 i
def rhoN_41 (i : ℕ) : ℕ := if i < 76 then rhoN_82 i else rhoN_83 i
def rhoN_20 (i : ℕ) : ℕ := if i < 72 then rhoN_40 i else rhoN_41 i
def rhoN_336 (_ : ℕ) : ℕ := 28
def rhoN_337 (_ : ℕ) : ℕ := 29
def rhoN_168 (i : ℕ) : ℕ := if i < 81 then rhoN_336 i else rhoN_337 i
def rhoN_338 (_ : ℕ) : ℕ := 15
def rhoN_339 (_ : ℕ) : ℕ := 16
def rhoN_169 (i : ℕ) : ℕ := if i < 83 then rhoN_338 i else rhoN_339 i
def rhoN_84 (i : ℕ) : ℕ := if i < 82 then rhoN_168 i else rhoN_169 i
def rhoN_340 (_ : ℕ) : ℕ := 29
def rhoN_341 (_ : ℕ) : ℕ := 30
def rhoN_170 (i : ℕ) : ℕ := if i < 85 then rhoN_340 i else rhoN_341 i
def rhoN_342 (_ : ℕ) : ℕ := 30
def rhoN_343 (_ : ℕ) : ℕ := 31
def rhoN_171 (i : ℕ) : ℕ := if i < 87 then rhoN_342 i else rhoN_343 i
def rhoN_85 (i : ℕ) : ℕ := if i < 86 then rhoN_170 i else rhoN_171 i
def rhoN_42 (i : ℕ) : ℕ := if i < 84 then rhoN_84 i else rhoN_85 i
def rhoN_344 (_ : ℕ) : ℕ := 27
def rhoN_345 (_ : ℕ) : ℕ := 28
def rhoN_172 (i : ℕ) : ℕ := if i < 89 then rhoN_344 i else rhoN_345 i
def rhoN_346 (_ : ℕ) : ℕ := 14
def rhoN_347 (_ : ℕ) : ℕ := 15
def rhoN_173 (i : ℕ) : ℕ := if i < 91 then rhoN_346 i else rhoN_347 i
def rhoN_86 (i : ℕ) : ℕ := if i < 90 then rhoN_172 i else rhoN_173 i
def rhoN_348 (_ : ℕ) : ℕ := 28
def rhoN_349 (_ : ℕ) : ℕ := 29
def rhoN_174 (i : ℕ) : ℕ := if i < 93 then rhoN_348 i else rhoN_349 i
def rhoN_350 (_ : ℕ) : ℕ := 29
def rhoN_351 (_ : ℕ) : ℕ := 30
def rhoN_175 (i : ℕ) : ℕ := if i < 95 then rhoN_350 i else rhoN_351 i
def rhoN_87 (i : ℕ) : ℕ := if i < 94 then rhoN_174 i else rhoN_175 i
def rhoN_43 (i : ℕ) : ℕ := if i < 92 then rhoN_86 i else rhoN_87 i
def rhoN_21 (i : ℕ) : ℕ := if i < 88 then rhoN_42 i else rhoN_43 i
def rhoN_10 (i : ℕ) : ℕ := if i < 80 then rhoN_20 i else rhoN_21 i
def rhoN_352 (_ : ℕ) : ℕ := 50
def rhoN_353 (_ : ℕ) : ℕ := 29
def rhoN_176 (i : ℕ) : ℕ := if i < 97 then rhoN_352 i else rhoN_353 i
def rhoN_354 (_ : ℕ) : ℕ := 49
def rhoN_355 (_ : ℕ) : ℕ := 28
def rhoN_177 (i : ℕ) : ℕ := if i < 99 then rhoN_354 i else rhoN_355 i
def rhoN_88 (i : ℕ) : ℕ := if i < 98 then rhoN_176 i else rhoN_177 i
def rhoN_356 (_ : ℕ) : ℕ := 35
def rhoN_357 (_ : ℕ) : ℕ := 30
def rhoN_178 (i : ℕ) : ℕ := if i < 101 then rhoN_356 i else rhoN_357 i
def rhoN_358 (_ : ℕ) : ℕ := 48
def rhoN_359 (_ : ℕ) : ℕ := 43
def rhoN_179 (i : ℕ) : ℕ := if i < 103 then rhoN_358 i else rhoN_359 i
def rhoN_89 (i : ℕ) : ℕ := if i < 102 then rhoN_178 i else rhoN_179 i
def rhoN_44 (i : ℕ) : ℕ := if i < 100 then rhoN_88 i else rhoN_89 i
def rhoN_360 (_ : ℕ) : ℕ := 33
def rhoN_361 (_ : ℕ) : ℕ := 28
def rhoN_180 (i : ℕ) : ℕ := if i < 105 then rhoN_360 i else rhoN_361 i
def rhoN_362 (_ : ℕ) : ℕ := 32
def rhoN_363 (_ : ℕ) : ℕ := 27
def rhoN_181 (i : ℕ) : ℕ := if i < 107 then rhoN_362 i else rhoN_363 i
def rhoN_90 (i : ℕ) : ℕ := if i < 106 then rhoN_180 i else rhoN_181 i
def rhoN_364 (_ : ℕ) : ℕ := 34
def rhoN_365 (_ : ℕ) : ℕ := 29
def rhoN_182 (i : ℕ) : ℕ := if i < 109 then rhoN_364 i else rhoN_365 i
def rhoN_366 (_ : ℕ) : ℕ := 47
def rhoN_367 (_ : ℕ) : ℕ := 42
def rhoN_183 (i : ℕ) : ℕ := if i < 111 then rhoN_366 i else rhoN_367 i
def rhoN_91 (i : ℕ) : ℕ := if i < 110 then rhoN_182 i else rhoN_183 i
def rhoN_45 (i : ℕ) : ℕ := if i < 108 then rhoN_90 i else rhoN_91 i
def rhoN_22 (i : ℕ) : ℕ := if i < 104 then rhoN_44 i else rhoN_45 i
def rhoN_368 (_ : ℕ) : ℕ := 27
def rhoN_369 (_ : ℕ) : ℕ := 28
def rhoN_184 (i : ℕ) : ℕ := if i < 113 then rhoN_368 i else rhoN_369 i
def rhoN_370 (_ : ℕ) : ℕ := 26
def rhoN_371 (_ : ℕ) : ℕ := 27
def rhoN_185 (i : ℕ) : ℕ := if i < 115 then rhoN_370 i else rhoN_371 i
def rhoN_92 (i : ℕ) : ℕ := if i < 114 then rhoN_184 i else rhoN_185 i
def rhoN_372 (_ : ℕ) : ℕ := 28
def rhoN_373 (_ : ℕ) : ℕ := 29
def rhoN_186 (i : ℕ) : ℕ := if i < 117 then rhoN_372 i else rhoN_373 i
def rhoN_374 (_ : ℕ) : ℕ := 41
def rhoN_375 (_ : ℕ) : ℕ := 42
def rhoN_187 (i : ℕ) : ℕ := if i < 119 then rhoN_374 i else rhoN_375 i
def rhoN_93 (i : ℕ) : ℕ := if i < 118 then rhoN_186 i else rhoN_187 i
def rhoN_46 (i : ℕ) : ℕ := if i < 116 then rhoN_92 i else rhoN_93 i
def rhoN_376 (_ : ℕ) : ℕ := 26
def rhoN_377 (_ : ℕ) : ℕ := 27
def rhoN_188 (i : ℕ) : ℕ := if i < 121 then rhoN_376 i else rhoN_377 i
def rhoN_378 (_ : ℕ) : ℕ := 25
def rhoN_379 (_ : ℕ) : ℕ := 26
def rhoN_189 (i : ℕ) : ℕ := if i < 123 then rhoN_378 i else rhoN_379 i
def rhoN_94 (i : ℕ) : ℕ := if i < 122 then rhoN_188 i else rhoN_189 i
def rhoN_380 (_ : ℕ) : ℕ := 27
def rhoN_381 (_ : ℕ) : ℕ := 28
def rhoN_190 (i : ℕ) : ℕ := if i < 125 then rhoN_380 i else rhoN_381 i
def rhoN_382 (_ : ℕ) : ℕ := 40
def rhoN_383 (_ : ℕ) : ℕ := 41
def rhoN_191 (i : ℕ) : ℕ := if i < 127 then rhoN_382 i else rhoN_383 i
def rhoN_95 (i : ℕ) : ℕ := if i < 126 then rhoN_190 i else rhoN_191 i
def rhoN_47 (i : ℕ) : ℕ := if i < 124 then rhoN_94 i else rhoN_95 i
def rhoN_23 (i : ℕ) : ℕ := if i < 120 then rhoN_46 i else rhoN_47 i
def rhoN_11 (i : ℕ) : ℕ := if i < 112 then rhoN_22 i else rhoN_23 i
def rhoN_5 (i : ℕ) : ℕ := if i < 96 then rhoN_10 i else rhoN_11 i
def rhoN_2 (i : ℕ) : ℕ := if i < 64 then rhoN_4 i else rhoN_5 i
def rhoN_384 (_ : ℕ) : ℕ := 33
def rhoN_385 (_ : ℕ) : ℕ := 32
def rhoN_192 (i : ℕ) : ℕ := if i < 129 then rhoN_384 i else rhoN_385 i
def rhoN_386 (_ : ℕ) : ℕ := 20
def rhoN_387 (_ : ℕ) : ℕ := 19
def rhoN_193 (i : ℕ) : ℕ := if i < 131 then rhoN_386 i else rhoN_387 i
def rhoN_96 (i : ℕ) : ℕ := if i < 130 then rhoN_192 i else rhoN_193 i
def rhoN_388 (_ : ℕ) : ℕ := 34
def rhoN_389 (_ : ℕ) : ℕ := 33
def rhoN_194 (i : ℕ) : ℕ := if i < 133 then rhoN_388 i else rhoN_389 i
def rhoN_390 (_ : ℕ) : ℕ := 35
def rhoN_391 (_ : ℕ) : ℕ := 34
def rhoN_195 (i : ℕ) : ℕ := if i < 135 then rhoN_390 i else rhoN_391 i
def rhoN_97 (i : ℕ) : ℕ := if i < 134 then rhoN_194 i else rhoN_195 i
def rhoN_48 (i : ℕ) : ℕ := if i < 132 then rhoN_96 i else rhoN_97 i
def rhoN_392 (_ : ℕ) : ℕ := 34
def rhoN_393 (_ : ℕ) : ℕ := 33
def rhoN_196 (i : ℕ) : ℕ := if i < 137 then rhoN_392 i else rhoN_393 i
def rhoN_394 (_ : ℕ) : ℕ := 21
def rhoN_395 (_ : ℕ) : ℕ := 20
def rhoN_197 (i : ℕ) : ℕ := if i < 139 then rhoN_394 i else rhoN_395 i
def rhoN_98 (i : ℕ) : ℕ := if i < 138 then rhoN_196 i else rhoN_197 i
def rhoN_396 (_ : ℕ) : ℕ := 35
def rhoN_397 (_ : ℕ) : ℕ := 34
def rhoN_198 (i : ℕ) : ℕ := if i < 141 then rhoN_396 i else rhoN_397 i
def rhoN_398 (_ : ℕ) : ℕ := 36
def rhoN_399 (_ : ℕ) : ℕ := 35
def rhoN_199 (i : ℕ) : ℕ := if i < 143 then rhoN_398 i else rhoN_399 i
def rhoN_99 (i : ℕ) : ℕ := if i < 142 then rhoN_198 i else rhoN_199 i
def rhoN_49 (i : ℕ) : ℕ := if i < 140 then rhoN_98 i else rhoN_99 i
def rhoN_24 (i : ℕ) : ℕ := if i < 136 then rhoN_48 i else rhoN_49 i
def rhoN_400 (_ : ℕ) : ℕ := 34
def rhoN_401 (_ : ℕ) : ℕ := 39
def rhoN_200 (i : ℕ) : ℕ := if i < 145 then rhoN_400 i else rhoN_401 i
def rhoN_402 (_ : ℕ) : ℕ := 21
def rhoN_403 (_ : ℕ) : ℕ := 26
def rhoN_201 (i : ℕ) : ℕ := if i < 147 then rhoN_402 i else rhoN_403 i
def rhoN_100 (i : ℕ) : ℕ := if i < 146 then rhoN_200 i else rhoN_201 i
def rhoN_404 (_ : ℕ) : ℕ := 35
def rhoN_405 (_ : ℕ) : ℕ := 40
def rhoN_202 (i : ℕ) : ℕ := if i < 149 then rhoN_404 i else rhoN_405 i
def rhoN_406 (_ : ℕ) : ℕ := 36
def rhoN_407 (_ : ℕ) : ℕ := 41
def rhoN_203 (i : ℕ) : ℕ := if i < 151 then rhoN_406 i else rhoN_407 i
def rhoN_101 (i : ℕ) : ℕ := if i < 150 then rhoN_202 i else rhoN_203 i
def rhoN_50 (i : ℕ) : ℕ := if i < 148 then rhoN_100 i else rhoN_101 i
def rhoN_408 (_ : ℕ) : ℕ := 35
def rhoN_409 (_ : ℕ) : ℕ := 40
def rhoN_204 (i : ℕ) : ℕ := if i < 153 then rhoN_408 i else rhoN_409 i
def rhoN_410 (_ : ℕ) : ℕ := 22
def rhoN_411 (_ : ℕ) : ℕ := 27
def rhoN_205 (i : ℕ) : ℕ := if i < 155 then rhoN_410 i else rhoN_411 i
def rhoN_102 (i : ℕ) : ℕ := if i < 154 then rhoN_204 i else rhoN_205 i
def rhoN_412 (_ : ℕ) : ℕ := 36
def rhoN_413 (_ : ℕ) : ℕ := 41
def rhoN_206 (i : ℕ) : ℕ := if i < 157 then rhoN_412 i else rhoN_413 i
def rhoN_414 (_ : ℕ) : ℕ := 37
def rhoN_415 (_ : ℕ) : ℕ := 42
def rhoN_207 (i : ℕ) : ℕ := if i < 159 then rhoN_414 i else rhoN_415 i
def rhoN_103 (i : ℕ) : ℕ := if i < 158 then rhoN_206 i else rhoN_207 i
def rhoN_51 (i : ℕ) : ℕ := if i < 156 then rhoN_102 i else rhoN_103 i
def rhoN_25 (i : ℕ) : ℕ := if i < 152 then rhoN_50 i else rhoN_51 i
def rhoN_12 (i : ℕ) : ℕ := if i < 144 then rhoN_24 i else rhoN_25 i
def rhoN_416 (_ : ℕ) : ℕ := 22
def rhoN_417 (_ : ℕ) : ℕ := 21
def rhoN_208 (i : ℕ) : ℕ := if i < 161 then rhoN_416 i else rhoN_417 i
def rhoN_418 (_ : ℕ) : ℕ := 21
def rhoN_419 (_ : ℕ) : ℕ := 20
def rhoN_209 (i : ℕ) : ℕ := if i < 163 then rhoN_418 i else rhoN_419 i
def rhoN_104 (i : ℕ) : ℕ := if i < 162 then rhoN_208 i else rhoN_209 i
def rhoN_420 (_ : ℕ) : ℕ := 7
def rhoN_421 (_ : ℕ) : ℕ := 6
def rhoN_210 (i : ℕ) : ℕ := if i < 165 then rhoN_420 i else rhoN_421 i
def rhoN_422 (_ : ℕ) : ℕ := 36
def rhoN_423 (_ : ℕ) : ℕ := 35
def rhoN_211 (i : ℕ) : ℕ := if i < 167 then rhoN_422 i else rhoN_423 i
def rhoN_105 (i : ℕ) : ℕ := if i < 166 then rhoN_210 i else rhoN_211 i
def rhoN_52 (i : ℕ) : ℕ := if i < 164 then rhoN_104 i else rhoN_105 i
def rhoN_424 (_ : ℕ) : ℕ := 23
def rhoN_425 (_ : ℕ) : ℕ := 22
def rhoN_212 (i : ℕ) : ℕ := if i < 169 then rhoN_424 i else rhoN_425 i
def rhoN_426 (_ : ℕ) : ℕ := 22
def rhoN_427 (_ : ℕ) : ℕ := 21
def rhoN_213 (i : ℕ) : ℕ := if i < 171 then rhoN_426 i else rhoN_427 i
def rhoN_106 (i : ℕ) : ℕ := if i < 170 then rhoN_212 i else rhoN_213 i
def rhoN_428 (_ : ℕ) : ℕ := 24
def rhoN_429 (_ : ℕ) : ℕ := 23
def rhoN_214 (i : ℕ) : ℕ := if i < 173 then rhoN_428 i else rhoN_429 i
def rhoN_430 (_ : ℕ) : ℕ := 37
def rhoN_431 (_ : ℕ) : ℕ := 36
def rhoN_215 (i : ℕ) : ℕ := if i < 175 then rhoN_430 i else rhoN_431 i
def rhoN_107 (i : ℕ) : ℕ := if i < 174 then rhoN_214 i else rhoN_215 i
def rhoN_53 (i : ℕ) : ℕ := if i < 172 then rhoN_106 i else rhoN_107 i
def rhoN_26 (i : ℕ) : ℕ := if i < 168 then rhoN_52 i else rhoN_53 i
def rhoN_432 (_ : ℕ) : ℕ := 23
def rhoN_433 (_ : ℕ) : ℕ := 28
def rhoN_216 (i : ℕ) : ℕ := if i < 177 then rhoN_432 i else rhoN_433 i
def rhoN_434 (_ : ℕ) : ℕ := 22
def rhoN_435 (_ : ℕ) : ℕ := 27
def rhoN_217 (i : ℕ) : ℕ := if i < 179 then rhoN_434 i else rhoN_435 i
def rhoN_108 (i : ℕ) : ℕ := if i < 178 then rhoN_216 i else rhoN_217 i
def rhoN_436 (_ : ℕ) : ℕ := 8
def rhoN_437 (_ : ℕ) : ℕ := 29
def rhoN_218 (i : ℕ) : ℕ := if i < 181 then rhoN_436 i else rhoN_437 i
def rhoN_438 (_ : ℕ) : ℕ := 37
def rhoN_439 (_ : ℕ) : ℕ := 42
def rhoN_219 (i : ℕ) : ℕ := if i < 183 then rhoN_438 i else rhoN_439 i
def rhoN_109 (i : ℕ) : ℕ := if i < 182 then rhoN_218 i else rhoN_219 i
def rhoN_54 (i : ℕ) : ℕ := if i < 180 then rhoN_108 i else rhoN_109 i
def rhoN_440 (_ : ℕ) : ℕ := 24
def rhoN_441 (_ : ℕ) : ℕ := 29
def rhoN_220 (i : ℕ) : ℕ := if i < 185 then rhoN_440 i else rhoN_441 i
def rhoN_442 (_ : ℕ) : ℕ := 23
def rhoN_443 (_ : ℕ) : ℕ := 28
def rhoN_221 (i : ℕ) : ℕ := if i < 187 then rhoN_442 i else rhoN_443 i
def rhoN_110 (i : ℕ) : ℕ := if i < 186 then rhoN_220 i else rhoN_221 i
def rhoN_444 (_ : ℕ) : ℕ := 25
def rhoN_445 (_ : ℕ) : ℕ := 30
def rhoN_222 (i : ℕ) : ℕ := if i < 189 then rhoN_444 i else rhoN_445 i
def rhoN_446 (_ : ℕ) : ℕ := 38
def rhoN_447 (_ : ℕ) : ℕ := 43
def rhoN_223 (i : ℕ) : ℕ := if i < 191 then rhoN_446 i else rhoN_447 i
def rhoN_111 (i : ℕ) : ℕ := if i < 190 then rhoN_222 i else rhoN_223 i
def rhoN_55 (i : ℕ) : ℕ := if i < 188 then rhoN_110 i else rhoN_111 i
def rhoN_27 (i : ℕ) : ℕ := if i < 184 then rhoN_54 i else rhoN_55 i
def rhoN_13 (i : ℕ) : ℕ := if i < 176 then rhoN_26 i else rhoN_27 i
def rhoN_6 (i : ℕ) : ℕ := if i < 160 then rhoN_12 i else rhoN_13 i
def rhoN_448 (_ : ℕ) : ℕ := 32
def rhoN_449 (_ : ℕ) : ℕ := 31
def rhoN_224 (i : ℕ) : ℕ := if i < 193 then rhoN_448 i else rhoN_449 i
def rhoN_450 (_ : ℕ) : ℕ := 19
def rhoN_451 (_ : ℕ) : ℕ := 18
def rhoN_225 (i : ℕ) : ℕ := if i < 195 then rhoN_450 i else rhoN_451 i
def rhoN_112 (i : ℕ) : ℕ := if i < 194 then rhoN_224 i else rhoN_225 i
def rhoN_452 (_ : ℕ) : ℕ := 33
def rhoN_453 (_ : ℕ) : ℕ := 32
def rhoN_226 (i : ℕ) : ℕ := if i < 197 then rhoN_452 i else rhoN_453 i
def rhoN_454 (_ : ℕ) : ℕ := 34
def rhoN_455 (_ : ℕ) : ℕ := 33
def rhoN_227 (i : ℕ) : ℕ := if i < 199 then rhoN_454 i else rhoN_455 i
def rhoN_113 (i : ℕ) : ℕ := if i < 198 then rhoN_226 i else rhoN_227 i
def rhoN_56 (i : ℕ) : ℕ := if i < 196 then rhoN_112 i else rhoN_113 i
def rhoN_456 (_ : ℕ) : ℕ := 33
def rhoN_457 (_ : ℕ) : ℕ := 32
def rhoN_228 (i : ℕ) : ℕ := if i < 201 then rhoN_456 i else rhoN_457 i
def rhoN_458 (_ : ℕ) : ℕ := 20
def rhoN_459 (_ : ℕ) : ℕ := 19
def rhoN_229 (i : ℕ) : ℕ := if i < 203 then rhoN_458 i else rhoN_459 i
def rhoN_114 (i : ℕ) : ℕ := if i < 202 then rhoN_228 i else rhoN_229 i
def rhoN_460 (_ : ℕ) : ℕ := 34
def rhoN_461 (_ : ℕ) : ℕ := 33
def rhoN_230 (i : ℕ) : ℕ := if i < 205 then rhoN_460 i else rhoN_461 i
def rhoN_462 (_ : ℕ) : ℕ := 35
def rhoN_463 (_ : ℕ) : ℕ := 34
def rhoN_231 (i : ℕ) : ℕ := if i < 207 then rhoN_462 i else rhoN_463 i
def rhoN_115 (i : ℕ) : ℕ := if i < 206 then rhoN_230 i else rhoN_231 i
def rhoN_57 (i : ℕ) : ℕ := if i < 204 then rhoN_114 i else rhoN_115 i
def rhoN_28 (i : ℕ) : ℕ := if i < 200 then rhoN_56 i else rhoN_57 i
def rhoN_464 (_ : ℕ) : ℕ := 25
def rhoN_465 (_ : ℕ) : ℕ := 30
def rhoN_232 (i : ℕ) : ℕ := if i < 209 then rhoN_464 i else rhoN_465 i
def rhoN_466 (_ : ℕ) : ℕ := 12
def rhoN_467 (_ : ℕ) : ℕ := 17
def rhoN_233 (i : ℕ) : ℕ := if i < 211 then rhoN_466 i else rhoN_467 i
def rhoN_116 (i : ℕ) : ℕ := if i < 210 then rhoN_232 i else rhoN_233 i
def rhoN_468 (_ : ℕ) : ℕ := 10
def rhoN_469 (_ : ℕ) : ℕ := 31
def rhoN_234 (i : ℕ) : ℕ := if i < 213 then rhoN_468 i else rhoN_469 i
def rhoN_470 (_ : ℕ) : ℕ := 11
def rhoN_471 (_ : ℕ) : ℕ := 32
def rhoN_235 (i : ℕ) : ℕ := if i < 215 then rhoN_470 i else rhoN_471 i
def rhoN_117 (i : ℕ) : ℕ := if i < 214 then rhoN_234 i else rhoN_235 i
def rhoN_58 (i : ℕ) : ℕ := if i < 212 then rhoN_116 i else rhoN_117 i
def rhoN_472 (_ : ℕ) : ℕ := 26
def rhoN_473 (_ : ℕ) : ℕ := 31
def rhoN_236 (i : ℕ) : ℕ := if i < 217 then rhoN_472 i else rhoN_473 i
def rhoN_474 (_ : ℕ) : ℕ := 13
def rhoN_475 (_ : ℕ) : ℕ := 18
def rhoN_237 (i : ℕ) : ℕ := if i < 219 then rhoN_474 i else rhoN_475 i
def rhoN_118 (i : ℕ) : ℕ := if i < 218 then rhoN_236 i else rhoN_237 i
def rhoN_476 (_ : ℕ) : ℕ := 27
def rhoN_477 (_ : ℕ) : ℕ := 32
def rhoN_238 (i : ℕ) : ℕ := if i < 221 then rhoN_476 i else rhoN_477 i
def rhoN_478 (_ : ℕ) : ℕ := 28
def rhoN_479 (_ : ℕ) : ℕ := 33
def rhoN_239 (i : ℕ) : ℕ := if i < 223 then rhoN_478 i else rhoN_479 i
def rhoN_119 (i : ℕ) : ℕ := if i < 222 then rhoN_238 i else rhoN_239 i
def rhoN_59 (i : ℕ) : ℕ := if i < 220 then rhoN_118 i else rhoN_119 i
def rhoN_29 (i : ℕ) : ℕ := if i < 216 then rhoN_58 i else rhoN_59 i
def rhoN_14 (i : ℕ) : ℕ := if i < 208 then rhoN_28 i else rhoN_29 i
def rhoN_480 (_ : ℕ) : ℕ := 31
def rhoN_481 (_ : ℕ) : ℕ := 30
def rhoN_240 (i : ℕ) : ℕ := if i < 225 then rhoN_480 i else rhoN_481 i
def rhoN_482 (_ : ℕ) : ℕ := 30
def rhoN_483 (_ : ℕ) : ℕ := 29
def rhoN_241 (i : ℕ) : ℕ := if i < 227 then rhoN_482 i else rhoN_483 i
def rhoN_120 (i : ℕ) : ℕ := if i < 226 then rhoN_240 i else rhoN_241 i
def rhoN_484 (_ : ℕ) : ℕ := 32
def rhoN_485 (_ : ℕ) : ℕ := 31
def rhoN_242 (i : ℕ) : ℕ := if i < 229 then rhoN_484 i else rhoN_485 i
def rhoN_486 (_ : ℕ) : ℕ := 45
def rhoN_487 (_ : ℕ) : ℕ := 44
def rhoN_243 (i : ℕ) : ℕ := if i < 231 then rhoN_486 i else rhoN_487 i
def rhoN_121 (i : ℕ) : ℕ := if i < 230 then rhoN_242 i else rhoN_243 i
def rhoN_60 (i : ℕ) : ℕ := if i < 228 then rhoN_120 i else rhoN_121 i
def rhoN_488 (_ : ℕ) : ℕ := 32
def rhoN_489 (_ : ℕ) : ℕ := 31
def rhoN_244 (i : ℕ) : ℕ := if i < 233 then rhoN_488 i else rhoN_489 i
def rhoN_490 (_ : ℕ) : ℕ := 31
def rhoN_491 (_ : ℕ) : ℕ := 30
def rhoN_245 (i : ℕ) : ℕ := if i < 235 then rhoN_490 i else rhoN_491 i
def rhoN_122 (i : ℕ) : ℕ := if i < 234 then rhoN_244 i else rhoN_245 i
def rhoN_492 (_ : ℕ) : ℕ := 33
def rhoN_493 (_ : ℕ) : ℕ := 32
def rhoN_246 (i : ℕ) : ℕ := if i < 237 then rhoN_492 i else rhoN_493 i
def rhoN_494 (_ : ℕ) : ℕ := 46
def rhoN_495 (_ : ℕ) : ℕ := 45
def rhoN_247 (i : ℕ) : ℕ := if i < 239 then rhoN_494 i else rhoN_495 i
def rhoN_123 (i : ℕ) : ℕ := if i < 238 then rhoN_246 i else rhoN_247 i
def rhoN_61 (i : ℕ) : ℕ := if i < 236 then rhoN_122 i else rhoN_123 i
def rhoN_30 (i : ℕ) : ℕ := if i < 232 then rhoN_60 i else rhoN_61 i
def rhoN_496 (_ : ℕ) : ℕ := 24
def rhoN_497 (_ : ℕ) : ℕ := 29
def rhoN_248 (i : ℕ) : ℕ := if i < 241 then rhoN_496 i else rhoN_497 i
def rhoN_498 (_ : ℕ) : ℕ := 23
def rhoN_499 (_ : ℕ) : ℕ := 28
def rhoN_249 (i : ℕ) : ℕ := if i < 243 then rhoN_498 i else rhoN_499 i
def rhoN_124 (i : ℕ) : ℕ := if i < 242 then rhoN_248 i else rhoN_249 i
def rhoN_500 (_ : ℕ) : ℕ := 9
def rhoN_501 (_ : ℕ) : ℕ := 30
def rhoN_250 (i : ℕ) : ℕ := if i < 245 then rhoN_500 i else rhoN_501 i
def rhoN_502 (_ : ℕ) : ℕ := 38
def rhoN_503 (_ : ℕ) : ℕ := 43
def rhoN_251 (i : ℕ) : ℕ := if i < 247 then rhoN_502 i else rhoN_503 i
def rhoN_125 (i : ℕ) : ℕ := if i < 246 then rhoN_250 i else rhoN_251 i
def rhoN_62 (i : ℕ) : ℕ := if i < 244 then rhoN_124 i else rhoN_125 i
def rhoN_504 (_ : ℕ) : ℕ := 25
def rhoN_505 (_ : ℕ) : ℕ := 30
def rhoN_252 (i : ℕ) : ℕ := if i < 249 then rhoN_504 i else rhoN_505 i
def rhoN_506 (_ : ℕ) : ℕ := 24
def rhoN_507 (_ : ℕ) : ℕ := 29
def rhoN_253 (i : ℕ) : ℕ := if i < 251 then rhoN_506 i else rhoN_507 i
def rhoN_126 (i : ℕ) : ℕ := if i < 250 then rhoN_252 i else rhoN_253 i
def rhoN_508 (_ : ℕ) : ℕ := 26
def rhoN_509 (_ : ℕ) : ℕ := 31
def rhoN_254 (i : ℕ) : ℕ := if i < 253 then rhoN_508 i else rhoN_509 i
def rhoN_510 (_ : ℕ) : ℕ := 39
def rhoN_511 (_ : ℕ) : ℕ := 44
def rhoN_255 (i : ℕ) : ℕ := if i < 255 then rhoN_510 i else rhoN_511 i
def rhoN_127 (i : ℕ) : ℕ := if i < 254 then rhoN_254 i else rhoN_255 i
def rhoN_63 (i : ℕ) : ℕ := if i < 252 then rhoN_126 i else rhoN_127 i
def rhoN_31 (i : ℕ) : ℕ := if i < 248 then rhoN_62 i else rhoN_63 i
def rhoN_15 (i : ℕ) : ℕ := if i < 240 then rhoN_30 i else rhoN_31 i
def rhoN_7 (i : ℕ) : ℕ := if i < 224 then rhoN_14 i else rhoN_15 i
def rhoN_3 (i : ℕ) : ℕ := if i < 192 then rhoN_6 i else rhoN_7 i
def rhoN_1 (i : ℕ) : ℕ := if i < 128 then rhoN_2 i else rhoN_3 i

def rho (i : Fin 256) : ℕ := rhoN_1 (i : ℕ)

theorem rho_init : rho (enc T.init) = 52 := by decide

theorem rho_goal : ∀ s : State (Fin 8), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step_0 : ∀ s : State (Fin 8),
    s.Sat (⟨0, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, false⟩, ⟨4, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_1 : ∀ s : State (Fin 8),
    s.Sat (⟨0, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, false⟩, ⟨7, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_2 : ∀ s : State (Fin 8),
    s.Sat (⟨0, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, true⟩, ⟨4, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_3 : ∀ s : State (Fin 8),
    s.Sat (⟨0, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨0, true⟩, ⟨7, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_4 : ∀ s : State (Fin 8),
    s.Sat (⟨1, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, false⟩, ⟨2, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_5 : ∀ s : State (Fin 8),
    s.Sat (⟨1, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, false⟩, ⟨5, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_6 : ∀ s : State (Fin 8),
    s.Sat (⟨1, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨1, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_7 : ∀ s : State (Fin 8),
    s.Sat (⟨1, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨1, true⟩, ⟨2, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_8 : ∀ s : State (Fin 8),
    s.Sat (⟨2, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, false⟩, ⟨1, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_9 : ∀ s : State (Fin 8),
    s.Sat (⟨2, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, false⟩, ⟨3, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_10 : ∀ s : State (Fin 8),
    s.Sat (⟨2, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨1, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_11 : ∀ s : State (Fin 8),
    s.Sat (⟨2, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨2, true⟩, ⟨3, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_12 : ∀ s : State (Fin 8),
    s.Sat (⟨3, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, false⟩, ⟨3, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_13 : ∀ s : State (Fin 8),
    s.Sat (⟨3, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, false⟩, ⟨7, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_14 : ∀ s : State (Fin 8),
    s.Sat (⟨3, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨3, true⟩, ⟨7, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_15 : ∀ s : State (Fin 8),
    s.Sat (⟨4, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨0, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_16 : ∀ s : State (Fin 8),
    s.Sat (⟨4, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨4, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_17 : ∀ s : State (Fin 8),
    s.Sat (⟨4, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, false⟩, ⟨6, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_18 : ∀ s : State (Fin 8),
    s.Sat (⟨4, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨3, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_19 : ∀ s : State (Fin 8),
    s.Sat (⟨4, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨4, true⟩, ⟨6, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_20 : ∀ s : State (Fin 8),
    s.Sat (⟨5, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, false⟩, ⟨1, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_21 : ∀ s : State (Fin 8),
    s.Sat (⟨5, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, true⟩, ⟨1, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_22 : ∀ s : State (Fin 8),
    s.Sat (⟨5, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, true⟩, ⟨5, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_23 : ∀ s : State (Fin 8),
    s.Sat (⟨5, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨5, true⟩, ⟨6, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_24 : ∀ s : State (Fin 8),
    s.Sat (⟨6, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, false⟩, ⟨5, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_25 : ∀ s : State (Fin 8),
    s.Sat (⟨6, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨6, true⟩, ⟨5, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_26 : ∀ s : State (Fin 8),
    s.Sat (⟨7, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, false⟩, ⟨0, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_27 : ∀ s : State (Fin 8),
    s.Sat (⟨7, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, false⟩, ⟨3, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_28 : ∀ s : State (Fin 8),
    s.Sat (⟨7, false⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, false⟩, ⟨7, false⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_29 : ∀ s : State (Fin 8),
    s.Sat (⟨7, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, true⟩, ⟨0, true⟩⟩ : Action (Fin 8)))) := by decide

theorem rho_step_30 : ∀ s : State (Fin 8),
    s.Sat (⟨7, true⟩ : Lit (Fin 8)) →
    rho (enc s) ≤ 1 + rho (enc (step s (⟨⟨7, true⟩, ⟨7, true⟩⟩ : Action (Fin 8)))) := by decide

theorem mem_actL : ∀ a : Action (Fin 8), a ∈ actL ↔
    a = (⟨⟨0, false⟩, ⟨4, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨0, false⟩, ⟨7, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨0, true⟩, ⟨4, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨0, true⟩, ⟨7, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨1, false⟩, ⟨2, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨1, false⟩, ⟨5, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨1, true⟩, ⟨1, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨1, true⟩, ⟨2, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨2, false⟩, ⟨1, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨2, false⟩, ⟨3, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨2, true⟩, ⟨1, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨2, true⟩, ⟨3, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨3, false⟩, ⟨3, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨3, false⟩, ⟨7, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨3, true⟩, ⟨7, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨4, false⟩, ⟨0, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨4, false⟩, ⟨4, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨4, false⟩, ⟨6, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨4, true⟩, ⟨3, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨4, true⟩, ⟨6, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨5, false⟩, ⟨1, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨5, true⟩, ⟨1, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨5, true⟩, ⟨5, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨5, true⟩, ⟨6, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨6, false⟩, ⟨5, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨6, true⟩, ⟨5, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨7, false⟩, ⟨0, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨7, false⟩, ⟨3, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨7, false⟩, ⟨7, false⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨7, true⟩, ⟨0, true⟩⟩ : Action (Fin 8)) ∨
    a = (⟨⟨7, true⟩, ⟨7, true⟩⟩ : Action (Fin 8)) := by
  intro a; simp [actL]

theorem rho_step : ∀ (s : State (Fin 8)) (a : Action (Fin 8)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by
  intro s a ha hp
  rw [mem_actL] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- The potential induction for the length. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 8)) (π : List (Action (Fin 8))), T.Valid s π →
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

/-- An explicit `52`-step plan. -/
def plan : List (Action (Fin 8)) := [
  ⟨⟨4, false⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, false⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨4, true⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨7, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨3, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, false⟩, ⟨6, true⟩⟩,
  ⟨⟨7, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨4, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨5, false⟩, ⟨1, false⟩⟩,
  ⟨⟨6, true⟩, ⟨5, true⟩⟩,
  ⟨⟨4, true⟩, ⟨6, false⟩⟩,
  ⟨⟨0, false⟩, ⟨4, false⟩⟩,
  ⟨⟨7, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨5, true⟩, ⟨1, true⟩⟩,
  ⟨⟨6, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, false⟩, ⟨6, true⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 52 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 52 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 52 ≤ minLen T := by
  obtain ⟨π, hsol, _hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 52` on `8` variables.** -/
theorem T_minLen : minLen T = 52 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 8 := by decide

/-! ### `T` is single-`D`-SCC (`SCCRed.OneClass`)

`D` has no Hamiltonian cycle, so we exhibit a DEP-edge path `u -> 0` and `0 -> v` for every
variable `u`, `v`: then `u -> 0 -> v` is a `DepReach`.  The `11` edge lemmas below are the
`D`-edges used; each is one action of `actL` (`by decide`).
-/

theorem edge_0_4 : ACap.Dep T 0 4 := ⟨⟨⟨0, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_0_7 : ACap.Dep T 0 7 := ⟨⟨⟨0, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_1_2 : ACap.Dep T 1 2 := ⟨⟨⟨1, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_2_3 : ACap.Dep T 2 3 := ⟨⟨⟨2, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_3_7 : ACap.Dep T 3 7 := ⟨⟨⟨3, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_0 : ACap.Dep T 4 0 := ⟨⟨⟨4, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_3 : ACap.Dep T 4 3 := ⟨⟨⟨4, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_4_6 : ACap.Dep T 4 6 := ⟨⟨⟨4, false⟩, ⟨6, true⟩⟩, by decide, rfl, rfl⟩
theorem edge_5_1 : ACap.Dep T 5 1 := ⟨⟨⟨5, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_6_5 : ACap.Dep T 6 5 := ⟨⟨⟨6, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem edge_7_0 : ACap.Dep T 7 0 := ⟨⟨⟨7, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩

theorem reach_to_root : ∀ u : Fin 8, ACap.DepReach T u 0 := by
  intro u
  fin_cases u
  · exact ACap.depReach_refl _ _
  · exact (ACap.dep_single (edge_1_2)).trans ((ACap.dep_single (edge_2_3)).trans ((ACap.dep_single (edge_3_7)).trans (ACap.dep_single (edge_7_0))))
  · exact (ACap.dep_single (edge_2_3)).trans ((ACap.dep_single (edge_3_7)).trans (ACap.dep_single (edge_7_0)))
  · exact (ACap.dep_single (edge_3_7)).trans (ACap.dep_single (edge_7_0))
  · exact ACap.dep_single (edge_4_0)
  · exact (ACap.dep_single (edge_5_1)).trans ((ACap.dep_single (edge_1_2)).trans ((ACap.dep_single (edge_2_3)).trans ((ACap.dep_single (edge_3_7)).trans (ACap.dep_single (edge_7_0)))))
  · exact (ACap.dep_single (edge_6_5)).trans ((ACap.dep_single (edge_5_1)).trans ((ACap.dep_single (edge_1_2)).trans ((ACap.dep_single (edge_2_3)).trans ((ACap.dep_single (edge_3_7)).trans (ACap.dep_single (edge_7_0))))))
  · exact ACap.dep_single (edge_7_0)

theorem reach_from_root : ∀ v : Fin 8, ACap.DepReach T 0 v := by
  intro v
  fin_cases v
  · exact ACap.depReach_refl _ _
  · exact (ACap.dep_single (edge_0_4)).trans ((ACap.dep_single (edge_4_6)).trans ((ACap.dep_single (edge_6_5)).trans (ACap.dep_single (edge_5_1))))
  · exact (ACap.dep_single (edge_0_4)).trans ((ACap.dep_single (edge_4_6)).trans ((ACap.dep_single (edge_6_5)).trans ((ACap.dep_single (edge_5_1)).trans (ACap.dep_single (edge_1_2)))))
  · exact (ACap.dep_single (edge_0_4)).trans (ACap.dep_single (edge_4_3))
  · exact ACap.dep_single (edge_0_4)
  · exact (ACap.dep_single (edge_0_4)).trans ((ACap.dep_single (edge_4_6)).trans (ACap.dep_single (edge_6_5)))
  · exact (ACap.dep_single (edge_0_4)).trans (ACap.dep_single (edge_4_6))
  · exact ACap.dep_single (edge_0_7)

/-- **`T` is in the one open case**: `D` is strongly connected on the effect variables. -/
theorem T_oneClass : SCCRed.OneClass T := by
  intro u _ v _
  exact (reach_to_root u).trans (reach_from_root v)

/-! ### What the instance forces of the run-bound parameter `p`

`SCCRed.minLen_le_of_oneClass` says every solvable single-class task has `minLen <= n * p n`, so
`minLen T = 52` on `8` variables forces `p 8 >= 7` — one more than the structural floor
`p n >= n - 1` (`Strips11.RunParamGround.shortRunBound_ge_succ`) whenever `7 > 8 - 1`.
-/

theorem runBound_at {p : ℕ → ℕ} (h : SCCRed.ShortRunBound p) : 7 ≤ p 8 := by
  have hb := SCCRed.minLen_le_of_oneClass (p := p) h T_oneClass T_solvable
  rw [T_minLen] at hb
  omega

end M8Cert
end Strips11

#print axioms Strips11.M8Cert.T_minLen
#print axioms Strips11.M8Cert.T_oneClass
#print axioms Strips11.M8Cert.runBound_at

#check @Strips11.M8Cert.T_minLen
#check @Strips11.M8Cert.T_oneClass
#check @Strips11.M8Cert.runBound_at
