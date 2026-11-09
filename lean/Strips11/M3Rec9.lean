import Strips11.Bellman
import Strips11.SCCReduction

/-!
  A COUNTEREXAMPLE-HUNT RECORD (swarm `smw93opsu`, member m3, direction 7).

  An explicit `9`-variable STRIPS-1-1 task whose `D` is strongly connected on all nine variables
  (a computed check, not proved here) and whose shortest plan has length exactly `54`.
  All-false start, total goal, 26 actions.

  This is the best value the hunt found inside the frontier class
  (`SCCRed.OneClass`) at `n = 9`, where every certified rung of the tree's ladder
  (`EngCert9`, `minLen = 65`) lies OUTSIDE the class (`M3Hunt.eng9_not_oneClass`).

  Machine-checked here: `T_minLen : minLen T = 54` (a `rho` table of the exact distance to the
  goal state, `decide`-checked initial value, goal value and one-step inequality, plus a
  54-step plan).  Axioms: propext, Classical.choice, Quot.sound.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

namespace Strips11
namespace M3Rec9

open Witness
open Strips11.ACap
open Strips11.SCCRed

local instance : Fintype (Action (Fin 9)) :=
  Fintype.ofEquiv (Lit (Fin 9) × Lit (Fin 9))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The total goal: the far state of the instance. -/
def goalL : List (Lit (Fin 9)) := [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨4, false⟩, ⟨5, false⟩, ⟨6, true⟩, ⟨7, false⟩, ⟨8, true⟩]

/-- The 26 actions. -/
def actL : List (Action (Fin 9)) := [
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨1, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨8, false⟩⟩,
  ⟨⟨1, true⟩, ⟨8, true⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨2, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, false⟩⟩,
  ⟨⟨2, true⟩, ⟨2, true⟩⟩,
  ⟨⟨3, false⟩, ⟨6, false⟩⟩,
  ⟨⟨3, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, false⟩⟩,
  ⟨⟨4, true⟩, ⟨7, true⟩⟩,
  ⟨⟨5, false⟩, ⟨3, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, false⟩, ⟨4, false⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, true⟩⟩,
  ⟨⟨7, false⟩, ⟨2, false⟩⟩,
  ⟨⟨7, true⟩, ⟨2, true⟩⟩,
  ⟨⟨8, false⟩, ⟨1, false⟩⟩,
  ⟨⟨8, false⟩, ⟨5, false⟩⟩,
  ⟨⟨8, false⟩, ⟨8, false⟩⟩,
  ⟨⟨8, true⟩, ⟨3, true⟩⟩
  ]

/-- The task: all-false start, total goal. -/
def T : Task (Fin 9) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 9)) : ℕ := ∑ v : Fin 9, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 9)) : encv s < 512 := by
  have h : ∀ t : State (Fin 9), encv t < 512 := by decide
  exact h s

def enc (s : State (Fin 9)) : Fin 512 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state, as a balanced bit test. -/
def rhoAux (k : ℕ) : ℕ :=
  if k < 512 then (if k < 256 then (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 54 else 37) else (if k < 3 then 53 else 36)) else (if k < 6 then (if k < 5 then 13 else 26) else (if k < 7 then 12 else 25))) else (if k < 12 then (if k < 10 then (if k < 9 then 45 else 28) else (if k < 11 then 44 else 27)) else (if k < 14 then (if k < 13 then 8 else 21) else (if k < 15 then 7 else 20)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 39 else 38) else (if k < 19 then 38 else 37)) else (if k < 22 then (if k < 21 then 14 else 15) else (if k < 23 then 13 else 14))) else (if k < 28 then (if k < 26 then (if k < 25 then 12 else 13) else (if k < 27 then 11 else 12)) else (if k < 30 then (if k < 29 then 9 else 10) else (if k < 31 then 8 else 9))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 13 else 14) else (if k < 35 then 12 else 13)) else (if k < 38 then (if k < 37 then 6 else 11) else (if k < 39 then 5 else 10))) else (if k < 44 then (if k < 42 then (if k < 41 then 44 else 27) else (if k < 43 then 43 else 26)) else (if k < 46 then (if k < 45 then 7 else 20) else (if k < 47 then 6 else 19)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 10 else 11) else (if k < 51 then 9 else 10)) else (if k < 54 then (if k < 53 then 7 else 8) else (if k < 55 then 6 else 7))) else (if k < 60 then (if k < 58 then (if k < 57 then 11 else 12) else (if k < 59 then 10 else 11)) else (if k < 62 then (if k < 61 then 8 else 9) else (if k < 63 then 7 else 8)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 41 else 24) else (if k < 67 then 40 else 23)) else (if k < 70 then (if k < 69 then 4 else 17) else (if k < 71 then 3 else 16))) else (if k < 76 then (if k < 74 then (if k < 73 then 42 else 25) else (if k < 75 then 41 else 24)) else (if k < 78 then (if k < 77 then 5 else 18) else (if k < 79 then 4 else 17)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 40 else 39) else (if k < 83 then 39 else 38)) else (if k < 86 then (if k < 85 then 15 else 16) else (if k < 87 then 14 else 15))) else (if k < 92 then (if k < 90 then (if k < 89 then 41 else 40) else (if k < 91 then 40 else 39)) else (if k < 94 then (if k < 93 then 16 else 17) else (if k < 95 then 15 else 16))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 12 else 13) else (if k < 99 then 11 else 12)) else (if k < 102 then (if k < 101 then 5 else 10) else (if k < 103 then 4 else 9))) else (if k < 108 then (if k < 106 then (if k < 105 then 43 else 26) else (if k < 107 then 42 else 25)) else (if k < 110 then (if k < 109 then 6 else 19) else (if k < 111 then 5 else 18)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 11 else 12) else (if k < 115 then 10 else 11)) else (if k < 118 then (if k < 117 then 8 else 9) else (if k < 119 then 7 else 8))) else (if k < 124 then (if k < 122 then (if k < 121 then 42 else 41) else (if k < 123 then 41 else 40)) else (if k < 126 then (if k < 125 then 17 else 18) else (if k < 127 then 16 else 17))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 41 else 38) else (if k < 131 then 36 else 35)) else (if k < 134 then (if k < 133 then 40 else 39) else (if k < 135 then 35 else 34))) else (if k < 140 then (if k < 138 then (if k < 137 then 32 else 29) else (if k < 139 then 9 else 26)) else (if k < 142 then (if k < 141 then 31 else 30) else (if k < 143 then 8 else 25)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 40 else 39) else (if k < 147 then 37 else 36)) else (if k < 150 then (if k < 149 then 41 else 40) else (if k < 151 then 36 else 35))) else (if k < 156 then (if k < 154 then (if k < 153 then 13 else 14) else (if k < 155 then 10 else 11)) else (if k < 158 then (if k < 157 then 32 else 31) else (if k < 159 then 9 else 10))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 14 else 15) else (if k < 163 then 7 else 12)) else (if k < 166 then (if k < 165 then 15 else 16) else (if k < 167 then 6 else 11))) else (if k < 172 then (if k < 170 then (if k < 169 then 31 else 28) else (if k < 171 then 8 else 25)) else (if k < 174 then (if k < 173 then 30 else 29) else (if k < 175 then 7 else 24)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 11 else 12) else (if k < 179 then 8 else 9)) else (if k < 182 then (if k < 181 then 16 else 17) else (if k < 183 then 7 else 8))) else (if k < 188 then (if k < 186 then (if k < 185 then 12 else 13) else (if k < 187 then 9 else 10)) else (if k < 190 then (if k < 189 then 31 else 30) else (if k < 191 then 8 else 9)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 28 else 25) else (if k < 195 then 5 else 22)) else (if k < 198 then (if k < 197 then 27 else 26) else (if k < 199 then 4 else 21))) else (if k < 204 then (if k < 202 then (if k < 201 then 29 else 26) else (if k < 203 then 6 else 23)) else (if k < 206 then (if k < 205 then 28 else 27) else (if k < 207 then 5 else 22)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 41 else 40) else (if k < 211 then 38 else 37)) else (if k < 214 then (if k < 213 then 42 else 41) else (if k < 215 then 37 else 36))) else (if k < 220 then (if k < 218 then (if k < 217 then 42 else 41) else (if k < 219 then 39 else 38)) else (if k < 222 then (if k < 221 then 43 else 42) else (if k < 223 then 38 else 37))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 13 else 14) else (if k < 227 then 6 else 11)) else (if k < 230 then (if k < 229 then 14 else 15) else (if k < 231 then 5 else 10))) else (if k < 236 then (if k < 234 then (if k < 233 then 30 else 27) else (if k < 235 then 7 else 24)) else (if k < 238 then (if k < 237 then 29 else 28) else (if k < 239 then 6 else 23)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 12 else 13) else (if k < 243 then 9 else 10)) else (if k < 246 then (if k < 245 then 17 else 18) else (if k < 247 then 8 else 9))) else (if k < 252 then (if k < 250 then (if k < 249 then 43 else 42) else (if k < 251 then 40 else 39)) else (if k < 254 then (if k < 253 then 44 else 43) else (if k < 255 then 39 else 38)))))))) else (if k < 384 then (if k < 320 then (if k < 288 then (if k < 272 then (if k < 264 then (if k < 260 then (if k < 258 then (if k < 257 then 47 else 30) else (if k < 259 then 52 else 35)) else (if k < 262 then (if k < 261 then 10 else 23) else (if k < 263 then 11 else 24))) else (if k < 268 then (if k < 266 then (if k < 265 then 46 else 29) else (if k < 267 then 51 else 34)) else (if k < 270 then (if k < 269 then 9 else 22) else (if k < 271 then 10 else 23)))) else (if k < 280 then (if k < 276 then (if k < 274 then (if k < 273 then 14 else 15) else (if k < 275 then 37 else 36)) else (if k < 278 then (if k < 277 then 11 else 12) else (if k < 279 then 12 else 13))) else (if k < 284 then (if k < 282 then (if k < 281 then 13 else 14) else (if k < 283 then 36 else 35)) else (if k < 286 then (if k < 285 then 10 else 11) else (if k < 287 then 11 else 12))))) else (if k < 304 then (if k < 296 then (if k < 292 then (if k < 290 then (if k < 289 then 14 else 15) else (if k < 291 then 23 else 20)) else (if k < 294 then (if k < 293 then 7 else 12) else (if k < 295 then 8 else 13))) else (if k < 300 then (if k < 298 then (if k < 297 then 45 else 28) else (if k < 299 then 50 else 33)) else (if k < 302 then (if k < 301 then 8 else 21) else (if k < 303 then 9 else 22)))) else (if k < 312 then (if k < 308 then (if k < 306 then (if k < 305 then 11 else 12) else (if k < 307 then 20 else 21)) else (if k < 310 then (if k < 309 then 8 else 9) else (if k < 311 then 9 else 10))) else (if k < 316 then (if k < 314 then (if k < 313 then 12 else 13) else (if k < 315 then 35 else 34)) else (if k < 318 then (if k < 317 then 9 else 10) else (if k < 319 then 10 else 11)))))) else (if k < 352 then (if k < 336 then (if k < 328 then (if k < 324 then (if k < 322 then (if k < 321 then 0 else 17) else (if k < 323 then 39 else 22)) else (if k < 326 then (if k < 325 then 1 else 14) else (if k < 327 then 2 else 15))) else (if k < 332 then (if k < 330 then (if k < 329 then 1 else 18) else (if k < 331 then 40 else 23)) else (if k < 334 then (if k < 333 then 2 else 15) else (if k < 335 then 3 else 16)))) else (if k < 344 then (if k < 340 then (if k < 338 then (if k < 337 then 15 else 16) else (if k < 339 then 38 else 37)) else (if k < 342 then (if k < 341 then 12 else 13) else (if k < 343 then 13 else 14))) else (if k < 348 then (if k < 346 then (if k < 345 then 16 else 17) else (if k < 347 then 39 else 38)) else (if k < 350 then (if k < 349 then 13 else 14) else (if k < 351 then 14 else 15))))) else (if k < 368 then (if k < 360 then (if k < 356 then (if k < 354 then (if k < 353 then 13 else 14) else (if k < 355 then 22 else 19)) else (if k < 358 then (if k < 357 then 6 else 11) else (if k < 359 then 7 else 12))) else (if k < 364 then (if k < 362 then (if k < 361 then 44 else 27) else (if k < 363 then 49 else 32)) else (if k < 366 then (if k < 365 then 7 else 20) else (if k < 367 then 8 else 21)))) else (if k < 376 then (if k < 372 then (if k < 370 then (if k < 369 then 12 else 13) else (if k < 371 then 21 else 22)) else (if k < 374 then (if k < 373 then 9 else 10) else (if k < 375 then 10 else 11))) else (if k < 380 then (if k < 378 then (if k < 377 then 43 else 42) else (if k < 379 then 48 else 47)) else (if k < 382 then (if k < 381 then 18 else 19) else (if k < 383 then 19 else 20))))))) else (if k < 448 then (if k < 416 then (if k < 400 then (if k < 392 then (if k < 388 then (if k < 386 then (if k < 385 then 34 else 31) else (if k < 387 then 35 else 34)) else (if k < 390 then (if k < 389 then 33 else 32) else (if k < 391 then 34 else 33))) else (if k < 396 then (if k < 394 then (if k < 393 then 33 else 30) else (if k < 395 then 34 else 33)) else (if k < 398 then (if k < 397 then 32 else 31) else (if k < 399 then 33 else 32)))) else (if k < 408 then (if k < 404 then (if k < 402 then (if k < 401 then 15 else 16) else (if k < 403 then 36 else 35)) else (if k < 406 then (if k < 405 then 34 else 33) else (if k < 407 then 35 else 34))) else (if k < 412 then (if k < 410 then (if k < 409 then 14 else 15) else (if k < 411 then 35 else 34)) else (if k < 414 then (if k < 413 then 33 else 32) else (if k < 415 then 34 else 33))))) else (if k < 432 then (if k < 424 then (if k < 420 then (if k < 418 then (if k < 417 then 15 else 16) else (if k < 419 then 18 else 19)) else (if k < 422 then (if k < 421 then 16 else 17) else (if k < 423 then 17 else 18))) else (if k < 428 then (if k < 426 then (if k < 425 then 32 else 29) else (if k < 427 then 33 else 32)) else (if k < 430 then (if k < 429 then 31 else 30) else (if k < 431 then 32 else 31)))) else (if k < 440 then (if k < 436 then (if k < 434 then (if k < 433 then 12 else 13) else (if k < 435 then 19 else 20)) else (if k < 438 then (if k < 437 then 17 else 18) else (if k < 439 then 18 else 19))) else (if k < 444 then (if k < 442 then (if k < 441 then 13 else 14) else (if k < 443 then 34 else 33)) else (if k < 446 then (if k < 445 then 32 else 31) else (if k < 447 then 33 else 32)))))) else (if k < 480 then (if k < 464 then (if k < 456 then (if k < 452 then (if k < 450 then (if k < 449 then 1 else 18) else (if k < 451 then 4 else 21)) else (if k < 454 then (if k < 453 then 2 else 19) else (if k < 455 then 3 else 20))) else (if k < 460 then (if k < 458 then (if k < 457 then 2 else 19) else (if k < 459 then 5 else 22)) else (if k < 462 then (if k < 461 then 3 else 20) else (if k < 463 then 4 else 21)))) else (if k < 472 then (if k < 468 then (if k < 466 then (if k < 465 then 16 else 17) else (if k < 467 then 37 else 36)) else (if k < 470 then (if k < 469 then 35 else 34) else (if k < 471 then 36 else 35))) else (if k < 476 then (if k < 474 then (if k < 473 then 17 else 18) else (if k < 475 then 38 else 37)) else (if k < 478 then (if k < 477 then 36 else 35) else (if k < 479 then 37 else 36))))) else (if k < 496 then (if k < 488 then (if k < 484 then (if k < 482 then (if k < 481 then 14 else 15) else (if k < 483 then 17 else 18)) else (if k < 486 then (if k < 485 then 15 else 16) else (if k < 487 then 16 else 17))) else (if k < 492 then (if k < 490 then (if k < 489 then 31 else 28) else (if k < 491 then 32 else 31)) else (if k < 494 then (if k < 493 then 30 else 29) else (if k < 495 then 31 else 30)))) else (if k < 504 then (if k < 500 then (if k < 498 then (if k < 497 then 13 else 14) else (if k < 499 then 20 else 21)) else (if k < 502 then (if k < 501 then 18 else 19) else (if k < 503 then 19 else 20))) else (if k < 508 then (if k < 506 then (if k < 505 then 44 else 43) else (if k < 507 then 47 else 46)) else (if k < 510 then (if k < 509 then 45 else 44) else (if k < 511 then 46 else 45))))))))) else 1000

def rho (i : Fin 512) : ℕ := rhoAux (i : ℕ)

theorem rho_init : rho (enc T.init) = 54 := by decide

theorem rho_goal : ∀ s : State (Fin 9), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 9)) (π : List (Action (Fin 9))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- A shortest plan, of length 54. -/
def plan : List (Action (Fin 9)) := [
  ⟨⟨7, false⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨8, true⟩⟩,
  ⟨⟨8, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨0, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨8, false⟩⟩,
  ⟨⟨8, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨1, true⟩, ⟨8, true⟩⟩,
  ⟨⟨7, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨8, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨8, false⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, true⟩⟩,
  ⟨⟨0, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨2, true⟩⟩,
  ⟨⟨8, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨8, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, false⟩, ⟨3, false⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨3, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨0, false⟩⟩,
  ⟨⟨8, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨8, false⟩⟩,
  ⟨⟨3, true⟩, ⟨5, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, true⟩⟩,
  ⟨⟨4, true⟩, ⟨7, true⟩⟩,
  ⟨⟨6, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨7, true⟩, ⟨2, true⟩⟩,
  ⟨⟨8, false⟩, ⟨5, false⟩⟩,
  ⟨⟨1, true⟩, ⟨8, true⟩⟩,
  ⟨⟨2, true⟩, ⟨1, false⟩⟩,
  ⟨⟨4, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, false⟩, ⟨3, false⟩⟩
  ]

theorem plan_solves : T.Solves plan := by decide
theorem plan_len : plan.length = 54 := by decide
theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 54 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 54 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **The exact optimum: `minLen T = 54` on 9 variables.** -/
theorem T_minLen : minLen T = 54 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 9 := by decide
theorem T_acts_card : T.acts.card = 26 := by decide

theorem hdep_0_7 : Dep T ⟨0, by omega⟩ ⟨7, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_1_8 : Dep T ⟨1, by omega⟩ ⟨8, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_2_0 : Dep T ⟨2, by omega⟩ ⟨0, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_2_1 : Dep T ⟨2, by omega⟩ ⟨1, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_2_7 : Dep T ⟨2, by omega⟩ ⟨7, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_3_5 : Dep T ⟨3, by omega⟩ ⟨5, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_3_6 : Dep T ⟨3, by omega⟩ ⟨6, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_4_0 : Dep T ⟨4, by omega⟩ ⟨0, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_4_2 : Dep T ⟨4, by omega⟩ ⟨2, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_4_6 : Dep T ⟨4, by omega⟩ ⟨6, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_4_7 : Dep T ⟨4, by omega⟩ ⟨7, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_5_3 : Dep T ⟨5, by omega⟩ ⟨3, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_5_6 : Dep T ⟨5, by omega⟩ ⟨6, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_6_4 : Dep T ⟨6, by omega⟩ ⟨4, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_7_1 : Dep T ⟨7, by omega⟩ ⟨1, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_7_2 : Dep T ⟨7, by omega⟩ ⟨2, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_8_1 : Dep T ⟨8, by omega⟩ ⟨1, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_8_3 : Dep T ⟨8, by omega⟩ ⟨3, by omega⟩ := by unfold ACap.Dep; decide
theorem hdep_8_5 : Dep T ⟨8, by omega⟩ ⟨5, by omega⟩ := by unfold ACap.Dep; decide

theorem chain_0_0 : DepReach T ⟨0, by omega⟩ ⟨0, by omega⟩ := depReach_refl _ _
theorem chain_0_1 : DepReach T ⟨0, by omega⟩ ⟨1, by omega⟩ := (dep_single (hdep_0_7)).tail (hdep_7_1)
theorem chain_0_2 : DepReach T ⟨0, by omega⟩ ⟨2, by omega⟩ := (dep_single (hdep_0_7)).tail (hdep_7_2)
theorem chain_0_3 : DepReach T ⟨0, by omega⟩ ⟨3, by omega⟩ := (((dep_single (hdep_0_7)).tail (hdep_7_1)).tail (hdep_1_8)).tail (hdep_8_3)
theorem chain_0_4 : DepReach T ⟨0, by omega⟩ ⟨4, by omega⟩ := (((((dep_single (hdep_0_7)).tail (hdep_7_1)).tail (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)
theorem chain_0_5 : DepReach T ⟨0, by omega⟩ ⟨5, by omega⟩ := (((dep_single (hdep_0_7)).tail (hdep_7_1)).tail (hdep_1_8)).tail (hdep_8_5)
theorem chain_0_6 : DepReach T ⟨0, by omega⟩ ⟨6, by omega⟩ := ((((dep_single (hdep_0_7)).tail (hdep_7_1)).tail (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)
theorem chain_0_7 : DepReach T ⟨0, by omega⟩ ⟨7, by omega⟩ := dep_single (hdep_0_7)
theorem chain_0_8 : DepReach T ⟨0, by omega⟩ ⟨8, by omega⟩ := ((dep_single (hdep_0_7)).tail (hdep_7_1)).tail (hdep_1_8)
theorem chain_1_0 : DepReach T ⟨1, by omega⟩ ⟨0, by omega⟩ := ((((dep_single (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_0)
theorem chain_1_1 : DepReach T ⟨1, by omega⟩ ⟨1, by omega⟩ := depReach_refl _ _
theorem chain_1_2 : DepReach T ⟨1, by omega⟩ ⟨2, by omega⟩ := ((((dep_single (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_2)
theorem chain_1_3 : DepReach T ⟨1, by omega⟩ ⟨3, by omega⟩ := (dep_single (hdep_1_8)).tail (hdep_8_3)
theorem chain_1_4 : DepReach T ⟨1, by omega⟩ ⟨4, by omega⟩ := (((dep_single (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)
theorem chain_1_5 : DepReach T ⟨1, by omega⟩ ⟨5, by omega⟩ := (dep_single (hdep_1_8)).tail (hdep_8_5)
theorem chain_1_6 : DepReach T ⟨1, by omega⟩ ⟨6, by omega⟩ := ((dep_single (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)
theorem chain_1_7 : DepReach T ⟨1, by omega⟩ ⟨7, by omega⟩ := ((((dep_single (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_7)
theorem chain_1_8 : DepReach T ⟨1, by omega⟩ ⟨8, by omega⟩ := dep_single (hdep_1_8)
theorem chain_2_0 : DepReach T ⟨2, by omega⟩ ⟨0, by omega⟩ := dep_single (hdep_2_0)
theorem chain_2_1 : DepReach T ⟨2, by omega⟩ ⟨1, by omega⟩ := dep_single (hdep_2_1)
theorem chain_2_2 : DepReach T ⟨2, by omega⟩ ⟨2, by omega⟩ := depReach_refl _ _
theorem chain_2_3 : DepReach T ⟨2, by omega⟩ ⟨3, by omega⟩ := ((dep_single (hdep_2_1)).tail (hdep_1_8)).tail (hdep_8_3)
theorem chain_2_4 : DepReach T ⟨2, by omega⟩ ⟨4, by omega⟩ := ((((dep_single (hdep_2_1)).tail (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)
theorem chain_2_5 : DepReach T ⟨2, by omega⟩ ⟨5, by omega⟩ := ((dep_single (hdep_2_1)).tail (hdep_1_8)).tail (hdep_8_5)
theorem chain_2_6 : DepReach T ⟨2, by omega⟩ ⟨6, by omega⟩ := (((dep_single (hdep_2_1)).tail (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)
theorem chain_2_7 : DepReach T ⟨2, by omega⟩ ⟨7, by omega⟩ := dep_single (hdep_2_7)
theorem chain_2_8 : DepReach T ⟨2, by omega⟩ ⟨8, by omega⟩ := (dep_single (hdep_2_1)).tail (hdep_1_8)
theorem chain_3_0 : DepReach T ⟨3, by omega⟩ ⟨0, by omega⟩ := ((dep_single (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_0)
theorem chain_3_1 : DepReach T ⟨3, by omega⟩ ⟨1, by omega⟩ := (((dep_single (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_2)).tail (hdep_2_1)
theorem chain_3_2 : DepReach T ⟨3, by omega⟩ ⟨2, by omega⟩ := ((dep_single (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_2)
theorem chain_3_3 : DepReach T ⟨3, by omega⟩ ⟨3, by omega⟩ := depReach_refl _ _
theorem chain_3_4 : DepReach T ⟨3, by omega⟩ ⟨4, by omega⟩ := (dep_single (hdep_3_6)).tail (hdep_6_4)
theorem chain_3_5 : DepReach T ⟨3, by omega⟩ ⟨5, by omega⟩ := dep_single (hdep_3_5)
theorem chain_3_6 : DepReach T ⟨3, by omega⟩ ⟨6, by omega⟩ := dep_single (hdep_3_6)
theorem chain_3_7 : DepReach T ⟨3, by omega⟩ ⟨7, by omega⟩ := ((dep_single (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_7)
theorem chain_3_8 : DepReach T ⟨3, by omega⟩ ⟨8, by omega⟩ := ((((dep_single (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_2)).tail (hdep_2_1)).tail (hdep_1_8)
theorem chain_4_0 : DepReach T ⟨4, by omega⟩ ⟨0, by omega⟩ := dep_single (hdep_4_0)
theorem chain_4_1 : DepReach T ⟨4, by omega⟩ ⟨1, by omega⟩ := (dep_single (hdep_4_2)).tail (hdep_2_1)
theorem chain_4_2 : DepReach T ⟨4, by omega⟩ ⟨2, by omega⟩ := dep_single (hdep_4_2)
theorem chain_4_3 : DepReach T ⟨4, by omega⟩ ⟨3, by omega⟩ := (((dep_single (hdep_4_2)).tail (hdep_2_1)).tail (hdep_1_8)).tail (hdep_8_3)
theorem chain_4_4 : DepReach T ⟨4, by omega⟩ ⟨4, by omega⟩ := depReach_refl _ _
theorem chain_4_5 : DepReach T ⟨4, by omega⟩ ⟨5, by omega⟩ := (((dep_single (hdep_4_2)).tail (hdep_2_1)).tail (hdep_1_8)).tail (hdep_8_5)
theorem chain_4_6 : DepReach T ⟨4, by omega⟩ ⟨6, by omega⟩ := dep_single (hdep_4_6)
theorem chain_4_7 : DepReach T ⟨4, by omega⟩ ⟨7, by omega⟩ := dep_single (hdep_4_7)
theorem chain_4_8 : DepReach T ⟨4, by omega⟩ ⟨8, by omega⟩ := ((dep_single (hdep_4_2)).tail (hdep_2_1)).tail (hdep_1_8)
theorem chain_5_0 : DepReach T ⟨5, by omega⟩ ⟨0, by omega⟩ := ((dep_single (hdep_5_6)).tail (hdep_6_4)).tail (hdep_4_0)
theorem chain_5_1 : DepReach T ⟨5, by omega⟩ ⟨1, by omega⟩ := (((dep_single (hdep_5_6)).tail (hdep_6_4)).tail (hdep_4_2)).tail (hdep_2_1)
theorem chain_5_2 : DepReach T ⟨5, by omega⟩ ⟨2, by omega⟩ := ((dep_single (hdep_5_6)).tail (hdep_6_4)).tail (hdep_4_2)
theorem chain_5_3 : DepReach T ⟨5, by omega⟩ ⟨3, by omega⟩ := dep_single (hdep_5_3)
theorem chain_5_4 : DepReach T ⟨5, by omega⟩ ⟨4, by omega⟩ := (dep_single (hdep_5_6)).tail (hdep_6_4)
theorem chain_5_5 : DepReach T ⟨5, by omega⟩ ⟨5, by omega⟩ := depReach_refl _ _
theorem chain_5_6 : DepReach T ⟨5, by omega⟩ ⟨6, by omega⟩ := dep_single (hdep_5_6)
theorem chain_5_7 : DepReach T ⟨5, by omega⟩ ⟨7, by omega⟩ := ((dep_single (hdep_5_6)).tail (hdep_6_4)).tail (hdep_4_7)
theorem chain_5_8 : DepReach T ⟨5, by omega⟩ ⟨8, by omega⟩ := ((((dep_single (hdep_5_6)).tail (hdep_6_4)).tail (hdep_4_2)).tail (hdep_2_1)).tail (hdep_1_8)
theorem chain_6_0 : DepReach T ⟨6, by omega⟩ ⟨0, by omega⟩ := (dep_single (hdep_6_4)).tail (hdep_4_0)
theorem chain_6_1 : DepReach T ⟨6, by omega⟩ ⟨1, by omega⟩ := ((dep_single (hdep_6_4)).tail (hdep_4_2)).tail (hdep_2_1)
theorem chain_6_2 : DepReach T ⟨6, by omega⟩ ⟨2, by omega⟩ := (dep_single (hdep_6_4)).tail (hdep_4_2)
theorem chain_6_3 : DepReach T ⟨6, by omega⟩ ⟨3, by omega⟩ := ((((dep_single (hdep_6_4)).tail (hdep_4_2)).tail (hdep_2_1)).tail (hdep_1_8)).tail (hdep_8_3)
theorem chain_6_4 : DepReach T ⟨6, by omega⟩ ⟨4, by omega⟩ := dep_single (hdep_6_4)
theorem chain_6_5 : DepReach T ⟨6, by omega⟩ ⟨5, by omega⟩ := ((((dep_single (hdep_6_4)).tail (hdep_4_2)).tail (hdep_2_1)).tail (hdep_1_8)).tail (hdep_8_5)
theorem chain_6_6 : DepReach T ⟨6, by omega⟩ ⟨6, by omega⟩ := depReach_refl _ _
theorem chain_6_7 : DepReach T ⟨6, by omega⟩ ⟨7, by omega⟩ := (dep_single (hdep_6_4)).tail (hdep_4_7)
theorem chain_6_8 : DepReach T ⟨6, by omega⟩ ⟨8, by omega⟩ := (((dep_single (hdep_6_4)).tail (hdep_4_2)).tail (hdep_2_1)).tail (hdep_1_8)
theorem chain_7_0 : DepReach T ⟨7, by omega⟩ ⟨0, by omega⟩ := (dep_single (hdep_7_2)).tail (hdep_2_0)
theorem chain_7_1 : DepReach T ⟨7, by omega⟩ ⟨1, by omega⟩ := dep_single (hdep_7_1)
theorem chain_7_2 : DepReach T ⟨7, by omega⟩ ⟨2, by omega⟩ := dep_single (hdep_7_2)
theorem chain_7_3 : DepReach T ⟨7, by omega⟩ ⟨3, by omega⟩ := ((dep_single (hdep_7_1)).tail (hdep_1_8)).tail (hdep_8_3)
theorem chain_7_4 : DepReach T ⟨7, by omega⟩ ⟨4, by omega⟩ := ((((dep_single (hdep_7_1)).tail (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)
theorem chain_7_5 : DepReach T ⟨7, by omega⟩ ⟨5, by omega⟩ := ((dep_single (hdep_7_1)).tail (hdep_1_8)).tail (hdep_8_5)
theorem chain_7_6 : DepReach T ⟨7, by omega⟩ ⟨6, by omega⟩ := (((dep_single (hdep_7_1)).tail (hdep_1_8)).tail (hdep_8_3)).tail (hdep_3_6)
theorem chain_7_7 : DepReach T ⟨7, by omega⟩ ⟨7, by omega⟩ := depReach_refl _ _
theorem chain_7_8 : DepReach T ⟨7, by omega⟩ ⟨8, by omega⟩ := (dep_single (hdep_7_1)).tail (hdep_1_8)
theorem chain_8_0 : DepReach T ⟨8, by omega⟩ ⟨0, by omega⟩ := (((dep_single (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_0)
theorem chain_8_1 : DepReach T ⟨8, by omega⟩ ⟨1, by omega⟩ := dep_single (hdep_8_1)
theorem chain_8_2 : DepReach T ⟨8, by omega⟩ ⟨2, by omega⟩ := (((dep_single (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_2)
theorem chain_8_3 : DepReach T ⟨8, by omega⟩ ⟨3, by omega⟩ := dep_single (hdep_8_3)
theorem chain_8_4 : DepReach T ⟨8, by omega⟩ ⟨4, by omega⟩ := ((dep_single (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)
theorem chain_8_5 : DepReach T ⟨8, by omega⟩ ⟨5, by omega⟩ := dep_single (hdep_8_5)
theorem chain_8_6 : DepReach T ⟨8, by omega⟩ ⟨6, by omega⟩ := (dep_single (hdep_8_3)).tail (hdep_3_6)
theorem chain_8_7 : DepReach T ⟨8, by omega⟩ ⟨7, by omega⟩ := (((dep_single (hdep_8_3)).tail (hdep_3_6)).tail (hdep_6_4)).tail (hdep_4_7)
theorem chain_8_8 : DepReach T ⟨8, by omega⟩ ⟨8, by omega⟩ := depReach_refl _ _

theorem reach_all : ∀ u v : Fin 9, DepReach T u v := by
  intro u v
  fin_cases u <;> fin_cases v <;> first | exact chain_0_0 | exact chain_0_1 | exact chain_0_2 | exact chain_0_3 | exact chain_0_4 | exact chain_0_5 | exact chain_0_6 | exact chain_0_7 | exact chain_0_8 | exact chain_1_0 | exact chain_1_1 | exact chain_1_2 | exact chain_1_3 | exact chain_1_4 | exact chain_1_5 | exact chain_1_6 | exact chain_1_7 | exact chain_1_8 | exact chain_2_0 | exact chain_2_1 | exact chain_2_2 | exact chain_2_3 | exact chain_2_4 | exact chain_2_5 | exact chain_2_6 | exact chain_2_7 | exact chain_2_8 | exact chain_3_0 | exact chain_3_1 | exact chain_3_2 | exact chain_3_3 | exact chain_3_4 | exact chain_3_5 | exact chain_3_6 | exact chain_3_7 | exact chain_3_8 | exact chain_4_0 | exact chain_4_1 | exact chain_4_2 | exact chain_4_3 | exact chain_4_4 | exact chain_4_5 | exact chain_4_6 | exact chain_4_7 | exact chain_4_8 | exact chain_5_0 | exact chain_5_1 | exact chain_5_2 | exact chain_5_3 | exact chain_5_4 | exact chain_5_5 | exact chain_5_6 | exact chain_5_7 | exact chain_5_8 | exact chain_6_0 | exact chain_6_1 | exact chain_6_2 | exact chain_6_3 | exact chain_6_4 | exact chain_6_5 | exact chain_6_6 | exact chain_6_7 | exact chain_6_8 | exact chain_7_0 | exact chain_7_1 | exact chain_7_2 | exact chain_7_3 | exact chain_7_4 | exact chain_7_5 | exact chain_7_6 | exact chain_7_7 | exact chain_7_8 | exact chain_8_0 | exact chain_8_1 | exact chain_8_2 | exact chain_8_3 | exact chain_8_4 | exact chain_8_5 | exact chain_8_6 | exact chain_8_7 | exact chain_8_8

theorem T_oneClass : OneClass T := fun u _ v _ => reach_all u v

end M3Rec9
end Strips11

#print axioms Strips11.M3Rec9.T_minLen
#print axioms Strips11.M3Rec9.T_oneClass
