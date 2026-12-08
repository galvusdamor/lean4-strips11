/-
  **`P_n` AT n = 9: `minLen = 56`, machine-checked** (swarm smw55kcow, member m4; addendum 172).

      Pn9.P9_minLen :  minLen P9 = 56      (= 40.5 + 22.5 - 7, i.e. n^2/2 + 2.5n - 7, odd n)

  With `Pn8` (49 at n = 8) and `PnCert10` (72 at n = 10) the published quadratic family is now certified
  at THREE consecutive n, 8, 9, 10, matching `(n^2+5n)/2 - 3` (even) / `- 7` (odd); the assistant's own
  BFS gives 30, 35, 49, 56, 72, 81, 99 at n = 6..12.

  `P_n` is single-`D`-SCC on all `n` variables with no rank certificate (`Pn8.P8_not_ranked`), so it is
  the extremal instance of the one case `SCCReduction` leaves open.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.RelocPot
import Strips11.Bellman

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Strips11
namespace Pn9

open Witness

local instance : Fintype (Action (Fin 9)) :=
  Fintype.ofEquiv (Lit (Fin 9) × Lit (Fin 9))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.pre, a.eff)
      left_inv := fun p => by obtain ⟨x, y⟩ := p; rfl
      right_inv := fun a => by obtain ⟨x, y⟩ := a; rfl }

/-- The goal: the state furthest from `0^9` in the chorded twisted cycle. -/
def goalL : List (Lit (Fin 9)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, false⟩, ⟨6, true⟩, ⟨7, false⟩, ⟨8, true⟩]

/-- The 19 actions of `P_9`. -/
def actL : List (Action (Fin 9)) := [
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨8, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨8, false⟩⟩,
  ⟨⟨8, false⟩, ⟨0, true⟩⟩,
  ⟨⟨8, true⟩, ⟨0, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩
  ]

def P9 : Task (Fin 9) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

def encv (s : State (Fin 9)) : ℕ := ∑ v : Fin 9, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 9)) : encv s < 512 := by
  have h : ∀ t : State (Fin 9), encv t < 512 := by decide
  exact h s

def enc (s : State (Fin 9)) : Fin 512 := ⟨encv s, encv_lt s⟩

/-- Exact distance to the goal state (`1000` if unreachable). -/
def rho (i : Fin 512) : ℕ :=
  match (i : ℕ) with
  | 0 => 56
  | 1 => 55
  | 2 => 53
  | 3 => 54
  | 4 => 51
  | 5 => 50
  | 6 => 52
  | 7 => 53
  | 8 => 49
  | 9 => 48
  | 10 => 46
  | 11 => 47
  | 12 => 50
  | 13 => 49
  | 14 => 51
  | 15 => 52
  | 16 => 47
  | 17 => 46
  | 18 => 44
  | 19 => 45
  | 20 => 42
  | 21 => 41
  | 22 => 43
  | 23 => 44
  | 24 => 48
  | 25 => 47
  | 26 => 45
  | 27 => 46
  | 28 => 49
  | 29 => 48
  | 30 => 50
  | 31 => 51
  | 32 => 45
  | 33 => 44
  | 34 => 42
  | 35 => 43
  | 36 => 40
  | 37 => 39
  | 38 => 41
  | 39 => 42
  | 40 => 38
  | 41 => 37
  | 42 => 17
  | 43 => 36
  | 44 => 39
  | 45 => 38
  | 46 => 40
  | 47 => 41
  | 48 => 46
  | 49 => 45
  | 50 => 43
  | 51 => 44
  | 52 => 41
  | 53 => 40
  | 54 => 42
  | 55 => 43
  | 56 => 47
  | 57 => 46
  | 58 => 44
  | 59 => 45
  | 60 => 48
  | 61 => 47
  | 62 => 49
  | 63 => 50
  | 64 => 43
  | 65 => 42
  | 66 => 40
  | 67 => 41
  | 68 => 38
  | 69 => 37
  | 70 => 39
  | 71 => 40
  | 72 => 36
  | 73 => 35
  | 74 => 15
  | 75 => 34
  | 76 => 37
  | 77 => 36
  | 78 => 38
  | 79 => 39
  | 80 => 34
  | 81 => 33
  | 82 => 13
  | 83 => 32
  | 84 => 11
  | 85 => 10
  | 86 => 12
  | 87 => 31
  | 88 => 35
  | 89 => 34
  | 90 => 14
  | 91 => 33
  | 92 => 36
  | 93 => 35
  | 94 => 37
  | 95 => 38
  | 96 => 44
  | 97 => 43
  | 98 => 41
  | 99 => 42
  | 100 => 39
  | 101 => 38
  | 102 => 40
  | 103 => 41
  | 104 => 37
  | 105 => 36
  | 106 => 16
  | 107 => 35
  | 108 => 38
  | 109 => 37
  | 110 => 39
  | 111 => 40
  | 112 => 45
  | 113 => 44
  | 114 => 42
  | 115 => 43
  | 116 => 40
  | 117 => 39
  | 118 => 41
  | 119 => 42
  | 120 => 46
  | 121 => 45
  | 122 => 43
  | 123 => 44
  | 124 => 47
  | 125 => 46
  | 126 => 48
  | 127 => 49
  | 128 => 41
  | 129 => 40
  | 130 => 38
  | 131 => 39
  | 132 => 36
  | 133 => 35
  | 134 => 37
  | 135 => 38
  | 136 => 34
  | 137 => 33
  | 138 => 13
  | 139 => 32
  | 140 => 35
  | 141 => 34
  | 142 => 36
  | 143 => 37
  | 144 => 32
  | 145 => 31
  | 146 => 11
  | 147 => 30
  | 148 => 9
  | 149 => 8
  | 150 => 10
  | 151 => 29
  | 152 => 33
  | 153 => 32
  | 154 => 12
  | 155 => 31
  | 156 => 34
  | 157 => 33
  | 158 => 35
  | 159 => 36
  | 160 => 30
  | 161 => 29
  | 162 => 9
  | 163 => 28
  | 164 => 7
  | 165 => 6
  | 166 => 8
  | 167 => 27
  | 168 => 23
  | 169 => 22
  | 170 => 8
  | 171 => 21
  | 172 => 6
  | 173 => 5
  | 174 => 7
  | 175 => 26
  | 176 => 31
  | 177 => 30
  | 178 => 10
  | 179 => 29
  | 180 => 8
  | 181 => 7
  | 182 => 9
  | 183 => 28
  | 184 => 32
  | 185 => 31
  | 186 => 11
  | 187 => 30
  | 188 => 33
  | 189 => 32
  | 190 => 34
  | 191 => 35
  | 192 => 42
  | 193 => 41
  | 194 => 39
  | 195 => 40
  | 196 => 37
  | 197 => 36
  | 198 => 38
  | 199 => 39
  | 200 => 35
  | 201 => 34
  | 202 => 14
  | 203 => 33
  | 204 => 36
  | 205 => 35
  | 206 => 37
  | 207 => 38
  | 208 => 33
  | 209 => 32
  | 210 => 12
  | 211 => 31
  | 212 => 10
  | 213 => 9
  | 214 => 11
  | 215 => 30
  | 216 => 34
  | 217 => 33
  | 218 => 13
  | 219 => 32
  | 220 => 35
  | 221 => 34
  | 222 => 36
  | 223 => 37
  | 224 => 43
  | 225 => 42
  | 226 => 40
  | 227 => 41
  | 228 => 38
  | 229 => 37
  | 230 => 39
  | 231 => 40
  | 232 => 36
  | 233 => 35
  | 234 => 15
  | 235 => 34
  | 236 => 37
  | 237 => 36
  | 238 => 38
  | 239 => 39
  | 240 => 44
  | 241 => 43
  | 242 => 41
  | 243 => 42
  | 244 => 39
  | 245 => 38
  | 246 => 40
  | 247 => 41
  | 248 => 45
  | 249 => 44
  | 250 => 42
  | 251 => 43
  | 252 => 46
  | 253 => 45
  | 254 => 47
  | 255 => 48
  | 256 => 39
  | 257 => 38
  | 258 => 36
  | 259 => 37
  | 260 => 34
  | 261 => 33
  | 262 => 35
  | 263 => 36
  | 264 => 32
  | 265 => 31
  | 266 => 29
  | 267 => 30
  | 268 => 33
  | 269 => 32
  | 270 => 34
  | 271 => 35
  | 272 => 30
  | 273 => 29
  | 274 => 27
  | 275 => 28
  | 276 => 25
  | 277 => 6
  | 278 => 26
  | 279 => 27
  | 280 => 31
  | 281 => 30
  | 282 => 28
  | 283 => 29
  | 284 => 32
  | 285 => 31
  | 286 => 33
  | 287 => 34
  | 288 => 28
  | 289 => 27
  | 290 => 25
  | 291 => 26
  | 292 => 23
  | 293 => 4
  | 294 => 24
  | 295 => 25
  | 296 => 21
  | 297 => 20
  | 298 => 18
  | 299 => 19
  | 300 => 22
  | 301 => 3
  | 302 => 23
  | 303 => 24
  | 304 => 29
  | 305 => 28
  | 306 => 26
  | 307 => 27
  | 308 => 24
  | 309 => 5
  | 310 => 25
  | 311 => 26
  | 312 => 30
  | 313 => 29
  | 314 => 27
  | 315 => 28
  | 316 => 31
  | 317 => 30
  | 318 => 32
  | 319 => 33
  | 320 => 26
  | 321 => 25
  | 322 => 23
  | 323 => 24
  | 324 => 21
  | 325 => 2
  | 326 => 22
  | 327 => 23
  | 328 => 19
  | 329 => 18
  | 330 => 16
  | 331 => 17
  | 332 => 20
  | 333 => 1
  | 334 => 21
  | 335 => 22
  | 336 => 17
  | 337 => 16
  | 338 => 14
  | 339 => 15
  | 340 => 12
  | 341 => 1
  | 342 => 13
  | 343 => 14
  | 344 => 18
  | 345 => 17
  | 346 => 15
  | 347 => 16
  | 348 => 19
  | 349 => 0
  | 350 => 20
  | 351 => 21
  | 352 => 27
  | 353 => 26
  | 354 => 24
  | 355 => 25
  | 356 => 22
  | 357 => 3
  | 358 => 23
  | 359 => 24
  | 360 => 20
  | 361 => 19
  | 362 => 17
  | 363 => 18
  | 364 => 21
  | 365 => 2
  | 366 => 22
  | 367 => 23
  | 368 => 28
  | 369 => 27
  | 370 => 25
  | 371 => 26
  | 372 => 23
  | 373 => 4
  | 374 => 24
  | 375 => 25
  | 376 => 29
  | 377 => 28
  | 378 => 26
  | 379 => 27
  | 380 => 30
  | 381 => 29
  | 382 => 31
  | 383 => 32
  | 384 => 40
  | 385 => 39
  | 386 => 37
  | 387 => 38
  | 388 => 35
  | 389 => 34
  | 390 => 36
  | 391 => 37
  | 392 => 33
  | 393 => 32
  | 394 => 30
  | 395 => 31
  | 396 => 34
  | 397 => 33
  | 398 => 35
  | 399 => 36
  | 400 => 31
  | 401 => 30
  | 402 => 28
  | 403 => 29
  | 404 => 26
  | 405 => 7
  | 406 => 27
  | 407 => 28
  | 408 => 32
  | 409 => 31
  | 410 => 29
  | 411 => 30
  | 412 => 33
  | 413 => 32
  | 414 => 34
  | 415 => 35
  | 416 => 29
  | 417 => 28
  | 418 => 26
  | 419 => 27
  | 420 => 24
  | 421 => 5
  | 422 => 25
  | 423 => 26
  | 424 => 22
  | 425 => 21
  | 426 => 19
  | 427 => 20
  | 428 => 23
  | 429 => 4
  | 430 => 24
  | 431 => 25
  | 432 => 30
  | 433 => 29
  | 434 => 27
  | 435 => 28
  | 436 => 25
  | 437 => 6
  | 438 => 26
  | 439 => 27
  | 440 => 31
  | 441 => 30
  | 442 => 28
  | 443 => 29
  | 444 => 32
  | 445 => 31
  | 446 => 33
  | 447 => 34
  | 448 => 41
  | 449 => 40
  | 450 => 38
  | 451 => 39
  | 452 => 36
  | 453 => 35
  | 454 => 37
  | 455 => 38
  | 456 => 34
  | 457 => 33
  | 458 => 31
  | 459 => 32
  | 460 => 35
  | 461 => 34
  | 462 => 36
  | 463 => 37
  | 464 => 32
  | 465 => 31
  | 466 => 29
  | 467 => 30
  | 468 => 27
  | 469 => 8
  | 470 => 28
  | 471 => 29
  | 472 => 33
  | 473 => 32
  | 474 => 30
  | 475 => 31
  | 476 => 34
  | 477 => 33
  | 478 => 35
  | 479 => 36
  | 480 => 42
  | 481 => 41
  | 482 => 39
  | 483 => 40
  | 484 => 37
  | 485 => 36
  | 486 => 38
  | 487 => 39
  | 488 => 35
  | 489 => 34
  | 490 => 32
  | 491 => 33
  | 492 => 36
  | 493 => 35
  | 494 => 37
  | 495 => 38
  | 496 => 43
  | 497 => 42
  | 498 => 40
  | 499 => 41
  | 500 => 38
  | 501 => 37
  | 502 => 39
  | 503 => 40
  | 504 => 44
  | 505 => 43
  | 506 => 41
  | 507 => 42
  | 508 => 45
  | 509 => 44
  | 510 => 46
  | 511 => 47
  | _ => 1000

theorem rho_init : rho (enc P9.init) = 56 := by decide

theorem rho_goal : ∀ s : State (Fin 9), (∀ l ∈ P9.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step_list : ∀ (s : State (Fin 9)) (j : Fin actL.length),
    s.Sat (actL.get j).pre →
    rho (enc s) ≤ (if isRelocB (actL.get j) then 1 else 0) + rho (enc (step s (actL.get j))) :=
  by decide

theorem rho_step : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by
  intro s a ha hs
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ha
  have h1 := rho_step_list s j (by rw [hj]; exact hs)
  rwa [hj] at h1

theorem P9_reloc_lower : ∀ π : List (Action (Fin 9)), P9.Solves π → 56 ≤ relocCount π := by
  intro π hπ
  have hgoal : ∀ s : State (Fin 9), (∀ l ∈ P9.goal, s.Sat l) → rho (enc s) = 0 := rho_goal
  have hstep : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ P9.acts → s.Sat a.pre →
      rho (enc s) ≤ (if isRelocB a then 1 else 0) + rho (enc (step s a)) := by
    intro s a ha hs
    exact rho_step s a (by simpa [P9] using ha) hs
  have := RelocPot.reloc_lower_bound (T := P9) (ρ := fun s => rho (enc s)) hgoal hstep hπ
  simpa [rho_init] using this

/-- An explicit 56-step plan. -/
def plan : List (Action (Fin 9)) := [
  ⟨⟨8, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨8, true⟩⟩,
  ⟨⟨8, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨8, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨8, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨2, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨8, true⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨7, false⟩, ⟨8, false⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨8, false⟩, ⟨0, true⟩⟩,
  ⟨⟨7, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩
  ]

theorem plan_solves : P9.Solves plan := by decide
theorem plan_len : plan.length = 56 := by decide

theorem P9_solvable : P9.Solvable := ⟨plan, plan_solves⟩

theorem P9_minLen_le : minLen P9 ≤ 56 := by
  have h := minLen_le (T := P9) plan_solves
  rwa [plan_len] at h

theorem P9_minLen_ge : 56 ≤ minLen P9 := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := P9) P9_solvable
  have h1 : 56 ≤ relocCount π := P9_reloc_lower π hsol
  have h2 : relocCount π ≤ π.length := relocCount_le_length π
  omega

/-- **The exact optimum `minLen P9 = 56`.** -/
theorem P9_minLen : minLen P9 = 56 := le_antisymm P9_minLen_le P9_minLen_ge

theorem P9_goal_card : P9.goal.card = 9 := by decide


end Pn9
end Strips11

#print axioms Strips11.Pn9.P9_minLen
