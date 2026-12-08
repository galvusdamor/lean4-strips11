/-
  A NEW VALUE-CONSERVING EXTREMAL: minLen = 51 at n = 9 (tri = 45) (swarm smw7y7bn2 m4; addendum 191).

  Beats the recorded COMPUTED class maximum 50 at n = 9; found by seeded growth plus hill-climbing and
  proved exactly (V9.T_minLen).  Technique note: the monolithic `decide` is OOM-killed, so rho_step is
  split per action -- the same lesson as EngCert12.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.SCCReduction
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

/-!
  **`n = 9`: a value-conserving task with `minLen = 51 > tri(9) = 45`.**

  The record's value-conserving class maximum at `n = 9` was the COMPUTATION value 50; the instance
  below reaches 51.  Value-preserving, one `D`-class, no rank, total goal; the optimum is proved
  exactly (explicit 51-step plan; a `decide`-checked distance table, split per action to keep the
  kernel's peak memory small, with the potential induction).
-/

namespace Strips11
namespace M4VCP9

open Witness
open Strips11.ACap

namespace V9

def actL : List (Action (Fin 9)) := [
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨0, false⟩, ⟨5, false⟩⟩,
  ⟨⟨0, false⟩, ⟨6, false⟩⟩,
  ⟨⟨0, false⟩, ⟨8, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨1, true⟩, ⟨3, true⟩⟩,
  ⟨⟨1, false⟩, ⟨4, false⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨1, false⟩, ⟨6, false⟩⟩,
  ⟨⟨1, true⟩, ⟨6, true⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨3, true⟩, ⟨0, true⟩⟩,
  ⟨⟨3, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨4, true⟩, ⟨7, true⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨6, true⟩, ⟨0, true⟩⟩,
  ⟨⟨6, false⟩, ⟨1, false⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨7, true⟩, ⟨0, true⟩⟩,
  ⟨⟨7, false⟩, ⟨2, false⟩⟩,
  ⟨⟨7, true⟩, ⟨3, true⟩⟩,
  ⟨⟨7, false⟩, ⟨4, false⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨8, true⟩, ⟨0, true⟩⟩,
  ⟨⟨8, true⟩, ⟨2, true⟩⟩,
  ⟨⟨8, false⟩, ⟨4, false⟩⟩]

def goalL : List (Lit (Fin 9)) := [⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨4, false⟩, ⟨5, false⟩, ⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩]

def initS : State (Fin 9) := fun v => v = 2

def T : Task (Fin 9) where
  init := initS
  goal := goalL.toFinset
  acts := actL.toFinset

def encv (s : State (Fin 9)) : ℕ := ∑ v : Fin 9, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 9)) : encv s < 512 := by
  have h : ∀ t : State (Fin 9), encv t < 512 := by decide
  exact h s

def enc (s : State (Fin 9)) : Fin 512 := ⟨encv s, encv_lt s⟩

def rho (i : Fin 512) : ℕ :=
  match (i : ℕ) with
  | 0 => 1000
  | 1 => 33
  | 2 => 17
  | 3 => 16
  | 4 => 51
  | 5 => 34
  | 6 => 14
  | 7 => 15
  | 8 => 21
  | 9 => 32
  | 10 => 18
  | 11 => 17
  | 12 => 16
  | 13 => 33
  | 14 => 13
  | 15 => 16
  | 16 => 17
  | 17 => 14
  | 18 => 16
  | 19 => 15
  | 20 => 12
  | 21 => 13
  | 22 => 13
  | 23 => 14
  | 24 => 16
  | 25 => 15
  | 26 => 17
  | 27 => 16
  | 28 => 11
  | 29 => 14
  | 30 => 12
  | 31 => 15
  | 32 => 35
  | 33 => 34
  | 34 => 18
  | 35 => 17
  | 36 => 36
  | 37 => 35
  | 38 => 15
  | 39 => 16
  | 40 => 22
  | 41 => 33
  | 42 => 19
  | 43 => 18
  | 44 => 17
  | 45 => 34
  | 46 => 14
  | 47 => 17
  | 48 => 16
  | 49 => 15
  | 50 => 17
  | 51 => 16
  | 52 => 13
  | 53 => 14
  | 54 => 14
  | 55 => 15
  | 56 => 17
  | 57 => 16
  | 58 => 18
  | 59 => 17
  | 60 => 12
  | 61 => 15
  | 62 => 13
  | 63 => 16
  | 64 => 19
  | 65 => 18
  | 66 => 18
  | 67 => 17
  | 68 => 16
  | 69 => 17
  | 70 => 15
  | 71 => 16
  | 72 => 20
  | 73 => 31
  | 74 => 19
  | 75 => 30
  | 76 => 15
  | 77 => 32
  | 78 => 14
  | 79 => 31
  | 80 => 6
  | 81 => 5
  | 82 => 17
  | 83 => 16
  | 84 => 5
  | 85 => 4
  | 86 => 14
  | 87 => 15
  | 88 => 17
  | 89 => 16
  | 90 => 18
  | 91 => 29
  | 92 => 10
  | 93 => 15
  | 94 => 13
  | 95 => 30
  | 96 => 20
  | 97 => 19
  | 98 => 19
  | 99 => 18
  | 100 => 17
  | 101 => 18
  | 102 => 16
  | 103 => 17
  | 104 => 21
  | 105 => 32
  | 106 => 20
  | 107 => 31
  | 108 => 16
  | 109 => 33
  | 110 => 15
  | 111 => 32
  | 112 => 7
  | 113 => 6
  | 114 => 18
  | 115 => 17
  | 116 => 6
  | 117 => 5
  | 118 => 15
  | 119 => 16
  | 120 => 18
  | 121 => 17
  | 122 => 19
  | 123 => 30
  | 124 => 11
  | 125 => 16
  | 126 => 14
  | 127 => 31
  | 128 => 23
  | 129 => 24
  | 130 => 18
  | 131 => 17
  | 132 => 1000
  | 133 => 1000
  | 134 => 1000
  | 135 => 1000
  | 136 => 22
  | 137 => 25
  | 138 => 19
  | 139 => 18
  | 140 => 1000
  | 141 => 1000
  | 142 => 1000
  | 143 => 1000
  | 144 => 16
  | 145 => 15
  | 146 => 17
  | 147 => 16
  | 148 => 1000
  | 149 => 1000
  | 150 => 1000
  | 151 => 1000
  | 152 => 17
  | 153 => 16
  | 154 => 18
  | 155 => 17
  | 156 => 1000
  | 157 => 1000
  | 158 => 1000
  | 159 => 1000
  | 160 => 24
  | 161 => 25
  | 162 => 19
  | 163 => 18
  | 164 => 1000
  | 165 => 1000
  | 166 => 1000
  | 167 => 1000
  | 168 => 23
  | 169 => 26
  | 170 => 20
  | 171 => 19
  | 172 => 1000
  | 173 => 1000
  | 174 => 1000
  | 175 => 1000
  | 176 => 17
  | 177 => 16
  | 178 => 18
  | 179 => 17
  | 180 => 1000
  | 181 => 1000
  | 182 => 1000
  | 183 => 1000
  | 184 => 18
  | 185 => 17
  | 186 => 19
  | 187 => 18
  | 188 => 1000
  | 189 => 1000
  | 190 => 1000
  | 191 => 1000
  | 192 => 20
  | 193 => 19
  | 194 => 19
  | 195 => 18
  | 196 => 1000
  | 197 => 1000
  | 198 => 1000
  | 199 => 1000
  | 200 => 21
  | 201 => 26
  | 202 => 20
  | 203 => 27
  | 204 => 1000
  | 205 => 1000
  | 206 => 1000
  | 207 => 1000
  | 208 => 7
  | 209 => 6
  | 210 => 18
  | 211 => 17
  | 212 => 1000
  | 213 => 1000
  | 214 => 1000
  | 215 => 1000
  | 216 => 18
  | 217 => 17
  | 218 => 19
  | 219 => 28
  | 220 => 1000
  | 221 => 1000
  | 222 => 1000
  | 223 => 1000
  | 224 => 21
  | 225 => 20
  | 226 => 20
  | 227 => 19
  | 228 => 1000
  | 229 => 1000
  | 230 => 1000
  | 231 => 1000
  | 232 => 22
  | 233 => 27
  | 234 => 21
  | 235 => 28
  | 236 => 1000
  | 237 => 1000
  | 238 => 1000
  | 239 => 1000
  | 240 => 8
  | 241 => 7
  | 242 => 19
  | 243 => 18
  | 244 => 1000
  | 245 => 1000
  | 246 => 1000
  | 247 => 1000
  | 248 => 19
  | 249 => 18
  | 250 => 20
  | 251 => 29
  | 252 => 1000
  | 253 => 1000
  | 254 => 1000
  | 255 => 1000
  | 256 => 49
  | 257 => 48
  | 258 => 12
  | 259 => 13
  | 260 => 50
  | 261 => 49
  | 262 => 13
  | 263 => 14
  | 264 => 14
  | 265 => 47
  | 266 => 11
  | 267 => 14
  | 268 => 15
  | 269 => 48
  | 270 => 12
  | 271 => 15
  | 272 => 10
  | 273 => 11
  | 274 => 11
  | 275 => 12
  | 276 => 11
  | 277 => 12
  | 278 => 12
  | 279 => 13
  | 280 => 9
  | 281 => 12
  | 282 => 10
  | 283 => 13
  | 284 => 10
  | 285 => 13
  | 286 => 11
  | 287 => 14
  | 288 => 36
  | 289 => 37
  | 290 => 13
  | 291 => 14
  | 292 => 37
  | 293 => 38
  | 294 => 14
  | 295 => 15
  | 296 => 15
  | 297 => 38
  | 298 => 12
  | 299 => 15
  | 300 => 16
  | 301 => 39
  | 302 => 13
  | 303 => 16
  | 304 => 11
  | 305 => 12
  | 306 => 12
  | 307 => 13
  | 308 => 12
  | 309 => 13
  | 310 => 13
  | 311 => 14
  | 312 => 10
  | 313 => 13
  | 314 => 11
  | 315 => 14
  | 316 => 11
  | 317 => 14
  | 318 => 12
  | 319 => 15
  | 320 => 14
  | 321 => 15
  | 322 => 13
  | 323 => 14
  | 324 => 15
  | 325 => 16
  | 326 => 14
  | 327 => 15
  | 328 => 13
  | 329 => 46
  | 330 => 12
  | 331 => 45
  | 332 => 14
  | 333 => 47
  | 334 => 13
  | 335 => 46
  | 336 => 3
  | 337 => 2
  | 338 => 12
  | 339 => 13
  | 340 => 4
  | 341 => 3
  | 342 => 13
  | 343 => 14
  | 344 => 8
  | 345 => 13
  | 346 => 11
  | 347 => 44
  | 348 => 9
  | 349 => 14
  | 350 => 12
  | 351 => 45
  | 352 => 15
  | 353 => 16
  | 354 => 14
  | 355 => 15
  | 356 => 16
  | 357 => 17
  | 358 => 15
  | 359 => 16
  | 360 => 14
  | 361 => 39
  | 362 => 13
  | 363 => 40
  | 364 => 15
  | 365 => 40
  | 366 => 14
  | 367 => 41
  | 368 => 4
  | 369 => 3
  | 370 => 13
  | 371 => 14
  | 372 => 5
  | 373 => 4
  | 374 => 14
  | 375 => 15
  | 376 => 9
  | 377 => 14
  | 378 => 12
  | 379 => 41
  | 380 => 10
  | 381 => 15
  | 382 => 13
  | 383 => 42
  | 384 => 8
  | 385 => 9
  | 386 => 3
  | 387 => 2
  | 388 => 1000
  | 389 => 1000
  | 390 => 1000
  | 391 => 1000
  | 392 => 7
  | 393 => 10
  | 394 => 4
  | 395 => 3
  | 396 => 1000
  | 397 => 1000
  | 398 => 1000
  | 399 => 1000
  | 400 => 9
  | 401 => 10
  | 402 => 10
  | 403 => 11
  | 404 => 1000
  | 405 => 1000
  | 406 => 1000
  | 407 => 1000
  | 408 => 8
  | 409 => 11
  | 410 => 9
  | 411 => 12
  | 412 => 1000
  | 413 => 1000
  | 414 => 1000
  | 415 => 1000
  | 416 => 9
  | 417 => 10
  | 418 => 4
  | 419 => 3
  | 420 => 1000
  | 421 => 1000
  | 422 => 1000
  | 423 => 1000
  | 424 => 8
  | 425 => 11
  | 426 => 5
  | 427 => 4
  | 428 => 1000
  | 429 => 1000
  | 430 => 1000
  | 431 => 1000
  | 432 => 10
  | 433 => 11
  | 434 => 11
  | 435 => 12
  | 436 => 1000
  | 437 => 1000
  | 438 => 1000
  | 439 => 1000
  | 440 => 9
  | 441 => 12
  | 442 => 10
  | 443 => 13
  | 444 => 1000
  | 445 => 1000
  | 446 => 1000
  | 447 => 1000
  | 448 => 1
  | 449 => 0
  | 450 => 2
  | 451 => 1
  | 452 => 1000
  | 453 => 1000
  | 454 => 1000
  | 455 => 1000
  | 456 => 6
  | 457 => 11
  | 458 => 5
  | 459 => 12
  | 460 => 1000
  | 461 => 1000
  | 462 => 1000
  | 463 => 1000
  | 464 => 2
  | 465 => 1
  | 466 => 11
  | 467 => 12
  | 468 => 1000
  | 469 => 1000
  | 470 => 1000
  | 471 => 1000
  | 472 => 7
  | 473 => 12
  | 474 => 10
  | 475 => 43
  | 476 => 1000
  | 477 => 1000
  | 478 => 1000
  | 479 => 1000
  | 480 => 2
  | 481 => 1
  | 482 => 3
  | 483 => 2
  | 484 => 1000
  | 485 => 1000
  | 486 => 1000
  | 487 => 1000
  | 488 => 7
  | 489 => 12
  | 490 => 6
  | 491 => 13
  | 492 => 1000
  | 493 => 1000
  | 494 => 1000
  | 495 => 1000
  | 496 => 3
  | 497 => 2
  | 498 => 12
  | 499 => 13
  | 500 => 1000
  | 501 => 1000
  | 502 => 1000
  | 503 => 1000
  | 504 => 8
  | 505 => 13
  | 506 => 11
  | 507 => 42
  | 508 => 1000
  | 509 => 1000
  | 510 => 1000
  | 511 => 1000
  | _ => 1000

theorem rho_init : rho (enc T.init) = 51 := by decide

theorem rho_goal : ∀ s : State (Fin 9), (∀ l ∈ T.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step_0 : ∀ s : State (Fin 9), s.Sat (⟨⟨0, true⟩, ⟨2, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨0, true⟩, ⟨2, true⟩⟩)) := by decide

theorem rho_step_1 : ∀ s : State (Fin 9), s.Sat (⟨⟨0, true⟩, ⟨3, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨0, true⟩, ⟨3, true⟩⟩)) := by decide

theorem rho_step_2 : ∀ s : State (Fin 9), s.Sat (⟨⟨0, false⟩, ⟨5, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨0, false⟩, ⟨5, false⟩⟩)) := by decide

theorem rho_step_3 : ∀ s : State (Fin 9), s.Sat (⟨⟨0, false⟩, ⟨6, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨0, false⟩, ⟨6, false⟩⟩)) := by decide

theorem rho_step_4 : ∀ s : State (Fin 9), s.Sat (⟨⟨0, false⟩, ⟨8, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨0, false⟩, ⟨8, false⟩⟩)) := by decide

theorem rho_step_5 : ∀ s : State (Fin 9), s.Sat (⟨⟨1, true⟩, ⟨0, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨1, true⟩, ⟨0, true⟩⟩)) := by decide

theorem rho_step_6 : ∀ s : State (Fin 9), s.Sat (⟨⟨1, true⟩, ⟨3, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨1, true⟩, ⟨3, true⟩⟩)) := by decide

theorem rho_step_7 : ∀ s : State (Fin 9), s.Sat (⟨⟨1, false⟩, ⟨4, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨1, false⟩, ⟨4, false⟩⟩)) := by decide

theorem rho_step_8 : ∀ s : State (Fin 9), s.Sat (⟨⟨1, true⟩, ⟨4, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨1, true⟩, ⟨4, true⟩⟩)) := by decide

theorem rho_step_9 : ∀ s : State (Fin 9), s.Sat (⟨⟨1, false⟩, ⟨6, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨1, false⟩, ⟨6, false⟩⟩)) := by decide

theorem rho_step_10 : ∀ s : State (Fin 9), s.Sat (⟨⟨1, true⟩, ⟨6, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨1, true⟩, ⟨6, true⟩⟩)) := by decide

theorem rho_step_11 : ∀ s : State (Fin 9), s.Sat (⟨⟨2, false⟩, ⟨7, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨2, false⟩, ⟨7, false⟩⟩)) := by decide

theorem rho_step_12 : ∀ s : State (Fin 9), s.Sat (⟨⟨2, true⟩, ⟨8, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨2, true⟩, ⟨8, true⟩⟩)) := by decide

theorem rho_step_13 : ∀ s : State (Fin 9), s.Sat (⟨⟨3, false⟩, ⟨0, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨3, false⟩, ⟨0, false⟩⟩)) := by decide

theorem rho_step_14 : ∀ s : State (Fin 9), s.Sat (⟨⟨3, true⟩, ⟨0, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨3, true⟩, ⟨0, true⟩⟩)) := by decide

theorem rho_step_15 : ∀ s : State (Fin 9), s.Sat (⟨⟨3, true⟩, ⟨6, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨3, true⟩, ⟨6, true⟩⟩)) := by decide

theorem rho_step_16 : ∀ s : State (Fin 9), s.Sat (⟨⟨4, false⟩, ⟨1, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨4, false⟩, ⟨1, false⟩⟩)) := by decide

theorem rho_step_17 : ∀ s : State (Fin 9), s.Sat (⟨⟨4, true⟩, ⟨1, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨4, true⟩, ⟨1, true⟩⟩)) := by decide

theorem rho_step_18 : ∀ s : State (Fin 9), s.Sat (⟨⟨4, false⟩, ⟨5, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨4, false⟩, ⟨5, false⟩⟩)) := by decide

theorem rho_step_19 : ∀ s : State (Fin 9), s.Sat (⟨⟨4, true⟩, ⟨7, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨4, true⟩, ⟨7, true⟩⟩)) := by decide

theorem rho_step_20 : ∀ s : State (Fin 9), s.Sat (⟨⟨5, true⟩, ⟨0, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨5, true⟩, ⟨0, true⟩⟩)) := by decide

theorem rho_step_21 : ∀ s : State (Fin 9), s.Sat (⟨⟨6, true⟩, ⟨0, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨6, true⟩, ⟨0, true⟩⟩)) := by decide

theorem rho_step_22 : ∀ s : State (Fin 9), s.Sat (⟨⟨6, false⟩, ⟨1, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨6, false⟩, ⟨1, false⟩⟩)) := by decide

theorem rho_step_23 : ∀ s : State (Fin 9), s.Sat (⟨⟨6, true⟩, ⟨1, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨6, true⟩, ⟨1, true⟩⟩)) := by decide

theorem rho_step_24 : ∀ s : State (Fin 9), s.Sat (⟨⟨6, false⟩, ⟨3, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨6, false⟩, ⟨3, false⟩⟩)) := by decide

theorem rho_step_25 : ∀ s : State (Fin 9), s.Sat (⟨⟨7, true⟩, ⟨0, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨7, true⟩, ⟨0, true⟩⟩)) := by decide

theorem rho_step_26 : ∀ s : State (Fin 9), s.Sat (⟨⟨7, false⟩, ⟨2, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨7, false⟩, ⟨2, false⟩⟩)) := by decide

theorem rho_step_27 : ∀ s : State (Fin 9), s.Sat (⟨⟨7, true⟩, ⟨3, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨7, true⟩, ⟨3, true⟩⟩)) := by decide

theorem rho_step_28 : ∀ s : State (Fin 9), s.Sat (⟨⟨7, false⟩, ⟨4, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨7, false⟩, ⟨4, false⟩⟩)) := by decide

theorem rho_step_29 : ∀ s : State (Fin 9), s.Sat (⟨⟨7, true⟩, ⟨5, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨7, true⟩, ⟨5, true⟩⟩)) := by decide

theorem rho_step_30 : ∀ s : State (Fin 9), s.Sat (⟨⟨8, true⟩, ⟨0, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨8, true⟩, ⟨0, true⟩⟩)) := by decide

theorem rho_step_31 : ∀ s : State (Fin 9), s.Sat (⟨⟨8, true⟩, ⟨2, true⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨8, true⟩, ⟨2, true⟩⟩)) := by decide

theorem rho_step_32 : ∀ s : State (Fin 9), s.Sat (⟨⟨8, false⟩, ⟨4, false⟩⟩ : Action (Fin 9)).pre →
    rho (enc s) ≤ 1 + rho (enc (step s ⟨⟨8, false⟩, ⟨4, false⟩⟩)) := by decide

theorem rho_step : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ actL → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by
  intro s a ha hp
  simp only [actL, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32
  · subst h0; exact rho_step_0 s hp
  · subst h1; exact rho_step_1 s hp
  · subst h2; exact rho_step_2 s hp
  · subst h3; exact rho_step_3 s hp
  · subst h4; exact rho_step_4 s hp
  · subst h5; exact rho_step_5 s hp
  · subst h6; exact rho_step_6 s hp
  · subst h7; exact rho_step_7 s hp
  · subst h8; exact rho_step_8 s hp
  · subst h9; exact rho_step_9 s hp
  · subst h10; exact rho_step_10 s hp
  · subst h11; exact rho_step_11 s hp
  · subst h12; exact rho_step_12 s hp
  · subst h13; exact rho_step_13 s hp
  · subst h14; exact rho_step_14 s hp
  · subst h15; exact rho_step_15 s hp
  · subst h16; exact rho_step_16 s hp
  · subst h17; exact rho_step_17 s hp
  · subst h18; exact rho_step_18 s hp
  · subst h19; exact rho_step_19 s hp
  · subst h20; exact rho_step_20 s hp
  · subst h21; exact rho_step_21 s hp
  · subst h22; exact rho_step_22 s hp
  · subst h23; exact rho_step_23 s hp
  · subst h24; exact rho_step_24 s hp
  · subst h25; exact rho_step_25 s hp
  · subst h26; exact rho_step_26 s hp
  · subst h27; exact rho_step_27 s hp
  · subst h28; exact rho_step_28 s hp
  · subst h29; exact rho_step_29 s hp
  · subst h30; exact rho_step_30 s hp
  · subst h31; exact rho_step_31 s hp
  · subst h32; exact rho_step_32 s hp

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

def plan : List (Action (Fin 9)) := [
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨7, false⟩, ⟨2, false⟩⟩,
  ⟨⟨8, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨5, true⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨8, false⟩⟩,
  ⟨⟨5, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨7, true⟩⟩,
  ⟨⟨8, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨7, true⟩, ⟨3, true⟩⟩,
  ⟨⟨2, false⟩, ⟨7, false⟩⟩,
  ⟨⟨3, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨6, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, false⟩, ⟨1, false⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨0, false⟩⟩,
  ⟨⟨7, false⟩, ⟨2, false⟩⟩,
  ⟨⟨4, true⟩, ⟨7, true⟩⟩,
  ⟨⟨1, false⟩, ⟨4, false⟩⟩,
  ⟨⟨7, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨1, true⟩⟩,
  ⟨⟨0, false⟩, ⟨6, false⟩⟩,
  ⟨⟨1, true⟩, ⟨0, true⟩⟩,
  ⟨⟨6, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨1, false⟩⟩]

theorem plan_valid : T.Valid T.init plan := by decide

theorem plan_goal : ∀ l ∈ T.goal, (run T.init plan).Sat l := by decide

theorem plan_solves : T.Solves plan := ⟨plan_valid, plan_goal⟩

theorem plan_len : plan.length = 51 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 51 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 51 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

theorem T_minLen : minLen T = 51 := le_antisymm T_minLen_le T_minLen_ge

theorem no_negation : ∀ a ∈ actL, a.eff.val = a.pre.val := by decide

theorem d0_2 : Dep T 0 2 := ⟨⟨⟨0, true⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
theorem d0_3 : Dep T 0 3 := ⟨⟨⟨0, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem d0_5 : Dep T 0 5 := ⟨⟨⟨0, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem d0_6 : Dep T 0 6 := ⟨⟨⟨0, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem d0_8 : Dep T 0 8 := ⟨⟨⟨0, false⟩, ⟨8, false⟩⟩, by decide, rfl, rfl⟩
theorem d1_0 : Dep T 1 0 := ⟨⟨⟨1, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem d1_3 : Dep T 1 3 := ⟨⟨⟨1, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem d1_4 : Dep T 1 4 := ⟨⟨⟨1, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem d1_6 : Dep T 1 6 := ⟨⟨⟨1, false⟩, ⟨6, false⟩⟩, by decide, rfl, rfl⟩
theorem d2_7 : Dep T 2 7 := ⟨⟨⟨2, false⟩, ⟨7, false⟩⟩, by decide, rfl, rfl⟩
theorem d2_8 : Dep T 2 8 := ⟨⟨⟨2, true⟩, ⟨8, true⟩⟩, by decide, rfl, rfl⟩
theorem d3_0 : Dep T 3 0 := ⟨⟨⟨3, false⟩, ⟨0, false⟩⟩, by decide, rfl, rfl⟩
theorem d3_6 : Dep T 3 6 := ⟨⟨⟨3, true⟩, ⟨6, true⟩⟩, by decide, rfl, rfl⟩
theorem d4_1 : Dep T 4 1 := ⟨⟨⟨4, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem d4_5 : Dep T 4 5 := ⟨⟨⟨4, false⟩, ⟨5, false⟩⟩, by decide, rfl, rfl⟩
theorem d4_7 : Dep T 4 7 := ⟨⟨⟨4, true⟩, ⟨7, true⟩⟩, by decide, rfl, rfl⟩
theorem d5_0 : Dep T 5 0 := ⟨⟨⟨5, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem d6_0 : Dep T 6 0 := ⟨⟨⟨6, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem d6_1 : Dep T 6 1 := ⟨⟨⟨6, false⟩, ⟨1, false⟩⟩, by decide, rfl, rfl⟩
theorem d6_3 : Dep T 6 3 := ⟨⟨⟨6, false⟩, ⟨3, false⟩⟩, by decide, rfl, rfl⟩
theorem d7_0 : Dep T 7 0 := ⟨⟨⟨7, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem d7_2 : Dep T 7 2 := ⟨⟨⟨7, false⟩, ⟨2, false⟩⟩, by decide, rfl, rfl⟩
theorem d7_3 : Dep T 7 3 := ⟨⟨⟨7, true⟩, ⟨3, true⟩⟩, by decide, rfl, rfl⟩
theorem d7_4 : Dep T 7 4 := ⟨⟨⟨7, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩
theorem d7_5 : Dep T 7 5 := ⟨⟨⟨7, true⟩, ⟨5, true⟩⟩, by decide, rfl, rfl⟩
theorem d8_0 : Dep T 8 0 := ⟨⟨⟨8, true⟩, ⟨0, true⟩⟩, by decide, rfl, rfl⟩
theorem d8_2 : Dep T 8 2 := ⟨⟨⟨8, true⟩, ⟨2, true⟩⟩, by decide, rfl, rfl⟩
theorem d8_4 : Dep T 8 4 := ⟨⟨⟨8, false⟩, ⟨4, false⟩⟩, by decide, rfl, rfl⟩

theorem reach_from_zero_1 : DepReach T 0 1 := (dep_single d0_6).trans (dep_single d6_1)
theorem reach_from_zero_2 : DepReach T 0 2 := dep_single d0_2
theorem reach_from_zero_3 : DepReach T 0 3 := dep_single d0_3
theorem reach_from_zero_4 : DepReach T 0 4 := (dep_single d0_8).trans (dep_single d8_4)
theorem reach_from_zero_5 : DepReach T 0 5 := dep_single d0_5
theorem reach_from_zero_6 : DepReach T 0 6 := dep_single d0_6
theorem reach_from_zero_7 : DepReach T 0 7 := (dep_single d0_2).trans (dep_single d2_7)
theorem reach_from_zero_8 : DepReach T 0 8 := dep_single d0_8

theorem reach_from_zero : ∀ v : Fin 9, DepReach T 0 v := by
  intro v
  fin_cases v
  · exact depReach_refl T 0
  · exact reach_from_zero_1
  · exact reach_from_zero_2
  · exact reach_from_zero_3
  · exact reach_from_zero_4
  · exact reach_from_zero_5
  · exact reach_from_zero_6
  · exact reach_from_zero_7
  · exact reach_from_zero_8

theorem reach_to_zero_1 : DepReach T 1 0 := dep_single d1_0
theorem reach_to_zero_2 : DepReach T 2 0 := (dep_single d2_7).trans (dep_single d7_0)
theorem reach_to_zero_3 : DepReach T 3 0 := dep_single d3_0
theorem reach_to_zero_4 : DepReach T 4 0 := (dep_single d4_1).trans (dep_single d1_0)
theorem reach_to_zero_5 : DepReach T 5 0 := dep_single d5_0
theorem reach_to_zero_6 : DepReach T 6 0 := dep_single d6_0
theorem reach_to_zero_7 : DepReach T 7 0 := dep_single d7_0
theorem reach_to_zero_8 : DepReach T 8 0 := dep_single d8_0

theorem reach_to_zero : ∀ u : Fin 9, DepReach T u 0 := by
  intro u
  fin_cases u
  · exact depReach_refl T 0
  · exact reach_to_zero_1
  · exact reach_to_zero_2
  · exact reach_to_zero_3
  · exact reach_to_zero_4
  · exact reach_to_zero_5
  · exact reach_to_zero_6
  · exact reach_to_zero_7
  · exact reach_to_zero_8

theorem one_class : ∀ u v : Fin 9, DepReach T u v := fun u v => (reach_to_zero u).trans (reach_from_zero v)

theorem oneClass_T : SCCRed.OneClass T := fun u _ v _ => one_class u v

theorem not_ranked : ¬ ∃ r : Fin 9 → ℕ, ACap.Ranked T r := by
  rintro ⟨r, h⟩
  have e0 : r 0 < r 2 := h ⟨⟨0, true⟩, ⟨2, true⟩⟩ (by decide)
  have e1 : r 2 < r 8 := h ⟨⟨2, true⟩, ⟨8, true⟩⟩ (by decide)
  have e2 : r 8 < r 0 := h ⟨⟨8, true⟩, ⟨0, true⟩⟩ (by decide)
  omega

theorem main :
    (∀ a ∈ T.acts, a.eff.val = a.pre.val) ∧ SCCRed.OneClass T ∧
      (¬ ∃ r : Fin 9 → ℕ, ACap.Ranked T r) ∧ minLen T = 51 :=
  ⟨fun a ha => no_negation a (by simpa [T] using ha), oneClass_T, not_ranked, T_minLen⟩

theorem gt_tri : minLen T > 45 := by rw [T_minLen]; decide

#print axioms Strips11.M4VCP9.V9.T_minLen
#print axioms Strips11.M4VCP9.V9.main

end V9

end M4VCP9
end Strips11
