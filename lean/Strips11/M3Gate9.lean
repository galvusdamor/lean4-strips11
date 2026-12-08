import Strips11.GateTrack
import Strips11.SCCReduction

/-!
  **`gateT` at `n = 9` has shortest plan exactly 53**, machine-checked, and it is one
  `D`-class (`M4Gate.gateT_oneClass`).  Together with `M3Rec9.lean` (`minLen T = 54`) this certifies
  that the frontier class `SCCRed.OneClass` at `n = 9` contains an instance of value 54, strictly
  above `gateT 8 = 53`.

  Axioms: propext, Classical.choice, Quot.sound.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

namespace Strips11
namespace M3Gate9

open Witness
open Strips11.ACap

def TK : Task (Fin 9) := M4Gate.gateT 8

def encv (s : State (Fin 9)) : ℕ := ∑ v : Fin 9, if s v then 2 ^ (v : ℕ) else 0

theorem encv_lt (s : State (Fin 9)) : encv s < 512 := by
  have h : ∀ t : State (Fin 9), encv t < 512 := by decide
  exact h s

def enc (s : State (Fin 9)) : Fin 512 := ⟨encv s, encv_lt s⟩

/-- Exact distance from the state to the goal state, as a balanced bit test. -/
def rhoAux (k : ℕ) : ℕ :=
  if k < 512 then (if k < 256 then (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 45 else 44) else (if k < 3 then 42 else 43)) else (if k < 6 then (if k < 5 then 40 else 39) else (if k < 7 then 41 else 42))) else (if k < 12 then (if k < 10 then (if k < 9 then 38 else 37) else (if k < 11 then 35 else 36)) else (if k < 14 then (if k < 13 then 39 else 38) else (if k < 15 then 40 else 41)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 36 else 35) else (if k < 19 then 33 else 34)) else (if k < 22 then (if k < 21 then 31 else 30) else (if k < 23 then 32 else 33))) else (if k < 28 then (if k < 26 then (if k < 25 then 37 else 36) else (if k < 27 then 34 else 35)) else (if k < 30 then (if k < 29 then 38 else 37) else (if k < 31 then 39 else 40))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 34 else 33) else (if k < 35 then 31 else 32)) else (if k < 38 then (if k < 37 then 29 else 28) else (if k < 39 then 30 else 31))) else (if k < 44 then (if k < 42 then (if k < 41 then 27 else 26) else (if k < 43 then 24 else 25)) else (if k < 46 then (if k < 45 then 28 else 27) else (if k < 47 then 29 else 30)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 35 else 34) else (if k < 51 then 32 else 33)) else (if k < 54 then (if k < 53 then 30 else 29) else (if k < 55 then 31 else 32))) else (if k < 60 then (if k < 58 then (if k < 57 then 36 else 35) else (if k < 59 then 33 else 34)) else (if k < 62 then (if k < 61 then 37 else 36) else (if k < 63 then 38 else 39)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 32 else 31) else (if k < 67 then 29 else 30)) else (if k < 70 then (if k < 69 then 27 else 26) else (if k < 71 then 28 else 29))) else (if k < 76 then (if k < 74 then (if k < 73 then 25 else 24) else (if k < 75 then 22 else 23)) else (if k < 78 then (if k < 77 then 26 else 25) else (if k < 79 then 27 else 28)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 23 else 22) else (if k < 83 then 20 else 21)) else (if k < 86 then (if k < 85 then 18 else 17) else (if k < 87 then 19 else 20))) else (if k < 92 then (if k < 90 then (if k < 89 then 24 else 23) else (if k < 91 then 21 else 22)) else (if k < 94 then (if k < 93 then 25 else 24) else (if k < 95 then 26 else 27))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 33 else 32) else (if k < 99 then 30 else 31)) else (if k < 102 then (if k < 101 then 28 else 27) else (if k < 103 then 29 else 30))) else (if k < 108 then (if k < 106 then (if k < 105 then 26 else 25) else (if k < 107 then 23 else 24)) else (if k < 110 then (if k < 109 then 27 else 26) else (if k < 111 then 28 else 29)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 34 else 33) else (if k < 115 then 31 else 32)) else (if k < 118 then (if k < 117 then 29 else 28) else (if k < 119 then 30 else 31))) else (if k < 124 then (if k < 122 then (if k < 121 then 35 else 34) else (if k < 123 then 32 else 33)) else (if k < 126 then (if k < 125 then 36 else 35) else (if k < 127 then 37 else 38))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 30 else 29) else (if k < 131 then 27 else 28)) else (if k < 134 then (if k < 133 then 25 else 24) else (if k < 135 then 26 else 27))) else (if k < 140 then (if k < 138 then (if k < 137 then 23 else 22) else (if k < 139 then 20 else 21)) else (if k < 142 then (if k < 141 then 24 else 23) else (if k < 143 then 25 else 26)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 21 else 20) else (if k < 147 then 18 else 19)) else (if k < 150 then (if k < 149 then 16 else 15) else (if k < 151 then 17 else 18))) else (if k < 156 then (if k < 154 then (if k < 153 then 22 else 21) else (if k < 155 then 19 else 20)) else (if k < 158 then (if k < 157 then 23 else 22) else (if k < 159 then 24 else 25))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 19 else 18) else (if k < 163 then 16 else 17)) else (if k < 166 then (if k < 165 then 14 else 13) else (if k < 167 then 15 else 16))) else (if k < 172 then (if k < 170 then (if k < 169 then 12 else 11) else (if k < 171 then 9 else 10)) else (if k < 174 then (if k < 173 then 13 else 12) else (if k < 175 then 14 else 15)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 20 else 19) else (if k < 179 then 17 else 18)) else (if k < 182 then (if k < 181 then 15 else 14) else (if k < 183 then 16 else 17))) else (if k < 188 then (if k < 186 then (if k < 185 then 21 else 20) else (if k < 187 then 18 else 19)) else (if k < 190 then (if k < 189 then 22 else 21) else (if k < 191 then 23 else 24)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 31 else 30) else (if k < 195 then 28 else 29)) else (if k < 198 then (if k < 197 then 26 else 25) else (if k < 199 then 27 else 28))) else (if k < 204 then (if k < 202 then (if k < 201 then 24 else 23) else (if k < 203 then 21 else 22)) else (if k < 206 then (if k < 205 then 25 else 24) else (if k < 207 then 26 else 27)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 22 else 21) else (if k < 211 then 19 else 20)) else (if k < 214 then (if k < 213 then 17 else 16) else (if k < 215 then 18 else 19))) else (if k < 220 then (if k < 218 then (if k < 217 then 23 else 22) else (if k < 219 then 20 else 21)) else (if k < 222 then (if k < 221 then 24 else 23) else (if k < 223 then 25 else 26))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 32 else 31) else (if k < 227 then 29 else 30)) else (if k < 230 then (if k < 229 then 27 else 26) else (if k < 231 then 28 else 29))) else (if k < 236 then (if k < 234 then (if k < 233 then 25 else 24) else (if k < 235 then 22 else 23)) else (if k < 238 then (if k < 237 then 26 else 25) else (if k < 239 then 27 else 28)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 33 else 32) else (if k < 243 then 30 else 31)) else (if k < 246 then (if k < 245 then 28 else 27) else (if k < 247 then 29 else 30))) else (if k < 252 then (if k < 250 then (if k < 249 then 34 else 33) else (if k < 251 then 31 else 32)) else (if k < 254 then (if k < 253 then 35 else 34) else (if k < 255 then 36 else 37)))))))) else (if k < 384 then (if k < 320 then (if k < 288 then (if k < 272 then (if k < 264 then (if k < 260 then (if k < 258 then (if k < 257 then 46 else 45) else (if k < 259 then 43 else 44)) else (if k < 262 then (if k < 261 then 41 else 40) else (if k < 263 then 42 else 43))) else (if k < 268 then (if k < 266 then (if k < 265 then 39 else 38) else (if k < 267 then 36 else 37)) else (if k < 270 then (if k < 269 then 40 else 39) else (if k < 271 then 41 else 42)))) else (if k < 280 then (if k < 276 then (if k < 274 then (if k < 273 then 37 else 36) else (if k < 275 then 34 else 35)) else (if k < 278 then (if k < 277 then 32 else 31) else (if k < 279 then 33 else 34))) else (if k < 284 then (if k < 282 then (if k < 281 then 38 else 37) else (if k < 283 then 35 else 36)) else (if k < 286 then (if k < 285 then 39 else 38) else (if k < 287 then 40 else 41))))) else (if k < 304 then (if k < 296 then (if k < 292 then (if k < 290 then (if k < 289 then 35 else 34) else (if k < 291 then 32 else 33)) else (if k < 294 then (if k < 293 then 30 else 29) else (if k < 295 then 31 else 32))) else (if k < 300 then (if k < 298 then (if k < 297 then 28 else 27) else (if k < 299 then 7 else 26)) else (if k < 302 then (if k < 301 then 29 else 28) else (if k < 303 then 30 else 31)))) else (if k < 312 then (if k < 308 then (if k < 306 then (if k < 305 then 36 else 35) else (if k < 307 then 33 else 34)) else (if k < 310 then (if k < 309 then 31 else 30) else (if k < 311 then 32 else 33))) else (if k < 316 then (if k < 314 then (if k < 313 then 37 else 36) else (if k < 315 then 34 else 35)) else (if k < 318 then (if k < 317 then 38 else 37) else (if k < 319 then 39 else 40)))))) else (if k < 352 then (if k < 336 then (if k < 328 then (if k < 324 then (if k < 322 then (if k < 321 then 33 else 32) else (if k < 323 then 30 else 31)) else (if k < 326 then (if k < 325 then 28 else 27) else (if k < 327 then 29 else 30))) else (if k < 332 then (if k < 330 then (if k < 329 then 26 else 25) else (if k < 331 then 5 else 24)) else (if k < 334 then (if k < 333 then 27 else 26) else (if k < 335 then 28 else 29)))) else (if k < 344 then (if k < 340 then (if k < 338 then (if k < 337 then 24 else 23) else (if k < 339 then 3 else 22)) else (if k < 342 then (if k < 341 then 1 else 0) else (if k < 343 then 2 else 21))) else (if k < 348 then (if k < 346 then (if k < 345 then 25 else 24) else (if k < 347 then 4 else 23)) else (if k < 350 then (if k < 349 then 26 else 25) else (if k < 351 then 27 else 28))))) else (if k < 368 then (if k < 360 then (if k < 356 then (if k < 354 then (if k < 353 then 34 else 33) else (if k < 355 then 31 else 32)) else (if k < 358 then (if k < 357 then 29 else 28) else (if k < 359 then 30 else 31))) else (if k < 364 then (if k < 362 then (if k < 361 then 27 else 26) else (if k < 363 then 6 else 25)) else (if k < 366 then (if k < 365 then 28 else 27) else (if k < 367 then 29 else 30)))) else (if k < 376 then (if k < 372 then (if k < 370 then (if k < 369 then 35 else 34) else (if k < 371 then 32 else 33)) else (if k < 374 then (if k < 373 then 30 else 29) else (if k < 375 then 31 else 32))) else (if k < 380 then (if k < 378 then (if k < 377 then 36 else 35) else (if k < 379 then 33 else 34)) else (if k < 382 then (if k < 381 then 37 else 36) else (if k < 383 then 38 else 39))))))) else (if k < 448 then (if k < 416 then (if k < 400 then (if k < 392 then (if k < 388 then (if k < 386 then (if k < 385 then 47 else 46) else (if k < 387 then 44 else 45)) else (if k < 390 then (if k < 389 then 42 else 41) else (if k < 391 then 43 else 44))) else (if k < 396 then (if k < 394 then (if k < 393 then 40 else 39) else (if k < 395 then 37 else 38)) else (if k < 398 then (if k < 397 then 41 else 40) else (if k < 399 then 42 else 43)))) else (if k < 408 then (if k < 404 then (if k < 402 then (if k < 401 then 38 else 37) else (if k < 403 then 35 else 36)) else (if k < 406 then (if k < 405 then 33 else 32) else (if k < 407 then 34 else 35))) else (if k < 412 then (if k < 410 then (if k < 409 then 39 else 38) else (if k < 411 then 36 else 37)) else (if k < 414 then (if k < 413 then 40 else 39) else (if k < 415 then 41 else 42))))) else (if k < 432 then (if k < 424 then (if k < 420 then (if k < 418 then (if k < 417 then 36 else 35) else (if k < 419 then 33 else 34)) else (if k < 422 then (if k < 421 then 31 else 30) else (if k < 423 then 32 else 33))) else (if k < 428 then (if k < 426 then (if k < 425 then 29 else 28) else (if k < 427 then 8 else 27)) else (if k < 430 then (if k < 429 then 30 else 29) else (if k < 431 then 31 else 32)))) else (if k < 440 then (if k < 436 then (if k < 434 then (if k < 433 then 37 else 36) else (if k < 435 then 34 else 35)) else (if k < 438 then (if k < 437 then 32 else 31) else (if k < 439 then 33 else 34))) else (if k < 444 then (if k < 442 then (if k < 441 then 38 else 37) else (if k < 443 then 35 else 36)) else (if k < 446 then (if k < 445 then 39 else 38) else (if k < 447 then 40 else 41)))))) else (if k < 480 then (if k < 464 then (if k < 456 then (if k < 452 then (if k < 450 then (if k < 449 then 48 else 47) else (if k < 451 then 45 else 46)) else (if k < 454 then (if k < 453 then 43 else 42) else (if k < 455 then 44 else 45))) else (if k < 460 then (if k < 458 then (if k < 457 then 41 else 40) else (if k < 459 then 38 else 39)) else (if k < 462 then (if k < 461 then 42 else 41) else (if k < 463 then 43 else 44)))) else (if k < 472 then (if k < 468 then (if k < 466 then (if k < 465 then 39 else 38) else (if k < 467 then 36 else 37)) else (if k < 470 then (if k < 469 then 34 else 33) else (if k < 471 then 35 else 36))) else (if k < 476 then (if k < 474 then (if k < 473 then 40 else 39) else (if k < 475 then 37 else 38)) else (if k < 478 then (if k < 477 then 41 else 40) else (if k < 479 then 42 else 43))))) else (if k < 496 then (if k < 488 then (if k < 484 then (if k < 482 then (if k < 481 then 49 else 48) else (if k < 483 then 46 else 47)) else (if k < 486 then (if k < 485 then 44 else 43) else (if k < 487 then 45 else 46))) else (if k < 492 then (if k < 490 then (if k < 489 then 42 else 41) else (if k < 491 then 39 else 40)) else (if k < 494 then (if k < 493 then 43 else 42) else (if k < 495 then 44 else 45)))) else (if k < 504 then (if k < 500 then (if k < 498 then (if k < 497 then 50 else 49) else (if k < 499 then 47 else 48)) else (if k < 502 then (if k < 501 then 45 else 44) else (if k < 503 then 46 else 47))) else (if k < 508 then (if k < 506 then (if k < 505 then 51 else 50) else (if k < 507 then 48 else 49)) else (if k < 510 then (if k < 509 then 52 else 51) else (if k < 511 then 53 else 1000))))))))) else 1000

def rho (i : Fin 512) : ℕ := rhoAux (i : ℕ)

theorem rho_init : rho (enc TK.init) = 53 := by decide

theorem rho_goal : ∀ s : State (Fin 9), (∀ l ∈ TK.goal, s.Sat l) → rho (enc s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ TK.acts → s.Sat a.pre →
    rho (enc s) ≤ 1 + rho (enc (step s a)) := by decide

theorem length_lower_aux :
    ∀ (s : State (Fin 9)) (π : List (Action (Fin 9))), TK.Valid s π →
      (∀ l ∈ TK.goal, (run s π).Sat l) → rho (enc s) ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho (enc s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (enc s) ≤ 1 + rho (enc (step s a)) :=
        rho_step s a ha hp
      have h2 : rho (enc (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- A shortest plan. -/
def plan : List (Action (Fin 9)) := [
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨8, false⟩⟩,
  ⟨⟨8, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨8, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨5, false⟩, ⟨6, false⟩⟩,
  ⟨⟨8, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨5, true⟩⟩,
  ⟨⟨8, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨4, false⟩⟩,
  ⟨⟨8, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨8, false⟩, ⟨0, false⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨2, false⟩⟩,
  ⟨⟨8, false⟩, ⟨0, true⟩⟩,
  ⟨⟨0, true⟩, ⟨1, true⟩⟩,
  ⟨⟨8, false⟩, ⟨0, false⟩⟩,
  ⟨⟨7, true⟩, ⟨8, true⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨5, true⟩, ⟨6, true⟩⟩,
  ⟨⟨4, false⟩, ⟨5, false⟩⟩,
  ⟨⟨3, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨2, true⟩⟩,
  ⟨⟨0, false⟩, ⟨1, false⟩⟩,
  ⟨⟨8, true⟩, ⟨0, true⟩⟩
  ]

theorem plan_solves : TK.Solves plan := by decide
theorem plan_len : plan.length = 53 := by decide
theorem TK_solvable : TK.Solvable := ⟨plan, plan_solves⟩

theorem TK_minLen_le : minLen TK ≤ 53 := by
  have h := minLen_le (T := TK) plan_solves
  rwa [plan_len] at h

theorem TK_minLen_ge : 53 ≤ minLen TK := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := TK) TK_solvable
  have h := length_lower_aux TK.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **`minLen (gateT 8) = 53`.** -/
theorem TK_minLen : minLen TK = 53 := le_antisymm TK_minLen_le TK_minLen_ge

end M3Gate9
end Strips11

#print axioms Strips11.M3Gate9.TK_minLen
