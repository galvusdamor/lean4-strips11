/-
  **TWO GOAL LITERALS ATTAIN `tri(n)` AT n = 9** (swarm smw55kcow, member m9; addendum 170).

      T_goal_card  :  |goal| = 2
      T_minLen     :  minLen T = 45 = tri(9) = 9*10/2
      T_minLen_eq_tri, T_gt_half_square

  `n = 9`, and the read->write digraph is ONE SCC on all 9 variables (assistant-verified by its own
  BFS from the stated actions and goal, which also reproduced the value).  With `TwoGoal8b` (36 at n = 8)
  and `Cert6Two` (21 at n = 6) the two-goal triangular law is certified at n = 6, 8, 9, 10.
  Certificates: exact distance-to-goal potential (kernel-evaluated) plus an explicit shortest plan.

  THE MECHANISM IS NOT YET A THEOREM: a permutation plus one first-guard per sweep gives sweeps of
  lengths `n, n-1, ..., 1`, hence a solving plan of length `tri(n)` for EVERY `n`.  If that is
  machine-checked it is an all-`n` UPPER bound with `|G| = 2` -- the natural next target.  No all-`n`
  LOWER bound exists, and maximality over all two-goal tasks is NOT claimed.

  Note: 45 is the TWO-GOAL maximum, not a ladder record (the unrestricted maxima at n = 9 are
  65 and 80 respectively).

  Axioms: propext, Classical.choice, Quot.sound.
-/
/-
  TWO GOAL LITERALS ATTAIN THE TRIANGULAR BOUND AT n = 9 (swarm smw55kcow, member m9).

  Instance: `n = 9`, `24` actions, `init = 0^9`, two goal literals (x7 = 1, x1 = 0).

      T_minLen     :  minLen T = 45 = 9*10/2      (the TRIANGULAR value)
      T_goal_card  :  T.goal.card = 2

  Certificate: `rho` is the exact distance from each state into the goal subcube, written as a
  balanced decision tree on the state code so that the kernel evaluates it in 9 bit tests; 512 of
  the `512` codes can reach the goal, the rest are set to `0` (which only weakens the potential
  where it is never used).  `length_lower_aux` is the resulting potential induction and `plan` is
  an explicit `45`-step solution, so both bounds are kernel-checked.

  Axioms: propext, Classical.choice, Quot.sound.
-/
import Strips11.Path6

set_option maxRecDepth 40000
set_option maxHeartbeats 32000000

namespace Strips11

namespace TwoGoal9

open Witness

/-- The two goal literals. -/
def goalL : List (Lit (Fin 9)) := [⟨7, true⟩, ⟨1, false⟩]

/-- The action set. -/
def actL : List (Action (Fin 9)) := [
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨1, true⟩, ⟨7, true⟩⟩,
  ⟨⟨2, false⟩, ⟨5, false⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, false⟩, ⟨6, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨4, true⟩, ⟨8, true⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨7, false⟩, ⟨5, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨7, true⟩, ⟨8, false⟩⟩,
  ⟨⟨8, false⟩, ⟨4, false⟩⟩,
  ⟨⟨8, true⟩, ⟨0, true⟩⟩,
  ⟨⟨8, true⟩, ⟨3, true⟩⟩,
  ]

/-- The task: all-false start, two goal literals. -/
def T : Task (Fin 9) :=
  { init := fun _ => false, goal := goalL.toFinset, acts := actL.toFinset }

/-- The state code `∑ v, 2^v · [x_v = 1]`. -/
def encv (s : State (Fin 9)) : ℕ :=
  (if s 0 then 1 else 0) +
  (if s 1 then 2 else 0) +
  (if s 2 then 4 else 0) +
  (if s 3 then 8 else 0) +
  (if s 4 then 16 else 0) +
  (if s 5 then 32 else 0) +
  (if s 6 then 64 else 0) +
  (if s 7 then 128 else 0) +
  (if s 8 then 256 else 0)

/-- Exact distance from the state code to the goal subcube (`0` where there is none). -/
def rho (i : ℕ) : ℕ :=
  (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 45
                  else 28)
                else (if i < 3 then 5
                  else 5))
              else (if i < 6 then (if i < 5 then 27
                  else 27)
                else (if i < 7 then 5
                  else 5)))
            else (if i < 12 then (if i < 10 then (if i < 9 then 14
                  else 14)
                else (if i < 11 then 13
                  else 13))
              else (if i < 14 then (if i < 13 then 26
                  else 26)
                else (if i < 15 then 25
                  else 25))))
          else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 6
                  else 6)
                else (if i < 19 then 5
                  else 5))
              else (if i < 22 then (if i < 21 then 6
                  else 6)
                else (if i < 23 then 5
                  else 5)))
            else (if i < 28 then (if i < 26 then (if i < 25 then 7
                  else 7)
                else (if i < 27 then 8
                  else 8))
              else (if i < 30 then (if i < 29 then 7
                  else 7)
                else (if i < 31 then 8
                  else 8)))))
        else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 44
                  else 29)
                else (if i < 35 then 5
                  else 5))
              else (if i < 38 then (if i < 37 then 43
                  else 30)
                else (if i < 39 then 5
                  else 5)))
            else (if i < 44 then (if i < 42 then (if i < 41 then 14
                  else 14)
                else (if i < 43 then 13
                  else 13))
              else (if i < 46 then (if i < 45 then 42
                  else 31)
                else (if i < 47 then 41
                  else 32))))
          else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 6
                  else 6)
                else (if i < 51 then 5
                  else 5))
              else (if i < 54 then (if i < 53 then 6
                  else 6)
                else (if i < 55 then 5
                  else 5)))
            else (if i < 60 then (if i < 58 then (if i < 57 then 7
                  else 7)
                else (if i < 59 then 8
                  else 8))
              else (if i < 62 then (if i < 61 then 7
                  else 7)
                else (if i < 63 then 8
                  else 8))))))
      else (if i < 96 then (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 1
                  else 1)
                else (if i < 67 then 2
                  else 2))
              else (if i < 70 then (if i < 69 then 1
                  else 1)
                else (if i < 71 then 2
                  else 2)))
            else (if i < 76 then (if i < 74 then (if i < 73 then 1
                  else 1)
                else (if i < 75 then 2
                  else 2))
              else (if i < 78 then (if i < 77 then 1
                  else 1)
                else (if i < 79 then 2
                  else 2))))
          else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 1
                  else 1)
                else (if i < 83 then 2
                  else 2))
              else (if i < 86 then (if i < 85 then 1
                  else 1)
                else (if i < 87 then 2
                  else 2)))
            else (if i < 92 then (if i < 90 then (if i < 89 then 1
                  else 1)
                else (if i < 91 then 2
                  else 2))
              else (if i < 94 then (if i < 93 then 1
                  else 1)
                else (if i < 95 then 2
                  else 2)))))
        else (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 1
                  else 1)
                else (if i < 99 then 2
                  else 2))
              else (if i < 102 then (if i < 101 then 1
                  else 1)
                else (if i < 103 then 2
                  else 2)))
            else (if i < 108 then (if i < 106 then (if i < 105 then 1
                  else 1)
                else (if i < 107 then 2
                  else 2))
              else (if i < 110 then (if i < 109 then 1
                  else 1)
                else (if i < 111 then 2
                  else 2))))
          else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 1
                  else 1)
                else (if i < 115 then 2
                  else 2))
              else (if i < 118 then (if i < 117 then 1
                  else 1)
                else (if i < 119 then 2
                  else 2)))
            else (if i < 124 then (if i < 122 then (if i < 121 then 1
                  else 1)
                else (if i < 123 then 2
                  else 2))
              else (if i < 126 then (if i < 125 then 1
                  else 1)
                else (if i < 127 then 2
                  else 2)))))))
    else (if i < 192 then (if i < 160 then (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 0
                  else 0)
                else (if i < 131 then 4
                  else 4))
              else (if i < 134 then (if i < 133 then 0
                  else 0)
                else (if i < 135 then 4
                  else 4)))
            else (if i < 140 then (if i < 138 then (if i < 137 then 0
                  else 0)
                else (if i < 139 then 12
                  else 12))
              else (if i < 142 then (if i < 141 then 0
                  else 0)
                else (if i < 143 then 24
                  else 24))))
          else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 0
                  else 0)
                else (if i < 147 then 4
                  else 4))
              else (if i < 150 then (if i < 149 then 0
                  else 0)
                else (if i < 151 then 4
                  else 4)))
            else (if i < 156 then (if i < 154 then (if i < 153 then 0
                  else 0)
                else (if i < 155 then 9
                  else 9))
              else (if i < 158 then (if i < 157 then 0
                  else 0)
                else (if i < 159 then 9
                  else 9)))))
        else (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 0
                  else 0)
                else (if i < 163 then 4
                  else 4))
              else (if i < 166 then (if i < 165 then 0
                  else 0)
                else (if i < 167 then 4
                  else 4)))
            else (if i < 172 then (if i < 170 then (if i < 169 then 0
                  else 0)
                else (if i < 171 then 12
                  else 12))
              else (if i < 174 then (if i < 173 then 0
                  else 0)
                else (if i < 175 then 40
                  else 33))))
          else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 0
                  else 0)
                else (if i < 179 then 4
                  else 4))
              else (if i < 182 then (if i < 181 then 0
                  else 0)
                else (if i < 183 then 4
                  else 4)))
            else (if i < 188 then (if i < 186 then (if i < 185 then 0
                  else 0)
                else (if i < 187 then 9
                  else 9))
              else (if i < 190 then (if i < 189 then 0
                  else 0)
                else (if i < 191 then 9
                  else 9))))))
      else (if i < 224 then (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 0
                  else 0)
                else (if i < 195 then 3
                  else 3))
              else (if i < 198 then (if i < 197 then 0
                  else 0)
                else (if i < 199 then 3
                  else 3)))
            else (if i < 204 then (if i < 202 then (if i < 201 then 0
                  else 0)
                else (if i < 203 then 11
                  else 11))
              else (if i < 206 then (if i < 205 then 0
                  else 0)
                else (if i < 207 then 23
                  else 23))))
          else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 0
                  else 0)
                else (if i < 211 then 3
                  else 3))
              else (if i < 214 then (if i < 213 then 0
                  else 0)
                else (if i < 215 then 3
                  else 3)))
            else (if i < 220 then (if i < 218 then (if i < 217 then 0
                  else 0)
                else (if i < 219 then 10
                  else 10))
              else (if i < 222 then (if i < 221 then 0
                  else 0)
                else (if i < 223 then 22
                  else 22)))))
        else (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 0
                  else 0)
                else (if i < 227 then 3
                  else 3))
              else (if i < 230 then (if i < 229 then 0
                  else 0)
                else (if i < 231 then 3
                  else 3)))
            else (if i < 236 then (if i < 234 then (if i < 233 then 0
                  else 0)
                else (if i < 235 then 11
                  else 11))
              else (if i < 238 then (if i < 237 then 0
                  else 0)
                else (if i < 239 then 39
                  else 34))))
          else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 0
                  else 0)
                else (if i < 243 then 3
                  else 3))
              else (if i < 246 then (if i < 245 then 0
                  else 0)
                else (if i < 247 then 3
                  else 3)))
            else (if i < 252 then (if i < 250 then (if i < 249 then 0
                  else 0)
                else (if i < 251 then 10
                  else 10))
              else (if i < 254 then (if i < 253 then 0
                  else 0)
                else (if i < 255 then 38
                  else 35))))))))
  else (if i < 384 then (if i < 320 then (if i < 288 then (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 15
                  else 15)
                else (if i < 259 then 5
                  else 5))
              else (if i < 262 then (if i < 261 then 16
                  else 16)
                else (if i < 263 then 5
                  else 5)))
            else (if i < 268 then (if i < 266 then (if i < 265 then 14
                  else 14)
                else (if i < 267 then 13
                  else 13))
              else (if i < 270 then (if i < 269 then 17
                  else 17)
                else (if i < 271 then 18
                  else 18))))
          else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 6
                  else 6)
                else (if i < 275 then 5
                  else 5))
              else (if i < 278 then (if i < 277 then 6
                  else 6)
                else (if i < 279 then 5
                  else 5)))
            else (if i < 284 then (if i < 282 then (if i < 281 then 7
                  else 7)
                else (if i < 283 then 8
                  else 8))
              else (if i < 286 then (if i < 285 then 7
                  else 7)
                else (if i < 287 then 8
                  else 8)))))
        else (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then 15
                  else 15)
                else (if i < 291 then 5
                  else 5))
              else (if i < 294 then (if i < 293 then 16
                  else 16)
                else (if i < 295 then 5
                  else 5)))
            else (if i < 300 then (if i < 298 then (if i < 297 then 14
                  else 14)
                else (if i < 299 then 13
                  else 13))
              else (if i < 302 then (if i < 301 then 17
                  else 17)
                else (if i < 303 then 18
                  else 18))))
          else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then 6
                  else 6)
                else (if i < 307 then 5
                  else 5))
              else (if i < 310 then (if i < 309 then 6
                  else 6)
                else (if i < 311 then 5
                  else 5)))
            else (if i < 316 then (if i < 314 then (if i < 313 then 7
                  else 7)
                else (if i < 315 then 8
                  else 8))
              else (if i < 318 then (if i < 317 then 7
                  else 7)
                else (if i < 319 then 8
                  else 8))))))
      else (if i < 352 then (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then 1
                  else 1)
                else (if i < 323 then 2
                  else 2))
              else (if i < 326 then (if i < 325 then 1
                  else 1)
                else (if i < 327 then 2
                  else 2)))
            else (if i < 332 then (if i < 330 then (if i < 329 then 1
                  else 1)
                else (if i < 331 then 2
                  else 2))
              else (if i < 334 then (if i < 333 then 1
                  else 1)
                else (if i < 335 then 2
                  else 2))))
          else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then 1
                  else 1)
                else (if i < 339 then 2
                  else 2))
              else (if i < 342 then (if i < 341 then 1
                  else 1)
                else (if i < 343 then 2
                  else 2)))
            else (if i < 348 then (if i < 346 then (if i < 345 then 1
                  else 1)
                else (if i < 347 then 2
                  else 2))
              else (if i < 350 then (if i < 349 then 1
                  else 1)
                else (if i < 351 then 2
                  else 2)))))
        else (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then 1
                  else 1)
                else (if i < 355 then 2
                  else 2))
              else (if i < 358 then (if i < 357 then 1
                  else 1)
                else (if i < 359 then 2
                  else 2)))
            else (if i < 364 then (if i < 362 then (if i < 361 then 1
                  else 1)
                else (if i < 363 then 2
                  else 2))
              else (if i < 366 then (if i < 365 then 1
                  else 1)
                else (if i < 367 then 2
                  else 2))))
          else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then 1
                  else 1)
                else (if i < 371 then 2
                  else 2))
              else (if i < 374 then (if i < 373 then 1
                  else 1)
                else (if i < 375 then 2
                  else 2)))
            else (if i < 380 then (if i < 378 then (if i < 377 then 1
                  else 1)
                else (if i < 379 then 2
                  else 2))
              else (if i < 382 then (if i < 381 then 1
                  else 1)
                else (if i < 383 then 2
                  else 2)))))))
    else (if i < 448 then (if i < 416 then (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then 0
                  else 0)
                else (if i < 387 then 4
                  else 4))
              else (if i < 390 then (if i < 389 then 0
                  else 0)
                else (if i < 391 then 4
                  else 4)))
            else (if i < 396 then (if i < 394 then (if i < 393 then 0
                  else 0)
                else (if i < 395 then 12
                  else 12))
              else (if i < 398 then (if i < 397 then 0
                  else 0)
                else (if i < 399 then 19
                  else 19))))
          else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then 0
                  else 0)
                else (if i < 403 then 4
                  else 4))
              else (if i < 406 then (if i < 405 then 0
                  else 0)
                else (if i < 407 then 4
                  else 4)))
            else (if i < 412 then (if i < 410 then (if i < 409 then 0
                  else 0)
                else (if i < 411 then 9
                  else 9))
              else (if i < 414 then (if i < 413 then 0
                  else 0)
                else (if i < 415 then 9
                  else 9)))))
        else (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then 0
                  else 0)
                else (if i < 419 then 4
                  else 4))
              else (if i < 422 then (if i < 421 then 0
                  else 0)
                else (if i < 423 then 4
                  else 4)))
            else (if i < 428 then (if i < 426 then (if i < 425 then 0
                  else 0)
                else (if i < 427 then 12
                  else 12))
              else (if i < 430 then (if i < 429 then 0
                  else 0)
                else (if i < 431 then 19
                  else 19))))
          else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then 0
                  else 0)
                else (if i < 435 then 4
                  else 4))
              else (if i < 438 then (if i < 437 then 0
                  else 0)
                else (if i < 439 then 4
                  else 4)))
            else (if i < 444 then (if i < 442 then (if i < 441 then 0
                  else 0)
                else (if i < 443 then 9
                  else 9))
              else (if i < 446 then (if i < 445 then 0
                  else 0)
                else (if i < 447 then 9
                  else 9))))))
      else (if i < 480 then (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then 0
                  else 0)
                else (if i < 451 then 3
                  else 3))
              else (if i < 454 then (if i < 453 then 0
                  else 0)
                else (if i < 455 then 3
                  else 3)))
            else (if i < 460 then (if i < 458 then (if i < 457 then 0
                  else 0)
                else (if i < 459 then 11
                  else 11))
              else (if i < 462 then (if i < 461 then 0
                  else 0)
                else (if i < 463 then 20
                  else 20))))
          else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then 0
                  else 0)
                else (if i < 467 then 3
                  else 3))
              else (if i < 470 then (if i < 469 then 0
                  else 0)
                else (if i < 471 then 3
                  else 3)))
            else (if i < 476 then (if i < 474 then (if i < 473 then 0
                  else 0)
                else (if i < 475 then 10
                  else 10))
              else (if i < 478 then (if i < 477 then 0
                  else 0)
                else (if i < 479 then 21
                  else 21)))))
        else (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then 0
                  else 0)
                else (if i < 483 then 3
                  else 3))
              else (if i < 486 then (if i < 485 then 0
                  else 0)
                else (if i < 487 then 3
                  else 3)))
            else (if i < 492 then (if i < 490 then (if i < 489 then 0
                  else 0)
                else (if i < 491 then 11
                  else 11))
              else (if i < 494 then (if i < 493 then 0
                  else 0)
                else (if i < 495 then 20
                  else 20))))
          else (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then 0
                  else 0)
                else (if i < 499 then 3
                  else 3))
              else (if i < 502 then (if i < 501 then 0
                  else 0)
                else (if i < 503 then 3
                  else 3)))
            else (if i < 508 then (if i < 506 then (if i < 505 then 0
                  else 0)
                else (if i < 507 then 10
                  else 10))
              else (if i < 510 then (if i < 509 then 0
                  else 0)
                else (if i < 511 then 37
                  else 36)))))))))

theorem rho_init : rho (encv T.init) = 45 := by decide

theorem rho_goal : ∀ s : State (Fin 9), (∀ l ∈ T.goal, s.Sat l) → rho (encv s) = 0 := by decide

theorem rho_step : ∀ (s : State (Fin 9)) (a : Action (Fin 9)), a ∈ actL → s.Sat a.pre →
    rho (encv s) ≤ 1 + rho (encv (step s a)) := by decide

/-- The potential induction: `rho` decreases by at most one per step. -/
theorem length_lower_aux :
    ∀ (s : State (Fin 9)) (π : List (Action (Fin 9))), T.Valid s π →
      (∀ l ∈ T.goal, (run s π).Sat l) → rho (encv s) ≤ π.length
  | s, [], hv, hg => by
      have h0 : rho (encv s) = 0 := rho_goal s hg
      simp [h0]
  | s, a :: t, hv, hg => by
      obtain ⟨ha, hp, ht⟩ := hv
      have h1 : rho (encv s) ≤ 1 + rho (encv (step s a)) :=
        rho_step s a (by simpa [T] using ha) hp
      have h2 : rho (encv (step s a)) ≤ t.length := length_lower_aux (step s a) t ht hg
      simp only [List.length_cons]
      omega

/-- An explicit shortest plan, of length 45. -/
def plan : List (Action (Fin 9)) := [
  ⟨⟨7, false⟩, ⟨5, true⟩⟩,
  ⟨⟨5, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨8, true⟩⟩,
  ⟨⟨8, true⟩, ⟨0, true⟩⟩,
  ⟨⟨7, true⟩, ⟨8, false⟩⟩,
  ⟨⟨8, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨2, false⟩, ⟨5, false⟩⟩,
  ⟨⟨0, true⟩, ⟨2, true⟩⟩,
  ⟨⟨2, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨4, true⟩, ⟨8, true⟩⟩,
  ⟨⟨5, false⟩, ⟨4, false⟩⟩,
  ⟨⟨4, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨3, false⟩, ⟨2, false⟩⟩,
  ⟨⟨8, true⟩, ⟨3, true⟩⟩,
  ⟨⟨3, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨6, true⟩, ⟨4, true⟩⟩,
  ⟨⟨2, false⟩, ⟨6, false⟩⟩,
  ⟨⟨6, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨1, false⟩, ⟨3, false⟩⟩,
  ⟨⟨4, true⟩, ⟨1, true⟩⟩,
  ⟨⟨1, true⟩, ⟨7, true⟩⟩,
  ⟨⟨7, true⟩, ⟨6, true⟩⟩,
  ⟨⟨3, false⟩, ⟨7, false⟩⟩,
  ⟨⟨7, false⟩, ⟨1, false⟩⟩,
  ⟨⟨6, true⟩, ⟨7, true⟩⟩,
  ]

theorem plan_solves : T.Solves plan := by decide

theorem plan_len : plan.length = 45 := by decide

theorem T_solvable : T.Solvable := ⟨plan, plan_solves⟩

theorem T_minLen_le : minLen T ≤ 45 := by
  have h := minLen_le (T := T) plan_solves
  rwa [plan_len] at h

theorem T_minLen_ge : 45 ≤ minLen T := by
  obtain ⟨π, hsol, hlen⟩ := minLen_spec (T := T) T_solvable
  have h := length_lower_aux T.init π hsol.1 hsol.2
  rw [rho_init] at h
  omega

/-- **Two goal literals already need 45 = 9*10/2 steps at n = 9.** -/
theorem T_minLen : minLen T = 45 := le_antisymm T_minLen_le T_minLen_ge

theorem T_goal_card : T.goal.card = 2 := by decide

theorem T_n : Fintype.card (Fin 9) = 9 := rfl

theorem T_minLen_eq_tri : minLen T = 9 * 10 / 2 := by rw [T_minLen]

theorem T_gt_half_square : 2 * minLen T > 9 * 9 := by rw [T_minLen]; decide

#print axioms T_minLen
#print axioms T_goal_card
#print axioms T_minLen_eq_tri

end TwoGoal9

end Strips11
