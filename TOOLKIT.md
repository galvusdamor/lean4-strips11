# Toolkit: what in the notes is reusable, and its status after session 2

The notes (`HANDOFF.md` §1–§47) contain a long reduction chain towards "STRIPS-1-1 has
polynomial plans".  This file lists the chain, what each step needs, and its **current status**
after the two swarm sessions of 2026-11-04 (`HANDOFF.md` §48).  Use this instead of re-deriving;
each entry names the exact statement to reuse and what it depends on.

## The reduction chain (notes)

| id | statement | status |
|---|---|---|
| **A** | plans ↔ token-game runs, equal shortest lengths | **machine-checked** (`lean/Strips11/TG.lean`, `exists_plan_le_iff_exists_run_le`) |
| **C** | private tracks: TG = TX when every weak component has ≤ 1 goal literal | paper, tested; MX side machine-checked in the (lost) old repo only |
| **C′** | private-track tasks = MX instances with start sets | paper; not re-verified in session 2 |
| **D** | goal reduction to one literal per source SCC of `G`-restricted digraph; `L(R) ≤ L(G) ≤ L(R)+|G\R|` | paper; **re-proved twice** (m1, m7 of swm20fps6), checked on 1113 + 4700 instances |
| **E** | shortest cycle-MX run ≤ `(2k−1)M` (marked graphs + twin alternation) | paper. **Its marked-graph realisation step (§19.2) is FALSE** (m4: 2-place/2-transition counterexample); use **Lemma C** of m4 instead, which yields the same subtraction statement |
| **F** | shortest MX run ≤ `(C₁+C₂+1)(M+1)(2k−1)M` | paper; rests on E (see above) |
| **G** | carousel-free segments ≤ `(2n+1)·2n`; `L ≤ (n+2n²+C₂+1)(2n²+1)(2n+1)2n` + carousel lengths | paper |
| **H** | all but `4n²` moves of a shortest TG run are by *isolated* tokens (clone lemma) | paper; the clone lemma itself is elementary and plausible |
| **I / I′** | carousel segments: disjoint simple cycles ⇒ < `4n²` moves; carousels reduce to convoys | paper |
| **J** | `L ≤ ((n+2n²+C₂+1)(4n²+1)+D)·4n⁴ + n` | paper (assembles E, G, I′) |
| **K** | `L ≤ poly(n)·(1 + C₂ˡ)`, `C₂ˡ` = literal-level choice changes | paper; **this is the notes' sufficient condition** |

So the notes' route is: **bound `C₂ˡ` polynomially ⇒ `L` polynomial ⇒ NP.**  Measured on the
extremal families, `C₂ˡ` is tiny: `0…1` on `P_n`, `52…112` (linear) on the engine.  That is much
smaller than the per-(token,literal) revisit count (`r = 3` already at `n = 5`, `≈2n` on the
engine), so `C₂ˡ` remains the *better* sufficient condition to attack.

## Sufficient conditions in play (all give NP)

1. `L ≤ poly(n)`  (⇔ `R* ≤ poly`, ⇔ `r(T) ≤ poly`; swarms' formulation — `r(T) ≤ Cn` would give
   `2Cn³`).
2. `C₂ˡ ≤ poly(n)`  (notes' Theorem K).
3. `D ≤ poly(n)` where `L ≤ |G|·D` and `D` = maximal chain length of the support forest (m7);
   `P_n` has `D = 2n+3`, random tasks `D ≤ 8`.
4. Poly-size SLP certificates (Lemma B; verification `O(s·n)` via the summary monoid) — strictly
   weaker than 1–3.
5. **`L ≤ 2n²`** — the constant conjectured by all exact data (see below); the fixing-one-variable-
   at-a-time algorithm is the intended proof.

## Machine-checked in this repository (`lean/`)

* Theorem A in full, including the quantitative form.
* The verifier (`verify_spec`, `verify_cost` ≤ `(|π|+1)(2n+2)`) and `inNP_of_polyPlans`.
* The acyclic/ranked class: plan ≤ `2n²` (`pot`, `pot_tgStep`, `tgRun_length_le_pot`).

## New structural facts from session 2 (proved; reuse them)

* **Preconditions are self-supplied** (m8): the actor holds the precondition, so tokens never help
  each other, only block.  The game is pebble motion with duplication.  Any notes argument that
  treats a token's position as a *permit* for another token (the "lock"/"gear"/"holder" language of
  §42–§47) is describing the regression bookkeeping, not the game — except where it is really
  about exclusion.
* `#splits = |G| − |P₀|` exactly; `|G| = n` (total goal) is the maximum-cloning regime and is where
  all extremal families live.
* **Peel (reverse) formulation** (m3): `L` = shortest reverse sequence from `G` to a subset of `s₀`
  with DELETION (reverse split, creates a hole, needs a present producer) and RELOCATION (reverse
  edge into a hole); `#deletions = |G| − |P₀|`.
* **Write-count calculus** (m6): `L = 2B + w₀`; every interval of `v` between writes contains a
  step supported by `(v, 1−s_L(v))`; hence `B_v ≤ Σ_{u∈N(v)} φ_u`.
* **Support forest** (m7): `L ≤ |G|·D`; chains are walks in the literal digraph; a chain repeating
  `l` forces a write of `l̄` in between.
* **Exact extrema** (exhaustive): single-hole twisted cycle `2n²−6` (chord) / `2n²−3n` (no chord);
  worst-goal vernier `≈1.5n²`; clone-proof vernier `n²/2+n/2−3−3(k−1)`; partial vernier
  `2k²−2k+2L+1`; annealed optima `15,29,39,43,50,62,71,88,99,116,116` for `n=4..14`.
* `r(T) = 3` already at `n = 5` (witness in m7 of swm232oju): no constant-revisit bound exists;
  `r(T) ≈ 2n` on the engine.

## Refuted in session 2 (do not reuse)

* §19.2 marked-graph realisation (m4) — replaced by Lemma C.
* "T6": no SCC holds both twins ⇒ chains simple (m6, m5; explicit `n=3, n=6` counterexamples);
  only the corrected lemma above survives.
* Any lower bound that **fixes the start configuration** (m4: `n=8`, one-hole no-split distance 98,
  plan length 3).
* "the occupied set is monotone under moves" (m3) — only the token *count* is.
* Matching-potential descent, cyclic-order routing cost, first-entry pigeonhole, rank/weight
  certificates, "all splits first", "same-token choice changes need novelty", `r ≤ 2`.
