# Blueprint

How the Lean proof in `lean/` follows the paper, `paper/preprint.tex`. The statement in `lean/Challenge.lean` was
approved on 19 December 2026 after two rounds of review, the first of which asked for the arithmetic-cost clause,
and has not changed since (SHA-256 `82aa08bd…`). Numbers below are the paper's: Theorem 1, Lemmas 3–15 and
Sections 1–9.

## Target

`Result.main_theorem` is the paper's Theorem 1. For every `r ≥ 1`, `n ≥ r + 1`, arbitrary real `n × r` base
factors and `ρ > 0`, with every entry smoothed by an independent `N(0, ρ²/n)`:

- every execution, on every input tensor and every sign string, costs at most
  `arithmeticBound n r = 10^7 (n+1)^5 (r+1)^4` counted operations;
- there is one measurable set of draws of measure zero such that, for every draw outside it and every sign string,
  `execute` succeeds with `solveCount r + 1` states, from `initial r s` to zero residual, and every step is the
  scheduled block, with an injective design, its unique minimizer and a strictly lower residual.

All definitions are in `Challenge.lean`, which imports only Mathlib:

- `fitted` and `residual`: the squared Frobenius residual over all `width r` slots, frozen ones included.
- `Block`, `admissible`, `minimizes`, `uniqueMinimizer`: one mode and a set of its columns, every entry of those
  columns free and everything else fixed; global minimization of the full residual over that set.
- `designInjective`: the block's linear design is injective.
- `Work`, `charge`, `cAdd` … `cLt`: a counter raised by one at every real +, −, ×, ÷ and comparison.
- `gaussJordan`, `blockUpdate`, `run`, `execute`: the counted normal equations; Gauss–Jordan elimination with the
  first nonzero pivot; the guarded runner, which stops at zero residual, rejects a proposal that does not lower
  it, fails on a missing pivot or a positive final residual, and never restarts; counting starts before
  initialization.
- `initial`, `prepSlope`, `principalSlots`, `schedule`: the signed frame, slots and blocks of Section 3.
- `smoothedLaw`: `Measure.pi` of `gaussianReal` at each base entry, variance `ρ²/n`; `inputTensor` forms `T`.

The Challenge keeps one deliberate proof hole; `comparator.json` selects the theorem, and `Solution.lean` restates
the definitions and the theorem under `Result` and proves it from `Proof.main_theorem` by an explicit map of the
algorithm's data. The negative control changes the final residual from zero to one, and Comparator must reject
the changed statement. The README's Verification table records each run.

## Proof route

The Lean follows the paper's order.

**Rank one (§2, Lemma 3).** Three normal equations give `x = st·a`, `y = b/s`, `z = c/t`; the excluded events are
zeros of nonzero coordinate polynomials, the same for every sign.

**The runner (§3.4).** For an injective design, the counted Gauss–Jordan elimination of the normal equations
returns the unique minimizer over the selected entries; this ties every proved block to `blockUpdate` and `run`.

**Opening and preparation (§4, Lemmas 4–7).** The first two fits recover `P` and `Q` on the `g` and `u` slices.
The plane projection of Lemma 6 and the auxiliary groups of Lemma 7 carry the plane residual through the nine
preparation transitions, every multiplier positive.

**Two cycles (§5, Lemma 8).** The four principal increments cancel, the factor pairs of the paper's Table 1 return
`(P, Q)` after each cycle, and `b⋆ = τ(1)` makes both recording visits of a pair use the same node `t_j`.

**Joint solves (§6, Lemma 9).** The `u` slice forces the extra columns. At the two exceptions the fresh slot `L_j`
records `−γ_j Δx_j` and, for `j > r`, `f − ν_j Δy_j`.

**The last fit (§7, Lemmas 10–12).** Any `2r − 1` samples of the matrix polynomial are independent; once the `f`
terms are removed, the recorded products span every `a_i b_iᵀ`, so the final `Z` block fits the whole residual,
uniquely and exactly.

**One exceptional set (§8, Lemmas 13–14).** A nonzero polynomial has a null zero set, and a finite rational
recursion that is valid at one point is valid off finitely many such sets. The witness of Lemma 14, with repeated
ratios and `Cᵀu = 1 + e`, makes the changing bases and recorded coefficients valid; separate polynomial tests give
distinct ratios and avoid the poles. A union over the `2^(r+4)` sign strings gives one null set.

**Cost (§9, Lemma 15).** A count of every loop of `execute`, on every input and every path, failures included.

## Key lemmas

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| Lemma 3, rank one | `lean/Proof/RankOneRecovery.lean` | `rankOne_main` | proved |
| The runner, §3.4 | `lean/Proof/SolverCorrectness.lean`, `lean/Proof/NormalSolve.lean`, `lean/Proof/BlockMinimizer.lean` | `gaussJordan_correct`, `counted_normal_solve`, `blockUpdate_of_uniqueMinimizer` | proved |
| Lemma 4, the first `X` fit | `lean/Proof/FirstXRecovery.lean` | `firstXSolution_unique`, `firstX_strict_actual` | proved |
| Lemma 5, the first `Y` fit | `lean/Proof/FirstYRecovery.lean` | `firstYSolution_unique`, `firstY_strict_actual` | proved |
| Lemma 6, plane projection | `lean/Proof/PlaneTensor.lean` | `tensor_plane_projection_unique`, `tensor_plane_projection_strict` | proved |
| Lemma 7, auxiliary groups | `lean/Proof/AuxiliaryGroups.lean` | `auxiliary_first_x_unique`, `auxiliary_y_unique`, `auxiliary_rescale_x` | proved |
| Increments and nodes, §5 | `lean/Proof/CycleScalars.lean` | `cycleD1_eq`, `cycleW_gt_one`, `pairNode_injective` | proved |
| Lemma 8, the principal cycle | `lean/Proof/PrincipalCycle.lean` | `principal_star_middle`, `principal_one_middle` | proved |
| Every pair, §5 (supporting) | `lean/Proof/PairGeometry.lean` | `all_pairs_geometry` | proved |
| Lemma 9, joint solves | `lean/Proof/JointSolves.lean`, `lean/Proof/RecordedPrincipalActual.lean` | `joint_x_correction_unique`, `joint_y_correction_unique`, `recorded_x_actual`, `recorded_y_actual` | proved |
| Recorded columns of every pair, §6 (supporting) | `lean/Proof/CaptureInduction.lean` | `all_pairs_captures` | proved |
| Lemma 10, interpolation | `lean/Proof/InterpolationPolynomials.lean` | `spectralEll_products_span` | proved |
| Lemma 11, the recorded span | `lean/Proof/RecordedColumns.lean` | `recordedProducts_independent`, `recordedProducts_span_signal` | proved |
| Lemma 12, the last block | `lean/Proof/FinalRecordedBlock.lean`, `lean/Proof/FinalRationalCaptures.lean` | `final_recorded_block_exact`, `final_from_rational_captures` | proved |
| Lemma 13, null sets | `lean/Proof/PolynomialNullSet.lean`, `lean/Proof/RationalGenericity.lean` | `polynomial_zero_set_null`, `smoothed_rational_family_event` | proved |
| Fixed tests, §8.1 | `lean/Proof/PrincipalDiagonalGeneric.lean`, `lean/Proof/SliceSpectrumGeneric.lean`, `lean/Proof/FinalStaticGenericity.lean` | `principal_diagonals_generic`, `slice_spectrum_generic`, `final_static_generic` | proved |
| Lemma 14, the witness | `lean/Proof/WitnessAllPairs.lean` | `full_recording_witness` | proved |
| Recovery part of Theorem 1 | `lean/Proof/RankManyConditional.lean`, `lean/Proof/RunCorrectness.lean` | `rankMany_of_recording_witness`, `execute_of_certified_trajectory` | proved |
| The solve count, §9 | `lean/Proof/SolveCount.lean` | `schedule_length` | proved |
| Lemma 15, the operation count | `lean/Proof/OperationCount.lean` | `execute_cost_le` | proved |
| Theorem 1 | `lean/Proof/Main.lean` | `Proof.main_theorem` | proved |
| The statement | `lean/Challenge.lean`, restated in `lean/Solution.lean` | `Result.main_theorem` | proved |
| Shared definitions | `lean/Proof/Defs.lean` | the Challenge's definitions, copied under `Proof` | |

The other files under `lean/Proof/` supply the facts these lemmas use, grouped by name: `Witness…` builds the
witness of Lemma 14 cycle by cycle; `Rational…` compiles the trajectory into a finite rational recursion and its
genericity; `Preparation…`, `Cycle…`, `Principal…` and `Auxiliary…` follow the actual trajectory block by block;
`Counted…`, `Elimination…`, `Normal…` and `Block…` verify the counted runner; `Final…`, `Recorded…` and
`Interpolation…` prove the last fit; and the files ending in `Generic` place the polynomial tests on one Gaussian
event.

## Pitfalls

Each is handled in the files above.

- The witness has repeated ratios, `λ_i = δ`. It certifies only the changing bases and recorded coefficients;
  distinct ratios and the interpolation tests are separate nonzero polynomials, with witnesses of their own.
- Strict improvement is measured on the full residual, every frozen slot included.
- The two exceptional blocks replace their default extra slots; appending them instead would change the ranks.
- The runner may stop early at zero residual. The theorem asserts that the whole schedule runs, so every earlier
  residual is proved positive, including between the two fits of a fresh auxiliary group.
- Slots and pairs are numbered from zero in Lean: the paper's exceptional `Y` visit at `j > r` is `r ≤ j`.
- At rank one the Challenge still has `r + 4 = 5` sign bits; two are used, and the theorem covers every bit string.
- `designInjective` is a mathematical predicate; the runner itself detects a singular design only by a missing
  pivot.
- The coefficient `ν_j` may grow as `δ → 0`; as in the paper, it never enters a later helper basis.
- Mathlib has no theorem that a nonzero multivariate polynomial has a null zero set; `polynomial_zero_set_null`
  proves one by induction on the variables and Fubini's theorem.
- The build prints the Challenge's deliberate `sorry`; it is not an error.

## Code mapping

    lean/Challenge.lean        the statement, Mathlib only
            │ restated word for word by
    lean/Solution.lean ──► Main.lean: main_theorem
                               ├─ RankOneRecovery                                r = 1, Lemma 3
                               ├─ RankManyConditional                            r ≥ 2, assembled
                               │    ├─ PreFinalGeometryGeneric
                               │    │    ├─ PreFinalGeometry ──► PairGeometry ──► CycleGeometry
                               │    │    │                                       the trajectory, Lemmas 4–9
                               │    │    └─ FinalRationalCaptures ──► FinalRecordedBlock ──► RecordedColumns
                               │    │                                            the last fit, Lemmas 10–12
                               │    ├─ ScheduleClose                             the final block appended
                               │    ├─ RecoveryFromPrefix ──► HistoryExtraction  the guarded runner
                               │    └─ OperationCount                            Lemma 15
                               └─ WitnessAllPairs                                Lemma 14
                                    ├─ WitnessPair ──► WitnessBudget
                                    └─ WitnessFromTrajectory ──► RationalGenericity ──► PolynomialNullSet
                                                                                 Lemma 13

An arrow means "imports, directly or through other files". `lean/Proof/` holds 238 files, all built through
`lean/Proof.lean`. All but two are reached from `Main.lean`; `TwentyPrefix` (the first twenty solves as one
certified prefix, an earlier milestone) and `PrincipalPencilRanksGeneric` (the generic rank of both factors in
every principal product) are proved but not used. The boundary check prints the axioms of `Result.main_theorem`,
and `scripts/checks/ProofAxioms.lean` those of its supporting lemmas: only `propext`, `Classical.choice` and
`Quot.sound`.
