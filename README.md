# NLA-TR-09: Exact decomposition of smoothed tensors by block ALS at linear width

Let A, B and C be real n × r matrices, n ≥ r + 1, whose entries are arbitrary fixed numbers plus
independent Gaussian noise of variance ρ²/n, and let T = Σ aᵢ ⊗ bᵢ ⊗ cᵢ. Block alternating least squares
(ALS) refits some columns of one factor at a time by least squares. With 11r columns per factor, started from
fixed axes with random signs, it recovers T exactly after 66r − 4 solves, for r ≥ 2, outside one null set of
draws, whatever the signs; each solve is unique and strictly lowers the residual. For r = 1 three fits suffice:
with n = 2, a = (1, 0), b = (1, 1) and c = (1, 2), they give (a, e₁, e₁), (a, b, e₁) and (a, b, c), and the
squared residual falls from 10 to 9, 8 and 0. This answers problem TR-09 of OpenProblemsInNLA, which asks for
width o(r²); the earlier ALS guarantee of Arvanitakis, Srinivas and Vijayaraghavan used width O(r²). A preprint by
Pullagurla (Zenodo, 17 December 2026) reports a separate answer: four whole-factor updates at width 8r − 1 that
choose among tied minimizers.

## Status

| Part | State |
|---|---|
| Paper | final, 17 pages (`paper/preprint.tex`, SHA-256 `b40c457e…`). No human review. AI checks only; the last read `9bc69c88…`, and reviews/ lists every change since: [reviews/](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | one theorem; imports only Mathlib; the boundary check passes |
| Lean proof | proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step |

| Paper | Lean file | Proof |
|---|---|---|
| Lemma 3, rank one | `lean/Proof/RankOneRecovery.lean` | proved |
| Lemma 4, the first X fit | `lean/Proof/FirstXRecovery.lean` | proved |
| Lemma 5, the first Y fit | `lean/Proof/FirstYRecovery.lean` | proved |
| Lemma 6, plane projection | `lean/Proof/PlaneTensor.lean` | proved |
| Lemma 7, auxiliary groups | `lean/Proof/AuxiliaryGroups.lean` | proved |
| Lemma 8, the principal cycle | `lean/Proof/PrincipalCycle.lean` | proved |
| Lemma 9, joint solves | `lean/Proof/JointSolves.lean` | proved |
| Lemma 10, interpolation polynomials | `lean/Proof/InterpolationPolynomials.lean` | proved |
| Lemma 11, the recorded columns span the signal | `lean/Proof/RecordedColumns.lean` | proved |
| Lemma 12, the last block fits exactly | `lean/Proof/FinalRecordedBlock.lean` | proved |
| Lemma 13, polynomial null sets | `lean/Proof/PolynomialNullSet.lean` | proved |
| Lemma 14, one witness for every pair | `lean/Proof/WitnessAllPairs.lean` | proved |
| Lemma 15, the operation count | `lean/Proof/OperationCount.lean` | proved |
| Theorem 1 | `lean/Solution.lean`, proved in `lean/Proof/Main.lean` | proved |

Supporting facts have files of their own, listed in [BLUEPRINT.md](BLUEPRINT.md). The Lean states everything
Theorem 1 claims, the cost of failed runs included.

## Main results

Stated in [lean/Challenge.lean](lean/Challenge.lean), namespace `Result`; one line for each theorem Comparator checks.

- `main_theorem`: for `1 ≤ r`, `r + 1 ≤ n`, every `base : Factors n r` and `0 < rho`, every run `execute r T s`
  costs at most `arithmeticBound n r`; and some measurable `N` has `smoothedLaw base rho N = 0`, such that for every
  draw `w ∉ N` and signs `s`, `execute r (inputTensor w) s` returns `solveCount r + 1` states, from `initial r s` to
  `residual (inputTensor w) _ = 0`, each step the scheduled block with `designInjective`, `uniqueMinimizer` and a
  strictly lower `residual`.

`width r` is 1 for r = 1 and 11r otherwise; `solveCount r` is 3 or 66r − 4; `arithmeticBound n r` is
10⁷(n+1)⁵(r+1)⁴. `execute` runs the whole algorithm and counts every real addition, subtraction, multiplication,
division and comparison: each block forms its normal equations and solves them by Gauss–Jordan elimination; the run
stops at zero residual, and fails on a missing pivot, on a step that does not lower the residual, or on a positive
residual at the end of the schedule. `smoothedLaw` is
Mathlib's `gaussianReal` at each base entry, variance `rho ^ 2 / n`.

## How to check it

`lean/Challenge.lean` is the only file to trust: 255 lines of Lean code (360 with comments) that specify the
algorithm, its operation count and the smoothed law, and state the theorem. Everything else is checked by machine:

    lake exe cache get && lake build         # the project after the Mathlib cache
    uv run scripts/check_boundary.py         # the one target, imports and axioms
    bash scripts/run_comparator.sh           # Comparator with NanoDa; Linux, or LOCAL=1 on macOS
    bash scripts/negative_control.sh         # must reject a final residual of 1 in place of 0

Further checks, each described in its README: [scripts/checks/](scripts/checks/README.md).

## Verification

Each check on record, with its revision and date; full records in [verification/](verification/).

| Revision | Toolchain | Build | Boundary check | Comparator | Negative control | Date |
|---|---|---|---|---|---|---|
| 0f05ac2 | v4.37.0-rc1 | 8,155 jobs, 202 s; peak 5.0 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 72 s; peak 3.8 GiB | baseline accepted; a final residual of 1 rejected, 112 s | 2026-12-20 |

No Lean source, Lake file, toolchain, Comparator configuration or check script has changed since 0f05ac2, so its runs
cover every later commit.

## Novelty and audience

Before this proof the catalog listed TR-09 as partially resolved; it was submitted to the catalog on 21 December
2026 (pull request #473).
GPT 6.3 Astra constructs the proof. GPT 6.1 Sol checks it line by line. GPT 6.1 Sol formalizes it in Lean. The author
directs the research, verification and exposition. The proof has not been examined in depth by human experts; the
novelty of its ideas has not been established. It has been checked by AI agents; see [reviews/](reviews/README.md).
The paper is for readers who know least squares, tensors and Gaussian measure.

## License

Apache-2.0; see [LICENSE](LICENSE).
