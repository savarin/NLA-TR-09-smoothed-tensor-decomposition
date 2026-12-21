# Further checks

Scripts beyond the four in the README: controls that must reject a changed statement or altered data,
and numerical checks of a claim (a constant, a sign, an example), which are evidence, never proof. Each
script says in its docstring what it tests, prints what it checked, and exits with a nonzero status if a
check fails. The paper cites a numerical check only as evidence, by its path. Give every file here, and
every extra file in `scripts/` (such as a build helper CI needs), one line below: its name and what it
does.

- `StatementSchedule.lean`: prints the statement's block schedule as JSON for ranks 1, 2, 3, 4 and 8, to compare
  with an independent replay of the paper's Section 2; statement data, not proof.
- `StatementArithmetic.lean`: runs the statement's counted Gauss–Jordan routine over exact rationals (ordinary
  solves, a row swap, a singular failure) and checks each solution and operation count.
- `ProofAxioms.lean`: prints the axioms of `Result.main_theorem`, `Proof.main_theorem` and their supporting
  lemmas; each must report only `propext`, `Classical.choice` and `Quot.sound`.
