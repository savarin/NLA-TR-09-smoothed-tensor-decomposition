# Paper

*Finite termination of block alternating least squares for smoothed tensors at linear width*

A preprint dated 24 December 2026, not peer reviewed: [preprint.pdf](preprint.pdf), 17 pages.
[BLUEPRINT.md](../BLUEPRINT.md) maps each step to its Lean file.

## Highlights

- **The question and answer.** Arvanitakis, Srinivas and Vijayaraghavan asked at COLT 2026 for an explicitly
  specified ALS or gradient method of width o(r²) from a random start (Section 1). The paper's block ALS has width
  11r and fits a once-smoothed rank-r tensor exactly after 66r − 4 solves, for r ≥ 2, n ≥ r + 1 and arbitrary base
  matrices; it starts from a fixed axis frame with random signs and updates selected columns (Section 1).
- **The angle.** Two cycles return the moving factors to their starting values but leave compensating columns
  behind. Their products encode a matrix polynomial; the last block fits every residual slice in its span
  (Sections 5–7).
- **Left open.** Section 10: the theorem is about exact real arithmetic, with no bit-complexity or stability
  bound. Its three questions ask for a smaller linear width with unique, strictly improving solves, for a
  polynomial number of bits, and for updates of whole factor matrices from an absolutely continuous random start.

## Contents

- **1** The question and the scope of the result
- **2** A complete small case
- **3** The specified algorithm
- **4** Opening fits and plane projections
- **5** Two cycles that reset the principal factors
- **6** The third slice forces the recorded columns
- **7** Why the last least-squares fit is exact
- **8** One exceptional set for the entire trajectory
- **9** Arithmetic cost and the question's conditions
- **10** Limitations and further questions
- AI disclosure

## Files

| File | What it is |
|---|---|
| [preprint.pdf](preprint.pdf) | the paper, 17 pages |
| [preprint.tex](preprint.tex) | its source, SHA-256 `b40c457e…` |
| [refs.bib](refs.bib) | the references |
| [style.sty](style.sty) | the style shared by papers made from the template |

Build the PDF here with `latexmk -pdf preprint.tex`.

## Checks

Who checked this paper, what each audit read, and what changed since: [reviews/](../reviews/README.md).
