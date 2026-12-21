# Mathematical expansions and checks

Baseline: `sources/unique-als-v2.md`, SHA-256
`26b1d935302d1bb19c509f22afa0d2aa5c9692c73e5a9dd4d1eb10685ccf6c69`.
Its reviewed correction is in `sources/review-report.md`, addendum beginning at line 405.
Paper locations below use LaTeX labels, so the locations survive pagination changes.
No change to the schedule, initialization or success trajectory is intended.

Each item below adds, expands or sharpens reasoning in that manuscript. The drafting agent checked every item
as mathematics. Status before fresh-reader review: self-checked argument; independent checks are recorded by
revision under `reviews/`. The frozen statement is the source for the broader rho range and universal cost.

## C01 — Complete statement (`thm:main`, `sec:question`)

Expand rho from the manuscript's r^(-q) to every positive rho, matching Challenge exactly. The proof only needs
a positive-variance joint density. Specify the common measurable null set before every-sign quantification,
injective designs, unique unrestricted minimizers, exact solve count, all slots retained and failure-inclusive
operation bound. The formal statement has the same quantifiers. One-based paper indexing shifts j by one from
the zero-based Challenge; its exceptional condition r <= j becomes paper j > r. Self-check: correct.

## C02 — Numerical rank-one example (`sec:rankone`, page one)

For a=(1,0), b=(1,1), c=(1,2), positive initial axes, the target entries are 1,2,1,2. The initial loss is
10, the first update leaves 4+1+4=9, the next leaves 4+4=8, and the third is exact. Expand the y normal equation
to show its numerator and denominator. The exclusions b,c off the first axis give the last two strict changes.
Self-check: correct, with n>=2 and nonzero a,s,t as stated.

## C03 — Exact solver-to-minimizer correspondence (`sec:runner`)

Specify the full scalar design, lexicographic coordinate order, pivot scan, whole-row divisions, updates and
guards from Challenge. For an injective design, positive definite Gram and the displayed Pythagorean identity
show that the computed normal-equation increment is the unique global unrestricted block minimizer.
Global slot order is G,U,V,H in preparation order, then L, with increasing columns in each group; selected
coordinates inherit that order, exactly as in Challenge. The initialization residual test is the first
block's precheck, not an additional evaluation. All scalar operation counts refer to this exact routine.
Self-check: correct in exact real arithmetic; the order and check reuse are made explicit after reader M01/M05.

## C04 — Constants, ordering and examples (`eq:ordering`, `eq:increments`)

Expand kappa_1(1)=1225/2501 and tau(1)=49/5002. The four b=1 increments are
(-49,-245,245,49)/5002, and w_1=6. The bounds 0<kappa_4<=4/5 and 0<alpha<b establish the slope ordering
and 0<tau<1. Include the numerical preparation slopes as illustrations only. The slot counts at r=2 are 22,
and the number of solves is 128. Self-check: correct rational calculations; approximations are not evidence.

## C05 — Opening injectivity (`lem:firstx`, `lem:firsty`)

Write the invertible change of free variables in the first solve; expand cancellation of R_0 a=v_0 in the
second u fit. Separate uniqueness of the fitted slice from full design injectivity. Explain f not in col B:
F^T B is invertible and F^T f=0. Both strictness claims follow from nonzero P and the unequal row spaces.
Self-check: correct under the stated full-rank assumptions.

## C06 — Projection and separate auxiliary losses (`lem:plane`, `lem:aux`)

Derive the projection coefficient and residual vector explicitly. For the first X,Y auxiliary pair, show
the first loss drop ||MF||_F^2 ||z||^2 and the second ||M-MFF^T||_F^2 ||z||^2; the second target M is unchanged
because the frozen outside contribution is unchanged. State all preparation slopes, all signs of increments,
and why the only opposite-sign transitions have 1+ad>0. The nine transition factors define theta_1 without
any input dependence. Self-check: correct; both strict drops use the original rank/row-space assumptions.

## C07 — Cycle and node derivations (`lem:cycle`, `eq:nodes`, `eq:changes`)

Expand cumulative increments and multiplication of the nonorthogonally conjugated matrices, preserving the
second-factor transpose. Show why the two cycles have the same t_j and why nodes form a nonzero geometric
sequence with ratio between zero and one. Derive the two recorded first-column increments by diagonal
conjugation. These are the same formulas as manuscript Section 3. Self-check: correct.

## C08 — Unrestricted joint solves (`lem:joint`, `eq:records`)

Spell out orthogonal splitting of the objective and the lower bounds on its changing pieces. Display the
matrix cancellation in all three kinds of visit. Check containment for the next solve and show a zero design
perturbation has zero G coordinates first, then zero extra coordinates. The numerical coefficient example
(2,3) cancels an increment v y^T exactly. The exceptions replace rather than append default extras.
Self-check: correct; assumes the listed bases, discharged by C12 below.

## C09 — All interpolation steps (`lem:poly`)

Give explicit nonzero values of ell_i at -1/lambda_i. Prove the evaluation isomorphism by the root bound,
prove independence of a_i b_s^T using left inverses, and expand any monomial t^m as a product of two
degree-at-most-(r-1) polynomials. Apply node Lagrange polynomials to force each relation coefficient zero;
display entrywise interpolation. At r=2, lambda=(1,2), p=q'=1, endpoint values give a_1 b_1^T and a_2 b_2^T.
Self-check: correct; denominators, endpoint coefficients and all scalar multipliers are nonzero as assumed.

## C10 — Recorded span and full residual (`lem:span`, `lem:final`)

Prove F-space and matrix-signal space have zero intersection by a nonzero row. Expand the actual recorded
products, subtract their F-space parts using the first r products, and justify independence in the direct sum.
For the last block, split residual into g,h,u and their orthogonal complement. Each residual coordinate slice
is in the diagonal signal span: on u it is zero, on the plane it is a multiple of T(h), and on the complement
it is the input. Thus fitting increments, including all actual frozen contributions, is exact and unique.
Self-check: correct; no claim that each individual helper product is in the diagonal signal span is used.

## C11 — Polynomial tests made explicit (`lem:null`, `sec:generic`)

Supply an induction/Fubini proof of the null-set fact. Explain B->S surjectivity using B=FS^T, individual
cofactor nonzero tests using permutation matrices, and generic separation using B=F+fe^T. Spell out the
distinct-ratio polynomial E_ii D_ss - E_ss D_ii and the finitely many pole tests. Individual witnesses may
differ, since a finite product of nonzero real polynomials is nonzero. Self-check: correct for n>=r+1.

## C12 — Corrected witness induction (`lem:witness`, `eq:xizeta`)

Preserve the reviewed correction C^T u=1+e and expand R_0=A, v_0=2Ae, Y_U=B-2fe^T. Give an explicit C
realizing all contractions and the numerical r=2 matrix rows. Spell out the three coordinate recursions.
Explain why the possible large exceptional nu_j does not enter later helper recursion: only the fresh slot's
second vector changes there and is then frozen. Interpret O(delta) as finitely many rational functions with
continuous extension at zero for s,v,xi,zeta; exclude nu_j from that assertion. The helper and replacement
bases are checked separately. Self-check: correct; this does not require a witness with distinct ratios.

## C13 — Guarded runner and no earlier stop (recovery proof)

Make the finite union over the 2^(r+4) sign strings explicit. Explain that all intermediate plane residuals
are positive, including the partial first X fit in a fresh H pair: even the unrestricted matrix projection
leaves a positive residual, so a restricted partial fit cannot make it zero. The first opening fits leave the
nonzero h slice. This excludes early successful stopping and gives the exact schedule length rather than
only an upper bound. Self-check: correct; all transitions have positive nonzero multipliers.

## C14 — Universal numerical operation bound (`lem:cost`)

Replace the manuscript's qualitative polynomial count by an elementary bound on the frozen implementation.
Count all n^3 rows and at most d=3nr selected scalar variables. Include initial entries, full residuals,
design entries, d^2+d length-n^3 dot products, pivot comparisons, whole-row divisions, elimination updates,
increment additions and real guards. One attempt costs at most 200(n+1)^5(r+1)^3; at most 66r attempts plus
initializer and terminal check cost at most 13303(n+1)^5(r+1)^4, below 10^7 times that monomial. Bounds only
shorten on failure. This numerical derivation is new exposition, not a change to Challenge's bound.
The first pre-block evaluation includes the initialization residual check, exactly as in Challenge; it is
not charged twice. Reader M05 asked for this reuse to be explicit, and both runner and cost proof now say so.
Self-check: correct by the individual inequalities in the proof, in both rank cases and on arbitrary tensors.

## C15 — Scope and comparison (`sec:question`, final two sections)

Check all seven catalog conditions separately. Explain the Tan--Wang claim's two logical differences:
proper selected-column blocks rather than whole-factor updates, and finitely supported axis-sign starts
rather than almost every unrestricted start. An almost-everywhere assertion yields no conclusion on a finite
exceptional support. Finite precision, original-factor recovery and dense-start guarantees do not follow.
The statements about other works are reported from the supplied local catalog/brief, not re-proved here.
The last open question asks for an approximation guarantee, avoiding an ambiguous suggestion of exact finite
termination in the whole-factor model. Slot retention of 11r is explicitly qualified by r>=2 after reader M06.
Self-check: comparison logic correct under the claim as supplied; no outside theorem is used in the proof.

## Nonmathematical changes

Reorganize to put the full theorem, idea, diagram and numerical example on page one; introduce the problem
as a numbered question; add reader prerequisites and proof-route guidance; add Lean filenames; leave author
fields absent and the final AI-disclosure marker for the designated editor. Bibliography is limited to the
brief's required related work. No claim about novelty or any additional purported solution is introduced.
