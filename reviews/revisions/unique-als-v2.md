# TR-09 with a unique minimizer at every block

**V2 change list (lines 3–6).** The [independent review](../tr09-review/report.md) identified a witness error.
- Reviewed line 393 → v2 line 398. Set $C^\top u=\mathbf 1+e$ in the witness.
- Reviewed lines 398–399 → v2 lines 403–408. Derive $R_0$, $v_0$ and $Y_U$ and check the induction base.
- All other [reviewed lines](unique-als.md) are unchanged. The correction awaits independent review.

**Status — open pending independent review.** Codex derived this variant in the 15 December 2026
catalog check. It changes the algorithm in [the reviewed manuscript][old]. Its two-slice projection
and reset calculation have the same origin. The extra slice, the way it forces the columns, the two
different cycles and the independent final design are derived here. [The verdict](answer.md) on the
manuscript stands separately.

## Claim

Fix $r\ge1$, $n\ge r+1$ and three arbitrary deterministic real $n\times r$ matrices.
Add independent Gaussian entries of variance $\rho^2/n$ to obtain $A,B,C$, with $\rho=r^{-q}$ for any
fixed $q>0$. Given only the dimensions and

$$
T=\sum_{i=1}^r a_i\otimes b_i\otimes c_i,
$$

the random-start block ALS below returns an exact decomposition of width $k=11r$ for $r\ge2$ and
$k=1$ for $r=1$. With probability one over the single smoothing draw, **every** allowed initialization
succeeds. Each block has a unique least-squares minimizer and strictly decreases the squared residual
on that event. There are $66r-4$ solves for $r\ge2$, and three for $r=1$. The cost is polynomial in
$n,r$ in exact real arithmetic. No finite-precision or bit-complexity guarantee is claimed.

**Idea.** The old schedule lets a column with zero third factor copy another column at a tie.
Here one principal slot contributes both to the two-dimensional plane used for the cycles and to
a third, orthogonal slice. After the initial fit, each time that slot moves in the plane, other slots
in the same block must compensate to keep the third slice fitted. The coefficients are unique.
The first $r$ pairs of cycles produce a basis for a subspace of dimension $r$. Each later pair
produces one interpolation value up to a term in that subspace.

## 1. The algorithm

In a block, vary **all entries** of the selected columns of one of $X,Y,Z$. Freeze every other entry.
Solve the ordinary least-squares problem for

$$
\Phi=\left\|T-\sum_{\ell=1}^k x_\ell\otimes y_\ell\otimes z_\ell\right\|_F^2 .
$$

For example, an $X$ block fits the current residual by increments with design columns
$y_\ell\otimes z_\ell$. Use the normal equations with elimination, separately for each output
coordinate or with multiple right sides. Stop successfully with all current slots on zero residual,
including at initialization. On singular design, failure of strict decrease at positive residual,
or positive residual after the last step, report failure. Reject a nondecreasing proposal.
There are no restarts. All random signs are independent fair signs drawn before access to the input.

For $r=1$, take a single slot starting with $x=0$ and $y,z$ independently signed first coordinate
vectors. Update $X,Y,Z$ once in that order. For the rest of the algorithm suppose $r\ge2$.

### 1.1. Directions and two cycles

In mode two use the first $r$ coordinate vectors with random signs as columns of $F$, and the next
signed coordinate vector $f$. In mode three take the first three signed coordinate vectors $g,h,u$.
Write $z(a)=g+ah$. For a real parameter $0<b\le1$ put

$$
L(d,a)=\frac{1+da}{1+a^2},\qquad
K(d,a)=L(0,d)L(d,a),\qquad
\kappa_4(b)=K(1/2,-b),\qquad
\alpha(b)=b\kappa_4(b)/10 .
$$

One cycle uses the following lists, each followed by a visit to a principal group $G$.

| List | Slopes of the auxiliary groups in order | Product of $L$ starting from slope 0 |
| --- | --- | --- |
| 1 | $-1,\ \alpha(b)$ | $\kappa_1(b)=K(-1,\alpha(b))$ |
| 2 | $-1,\ 1/2$ | $\kappa_2=K(-1,1/2)=1/5$ |
| 3 | $-1$ | $\kappa_3=L(0,-1)=1/2$ |
| 4 | $1/2,\ -b$ | $\kappa_4(b)$ |

Put $\tau(b)=\kappa_1(b)\kappa_2\kappa_3\kappa_4(b)$.
The two cycles of each pair use, in order,

$$
b_{\star}=\tau(1)=49/5002,\qquad b=1 .
$$

Indeed $\kappa_4(1)=1/5$, $\alpha(1)=1/50$ and
$\kappa_1(1)=(1-1/50)/(2(1+1/50^2))$. Since
$\kappa_4(b)=4(1-b/2)/(5(1+b^2))$, we have
$0<\alpha(b_{\star})<b_{\star}<\alpha(1)<1/2$ and $0<\tau(b)<1$ for both cycles.

### 1.2. Slots and initialization

Start with $X=0$. Use the six slopes in the following preparation order

$$
\mathcal D=(\alpha(b_{\star}),\,\alpha(1),\,1/2,\,-b_{\star},\,-1,\,0).
$$

| Slots | Count | Initial second factors | Initial third factors |
| --- | ---: | --- | --- |
| $G$ | $r$ | $F$ | $g+u$ on the first slot, $g$ elsewhere |
| $U$ | $r$ | $F$ | $u$ |
| $V$ | $1$ | $f$ | $u$ |
| $H_a$ for $a\in\mathcal D$ | $6r$ | $F$ on each group | $z(a)$ on $H_a$ |
| $L_1,\ldots,L_{3r-1}$ | $3r-1$ | $f$ | $u$ |

Here $L_j$ denotes a slot, separate from the function $L(d,a)$.
The total width is $11r$. The schedule below separates the repeated starting columns so that
no selected block contains duplicate design columns on the success event.

### 1.3. Block order

1. Update $X$ on $G\cup U\cup\{V\}$ and then $Y$ on $G\cup U$.
2. For each $a$ in $\mathcal D$ in order, update $X$ and then $Y$ on $H_a$.
   Next visit $H_{1/2},H_{-1},H_0$ with one update each in modes $X,Y,X$, respectively.
3. For $j=1,\ldots,3r-1$, perform the cycle $b_{\star}$ and then the cycle $1$. Process lists 1 to 4
   in order within each cycle. Visit $H_a$ once per listed slope, then $G$ once at the end
   of that list. Use one solve at each visit. Continue alternating $Y,X,Y,X,\ldots$ from the
   end of step 2 without resetting the mode. Each cycle has eleven visits. Its four $G$ visits
   are in modes $Y,X,X,Y$ for $b_{\star}$ and $X,Y,Y,X$ for $1$, with auxiliary visits in between.
4. Update $Z$ once on **only** $L_1,\ldots,L_{3r-1}$. Return all $k$ slots.

At every $G$ visit in step 3 include the following extra slots **in the same solve**.
The exceptions replace the default set. Write $U_{2:r}$ for the last $r-1$ slots of $U$.

| Mode | Default extra slots | Exception |
| --- | --- | --- |
| $X$ | $U\cup\{V\}$ | At list 2 of cycle $b_{\star}$ use $U\cup\{L_j\}$. |
| $Y$ | $U$ | At list 2 of cycle $1$ for $j>r$ use $U_{2:r}\cup\{L_j\}$. |

This completes the specification. In particular there is no separate instruction to maintain
a slice, copy a column, or assemble an interpolant. The remainder explains the outcomes of the solves.

## 2. The first two solves and the auxiliary groups

For $r=1$ write $s=b_1^\top y_{\rm initial}$ and $t=c_1^\top z_{\rm initial}$.
The successive solutions are $x=st a_1$, $y=b_1/s$, $z=c_1/t$. Almost surely $a_1\ne0$,
$st\ne0$ and neither $b_1$ nor $c_1$ lies along the first coordinate vector since $n\ge2$.
Thus the three solutions are unique, each changes the fitted tensor, and the last is exact.

For $r\ge2$, let $T(v)=A\operatorname{diag}(C^\top v)B^\top$ denote contraction in mode three.
For $M\in\mathbb R^{n\times n}$ use $(M\otimes v)_{ijk}=M_{ij}v_k$. Write

$$
\begin{aligned}
\mathcal A&=\operatorname{col}A,\quad \mathcal B=\operatorname{col}B,\quad e=e_1\in\mathbb R^r,\\
D&=\operatorname{diag}(C^\top g),\quad E=\operatorname{diag}(C^\top h),\quad
S=B^\top F,\quad \Lambda=ED^{-1},\\
P&=ADS,\quad Q=BS^{-\top},\quad \widehat R=S^{-1}RS .
\end{aligned}
$$

Section 6 justifies the rank, invertibility and nonvanishing assumptions below.
In particular assume that $A,B$ have full column rank, $S,D,E$ are invertible and
$\mathcal B\ne\operatorname{col}F$. Since $F^\top f=0$ and $F^\top B$ is invertible,
$f\notin\mathcal B$. We have

$$
T(g)=P Q^\top,\qquad T(h)=P\widehat\Lambda Q^\top,\qquad
T(v)F Q^\top=T(v).
$$

**First $X$ solve.** Only the $g$ and $u$ slices can change. Their new fits have the form

$$
X_G F^\top,\qquad (X_U+X_G ee^\top)F^\top + x_V f^\top .
$$

The coefficients $X_G,X_U+X_G ee^\top,x_V$ are free and determine the unknowns uniquely.
Orthonormality of the columns of $[F,f]$ gives the unique solution

$$
X_G=P,\qquad X_U=R_0:=T(u)F-Pee^\top,\qquad x_V=v_0:=T(u)f .
$$

This improves strictly since $P\ne0$.

**First $Y$ solve.** Assume $R_0$ has rank $r$. Its columns form a basis of $\mathcal A$,
so $R_0 a=v_0$ for a unique vector $a$. The solution is

$$
Y_G=Q,\qquad Y_U=Q-fa^\top .
$$

Indeed $P Y_G^\top$ fits $T(g)$ exactly and forces $Y_G$. On the $u$ slice we then have
$Pee^\top Q^\top+R_0(Q-fa^\top)^\top+v_0 f^\top=T(u)$, forcing $Y_U$.
This improves strictly because the preceding $g$ fit was $T(g)FF^\top$, which has rows in
$\operatorname{col}F$ whereas $T(g)$ has row space $\mathcal B$. The residual is now zero
on $u$ and is $T(h)\otimes h$ in the plane spanned by $g,h$.

**Plane projection.** Suppose the plane residual is
$\theta T(h)\otimes(h-dg)$ with $\theta>0$. If a group's plane contribution is
$M_0\otimes z(a)$, the best unrestricted matrix increment and the resulting plane residual are

$$
\Delta M=\theta\frac{a-d}{1+a^2}T(h),\qquad
\theta L(d,a)T(h)\otimes(h-ag). \tag{1}
$$

This projects each third-mode fiber on $z(a)$. The decrease in squared plane residual is
$\theta^2(a-d)^2\|T(h)\|_F^2/(1+a^2)$, positive when $a\ne d$.
Every transition used between these projections has different slopes and $1+ad>0$.

**First visits to $H_a$.** The two successive solves implement (1) together. With $M_0=0$
and $M=\Delta M$, the unique $X$ is $MF$ by orthogonality. This is nonzero of rank $r$
because $M$ is a nonzero multiple of $T(h)$ and $T(h)F=AES$. The unique $Y$ is then $Q$
because $MF Q^\top=M$. Both decreases are strict, the second because $MFF^\top\ne M$ by
the row space condition. Neither solve touches $u$.

**Later visits to $H_a$.** Every positive slope is entered from a smaller slope and every
negative slope from a larger one. The group $H_0$ is entered from $-1$ both times.
Consequently all increments to any one $H_a$ have the same nonzero sign as multiples of
$T(h)$. The desired matrix is always a nonzero scalar multiple of its previous value.
Rescaling the changing factor realizes it. The other factor has full column rank, so this
solution is unique. This proves (1) inductively at all such visits, provided the intervening
$G$ visits implement their plane projections. At the end of preparation the residual in
the plane is $\theta_1 T(h)\otimes h$, with $\theta_1>0$ the product of the preparation
transition factors $L$. The $u$ slice remains fitted.

## 3. The principal group in the plane

We first compute the targets ignoring the $u$ coordinate of the first slot of $G$.
Section 4 proves that the same plane targets are attained by the actual joint solves.
Start a cycle at $(X_G,Y_G)=(P,Q)$ and plane residual $\theta T(h)\otimes h$.
A $G$ visit has plane slope zero. At the end of list $i$, with last slope $a_i'$,
(1) asks for a change $d_i\theta T(h)$ to $X_GY_G^\top$, where
$d_i=-a_i'\prod_{\ell=1}^i\kappa_\ell$. The return to slope zero contributes $L(a_i',0)=1$.

In order the four coefficients are

$$
d_1=-\alpha(b)\kappa_1=-b\tau(b),\quad
d_2=-\kappa_1\kappa_2/2,\quad
d_3=\kappa_1\kappa_2\kappa_3=-d_2,\quad
d_4=b\tau(b)=-d_1.
$$

Define

$$
t=\theta d_1,\quad w=(d_1+d_2)/d_1>1,\quad
H=I+t\Lambda,\quad J=I+wt\Lambda,\quad W=\widehat{JH^{-1}}.
$$

Assume $H,J$ invertible. The four target products in $G$ are $P\widehat R Q^\top$
for $R=H,J,H,I$, respectively. The exact pairs after each visit are

| Visit | Cycle $b_{\star}$ | Cycle $1$ |
| --- | --- | --- |
| 1 | $(P,Q\widehat H^\top)$ | $(P\widehat H,Q)$ |
| 2 | $(PW,Q\widehat H^\top)$ | $(P\widehat H,QW^\top)$ |
| 3 | $(P,Q\widehat H^\top)$ | $(P\widehat H,Q)$ |
| 4 | $(P,Q)$ | $(P,Q)$ |

Use the $t,w$ of the respective cycle. Multiplication gives the required products since
$W\widehat H=\widehat H W=\widehat J$. The transpose in the second factor matters because
$S$ need not be orthogonal. Each pair changes only the scheduled factor and the frozen
factor has full column rank. This proves uniqueness for the plane fit in $G$.
Each cycle restores both factors of $G$ and leaves plane residual $\tau(b)\theta T(h)\otimes h$.

For pair $j$ let $\theta_j=\theta_1(\tau(b_{\star})\tau(1))^{j-1}$. The two values of $t$ agree since

$$
t_j=-b_{\star}\tau(b_{\star})\theta_j=-\tau(1)\tau(b_{\star})\theta_j. \tag{2}
$$

These $t_j$ are distinct and nonzero. The two values of $w$ need not agree.
At visit 2 of cycle $b_{\star}$ the first $X_G$ column changes by $P(W-I)e$.
At visit 2 of cycle $1$ the first $Y_G$ column changes by $Q(W^\top-I)e$.
With $\lambda_i=\Lambda_{ii}$, $p=DS e$ and $q'=S^{-\top}e$, these changes are

$$
\begin{aligned}
\Delta x_j &=(w_{\star}-1)t_j\sum_i\frac{p_i\lambda_i}{1+t_j\lambda_i}a_i,\\
\Delta y_j &=(w_1-1)t_j\sum_i\frac{q'_i\lambda_i}{1+t_j\lambda_i}b_i ,
\end{aligned} \tag{3}
$$

where $w_{\star},w_1$ refer to the two cycles. Indeed
$JH^{-1}-I=(w-1)t\Lambda(I+t\Lambda)^{-1}$, while
$P\widehat R=ADRS$ and $Q\widehat R^\top=B R S^{-\top}$ for diagonal $R$.

## 4. Why the joint solves force the new columns

Write $x=X_G e$, $y=Y_G e$. The $G$ contribution to the $u$ slice is $xy^\top$.
All extra slots in a $G$ block have third factor $u$, so the plane part of the objective
has the lower bound computed in Section 3, attained only by its displayed $G$ solution.
The $u$ part has lower bound zero. The rest is frozen. We show that both bounds are
attainable simultaneously, uniquely.

* On an $X$ visit the $G$ solution changes this slice by $\Delta x\,y^\top$ with
  $\Delta x\in\mathcal A$ and $y\in\mathcal B$. The extra slots have frozen second factors
  $[Y_U,f]$, using either $V$ or a fresh $L_j$. Suppose these form a basis of
  $\mathcal B+\mathbb R f$. If $y=Y_U c+\gamma f$, the unique corrections are
  $-\Delta x\,c^\top$ to $X_U$ and $-\gamma\Delta x$ to the last vector.
  Their products cancel the change exactly. In particular
  $x_{L_j}=-\gamma_j\Delta x_j$ on the exceptional visit, since this vector started at zero.
* On a default $Y$ visit the change is $x\,\Delta y^\top$, with $x\in\mathcal A$,
  $\Delta y\in\mathcal B$. If $X_U$ is a basis of $\mathcal A$, write $x=X_U c$.
  The unique correction is $-\Delta y\,c^\top$ to $Y_U$.
* On an exceptional $Y$ visit, assume $[X_{U_{2:r}},x_{L_j}]$ is a basis of $\mathcal A$.
  Write $x=X_{U_{2:r}}c+\nu_j x_{L_j}$. The same calculation gives the corrections
  $-\Delta y_j\,c^\top$ to $Y_{U_{2:r}}$ and $-\nu_j\Delta y_j$ to $y_{L_j}$.

These formulas keep every first factor involved in $\mathcal A$ and every second factor
involved in $\mathcal B+\mathbb R f$. They prove by induction the asserted exact $u$ fit,
the plane trajectory and full design rank at each $G$ visit under the stated basis assumptions.
In particular a perturbation in a block that leaves the fitted tensor unchanged has zero $G$
part by plane injectivity, then zero remaining part by independence in the $u$ calculation.
The plane improvement is strict by (1). At the end the $L$ columns are

$$
x_{L_j}=-\gamma_j\Delta x_j,\qquad
y_{L_j}=
\begin{cases}
 f & 1\le j\le r,\\
 f-\nu_j\Delta y_j & r<j\le 3r-1 .
\end{cases} \tag{4}
$$

The first $r$ second factors stay at $f$ throughout. Each other factor in (4) stays frozen
after its indicated visit. Section 6 verifies the bases and
the nonvanishing of the indicated $\gamma_j,\nu_j$.

## 5. Exactness and uniqueness of the last block

Suppose the $\lambda_i$ are distinct and nonzero, and $p_i q'_i\ne0$ for all $i$.
Set

$$
d(t)=\prod_i(1+t\lambda_i),\qquad
\ell_i(t)=\prod_{m\ne i}(1+t\lambda_m),\qquad
X(t)=\sum_i p_i\lambda_i\ell_i(t)a_i,\qquad
Y(t)=\sum_i q'_i\lambda_i\ell_i(t)b_i .
$$

Here $X(t),Y(t)$ are proof-only vector polynomials. By (3) $\Delta x_j,\Delta y_j$ are
nonzero scalar multiples of $X(t_j),Y(t_j)$ respectively. The multipliers are
$(w_{\star}-1)t_j/d(t_j)$ and $(w_1-1)t_j/d(t_j)$ with $d(t_j)\ne0$.
The $\ell_i$ form a basis of the polynomials of degree at most $r-1$ by evaluation at
$-1/\lambda_i$. Hence $X(t_1),\ldots,X(t_r)$ are linearly independent. Indeed the evaluation
matrix of the $\ell_i$ at these $r$ distinct nodes is invertible, and the columns
$p_i\lambda_i a_i$ are independent.

The first $r$ products in (4) are therefore a basis of
$\mathcal F=\{a f^\top:a\in\mathcal A\}$. For $j>r$ subtract the part in $\mathcal F$
from each product. By (4) what remains is a nonzero multiple of
$M(t_j)=X(t_j)Y(t_j)^\top$. These matrices belong to
$\mathcal M=\operatorname{span}\{a_i b_s^\top:1\le i,s\le r\}$.
The two spaces intersect only in zero since $f\notin\mathcal B$.

The last $2r-1$ evaluations of $M$ are independent. In fact the $a_i b_s^\top$ are independent
by the two full column ranks. In that basis the coordinate polynomials of $M(t)$ are nonzero
multiples of $\ell_i(t)\ell_s(t)$. Their span contains every monomial of degree at most $2r-2$,
since each is a product of two monomials of degree at most $r-1$. A linear relation on the
$2r-1$ evaluations would then annihilate the evaluations of every polynomial of degree at most
$2r-2$ at those nodes. Taking the Lagrange polynomials for the nodes forces every coefficient
of the relation to vanish.

It also follows by entrywise interpolation that these matrices span $M(t)$ at every real $t$.
At $t=-1/\lambda_i$, $M(t)$ is a nonzero multiple of $a_i b_i^\top$. Thus the $3r-1$
products $x_{L_j}y_{L_j}^\top$ are independent and span a space containing all $a_i b_i^\top$.

Just before the last solve the residual in the plane is a positive multiple of $T(h)\otimes h$,
the $u$ component is zero, and outside those three directions the residual equals the input
there. Every slice of this **residual** is consequently in the span of the $a_i b_i^\top$.
Fitting increments of the $3r-1$ selected third factors therefore annihilates the residual.
Independence gives uniqueness, and the decrease is strict since $T(h)\ne0$.
This uses all frozen slots at their actual values, including every earlier $u$ compensation.

## 6. Genericity for the whole trajectory

Fix the signs and the dimensions. The smoothed entries have a joint density for every choice
of deterministic means. A nonzero real polynomial vanishes with probability zero, for instance
by induction on the number of variables and Fubini's theorem.

Full ranks of $A,B$, invertibility of $S$, and $\mathcal B\ne\operatorname{col}F$ follow from minors,
using $n\ge r+1$. The entries of $Se$ and $S^{-\top}e$ are generically nonzero by the first
column and the corresponding cofactors of the freely variable square matrix $S$. The vectors
$C^\top g,C^\top h$ have joint density, so $D,E$ are invertible almost surely and the ratios
$\lambda_i$ are nonzero, distinct and avoid each of $-1/t_j,-1/(w_{\star}t_j),-1/(w_1t_j)$.
This covers $H,J$ and every assumption on $p,q'$.

### 6.1. A witness for the changing bases

It remains to justify the rank of $R_0$, all basis assumptions in Section 4, and the nonzero
coefficients $\gamma_j,\nu_j$ in (4). The formulas through Section 4 define a finite rational
recursion starting with the input factors. A coordinate solve with a full column rank matrix
$N$ uses $(N^\top N)^{-1}N^\top$ on its column space. The indicated vectors lie in those
spaces by the dimension and containment arguments above whenever the successive ranks hold.
To prove that no required denominator, Gram determinant or indicated coefficient vanishes
identically, it suffices to exhibit one point at which the recursion is defined and all these tests
succeed. This point need only test Sections 2–4. The interpolation conditions of Section 5
were checked separately by other nonzero polynomials.

Take $A$ to consist of the first $r$ coordinate vectors. Choose

$$
B=F+fe^\top,\qquad C^\top g=\mathbf 1,\qquad C^\top u=\mathbf 1+e,\qquad
C^\top h=\delta\mathbf 1
$$

with $\delta>0$ sufficiently small for this fixed $r$. The three row prescriptions are
compatible by orthogonality. We have $S=B^\top F=I$, $B^\top f=e$, $P=A$, $Q=B$ and $\Lambda=\delta I$.
Since $\operatorname{diag}(C^\top u)=I+ee^\top$, the first solve gives
$R_0=A(I+ee^\top)-Aee^\top=A$ and $v_0=A(I+ee^\top)e=2Ae$.
Thus $R_0a=v_0$ forces $a=2e$, so the second solve gives $Y_U=B-2fe^\top$.
In particular $X_U=A$ and $Y_U$ agrees with $B$ in columns $2,\ldots,r$.
The auxiliary fits at the start work for every
$\delta>0$ since $T(h)=\delta AB^\top$ has rank $r$.

In the plane computation each principal pair has the form $(s A,t' B)$ with
$s,t'=1+O(\delta)$ by the table in Section 3. The finitely many factors $1+t_j\delta$
and $1+wt_j\delta$ are nonzero for sufficiently small $\delta$. Every change $\Delta s$
or $\Delta t'$ is $O(\delta)$, and at visit 2 of either cycle the scalar change is
$(w-1)t_j\delta/(1+t_j\delta)\ne0$.

We show inductively that the columns $2,\ldots,r$ of $X_U,Y_U$ remain those of $A,B$,
and the first ones have the form

$$
X_{U_1}=\xi Ae,\qquad Y_{U_1}=\zeta Be-2f,\qquad \xi,\zeta=1+O(\delta).
$$

Initially $\xi=\zeta=1$. The following are precisely the coordinate solves in Section 4.

* At an $X$ visit the vector $t'Be$ has coefficients $t'/\zeta$ and $2t'/\zeta$
  on $\zeta Be-2f$ and $f$. All other coefficients vanish. Thus
  $\xi$ changes by $-\Delta s\,t'/\zeta$, and the selected extra vector in $V$ or $L_j$
  changes by $-2\Delta s\,t'Ae/\zeta$. The coefficient $\gamma_j=2t'/\zeta$ at a
  fresh slot is nonzero. It gives $x_{L_j}=\ell Ae$ with $\ell\ne0$ at that visit.
* At a default $Y$ visit the coefficient of $sAe$ on $\xi Ae$ is $s/\xi$, the others
  vanish, and $\zeta$ changes by $-s\Delta t'/\xi$.
* At an exceptional $Y$ visit the basis consists of columns $2,\ldots,r$ of $A$ and
  $\ell Ae$. Thus $\nu_j=s/\ell\ne0$ and only $y_{L_j}$ changes among the extra columns.
  This change need not be small. The column is frozen hereafter, the $u$ fit is restored
  exactly, and the next recursion uses neither this coefficient nor this column.

The changes to $\xi,\zeta$ are all $O(\delta)$ at each of finitely many steps, so the induction
holds for sufficiently small positive $\delta$. In particular $[Y_U,f]$, $X_U$ and each
replacement basis have full rank whenever used. This verifies all the additional rational tests
at the witness, including those after the first recorded pair. No uniform lower bound in $r$
on the allowed $\delta$ is needed.

Clearing denominators now leaves only a finite union of zero sets of nonzero polynomials.
The repeated ratios at the witness do not affect this conclusion. The union of the exceptional
sets over the finitely many sign choices is still null. Thus for every base triple, almost every
once-smoothed input succeeds for every allowed start. Since the algorithm sees only $T$, the same
success statement holds under the induced law of the input tensor.

## 7. Cost and scope

For $r\ge2$ there are $2+12+3+22(3r-1)+1=66r-4$ solves. Each has at most $n^3$ rows
and $nk$ scalar unknowns, so even dense elimination, residual evaluation and the guards have
polynomial arithmetic cost. The constants and all initialization entries require only rational
operations and finitely many random bits. Exact recovery suffices for every $0<\varepsilon<1$.
The hidden matrices, the basis solves in the analysis, the nodes and the witness are never
computed by the algorithm. Every update is an ordinary unrestricted block solve in the displayed
slot coordinates. In particular ordinary Moore–Penrose least squares gives exactly this trajectory
on the success event.

[old]: ../../hlawka-diagonal/attempts/20261122-1435-PST-route-t-gap-sprint/scout/general-below22/third-pass/referee/TR-09/strict-als.tex
