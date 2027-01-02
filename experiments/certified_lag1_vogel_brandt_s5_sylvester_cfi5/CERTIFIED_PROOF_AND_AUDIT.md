# Certified Proof and Audit Report

**ALL_FOUR_PILLARS_CERTIFIED**

| Pillar | Verdict | Certified result and required qualification |
|---|---|---|
| 1. Lag one and Vogel | ALL_FOUR_PILLARS_CERTIFIED | The sharp upper constants and all-rank inequality hold. The unrestricted lower estimate fails at size three. The AR precision is tridiagonal, the KM inverse dense. |
| 2. Brandt and Hecke | ALL_FOUR_PILLARS_CERTIFIED | The $S_4,S_5$ fields, three cubic orders and inert census pass. Correct the cyclic quartic control, distinguish the field components and include the indexed-dart factors. |
| 3. Inertia and codes | ALL_FOUR_PILLARS_CERTIFIED | Count distinct active atoms. Specify endpoints, ports and local distance. The two CSS codes attain $(d_X,d_Z)=(4,4),(7,7)$ respectively. |
| 4. Counting-free logic | ALL_FOUR_PILLARS_CERTIFIED | Five variables are necessary and sufficient. The diagonal needs incomparable neighborhoods. The rigidity scores are maxima, and all ten SRGs are independently exhausted. |

**Release scope.** The original finite results largely survive. The proof below distinguishes actual source tests from stronger readings posed for audit. In particular, the small-weight failures are outside the published weight grid, and the path counterexample does not invalidate the regular twin-free hypothesis in Study-C. The arithmetic and graph calculations are finite certificates. The all-size and all-rank statements rest on the symbolic arguments, with independent exact checks of their algebra and boundary cases. The forward research suggestions in the maps are outside the certified claims.

**Independence.** The source maps, verifiers and delta note were read as specifications and audit targets. No source program was run, imported or used as a library. The requested Study-A filename without the final suffix was absent. Its actual counterpart ends in `_b47_quartic.py`. The new executable has no file or network input. It derives the Brandt matrices by integral ideal multipliers, constructs the binary codes from those matrices, computes Lie traces from root systems, and classifies the 26-vertex graphs a second way without any supplied graph catalogue. Expected numbers in comparisons and the mathematical input data (order bases, local codes, named polynomials for controls) are distinguished from computed matrices.

**Reading guide.** The single-atom threshold in Pillar 1 concerns loss of positive definiteness. Pillar 2 uses ascending coefficient lists and zero-based labels for classes. In Pillar 3 the local check assigned to an edge depends on the specified incidence order. In Pillar 4 the existential choice of marks is part of the statement. The last section records the exact replay and hashes.

## Pillar 1. Lag one, the Robin kernel and the degree-four trace

**Verdict.** The lag-one law, the two AR(1) identities, both closed forms, the uniform upper estimate and all the specified finite sign tests hold. The published lower estimate holds on the whole stated weight grid for every size $N\ge3$, but fails at smaller positive weights already for $N=3$. There is a uniform replacement and an exact cutoff below. The Vogel trace relation and all-rank $B/C$ separation hold with the specified normalized traces. The 48 entries count labels, including isomorphic repetitions.

### Measures, endpoints and inverses

Use indices $1,\ldots,N$. In the Sato-Tate (ST) law take $x=(2\cos\theta)^2$, with density $2\sin^2\theta/\pi$ on $0\le\theta\le\pi$. In the Kesten-McKay (KM) law take $q>1,\ \lambda=2\sqrt q\cos\theta,\ x=\lambda^2/q$, with density
$$
 \frac{(q+1)\sqrt{4q-\lambda^2}}{2\pi((q+1)^2-\lambda^2)}
$$
in $\lambda$ on its real support. In either case $u=x/2-1=\cos\phi,\ \phi=2\theta$. Write $r=1/q$ for KM and $r=0$ for ST. The change of variable gives density relative to $d\phi/(2\pi)$
$$
 \frac{(1+r)(1-\cos\phi)}{1-2r\cos\phi+r^2}
 =1-(1-r)\sum_{k\ge1}r^{k-1}\cos(k\phi)
$$
by a geometric series. Thus $G_{ij}=\mathbb E T_{|i-j|}(u)$ has diagonal 1 and lag $k\ge1$ equal to $-(1-r)r^{k-1}/2$. It is strictly positive definite (the integral of a nonzero squared trigonometric polynomial against a density positive almost everywhere). Using lag two with this variable is already wrong in size two.

Let $L$ have diagonal 2, adjacent entries $-1$ and all other entries zero. For ST, $2G=L=H_{\rm eq}+e_Ne_N^t$, since the form of $H_{\rm eq}$ is $\sum_{i=1}^N(z_i-z_{i-1})^2,\ z_0=0$. Inverting the unit triangular difference map gives $H_{\rm eq}^{-1}(i,j)=\min(i,j)$ and determinant 1. The rank-one determinant lemma and inverse update give
$$
 \det G=(N+1)2^{-N},\qquad G^{-1}_{ij}=2\big(\min(i,j)-ij/(N+1)\big).
$$

For KM set $h=q-1,\ M=L-r(e_1e_1^t+e_Ne_N^t),\ K_{ij}=r^{|i-j|}$. Always count both endpoint terms, including at $N=1$. Subtracting $r$ times the preceding coordinate from each coordinate after the first diagonalizes the covariance $K$ by congruence to $\mathrm{diag}(1,1-r^2,\ldots,1-r^2)$. Consequently
$$
 \frac{q^2-1}{q}K^{-1}=M+\frac{h^2}{q}I,\qquad
 G=\frac{q+1}{2}I-\frac h2 K=\frac{q}{2h}MK,\qquad
 G^{-1}=\frac2{q+1}I+\frac{2h^2}{q(q+1)}M^{-1}.
$$
The first identity follows by expanding the squared differences. The other two follow by substitution, with commutation automatic. Dropping the endpoint corrections changes the first diagonal of the product for $N\ge2$ by $1/(2h)$, already $1/2$ for $q=N=2$. The scaled precision has an equivalent random-walk description with unit edge precision, endpoint precisions $h/q$ at **both** ends and observation precision $h^2/q$ at every node. Adding those observations on top of the scaled stationary AR precision would count them twice.

For both laws put $a=r/(1-r)$, $D=N+1+2a$, and take $M=L$ in the ST case. Allow lengths $1+a$ on the outer edges to grounded sites and length 1 on the inner edges. The quadratic form is the sum of squared differences divided by edge length. For $i\le j$,
$$
 M^{-1}_{ij}=\frac{(i+a)(N+1-j+a)}D.
$$
Indeed each column is piecewise linear in distance to the left ground, vanishes at both grounds and has a unit drop in slope at its source. For finite $q$ this is $(hi+1)(h(N+1-j)+1)/(h(hN+q+1))$, exactly the scout kernel. The leading minors before the last endpoint correction are $1+k(1-r)$ for size $k$, by the second-difference recurrence. Subtract $r$ times the preceding minor at the last step to obtain $\det M=D/(1+a)^2$, also valid at size one. With $\det K=(1-r^2)^{N-1}$ this gives
$$
 \det G=\frac{D(1+2a)^{N-1}}{(2+2a)^N}
 =\frac{(q+1)^{N-1}(hN+q+1)}{(2q)^N}\quad\text{(last expression for KM)}.
$$
The inverse costs a constant number of arithmetic operations **per entry**. Writing it out takes quadratic space. At $q=1$ the continuous law gives $G=I$. At this endpoint $M$ is singular for every size and $K$ is singular for $N\ge2$. The formulas involving these inverses must be interpreted by a limit. The domain of the probability and threshold claims below is $q>1$ or ST. The displayed algebraic identities extend as rational identities wherever their terms are defined.

**Which inverse is tridiagonal?** For $N\ge2$, the scaled $K^{-1}$ has endpoint diagonals $q$, interior diagonals $q+1/q$ and off-diagonals $-1$. At size one it is $[q-1/q]$. The inverse of $G$ has strictly positive entries throughout, by the bridge formula. At the smallest possible size for a violation of tridiagonality, $q=2,N=3$, $G^{-1}_{13}=2/9$ (cofactor $3/16$, determinant $27/32$). The first precision identity says that $M$ is an affine polynomial in $K^{-1}$, so $MK=KM$ with no further condition. The $q\to\infty$ limit of $G$ recovers ST entrywise.

### The two forms and the leading constant

Set $c=(N-1)/2,\ y_i=i-(N+1)/2,\ A=q_{TT}(4)=\mathbf1^tG^{-1}\mathbf1$. The second Chebyshev vector at the edge has entries $i-1=y_i+c$ (the sequence $U_{i-2}(1)$ with $U_{-1}=0$). Since $G^{-1}$ commutes with reversal, its Schur complement against the constant vector is $Q=Q_{\rm odd}=y^tG^{-1}y$.

For a vector $z$, let $S_k=\sum_{i>k}z_i,\ 0\le k\le N$, with edge lengths $l_0=l_N=1+a$, all others 1. The kernel above is $\min(i,j)+a-(i+a)(j+a)/D$, hence
$$
 z^tM^{-1}z=\sum l_k S_k^2-\frac{(\sum l_k S_k)^2}D.
$$
For $z=\mathbf1$, $S_k=N-k$ has weighted mean $N/2$. For $z=y$, $S_k=k(N-k)/2$ vanishes at both ends and its sums of first and second powers are $v=N(N^2-1)/12$ and $v(N^2+1)/10$. These follow by summing powers, or by the finite differences checked over $\mathbb Z[N]$ in the verifier. Write $\alpha=2a/(1+2a),\ \beta=2/((1+a)(1+2a))$. Then
$$
 A=\alpha N+\beta\left(\frac{N(N+1)(N+2)}{12}+\frac{aN^2}{2}\right),
 \quad Q=\alpha v+\beta\left(\frac{v(N^2+1)}{10}-\frac{v^2}D\right).
$$
ST gives $A=\binom{N+2}3,\ Q=\binom{N+3}5/3$. For KM, setting $D_q=hN+q+1$, expansion gives exactly
$$
 \begin{aligned}
 A&=\frac{N\{h^2N^2+3(q^2-1)N+2(q^2+4q+1)\}}{6q(q+1)},\\
 Q&=\frac{N(N^2-1)}{360q(q+1)D_q}
 \{h^3N^3+6h^2(q+1)N^2+h(11q^2+38q+11)N+6(q+1)(q^2+8q+1)\}.
 \end{aligned}
$$
Here $A\ge N$ by direct subtraction. Since $D\ge N+1$, $Q\ge(\beta/2)Q_{\rm ST}>\beta N^5/720$ for every $N\ge2$. The strict inequality follows from $(N^2-1)(N+2)(N+3)-N^4=5N^3+5N^2-5N-6>0$. At fixed $q$, $Q\sim\beta N^5/720$. The reciprocal coefficient $720/\beta=360q(q+1)/(q-1)^2$ decreases strictly to 360. The bound is uniform. The equivalence is uniform for $q\ge2$ by $0\le a\le1$, and fails to be uniform as $q\downarrow1$. For example take $q=1+N^{-2}$. Then $\alpha v$ alone has order $N^3$ while $\beta N^5/720$ has order $N$.

For a lag-two control, splitting into parity chains gives $Q_{\rm lag2}(2k)=8Q_{\rm ST}(k)+A_{\rm ST}(k)/2$ and $Q_{\rm lag2}(2k+1)=4(Q_{\rm ST}(k)+Q_{\rm ST}(k+1))$. Indeed the within-chain steps double and the centers shift by $\pm1/2$ only in even size. The factor four is asymptotic. At size 12 the two values are 1001 and 364, with ratio $11/4$.

### The sharp threshold and a small-weight failure

The tested matrix adds $w[T_{|i-j|}(x/2-1)]$ to $G$, with $w>0$. Put $d=1/w,\ \delta=x-4>0,\ \cosh t=1+\delta/2$. The atom equals $CC^t-SS^t$ with $C_i=\cosh(y_i t),\ S_i=\sinh(y_i t)$. The vectors have opposite reversal parity. Therefore the determinant ratio is
$$
 (1+wC^tG^{-1}C)(1-wR(\delta)),\qquad R(\delta)=S^tG^{-1}S .
$$
The even block stays positive, and on the odd block a single direction can lose positivity. Thus $R(\delta_*)=d$ characterizes loss of definiteness, with one negative eigenvalue afterwards. At $N=1$ no root exists.

For positive positions $y,z$, the reflected difference of inverse entries is
$$
 B_{yz}=\alpha\,\mathbf1_{y=z}+\beta\min(y,z)(1-2\max(y,z)/D)>0.
$$
Consequently $R(\delta)/(Q\delta)$ is a weighted average of $f_y f_z$ with weights $2yzB_{yz}/Q$, where $f_y=\sinh(yt)/(2y\sinh(t/2))$. For $k=2y$, the polynomial $U_{k-1}(\cosh(t/2))/k=f_y$ gives
$$
 f_y^2=\prod_{j=1}^{k-1}\left(1+\frac{\delta}{4\sin^2(j\pi/k)}\right).
$$
This follows by pairing the roots $\cos(j\pi/k)$ and normalizing at zero. All factors occur in pairs except a single $1+\delta/4$ for even $k$. Since all $2y$ have the same parity, each $f_yf_z$ is a polynomial with nonnegative coefficients. The term $y=z=c$ proves that $R$ has degree $N-1$ with strictly positive coefficients in every degree from 1 through $N-1$, and first coefficient $Q$. This proves existence and uniqueness. At $N=2$, $R=Q\delta$, so $\delta_*=3/w$ for ST or $(3q-1)/(qw)$ for KM.

For $N\ge3$, the coefficient of $\delta$ in $f_y^2$ is $(4y^2-1)/12$, by expansion of the hyperbolic quotient. Put $b=N(N-2)/12=(4c^2-1)/12$. Applying $1+v\le e^v$ factor by factor and then taking a geometric mean gives $f_yf_z\le\exp(b\delta)$. At $s=d/(Q+bd)$ this gives $R(s)\le Qs\exp(bs)<Qs/(1-bs)=d$. Hence for **all** positive weights
$$
 \boxed{\quad \frac{1}{wQ+b}<x_*-4<\frac1{wQ}<\frac{720}{\beta w N^5}.\quad}
$$
Explicitly, the final upper bound on $x_*-4$ is $360/(wN^5)$ for ST and $360q(q+1)/(w(q-1)^2N^5)$ for KM. Both are strict for every $N\ge2$. The upper coefficient cannot be decreased at fixed $q$ or for ST. At any fixed $w>0$, $b/(wQ)\to0$, so the two inner estimates have the same leading constant. At fixed size $1/(wQ)$ is also asymptotically attained as $w\to\infty$. The exact polynomial root remains the sharp finite-size test.

The published lower endpoint uses $\widetilde q_{UU}=Q+c^2A/(1+wA)$, so $L(d)=1/(w\widetilde q_{UU})=d/(Q+c^2Ad/(A+d))$. If $d\le2A$, then $c^2A/(A+d)\ge c^2/3>b$, so $L(d)<s$. This includes every $w\ge1/5$ at every $N\ge3$. For arbitrary weights write $H(u)=(R(u)-Qu)/u^2$. The exact validity condition is
$$
 H(L(d)) < c^2A\,\frac{QA+(Q+c^2A)d}{(A+d)^2}.
$$
Indeed this is $R(L(d))<d$ after division by $L(d)^2$. The left side is positive and nondecreasing since $L$ increases and $H$ has nonnegative coefficients. For $d\ge2A$ the right side decreases strictly to zero, by differentiation. Thus equality defines a unique cutoff $d_0>2A$, and the strict lower estimate holds exactly for $w>1/d_0$.

At size two the middle strict inequality is an equality, as the exact root shows. The first possible failure of the proposed lower bound on its $N\ge3$ domain is $N=3$, where $R(u)=Qu(1+u/4)$. The verifier checks all reciprocal-integer weights up to the first failure in each of the following two cases.

| Law | $A$ | $Q$ | $w$ | $L(d)$ | $R(L(d))-d$ |
|---|---:|---:|---:|---:|---:|
| ST | 10 | 2 | $1/222$ | $12876/671$ | $221778/450241$ |
| KM at $q=2$ | $31/6$ | $16/9$ | $1/72$ | $37503/3437$ | $3717900/11812969$ |

The verifier evaluates $R$ without square roots. For half-integral positive positions it starts with $\sinh(t/2)/\sqrt\delta=1/2$. For integral positions it also divides out $\cosh(t/2)$, starting with value 1 at position one. Both sequences satisfy $u_{j+1}=(2+\delta)u_j-u_{j-1}$. Odd reflection, the suffix-sum form, and restoration of the squared scale give $R$. This covers the source's 180 KM triples, 42 ST triples and 30 additional triples at $q=47$, plus sizes one and two separately.

### Collision test by characteristic polynomials

Remove the trivial root $q+1$, leaving monic $f$ of degree $m$ with roots $\lambda$. With $X^2=(1+qz)^2/z$ form
$$
 H(z)=(-1)^m z^m f(X)f(-X)=\prod_\lambda((1+qz)^2-\lambda^2z).
$$
Expanding $-zH'/H$ gives coefficients $2q^k\sum_\lambda T_k(\lambda^2/(2q)-1)$ for $k\ge1$, by the logarithmic derivative of each quadratic. This recovers the normalized graph moments scaled by $2m q^k$. Positive diagonal congruence by $\operatorname{diag}(q^i)_{i=0}^{N-1}$ and scaling by $2m$ make both the pure and the mixed Toeplitz tests integral. The Brandt input is regenerated in Pillar 2.

For the two-bridge graphs, the block even under exchange of the halves is $J-I$. On the odd block, differences of the two bridge endpoints give eigenvalue $1$, contrasts on the remaining $q$ sites give $-1$, and the block on the two cell constants is $\left(\begin{smallmatrix}-1&q\\2&q-1\end{smallmatrix}\right)$. Thus the full polynomial is
$$
 (X-q-1)(X+1)^{2q}(X-1)(X^2-(q-2)X+1-3q).
$$
The quadratic at $2\sqrt q$ has sign that of $q+1-2(q-2)\sqrt q$, positive for 3 and negative for 4 and 5. Its value at the negative endpoint is positive. The latter two examples have precisely one outlier.

| Input | Pure determinant signs, $N=2,\ldots,10$ | KM plus graph |
|---|---|---|
| $B_{47}(5)$ | +++++++00 | +++++++++ |
| Barbell 3 | +++++0000 | +++++++++ |
| Barbell 4 | ++---0000 | +++------ |
| Barbell 5 | +----0000 | ++------- |

Size one is positive. Every in-band atom is a positive semidefinite cosine Gram matrix of rank at most two. Thus both Ramanujan mixtures are positive definite at every size. In the two other mixtures the determinant first becomes negative at 5 and 4, respectively. The matrices are **indefinite** there since the diagonals are positive. The single outlier contributes at most one negative direction, and leading principal inclusion preserves a negative direction at every larger size. On the orthogonal complement of the negative rank-one term the KM contribution is strictly positive, so the mixed determinant stays negative.

### The trace identity without a rank table

Take a complex simple Lie algebra $\mathfrak g$ of dimension $d$. In a Killing-orthonormal basis let $A_i=\operatorname{ad}(e_i)$ and $\Omega=\sum_i A_i\otimes A_i$. The Killing normalization gives $\operatorname{tr}(A_iA_j)=\delta_{ij}$ and $\sum_i A_i^2=I$ by invariance, irreducibility and trace. The conventions are
$$
 L_k=d^{-1}\operatorname{tr}_{\mathfrak g^{\otimes2}}\Omega^k,\qquad
 T_k=d^{-1}\operatorname{tr}_{S^2\mathfrak g}(2I+2\Omega)^k.
$$
In particular the second trace uses the total Casimir and divides by $d$. Tracelessness and orthonormality give $L_1=0,\ L_2=1$. Since the matrices are skew for the Killing form,
$$
 \operatorname{tr}(A_iA_jA_k)=\tfrac12\operatorname{tr}(A_i[A_j,A_k])
 =\tfrac12\langle e_i,[e_j,e_k]\rangle .
$$
The sum of the **squares**, without conjugation, of these structure constants is $-\sum_j\operatorname{tr}(A_j^2)=-d$. Hence $L_3=-1/4$.

On $\Lambda^2\mathfrak g$ use the determinant pairing and let $b(u\wedge v)=[u,v]$. Then $\Omega=b^*b$ by the Jacobi identity
$$
 \langle[u,w],[v,z]\rangle-\langle[u,z],[v,w]\rangle=\langle[u,v],[w,z]\rangle.
$$
Moreover $bb^*=-I/2$ since pairing the left side with two basis vectors sums products of structure constants over unordered pairs, giving $-\operatorname{tr}(A_iA_j)/2$. Thus the exterior trace divided by $d$ is $(-1/2)^j$ for every $j\ge1$. The binomial identity
$$
 T_k=2^k\left(\frac{d+1}2+\sum_{j=1}^k\binom kj(L_j-(-1/2)^j)\right)
$$
gives $T_1=d+2,\ T_2=2d+9,\ T_3=4d+33$ and **$T_4=8d+103+16L_4$**. No assumption on distinct Vogel parameters enters this argument.

### A formal polynomial certificate for the Vogel formulas

For a parameter triple use $t,s,p$ for its elementary symmetric functions and $P(X)=X^3-tX^2+sX-p$. Set $D=p-2ts-4t^3,\ d=D/p,\ E=2t^3-3ts-3p$. First take $tpD\ne0$ and three distinct roots. The supplied formal multiplicity at a root $x$, after eliminating the other two roots, is
$$
 Y_x=\frac{f(x)}{pxP'(x)},\qquad
 f(X)=-t(3X-2t)(X^2+tX+s+2t^2)(X^2-2tX+s+2t^2).
$$
For $J(g)=\sum_{P(x)=0}g(x)/P'(x)$, interpolation gives $J(1)=J(X)=0,\ J(X^2)=1$, and the cubic reduces every higher power. Explicitly $J(X^j)=tJ(X^{j-1})-sJ(X^{j-2})+pJ(X^{j-3})$ for $j\ge3$. The independent sparse polynomial check over $\mathbb Z[X,t,s,p]$ gives
$$
 \begin{aligned}
 2J((X^2-tX+s)f)&=D^2+pD-2p^2,\\
 (J(f),J(Xf),J(X^2f),J(X^3f))
 &=(-t(D+2p),\,t^2(3D-4p),\,t^3(D-8p),\,tED-t^4(D+16p)).
 \end{aligned}
$$
Since $x(x^2-tx+s)=p$, the first identity gives $\sum Y_x=d(d+1)/2-1$. The other four give $p\sum Y_x x^j$ for $j=1,\ldots,4$. Substituting eigenvalues $-x/(2t)$, adding one copy of $-1$ and the exterior contribution gives the preceding $L_1,L_2,L_3$ and
$$
 16L_4=E/t^3.
$$
This is a rational identity at a generic point, with no need for a Lie algebra at $(-2,7,11)$. The formal dimension there is $1275/11$. The verifier also reconstructs the weights from the first three symmetric moments at every distinct-parameter sample and checks the next two moments.

Combined moments have removable collisions wherever $tpD\ne0$. On the line $(-2,u,2u-4)$ the third weight vanishes generically. Solving the zeroth and first moment equations gives $d=2(3u-5)(5u-12)/u$ and $Y_u=90(u-2)^2(3u-5)(3u-8)/(u^2(u+2))$. At $D_4$, $u=4$, use the **combined** weight 105 at 4 and 300 at $-2$. Individual generic formulas at repeated parameters divide by zero. The stated sample has 48 labels plus the formal point. $A_3=D_3$ and $B_2=C_2$ reduce the label count to 46 simple Lie algebra isomorphism classes. Evaluation of the rational formulas alone does not establish that every formal multiplicity is a representation dimension.

### Independent derivation for the two classical families

Here is a direct derivation of the needed three eigenvalues. It avoids assuming the generic multiplicity formula for the Lie algebras being compared. Let $V$ have dimension $m$ and a nonsingular form $B$ of symmetry $\epsilon$, with $(m,\epsilon)=(2n+1,1)$ for $B_n$ and $(2n,-1)$ for $C_n$, $n\ge2$. Set $k=m-2\epsilon$. Identifying $u\otimes v$ with $u B(v,\cdot)$ realizes $\mathfrak g$ as the $-\epsilon$ flip space in $V^{\otimes2}$, of dimension $m(m-\epsilon)/2=n(2n+1)$. Taking traces with projector $(I-\epsilon P)/2$, where $P$ is the flip, gives the Killing form $k\operatorname{tr}_V(XY)$. Indeed the unprojected trace of $(X_1+X_2)(Y_1+Y_2)$ is $2m\operatorname{tr}(XY)$, and its trace with the flip is $4\operatorname{tr}(XY)$.

Write $E(v\otimes w)=B(v,w)\epsilon\sum(B^{-1})_{ij}e_i\otimes e_j$, so $E^2=mE$. The split Casimir on $V\otimes V$ equals $(P-E)/(2k)$. To see this, project the trace-dual tensor $\sum e_{ij}\otimes e_{ji}=P$ for matrix units on its first factor by $X\mapsto(X-B^{-1}X^tB)/2$, then divide by $k$. The transpose term gives $E$ by direct action. The individual Casimir on $V$ is $(m-\epsilon)/(2k)$ by invariance and trace.

On $W=S^2\mathfrak g\subset V^{\otimes4}$ the split operator is the sum of the four cross-pair operators $(P_{ij}-E_{ij})/(2k)$ between slots $12$ and $34$. Contract slots $2,3$ by $B$. The image lies in the $\epsilon$ flip space of the remaining slots because $(14)(23)$ fixes $W$. This equivariant contraction intertwines the total Casimir $2I+2\Omega$ with $(mI-E)/k$ there. The latter has eigenvalues 0 and $m/k$, with the zero space a line.

On the kernel of this contraction, all cross contractions vanish by pair symmetries. Put $\sigma=-\epsilon$ and let $\Pi$ project onto the fully symmetric space if $\sigma=1$, fully alternating if $\sigma=-1$. On $W$,
$$
 3\Pi=I+\sigma(P_{23}+P_{24}),\qquad
 \sum_{\rm cross}P_{ij}=2(P_{23}+P_{24}).
$$
The first equality groups the 24 permutations by the three pair partitions, using internal sign $\sigma$ and invariance under pair exchange. The second uses $P_{13}P_{24}=P_{14}P_{23}=I$ on $W$. Thus the kernel contributes only $-2\epsilon/k,\epsilon/k$ for $\Omega$, neither equal to $-1$. The invariant inverse Killing tensor guarantees the one copy of $-1$ from the quotient. The remaining possible eigenvalues, with multiplicities allowed to vanish, are $-x/(2k)$ for
$$
 x\in\{-2\epsilon,4\epsilon,m-4\epsilon\}.
$$
These triples sum to $k$. They are $(-2,4,2n-3)$ and twice $(1,-2,n+2)$. Scaling and permutation preserve the formulas. The three parameters in each triple are distinct for the integer ranks under consideration. Since their dimension formula gives $n(2n+1)$, the zeroth through second symmetric moments already fix all three multiplicities by a nonsingular Vandermonde system. The formal and actual fourth traces therefore agree.

Finally, cross multiplication in $\mathbb Z[n]$ gives
$$
 T_4(B_n)-T_4(C_n)=-\frac{3(n-2)(16n^4+52n^3+8n^2-61n-15)}{(2n-1)^3(n+1)^3}.
$$
Substitute $n=j+3$ in the quartic. Its ascending coefficients are $2574,3119,1340,244,16$, so the sign is strictly negative at every $n\ge3$. Rank two gives $1691/9$ on both sides. Rank three gives $34227/125<8793/32$, while all preceding degrees coincide. These statements use the normalized total Casimir on the symmetric square defined above.

### Independent check of the actual Lie traces at all 48 labels

The verifier separately computes the adjoint tensor square by Weyl characters for $A_2,\ldots,A_{12}$, $B_2,\ldots,B_{12}$, $C_2,\ldots,C_{12}$, $D_3,\ldots,D_{12}$ and the five exceptional types. Start with the simple roots of each Dynkin diagram and close under simple reflections. In simple-root coordinates the Gram matrix has diagonal given by squared lengths, equal to 2 on short roots and 4 or 6 on long roots for double or triple bonds, with single-length systems scaled to 2. Bond entries are minus half the longer squared length. The simple-reflection orbit of the simple roots is the full root system. Take the highest root $\theta$ and the adjoint weights $\mu$, each root once plus zero with multiplicity the rank.

For the Weyl alternant $\mathcal A$ and half sum of positive roots $\rho$, Weyl invariance of the weight multiset gives
$$
 \operatorname{ch}(\mathfrak g)\mathcal A(\theta+\rho)
 =\sum_\mu m_\mu\,\mathcal A(\theta+\rho+\mu).
$$
Move each argument to the dominant chamber, changing sign per reflection and deleting wall terms. Division by $\mathcal A(\rho)$ now gives the tensor character by the Weyl character formula. For each resulting highest weight $\lambda$ use the Weyl dimension product $\prod_{\alpha>0}(\lambda+\rho,\alpha)/(\rho,\alpha)$ and the normalized split eigenvalue
$$
\frac{(\lambda,\lambda+2\rho)}{2(\theta,\theta+2\rho)}-1.
$$
The latter follows from the highest-weight Casimir formula, normalizing the adjoint to one. All denominators in the dimension products divide exactly and all final multiplicities are nonnegative. This computes the first four $L_j$ without a Vogel multiplicity input and agrees with the formal formulas for every label, including the collision at $D_4$.

## Pillar 2. Quaternion classes, Hecke fields and the exact spectral tests

**Verdict.** The fields, class counts, involutions and embedding census survive independent reconstruction. The group of the quartic control in Study-A T07 is cyclic. The triple collision concerns one field component at each level. The displayed vertex determinant needs a convention for indexed darts and additional factors for a nonbacktracking determinant. The word “tower” describes successive degrees. Literal inclusions already fail from degree two to degree three by the tower law.

### 2.1 Reconstruction by prime-norm ideals and multiplier tests

The verifier generates all nine levels used in this report. It needs neither a list of Brandt entries nor a list of ideal classes. Write $i^2=-a,\ j^2=-p,\ k=ij=-ji$. Use the following lattices, specified by their bases.

| Levels | $a$ | Basis of $O$ |
|---|---:|---|
| 11, 23, 43, 47, 59 | 1 | $1,i,(1+j)/2,(i+k)/2$ |
| 37, 53, 61 | 2 | $1,i,(1+j+k)/2,(i+2j+k)/4$ |
| 41 | 3 | $1,(1+i)/2,(j+k)/2,(i+k)/3$ |

In $K+Kj$ for $K=\mathbb Q(i)$, the multiplication is $(z,w)(v,h)=(zv-pw\bar h,zh+w\bar v)$. The reduced norm in standard coordinates is $x^2+a y^2+p z^2+ap t^2$. Each of the 16 basis products has integral order coordinates by exact division. The polar Gram matrix of this norm has determinant $p^2$ in each displayed basis, also obtained by squaring the basis determinant $1/(4a)$ and multiplying by $16a^2p^2$. The reduced discriminant is $p$. Definiteness gives ramification at infinity. At $p$, the character of $-a$ is $-1$. A primitive local zero of the norm would force $x,y$ divisible by $p$ and then $z,t$ divisible by $p$, impossible. The order-discriminant theorem now proves both maximality and absence of any other finite ramification. We use the standard local discriminant theorem, Eichler mass and class-number formulas and Brandt correspondence as in [Voight, *Quaternion Algebras*, chapters 23-26, 30, 41-42](https://jvoight.github.io/quat-book-v1.0.5.pdf).

For a split prime $r$ the verifier enumerates every nonzero projective norm-zero vector in the **integral order basis** modulo $r$. It takes the reduced row space of its left multiples. In $M_2(\mathbb F_r)$ each singular nonzero element has rank one, and the generated left ideal consists of the matrices supported on its row line. There are exactly $r+1$ distinct planes. To check the split computation even at primes in the displayed denominators, left action on one plane gives four independent $2\times 2$ matrices whose 16 products agree with the integral table (with reversed matrix multiplication for right-acting row vectors). This is checked at $2,3,5,7,11$ for each of $47,53,59,61$. At $p$ the polar form has rank two. Its kernel is a two-sided ideal by trace cyclicity and conjugation, and its square is zero by multiplication of basis vectors modulo $p$. It is the radical since the quotient is the quadratic residue field generated by $i$, whose polar form is nondegenerate.

Lift each plane by taking its two echelon rows and $r$ times the two nonpivot coordinate vectors. This is the full preimage, an integral left ideal $I$ with index $r^2$ and norm $r$. Start with $O$ itself. Try the lifted planes at increasing small primes directly from $O$, retaining only new classes. In particular no rational right-order basis is used for modular splitting.

For candidate ideals $I,J$ of norms $a_I,b_J$, respectively, count
$$
c_{IJ}(m)=\#\{x\in O:\ \operatorname{nrd}x=ma_Ib_J,\quad Jx\subseteq b_J I\}.
$$
A multiplier $y$ with $Jy\subseteq I$ necessarily has $x=b_Jy\in I\subseteq O$ since $b_J\in J$. Right multiplication by $y$ has determinant $\operatorname{nrd}(y)^2$ by norm similarity. Thus $[I:Jy]=m^2$ exactly at this norm. In particular $c_{IJ}(1)>0$ iff the ideals are equivalent, and $u_I=c_{II}(1)$ counts all units of the right order (each has norm one). Two multipliers give the same image iff they differ by precomposition with a right-order unit of $J$, acting freely. Therefore
$$
B_p(m)_{IJ}=c_{IJ}(m)/u_J .
$$
This convention acts on functions by rows with source $I$. The code tests containment on every basis vector of $J$ via the adjugate of the basis of $I$. It meets the two binary norm expressions after clearing a common denominator, includes every integral vector of the shell by integer square-root limits, and restores both signs after choosing a lexicographic half. It uses neither lattice reduction nor a bounded trial box. The resulting $B_p(1)=I$ checks equivalence in both directions. Exact divisions, nonnegative rows of sum $\ell+1$ at split primes and 1 at the ramified prime, $B_{ij}u_j=B_{ji}u_i$, and every pairwise commutator, including the ramified matrix, are tested. For all coprime-to-$p$ Hecke operators, commutation also follows from the usual local subideal correspondence. Chains with relatively prime norm ratios exchange by primary decomposition of the finite quotient, and operators at one split prime are polynomials in its degree-one operator by the Hecke recurrence.

For $p>3$ the stopping and completeness checks are
$$
h=\frac{p-1}{12}+\frac{1-(-3/p)}3+\frac{1-(-4/p)}4,\qquad
\sum_I1/u_I=(p-1)/24 .
$$
Here $(\cdot/p)$ is the **signed** Legendre symbol. The raw modular power $p-1$ must be read as $-1$. For instance at 47 both signs are negative. Since each omitted class adds strictly positive mass, saturation alone suffices for completeness. The table uses the deterministic order of the new enumeration, with indices starting at 0.

| $p$ | $h$ | Ideal norms | $u$ | Mass | Nontrivial cycles of $B_p(p)$ |
|---:|---:|---|---|---|---|
| 11 | 2 | 1,2 | 4,6 | $5/12$ | none |
| 23 | 3 | 1,2,3 | 4,2,6 | $11/12$ | none |
| 37 | 3 | 1,2,2 | 2,2,2 | $3/2$ | (1 2) |
| 41 | 4 | 1,2,3,5 | 6,2,2,2 | $5/3$ | none |
| 43 | 4 | 1,2,3,3 | 4,2,2,2 | $7/4$ | (2 3) |
| 47 | 5 | 1,2,3,3,7 | 4,2,2,2,6 | $23/12$ | none |
| 53 | 5 | 1,2,2,3,3 | 2,2,2,2,6 | $13/6$ | (1 2) |
| 59 | 6 | 1,2,3,3,5,7 | 4,2,2,2,6,2 | $29/12$ | none |
| 61 | 5 | 1,2,2,3,5 | 2,2,2,2,2 | $5/2$ | (1 2) |

The weights on functions are proportional to $1/u_I$, e.g. $12/u_I$ at 47 and 59. Already at $\ell=2$ in both, the entries $(0,1),(1,0)$ are 2 and 1. At 61 the weights can all be 1, and $v=e_1-e_2$ gives $\Pi_-=vv^t/2$ and $B_{61}(61)=I-2\Pi_-$. With the classical weight-two convention $W_p=-U_p$ on the new cuspidal space, $B_p(p)$ realizes $U_p$. See [Kazalicki and Kohen, Hecke pairing and the identity preceding Proposition 15](https://link.springer.com/article/10.1186/s40687-017-0099-8). All forms here are new, since level one has no weight-two cusp forms. Pullback identifies quotient differentials with the invariant space. Thus $g(X_0^+(47))=g(X_0^+(59))=0$ and $g(X_0^+(61))=1$.

**Denominator control.** For the norm-three ideal labeled 3 in the enumeration, the right order contains the following elements given by order coordinates divided by three. At 53 the numerator is $(1,2,4,2)$, at 61 it is $(1,1,1,1)$. The same containment test checks both. They have a genuine 3-denominator in the ambient basis. There is no reduction of $1/3$ in $\mathbb F_3$. Fermat exponentiation on a zero denominator silently gives zero at 3, and even gives 1 at 2 with exponent zero. The first possible denominator obstruction already occurs at 2 for $(1+j)/2$. Reducing integral structure constants avoids it. For 61 the first 3-neighborhood including the seed consists of classes 0 and 3 with mass 1 and restricted row sums $4,2$. The correct next step reaches classes 1 and 2, and the following one reaches 4. So a fixed-3 stall is an implementation failure. The intrinsic graph is connected. The proposed class count six is excluded by both character corrections vanishing.

### 2.2 The field factors

For an integer matrix $A$, expand the Schur complement of its last diagonal entry in $XI-A$. If the preceding block is $B$, new column and row $c,r$ and last diagonal entry $a$, multiply $\chi_B$ by $X-a-\sum_{j\ge0} rB^jc/X^{j+1}$ and retain nonnegative powers. This proves the division-free characteristic polynomial algorithm, including for a singular block. Remove $X-(\ell+1)$ and, at 53 and 61, remove the single eigenvalue on the swapped-pair difference. The resulting factors below are **outputs**. Each tuple gives the coefficients from constant term upwards, omitting the monic leading 1. Entries follow the order $\ell=2,3,5$, then 7 and 11 when present.

| $p$ | Coefficients | Index of each power lattice in the maximal order | $D_K$ |
|---:|---|---|---:|
| 11 | (2), (1), (−1) | 1,1,1 | 1 |
| 23 | (−1,1), (−5,0), (−4,2) | 1,2,2 | 5 |
| 41 | (−1,−5,1), (2,−4,0), (−4,−4,2) | 2,1,2 | 148 |
| 47 | (−1,5,−5,−1), (1,4,−7,0), (48,−16,−16,2), (−43,44,−7,−4) | 1,4,64,4 | 1957 |
| 53 | (−1,−3,1), (1,−1,−3), (−4,−4,2) | 1,1,2 | 148 |
| 59 | (−8,16,2,−9,0), (−1,13,−11,−8,2), (1,19,23,−14,−2), (−71,13,43,−16,−2) | 8,8,92,4 | 138136 |
| 61 | (1,−3,−1), (4,−4,−2), (−13,−9,1), (−1,−1,3), (−67,53,−13) | 1,2,2,1,1 | 148 |

The removed values are $(-1,-3,0)$ at 53 and $(-1,-2,-3,1,-5)$ at 61. For the latter the verifier counts points including infinity on the curve $y^2+xy=x^3-2x+1$ over the five fields and gets $4,6,9,7,17$. Its invariants are $\Delta=-61,c_4=97$, so it has good reduction elsewhere and multiplicative reduction at 61, hence conductor 61. This is [Cremona 61a1](https://www.lmfdb.org/EllipticCurve/Q/61a1/). By modularity it contributes a rational eigenline. The irreducible cubic complement proves uniqueness of that line, so this identifies the elliptic factor without trying to infer modularity from five point counts. Under the usual modular Jacobian decomposition this is an isogeny decomposition over $\mathbb Q$ into a one-dimensional and a three-dimensional factor.

**Galois certificates.** For a monic factor $f$ of degree $d$, use
$\operatorname{disc} f=(-1)^{d(d-1)/2}\det(m_{f'})$
in $\mathbb Q[X]/f$, by the product over all roots. Only primes $r$ not dividing this discriminant are used for Frobenius. In $\mathbb F_r[X]/f$, if $F$ is Frobenius, the kernel dimension of multiplication by $F^j X-X$ is $\sum_{m\mid j}m c_m$ for $c_m$ distinct factors of degree $m$, by the field product decomposition. Subtract the earlier contributions successively. Independently $\dim\ker(F^j-I)=\sum_m\gcd(m,j)c_m$. Both calculations use exact modular ranks. By the Frobenius factorization theorem these are cycle lengths in the Galois group.

* All three quadratic factors are irreducible modulo 3. All listed cubics have pattern $(3)$ modulo 3 and $(1,2)$ modulo 5, giving $S_3$.
* All four quartics have $(4)$ modulo 5 and $(1,3)$ modulo 3. Thus their subgroup of $S_4$ has order divisible by 12. Order 12 would give the index-two subgroup $A_4$, which excludes a four-cycle. The resolvent on the three pairings has a three-cycle, also checked by reduction. For $X^4+aX^3+bX^2+cX+d$ the resolvent with roots $r_1r_2+r_3r_4$ and its two mates is $Z^3-bZ^2+(ac-4d)Z+4bd-a^2d-c^2$ by expansion.
* All four quintics give $(5)$ modulo 3, $(1,4)$ modulo 7 and $(2,3)$ modulo 13. Cubing the last permutation produces a transposition. Conjugating it by a five-cycle supplies edges of a connected graph on five points, since every nonzero step generates $\mathbb Z/5$. Edge transpositions along paths generate all transpositions. The group is $S_5$ of order 120. Its $A_5$ is nonabelian simple, as is seen from the conjugacy class sizes $1,15,20,12,12$ (no proper union containing identity and at least one other class has size dividing 60). Thus the splitting field group is unsolvable.

Irreducibility at one good prime proves irreducibility over $\mathbb Q$. To identify a **common** field at a level, use the invariant rational complement to the constants and, where present, the swapped-pair line under the weighted form. A degree-$d$ irreducible operator there gives a field of degree $d$ acting on a space of dimension one over that field. Its rational centralizer is exactly the field, by linearity over it. All Hecke operators commute there, and each listed one has full degree, so all generate this same field. Equality of discriminants alone would not prove that. The first occurrences of degrees four and five at prime level also follow here. The class formula gives $h-1\le3$ for earlier primes below 47 (levels 2 and 3 have genus zero), and $h-1\le4$ below 59.

**Group controls.** The Study-A T07 polynomial $X^4-5X^2+5$ is irreducible modulo 3 and its pairing resolvent is $(Z+5)(Z^2-20)$. Yet for a root $a$, $b=a^3-3a$ is another root and $b^3-3b=-a$. This gives an automorphism of order four of the quartic field containing all four roots $\pm a,\pm b$. Its group is **$C_4$**, contradicting the label $D_4$. Quartic degree is minimal for this distinction. A genuine dihedral control is $X^4-5X^2+2$, with the same resolvent root $-5$. It has a four-cycle modulo 3 and a transposition modulo 13. Fixing a pairing bounds the group by the eight-element dihedral stabilizer. Its cyclic four-subgroup cannot contain a transposition, so it has order eight. The cyclic quintic control $(1,3,-3,-4,1,1)$ in ascending order comes from dividing $1+\zeta+\cdots+\zeta^{10}$ by $\zeta^5$ and writing $X=\zeta+\zeta^{-1}$ for a primitive eleventh root. Its group is $(\mathbb Z/11)^\times/\{\pm1\}$, its discriminant $11^4$ and its good patterns through 47 are precisely the identity and five-cycle.

### 2.3 Maximal orders and the actual integral maps

Changing an integral basis by a matrix multiplies its trace determinant by the square of the determinant of that matrix. At 47 the $\ell=2$ factor has square-free discriminant $1957=19\cdot103$, immediately maximal. The indicated index-one quadratic generator is maximal for the same reason. At 41, 53 and 61 choose respectively the generators for $\ell=3,2,2$. Their power discriminants are $148=4\cdot37$. In each case none of the seven nonzero half-sums of the three basis vectors has integral characteristic polynomial for multiplication. An index-two enlargement would have discriminant 37, and the explicit integrality test rules it out.

At 59 put $a=a_7$ in the quintic field and replace $a^4$ in the power basis by
$$
b=(a^4-a^3-a^2+2a-1)/4.
$$
The characteristic polynomial of multiplication by $b$ is
$X^5-94X^4+1238X^3-5172X^2+6176X+1552$.
Hence this lattice consists of algebraic integers and contains the power lattice with index four. Its trace determinant is $2210176/16=138136=2^3\cdot31\cdot557$. The intermediate vector $2b$ gives the two successive index-two enlargements at the lattice level. The test for a candidate $z$ is integrality of every coefficient of the characteristic polynomial of multiplication by $z$ in the rational field. This is necessary by conjugacy and sufficient by Cayley-Hamilton. All 31 nonzero half-sums in the **new** basis fail. If the additive quotient of the maximal order by this lattice had even order, a class of order two would give such a half-sum after subtracting an integral lattice vector. An odd prime in the index would force its square to divide the discriminant. This proves maximality without assuming the enlarged lattice closed under multiplication in advance. All the power indices in the table are checked as exact squares against these field discriminants.

**Divisibility trap.** The Study-B test for a positive nonsquare discriminant divisible by 148 alone passes $X^3+8X^2-3X-8$. Its discriminant is $18796=148\cdot127$, and it has no integer root. The verifier exhausts all monic integer cubics with maximum absolute nonleading coefficient at most 7 and shows this false positive has minimal such height 8. Even a genuine square quotient by itself would still require a field identification.

Use $x=a_{53,2},\ y=a_{41,3},\ z=a_{61,2}$. Their minimal polynomials are respectively $f=X^3+X^2-3X-1,\ g=X^3-4X+2,\ h=X^3-X^2-3X+1$. The maps in the three maximal orders are
$$
y=x^2+x-2,\qquad x=y^2+y-3=(y-1)^{-1},\qquad z=-x.
$$
Indeed $g(X^2+X-2)=f(X)(X^3+2X^2-2X-2)$ and $(y-1)(y^2+y-3)=1$ modulo $g$. The two compositions reduce to the respective indeterminates, and $h(X)=-f(-X)$. Thus $y=z^2-z-2$ and $z=3-y-y^2$. All six substitutions and inverse compositions are tested over $\mathbb Z$. At 41 the $\ell=2$ generator is instead $y^2-3$ on the cusp component, checked by matrix multiplication after removing the constant projector. Its discriminant is 592, so it generates an index-two suborder. Shifting the constant of the forward map by one leaves remainder $6+3X$ modulo $f$. The three quaternion algebras themselves are distinguished by their ramified primes, and even the full cuspidal dimensions at 41 and 53 differ.

### 2.4 Rank at 61, separately from the Hecke calculation

Five point counts alone would not certify Mordell-Weil rank. Here is a short descent. With $X=4x,\ Y=8y+4x$ the equation is
$Y^2=F(X)=X^3+X^2-32X+64$.
In $K=\mathbb Q(\theta)$ with $\theta^3+2\theta^2-3\theta+2=0$, the element $\alpha=3-\theta^2$ has characteristic polynomial $F$. The defining cubic has no rational root and discriminant $-244$, already maximal since $-61$ is 3 modulo 4. Thus $K$ has signature $(1,1)$. Its Minkowski ideal bound $(4/\pi)(6/27)\sqrt{244}$ is below 5. Modulo 2 the factors are $T(T+1)^2$, and the two primes are principal by the norms $-2,-2$ of $\theta,\theta-1$. Modulo 3 there is one linear factor, at $-1$, and its prime is principal since $\theta+1$ has norm $-6$ and both primes above 2 are principal. There is no degree-two prime above 2. This exhausts the necessary norms and proves class number one.

The map $P\mapsto X(P)-\alpha$ modulo squares sends infinity to 1 and embeds $E(\mathbb Q)/2E(\mathbb Q)$ into $K^\times/K^{\times2}$. Indeed evaluation of the difference of the cubic and a squared chord or tangent at $\alpha$ gives a square for the product of the three images. A vertical line pairs two identical images. Conversely, if $X-\alpha$ is a square, choose the three conjugate square roots $r_i$ with product $-Y$, and let $s_1,s_2$ be their first two elementary symmetric functions. These are rational. Then
$$
 F(X+t)-(-Y-s_1t)^2=t(t-s_2)^2 .
$$
The tangent gives a rational half. There is no rational two-torsion since $\alpha$ has degree three.

All finite valuations of the image are even. A negative valuation of rational $X$ has even order by the equation and dominates the integral $\alpha$. Otherwise any contributing prime above a rational prime $r$ has residue $\alpha\equiv X$. Except at 2 and 61, the discriminant $-61\cdot256$ of $F$ ensures at most one such prime and it has residue degree one. At 2 the two primes give distinct residues of $3-\theta^2$, and at 61 the factorization $(X-16)(X-22)^2$ again separates the two degree-one primes, since the power index is 8. The rational norm is $Y^2$, proving evenness also in these cases. Class number one therefore reduces the image to units modulo squares with positive norm. Dirichlet's unit theorem gives unit rank one, with torsion $\{\pm1\}$, and $-1$ has negative norm. This bounds the image by two elements. By Mordell-Weil the rank is at most one. The good reduction counts $6,9,7$ at $3,5,7$ exclude each prime of rational torsion by injecting its prime-to-residue-characteristic part. The point $(x,y)=(1,0)$ is therefore of infinite order. The rank is exactly one.

### 2.5 Exact spectral and indexed-dart certificates

For each remaining monic factor $f$ of degree $d$, form the matrix of multiplication by $X^2$ in $\mathbb Q[X]/f$ and its characteristic polynomial $R$. Its roots are the squares including multiplicity. Count the roots of $f$ in $(-100,100)$ and of $R$ in $(0,4\ell)$ using rational negative-remainder Sturm chains, with nonroot endpoints checked. All eigenvalues have modulus at most the row sum by the maximum coordinate inequality. The counts are $d,d$ throughout the table except $(23,3)$, where $X^2-5$ has two roots and $R=(X-5)^2$ has one distinct root. Sturm for repeated factors counts distinct roots, since division of the chain by its final gcd does not affect endpoint sign variations and at a root of multiplicity $m$ the reduced derivative term has $m$ times the slope of the first term. Pillar 3 also checks a square-free calculation in the original variable at radical endpoints.

Thus 47 gives 16/16 and 59 gives 20/20 strict inequalities, counting the four primes. At 61 there are 15/15 on the cubic component and 5/5 on the linear one. At 53 one removed scalar is zero and satisfies the strict bound. Requiring all squares to be positive there would falsely reject it. For the quartic and quintic, take uniform moments $\mu_j$ of $X^2/\ell$ via traces of powers of the multiplication matrix. The Hankel matrices of $\mu_j$ and $4\mu_{j+1}-\mu_{j+2}$ have positive determinants through size $d$ and determinant zero at $d+1$. Positive rescaling of the variable and all weights preserves the signs. The four-prime uniform mixture has positive weighted determinants through size six in both cases. This follows computationally by exact determinants and structurally from the positive weights at distinct interior points. Different primes in each of these two lists have different monic normalized square polynomials (each is irreducible since its $d$ conjugate roots are distinct). Indeed the unscaled sum of squares is the square of the penultimate coefficient minus twice the preceding one, and division by $\ell$ distinguishes each within its list. The traces are $(11/2,14/3,36/5,30/7)$ and $(9,20/3,32/5,36/7)$.

At $\ell=2$ the fake factors $X^4-X^3-7X^2+X+5$ and $X^5-3X^4-5X^3+15X^2+4X-11$ have all roots real, just 3/4 and 4/5 in band, respectively. The weighted zeroth entries are $17/16,37/20$ but the size-two determinants are $-321/32,-831/200$. Checking only a scalar is inadequate.

**Dart model.** Let $B=B_p(\ell)$ have size $h$. For $i<j$ of positive support take $g=\gcd(B_{ij},B_{ji})$ pairs of reverse darts, with indices $B_{ij}/g,B_{ji}/g$ in the respective directions. For each diagonal entry take $\lfloor B_{ii}/2\rfloor$ pairs of loop darts and one self-reverse dart if odd, all of index one. There are $m$ paired edges and $s$ self-reverse darts in total. These choices explicitly fix a realization, since $B$ alone does not specify a reversal. For dart $e$ write $o(e),t(e),\bar e,w_e$ for origin, terminus, reverse and index. The nonbacktracking matrix has entries
$$
T_{ef}=[t(e)=o(f)]w_f-[f=\bar e].
$$
This removes one reverse continuation. Define $P_{ei}=[t(e)=i]$, $Q_{ie}=w_e[o(e)=i]$ and the reversal matrix $J$. Then $T=PQ-J,\ QP=B,\ QJP=(\ell+1)I$. Factoring $I+uJ$ and interchanging the two rectangular factors in the remaining determinant gives
$$
\det(I-uT)=(1-u^2)^{m-h}(1+u)^s\det(I-uB+\ell u^2I),
$$
since $(I+uJ)^{-1}=(I-uJ)/(1-u^2)$. Clear denominators if necessary. This is the indexed nonbacktracking zeta convention. It fixes the scope of the RH statement. An ordinary undirected adjacency would have symmetric entries and even diagonal under double-counted loops. Already at $(47,2)$ the pair 2 versus 1 and an odd loop entry violate both requirements. A single self-reverse dart already has determinant factor $1+u$ in $I+uJ$.

The verifier constructs $T$ and compares the **whole** determinant from its characteristic polynomial against the formula. The following $(m,s)$ are in order $\ell=2,3,5$.

| Level | at 2 | at 3 | at 5 |
|---:|---|---|---|
| 41 | (5,0) | (6,2) | (10,0) |
| 47 | (5,2) | (7,2) | (12,0) |
| 53 | (6,1) | (8,2) | (12,2) |
| 59 | (7,1) | (9,2) | (14,2) |
| 61 | (7,1) | (10,0) | (15,0) |

Each degree-$d$ factor gives $Q_f(u)=u^d f(u^{-1}+\ell u)$. The constant line supplies $(1-u)(1-\ell u)$ and each extra scalar $a$ supplies $1-au+\ell u^2$. For a nontrivial root $\lambda$ the latter quadratic with $a=\lambda$ has negative discriminant and product of roots $1/\ell$. Thus all nontrivial zeros of the reciprocal zeta lie on $|u|=1/\sqrt\ell$. The quartic and quintic factors have degrees eight and ten. The precise symmetry for coefficients is $c_{d+j}=\ell^j c_{d-j}$, ordinary palindromy only after rescaling. Plain palindromy fails already for $1-au+2u^2$. With the wrong sign on $\ell u^2$, at $\ell=2,u=1$ the vertex determinant is $\chi_B(-1)\ne0$ in both tests, losing the required zero.

### 2.6 Gross vectors at 47

Use the right orders of our left ideals, equivalently the left orders after conjugating to right ideals. A discriminant here means a negative quadratic order discriminant, $D\equiv0,1\pmod4$. Put $t=D\bmod2$ in $\{0,1\}$. Instead of constructing a reduced ternary lattice, count $y$ in the endomorphism order with
$$
\operatorname{trd}(y)=t,\qquad \operatorname{nrd}(y)=(t-D)/4 .
$$
This is the multiplier test at $I=J$ with the additional trace condition. The map $y\mapsto2y-t$ is bijective to the Gross vectors of norm $-D$ in $(2O_I+\mathbb Z)\cap B^0$. Indeed the scalar parity is forced by the norm modulo four, and the required trace fixes the integral scalar shift. Equivalently, mapping $(t+\sqrt D)/2$ to $y$ is an embedding. An embedding is optimal exactly when this vector is primitive. Dividing a vector by an integral content $k$ in the Gross lattice gives an overorder of discriminant $D/k^2$ by the same correspondence. Conversely an extension to that overorder makes the vector divisible by $k$. Thus subtract the primitive counts for all such $k>1$. Fundamental discriminants require no subtraction.

If $r_i$ is the resulting count, take $e_i=2r_i/u_i$ and $w_D$ the **full** unit count, 6 at $-3$, 4 at $-4$, 2 otherwise. Each conjugacy orbit has size $u_i/w_D$ by optimality and the quadratic centralizer. Consequently the divisor is scaled by $2/w_D$ per orbit. Independently enumerate primitive reduced positive forms $(a,b,c)$ of discriminant $D$ with $|b|\le a\le c$, $b\ge0$ on either equality. The bound $3a^2\le-D$ is exhaustive. By reduction of binary quadratic forms these give $h(D)$. The verifier compares the two computations at **all 49** order discriminants in the interval and obtains
$$
\sum_i e_i=\frac{2h(D)}{w_D}\big(1-(D/47)\big).
$$
This is a finite verification of the embedding count underlying the Gross-Waldspurger calculation. No evaluation of an analytic $L$-function is assumed. The first split control $D=-11$ gives zero despite $h=1$. At $D=-47$ the character is zero. The first nonfundamental inert case, $D=-12$, gives raw sum $8/3$ instead of 2 due to the $-3$ contribution. This is the smallest absolute order discriminant with this imprimitive defect.

On row divisors the pairing used here has weights $u_i$, twice the pairing with half-unit weights. It is dual to the function convention. The constant functional corresponds to $b=(1/u_i)_i$, so the projected squared norm is
$$
H_D=\sum_i u_i e_i^2-\frac{(\sum_i e_i)^2}{23/12}.
$$
The table shows the fundamental inert results in the class order of §2.1.

| $D$ | $h$ | $e$ | $23H_D$ |
|---:|---:|---|---:|
| −3 | 1 | 0,0,0,0,2/3 | 56 |
| −4 | 1 | 1,0,0,0,0 | 80 |
| −7 | 1 | 0,0,0,2,0 | 136 |
| −8 | 1 | 0,0,2,0,0 | 136 |
| −24 | 2 | 0,2,2,0,0 | 176 |
| −51 | 2 | 2,0,0,2,0 | 360 |
| −55 | 4 | 0,0,4,4,0 | 704 |
| −56 | 4 | 2,2,0,4,0 | 520 |
| −59 | 3 | 0,4,0,2,0 | 488 |
| −68 | 4 | 0,2,0,4,2 | 704 |
| −71 | 7 | 0,4,4,4,2 | 408 |
| −79 | 5 | 0,4,4,0,2 | 824 |
| −83 | 3 | 2,0,4,0,0 | 672 |
| −84 | 4 | 0,2,2,2,2 | 336 |
| −95 | 8 | 4,4,4,4,0 | Study-A |

The other 12 inert orders, in increasing absolute discriminant $12,16,27,28,32,36,48,63,64,72,75,96$, give $23H_D$ equal respectively to $136,136,136,136,176,176,360,888,544,360,544,520$ after primitive restriction. In all 27 cases the projected row $v$ is nonzero. Its orbit $v,vB,vB^2,vB^3$ for $B=B_{47}(2)$ spans the cuspidal space, since the rational module has irreducible quartic minimal polynomial. The verifier also checks the determinant of these four rows with $b$ appended. Diagonalizability then implies a nonzero projection on every one of the four eigenlines.

## Pillar 3. Hankel inertia, the two lifts and their codes

**Verdict.** Both finite code comparisons survive for the specified incidence order. The inertia test needs an adequate matrix size, positive masses and precise endpoint conventions. The degree-six positive bound uses a different local distance from the one in the calculation. The quantum rate increases by a factor of $49/9$ while **both** logical distances decrease from $7$ to $4$.

### 3.1 The corrected inertia theorem

Fix $q>0$, $s=4q$. Take a finite multiset of real eigenvalues after deleting the intended trivial part (for a connected regular bipartite graph remove both extremal signs). Give each distinct value a positive mass, e.g. its multiplicity. Write $\nu$ for that measure and $\mu$ for its pushforward by squaring, so equal squares have their masses added. For either measure $\rho$ define

$$
H_m(f\rho)_{ij}=\sum_{t\in\mathrm{supp}(\rho)}
 w_t f(t)t^{i+j},\qquad 0\le i,j<m.
$$

Let $a$ be the number of **distinct** support points with $f(t)\ne0$. For $m\ge a$, the inertia in positive, negative, zero order equals
$(\#\{f>0\},\#\{f<0\},m-a)$ on that support. Indeed, delete the zero terms. The evaluation matrix $V_{ti}=t^i$ has full row rank by its first $a$ columns, including the empty case. A change of basis in the domain makes $V$ equal to $[I_a\ 0]$. Thus $H=V^T\operatorname{diag}(w_tf(t))V$ is congruent to that diagonal with $m-a$ zero slots. Congruence preserves maximal positive and negative subspace dimensions by transport in both directions, and preserves rank. This also proves necessity of $m\ge a$ for these full counts.

| Matrix | Positive count | Negative count | Omitted atoms |
|---|---|---|---|
| $H_m(x(s-x)\mu)$ | distinct squares in $(0,s)$ | distinct squares $>s$ | $0,s$ |
| $H_m((s-\lambda^2)\nu)$ | distinct $\lambda$ with $\lambda^2<s$ | distinct $\lambda$ with $\lambda^2>s$ | $\pm\sqrt{s}$ |

For each form, $n_-=0$ characterizes the **closed** Ramanujan bound under these hypotheses. For strictness, also exclude $s$ as a root of the squared polynomial. At size $m=\deg P$, requiring positive definiteness of the squared form would wrongly reject spectra containing zero. For the linear form, a zero eigenvalue contributes one positive direction regardless of its positive multiplicity. A multiplicity of zero means absence from support. Nullity alone cannot diagnose a boundary root.

* With $q=2$ and $m=\deg P$, $P=t^3$ gives squared and linear inertias $(0,0,3)$ and $(1,0,2)$. For $(t^2-8)^2$ both are $(0,0,4)$. For $t^2(t^2-8)(t-3)^2(t+3)$ they are $(0,1,6)$ and $(1,2,4)$ despite three violating occurrences. A count **with** multiplicity requires, for example, weighting the distinct-root counts of each square-free multiplicity layer. Passing to unsquared moments separates opposite signs, while identical occurrences still coincide.
* The size-one polynomials $t$ at $q=2$ and $t-4$ at $q=4$ are already minimal zero and boundary controls. At $q=2$ the two points $2,3$ give $1\times1$ entries $7$ and $3$ respectively for the squared and linear forms. Both miss the violation at $3$. At size two each has inertia $(1,1,0)$. Zero weight on a violation hides it, and a negative weight reverses its sign. For nonreal roots the real diagonal argument fails, e.g. $P=t^2+1$ has linear form $\mathrm{diag}(18,-18)$ at $q=2$ despite having no real roots.
* The product $\prod_i(s-\lambda_i^2)$ vanishes on a boundary and otherwise detects only the parity of the number of offending occurrences. Arbitrary positive weights suffice for the real inertia theorem. Exact rational computation additionally requires rational entries. A polynomial Sturm comparison requires the matching algebraic support.

**Rational reduction.** After a simultaneous row and column permutation partition the form into $\left(\begin{smallmatrix}D&C\\ C^T&A\end{smallmatrix}\right)$. Subtract $D^{-1}C$ times the pivot basis from the remaining basis vectors. This splits off $D$ and leaves $A-C^TD^{-1}C$. Use any nonzero diagonal pivot first. If the diagonal vanishes but some $c\ne0$ is off diagonal, its two indices give $D=\left(\begin{smallmatrix}0&c\\c&0\end{smallmatrix}\right)$ with inverse $D/c^2$. Sum and difference give diagonal entries $2c,-2c$. A zero remainder contributes only nullity. This terminates over $\mathbb Q$ and covers a pivot with nonzero coupling to the remaining block. The tests include the exchange matrix and the zero-diagonal three-by-three matrix with upper entries $-2,3,1$, giving $(1,1,0)$ and $(2,1,0)$.

**Independent polynomial check.** For monic $P$ of degree $n$, form $R(t^2)=(-1)^n P(t)P(-t)$. For either monic polynomial $U$, $D(z)=z^nU(1/z)$ gives the power sums including multiplicity as the coefficients of $n-zD'(z)/D(z)$ by factoring $D$. The verifier takes $m=n$. On a separate path it replaces each polynomial by $U/\gcd(U,U')$ and uses the negative-remainder chain starting with this square-free part and its derivative. At a zero of an intermediate term the neighbors have opposite signs. At a zero of the first term the variation drops by one because the next term is its derivative. The last term is constant. Thus variations at $l^+$ and $r^-$ count roots in $(l,r)$ by subtraction, with separate jumps for the endpoints. The total is checked against the square-free degree. Signs at infinity use leading terms. At $\pm\sqrt s$ the sign of $a+b\sqrt s$ follows from the signs of $a,b$ and, when they oppose, $a^2-sb^2$. The first nonzero derivative gives one-sided signs at a zero. This uses rational operations throughout for rational $s$.

The source `sturm_count_open` (Study-B, lines 285-297) drops zeros at the evaluation point. Already for $P=t-1$ on $(0,1)$ it returns one instead of zero. At repeated endpoints the whole chain can vanish. Its C02 upper cutoff $1000$ would also miss $32^2$ at $q=2$. These defects do not alter those specific C02 examples.

### 3.2 Adversarial spectra and actual cuspidal factors

For the clique deletion with $1\le r\le q$, start with two $K_{q+2}$, mark $r+1$ vertices in each and replace their internal clique edges by all cross-edges between marked vertices except the matching. Among vectors constant on the marked and unmarked parts and antisymmetric across halves, the quotient is
$\left(\begin{smallmatrix}-r&q+1-r\\r+1&q-r\end{smallmatrix}\right)$.
Its characteristic polynomial is $P=t^2-(q-2r)t-((2r+1)q-2r^2+1)$. The symmetric subspace across halves gives $K_{q+2}$, with eigenvalues $q+1,-1$ of multiplicities $1,q+1$. In the antisymmetric subspace, zero-sum marked and zero-sum unmarked vectors add $r$ copies of $1$ and $q-r$ of $-1$. The verifier checks the full characteristic polynomial of each reconstructed graph. The following size-two tests concern **only** the exceptional quadratic.

| $(q,r)$ | $P$ | $I=R(4q)/q^2$ | squared inertia | linear inertia |
|---|---|---|---|---|
| $(4,2)$ | $t^2-13$ | $9/16$ | $(1,0,1)$ | $(2,0,0)$ |
| $(6,3)$ | $t^2-25$ | $1/36$ | $(0,1,1)$ | $(0,2,0)$ |
| $(8,4)$ | $t^2-41$ | $81/64$ | $(0,1,1)$ | $(0,2,0)$ |
| $(9,4)$ | $t^2-t-50$ | $160/81$ | $(0,2,0)$ | $(0,2,0)$ |
| $(11,5)$ | $t^2-t-72$ | $740/121$ | $(0,2,0)$ | $(0,2,0)$ |

At $q=5$ the lists $(1,3,5,6,7)$ and $(2,5,6,7,8)$ give $(2,3,0)$ and $(1,4,0)$ in both forms, with product signs $-,+$. At $q=7$ the list $(1,2,3,5)$ gives $(4,0,0)$. These are synthetic lists, some exceeding even the regular degree. At $q=2$ the perturbed $t^3-t^2-8t+1$ gives $(2,1,0)$ in both tests.

After division by $t-(\ell+1)$, the reconstructed $B_p(\ell)$ have linear inertia $(d,0,0)$ throughout, for $d=2,3,4$ at $p=37,43,61$ respectively and $\ell=2,3,5$ plus $7,11$ at $61$. The squared tests agree except for one lost positive direction each at $(37,2),(37,5)$ from $t(t+2)$ and $(43,2),(43,3)$ from $(t+2)(t^2-2)$. These are real examples of the two distinct causes of rank loss.

### 3.3 The lifts and spectral certificates

Use the reconstructed $B_5=B_{61}(5)$ and $B_7=B_{61}(7)$ in joint class order with diagonal pairs
$(0,0),(0,1),(0,2),(2,1),(0,2)$.
The two compatible permutations give identical matrices. In the enumeration of §2.1 one such order is $(0,3,1,4,2)$. This pins down incidence order separately from the quaternion enumeration.

Number the fiber vertices $3i+t$ for $t\in\mathbb Z/3$, using residues $0,1,2$. For $i<j$ put the block $[(u-t)\bmod 3 < (B_5)_{ij}]$ from $i$ to $j$ and its transpose in reverse. Diagonal $2$ gives a triangle (a loop lifted by shift one), and $0$ gives an empty block. This yields $G_{15,5}$. For $G_{30,7}$ first take the bipartite multigraph with biadjacency $B_7$, then apply the same shift rule from **every** left class to every right class, with right vertex offset $15$. This is a three-sheeted cover of the ten-vertex bipartite base. Odd diagonal entries of $B_7$ preclude reading it directly as ordinary undirected adjacency with every loop counted twice. Multiplicities are at most three and each shift defines a matching, so both constructions are simple and preserve the prescribed local counts. We check the counts, symmetry, zero diagonals and degrees $6,8$.

The computed factorizations, with $M$ the lifted biadjacency, are

$$
\begin{aligned}
\chi_{15}(t)&=(t-6)(t+3)t^4(t^3+t^2-9t-13)(t^3+t^2-6t-7)^2,\\
\chi_{MM^T}(u)&=(u-64)(u-1)^5(u^3-11u^2+7u-1)(u^3-20u^2+64u-19)^2.
\end{aligned}
$$

Sturm counts three roots of the first pair of cubics respectively in $(-7/2,7/2)$ and $(-3,3)$, and three of each second-line cubic in $(0,28)$. The bipartite adjacency has eigenvalues given by both signs of the singular values of $M$. The largest eigenvalue in each graph is simple, implying connectivity by regularity. Thus all 14 and 28 nontrivial eigenvalues satisfy the strict Ramanujan inequalities. The first cubic at $3$ is $-4$, and the last at $16$ is $-19$, so in the two graphs respectively
$3<\lambda_2<7/2$ and $16<\lambda_2^2<28$ with $\lambda_2>0$.
For the ordinary barbells use $r=1$ above. The exceptional polynomial $t^2-(q-2)t+1-3q$ at $q+1/2$ equals $-1/4,-5/4$ for $q=5,7$, giving $\lambda_2>11/2,15/2$ respectively. Both violate the bound.

### 3.4 The classical comparison depends on port labels

Number undirected edges in lexicographic endpoint order, and use the incident subsequence at each vertex, equivalently increasing neighbor order. The local binary parity-check columns as integers are $(9,10,11,12,13,14,15,8)$ and $(3,5,6,4,2,1)$ for degrees eight and six. These specify the checked $[8,4,4]$ and $[6,3,3]$ codes up to row order. For each vertex and check bit form the edge mask testing that bit. Inserting columns into a triangular basis while carrying their source masks gives a new kernel vector at each dependence with a fresh highest source index. The verifier enumerates their span, checks all syndromes and verifies distinct cardinality $2^{N-\operatorname{rank} H}$ by a separate row elimination. This proves completeness of the minima.

| Graph | Length | Binary rank | Dimension | Distance |
|---|---:|---:|---:|---:|
| $G_{30,7}$ | 120 | 117 | 3 | 52 |
| 18-vertex barbell | 72 | 65 | 7 | 10 |
| $G_{15,5}$ | 45 | 40 | 5 | 6 |
| 14-vertex barbell | 42 | 35 | 7 | 6 |

The first weight enumerator is $1+z^{52}+2z^{56}+2z^{64}+z^{68}+z^{120}$, and the second code has four words of weight ten. The relative-distance ratio is $(13/30)/(5/36)=78/25$ at rates $1/40$ versus $7/72$. Among the 120 base-class permutations with ports sorted afresh, 20 give the first triple and two give both lift triples. Exchanging just the last two base labels yields $[120,3,32]$ on an isomorphic bipartite graph. Transporting the local ports along the isomorphism would preserve the code.

**Sipser-Spielman bound.** For a nonzero edge word, let $S$ consist of its incident vertices, $a=|S|/|V|$, $w$ its weight, $d_0$ the local distance, $\Delta$ the degree and $N=|E|$. Here $\lambda_2$ denotes the second largest adjacency eigenvalue in descending algebraic order. Decomposing the indicator into its constant and orthogonal parts gives

$$
d_0 |S|\le 2w\le \mathbf1_S^T A\mathbf1_S
\le |S|\big(\Delta a +\lambda_2(1-a)\big).
$$

Hence $w/N\ge(d_0/\Delta)(d_0-\lambda_2)/(\Delta-\lambda_2)$, and the weaker bound used in Study-B replaces the denominator $\Delta-\lambda_2$ by $\Delta$ when $0\le\lambda_2<d_0$. For $\lambda_2\ge d_0$ the weak expression is nonpositive and vacuous. At $(\Delta,d_0)=(6,4)$ the weak absolute expression exceeds $45(4/6)(4-7/2)/6=5/2$ on the lift and is negative on the barbell. **For the actual codes in the table it is negative on all four graphs.** A positive conditional bound also does not guarantee positive dimension. Using local $[6,2,4]$ check columns $(9,1,10,2,12,4)$ gives just the zero word on $G_{15,5}$ and $[42,3,10]$ on the barbell.

For unnormalized edge expansion $h=\min_{0<|S|\le |V|/2}|\partial S|/|S|$, the same indicator inequality implies $h\ge(\Delta-\lambda_2)/2$. Thus $5/4$ is strictly below the lift expansion. Exhausting all eligible subsets gives **$h=2$ versus $2/7$, ratio $7$**. Minimizers are $\{0,1,2,9,10,11\}$ and $\{0,\ldots,6\}$ with 12 and two crossing edges. The advertised $35/8$ compares a lower bound to a cut value.

### 3.5 Exact dimension and both distances of the CSS products

Here the binary seed $H$ is the graph adjacency reduced modulo two, independent of the Tanner check matrix. For an $r\times n$ seed of rank $s$ use

$$
X=[H\otimes I_n\quad I_r\otimes H^T],\qquad
Z=[I_n\otimes H\quad H^T\otimes I_r].
$$

Over $\mathbb F_2$, $XZ^T=H\otimes H^T+H\otimes H^T=0$. The two block images of $X$ are $\mathrm{im}(H)\otimes\mathbb F_2^n$ and $\mathbb F_2^r\otimes\mathrm{im}(H^T)$. In bases adapted separately to the image spaces, their common coordinate rectangle has dimension $s^2$. Exchanging factors proves the same for $Z$. Hence both ranks equal $s(n+r-s)$, and the Künneth dimension is
$K=n^2+r^2-2s(n+r-s)=(n-s)^2+(r-s)^2$.

**Distance proof.** Suppose $H=H^T$ and $C=\ker H\ne0$, of minimum nonzero weight $d$. Write a Z operator as row-major matrices $(A,B)$. Zero X syndrome means $HA+BH=0$. Z stabilizers are $(TH,HT)$ for arbitrary $T$. Each zero-syndrome operator induces two endomorphisms of $C$ by $A|_C,B^T|_C$, since $HAu=0$ and $HB^Tu=0$ for $u\in C$. Stabilizers induce zero. This map on the logical quotient is onto $\operatorname{End}(C)^2$. Indeed any prescribed map $C\to C$ extends linearly to the whole space with image in $C$. Use these extensions independently for $A$ and $B^T$, giving $HA=BH=0$. The dimensions agree by the calculation of $K$, so the map is injective too. A nontrivial logical operator therefore gives some nonzero $Au$ or $B^Tu$ in $C$. Each nonzero coordinate needs at least one nonzero matrix entry in its own row or column, so weight is at least $d$. Transposing both matrices exchanges X and Z cycles and stabilizers and preserves weight.

For a minimum $c\in C$ choose $j$ with $c_j=1$. The pair $(ce_j^T,0)$ and its transpose give a Z and an X operator of weight $d$ with odd overlap. Thus **$d_X=d_Z=d$**, also giving the full CSS distance since any nontrivial mixed logical operator has a nontrivial component. The verifier checks both syndromes, odd overlap and both rank increments. It also appends all coordinate functionals of the two restrictions on a kernel basis to the syndrome rows. They annihilate stabilizers and raise the rank by $K$ in each CSS direction. This independently verifies that the contractions detect every nontrivial class.

| Seed | $s$ | $\operatorname{rank}X=\operatorname{rank}Z$ | Check pairs / odd pairs | Minimum seed support | $(N,K,d_X,d_Z)$ |
|---|---:|---:|---:|---|---|
| $G_{15,5}$ | 10 | 200 | 50,625 / 0 | $6,7,12,13$ | $(450,50,4,4)$ |
| 14-vertex barbell | 12 | 192 | 38,416 / 0 | $2,3,4,5,6,7,8$ | $(392,8,7,7)$ |

The seed kernels are exhausted over 32 and four words. Both X and Z checks have row weight 12 and column weight six. Thus the two codes are $[[450,50,4]]$ and $[[392,8,7]]$, of rates $1/9$ and $1/49$. The lift has larger rate and smaller absolute and relative distance. The ratio of $Kd^2/N$ is $16/9$. These two examples imply no asymptotic improvement.

The same CSS and rank checks on raw Brandt matrices modulo two give $(N,K,s)$ equal to $(18,2,2),(32,2,3),(50,0,5),(50,18,2),(50,2,4)$ for $(p,\ell)=(37,2),(43,2),(61,2),(61,3),(61,5)$ respectively. At $K=0$ there is no nontrivial logical distance. Flipping bit zero of row zero of $X$ for the ordered $B_5$ produces four odd pairs. The Study-B header also announces a transpose trap, but T04 implements only the flip. With symmetric seeds replacing $H^T$ by $H$ is invisible. With $H=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ the verifier checks that dropping the transpose in the right block of $Z$ breaks orthogonality.

## Pillar 4. Boolean relations, CFI and the two rigidity censuses

**Verdict.** The CFI separator has exact width five on unmarked graphs. Both finite censuses hold as maxima over choices of marks. The proposed condition for recovering the diagonal fails already on the four-vertex path. Independent enumeration from a rooted neighborhood proves completeness of the SRG census.

### The diagonal test

Complements are relative to the entire square. Write $R;S$ for existential composition and $N^+(x),N^-(x)$ for the out- and in-neighborhoods of a binary relation $A$. Then

$$
\neg(A;\neg A)(x,y)
\iff \neg\exists z\,[A(x,z)\land\neg A(z,y)]
\iff N^+(x)\subseteq N^-(y).
$$

**Exact theorem.** The result equals $\Delta$ iff $A$ is symmetric and its indexed neighborhoods are an antichain, meaning $N(x)\not\subseteq N(y)$ for every ordered pair $x\ne y$. Indeed, having every diagonal entry gives $A(x,z)\Rightarrow A(z,x)$ everywhere. Under symmetry the off-diagonal test is exactly the indicated incomparability condition. This proof even allows loops. Equal finite degrees and distinct open neighborhoods suffice, which validates the source's regular-graph use. The three primitive operations suffice by writing $\neg R=\operatorname{NOR}(R,R)$. With $A$ the sole input this cost is worst-case minimal. On $C_5$ the first gate gives $\neg A$ or $A;A$. The verifier tries both gates on every ordered pair of the available inputs at the second step and never obtains $\Delta$.

* On $0-1-2-3$ there are no twins of either kind, isolated vertices or universal vertices. Yet $N(0)\subsetneq N(2)$ and $N(3)\subsetneq N(1)$. These give exactly two extra entries. This is minimal among nonempty simple graphs under those exclusions. For $n=1,2$ the degree interval $[1,n-2]$ is empty and for $n=3$ three odd degrees are impossible.
* Open twins violate the criterion, as on $C_4$ with four extra entries. The directed 3-cycle has incomparable out-neighborhoods but fails symmetry. These orders are minimal under the same degree exclusions, by the preceding bounds for undirected graphs and the empty interval for directed orders below three.
* An isolated vertex violates the criterion for $n>1$. The one-vertex simple graph passes. A universal vertex is allowed, already on $K_2$ if one requires two vertices. Closed twins are harmless there. Even excluding both kinds of twins, the cone over $C_5$ passes and has varying degrees. Indeed, the rim neighborhoods are distinct of equal size, contain the hub and omit some rim vertices. For a smaller nontrivial cone, the graph after removing the hub could have neither an isolate (which gives neighborhood containment) nor a universal vertex (a closed twin of the hub). At order four the only options are $2K_2,P_4,C_4$, with closed twins, containment or open twins, respectively. The smaller orders were excluded above.

The verifier checks the iff for every loopless directed relation through order four and checks the cone separately.

### A counting-free separator

Use the **compact** CFI model. In fiber $i$ of $K_5$ take the eight even subsets of the four other base vertices, with membership bits $b_i(j)$. There are no edges within a fiber. Across $i,j$, require $b_i(j)\oplus b_j(i)=t_{ij}$, where all twists vanish except possibly $t_{01}=\tau$. Each vertex has four neighbors in each other fiber, hence degree 16. Within a fiber any changed bit changes the neighborhood in the corresponding other fiber. Across fibers the vertex in fiber $j$ has neighbors in fiber $i$ whereas the vertex in $i$ does not. Thus the diagonal test applies.

For $U=\Delta_u,V=\Delta_v$, the diagonal part of $A;U;A$ projects onto $N(u)$, and likewise for $v$. Consequently $D_C,D_S$ project onto $C=N(u)\cap N(v)$ and $S=N(v)\setminus(N(u)\cup\{u\})$. The gate $J;U;A;V;J$ is all of $J$ iff $u\sim v$, empty otherwise. In the primitive language,
$$
D_{N_u}=I\land(A;U;A),\quad D_{N_v}=I\land(A;V;A),\quad
D_C=D_{N_u}\land D_{N_v},\qquad D_S=D_{N_v}\land\operatorname{NOR}(D_{N_u},U),
$$
$$
\Phi=(D_S;A;D_C;A;D_S)\land\operatorname{NOR}(A,I)\land(J;U;A;V;J).
$$
The resulting relation is

$$
\Phi_{u,v}(x,y)\iff
u\sim v\ \land\ x,y\in S\ \land\ x\ne y\ \land\ x\nsim y\
\land\ \exists z\,(z\in C\land x\sim z\land z\sim y).
$$

This formula uses only ordinary existence and Boolean tests. Here $J=A\lor\neg A$, intersection is the NOR of complements, and each composition means one existential intermediate vertex. Multiple paths have precisely the same truth value as one. All cardinality measurements occur outside the formula.

**Why 12.** Fix an edge $u,v$ in fibers $i,j$. In each remaining fiber $k$, fixing the two bits toward $i,j$ leaves two states in $C$ and two in $S$. The other members of $S$ are three states in fiber $i$. Each agrees with $u$ toward $j$ and exactly one remaining fiber $k$, and can see members of $C$ only there. These three choices of $k$ are distinct. Thus two different states of $S$ in fiber $i$ have no common witness. If one endpoint lies in $i$ and the other in an outside fiber $\ell$, their nonadjacency forces agreement with $u$ toward $\ell$ at the first endpoint. The middle vertex would have to lie in $\ell$, impossible. Two distinct $S$ states in the same outside fiber disagree on both free bits, so also cannot share a witness in $C$.

For endpoints in distinct outside fibers $k,\ell$, choose either of the two states $x$ in the first. Exactly one state $y$ in the second is nonadjacent to it, since its bit toward $k$ is free. Now $z$ must lie in the fifth fiber. Its required edges to all four selected vertices prescribe all four bits. The parity of these prescribed bits is $\tau\oplus 1$. In fact XOR over the ten base pairs cancels the incident bits of the first four even states, and exactly $ux,uy,xy$ are required nonedges. Thus the prescribed $z$ exists uniquely iff $\tau=1$. There are $3\cdot2\cdot2=12$ ordered outputs then.

The verifier implements the projections as sets and the path as a union of squares of $S\cap N(z)$. It checks every entry count for all 1,600 ordered marks, including coincidences, on both graphs and four reproducible Fisher-Yates relabelings each. It matches the **entire output relation** under each relabeling. Equivariance for arbitrary permutations follows from commutation with Boolean operations and a change of the intermediate variable in composition. The untwisted graph gives 0/1,600 nonempty outputs. The twisted graph gives 640/640 edges of size 12 and 0/960 nonedges. Empty $V$ kills both, replacing $D_C$ by $\Delta$ admits 36 outputs per edge on both, and dropping only the gate admits 880 additional ordered nonedges per graph.

**Exact variables and depth.** Close the displayed formula by $\exists u\,\exists v\,\exists x\,\exists y$ and move $\exists z$ just inside those binders. The definitions of $S,C$ use only adjacency and equality with the already bound $u,v$. This gives five existential quantifiers, quantifier rank five and five variable symbols. With the two constants provided, three further variables suffice. The direct relation-algebra translation also needs only three working names in addition to $u,v$. At each composition on endpoints $a,b$, use the third name $c$ for the witness. The left subformula on $a,c$ may shadow $b$ and the right one on $c,b$ may shadow $a$. Even a nested expansion of the diagonal test therefore needs no sixth name. Raw syntax length depends on parenthesization and macro expansion. For instance, using ordinary Boolean connectives, left association and copying each defined subterm, the path contributes $3\cdot6+4=22$ compositions, the final diagonal test one and the gate four. This gives 27 composition quantifiers before closing the four free names, distinct from the optimal five-quantifier presentation.

**Lower bound and 3-WL.** A fiberwise translation XORs each state with a fixed even mask in its fiber. Compare the two graphs by such a bijection. Initially there is one defective base edge, where cross-fiber adjacency is reversed. Toggling two mask bits at one base vertex toggles precisely those two incident defect statuses. Maintain one defect with at least one endpoint free of pebbles. This suffices for partial isomorphism.

After lifting a pebble in the four-pebble bijection game, at most three fibers are occupied. If one defect endpoint is occupied, toggle at the free endpoint the bits toward the occupied endpoint and toward another free fiber. This moves the defect between two free fibers without changing any pinned image. Offer the resulting bijection before the next placement. Any choice in either graph occupies at most one of these fibers, restoring the invariant. The verifier checks the relocation rule for all possible base occupancies and defects.

By induction on formulas, this strategy preserves all four-variable counting formulas. Atomic facts agree, Boolean operations preserve agreement, and the offered bijection pairs the satisfying choices of any rebound variable. For rank at most four even with unlimited names, only four nested placements are needed, so the same induction works. This proves both lower bounds for the unmarked sentence. Two working names with marked constants would yield a four-name unmarked separator by existentially choosing the marks, also impossible. Under the convention where 3-WL refines triples by the joint multiset of three one-coordinate replacements, the same strategy directly preserves colors. Pair initial triples by three successive placements. A fourth placement matches every replacement candidate simultaneously, and dropping each old coordinate gives again a maintained position. Induction on rounds gives equal color histograms. Thus the five-pebble bound is exact. With the marks treated as parameters and the two output endpoints free, the simplified formula has just one bound variable and rank one. If the marks are supplied as unary predicates instead of constants, the three-name relation translation still works. The rank-five assertion concerns the unmarked separating sentence.

### Closure counts and quantifiers on the marks

Here $k$ means $k$ distinct individually named diagonal singletons. The score is the number of atoms of the Boolean algebra closed under composition. Full score $n^2$ means every ordered pair is isolated. The progression refers to the **maximum** at each $k$.

Starting with the diagonal is legitimate on every graph used here by the diagonal theorem. For the SRGs the two possible common-neighbor counts are both smaller than the degree, ruling out equal open neighborhoods. Given atom names $c(x,y)$, the verifier groups intermediate vertices $z$ by $a=c(x,z)$ and unions their rows of one-hot right-atom indicators. At destination $y$ the bit for $b$ is set iff $(x,y)$ lies in the composition of atoms $a,b$. Refining by these bits and the old atom is exactly adjoining all atomic products. Composition distributes over unions, so a fixed partition gives the least closed algebra. Every strict refinement increases the number of atoms. Distinct outgoing atom supports at all vertices suffice for early termination, since $R;J$ then separates all rows, and transposing separates all columns. Transposition preserves the algebra by symmetry of the generators and reversal of products. Extra marks cannot reduce the score. The order of named marks cannot matter since their generating set is unchanged.

For Paley(25), represent points by $a+b\sqrt2$ over $\mathbb F_5$. Its norm is $a^2-2b^2$, and the nonzero squares are exactly the elements whose norm is $1$ or $4$. Indeed the norm is the sixth power and $x^{12}=1$ characterizes the twelve nonzero squares, by the degree bound and the two-to-one squaring map. Translations preserve adjacency, so it suffices to fix the first mark at zero. Scores are 3 unmarked, 33 with one and 325 for all 24 choices of second mark. The verifier transfers triple scores using only permutations explicitly checked to preserve the graph and zero, obtained by multiplication by a nonzero square with optional field conjugation. Of the 276 unordered remaining pairs for a triple through zero, 240 give 625 and 36 give 325. In lexicographic $(a,b)$ order from zero, $(0,1,5)$ succeeds and $(0,1,2)$ fails. Thus three is the least sufficient number in the existential sense.

### All ten SRGs on 26 vertices

Write $T=J-I-2A$. For the target parameters $A^2=6I-A+4J$ and $AJ=10J$, giving $T^2=25I$. Switching across a cut toggles adjacencies across it and conjugates $T$ by a diagonal sign matrix, preserving this identity. These switching classes up to permutation are the two-graphs in this setting. Indeed the parity of each triple's edge count is switch invariant, and after isolating one chosen vertex by switching its neighborhood those parities recover every other edge. The Seidel identity also gives regularity since for each pair the other 24 vertices split equally between the two triple parities. For a child with parameters $(25,12,5,6)$, $A^2=6I-A+6J$ gives $T^2=25I-J$ and $T\mathbf1=0$, so adjoining an isolated vertex yields the required square $25I$.

The seeds are Paley(25), a Latin graph, and children of two block-disjointness graphs on Steiner triple systems of order 13. The Latin square prolongs the order-four idempotent square $f(x)\oplus g(y)$ with $f=(0,2,3,1),g=(0,3,1,2)$ by replacing the diagonal with symbol 4 and appending its original entries as last row and column, with corner 4. Row, column or symbol agreement gives adjacency for distinct cells. Rows and columns $0,4$ give a two-symbol subsquare. Such a subsquare is impossible in the cyclic Latin square because its two diagonal equalities would imply twice a nonzero row difference vanishes modulo 5. The subsquare property survives permutations of the three coordinate roles as well as relabelings. The cyclic system develops $\{1,3,9\}$ and its double by all translations modulo 13. For the other, the verifier partitions the 78 point pairs into triples' edge sets by exact cover until the number of four mutually disjoint blocks is not divisible by 13. This rules out cyclicity because a 13-cycle cannot stabilize a 4-set of blocks, as it fixes no block. Each design and both disjointness graphs are checked before isolating a vertex. All four children pass the full parameter check.

Take the cut avoiding the isolated vertex, which is unique up to complementing the cut. To give that vertex degree 10 the cut must have size 10. A child vertex with $d$ neighbors in the cut has new degree $4+2d$ inside and $22-2d$ outside. Thus the indicator $s$ solves $(A+3I)s=6\mathbf1$. Conversely this equation forces size 10 by summing coordinates, and gives the required degrees. The verifier joins the $2^{12}$ and $2^{13}$ subset sums of the two column halves in base 16. Row totals are at most 15, so there are no carries. Every resulting graph passes direct degree and common-neighbor checks.

The four seeds in the order above give 130, 30, 14, 14 labeled cuts and 1, 2, 2, 5 isomorphism types. A separating pair is $(q,m)$, the numbers of 4-cliques and **maximal** independent 4-sets. The four lists of pairs are disjoint, proving distinct switching classes because the cut enumeration was exhaustive. Each repeated pair also receives a checked isomorphism to its representative. The search simultaneously refines vertex colors by neighbor color multiplicities, then branches on all images of a chosen vertex of a nonsingleton color. A color mismatch excludes an isomorphism by induction. Singleton colors force a unique candidate, whose adjacency is checked. This also enumerates the automorphisms used to transfer two-mark results. Multiplicities in this auxiliary isomorphism search are separate from the Boolean closure test.

**Independent upper bound for the ten SRGs.** The verifier also runs a separate exhaustive search without switching assumptions or catalogue inputs. For any candidate graph choose a root maximizing lexicographically the numbers of triangles and then 4-cycles in its induced neighborhood. The verifier uses six times the triangle count and four times the 4-cycle count. The latter sums $m(m-1)$ over unordered pairs with $m$ common neighbors in the neighborhood, counting each cycle at its two opposite pairs in both orders. Cycles may have chords.

Order vertices by the ten neighbors, the fifteen other vertices and the root. The adjacency matrix and necessary equations are
$$
A=\begin{pmatrix}L&C&\mathbf1\\ C^t&D&0\\ \mathbf1^t&0&0\end{pmatrix},
\qquad
CC^t=6I-L+3J-L^2,\quad CD=4J-C-LC,\quad
D^2=6I-D+4J-C^tC.
$$
These follow by taking blocks in $A^2=6I-A+4J$. Common-neighbor counts with the root and regularity make $L$ cubic, each row of $C$ of weight six, each column of weight four, and $D$ symmetric with zero diagonal and row weight six.

1. Generate every possible $L$ up to relabeling. At each row, group the as yet unprocessed vertices by adjacency to previous rows. Take the first vertex of the first group next. Within every remaining group choose a prefix of neighbors, trying all prefix lengths satisfying the degree constraints. Any completion can be permuted within the groups into this form because no edges between unprocessed vertices have been fixed. Split each group into the chosen prefix and its remainder. The duplicate test takes a minimum of full adjacency words by trying every next vertex of the first group and splitting again by adjacency. The choices commute with isomorphisms, and equal words exhibit an isomorphism. This yields 21 cubic graphs, including disconnected cases.
2. For $C$, sort columns in decreasing lexicographic order, possible by permuting non-neighbors and simultaneously permuting $D$. Generate rows from all $\binom{15}{6}=5005$ masks. Between adjacent columns with identical prefixes forbid only the next pattern $01$, retaining ties. After choosing row $i$, intersect each later row's domain with the masks having the prescribed dot product from $CC^t$. A bitset implements each such filter. Starting with all masks at dot product zero, processing one selected coordinate keeps the count for masks lacking that bit and increases it by one for masks having it. Induction proves the filters exact.
3. One early rejection uses the maximal-root choice. When $L$ has zero common neighbors on edges and one on nonedges it has neither triangles nor 4-cycles. Then every neighborhood has neither. In a cubic graph on ten vertices with these exclusions the three immediate neighbors and six length-two continuations are all distinct, so every nonadjacent pair has exactly one common neighbor. Now fix a non-neighbor $x$ of the root $r$ and a vertex $j$ in their common neighborhood. Within the neighborhood of $j$, the pair $r,x$ has exactly one common neighbor. Thus in the four-element column for $x$, vertex $j$ has exactly one neighbor in $L$. Every such column must induce a matching, tested when the rows for $j$ and its three neighbors become known.
4. For each $D$ row, exclude its own position and impose all dot products with $C$ rows from $CD$, using symmetry. Choose an unfilled row of smallest remaining domain and try every possibility. For every later row impose the symmetric entry and the dot product determined by $D^2$. Empty domains alone justify discarding that branch. Recheck each completed graph directly and retain those with maximal root.

The search produces 10,395 candidate $C$ matrices and 821 completed graphs before the final maximal-root filter. Each of the 123 retained rooted candidates is matched by a checked adjacency-preserving permutation to one of the ten switching representatives, directly or via a previously matched candidate. All ten occur. Every isomorphism type has a maximal root and survives the exhaustive choices above, proving the global upper bound of ten independently of any classification theorem. The separate claim that there are only four nontrivial regular two-graphs of order 26 even without requiring a degree-ten member is published in [Brouwer and Haemers, *Spectra of Graphs*, §10.3](https://aeb.win.tue.nl/2WF02/spectra.pdf#page=163).

Each unmarked score is 3. The table gives multiplicity as a superscript, using all 26 singles and all 325 unordered pairs. Pair scores use checked automorphisms and persistence of full scores under additional marks.

| Seed | $(q,m)$ | Automorphisms | One mark | Two marks |
|---|---|---:|---|---|
| Paley | 10,210 | 120 | $46^6,132^{20}$ | $132^{10},188^{15},356^{180},676^{120}$ |
| Latin | 10,136 | 4 | $188^2,356^8,676^{16}$ | $188^1,356^{28},676^{296}$ |
| Latin | 12,124 | 6 | $139^3,242^2,356^9,676^{12}$ | $139^3,242^7,356^{36},676^{279}$ |
| Cyclic | 1,95 | 3 | $228^2,676^{24}$ | $228^1,676^{324}$ |
| Cyclic | 13,104 | 39 | $228^{26}$ | $228^{13},676^{312}$ |
| Noncyclic | 0,115 | 1 | $676^{26}$ | $676^{325}$ |
| Noncyclic | 0,116 | 2 | $356^6,676^{20}$ | $356^{15},676^{310}$ |
| Noncyclic | 2,100 | 2 | $356^6,676^{20}$ | $356^{15},676^{310}$ |
| Noncyclic | 2,104 | 6 | $132^2,356^{12},676^{12}$ | $132^1,356^{42},676^{282}$ |
| Noncyclic | 8,164 | 6 | $132^2,356^{12},676^{12}$ | $132^1,356^{42},676^{282}$ |

Hence 8/10 reach full score at one mark and 10/10 at two. Only the $(0,115)$ type succeeds for every pair. The two $q=0$ graphs have identical local fingerprints counting edges in the common neighborhood of each edge, because every such edge completes a 4-clique. Yet their one-mark spectra differ. The eight distinct one-mark spectra have two collisions, with $q$ pairs $(0,2)$ and $(2,8)$. Neither fingerprint is a complete isomorphism test. The earlier screening in Study-C by local invariants could in principle merge inequivalent graphs. Here every merger has an explicit checked bijection and the independent upper bound controls omissions.

Finally the complements have parameters $(26,15,8,9)$, checked directly. Both sides define $\Delta$, so each defines the other's adjacency by $\neg(A\lor\Delta)$. Hence the marked algebras agree for **all** marks. The verifier also checks every single-mark complement score by verified automorphism orbits and a full two-mark witness per graph.

## Audit coverage and SHA-256 receipts

The source identifiers below locate the claims. The finite checks in the new program are independent of source verdict strings and result files.

| Source | Positive checks covered | Adversarial checks covered |
|---|---|---|
| Study-A | C01-03 laws, thresholds and mixtures. C04-05 formal, Weyl and all-rank traces. C06-09 level 47, field, moments and Bass. | T01-04 lag, boundary, mixture and low-degree blindness. T05-08 asymmetry and radical, fake quartic, corrected cyclic/dihedral distinction and wrong sign. |
| Study-B | C01-02 and C09 inertia, C03-04 level 61, C05-08 lifts, Tanner, CSS and raw family. | T01-03 even violations, coalescence and hyperbolic pivot. T04-05 flip, transpose and spectral cut. T06-08 lost neighbors, class count and fake cubic. |
| Study-C | C01-04 level 59 and maximal order, C05-07 CFI, Paley and ten SRGs, C08-09 cubic maps and level-47 orders. | T01-04 radical, fake quintic, cyclic quintic and wrong sign. T05-08 corrupted witness, fingerprint collisions, wrong shift and split control. |

The two C10 registry summaries add no independent mathematical test. The AR(1) identities from the delta note are proved in Pillar 1. No claim of machine-checked formalization of the prose proofs is made.

### Replay

The standalone verifier is [verify_tower_s5_sylvester_qldpc_cfi5_km_certified.py](./verify_tower_s5_sylvester_qldpc_cfi5_km_certified.py). The file has 2,699 lines. It contains 247 explicit check call sites. AST inspection found zero assert statements, true-division operators, float or complex literals or constructors, dynamic imports or source file reads. Imports are limited to fractions, itertools, math (gcd, isqrt, comb), collections and functools.

**Verifier file SHA-256** `17464c585a1c2fdcabde3fca9eeb6cd0daf668081ed9be6c9cbcaed0778ce010`

| Command before the verifier path | Exit | Stdout bytes | Stderr bytes | Stdout SHA-256 |
|---|---:|---:|---:|---|
| `python3 -I -B` | 0 | 4467 | 0 | `30d306ff274788e8ec1626384d8133a0705bd93ceb170b70685cc4db35f0bcd3` |
| `python3 -I -O -B` | 0 | 4467 | 0 | `30d306ff274788e8ec1626384d8133a0705bd93ceb170b70685cc4db35f0bcd3` |
| `python3 -I -B -W error` | 0 | 4467 | 0 | `30d306ff274788e8ec1626384d8133a0705bd93ceb170b70685cc4db35f0bcd3` |

Both comparisons against the first stdout passed byte for byte. Each empty stderr has SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.

```bash
set -eu
v=./verify_tower_s5_sylvester_qldpc_cfi5_km_certified.py
d=$(mktemp -d)
python3 -I -B "$v" >"$d/base" 2>"$d/base.err"
python3 -I -O -B "$v" >"$d/opt" 2>"$d/opt.err"
python3 -I -B -W error "$v" >"$d/warn" 2>"$d/warn.err"
cmp "$d/base" "$d/opt"
cmp "$d/base" "$d/warn"
test ! -s "$d/base.err"
test ! -s "$d/opt.err"
test ! -s "$d/warn.err"
sha256sum "$v" "$d/base" "$d/opt" "$d/warn"
```

### Source identification

The audited source studies are identified by their public study titles and
content SHA-256 values. The finite checks in the standalone verifier are
independent of source verdict strings and result files.


