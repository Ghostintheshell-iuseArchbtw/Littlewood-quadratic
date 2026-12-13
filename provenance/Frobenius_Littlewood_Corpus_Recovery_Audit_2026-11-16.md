# Recovered Frobenius / Field-Theoretic Littlewood Research
## Cross-corpus audit and bridge to the real pair \((\sqrt2,\sqrt3)\)
**Audit date:** November 16, 2026  
**Research target:** \(\liminf_{n\to\infty}n\|n\sqrt2\|\|n\sqrt3\|=0\)  
**Lean working branch:** `proof/poisson-cayley`, draft PR #1 of `Ghostintheshell-iuseArchbtw/littlewoodsconjecture`

### Scope and evidentiary standard
This is a recovery and dependency audit of the most directly relevant materials located in the user's Library, prior-research context, and current connected GitHub branch. It is **not** a claim to have searched every unpublished notebook or all Zenodo deposits. “Proved” below means the cited manuscript contains a stated proof, or a Lean module has been independently reported to compile. Large finite-field census claims are **manuscript/certificate-verifier claims**, not independently rerun in this audit. The current real Littlewood theorem is not proved.

### 1. The function-field Frobenius bootstrap: the exact engine
**Primary source:** `quadratic_laurent_littlewood.tex`, §§ Setting, Uniform theorem, One-certificate bootstrap; October 22, 2026.

In characteristic \(p>2\), work in \(K((t^{-1}))\), with fractional part \(E=\langle X\rangle\), and \(|X|=B^{\deg X}\). For two even-degree nonsquare radicands \(D_1,D_2\), \(\alpha_i=\sqrt{D_i}\), define
\[
L(N)=\deg N+\deg\langle N\alpha_1\rangle+\deg\langle N\alpha_2\rangle,\qquad
\widetilde L(N)=L(N)+\deg D_1+\deg D_2.
\]
A *single* nonzero polynomial with \(\widetilde L(N_0)<0\) yields
\[
N_{k+1}=N_k^p(D_1D_2)^{(p-1)/2},
\quad
\widetilde L(N_{k+1})\le p\widetilde L(N_k).
\]
As a consequence, the product tends to zero with a power saving. This is a genuine amplification theorem, not just a computational heuristic. Its mechanism is the exact identity \((P+E)^p=P^p+E^p\) in positive characteristic.

**Strong uniform family.** If \(D_i=F^2+H_i\), \(h=\deg F\), \(r_i=\deg H_i<h\), the paper gives for \(Q=p^k\), \(N_Q=F^Q\),
\[
\deg\langle N_Q\sqrt{F^2+H_i}\rangle=h+Q(r_i-h),
\]
and for \(m\) coordinates,
\[
|N_Q|\prod_{i=1}^m\|N_Q\sqrt{F^2+H_i}\|
=B^{Q(\sum_i r_i-(m-1)h)+mh}.
\]
For \(m=2\), \(\sum_i r_i<h\) is enough.

**Independent exact certificates.** The original October 22 paper reports 1,066 degree-two pairs over \(\mathbb F_3,\mathbb F_5,\mathbb F_7\) across 44 affine orbits, with stored polynomial-residual witnesses and standalone verifier. This proves a *finite-field analogue*, not the real conjecture.

**Expanded paper:** `quadratic_laurent_frobenius_isogeny_preprint.pdf` extends manuscript claims to 19,151 distinct quadratic pairs over the five prime fields \(3,5,7,11,13\); includes a primitive distinct-center Frobenius cast for a singular common-root genus-one degeneration and exact Pell residual transformations.

### 2. The most important recovered development: Version 3's first-kind theorem
**Source:** `Littlewood_Quadratic_Laurent_Monograph_v3.tex`, §§ Pell numerators, First-kind amplification, Perfect systems/Riordan array, Finite-field census, Remaining obligations.

For the normalized Laurent pair
\[
\alpha=\sqrt{t^2+A},\quad \beta=\sqrt{(t-1)^2+B},
\]
expand a polynomial \(M\) in the Pell-numerator bases and let \(\kappa_A(M)\), \(\kappa_B(M)\) be their first nonzero indices. Define
\(\Lambda(M)=\kappa_A(M)+\kappa_B(M)-\deg M\).

The monograph proves the **exact** Frobenius action
\[
\kappa_A(M^{p^e})=p^e\kappa_A(M),\quad
\kappa_B(M^{p^e})=p^e\kappa_B(M),
\]
and, when both orders are positive,
\[
L(M^{p^e})=2-p^e\Lambda(M).
\]
Thus the function-field Littlewood property is equivalent to existence of *one* \(M\) with \(\Lambda(M)\ge1\), to non-perfectness of a pair of moment functionals, and to vanishing of *one square corner determinant* in a Riordan/orthogonality matrix. This is a more efficient criterion than the earlier overdetermined stacked Hankel system.

The monograph reports a certificate census for all 108 odd prime powers \(q<512\), covering 7,958,168 normalized parameter pairs \((A,B)\) by explicit first-kind witnesses of degrees at most 133. The number 608,017,280,868 refers to derived counts of all pairs of monic nonsquare quadratic polynomials under normalization, **not** independent full enumeration of that many certificates. The large certificate/reverification claim was not independently run in this audit.

**Extremely relevant internal limit:** the monograph also proves counterexamples over positive-characteristic constant fields containing a transcendental parameter. Therefore Frobenius, the orthogonality reduction, and the determinant criterion alone do *not* force universal Littlewood even within positive characteristic; the arithmetic of the finite field is essential.

**Remaining theorem in that separate program:** show that for every odd finite field and every normalized \((A,B)\), some first-kind corner determinant vanishes. This remains open in the monograph despite the large finite census.

### 3. Cartier/Pell failure is informative
**Source:** `pell_cartier_addendum.tex`.

The Cartier operators reduce a specified Pell-denominator search to finitely many coefficient states. The document supplies an example over \(\mathbb F_5\) in which **both Pell channels fail to yield a negative seed**, but a different degree-21 polynomial *does* give a valid seed for that same pair. This is a rigorous warning: restricting denominator families can miss an actual Littlewood mechanism. It applies also to our current exclusive Pell-subsequence focus over the reals: a failure of one Pell phase criterion would not establish that Littlewood fails, and a universal proof should keep signed/composite denominators available.

### 4. Genus-one, isogeny, and the equal-denominator obstruction
**Sources:** `quadratic_laurent_frobenius_isogeny_preprint.pdf`, `Littlewood_Quadratic_Laurent_Monograph_v3.tex` § Divisors/torsion/2-isogeny.

For coprime quadratic radicands, the biquadratic cover \(C:y_1^2=D_1(t),\,y_2^2=D_2(t)\) is genus one, and \(E:z^2=D_1D_2\) is a 2-isogenous quotient. Finite-field torsion produces a polynomial Pell unit \(U=P+Qy_1y_2\). But multiplication by \(U\) acts on the two anti-invariant channels by
\[
M_U=\begin{pmatrix}P&QD_2\\QD_1&P\end{pmatrix}.
\]
A vector with the **same polynomial denominator in both coordinates** lies on the diagonal line. Unless the off-diagonal coefficient vanishes, the unit operator does not preserve that line. This prevents a direct “elliptic unit gives simultaneous approximation” argument.

### 5. The distinct, real-number-field Frobenius/descent audit
**Source:** `Littlewood_Descent_Frobenius_Audit_2026-11-06.tex`.

Let \(a_n=\operatorname{nint}(n\sqrt2),b_n=\operatorname{nint}(n\sqrt3)\), and
\(A_n=a_n^2-2n^2,\ B_n=b_n^2-3n^2\).
Then
\[
L(n)=\frac{n|A_nB_n|}{(a_n+n\sqrt2)(b_n+n\sqrt3)},
\quad
L(n)\to0 \ \text{along a sequence iff}\ |A_nB_n|/n\to0.
\]
The associated moving curve \(E_{A,B}:Y^2=X(X+3A)(X+2B)\) has the point
\((6n^2,6na_nb_n)\). Its 2-descent/Kummer class is always
\(([6],[3],[2])\) and all four classes are locally represented at every good odd prime.

**Critical no-go theorem:** for *any fixed finite set* of good-prime Frobenius traces \(a_p(E_{A_n,B_n})\), infinitely many other \(n\) give exactly the same local reductions while \(L(n)\ge n/16\to\infty\). The proof is an application of Kronecker–Weyl density inside an arithmetic progression. Therefore a strategy based only on finitely many good-prime traces cannot force good real Littlewood approximations. The report explicitly leaves open primes growing with the denominator, global height control, marked integral points, or L-functions.

**Elliptic multiplication obstruction:** odd point multiplication preserves the Kummer class but typically does not preserve integrality or the nearest-integer condition. An explicit \(3P\) calculation at \(n=41\) shows this failure.

### 6. Separate 59-adic Frobenius idea for \((\varphi,\rho)\)
Prior research dated October 25 considered \(\varphi\), the golden ratio satisfying \(x^2-x-1=0\), and the plastic constant \(\rho\), satisfying \(x^3-x-1=0\). Both polynomials split completely modulo 59 (roots \(26,34\) and \(4,13,42\)), so appropriate \(59\)-adic unit roots satisfy Frobenius-based congruences, e.g. \(u^{58\cdot59^j}\equiv1\pmod{59^{j+1}}\).

This result belongs to **a different real target pair** and is *59-adic*, not a statement about nearest-integer distances in the ordinary real absolute value. The connection to \(\sqrt{-23}\), the splitting field of the plastic polynomial, and its Hilbert class field is interesting algebraic context but does not provide the missing archimedean transfer.

### 7. What already connects to our current Lean proof
**Current repository modules** on `proof/poisson-cayley`:
- `PoissonCayley.lean` and `PoissonCayleyRecurrence.lean`: exact kernel/peak certificates and equivalent shrinking-return goal; only fixed-budget recurrence unconditional.
- `PoissonQuarticNorm.lean`, `PoissonQuarticNonvanishing.lean`, `PoissonSmallDivisors.lean`: exact \(\mathbb Q(\sqrt2,\sqrt3)\) norm for \(m+h\sqrt2+k\sqrt3\), nonvanishing, inverse-cubic *lower* bound on individual mixed frequencies.
- `PellThreeSharperLittlewood.lean`, `PellSharperLittlewood.lean`: unconditional positive constant liminf upper bounds, not zero.
- `SignedCoupled.lean`: conditional finite bound \(L(n)\le4\sqrt{B\Delta}\) and QED criterion if admissible pairs can be constructed with \(B\Delta\to0\).
- `SignedMixedBridge.lean`: identifies the signed determinant with an integer mixed dual form; the fourth \(\sqrt6\) term cancels.
- `PellCarrySignedBridge.lean`: exact forced carry recurrence for signed determinants, and fixed \(\pm1\) coefficient along adjacent Pell approximants.
- `ProofLab/automated_lemma_search.py` and `.github/workflows/littlewood-search-matrix.yml`: isolated `exact?`/`apply?`/`aesop?` search experiments.

**Operational finding:** GitHub Actions run 43975716198 is green including the complete no-sorry production checks; the *dedicated search matrix* run 43975706190 failed with a Python `SyntaxError` in `IMPORTS` before issuing any proof probes. Corrected in commit `e7969b71de79703e75932326b566cd53a8b1780f`, and an explicit `python3 -m py_compile` preflight was added in commit `4df069fdbfe6154e08a20bed41906a13aa6a7dc4`. The search-matrix result must be rechecked after CI rather than assumed green.

### 8. Why the characteristic-\(p\) bootstrap cannot simply be transplanted
The key identity over positive characteristic,
\[
(P+E)^p=P^p+E^p,
\]
does not hold over \(\mathbb R\):
\[
(P+E)^p=P^p+pP^{p-1}E+\binom p2P^{p-2}E^2+\cdots+E^p.
\]
The potentially enormous mixed terms destroy the neat error-degree scaling.

Even elementary integer multiplication goes in the wrong direction without phase wrap-around: for a fixed \(n\), with fractional errors \(e_2,e_3\), if \(|ke_2|,|ke_3|<1/2\), then
\[
L(kn)=k^3L(n).
\]
A single small *real* seed cannot automatically be bootstrapped by multiplying its denominator.

Nor does a congruence condition modulo \(p^r\) imply small ordinary real values: for a nonzero integer \(A\), \(p^r\mid A\Rightarrow |A|\ge p^r\). In particular, local control of norm residuals \(A_n,B_n\) must be accompanied by a *height-sensitive* upper bound. This is what the November 6 no-go theorem detects in a stronger form for fixed finite Frobenius data.

### 9. The strongest bridge worth testing (not yet proved)
A **first-kind / signed-lattice hybrid** is the most interesting recovered approach:
1. Transfer the *finite-witness architecture* rather than the Frobenius exponentiation: replace the function-field condition “one square determinant vanishes” with an integer-lattice condition giving an explicitly **small** determinant and height-controlled primitive vectors.
2. Use `SignedMixedBridge.lean` to express those determinants as \(m+h\sqrt2+k\sqrt3\) and demand an upper bound at useful scales. The existing quartic norm only supplies a lower bound; a truly new **upper/occurrence** theorem is necessary.
3. Construct an *infinite* collection of admissible pairs with \(B_j\Delta_j\to0\), or prove \(\inf_{hk\ne0}|hk|\|h\sqrt2+k\sqrt3\|=0\). Reuse existing transference and signed Lean proofs to finish.
4. Let Frobenius/Cartier, character sums, or mod-\(p\) rank defects guide candidate lattice constructions, but explicitly account for all loss when lifting to integer coefficients and measuring at the real embedding.
5. Reject any argument using only one fixed finite set of good-prime trace data; the archived no-go theorem gives explicit counterexamples. If using local methods, obtain a genuinely *growing-prime*, height-dependent global estimate, or a separate archimedean dynamical argument.

### 10. Decision record
**Genuinely recovered and usable:** exact function-field seed amplification, shared-square families, first-kind exactness and single-determinant equivalence, finite-field certificates, genus-one anti-diagonal obstruction, real moving norm/Kummer identities, and fixed-finite-Frobenius no-go theorem.

**Nontransferable as currently formulated:** characteristic-\(p\) Freshman's-dream amplification, existence of modular certificates alone, finite good-prime trace matching, 59-adic simultaneous congruence, and elliptic multiplication without nearest-integer control.

**Closest viable research bridge:** height-controlled integer analogue of first-kind orthogonality, feeding the already-formalized signed/mixed-dual `BΔ→0` condition.

**QED status:** open. No archived result reviewed here supplies the missing infinite real shrinking-return theorem. This audit changes which mechanisms deserve investigation and which tempting routes have already been ruled out.
