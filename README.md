# Even Dirichlet beta values as rank-two periods

**Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra**

**Lean 4 update · 13 December 2026**

[Verification guide and proof outline](LEAN.md) · [Conditional specialization](EvenBetaOne.lean) · [Two-root criterion](QuarterTurn.lean) · [Even-weight reduction](TwoRoots.lean) · [Path identities](PathBeta.lean) · [Orbit criterion](Orbit.lean) · [Joint independence](Joint.lean) · [Full build target](EvenBeta.lean)

Lean 4.34.1 checked 52 axiom reports through the velocity stage (51 distinct declarations). In particular, the exact OpenAI/math proposition `DirichletOverOne` implies algebraic independence of the even beta family and transcendence at every positive even integer. The proof of that upstream proposition still needs an end-to-end check in this project. The identity between the upstream path difference and $2i\beta(2n+2)$ is now checked without a velocity assumption. [AtI.lean](AtI.lean) deduces independence directly from `PolylogVelocityTheorem` using only $i$ and $-i$. [EvenBetaVelocity.lean](EvenBetaVelocity.lean) reaches the same conclusion through the general Fourier argument with the same hypothesis. The geometric dependency used an alternate kernel-checked proof of one lemma, documented in [LEAN.md](LEAN.md). The two-map stability criterion is proved for the infinite family, and the additional upstream hypothesis `Hoffman.FreeGenerators` together with `DirichletOverOne` gives joint independence of $\pi$, odd zeta values from 3 onward and all positive even beta values. Stability at the numerical point follows conditionally. No unconditional numerical claim is made on the basis of these checks alone.

## Original rank-two research note

We compute a mixed Hodge group unconditionally. **Algebraic independence of the numbers is conditional.** The arithmetic argument uses specified inputs from two recent preprints. We have not independently verified those inputs. No priority claim is made.

## Statement

Put $T=2\pi i$, $k=\overline{\mathbb Q}$ inside $\mathbb C$, and $\beta(s)=\sum_{a\ge0}(-1)^a/(2a+1)^s$. Take any finite nonempty set $J$ of distinct positive even integers. Write $d=|J|$ and $N=\max J$.

The order $N$ classical polylogarithm fibre at $i$ contains rational mixed Hodge substructures $E_j$ for $j\in J$ with period matrices

$$
B_j=\begin{pmatrix}1&i\beta(j)\\0&T^j\end{pmatrix}.
$$

For the external direct sum $V_J=\mathbb Q(-1)\oplus\bigoplus_{j\in J} E_j$ the Tannaka group in rational mixed Hodge structures has dimension $d+1$. Under (C) and (P) below, $\pi$ and the $d$ numbers $\beta(j)$ are algebraically independent over $k$.

For example $J=\{2,4\}$ gives a group of dimension three. The corresponding numerical assertion concerns only $\pi$, Catalan's constant and $\beta(4)$. No odd zeta value has to be included in this system.

## 1. Rational reduction of the period matrix

Use Dupont–Fresán [DF, (1.2), §§1.1, 3.3–3.4]. Index rows and columns from zero. In rational Betti coordinates the columns of the matrix give the algebraic de Rham basis. The top row is $(1,L_1,\ldots,L_N)$ with $L_s=\mathrm{Li}_s(i)$ on the principal branch. Column zero is the first coordinate vector. For $1\le r\le s\le N$ the lower block has entries

$$
T^r\frac{\log(i)^{s-r}}{(s-r)!}=\frac{T^s}{4^{s-r}(s-r)!},
$$

and zeros below the diagonal. For the shift matrix $S$ with ones on the first superdiagonal this block equals

$$
\exp(S/4)\mathrm{diag}(T,T^2,\dots,T^N).
$$

Left multiplication by $\mathrm{diag}(1,\exp(-S/4))$ is a rational Betti basis change since $S^N=0$. It preserves the ascending weight flag, diagonalizes the lower block, and leaves the top row unchanged.

Separating even and odd terms gives $L_j=-2^{-j}(1-2^{1-j})\zeta(j)+i\beta(j)$ for $j\ge2$. Euler's formula for even $j$ gives

$$
L_j=q_jT^j+i\beta(j),\qquad q_j=\frac{(1-2^{1-j})B_j^{\rm Bern}}{2^{j+1}j!},
$$

where the Bernoulli convention has $B_2^{\rm Bern}=1/6$. Thus $q_2=1/192$ and $q_4=-7/184320$. Subtract $q_j$ times the transformed row $j$ from row zero for each selected index. The operations affect only the desired entries.

## 2. Substructures and nonsplitting

In the new Betti coordinates $b_0,\dots,b_N$, the plane spanned over $\mathbb Q$ by $b_0,b_j$ has complexification spanned by columns zero and $j$. The weight flag $W_{2r}$ is spanned by $b_0,\ldots,b_r$ and the Hodge filtration $F^p$ by columns $p,\ldots,N$ [DF, Proposition 3.8, Theorem 3.9]. The induced Hodge filtration on the plane is the full plane for $p\le0$, the line of column $j$ for $1\le p\le j$, and zero for $p>j$. Its graded pieces have types $(0,0)$ and $(j,j)$. This proves that it is a substructure and gives

$$
0\longrightarrow\mathbb Q(0)\longrightarrow E_j\longrightarrow\mathbb Q(-j)\longrightarrow0.
$$

A rational splitting would give a rational lift of the quotient generator in $F^j$. Normalizing its last coordinate to one forces the first coordinate to be $i\beta(j)/T^j$. This is nonzero purely imaginary by positivity of the alternating series and evenness of $j$. Thus each extension is nonsplit, without assuming irrationality of any beta value. The planes in the fibre share their bottom line. We take separate copies in the external sum.

## 3. Dimension calculation

The Betti group of the full tensor subcategory generated by $V_J$ and closed under subquotients acts by $t$ on the Tate line $\mathbb Q(-1)$ and on each plane by

$$
\begin{pmatrix}1&x_j\\0&t^j\end{pmatrix}.
$$

It projects onto the whole torus because no positive tensor power of the Tate line is trivial. The kernel lies in the additive group of translations and is a linear subspace in characteristic zero. Conjugation acts with distinct characters $t^{-j}$. If a coordinate of the kernel were zero, the action on that plane would factor through the torus. Semisimplicity of torus representations and Tannaka duality would split the extension. Hence every projection is nonzero. A stable subspace for distinct one-dimensional characters is a sum of coordinate lines, so the kernel is the full vector group of dimension $d$. The total dimension is $d+1$.

This argument uses distinct weights as well as nonsplitting. It gives no unconditional numerical transcendence bound.

## 4. Arithmetic inputs and compatibility

**(C) Comparison.** Use the compatibility on diagrams and integral extension classes from [Z, §3.2 and Appendix A] and the argument of [Z, §4.2] over $F=\mathbb Q(i)$ for Tate extensions of index at least two. Here are the details of the needed transfer.

By [DF, Theorem 3.3], at $i$ the quotient by the bottom line is $\mathrm{Sym}^{N-1} K_i(-1)$, where $K_i$ is the Kummer motive of the point $i$. This motive splits with rational coefficients since $i$ is torsion in $F^\times$. Equivalently the Hodge Kummer extension splits at both embeddings by $\log(\pm i)/T=\pm1/4$ and one applies [DG, Proposition 2.14] with all embeddings. The quotient therefore splits into distinct Tate lines $\mathbb Q(-r)$ for $1\le r\le N$. Pull back along the summand of index $j$. In the quotient its complexification is the unique line $W_{2j}\cap F^j$, the image of column $j$. Its preimage is exactly the plane in §2. Thus the planes are motivic, and Galois stability is not being inferred from a single Hodge embedding. The selected de Rham columns come from algebraic forms.

Twist by $j$. The motivic class is nonzero since a splitting would split the Hodge realization. The statement of the injectivity lemma in [Z] concerns a smaller category, but its proof after passage to $F$ works with $A=H^1_{\rm mot}(F,\mathbb Z(j))$ for all $j\ge2$. Finite generation there uses the motivic spectral sequence, cohomological dimension two, absence of real places and Quillen localization. No oddness condition enters. Take an integral multiple $a$ of our class. Use

$$
A/2^m A\hookrightarrow H^1_{\rm mot}(F,\mathbb Z/2^m(j))\simeq H^1(F,\mathbb Z/2^m(j)).
$$

If the rational 2-adic realization split, a fixed power of two would make the coboundary integral. Under (C), reduction would kill that same multiple of $a$ in every $A/2^m A$, impossible by finite generation and nonzero rational class. As a cross-check, [HW, Theorem B.4.8] includes the prime two for regulator injectivity. Using it directly still requires identifying the extension realization with that regulator.

The cyclotomic character has infinite image. Applying §3 to the 2-adic Galois closure, with the nonsplitting just established, gives the full connected group of dimension $d+1$. Passing to finite extensions preserves this closure.

### Smooth presentation for the period bound

By [DF, Definition 3.1] the pair giving the degree $N$ cohomology at $i$ is

$$
X=\mathbb A_F^N\setminus\{1-i t_1\cdots t_N=0\},\qquad D=X\cap\bigcup_r\{t_r(t_r-1)=0\}.
$$

Specialize the relative diagram face by face. Before removing the hypersurface each nonempty face is affine space over the parameter base. Its removed part is empty if any coordinate is fixed at zero. Otherwise it is a torus over the base when a coordinate is free, by solving for that coordinate. At the all-ones vertex the removed part is empty since the parameter excludes one. Localization with purity for the smooth divisors and the finite face diagram give fibre comparison.

The boundary has crossings. Adapt [Z, §3.4] by pairing the two disjoint faces for each coordinate. Put $f_r=t_r(t_r-1)$ and impose $u_rv_r=f_r$ over $X$ to obtain $Z$. It is smooth affine because the vanishing $f_r$ have independent differentials. Let $e_r$ reset $(u_r,v_r)$ to $(1,f_r)$. These commuting retractions give

$$
\epsilon H^{2N}(Z)\simeq H^N(X,D)(-N),\qquad \epsilon=\prod_r(1-e_r^*).
$$

Indeed, over every nonempty intersection of boundary faces one reset is homotopic to the identity by contracting its pair of axes. The projector kills cohomology of the inverse image of $D$ by the finite closed-cover spectral sequence. Pass to relative cohomology and restrict to all $u_r\ne0$. This restriction induces an isomorphism. On a small polydisc at the boundary use vanishing $f_r$ as coordinates, scaling these by $a^2$ and the corresponding pairs by $a$ as $a$ decreases from one to zero. In the other factors keep $u_r$ fixed and recompute $v_r$. For the open part keep all $u_r$ fixed instead. Both relative direct images have zero stalk cohomology at the boundary and agree elsewhere. The open pair is the product of $(X,D)$ with $\mathbb G_m^N$. The projector picks $H^1$ from each torus factor by Künneth. The arrows are algebraic maps of pairs and external products. Homotopies only test Betti isomorphisms.

This supplies smooth affine cohomology, twists and compatible subobjects under (C). At a number field point horizontality is automatic. Use integral cohomology modulo torsion and saturated intersections for subspaces as in [Z, §3].

## 5. Conditional numerical step

**(P) Restricted period bound.** Invoke just the last inequality of [M, Theorem 7.3] on these systems. Write $G_2$ for the identity component of the 2-adic algebraic monodromy group and $B$ for the direct sum period matrix. Inversion leaves the field of entries unchanged. Under (C) and (P),

$$
\mathrm{trdeg}_k k(\pi,\beta(j):j\in J)=\mathrm{trdeg}_k k(B)\ge\dim G_2=d+1.
$$

There are only $d+1$ generators, so they are algebraically independent. This would also imply algebraic independence of the normalized values $\beta(j)/\pi^j$ over $k(\pi)$. Once the group computation is in place, proving the restricted inequality for this family is as hard as the target numerical statement. This note does not verify the upstream period theorem.

## References and reproducibility

- **DF** C. Dupont and J. Fresán, [A construction of the polylogarithm motive](https://epiga.episciences.org/15277/pdf), Épijournal de Géométrie Algébrique 9 (2025), article 3.
- **DG** P. Deligne and A. B. Goncharov, [Groupes fondamentaux motiviques de Tate mixte](https://arxiv.org/abs/math/0302267), Ann. Sci. École Norm. Sup. 38 (2005), 1–56.
- **HW** A. Huber and J. Wildeshaus, [Classical motivic polylogarithm according to Beilinson and Deligne](https://emis.de/ft/9922#page=95), Documenta Mathematica 3 (1998), 27–133, Theorem B.4.8.
- **Z** OpenAI, [Algebraic independence of odd zeta values](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex), preprint, §§3–4 and appendix.
- **M** OpenAI, [Monodromy and algebraic relations among periods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex), preprint, Theorem 7.3.

Run check.py with Python 3.9 or later. It tests the finite rational matrix identities, Bernoulli shifts and character ranks. These checks do not establish transcendence.
