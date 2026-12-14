# Algebraic independence of even Dirichlet beta values in Lean 4

**Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra**

**14 December 2026 · Lean 4.34.1 · PASS full**

[Proof and replay guide](LEAN.md) · [Final axiom reports](full-check.txt) · [Two-root proof](BetaDirect.lean) · [Dirichlet proof](EvenBeta.lean) · [Joint theorem](JointFull.lean)

## Verified statements

Let $b_n=\beta(2n+2)$ for $n\ge 0$, with the classical real series

$$
b_n=\sum_{m=0}^{\infty}\frac{(-1)^m}{(2m+1)^{2n+2}}.
$$

Every positive even value of the Dirichlet beta function is transcendental over $\mathbb Q$. This includes Catalan's constant $b_0$. More strongly, the following family is jointly algebraically independent over $\overline{\mathbb Q}$

$$
\pi,\quad \zeta(3),\zeta(5),\ldots,\quad \beta(2),\beta(4),\ldots .
$$

In particular, every nonzero polynomial with algebraic coefficients in finitely many distinct coordinates has nonzero value. The beta family alone is independent even over the compositum of the field of one-motivic periods and the multiple zeta field, written `F1 ⊔ mzvField` in the sources.

## Dividing by powers of pi

The [normalization proof](Normalized.lean) also gives joint algebraic independence over $\overline{\mathbb Q}$ of

$$
\pi,\quad \zeta(3),\zeta(5),\ldots,\quad \frac{\beta(2)}{\pi^2},\frac{\beta(4)}{\pi^4},\ldots .
$$

Each denominator is nonzero and belongs to the coefficient field because that field contains $\pi^2$. The same derivations therefore separate the rescaled family. This corollary replaces the beta coordinates. Including both versions alongside $\pi$ would introduce the relation $\pi^{2n+2}c_n=b_n$ for $c_n=b_n/\pi^{2n+2}$. See the [four axiom reports](normalized-check.txt).

## From polylogarithms to beta values

The [path identity](PathBeta.lean) gives $\operatorname{Li}_s(i)-\operatorname{Li}_s(-i)=2i\beta(s)$ for $s=2n+2$. [AtI.lean](AtI.lean) and [TwoRoots.lean](TwoRoots.lean) specialize the upstream velocity law at these two fourth roots. For each $n$ the resulting difference of derivations vanishes on the coefficient field and all earlier $b_m$, and sends $b_n$ to $8s b_n\ne 0$. This provides a triangular system for [the differential criterion](QuarterTurn.lean). [BetaDirect.lean](BetaDirect.lean) supplies the proved velocity theorem.

The second route [identifies the series](EvenBetaCore.lean) with the primitive character of conductor four and restricts the general Dirichlet theorem to this family. [JointFull.lean](JointFull.lean) also uses the upstream Hoffman generators to include odd zeta values and $\pi$.

## Verification and credit

The general Dirichlet, velocity and Hoffman results and the Catalan specialization come from [OpenAI/math at the pinned revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). This project gives explicit specializations, a two-root derivation and the joint assembly. The two beta routes share the same deep arithmetic input. We make no priority claim for the underlying theorems.

The compact build passed 12 stages. The latest run reused 3,663 upstream modules and rebuilt the last two and all 18 project files. A [kernel replay](audit/replay.txt) rechecked 405 declarations above the compiled upstream dependencies, including the assembly of the three general theorems. The 74 axiom reports cover 73 distinct declarations and list only `propext`, `Classical.choice` and `Quot.sound`. The final results have no conjectural premises. To fit local memory, 19 upstream files were processed in a separate build tree, including omission of five unused lemmas. [LEAN.md](LEAN.md) lists the changes, source digest, reproduction commands and a direct check with the series written out. The [explicit bounded certificates](Bounds.md) are independent of this argument.

---

## Original rank-two research note

The alternative numerical argument below is conditional on (C) and (P). The Lean proofs above use a different route. This archive preserves the geometric motivation and does not claim formal verification of the entire Hodge-group calculation.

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
