# Explicit nonvanishing bounds for even Dirichlet beta values

**Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.**

Write $b_n=\beta(2n)$ for $n\ge1$ and let $H(P)$ be the largest absolute coefficient of a nonzero integer polynomial. The following bounds use the alternating series and integer certificates alone. They hold independently of the deep period theorems used elsewhere in this repository.

| Arguments | Maximum total degree | Maximum $H(P)$ | Result |
| --- | ---: | ---: | --- |
| $b_n$, every $n\ge1$ | 10 | $10^{25}$ | $P(b_n)\ne0$ |
| $b_n,b_{n+1},b_{n+2}$, every $n\ge1$ | 2 | $10^{25}$ | $P(b_n,b_{n+1},b_{n+2})\ne0$ |
| $b_1,b_2,b_3$ | 2 | $10^{100}$ | $P(b_1,b_2,b_3)\ne0$ |

Both restrictions on polynomials matter. These bounds alone leave transcendence and unrestricted algebraic independence open. We make no priority claim. This is a computer-assisted argument with an analytic tail and a finite integer calculation.

## One variable

Put $H=10^{25}$. For $t=1-b_n$ the alternating series gives $3^{-2n}/2<t<3^{-2n}$. Expand $P(1-T)=\sum c_j T^j$. Then $\sum |c_j|\le(2^{11}-1)H$. Take the least $r$ with $c_r\ne0$. As $|c_r|\ge1$,

$$
|P(b_n)|\ge t^r(1-(2^{11}-1)Ht)>2^{-11}3^{-20n}\qquad(n\ge30),
$$

using $2^{12}H<3^{60}$. This leaves 29 cases.

## Three consecutive arguments

For odd $m$ put $\chi(m)=(-1)^{(m-1)/2}$ and $v(m)=(1,m^{-2},m^{-4})^t$. Let $S=\{3,5,7\}$ and define

$$
\ell_p(x)=\prod_{r\in S\setminus\{p\}}\frac{x-r^{-2}}{p^{-2}-r^{-2}},\qquad z_p=\chi(p)\sum_{m\ge3,\ m\text{ odd}}\chi(m)m^{-2n}\ell_p(m^{-2}).
$$

Interpolation of $1,x,x^2$ gives

$$
(b_n,b_{n+1},b_{n+2})^t=(1,1,1)^t+\sum_{p\in S}\chi(p)v(p)z_p.
$$

This affine change is invertible by Vandermonde. For $0\le x\le1/81$,
$|\ell_p(x)|\le |\ell_p(0)|=p^4/\prod_{r\ne p}|r^2-p^2|\le3$ with $r\in S$. Integral comparison gives $\sum_{m\ge9}m^{-2n}\le2\cdot9^{-2n}$ for $n\ge5$. Consequently $z_p=p^{-2n}(1+\delta_p)$ with $|\delta_p|\le6(7/9)^{2n}<1/8$ for $n\ge10$.

Write the transformed polynomial as $\sum_a c_a z^a$. For $m(a)=\prod p^{a_p}$ we have $m(a)^4 c_a\in\mathbb Z$ by expanding the substitution. Each affine coordinate has coefficient sum in absolute value at most 4, hence $\sum |c_a|\le(1+3\cdot4+6\cdot16)H=109H$. The ten distinct possible products in increasing order are

$$1,3,5,7,9,15,21,25,35,49.$$

Each ratio of a term to its successor is at most $21/25$. Each $z^a/m(a)^{-2n}$ lies between $1/2$ and 2. Taking the least $m_0=m(a)$ with $c_a\ne0$ yields

$$
|P|\ge m_0^{-2n}\left(\frac{1}{2m_0^4}-218H(21/25)^{2n}\right).
$$

Since $872\cdot49^4 H\cdot21^{460}\le25^{460}$, for $n\ge230$ this is at least $1/(4\cdot49^{2n+4})$. This leaves 229 cases. A further calculation checks the stronger bound for the first triple.

## A certificate for a whole box of coefficients

List the monomial values $u_0=1,u_1,\ldots,u_{d-1}$ in order of increasing exponent in one variable, or in order $1,x,y,z,x^2,xy,xz,y^2,yz,z^2$. Use $Q=2^N$ and $q_j=\lfloor Qu_j\rfloor$. A certificate consists of $d$ integers $k_i$. Form $W$ with first column $k_i$ and entries $W_{ij}\equiv-k_i q_j\pmod Q$ for $j>0$ in $[-Q/2,Q/2)$. Check

$$
\det W\ne0,\quad H C<Q,\qquad C=\max_i\left(d|k_i|+\sum_{j>0}|W_{ij}|\right).
$$

If $|\sum a_j u_j|<1/Q$ with integer $|a_j|\le H$, then $R=\sum a_jq_j$ satisfies $|R|<1+(d-1)H\le dH$. Every coordinate of $W(R,a_1,\ldots,a_{d-1})^t$ is divisible by $Q$ and bounded by $HC$ in absolute value. Thus all are zero. Invertibility forces $a_j=0$ for $j>0$ and $R=Qa_0=0$. This proves a lower bound $2^{-N}$ for every nonzero polynomial in the box.

## Certified rounding

For integer $s\ge2$, integrate $1/(1+u^2)$ over the unit $s$-cube where $u$ is the product of the coordinates. Integrating the geometric expansion gives $\beta(s)$, since the integral of $u^{2j}$ equals $f_j=(2j+1)^{-s}$ and the integrated remainder tends to zero. Expanding instead in $(1-u^2)/2$ gives, for $\Delta f_j=f_j-f_{j+1}$,

$$
\beta(s)=\sum_{k=0}^{L-1}2^{-k-1}\Delta^k f_0+\epsilon,\quad 0\le\epsilon\le2^{-L}.
$$

Use $L=N+40$ and $A=2^L$. After scaling by $A$, the coefficient of $f_j$ in the finite sum is $(-1)^j(A-\sum_{r=0}^j\binom Lr)$, by counting binary strings according to the position of the $(j+1)$st one. Rounding these terms towards zero costs at most $L+1$ in total including the tail. Independently start with $\lfloor Af_j\rfloor$. The $k$th difference has error at most $2^k$, so division by $2^{k+1}$ and truncation cost at most $3/2$ per term. Use the larger bound $2L+1$ including the tail. For each method, multiply the positive interval endpoints to enclose the monomials and check that both ends give the same floor after scaling by $Q$. Require agreement between the two methods.

## Replay

Run [beta-check.js](beta-check.js) using Node.js with BigInt support.

~~~sh
node beta-check.js
node beta-check.js --json > certificates.json
~~~

The second command regenerates all first columns. The search uses integer lattice reduction. The checker reconstructs each matrix from its first column, verifies the cost bound and checks $|\det W|=Q^{d-1}$ by exact elimination. It relies on no quality estimate for the lattice reduction.

| Case | Range | $N$ | Index minimizing $\lfloor(Q-1)/C\rfloor$ | Minimum exceeds |
| --- | --- | --- | ---: | ---: |
| Single | 1–29 | 1024 | 6 | $10^{26}$ |
| Triple | 1–229 | $\max(1120,\lceil45n/4\rceil+224)$ | 80 | $10^{27}$ |
| First triple | 1 | 3424 | 1 | $10^{100}$ |

The 259 certificates were regenerated and checked with Node.js 24.24.0. The integer computation and the infinite tail estimates are separate from the Lean verification of the period argument.
