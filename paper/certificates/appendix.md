# Appendix. Complete written proofs of the two main theorems

This appendix accompanies *Identity Fibres of Word Maps on Finite Nilpotent
Groups of Class at Most Three Whose Sylow Third Layers Are Cyclic or
Elementary Abelian of Rank Two: a Partial Case of the Amit Conjecture*. It is
part of that paper and is supplied with it as `certificates/appendix.md`,
together with the program `certificates/h4p2.cpp`. The paper proves the rows
marked "this text" in its two case tables. For every other row the tables name
a section or a result of this appendix. The appendix gives a mathematical
argument for every row of both tables, the rows proved in the paper included,
and for the weight criterion stated after display (5) of the paper (end of
Section E). It can be read without the Lean files.

The two theorems proved here are these.

* **Theorem C (§22).** Let $G$ be a finite nilpotent group of class at most
  three with $[[G,G],G]$ cyclic. Then $N_w(1)\ge|G|^{k-1}$ for every $k\ge1$
  and every $w\in F_k$.
* **Theorem R (§27.6).** Let $G$ be a finite $p$-group of class at most three
  with $[[G,G],G]\cong C_p\times C_p$. Then $N_w(1)\ge|G|^{k-1}$ for every
  $k\ge1$ and every $w\in F_k$.

A finite nilpotent group is the direct product of its Sylow subgroups, and
both $N_w(1)$ and $|G|^{k-1}$ are multiplicative over that product. So the two
theorems together give the main theorem of the paper, in which each Sylow
subgroup may satisfy either hypothesis. They say nothing about a group with a
Sylow $p$-subgroup $P$ whose own third layer $[[P,P],P]$ is neither cyclic nor
$C_p\times C_p$, and nothing about class four or higher.

No human mathematician has yet refereed the proof.

## A. How to read this appendix

**Section numbers.** The sections keep the numbers of the longer proof
notes from which they are taken, so the numbering has gaps. Sections 1–7, 9,
10, 23.1, 24.3, R13.1, R13.2, R13.4, R13.6 and R13.7, and some intermediate
labels such as N9 and N10, are not used by the argument and are not
reproduced. Every section, theorem, lemma and equation that the text refers
to is present.

**Order.** Part I treats a cyclic third layer (§§8–22). Part II treats
$C_p\times C_p$ (§§23–27). Section R13, at the end, treats one case of Part II,
in which the power of the first letter absorbs every residual pair.

**Two styles of formula.** Some sections set formulas in plain text. There
`p^(m+s)` or p^(m+s) means $p^{m+s}$, `u₁` means $u_1$, `G′` means $[G,G]$,
`#{…}` is a number of elements, and `[a,b]^e` is a power of a commutator.
Indented lines are displayed formulas.

**Conventions.** Throughout, $p$ is a prime, and "uniform" letters are
independent and uniformly distributed on the stated finite set. We write

* $[a,b]=a^{-1}b^{-1}ab$ and $[a,b,c]=[[a,b],c]$;
* $N_w(1)$ for the number of $g\in G^k$ with $w(g)=1$;
* $A=[G,G]$, $D=[A,G]$, $W=A/D$, $V=G/A$, $W_1=W/pW$ and $V_1=V/pV$;
* $\beta:V\times V\to W$ for the map induced by the commutator, and
  $\Gamma(v)(a)=[a,v]$ for the action of $V$ on $A$ modulo $D$ with values in
  $D$, with $\Gamma_t$ for its reduction modulo $p^tD$;
* $W[n]$ for the kernel of multiplication by $n$ on $W$;
* $v_p$ for the $p$-adic valuation, with $v_p(0)=\infty$.

In class three, $D$ is central, $A$ is abelian, and a triple commutator is
trilinear on $V$. A triple with an entry in $A$ is trivial. The Hall–Witt
identity becomes the Jacobi identity
$[a,b,c]+[b,c,a]+[c,a,b]=0$ in additive notation.

**Slices.** By a change of free generators, all exponent sums of $w$ are
collected in one letter $x$, so $w=x^n\cdots$ with the remaining factors
commutators. If $H\le G$ and
$\Pr(w=1\mid x\in H)\ge1/|H|$, where the other letters are uniform in $G$,
then $N_w(1)\ge|G|^{k-1}$, because the solutions with $x\in H$ alone number at
least $|H|\,|G|^{k-1}/|H|$. Every proof below chooses such an $H$. The
exponent by which a lower bound $p^{-c}$ falls short of $1$ is called its
cost.

**Support bound.** Two facts about polynomials over $\mathbb F_p$ are used
throughout.

1. A polynomial function on $\mathbb F_p^N$ that is not identically zero and
   has degree at most $c(p-1)$ is nonzero on a proportion at least $p^{-c}$ of
   $\mathbb F_p^N$. The proof is in §8.
2. Let $g_1,\dots,g_l$ have degrees at most $d_1,\dots,d_l$ and a common
   zero. Then they vanish together on a proportion at least
   $p^{-(d_1+\dots+d_l)}$. This follows from the first fact, applied to
   $\prod_i(1-g_i^{\,p-1})$, whose degree is at most $(p-1)\sum_id_i$. This
   is Warning's second theorem. Counting the solutions of a word equation in
   this way was done before for metacyclic $p$-groups by Camina, Cocke and
   Thillaisundaram (arXiv:2201.04860, Section 3).

"The support bound" means either fact. In particular $l$ cubic equations with
a common zero cost at most $p^{3l}$.

## B. Notation in the paper and here

The letters $p,n,G,A,D,W,V,\beta,m,s,r$ mean the same in both. The other
letters that differ are listed here. The letter $r$ also denotes the rank of
$D$ in §R13.0 and §R13.3, where no residual pairs remain, and other local
uses are declared where they occur.

| Paper | Here | Meaning |
|---|---|---|
| $\tau$ | t, in §§16–22 | $\min(r,d)$, where $\lvert D\rvert=p^d$ and $r=v_p(e_1)$ |
| $t$ | q or $q_W$ in §§17–22, $w_+$ in §§23–26, $t$ in §27 | $\dim p^rW/p^{r+1}W$ |
| $s$ | s | $\dim p^rV/p^{r+1}V$, which equals $\dim (p^rV)[p]$ and $\dim L$ |
| $m$ | m | $\log_p\lvert W[p^r]\rvert$. In §11 and §R13 it is $\log_p\lvert W[n]\rvert$ |
| $\omega$ | $w_{\mathrm{eff}}$ | $\log_p\lvert A/(A\cap Z(G))\rvert$ |
| $\dim W/pW$ | $w_1$ in Part II, $\rho$ in §22 | number of generators of $W$ |
| $h$ in the rank-two section | h in Part II | $\dim\Gamma(V_1)$, the codimension of $K=\ker\Gamma$ in $V_1$ |
| not used | h in §§19–22 | exponent of the second invariant factor of $\Gamma_t(V)$ |
| not used | δ in §§21–22 | 1 if $t<d$, and 0 otherwise. In §§11, 17, 26 and 27 the letter δ has other, local meanings |
| $\nu(y)$ | $p^7$ times the bound (27.2) for $R(y)$ | see section E |

A *unit* row is one in which some exponent $b_i$ or $c_j$ of
$[x,u_i]^{b_i}$ or $[x,z_j]^{c_j}$ is prime to $p$. Otherwise the row is
*divisible*. A residual pair is a factor $[u_i,v_i]^{e_i}$ without $x$, and
the pairs are ordered so that $v_p(e_1)$ is least. The residual pairs are
*absorbable* when there are none, or when $r\ge\min(v_p(n),v_p(\exp A))$.

## C. What each part uses

The argument is not circular. Each line lists the earlier results that a
section uses.

| Section | Result | Uses |
|---|---|---|
| 8 | support bound, quadratic congruences | nothing earlier |
| 11 | absorbable pairs, $D$ cyclic | 8 |
| 12 | cubic congruence | 8, 11.1 |
| 13–14 | large image of the action; class at most two | 8, 11, 12 |
| 15 | $r=0$, $D$ cyclic | 11 |
| 16 | $\Gamma_t(V)$ cyclic | 11, 15 |
| 17 | $\min(r,d)=1$ | 8, 16 |
| 18 | $p^rW=0$, $D$ cyclic | 8, 11, 14–17 |
| 19 | two sufficient conditions | 8, 11, 12, 14–18 |
| 20 | $W$ has at most two generators | 8, 11, 14–18 |
| 21 | a sufficient bound on $m$ | 8, 11–19, and an elementary argument from §20.1 |
| 22 | Theorem C | 8, 11–21 |
| R13 | absorbable pairs, $D\cong C_p^2$ | 8, 11 |
| 25.1 | $w_{\mathrm{eff}}=1$ | nothing earlier |
| 23.2, 25.2 | $r=0$, $D\cong C_p^2$ | 8, R13.8 |
| 23.3 | $p^rW=0$, $D\cong C_p^2$ | 25.1, R13.3, R13.8 |
| 23.4 | counts on the enlarged slice | 8, 17.1 |
| 24 | $W$ has two generators | 23.3, 23.4, 25.1, R13.3 |
| 26 | $w_+\in\{1,2\}$ | 23.4, 24, 25 |
| 27 | Theorem R | 23–26, R13 |

Within §22, the last subcase of §22.1 uses the shears of §§22.3 and 22.4 on
the slice $H=A$. Those two sections do not use §22.1. Section 25 is placed
after §§23 and 24, but §25.1 is self-contained and §25.2 uses only §23.2 and
Lemma N11a of §R13.8.

**Inputs from the literature.** These are the Smith normal form, Kronecker's
canonical form for pencils of matrices over a field, which lists the families
with $h=4$ and $h=3$ in §§R13.9–R13.11, and the Schwartz–Zippel bound for the
zeros of a polynomial over a finite field. Warning's second theorem is proved
above, and it contains the Chevalley–Warning statement used in §R13: if the
number of variables exceeds the sum of the degrees, a common zero forces a
second one.

Lemmas N16a and N16b in §R13.11.5 bound the weights of Boolean polynomials.
For the classification of low-weight Reed–Muller codewords, see the work of Kasami and Tokura cited below.

> T. Kasami and N. Tokura, *On the weight structure of Reed-Muller codes*,
> IEEE Transactions on Information Theory 16(6) (1970), 752–759,
> [doi:10.1109/TIT.1970.1054545](https://doi.org/10.1109/TIT.1970.1054545).

Both lemmas are proved in full in §R13.11.5, so the appendix does not rely on
that classification. We consulted only the abstract. We claim no novelty for these bounds.

**One finite computation.** The case $p=2$, $h=4$ of §R13.10 is reduced by
proof to a finite list of linear-algebra problems over $\mathbb F_2$. A
program finds the required splitting in each. The computation was carried out
by two separately written programs, which agree on every count stated in
§R13.10. The second of them is supplied as `h4p2.cpp`. The first is not
included. Section R13.10 says how to repeat the run and what output to expect.
No other step of the appendix relies on a computation. The programs
have not been formally verified. The Lean proof of the main theorem includes
this case and uses neither program.

## D. Crosswalk to the case tables of the paper

In each table the rows are taken in order, and a row may assume that the
earlier rows fail. The last column names the statement that proves the row.

**Third layer cyclic.**

| Row of the paper | Proof here |
|---|---|
| no residual pair, or $r\ge\min(v_p(n),v_p(\exp A))$ | §11, Theorem, by way of §§11.1–11.3 |
| $r=0$ | §15 |
| $\Gamma(V)$ cyclic | §16 |
| $\lvert D/p^{\tau}D\rvert=p$ | §17, with the binary case in §17.3 |
| $p^rW=0$ | §18, with the last small dimension in §18.2 |
| $\lvert W/pW\rvert\le p^2$ | §20, by way of §§20.1–20.4 |
| some $b_i$ with $i\ne1$, or some $c_j$, prime to $p$ | §22.1, Subcase 1.1 |
| $p\nmid b_1$ and some $[y,z,y]\notin pD$ | §22.1, Subcase 1.2 |
| $p\nmid b_1$, and $a^n\in D$, $[a,y]\notin pD$ for some $a\in A$, $y\in G$ | §22.1, Subcase 1.3, first alternative |
| $p\nmid b_1$, remaining groups | §22.1, Subcase 1.3, second alternative, with §§22.3 and 22.4 on $H=A$ |
| $p\Gamma(V)$ cyclic | §22.2, the case $h=1$, with §§19.2 and 19.4 |
| all remaining words | §§22.2–22.4, the case $h\ge2$, with §21 |

**Third layer $C_p\times C_p$.**

| Row of the paper | Proof here |
|---|---|
| $\omega=1$ | §25.1 |
| $p\nmid n$ | the shift in §R13.0 for absorbable pairs, which include every word with $p\nmid n$ |
| absorbable, $\lvert W[n]\rvert\ge p^4$ | Theorem N4 |
| absorbable, $\omega=2$, $\lvert W[n]\rvert\le p^3$ | Lemma N3 and Theorem N4, §R13.3 |
| absorbable, $\omega=3$, $\lvert W[n]\rvert=p^3$ | Corollary N17; its cases are listed below |
| $r=0$ | §25.2, with the slice count of §23.2 |
| $p^rW=0$, $m\ge4$ | §23.3 |
| $p^rW=0$, $m\in\{2,3\}$ | §23.3 |
| some $b_i$ or $c_j$ prime to $p$ | §27.1. Its hypothesis $m+s\ge4$ holds, since $m\ge\omega\ge2$, and $p^rW\ne0$ forces $s\ge2$ |
| $m+s\ge10$ | the count $p^{m+s-10}$ in §27.5 |
| $\dim W/pW=2$ | §24, by way of Corollary 24.2a |
| $t=1$, $m+s\ge6$ | Corollary 23.4a, part 1 |
| $t=1$, $(m,s)=(3,2)$ | §§26.1 and 26.3 |
| $t=2$, $m+s\ge7$ | Corollary 23.4a, part 2 |
| $t=2$, $(m,s)=(3,3)$ | §§26.1 and 26.3 |
| $(t,s)=(3,3)$, $(4,4)$, $(5,4)$ | §27.3 |
| $(t,s)=(3,4)$, $(3,5)$, $(3,6)$ | §27.4 and the implication (27.2) |
| $(t,s)=(4,5)$ | §27.4 and the implication (27.2); this includes $p=2$ |

**The row $\omega=3$, $\lvert W[n]\rvert=p^3$.** Here
$h=\dim\Gamma(V_1)$ is between $1$ and $6$. For a nonzero linear form $\chi$
on $D$, let $d(\chi)$ be the dimension of $\chi\circ\Gamma(V_1)$.

| Case | Primes | Proof here |
|---|---|---|
| $h\in\{1,2,5,6\}$, or some $d(\chi)\le1$ | all | Theorem N8, §R13.5 |
| $h=4$ | $p\ge3$ | Theorem N12, §R13.9 |
| $h=4$ | $p=2$ | Theorem N13, §R13.10, with the finite computation |
| $h=3$, pencil families 1–5 | all | Theorem N15, §R13.11.2 |
| $h=3$, family 6, $\beta(V_1,K)\ne0$ | all | Theorem N15, §R13.11.2 |
| $h=3$, family 6, $\beta(V_1,K)=0$ | $p\ge5$ | Lemma N14a and Theorem N14 |
| $h=3$, family 6, $\beta(V_1,K)=0$ | $p=3$ | Proposition N8c, §R13.5 |
| $h=3$, family 6, $\beta(V_1,K)=0$ | $p=2$ | Lemma N14a and Theorem N16 |

## E. Why the rows are exhaustive

**Cyclic layer.** If $D=1$, the kernel argument recalled in §14 applies.
Otherwise the first two rows leave $1\le r<\min(v_p(n),v_p(\exp A))$. The next
four rows leave exactly the hypotheses displayed in §22.0. A unit row there is
one of the three subcases of §22.1. A divisible row has $h=1$ or $h\ge2$, and
both are treated in §22.2 and after. This proves Theorem C.

**Rank-two layer.** The value $\omega=0$ would make $A$ central and $D$
trivial, so $\omega\ge1$, and $\omega=1$ is the first row. Let $\omega\ge2$.
If $p\nmid n$, the second row applies. If $p\mid n$ and the pairs are
absorbable, then $\lvert W[n]\rvert\ge\lvert W[p]\rvert=\lvert W/pW\rvert\ge
p^{\omega}$. So either $\lvert W[n]\rvert\ge p^4$, or $\omega=2$, or
$\omega=3$ and $\lvert W[n]\rvert=p^3$. The row $r=0$ is next. In the
remaining range $1\le r<\min(v_p(n),v_p(\exp A))$ we have

$$m\ge\dim W/pW\ge\omega\ge2 .$$

This covers $p^rW=0$. Now suppose $p^rW\ne0$, the row is divisible,
$m+s\le9$ and $\dim W/pW\ge3$. Then $m\ge3$, and

$$1\le t\le\dim W/pW\le m,\qquad t\le\tfrac12s(s-1),$$

because $\beta_+:\Lambda^2L\to P$ is onto. If $t=1$, then $s\ge2$, and
$(m,s)=(3,2)$ or $m+s\ge6$. If $t=2$, then $s\ge3$, and $(m,s)=(3,3)$ or
$m+s\ge7$. If $t\ge3$, then $m\ge t$ and $m+s\le9$ leave $3\le s\le6$ for
$t=3$, $s\in\{4,5\}$ for $t=4$, and $s=4$ for $t=5$. For $t\ge6$ we would
have $s\ge4$ and $m+s\ge10$. These are the last rows of the table.

**The weight criterion of the paper.** Section 5.4 of the paper uses, in its
display (5), a function
$\nu:L\to\mathbb Z_{\ge0}$ such that each $y$ with $\nu(y)\ne0$ is nonzero and
lies outside a hyperplane $S$ with

$$\nu(y)\le p^{m+s+3-d(S)}\ \text{ if }\rho(y)=t,\qquad
\nu(y)\le(p^2-1)p^{m+s-d(S)}\ \text{ if }\rho(y)=t-1,$$

where $d(S)=\dim\beta_+(\Lambda^2S)$. It asserts that the theorem holds, for a
divisible row, once $\sum_y\nu(y)\ge p^{s+7}$. This is a consequence of (27.2).
For $y$ in $L$ put
$R(y)=\lvert H\rvert\Pr(w=1\mid u_1\mapsto y,\ x\in H)$. If $\nu(y)\ne0$, then (27.2)
for the hyperplane $S$ says that $R(y)\ge p^{-7}\nu(y)$, since

$$p^{m+s-4-d}=p^{-7}p^{m+s+3-d},\qquad
(1-p^{-2})p^{m+s-5-d}=p^{-7}(p^2-1)p^{m+s-d}.$$

If $\nu(y)=0$, the same inequality is trivial. The image of $u_1$ in $L$ is
uniform, and $\lvert L\rvert=p^s$, so

$$\lvert H\rvert\Pr(w=1\mid x\in H)=p^{-s}\sum_{y\in L}R(y)\ge
p^{-s-7}\sum_{y\in L}\nu(y)\ge1 .$$

This is the slice inequality with the subgroup $H$ of §27. The converse is
neither claimed nor used.

# Part I. The third layer is cyclic

## 8. Quadratic congruences and the support bound

Let F be an integer polynomial of degree at most two in N variables with
F(0) = 0. For independent uniform coordinates modulo p^m,

    Pr(F = 0 mod p^m) ≥ p^(−2m).

Here and below m = 0 is automatic. Over the field of p elements, a
nonzero polynomial function of degree at most r(p−1) has support of
size at least p^(N−r). To see this, reduce each exponent to at most p−1
using X^p = X, then successively take the leading coefficient in each
variable. If the leading exponents are b₁,…,b_N, the univariate root
bound gives at least ∏(p−b_i) points by lifting in reverse order.
Each factor is at least p^(1−b_i/(p−1)) by concavity of the logarithm,
and ∑ b_i ≤ r(p−1). Applying this to 1−F^(p−1) proves m = 1.

Induct for m ≥ 2. If a zero modulo p has a nonzero partial derivative
F_i, apply the support bound to (1−F^(p−1)) F_i^(p−1). At least a
fraction p^(−3) are zeros with that derivative nonzero. At each further
digit exactly a fraction 1/p of their lifts remain zeros, by the linear
term in the digit expansion. The cost exponent m+2 is at most 2m.

Otherwise the origin is singular, so the linear coefficients vanish
modulo p. All zeros lie in the kernel of the gradient of the homogeneous
quadratic part. On this kernel the polar form vanishes, so the quadratic
is additive there, also at p = 2. Its zeros thus form a linear space of
codimension at most two by the m = 1 estimate. Lift a basis adapted to
this space to an invertible change of coordinates modulo p^m. Require
the complementary coordinates to be multiples of p, at cost at most p².
After this substitution all coefficients are divisible by p. Indeed
the remaining homogeneous quadratic vanishes on the space, so testing
basis vectors and their pairwise sums kills all its coefficients. Divide
by p and apply induction to the new polynomial. The free coordinates and
the divided complementary coordinates are uniform modulo p^(m−1).
This proves the estimate for every prime.

## 11. Arbitrary arity when the power absorbs the residual pairs

**Theorem.** Let G be a finite group of class at most three with cyclic
D = [G′,G]. Write A = G′ and concentrate the exponent sums of a k-letter
word into xⁿ by a free automorphism. Suppose every commutator
coefficient on the other letters, modulo weight three, is divisible by
gcd(n, exp A). Then the word takes value 1 on at least |G|^(k−1) tuples.
There is no restriction on k, the x-row, the prime, or any triple.
In particular this includes every word with no residual pairs, even
when the surviving triples use arbitrarily many letters repeatedly.

### 11.1. A scalar count with variables occurring linearly

For independent uniform vectors z,X modulo p^s consider

    F(z,X) = C(z) + Σ X_i (a_i + L_i(z)),

where C is an integral homogeneous cubic and the L_i are homogeneous
linear. Either list can be empty. Then

    Pr(F = 0 mod p^s) ≥ p^(−3s).                                   (11.1)

Here and below we distinguish a formal coefficient from the function
it induces on the prime field. Use the support estimate proved in §8.
The case s = 0 is immediate. For s = 1 apply that estimate to
1−F^(p−1), nonzero at the origin. Induct for s ≥ 2.

If some affine coefficient of X_i is nonzero modulo p, at least a
fraction 1−1/p of z make it a unit. Solving for X_i then gives at
least p^(−s−1). Otherwise the reduction is the homogeneous cubic C.
If a zero has a nonzero partial derivative C_j, the function
(1−C^(p−1)) C_j^(p−1) has support of density at least p^(−5).
Each further digit lifts with probability 1/p, by expanding in that
coordinate. Thus the density is at least p^(−s−4), sufficient for s ≥ 2.

It remains that all zeros of C over the prime field are singular.
They form a subspace Z. Indeed homogeneity gives closure under scaling,
and for a cubic the exact identity

    C(u+v) = C(u) + C(v) + dC(u)[v] + dC(v)[u]

gives closure under addition. The s = 1 count gives codimension at
most three. In coordinates adapted to Z, the restriction of C to Z
vanishes even as a formal polynomial. For basis vectors in Z, evaluation
at e_i kills the pure cubes, dC(e_i)[e_j] kills each coefficient of
z_i² z_j for i ≠ j, and

    dC(e_i+e_j)[e_k] − dC(e_i)[e_k] − dC(e_j)[e_k]

kills the coefficient with three distinct indices. This works also at
2 and 3. Lift the basis to an invertible change modulo p^s and require
the complementary coordinates to be multiples of p. This costs at
most p³. Substitute p times a fresh variable for each of them and
divide the whole polynomial by p. The result has the same form, with
independent uniform coordinates modulo p^(s−1). Induction proves (11.1).

### 11.2. The group equation

It suffices to work on each Sylow subgroup, denoted again by G,
with prime p. Put W = A/D and V = G/A. Restrict x to A. On the slice
each triple containing x vanishes and the commutators with x are
central. Write the product of residual pairs as Rⁿ, taking R to be a
product of commutator powers, by solving n q_ij ≡ e_ij modulo exp A.
This is possible by the hypothesis and exact since A is abelian.
For each fixed tuple z of other letters make the translation x ↦ x R⁻¹.
The power cancels the residual pairs. Each change to an x-commutator
is a product of triples. The resulting equation is

    xⁿ ∏ [x,z_i]^(b_i) T(z) = 1,

with T a product of triples. Require x in the subgroup

    E = {a in A : aⁿ ∈ D}.

Its order is |D| |W[n]|, writing W[n] for the kernel of multiplication
by n. Write |D| = p^d, t = min(d,v_p(n)), with v_p(0) = ∞, and
|W[n]| = p^m. For uniform x in E the expression lies in D. We count it
first in D/Dⁿ of order p^t. Multiplying x by a fresh uniform element
of D then fills Dⁿ uniformly and preserves the distribution of x.
Consequently we need density at least

    |Dⁿ| / |E| = p^(−t−m)                                          (11.2)

in D/Dⁿ. This includes t = 0 without further work.

Suppose t ≥ 1. Identify the cyclic target D/Dⁿ with Z/p^t additively.
The maps on E from the power and on E × V from each commutator are
linear and bilinear respectively. The triples are trilinear on V.
Choose generator coordinates for E and V and sample each coefficient
independently modulo p^t. This samples their quotients by p^t multiples
uniformly, which suffices for the equation. Thus it has exactly the form
in §11.1, with X the coordinates of x in E.

### 11.3. When the cost 3t is too large

Let P be the image of V in Hom(W,D/Dⁿ) via v ↦ (aD ↦ [a,v] mod Dⁿ).
Then |P| ≤ |W[p^t]| ≤ p^m by cyclic factor decomposition. The values
generate D/Dⁿ, so P has a cyclic direct factor of order p^t. Write
P = ⟨δ⟩ ⊕ P₀ with δ of that order and exp P₀ = p^b, taking b = 0
for the trivial factor. In particular m ≥ t+b and 0 ≤ b ≤ t.

Lift δ to y in V and let U be the inverse image of P₀. For each
letter sample v_i = s_i y + u_i with independent s_i modulo p^t and
u_i uniform in U. The cosets of U are sampled once each. For u_i use
generator coordinates modulo p^t as before. In the resulting homogeneous
cubic C there are no terms involving just the s_i, since all such
arguments are multiples of y. Every term with at least two U arguments
is divisible by p^(t−b). An outer U argument has this property by the
definition of P₀, and Jacobi puts one there if both are inner.

If all coefficients of F are divisible by p^(t−b), divide and use
(11.1) at precision b. The cost exponent 3b is at most 2t+b ≤ t+m.
Otherwise divide by the largest common p-power p^a, where a < t−b.
If an affine coefficient of some X_i now survives modulo p, solve as
in §11.1 with cost exponent at most t−a+1 ≤ t+m.

In the remaining case the reduction is linear in the U coordinates,
with at least one formally nonzero homogeneous quadratic coefficient
in the s_i. This coefficient is nonzero as a function even at 2,
by testing basis vectors and their pairwise sums. By §8 its support
has density at least p^(−2). On this support, after fixing all other
coordinates, the equation modulo p is affine in the chosen U coordinate
with unit slope. Each further digit lifts uniquely. This gives cost
exponent at most t−a+2 ≤ t+m when m ≥ 2. If m = 1 then t = 1, b = 0
and a = 0. The equation is already homogeneous linear in U for each
fixed s, with the X terms zero. It costs at most p.

Thus (11.2) always holds. The x translations and restrictions give at
least one solution on average in A for each tuple of the other letters,
as required. In particular the proof does not require a pointwise bound
at a fixed letter. When a residual coefficient fails the divisibility
test the translation by R may not exist. Those pairs are treated in §§15–22.

## 12. A cubic congruence with arbitrary lower terms

**Lemma.** For an integral polynomial F of degree at most three with
F(0) = 0, the density of zeros on independent uniform inputs modulo p^s
is at least p^(−3s−ε), where ε = 1 if p = 2 and s ≥ 2, and ε = 0
otherwise. It suffices that F(0) vanish modulo p^s, by changing its
constant.

**Proof.** Use the field support estimate of §8 on 1−F^(p−1) at s = 1,
with s = 0 automatic. Induct for s ≥ 2. If some zero modulo p is smooth
(has a nonzero formal partial derivative), the indicator formed by
multiplying by the (p−1)-st power of that derivative has density at
least p^(−5). Lifting this coordinate one digit at a time gives density
at least p^(−s−4), sufficient. Otherwise all zeros modulo p are singular.
At the origin this removes the linear part, so write the reduction as
Q+C in homogeneous degrees two and three.

On any linear subspace of zeros the restriction vanishes formally.
Indeed Euler's identity at a zero gives 2Q+3C = 0 there and Q+C = 0,
so each part vanishes as a function. Basis vectors and their sums
then kill all coefficients of Q restricted to the subspace. Thus C
has zero differential in subspace directions there. The coefficient
tests of §11.1 kill its formal restriction, including at 2 and 3.
If the subspace has codimension at most three, scale its complementary
coordinates by p and divide the polynomial by p as in §11.1. This
costs at most p³ and induction suffices.

For odd p every line through two distinct zeros vanishes identically
since its restriction has two double roots. The zero set contains 0,
so scaling and midpoints make it a subspace, of codimension at most
three by the field count. It remains to treat p = 2.

### 12.1. Binary singular zeros

All statements in this subsection are over the binary field. At any
zero we may translate it to the origin to analyze the reduction. In the
translated coordinates again write F = Q+C, and let B be the alternating
polar form of Q. For zeros u,v we have F(u+v) = B(u,v) by the cubic
identity of §11.1 and vanishing of both derivatives of F. If the zero
set is affine, it is a subspace through the original origin and we are
done. Otherwise there are zeros e,f with B(e,f) = 1. Use coordinates
ae+bf+t where t is orthogonal to e,f for B. The formal polynomial is

    F = ab(1+a+b+R(t)) + J(t),                                   (12.1)

with R linear. Indeed evaluation and differentiation at e,f fix the
pure a,b terms as displayed and kill a²t,b²t. For v orthogonal to e
we have F(v+e)+F(v) = dC(v)[e]. This difference cannot be one, since
then one endpoint is a singular zero and the same formula applied
there gives zero. Taking v=t shows the coefficient of a times a
quadratic in t vanishes as a function, hence formally by homogeneity.
The argument for b is identical.

Every zero has R(t)=0. In fact if R(t)=1, the ab term vanishes as a
function of a,b and J(t)=0 would make (0,1,t) a smooth zero. On ker R
one may choose ab=J(t) for every t. Singularity in t directions along
ker R now gives zero differential of J restricted to ker R everywhere.
Consequently its binary function has degree at most two. In coordinates
on ker R each squarefree cubic coefficient would appear as a squarefree
quadratic in a partial derivative and must vanish.

If the Hessian at some zero has rank at most two, use that zero as
the translated origin. Its Hessian is B. The plane e,f already has
rank two, so the quadratic part on its orthogonal complement has zero
polar form. Thus on ker R the function J is linear. Indeed the
squarefree quadratic coefficients of its formal quadratic part are
zero, and the coefficients of t_i² t_j for i ≠ j in its cubic part
vanish by evaluating the derivative in direction j at basis vector i.
Take the coordinates (a₀,b₀,t₀) of the **original** origin. The affine
conditions R(t)=0, a=a₀, J(t)=a₀ b on ker R give an affine space of
zeros through that point of codimension at most three. Returning to
original coordinates gives exactly the subspace needed for induction.

### 12.2. When every zero has Hessian rank at least four

Use (12.1) at the original origin and restrict to R=0, losing at
most a factor two. Choose binary coordinates on this subspace and
lift its basis to integral vectors. On binary representatives the
integer evaluation has a multilinear polynomial of degree at most
three, whose cubic coefficients are all even since its first bit
has degree at most two. Its second bit has degree at most four over
the binary field. To see this, write each coefficient modulo four
in its two bits. The second bit of the sum is the sum of second bits
plus the pairwise products of the first-bit summands, by the parity
of the binomial coefficient counting pairs of ones. Thus the indicator
that both bits vanish has degree at most six and is one at the origin.
The support bound gives a fraction at least 2^(−7) of all parity
classes with F zero modulo four. Singularity makes this independent
of the lift of each such class.

For s=2 this suffices. For s≥3, in a retained class z the integral
polynomial F(z+2v)/4 reduces to a quadratic with polar form the Hessian
of F at z, by expansion. Its rank is at least four. Its zero density
is at least 1/4 by support once it has a zero. A nonsingular polar
plane gives a nonconstant binary function on each coset, so it does
have a zero. At most 1/16 of the inputs are singular by the affine
gradient equations. The smooth zeros therefore have density at least
1/8. Further digits cost a factor 2^(s−3). The total exponent s+7
is at most 3s+1. This proves the lemma.

## Statement proved in §§13–14

**Theorem.** Let G be a finite p-group of class three with cyclic
D = [G′,G] of order p^d. Put A = G′, W = A/D, V = G/A. Write

    Γ₁ : V → Hom(W,D/D^p),     Γ₁(v)(aD) = [a,v] mod D^p.

If the dimension l of its image over the prime field is at least five,
then for every k ≥ 1 and every word w on k letters,

    #{g ∈ G^k : w(g) = 1} ≥ |G|^(k−1).

There is no condition on exponents or residual commutator coefficients.
The argument bounds the contribution from x in A after concentrating
the exponent sums into xⁿ. It works separately on each Sylow subgroup.
Class at most two is covered by the kernel argument in §14 with D
trivial. Later sections use from here the estimate of §12, that kernel
argument, and the counting set-up of §14.1.

## 13. Counting the first endpoints

Let C be an integral homogeneous cubic on independent uniform generator
coordinates, vanishing on each coordinate axis. This includes a product
of triples with no fixed arguments. Let K₀ be any subspace of codimension
at least five in the reduction of this coordinate space modulo p. Then

    Pr(C = 0 mod p^t and input mod p outside K₀)
      ≥ p^(−3) for t=1, and ≥ p^(−t−3) for t≥2.                  (13.1)

Here is the small gain over the elementary support bound that allows
the exclusion of K₀. Let Z be the field zeros of C and μ their density.
If Z is proper, some coordinate vector u fails to preserve Z by
translation. Both 0 and u are zeros. The difference of the two
translated indicators has degree at most 3(p−1)−1. The proof of §8
gives density at least 2p^(−3) for its support. Indeed the product of
the univariate factors p−b_i with fixed sum of exponents is minimized
by concentrating them up to p−1, by moving units from a smaller
positive exponent to a larger unsaturated one. With this degree budget
one gets at least 2p^(−3) after normalization. The intersection of
the two zero sets has density at least p^(−5), by applying support
to the joint zero indicator for C(v) and C(v+u)−C(v), of degrees at
most three and two and both zero at 0. The symmetric difference has
density twice μ minus twice this intersection density. Hence

    μ ≥ p^(−3) + p^(−5).

The same bound is immediate for the full space. This gives t=1.

For higher precision divide out any common p-power in the coefficients,
stopping if the equation is automatic. For a primitive cubic at least
one field zero is smooth. Otherwise §11.1 gives a linear zero space
containing the axes, and formal vanishing on it contradicts primitivity.

If some singular zero u has dC(v)[u] nonzero as a polynomial in v,
consider lines parallel to u. On them

    C(v+su) = C(v) + s dC(v)[u].

The slope is nonzero on at least a fraction p^(−2) by support and
the formal quadratic test. Each such line gives one smooth zero. The
smooth density is at least p^(−3). Otherwise every singular zero u
acts by translation preserving C formally, hence also its derivatives.
Singular zeros then form a subspace. If its codimension is at most
three, a smooth zero and its translates give smooth density at least
p^(−3). If the codimension is at least four, smooth density is at least
p^(−3)+p^(−5)−p^(−4) by the preceding estimate. In each case removing
K₀ leaves smooth density at least p^(−4). Lift at most t−1 further
digits. This proves (13.1).

## 14. Combining the two counts

Concentrate exponent sums and put the residual alternating form in
Smith form on the other letters. Take x uniform in A.
We need probability at least 1/|A| on this slice. The collected word is

    xⁿ ∏ [x,z_i]^(b_i) ∏ [u_i,v_i]^(e_i) T(z),

where z comprises both endpoints of the pairs and all spare letters.
Take X to consist of the u_i and all spare letters, Y of the v_i.
Write β(u,v)=[u,v]D. The equation in W is

    n x̄ + Σ e_i β(u_i,v_i) = 0.                                  (14.1)

For fixed X this is a homomorphism in x,Y. For class two this proves
the result directly. For class three let K=ker Γ₁ in V. Use its full
preimage for restrictions in G. We may assume p divides n by §11.

### 14.1. All residual pairs divisible by p

By §11 we need only treat r=min v_p(e_i) strictly below v_p(n) and
v_p(exp A). Put t=min(r,d), so t≥1, and m=log_p |W[p^r]|. Since
Γ₁(V) has dimension l, W has at least l cyclic factors of order at
least p^d. Indeed the smaller factors map into pD under every map to D.
Thus m≥lt≥5t.

Choose a pair of valuation r and require its first endpoint outside K.
Require also T(X,1)=1 modulo D^(p^t), where 1 sets all Y to identity.
These two requirements together cost exponent at most 3 at t=1 or
t+3 at t≥2 by (13.1). Use generator coordinates of V for X, independently
modulo p^t. This samples the relevant quotient uniformly since triples
are trilinear and membership in K depends only on reduction modulo p.
The inverse image of the forbidden K in the coordinates has codimension
l and every axis gives a commuting tuple.

For each retained X impose (14.1), at cost at most |p^r W|. On the
kernel in A × V^#Y the factor xⁿ ∏ [u_i,v_i]^(e_i) modulo D^(p^t)
is a homomorphism into D/D^(p^t). Changes of lift and corrections for
multiplication of v_i are e_i-th powers in D. The x-row is at most
bilinear and the triples have degree at most three. Thus the whole
equation in this cyclic target is an integral polynomial of degree at
most three on generator coordinates of the kernel, with constant zero
modulo p^t by the test on X. These maps factor through reduction by
p^t multiples of the kernel. Apply §12 at cost exponent 3t+ε.

Finally, multiplying the chosen second endpoint by a fresh uniform
element of A fills D^(p^t) uniformly, since the first endpoint outside
K gives [A,u_i]=D. This preserves the sampling and all previous conditions.
The exponent available for the two scalar counts is

    log_p (|A| / (|p^r W| |D^(p^t)|)) = m+t ≥ 6t.

At t=1 the counts cost 3+3=6. At t≥2 they cost at most
(t+3)+(3t+1)=4t+4≤6t. This handles arbitrarily many pairs together.

### 14.2. At least one unit pair

Let j count the pairs with p not dividing e_i. Write S for the event
that both endpoints of all j such pairs lie in K. Its probability is
p^(−2lj). We show that the complement contributes at least
(1−Pr(S))/|A| and that S contributes at least Pr(S)/|A|.

On the complement an A-shift of the partner of an endpoint outside K
fills D, preserving all cosets. It suffices to prove

    Pr((14.1) and not S) ≥ (1−Pr(S))/|W|.                         (14.2)

Expand the indicator of (14.1) in characters of W. Each power average
is zero or one. Each unrestricted pair average is nonnegative because
averaging its bicharacter in the second variable leaves the indicator
of its radical. For a unit pair with bicharacter B on V, its average
with both K indicators inserted is at most the unrestricted average.
Indeed, putting h=|V:K|, this weighted average is

    |{u in K : B(u,K)=1}| / (h |V|).

Mapping this set by u ↦ B(u,·) to the characters of V/K gives at most
h images and kernel contained in the full radical. Thus subtracting
the product of the restricted averages from the unrestricted product
is nonnegative character by character. The trivial character alone
gives (14.2).

Conditional on S all letters are independent on their prescribed
subgroups. Put B₀={aD in W : [a,G] ⊆ D^p}. Its index in W is p^l
by transpose rank modulo p. All summands of (14.1) now lie in B₀.
For the unit pairs this follows by Jacobi with two K inputs. For
the other terms use pW ⊆ B₀. Hence for every fixed X the kernel in
x,Y costs at most |B₀|.

If d≥2 require the first endpoint of a chosen unit pair to satisfy
[A,u_i]=D^p. Among inputs in K the forbidden subgroup has codimension
at least l modulo p. Indeed Γ₂ on K has values in maps to D^p/D^(p²),
and evaluating on pV alone realizes the l directions of Γ₁ by taking
p-th powers. For d=1 no such restriction is needed. Require T(X,1)
zero modulo D^p. By (13.1) at t=1 the combined cost is at most p³,
using coordinates of K for the unit endpoints. Without a forbidden
subgroup the ordinary support estimate suffices.

On the kernel of (14.1) the power and pair part modulo D^p is again
a homomorphism into D/D^p. For unit pairs the chosen first endpoint
is in K, so lift changes are killed. The correction [u_i,v_i,v_i′]
is killed because v_i′ is in K. For other pairs divisibility by p
suffices. As in §14.1 the remaining equation on this kernel has degree
at most three, zero constant, and costs at most p³. Shifting the
selected second endpoint by A fills D^p, trivial if d=1. The available
ratio is |A|/(|B₀| |D^p|)=p^(l+1)≥p⁶. This proves the conditional
bound and completes the proof.

## 15. A coefficient prime to p

**Theorem.** Let G be a finite p-group of nilpotency class at most
three, A=G′, D=[A,G], V=G/A and W=A/D. Suppose D is cyclic. Concentrate
the exponent sums of an arbitrary k-letter word into xⁿ. If the
alternating commutator matrix on the other letters has positive rank
modulo p, then the identity fibre has size at least |G|^(k−1).
There is no lower bound on the rank of the conjugation action.
More generally the proof needs only a fraction at least 1/p of
y in G with [A,y]=D, even if D is noncyclic.

**Reduction.** Free basis changes preserve uniform tuples. Collect modulo
weight three and apply integral alternating Smith form on the letters
other than x. In each pair apply a determinant-one integral
basis change to put the x-row into its first coordinate by the Euclidean
algorithm. These changes lift to Nielsen moves and preserve the pair
coefficient modulo weight three. Thus

    w = xⁿ ∏ [x,u_i]^(b_i) ∏ [u_i,v_i]^(e_i) T(x,u,v),

where u also includes spare letters, p does not divide e₁ and T
is a product of triples. A is abelian and D central. Triples depend
only on V in every variable. If p does not divide n, restricting x
to A suffices. For fixed other letters the x factor is an endomorphism
of A acting as multiplication by n on W and D, so bijective.

**The count when p divides n, including n=0.** The trivial group is
immediate. Take any cyclic subgroup C of order p in V, which exists
since a nontrivial nilpotent group has nontrivial abelianization.
Let H be its full preimage. Sample x uniformly in H. Then xⁿ belongs
to A. Modulo D the elements of H commute with one another because the
commutator pairing β on V is alternating and C is cyclic. In particular

    H → W,    x ↦ xⁿ D

is a homomorphism, including at p=2. For every fixed u the equation
modulo D is the kernel condition of a homomorphism

    H × G^(number of pairs) → W,
    (x,v) ↦ xⁿ D + Σ b_i β(xA,u_i A) + Σ e_i β(u_i A,v_i A).

Consequently it holds with probability at least 1/|W|. Here it matters
that no second endpoint v_i occurs in the x-row. No splitting of H
or lifting of a chosen generator to an element of order p is needed.

Keep u₁ with [A,u₁]=D. For cyclic D≠1 the excluded values form the
kernel of the nonzero homomorphism G → Hom(A,D/D^p) induced by
conjugation, since the commutator values generate D. Thus the retained
fraction ρ is at least 1−1/p, and it is 1 for D=1.
After imposing the kernel condition replace v₁ by v₁a with a fresh
uniform a in A. This preserves the conditional distribution. The
word changes by [u₁,a]^(e₁) alone, uniform in D, as [A,A]=1 and
p does not divide e₁. Therefore

    Pr(w=1) ≥ (|H|/|G|) ρ / (|W| |D|) = pρ / |G|.

This proves the theorem. More generally one can replace p by the order
of any cyclic C≤V annihilated by n and use the same argument when
|C|ρ≥1. In particular no estimate on the event that every unit endpoint
acts trivially modulo D^p is needed.

## Setup for §§16–22 when no residual coefficient is a unit

Let G be a finite p-group of class three, A=G′, D=[A,G] cyclic of
order p^d, V=G/A and W=A/D. Work with [a,b]=a⁻¹b⁻¹ab. Use additive
notation for abelian groups when computing maps. By §§11 and 15 we
can concentrate the exponent sums in x and assume a collected word

    xⁿ ∏ [x,u_i]^(b_i) ∏ [u_i,v_i]^(e_i) T(x,u,v),

where the u include spares, T is a product of triples and

    1 ≤ r = v_p(e₁) = min_i v_p(e_i) < min(v_p(n),v_p(exp A)).

Write t=min(r,d), D_t=D/D^(p^t), A_t=A/D^(p^t),
E=(p^r A+D)/D^(p^t) inside A_t and m=log_p |W[p^r]|.
Thus |E|=|p^r W| p^t. Write

    Γ_t : V → Hom(W,D_t),     Γ_t(v)(aD) = [a,v] mod D^(p^t),
    β : V × V → W,            β(u,v) = [u,v]D.

These maps are induced by commutation using arbitrary lifts.
The pairing c(u,v)=[u,v]^(p^r) in A_t is alternating and biadditive
on V. Indeed changes of lift and commutator product corrections lie
in D before taking the power, and p^r kills D_t. Triple commutators
are trilinear on V. Two arguments from ker Γ_t kill a triple in D_t
by Jacobi. The values of Γ_t generate D_t, so some value has order
p^t. In particular m≥t, since W has a factor of order at least p^d.

## 16. Cyclic image at the required precision

**Theorem.** If Γ_t(V) is cyclic then the word has at least |G|^(k−1)
solutions. This uses cyclicity at precision t, not merely rank one
modulo p when t>1. In particular the result holds for all words on
class-three groups with D cyclic and G/C_G(A) cyclic, by §§11 and 15
and Sylow decomposition.

**Proof.** Restrict x to A. Keep y=u₁ with Γ₁(y)≠0, of fraction
1−1/p. Then [A,y]=D and Γ_t(y) generates the cyclic image of order
p^t. Write U=ker Γ_t. In V, conditional on y, write

    v₁=s₁ y+w₁,    u_i=a_i y+z_i,    v_i=s_i y+w_i   (i≥2),

with only u_i for spares. Sample each scalar independently modulo p^t
and each tail z_i,w_i uniformly in U. For each fixed scalar tuple
this samples the cosets uniformly, with no splitting assumption.

Work first modulo D^(p^t). The x-row depends only on x and the
scalars once y is fixed. Triples involving x disappear. Every other
triple is a linear combination of g(z_i),g(w_i), where g(z)=[z,y,y]
in D_t. Indeed two tails kill the triple, as do three y arguments,
and a single tail gives g up to sign or zero.

Write e_i=p^r f_i, so f₁ is a unit. The pair sum in A_t is

    f₁ c(y,w₁) + Σ_{i≥2} f_i (c(z_i,w_i) + c(y,a_i w_i−s_i z_i)).

For each further pair choose an integer h_i with f₁h_i≡f_i modulo
exp A. Replace w₁ by the new coordinate

    w₁′ = w₁ + Σ_{i≥2} h_i (a_i w_i−s_i z_i).

This triangular bijection absorbs all mixed y terms into f₁ c(y,w₁′).
The triples are still linear combinations of the same g on the new
tails, now including w₁′. In each further pair apply a determinant-one
integer basis change of its two tails to put that pair's g coefficient
row wholly on the second tail. This preserves c(z_i,w_i) and uniform
independence since the inverse matrix is integral.

Fix the new first tails of these further pairs. The remaining equation
in x, w₁′, all other second tails and the spare tails is a homomorphism
into E. There is no constant term. Its kernel costs at most |E|.
Return to the original coordinates. Multiplication of v₁ by an
independent uniform element of A now fills D^(p^t) uniformly by
[A,y]=D and v_p(e₁)=r. It preserves all V coordinates and the x-row.
The conditional probability on x in A is therefore at least

    (1−1/p) / (|E| |D^(p^t)|) = (1−1/p) p^m / |A| ≥ 1/|A|.

This proves the theorem.

## 17. One central digit at every rank

**Theorem.** If t=1 in the setup above, the Amit bound holds in every
arity. Thus every finite group of class at most three for which each
Sylow subgroup has third lower central subgroup of order at most p
(for its own prime p) satisfies the Amit conjecture. More generally,
for arbitrary cyclic D a counterexample on this Sylow subgroup must
have d≥2, r≥2 and noncyclic Γ_t(V).

Assume from now on that t=1 and ℓ=dim Γ₁(V)≥2, by §16.
In particular m≥2. Put

    K=ker Γ₁,    s=dim ((p^r V)[p]),    q=dim (p^r W / p^(r+1) W).

These are dimensions over the prime field. Thus s and q count cyclic
factors of V and W respectively of order strictly above p^r. Multiplying
β by p^r and reducing modulo p^(r+1)W gives a surjective map from
the exterior square of

    L=V/(pV+V[p^r])

to P=p^r W/p^(r+1) W, since commutators generate W. In particular
dim L=s and q≤s(s−1)/2. If d>1 then r=1 and q≥ℓ, since the short
factors of W have trivial evaluation modulo pD. Here and below pD
denotes D^p.

### 17.1. An enlarged domain and two ways to count

Take H to be the preimage in G of Ω=(p^r V)[p]. Its order is |A|p^s.
Sample x uniformly in H. In A₁ the power xⁿ is a homomorphism into E.
Indeed x^p belongs to A and p^(r+1) divides n. Modulo pD, H centralizes
A, so H has class at most two there and [h,h′]^p=[h^p,h′]=1 for
h,h′ in H. Since p divides the binomial coefficient n(n−1)/2, the
power is multiplicative, including at two. Every triple with one
H entry vanishes modulo pD by trilinearity and Ω⊆pV. Thus the x-row
is biadditive in x and each first letter with values in E, the latter
because β(Ω,V)⊆p^r W. For the other letters the pair contributions
are biadditive in V and the triples trilinear. Write y=u₁.

If d>1, require y outside K. At the end the original second letter
v₁ can be multiplied by a uniform element of A to fill pD as in §16.
If d=1 neither step is needed. The required probability for the
equation in E, **including** any selection of y, is consequently

    |pD| / |H| = 1 / (|p^r W| p^(m+s+1)).                        (17.1)

Use the field estimate of §8 throughout. Simultaneous polynomial
equations of total degree sum h over the prime field with a common
zero have solution density at least p^(−h). Apply the support bound
to the product of their zero indicators.

**Two scalar counts.** First require the pure triple product on the
first letters (including spares) to vanish in D₁. This costs at most
p³. Even with y fixed the polynomial has a zero at all other letters
zero. If d>1, choosing y outside K costs at most another factor p.
For fixed first letters satisfying these tests, the equation in p^r W
is homomorphic in x and all seconds, of index at most |p^r W|.
On this kernel the remaining equation in D₁ has degree at most three
and zero constant, costing at most p³. To see the degree explicitly,
pass to H abelianized and the V coordinates of the second letters.
The power, pairs and x-row together restrict to a homomorphism into
D₁. Triples pull back along homomorphisms from the kernel and factor
modulo p. Hence this is a polynomial on its quotient by p multiples.
This proves (17.1) whenever

    m+s ≥ 5 + 1_{d>1}.                                           (17.2)

**One joint count.** Suppose we can keep a fraction at least 1/p of y
such that β(y,·) multiplied by p^r maps onto P and, if d>1, y is
outside K. Fix such y. In E/pE there are q coordinates for P and at
most one further coordinate, since the kernel of the projection
onto P is the image of D₁. Write δ∈{0,1} for its dimension. The P
coordinates have degree at most two, and only the extra coordinate
when δ=1 can have degree three. These are ordinary
field polynomials by the homomorphism and multilinearity properties
above, on H abelianized modulo p and the other V/pV coordinates.
Setting all variables except y to identity gives a common zero.

The density cost is at most p^(2q+3δ). Now v₁ translated by a uniform
element of pV fills pE. Indeed the map on V from its pair contribution
has image J projecting onto p^r W. Surjectivity modulo p suffices
because a finite p-group equal to its p multiples is zero, applied
to p^r W modulo the projected image. Thus E=J+D₁ and pE=pJ.
Changes from pV leave all triples unchanged modulo pD, and v₁
does not occur in the x-row. The translation preserves the distribution
on the previously imposed event. Since |E/pE|=p^(q+δ), we have

    |pE| = p^(1−δ) |p^r W| / p^q.

In particular, if D₁ lies in pE we pay for one extra digit here but
had no cubic equation above. The total cost, including selection, is
at most |p^r W| p^(q+2+2δ). Thus (17.1) follows provided

    m+s ≥ q+3.                                                   (17.3)

When q=0 and d=1 one may use every y and omit the selection cost.
Then m≥2 suffices even for s=0.

### 17.2. The remaining dimensions

For d=1 and q≥1 one has s≥2. If (17.2) fails, m=s=2 and q=1.
The alternating form with values in P has a proper radical. Outside
it, of density at least 1−1/p, the joint count applies by (17.3).

For d>1 we have q≥ℓ≥2, hence s≥3. The only remaining possibility
is m=2, s=3 and q=ℓ=2. Both W factors have order at least p².
The two alternating forms on the three-dimensional L giving the
coordinates of P have the shape a∧b and a∧c in a basis a,b,c of
the dual. Indeed each nonzero alternating form on a three-space
is decomposable, and the two distinct planes of linear factors meet
in a line. Use a on that line. Thus a(y)≠0 gives surjectivity onto P.

If K⊆ker a (using pullback to V), this already gives the selection
in (17.3). For p≥3 the fraction of y with a(y)≠0 and y outside K
is at least 1−1/p−1/p²≥1/p. It remains to handle p=2 with an element
k₀ in K satisfying a(k₀)=1.

### 17.3. The binary case

Use the two scalar counts. We need density at least 1/8 for the
**combined** event that y is outside K and the pure first-letter
triple product vanishes. Write M=V/K, a binary plane. In additive
notation put

    S(v,w)=[k₀,v,w] mod pD.

This bilinear form factors through M in both variables by Jacobi
and is symmetric. It is nonsingular. In fact p^r β(k₀,·) maps onto
P and the natural map W/pW → P is an isomorphism (both dimensions
are two). Evaluation of W/pW against M is a perfect pairing by the
definition of Γ₁ and equality of dimensions.

Write C for the pure first-letter cubic. For every first letter i
let Q_i be the change in C when adding k₀ at i. It depends only on
the classes in M of the first letters, since two K arguments kill a
triple, and is a sum of terms S(v_j,v_l). If all coefficients of mixed
terms j≠l in all Q_i vanish, C is zero. Indeed a repeated-letter term
[i,j,j] is detected by the mixed coefficient on i,j in Q_j, with
the other occurrence of j outer and hence contributing zero on change.
For three distinct letters use Jacobi to write the terms as multiples
of [i,j,l] and [i,l,j]. The first is detected in Q_j on i,l, the
second in Q_l on i,j. Terms with all three letters identical vanish.

Otherwise fix i with a mixed term in Q_i and let v_j be one member
of that term **different from y**. For fixed other classes Q_i is
affine linear in v_j, since S(v_j,v_j) is additive over the binary
field. Its linear coefficient depends bijectively on the other member
v_l through S, holding the remaining classes fixed. If l is the y
position, among the four values of v_l at least two are nonzero and
give nonzero coefficient. If l is a different position, the probability
of y outside K and nonzero coefficient is (3/4)(3/4). In either case
the probability is at least 1/2. Averaging v_j then gives probability
at least 1/4 of y outside K and Q_i=1. On this event translation by
k₀ at i pairs equal numbers of zeros and ones of C without changing
the classes. Thus the combined density is at least 1/8, as needed.
When C is zero the density is simply 3/4.

The second scalar count now gives cost exponent 3+3=m+s+1 in (17.1).
This proves §17.

## 18. No residual pair in the second lower central quotient

**Theorem.** Let G be a finite p-group of class at most three with
cyclic D=[G′,G]. Put A=G′, W=A/D and V=G/A. Concentrate the exponent
sums into the first letter x. If the alternating commutator coefficients
on the other letters are all divisible by exp W, the word has at
least |G|^(k−1) identity tuples. In particular the power coefficient
need not absorb those pairs in A. This includes nonsplit A over W.

**Reduction.** Class at most two follows from the kernel count in §14.
In class three write |D|=p^d. By §§11 and 15–17 we may use the
setup stated before §16 with

    r = min v_p(e_i) < min(v_p(n),v_p(exp A)),   p^r W = 0,
    d ≥ 2,    t=d,    Γ_d(V) noncyclic,    m=log_p |W|.

Indeed some commutator with A generates D, so exp W ≥ p^d and r≥d.
The image of Γ_d has exponent p^d and lies in Hom(W,D), whose order
is at most |W|. Consequently m≥d+1. Also m≥ℓd for ℓ=dim im Γ₁, as
only factors of W of order at least p^d contribute modulo pD.

Take x uniform in A. In additive notation the equation in D is

    F(x,z) = n x + [x,Σ b_i z_i] + Σ f_i c(u_i,v_i) + C(z) = 0,

where z comprises all other letters in V, f_i=e_i/p^r, c(u,v) is
p^r times a lifted commutator, and C is the sum of the residual
triples. In particular c is biadditive by §16. The terms use
independent uniform generator coordinates in A and V, which may be
sampled modulo p^d since these maps have target killed by p^d.
To reach the original bound it suffices to have density at least
1/|A|=p^(−d−m) on this slice.

### 18.1. A smooth zero after removing common factors

Identify D with Z/p^d. Divide the integral polynomial by the largest
common power p^a of its coefficients up to d, with the case a=d
automatic. Write F₀ for the resulting formal reduction modulo p.
We show that F₀ has a zero with nonzero formal differential.

A nonzero linear part suffices at the origin. A surviving x-row
suffices at a tuple supported on x, by differentiating in a letter
of the row. With both absent, if the pair part is zero we have a
nonzero homogeneous cubic vanishing on every coordinate axis.
If every zero were singular, §11.1 would give a zero subspace
containing those axes and formal vanishing on it, a contradiction.

Otherwise take a pair of letters with a surviving bilinear term B.
At a tuple supported on its second letter y the derivative in the
first letter along z has the form

    B(z,y) + R(z,y),

where R is homogeneous quadratic in y, from the repeated-letter
triple alone. These tuples are all zeros. For odd p, replacing y by
−y rules out cancellation for all z,y since B is nonzero.

For p=2 put T(z,y,w)=[z,y,w] modulo 2D. This binary tensor is nonzero
because the triples generate D. It is symmetric in the first two
arguments and satisfies Jacobi. In particular

    T(z,y+w,y+w) − T(z,y,y) − T(z,w,w) = T(y,w,z).

Hence T(z,y,y) is not additive in y and some repeated value generates
D before reduction. In the collected word combine both orders of
the inner bracket for this repeated term. Its integer multiplier
is divisible by 2^a since the corresponding multidegree in F is
divisible coefficientwise and some repeated value is a generator.
Thus after division R is either zero or T(z,y,y) modulo two.
Neither can cancel the nonzero B identically. This proves the
smooth-zero assertion even at two.

For a partial derivative J nonzero at such a zero, apply §8 to
(1−F₀^(p−1)) J^(p−1). The density of smooth zeros is at least p^(−5).
Each of the remaining d−a−1 digits costs a factor p by the linear
Taylor term. The total exponent d−a+4 suffices for m≥4.

### 18.2. The last small dimension

If m<4, the inequalities above force m=3, d=2 and ℓ=1. If a≥1
a single field count by §8 suffices. Take a=0. Choose a generator y
of the action modulo p and write each letter as s_i y + u_i with
u_i in K=ker Γ₁. More precisely take a basis of V/pV adapted to
K/pV, with y lifting the complementary vector, and use it already
for the generator coordinates above. Lifts generate V because
their quotient equals its own p multiples. Work on the first digit.

Fix all s_i. The polynomial in x and the tails u has zero constant,
since all head letters commute. Two tails kill any triple by Jacobi,
and the x-row uses only the heads and x. The entire quadratic part in
these variables is therefore the sum of the disjoint bilinear pair
terms on tails, independent of s.

If that quadratic part is nonzero, for every s there is a smooth
zero. Use the origin when the linear part is nonzero, otherwise
use a single tail having a nonzero pairing with its partner.
The zero indicator times a derivative indicator now costs at most
three field digits (degrees two and one). If the quadratic part
vanishes but some linear coefficient is nonzero as a function of s,
it is nonzero on at least a fraction p^(−2) by §8. On that event
the linear equation has density 1/p and all its zeros are smooth.
Finally if all these coefficients are identically zero as functions,
every input is a field zero. By §18.1 a partial derivative is nonzero
somewhere, so its support has density at least p^(−2). This last
case distinguishes a zero function from a zero formal polynomial.

Thus at least p^(−3) of the inputs are smooth zeros. One more digit
gives density at least p^(−4), sufficient for d+m=5. This completes
the proof.

## 19. Two sufficient conditions independent of the word

Let G be a finite p-group of class three with A=G′, D=[A,G] cyclic
of order p^d, V=G/A and W=A/D. Write Γ=Γ_d for the action

    Γ(v)(aD) = [a,v]  in D.

List cyclic factors of each finite abelian p-group in decreasing
order of size, padding by trivial factors. Let p^a,p^b be the first
two orders for W and p^d,p^H the first two for Γ(V). For j≥0 put
ε(j)=1 when p=2 and j≥2, and zero otherwise.

**Theorem.** Every word on k≥1 letters has at least |G|^(k−1)
identity tuples under either condition

    2b ≤ d       or       3H + ε(H) ≤ d.                         (19.1)

In particular the second condition can apply with arbitrarily large
factors of W invisible to the action. For a finite nilpotent group
of class at most three it suffices to check (19.1) separately on
each class-three Sylow factor with cyclic third layer, assuming
all class-three factors have cyclic third layer. Word evaluations
and the target cardinalities multiply over Sylow factors.

The first order for Γ(V) follows since some commutator with A
generates D. Also a≥d and H≤b. Indeed multiplying Hom(W,D) by p^b
leaves a cyclic group, so the same holds for its subgroup Γ(V).

### 19.1. A scalar bound with a divisible cubic part

If F has degree at most three, zero constant modulo p^s and cubic
coefficients divisible by p^(s−h), 0≤h≤s, its zero density on
independent uniform inputs modulo p^s is at least

    p^(−2(s−h)−3h−ε(h)).                                         (19.2)

At s=h use §12. For s>h the reduction has
degree at most two. If there is a smooth zero, the zero and derivative
indicators of §8 give smooth density at least p^(−3), followed by
s−1 ordinary lifting digits. This suffices for s≥2, and at s=1
use the degree-two field count alone. Otherwise §8 gives a subspace
of zeros of codimension at most two with formally zero restriction
of the reduction. Scale complementary coordinates by p and divide
by p, keeping the origin. This costs at most two digits and leaves
the cubic coefficients divisible by p^((s−1)−h). Induct. The same
proof applies on a finite abelian p-group for sums of multilinear
maps evaluated on generator coordinates, using integral lifts of
their coefficients with the indicated divisibilities.

### 19.2. Exposing the last h digits

By §§11 and 15–18 we need only the collected words of the setup before §16 with p^r W nonzero, 2≤t=min(r,d), a>r, p^(r+1) dividing n and
Γ_t(V) noncyclic. As there write

    E=(p^r A+D)/p^t D,   D_t=D/p^t D,   m=log_p |W[p^r]|,
    c(u,v)=p^r [u,v] in E,     β(u,v)=[u,v]D in W.

Thus |E|=|p^r W| p^t and m≥r+min(r,b). Put N_i=p^(t−i)D_t
for 0≤i≤t. The map c factors through β, since multiplying lifts
of W by p^r in A/p^t D kills the ambiguity. Triples take values in
D_t and are trilinear on V.

Choose w in W admitting primitive evaluation in D. If b<d take w
to generate the first cyclic factor, as shorter factors then have
no primitive evaluations. Require y=u₁ to evaluate primitively at w.
This costs at most a factor p. Put U=ker(v ↦ Γ(v)(w)) in V.
Evaluation splits Γ(V) as the sum of the cyclic order-p^d group
generated by Γ(y) and Γ(U), so Γ(U) has exponent p^H. Modulo p^t D
its values are in N_h for

    h=t+H−d > 0.

Indeed h≤0 would imply cyclic image at precision t. In particular
h≤H≤b. Every triple with at least two arguments from U belongs
to N_h, directly or by Jacobi. Also [A,U] lies there modulo p^t D.

Restrict x to A. With y fixed, write every other residual letter
as s y + z with s uniform modulo p^d and z uniform in U. Fix all
these scalars. This parameterization needs no splitting of V.
Use the shear of §16, writing v₁=s₁ y+w₁ and the other pairs as
(a_i y+z_i,s_i y+w_i). With f_i=e_i/p^r, p not dividing f₁, put

    w₁′=w₁+Σ_{i≥2} l_i(a_i w_i−s_i z_i),     f₁ l_i≡f_i mod exp A.

The new tails are independent uniform, and the pair part is

    f₁ c(y,w₁′) + Σ_{i≥2} f_i c(z_i,w_i).

The word in E now has three parts

* a homomorphism L of x and the tails, comprising the power,
  the x-row against y multiples, the first pair and all one-tail
  triples (linear combinations of g(z)=[z,y,y]),
* the remaining displayed bilinear pairs,
* a sum R of multilinear terms of degrees two and three with values
  in N_h, from the x-row against tails and the remaining triples.

There is no constant term. The x-row uses only first letters by §15.
At the end return to the original letters. Multiplying v₁ by a fresh
uniform element of A fills p^t D since [A,y]=D and v_p(e₁)=r.
This preserves all V coordinates and the x-row. Thus on the slice
x∈A the required density in E, including the selection of y, is

    |p^t D| / |A| = 1 / (|p^r W| p^(m+t)).                        (19.3)

### 19.3. Eliminating the projection to a single cyclic factor

Suppose b≤r, b+h≤d and 2h≤t. In particular b<d and b≤t.
Project W to its order-p^a factor, denoting this coordinate by
a subscript 1. For z,u in U,

    β(z,u)₁ is divisible by p^(d−b).                              (19.4)

In fact the two other terms in Jacobi for [z,u,y] lie in p^(d−H)D
at full precision. The shorter factors of β(z,u) contribute only
in p^(d−b)D under evaluation by y, whereas the first generator
evaluates to a unit. This proves (19.4). As β generates W and
V is generated by y and U, choose z₀∈U such that
η=f₁β(y,z₀)₁ is a unit.

Write α(w₁′)=f₁ c(y,w₁′)+λg(w₁′) for the part of L using w₁′.
Make the second triangular substitution

    κ_i=f_i β(z_i,w_i)₁ / η   modulo p^a,
    w₁′=w₁″−Σ_{i≥2} κ_i z₀.

Choose integer representatives for κ_i. The translation is bijective
conditional on the other tails. It leaves R unchanged since each
increment belongs to p^h U by (19.4), and every summand maps into
N_h and is multilinear, even when w₁′ occurs twice. Also α(z₀)
is killed by p^a, since c factors through W and t≤a. Thus the new
terms −κ_i α(z₀) are well-defined biadditive maps, independent of
the chosen representatives.

For each i≥2 the difference

    f_i c(z_i,w_i) − κ_i f₁ c(y,z₀)

belongs to N_b. Before multiplying by p^r its W image has first
coordinate zero, hence is killed by p^b. Since b≤r, multiplying a
lift by p^r puts it in D, and multiplying further by p^b puts it
in p^r D. Likewise κ_i λg(z₀) lies in N_b by (19.4) and d≥t.
So all nonlinear terms now take values in N_b and the cubic terms
still take values in N_h. The projected equation in E/N_b is a
homomorphism costing at most |p^r W| p^(t−b). On its kernel the
linear term lands in N_b too. Use generator coordinates there
and apply (19.2) at s=b, with no constant. Including y selection,
the exponent beyond |p^r W| is at most

    1+(t−b)+2(b−h)+3h+ε(h) = t+b+h+1+ε(h) ≤ t+m.

Here h+1+ε(h)≤2h≤t≤r and m≥r+b. This proves (19.3).

### 19.4. Two scalar counts in the other range

Independently of the hypotheses of §19.3, the reduction in §19.2
suffices whenever

    m ≥ 5h+1+2ε(h).                                               (19.5)

In each further pair rotate the two tails by an integral determinant-one
change so its one-tail g coefficients lie entirely on the second tail.
This preserves c and independence exactly as in §16. The homomorphism
L now uses only x, w₁′, second tails and spare tails. When all these
are zero only the restriction of R to the remaining first tails survives.
Require it to vanish in N_h, at cost exponent 3h+ε(h) by §12.
Fix these first tails. The equation in E/N_h on the other variables
is homomorphic at cost at most |p^r W| p^(t−h). On its kernel the
remaining equation in N_h has degree at most three and zero constant
by the first test. Apply §12 again. The total exponent beyond |p^r W|
is at most 1+t−h+2(3h+ε(h)), proving (19.5).

To finish, if 2b≤d then h≤b and t=d−H+h≥b+h, so §19.3 applies.
If 3H+ε(H)≤d, then t≥3h+ε(h). Use §19.3 unless r<b or b+h>d.
In the former case m≥2r≥2t. In the latter, when b≤r we have
m≥r+b≥2t−h+1. Both give (19.5) because h≥1.
This proves the theorem.

## 20. At most two generators in the middle layer

**Theorem.** Let G be a finite group of nilpotency class at most three,
A = G′, D = [A,G], W = A/D. Suppose D is cyclic and W can be generated
by at most two elements. For every k ≥ 1 and every word in k letters,
at least |G|^(k−1) tuples give the identity.

There is no bound on the number of generators of G, the exponents, or
the number of residual commutator pairs. It suffices to work on each
Sylow factor since all these groups and word fibres decompose by
direct products. 

### 20.1. Setup and selection

For class at most two use §14. For class three use §§11, 15–18.
Thus G is a p-group, V = G/A and |D| = p^d. The remaining words are

    xⁿ ∏ [x,u_i]^(b_i) ∏ [u_i,v_i]^(e_i) T,

with spares among the u's, T a product of triples, and

    2 ≤ t = min(r,d),  r = v_p(e₁) = min v_p(e_i),  p^(r+1) | n,
    p^r W ≠ 0,  Γ_t(V) noncyclic.

Use additive notation on abelian groups and [a,b] = a⁻¹b⁻¹ab.
Write R = ℤ/p^t, identify D_t = D/p^t D with R, and put

    β(v,w) = [v,w]D,       Γ_t(v)(aD) = [a,v] mod p^t D,
    E = (p^r A + D)/p^t D,   c : W → E,   c(aD) = p^r a mod p^t D,
    m = log_p |W[p^r]|,      f_i = e_i/p^r.

In particular |E| = |p^r W| p^t. No splitting of A is assumed.
The noncyclic action and the two-generator hypothesis give

    W ≅ C_(p^a) × C_(p^b),  a ≥ b ≥ 1,  a > r,
    Γ_t(V) ≅ C_(p^t) × C_(p^h),  1 ≤ h ≤ min(b,t).

Indeed some commutator [A,G] generates D, and Γ_t(V) embeds in
Hom(W,R). Multiplication by p^b on that group leaves a cyclic image.
In particular m = r + min(r,b) ≥ t + h ≥ 3.

Select y = u₁ such that

    Γ₁(y) ≠ 0,        β(y,V) = W.                              (20.1)

This costs at most p². Here are details including the binary case.
Reduce V and W modulo p. The two alternating forms
given by β are independent because their values span W/pW.
Full rank at y modulo p suffices by taking the quotient of W by
β(y,V). The non-full-rank locus is the union of the radicals of
the p+1 projective combinations. Each has codimension at least two.
For ℓ = dim im Γ₁ = 2 and p ≥ 3, excluding also ker Γ₁ leaves
at least 1−(p+2)/p² ≥ 1/p².

When ℓ = 2 and p = 2, the three radicals have union density at
most 1/2. If at most one form has rank two, use 1/4+2/16 by even
rank. Otherwise choose two of rank two. All pair intersections
are the common radical, of codimension at most four. If the third
has rank four, inclusion-exclusion gives at most 2/4+1/16−2/16.
If all have rank two, the common radical has codimension at most
three, since codimension four would make the map onto the product
of the first two quotient planes surjective and the sum have
rank four. Thus the union has density at most 3/4−2/8. Removing
ker Γ₁ still leaves at least 1/4.

If ℓ = 1 write Γ₁(v) = γ(v)χ. By Jacobi the nonzero form χβ
vanishes on ker γ × ker γ, so χβ = γ ∧ ξ for an independent ξ
(expand along a vector with γ-value one). An independent second
form B cannot kill the whole radical of χβ, since alternating
forms on the quotient plane have dimension one. Choose z₀ there
with B(·,z₀) nonzero. Requiring γ(y) and B(y,z₀) nonzero gives
(20.1) with density at least (1−1/p)².

### 20.2. If the x-row has a unit

Take x uniform in A. Write B = Σ b_i u_i in V. In addition to
(20.1) require Γ₁(B) ≠ 0, costing at most p. Indeed either only
b₁ is a unit or another first letter is still uniform with a unit
coefficient. For fixed first letters, the equation in p^r W is
homomorphic on x and the partners, hence costs at most |p^r W|.

Choose z with Γ₁(B)β(y,z) nonzero. Take a₀ = [y,z] in A using
any fixed lifts. Choose q divisible by p with e₁q ≡ −n mod exp A
using v_p(n)>r. Translate x by j a₀ and the V coordinate of v₁
by j q z. This preserves the projection. In E the power and
pair changes cancel exactly by the definition of c. The row
changes by j[a₀,B], a linear term with unit slope in D_t. The
change of T is a polynomial in j whose coefficients are all
divisible by p, since triples with x disappear and all changes
of v₁ carry q. Thus the central coordinate is uniform for j
uniform modulo p^t, by unique lifting one digit at a time. These
translations preserve the conditional distribution for each j.

Finally multiplying v₁ by a fresh uniform element of A fills p^t D
because [A,y] = D. It preserves the earlier equations and there
is no v₁ in the row. The cost on x in A is at most

    p³ |p^r W| p^t |p^t D| ≤ |A|,

since m ≥ 3. This suffices.

### 20.3. Divisible row and two action coordinates

Now p divides every b_i. As in §17 take H the full preimage of
Ω = (p^r V)[p] and put s = dim Ω. Here s ≥ 2 since β generates W
and p^r W ≠ 0. Indeed if V had at most one factor longer than r
then multiplying any alternating pairing by p^r would give zero.
Take x uniform in H.

Modulo p^t D every triple with an H argument vanishes because
Ω ⊆ p^r V. There H centralizes A and has class at most two, with
commutators killed by p since x^p lies in A. Hence x ↦ xⁿ is a
homomorphism into E, as p divides n(n−1)/2 even at two, and p^(r+1)
divides n. Also [x,u] is biadditive on H and V there, taking values
in E by β(Ω,V) ⊆ p^r W. Crucially, for K = ker Γ_t and k in K,

    [x,k]^p = [x^p,k] = 1 mod p^t D.

Thus no row contribution involves the K coordinates. This is why
the unit row was separated.

Fix y as in (20.1) and put χ = Γ_t(y). It has order p^t and splits
off in the action by evaluation at a w with χ(w)=1. Choose a
complementary generator Γ_t(z) modulo ⟨χ⟩ with χβ(y,z) a unit.
The two conditions modulo p avoid two proper subspaces and can
hold simultaneously over any prime field. Add a multiple of y to z
to arrange Γ_t(z)β(y,z)=0. Evaluation on β(y,z) now shows that
⟨Γ_t(z)⟩ is a direct complement, so p^h z lies in K.

For all residual letters other than y sample independently

    s_j y + u_j* z + k_j,     s_j,u_j* uniform in R,  k_j uniform in K.

Use s_y = 1, u_y* = 0, k_y = 0. Stars denote scalar coordinates,
separate from the word's first letters. Choose integer representatives.
This samples V uniformly since the action coordinates have orders
p^t and p^h, and K fills each coset. Fix the s_j. With x trivial
and all k_j zero the word has the value

    κ = c(F β(y,z)) + C   in E,                                (20.2)

where F = Σ f_i(s_(u_i) u*_(v_i) − s_(v_i) u*_(u_i)) is an integer,
computed from the chosen representatives, and C is the triple sum
in D_t. As functions of u* the class of F in R and C are both
homogeneous linear. Indeed each inner pair contributes a determinant
and the outer evaluation uses only its y coordinate by our choice of z.

Keep the u* classes modulo p^h admitting representatives with
F ≡ 0 modulo p^t and C = 0. This costs at most p^(2h). For
L=(F mod p^t, C) and I=im L ≤ R², the test is L(u*) ∈ p^h I. Its
index is |I/p^h I| = |I[p^h]| ≤ p^(2h). For each retained class choose
such representatives before sampling k_j. Changing by p^h multiples
of z only translates the independent K coordinates.

For these representatives F = p^t F′ with an integer F′, so

    κ = c(p^t F′ β(y,z)) ∈ c(p^t W).                           (20.3)

The value κ need not be zero in E, because c(β(y,z)) can have order
greater than p^t.

### 20.4. The residual quadratic

Put J = ann Γ_t(V) in W. It contains p^t W. For k,k′ in K we
have β(k,k′) ∈ J by Jacobi. Every triple with two K arguments
therefore vanishes in D_t. Fix a retained class and its
representatives. On H and the K coordinates the word then equals

    κ + Λ(x,k) + Σ f_i c(β(k_(u_i),k_(v_i)))   in E,           (20.4)

where Λ is a homomorphism. It collects the power, the x-row and the
terms with exactly one K argument. The last sum has values in c(J).
By (20.3) the constant κ lies in c(p^t W), which is contained in c(J).
So κ vanishes in both quotients E/c(J) and c(J)/c(p^t W).

Modulo c(J) the equation is Λ = 0. It costs at most |E/c(J)| by
taking its kernel. On that kernel all terms of (20.4) lie in c(J), and
the equation modulo c(p^t W) is quadratic with zero constant in the
cyclic group

    Q = c(J)/c(p^t W),     |Q| = p^j,     j ≤ min(b,t)−h.

Indeed J/p^t W is the kernel of evaluation on χ and Γ_t(z)
inside W/p^t W. The first map to R is onto, splitting off a
cyclic factor of order p^t. Its kernel is cyclic of order
p^min(b,t). On that kernel the second evaluation has order p^h
since it vanishes on the splitting generator β(y,z)/χβ(y,z).
This gives the bound before taking the image under c.

In generator coordinates of the abelianization of the kernel the maps
in (20.4) are linear and bilinear modulo c(p^t W), with zero constant.
They factor through the quotient by multiples of p^j in each slot after
projection to Q. Thus §8 costs at most p^(2j). On the inputs that remain
the word lies in c(p^t W), and it need not be zero there. Now translate
v₁ by p^t v with v uniform in V. This adds f₁ c(p^t β(y,v)), which is
uniform in c(p^t W) by (20.1) and the unit f₁, so the word becomes zero
in E at cost |c(p^t W)|. These shifts are multiples of p^t, so they
preserve the triples. They lie in K, so they preserve the retained
classes. The letter v₁ does not occur in the row, and u₁ = y has no K
coordinate, so the other terms of (20.4) do not change either. Finally
an A translation of v₁ fills p^t D as in §20.2.

The costs after fixing the action coordinates through the equation
in E multiply to at most |E/c(J)| p^(2j) |c(p^t W)| = |E| p^j.
Including (20.1) and both linear tests the total cost on H is at most

    p^(2+2h+j) |E| |p^t D| ≤ p^s p^m |E| |p^t D| = |H|,

since s ≥ 2 and 2h+j ≤ h+min(b,t) ≤ r+min(b,r) = m. Multiplying
by |H|/|G| proves the required density 1/|G|.

## 21. A sufficient bound on m

This section uses §§8 and 11–19. From §20.1 it takes only the elementary
argument on a scalar alternating form, not the theorem of §20.

**Theorem.** In the remaining class-three p-group setup of §19.2,
put δ = 1 if t < d and δ = 0 otherwise. The Amit bound holds if

    m ≥ t + 8 + δ.                                               (21.1)

Here A = G′, D = [A,G] of order p^d, V = G/A, W = A/D. The word
after collection has power xⁿ, a commutator row against x, pairs
[u_i,v_i]^(e_i) and a triple product. The minimum pair valuation
r = v_p(e₁) satisfies r < v_p(n), p^r W ≠ 0 and

    t = min(r,d) ≥ 2,   m = log_p |W[p^r]|.

The action Γ_t(v)(aD) = [a,v] in D_t = D/p^t D has first two
cyclic factors of orders p^t, p^h with 1 ≤ h ≤ t. All ranks
are allowed. We count on x in A as in §14.1. A pair's two letters
are one block. Each spare letter is a separate singleton block.

### 21.1. What remains on proportional pairs

Work in D_t, using additive notation, and write T(i,j,k) for
[i,j,k]. Here x is restricted to A, as in §14.1, so every triple
containing x vanishes. In §22.2 the letter x is restricted to a larger
subgroup H instead, and there every triple containing x vanishes in
D_t. In both cases the triple sum on the slice involves only residual
letters, the u_i, v_i and the spares.

The restriction on x comes before the definition of a below and is
needed for it. Without it the word may contain a triple such as
[x,u_1,u_1]. That triple is not a term T(u_i,v_i,z), and it need not
vanish when u_1 and v_1 are proportional. So even for one pair and no
spare letter the exponent a could then be less than t.

Write the triple sum in the residual letters as

    B₀ + p^a C,       0 ≤ a ≤ t,

where B₀ is a sum of terms T(u_i,v_i,z) with arbitrary last
letter z. We choose the decomposition so that if a<t then C
remains formally nonzero modulo p on substituting

    (u_i,v_i) = (l_(i,1) X_i, l_(i,2) X_i)

with independent scalar pairs l_i and vectors X_i. A singleton
is simply X_i. All divisibility here is coefficientwise on integral
generator coordinates. One may work on free generator lattices
before reducing to the finite groups. Equivalently take coordinates
modulo p^M for M large enough to sample V and see all t digits.
Use alternating and Jacobi identities in D_t throughout.

Indeed, terms within a single block are already of type B₀.
With both endpoints and a third letter z use Jacobi to choose,
besides T(u_i,v_i,z), the generator

    T(u_i,z,v_i) + T(u_i,v_i,z).

It is the polarization of T(u_i,w,w) in w, so its coefficients
are divisible by the content of R(X,Y) = T(X,Y,Y). Conversely
setting v_i=u_i gives −R(z,u_i). Here content means the largest
common p-power, truncated at p^t. Thus the two contents agree.
This term gives the mixed scalar monomial l_(i,1) l_(i,2).
A repeated endpoint gives the corresponding square. For two
blocks, after combining like terms, each such monomial and choice
of the single endpoint has its own coefficient times R, up to
sign. Terms on three distinct blocks are trilinear tensors, one
per choice of endpoints, with distinct scalar monomials. The two
possible multidegrees on two blocks are also distinct. Therefore
the minimum valuation after proportional substitution divides
every coefficient left outside B₀ to that precision. This proves
the decomposition, taking C=0 if a=t.

When a<t, let C₀ denote C modulo p. A surviving two-block component
on proportional inputs takes the form

    A(l_i,l_j) R₀(X_i,X_j) + B(l_i,l_j) R₀(X_j,X_i),             (21.3)

where R₀ is R divided by its own content and reduced modulo p.
The coefficients A,B have bidegrees (1,2),(2,1) in directions of
paired blocks. Substitute 1 for the direction of a singleton.
In particular all assertions about repeated values are made after
normalization, even when the raw tensor is alternating modulo p.

### 21.2. A smooth direction inside the kernel

Suppose a<t. There exist choices of nonzero directions for all
paired blocks and a proportional tuple with C₀=0 such that a
derivative is nonzero in a spare letter or in one of the pair
directions l_i. In the latter case the variation can be taken
linearly independent of l_i. If δ=1 require also X₁ outside
K = ker Γ₁. We give details because the direction of variation
must preserve the commutator equation exactly.

First consider a nonzero two-block component, prioritizing one
containing block 1 if available. Relabel so A in (21.3) is nonzero.
Choose l_j so A is a nonzero linear form in l_i, or a nonzero
constant if i is single. Homogeneous quadratics are detected by
basis vectors and their sums even over the binary field. We can
choose X_j so R₀(·,X_j) is nonzero. If j=1 we can do so outside K.
For odd p a homogeneous quadratic vanishing off K vanishes
everywhere by testing a line v+λw with v outside K, w in K. At
two the polarization of R in the repeated slot equals T(Y,Z,X)
modulo two by Jacobi. This tensor is nonzero since triples generate
D. Thus the content is a unit and R₀(·,Y) is zero on K.

If i is single take X_i=0, varying it in a direction detected by
R₀(·,X_j). Otherwise pick X_i with R₀(X_i,X_j) nonzero. Adding λX_j
to X_i keeps this value and changes the reverse value by
−λR₀(X_i,X_j), by alternation before division. Kill the reverse
value this way. When i=1 and Γ₁ has rank at least two, first
choose X_i also outside K+⟨X_j⟩ by avoiding two proper subspaces.
Now take a nonzero root of A in l_i and differentiate transversely.
All blocks not in the component are zero for this test.

Here is the exceptional choice when i=1, δ=1 and Γ₁ has rank one.
Jacobi gives T = (γ ∧ ξ) ⊗ γ modulo p with γ,ξ independent, by the
argument in §20.1 for a scalar alternating form vanishing on
ker γ × ker γ. Hence R has unit content. Prescribe γ(X_i)=1.
After removing the nonzero wedge factor the equation becomes

    A(l_i) γ(X_j) − B(l_i) = 0.

If B=0 take a nonzero root of A and γ(X_j)=1. If both coefficients
are nonzero somewhere, take that l_i and γ(X_j)=B/A. The radial
derivative is −B, hence nonzero. Otherwise B is nonzero only on
ker A as a function, forcing p=2 by the line test. In coordinates
A(u,v)=u the binary quadratic must then be uv+v². At (1,0) take
γ(X_j)=0 and vary v. In each case the free ξ coordinates ensure
the wedge is nonzero. Given any nonzero differential and nonzero
l_i, there is a variation of determinant one with l_i on which
the differential is nonzero, by adding multiples of l_i.

If no two-block component involves block 1 but a three-block
component does, activate just those three. Choose the two other
directions and the three vectors to obtain a nonzero linear part
in l₁, possible by trilinearity and because the complement of K
spans. The other two blocks may contribute a constant. A nonconstant
affine form on the direction plane has a nonzero root where a
transverse derivative is nonzero. If block 1 is absent assign it
freely outside K and use the preceding two-block construction on
the remaining blocks, if possible. With only three-block terms
choose a surviving one, varying a paired direction as above or
starting one singleton at zero and varying it by trilinearity.
This proves the assertion. In the two-block argument when block 1
is absent, keep its chosen value throughout.

### 21.3. Counting and lifting

Rotate each pair by a determinant-one change so the chosen l_i
is its first column and the variation, when used, its second.
These changes lift to integral determinant-one matrices by elementary
elimination over the prime field. One can change V coordinates
directly since the powered commutators in A/p^t D are alternating
biadditive. The row may now involve partners. This causes no
difficulty on x in A, since all their A-shifts commute with x.

Fix only the first endpoints X of the pairs, keeping all spares
free. At the witness set partners to zero and the spares to the
chosen constants. The variation S is a spare direction or the
addition of X_i to the i-th partner. By §8 the fraction of first
endpoints for which C₀ is zero there with derivative along S
nonzero, and Γ₁(X₁) nonzero if needed, is at least

    p^(−6−δ).

Indeed multiply the field indicators for the zero, for the
nonzero derivative, and if needed for one nonzero coordinate of
Γ₁(X₁) chosen at the witness. Each of the first two polynomials
before making indicators has degree at most three in X, since
S may itself depend linearly on X. The product is one at the
witness. If the original minimum pair was rotated, its new first
endpoint with primitive action suffices for the final A-shift:
at least one of the two original endpoints has primitive action.

For each retained X the equation in p^r W is homomorphic on
x, partners and spares, costing at most |p^r W|. On its kernel
the remaining equation in D_t has form

    B + p^a C = 0,

where B has degree at most two. Indeed the power and pair part
is homomorphic there, the row is bilinear, and B₀ has at most
two variable slots with first endpoints fixed. At x=0, all partners
zero and the chosen spares, the entire line in direction S lies
in the kernel and B vanishes identically on it. This holds
formally: proportionality kills the inner pair in each wedge term.

For precision concerning coordinates, use the lifted kernel in
the product of generator-coordinate groups modulo p^M, with M
also large enough for A. This gives the same density since every
element has equally many lifts. Translate the origin to the chosen
point and include S explicitly as a redundant generator, keeping
the original generators as well. Uniform sampling is preserved
by surjectivity. The translated polynomial B vanishes coefficientwise
modulo p^t on that axis and C has a smooth zero there at the
origin modulo p.

For the first a digits, whenever a smooth field zero occurs, §8
gives smooth density at least p^(−3) for the quadratic reduction.
Lift each further digit at cost p. Otherwise all zeros are singular
and §8 gives a subspace of zeros of codimension at most two with
formal vanishing on it. The whole axis belongs to that subspace:
the singular quadratic zero set through zero is itself a subspace
(the polar radical intersected with the zero set of the restricted
additive or zero quadratic). Choose adapted coordinates keeping the
axis vector itself, scale the complementary coordinates by p and
divide by p. The B part still vanishes on the axis to the remaining
precision, and the C part still has its nonzero derivative there.
After a such steps use the smooth zero and the cubic support bound
p^(−5) from §12, then lift each remaining digit. The cost exponent
is at most 2a + (t−a) + 4 = t+a+4, including the earlier smooth
exits. Thus m ≥ a+10+δ suffices after the final partner shift
fills p^t D as in §14.1. This proves (21.1) when a ≤ t−2.

If a=t the kernel equation has degree at most two and zero constant
with all variable letters trivial, so §8 costs exponent 2t. If
a=t−1 first require C(X,0)=0 modulo p at cost exponent three
by §8. When δ=1 first select and fix X₁ outside K at cost at most
p. With all other first letters zero the cubic is zero, since
one letter alone has no triple. In these last two cases take the
original pair directions. For a=t−1 apply §19.1 with one cubic
digit and zero constant modulo p^t at cost exponent 2t+1. Both
cases fit (21.1), including the selection when required.

## 22. The cyclic case in full

**Theorem.** Let $G$ be a finite nilpotent group of nilpotency class at most
three whose third lower central subgroup $\gamma_3(G) = [G', G]$ is cyclic.
For every $k \ge 1$ and every word $w \in F_k$ on $k$ letters,

    #{g ∈ G^k : w(g) = 1} ≥ |G|^(k−1).

There is no restriction on primes (including $p = 2, 3$), exponents, arity $k$,
the number of generators of $G$, the rank of $G'/[G', G]$, or the conjugation
rank $\ell = \dim_{\mathbb{F}_p} \Gamma_1(V)$.

By Sylow decomposition, $N_{w, G}(1)$ and $|G|^{k-1}$ multiply over the Sylow
subgroups of $G$, so it suffices to prove the theorem for a finite $p$-group
$G$ of class at most three with cyclic $D = [A, G]$ of order $p^d$, where
$A = G'$, $W = A/D$, and $V = G/A$.

### 22.0. Reduction to rank at least three

By §§11, 14–18, and 20 we may assume $G$ has class three ($d \ge 1$) and $w$ is collected in the form

    w = xⁿ ∏ [x, u_i]^(b_i) ∏_(i=1)^q [u_i, v_i]^(e_i) T(x, u, v, z),

with $q \ge 1$ residual pairs (ordered so $r = v_p(e_1) \le v_p(e_2) \le \dots \le v_p(e_q)$),
spares $z = (z_1, \dots, z_\nu)$ included among the $u$-indices in the $x$-row,
$T$ a product of triple commutators, and

    2 ≤ t = min(r, d),   r < min(v_p(n), v_p(exp A)),   p^r W ≠ 0,
    Γ_t(V) noncyclic,    ρ = rank(W) ≥ 3.

Write $W \cong C_{p^{a_1}} \times C_{p^{a_2}} \times \cdots \times C_{p^{a_\rho}}$
with $a_1 \ge a_2 \ge \cdots \ge a_\rho \ge 1$ ($a_1 > r \ge t \ge 2$, $\rho \ge 3$),
$m = \log_p |W[p^r]| = \sum_{i=1}^\rho \min(r, a_i) \ge r + 2 \ge 4$,
$\delta = 1_{t < d} \in \{0, 1\}$, $D_t = D/p^t D \cong \mathbb{Z}/p^t\mathbb{Z}$,
$E = (p^r A + D)/p^t D$, $|E| = |p^r W| p^t$, and $N_i = p^{t-i} D_t$.
Let $p^d, p^H$ be the first two invariant factor orders of $\Gamma(V) = \Gamma_d(V)$,
and $h = t + H - d \ge 1$ the second invariant factor exponent of $\Gamma_t(V)$
($h \le H \le a_2$). Note $q_W := \dim_{\mathbb{F}_p}(p^r W / p^{r+1} W) = \#\{i : a_i > r\} \ge 1$,
and $\Omega = (p^r V)[p]$ has dimension $s = \dim_{\mathbb{F}_p} \Omega$ satisfying
$q_W \le \binom{s}{2}$ (§17), so $s \ge 2$ always and $q_W \ge 2 \implies s \ge 3$.
Use additive notation on abelian groups and $[a, b] = a^{-1} b^{-1} a b$,
$T_1(u, v, w) = [u, v, w] \bmod pD$, $R(X, Y) = [X, Y, Y] \bmod p^t D$.

### 22.1. Unit $x$-row at arbitrary rank

Suppose $p \nmid b_i$ for at least one $i$. Restrict $x$ to $A$, write
$B = \sum b_i u_i \in V$, and target conditional probability at least $1/|A|$
(budget $p^{m + t}$ beyond $|p^r W| |p^t D|$).

**Subcase 1.1 ($\exists i \ge 2$ with $p \nmid b_i$).**
Since $T_1 \not\equiv 0$, choose $y_1, z_0, v_0 \in V$ with $T_1(y_1, z_0, v_0) \neq 0$.
If $\Gamma_1(y_1) \neq 0$, put $y_0 = y_1$; otherwise pick $y_2$ with $\Gamma_1(y_2) \neq 0$
and take $y_0 = y_2$ if $T_1(y_2, z_0, v_0) \neq 0$, else $y_0 = y_1 + y_2$.
In all cases $\Gamma_1(y_0) \neq 0$ and $T_1(y_0, z_0, v_0) \neq 0$. Pick $w_0 \in W$
with $\Gamma_1(y_0)(w_0) \neq 0$. Requiring $\Gamma_1(y)(w_0) \neq 0$ and
$T_1(y, z_0, v_0) \neq 0$ on $y = u_1$ imposes two nonzero linear forms satisfied at
$y_0$, of density at least $p^{-2}$ by §8. Conditional on such $y$, $B$ is uniform
in $V$ independent of $y$ (since $p \nmid b_i$ for some $i \ge 2$), and
$B \mapsto T_1(y, z_0, B)$ is a nonzero linear form, so $\Pr(T_1(y, z_0, B) \neq 0 \mid y) = 1 - 1/p \ge p^{-1}$.
Use the translation in §20.2.
The nonzero triple already supplies the fixed direction $z_0$. This step
does not require $\beta(y,V)=W$ at arbitrary rank. Fix the first letters,
take the $p^r W$
kernel (cost $\le |p^r W|$), translate $x \mapsto x a_0^j$ ($a_0 = [y, z_0]$) and
$v_1 \mapsto v_1 z_0^{jQ}$ ($e_1 Q \equiv -n \bmod \exp A$, $p \mid Q$) so $j \bmod p^t$
hits $0 \in D_t$ uniquely (cost $p^t$), and shift $v_1 \mapsto v_1 A$ to fill $p^t D$.
Indeed the power and pair increments cancel modulo $p^tD$. The row contributes
unit slope $[a_0,B]$, and every changed triple has a factor $Q$. The resulting
polynomial in $j$ is bijective one digit at a time, since the slope stays a
unit modulo $p$. Each fixed integer shift preserves the uniform measure.
The total cost on $x \in A$ is at most $p^3 |p^r W| p^t |p^t D| = p^{3 - m}|A| \le |A|$
since $m \ge 4$.

**Subcase 1.2 ($p \nmid b_1$, $p \mid b_i$ for all $i \ge 2$, and $R_1(z, y) = T_1(z, y, y) \not\equiv 0$).**
Note $R_1 \not\equiv 0$ holds automatically for every $p \neq 3$ (by Jacobi, §21.2).
Fix $z_0 \in V$ with $y \mapsto T_1(y, z_0, y)$ nonzero modulo $pD$. By §8 this
quadratic form is nonzero on at least a fraction $p^{-2}$ of $y \in V$. Every such
$y$ automatically satisfies $\Gamma_1(y) \neq 0$ (since $\Gamma_1(y)\beta(y, z_0) = T_1(y, z_0, y) \neq 0$)
and $T_1(y, z_0, B) \equiv b_1 T_1(y, z_0, y) \not\equiv 0 \pmod{pD}$. Applying §20.2
as above costs at most $p^2 |p^r W| p^t |p^t D| = p^{2 - m}|A| \le |A|$.

**Subcase 1.3 ($p = 3$, $3 \nmid b_1$, $3 \mid b_i$ for all $i \ge 2$, and $T_1$ totally alternating mod $3$).**
Let $A_0 = \{x \in A : x^n \in D\}$.
- *If $[A_0, G] \not\subseteq 3D$:* Pick $a \in A_0$ with $[a, G] \not\subseteq 3D$.
  Require $[a, y] \not\equiv 0 \pmod{3D}$ on $y = u_1$ (density $2/3$). Since
  $3 \mid b_i$ for all $i \ge 2$, $\phi_B(a) := a^n [a, B] \equiv a^n + b_1 [a, y] \pmod{3D}$.
  Under the measure-preserving involution $y \mapsto -y$ (fixing all other first letters),
  $a^n$ is unchanged while $b_1 [a, y]$ flips sign; as $3$ is odd, at least half of
  these $y$ (density $\ge 1/3$) satisfy $\phi_B(a) \not\equiv 0 \pmod{3D}$. For each
  such tuple, shifting $x \mapsto x a^j$ ($j \in \mathbb{Z}/3^t\mathbb{Z}$) preserves
  all $V$-coordinates, the $3^r W$-equation (as $a^n \in D$), and all triples, while
  filling $D_t$ uniformly (cost $3^t$). Finally $v_1 \mapsto v_1 A$ fills $3^t D$
  (since $[a, y] \not\equiv 0 \pmod{3D} \implies [A, y] = D$). Total cost on $x \in A$:
  $\le 3 |3^r W| 3^t |3^t D| = 3^{1 - m} |A| < |A|$.
- *If $[A_0, G] \subseteq 3D$ (i.e., $W[n] \subseteq \bigcap_v \ker \Gamma_1(v)$):*
  Here $v_1,v_2,v_3$ denote three test vectors, independent of the number of
  pairs. Pick them in $V$ with $T_1(v_1, v_2, v_3) \neq 0 \pmod{3D}$, and put
  $w_{12} = \beta(v_1, v_2)$, $w_{23} = \beta(v_2, v_3)$, $w_{31} = \beta(v_3, v_1)$.
  Because $T_1$ is totally alternating mod $3$, the evaluation matrix of
  $(\Gamma_1(v_3), \Gamma_1(v_1), \Gamma_1(v_2))$ on $(w_{12}, w_{23}, w_{31})$ is
  diagonal with nonzero diagonal entries $T_1(v_1, v_2, v_3)$. Since $W[n]$ lies in
  the kernel of every $\Gamma_1(v)$, $n W \cong W/W[n]$ surjects onto $\mathbb{F}_3^3$,
  forcing $a_1, a_2, a_3 > v_3(n) > r$, hence $m \ge 3r \ge 3t$.
  In applying §§22.3–22.4 here take the sampling subgroup to be $A$,
  with enlargement exponent zero. Transformed rows are bilinear, vanish
  on the proportional line at $x=1$ and commute with every partner
  $A$-shift since $A$ is abelian. Thus they enter $B_X$ without any
  row divisibility assumption.
  - For $t \ge 3$, the count there applies since
    $m + t \ge 4t \ge 2t + 5 + \delta$.
  - For $t = 2$: $m \ge 6$ and $m + t \ge 8$. Let $a \in \{0, 1, 2\}$ be the
    proportional valuation of §21.1. No shear is needed here.
    - *$a = 2$:* §21.3 costs $\delta + 2t \le 5 < 8$.
    - *$a = 0$:* Since $T_1$ is totally alternating mod $3$, every repeated-variable
      triple $[u, v, v]$ vanishes identically modulo $3D$ for *all* $u, v \in V$.
      Hence $C_0$ has no two-block terms and is purely three-block; choosing a
      surviving three-block component (prioritizing block 1 if available) and
      varying one block gives $P_3 \equiv 0$, witness $P_2(X^*) \neq 0$ with
      $X_1^* \notin K$ (selection cost $\le 3^{3 + \delta}$), AND on $K_W(X)$ the
      entire mod-3 equation $F_0(\tau, w) = c_0(w) + c_1(w)\tau$ is strictly affine
      linear in $\tau$ (both $B_0$ and every mod-3 triple have zero $\tau^2$ term),
      with $\deg(c_1) \le 2$ and $c_1(0) = P_2(X) \neq 0$. Thus $\Pr_w(c_1(w) \neq 0) \ge 3^{-2}$
      and solving linearly in $\tau$ gives smooth zero density $\ge 3^{-3}$ at
      digit $0$, hence $\ge 3^{-4}$ mod $9$ after one Hensel lift. Total cost:
      $(3 + \delta) + 4 = 7 + \delta \le 8 \le m + t$.
    - *$a = 1$:* Keep the original pair orientation (no partner in the $x$-row).
      Partition $\{X : X_1 \notin K\}$ into $E_1 = \{I(X) = 3^r W\}$ and
      $E_2 = \{I(X) \subsetneq 3^r W\}$, where $I(X) = \sum_{i=1}^q e_i \beta(u_i, V)$.
      Partition $E_1$ into antipodal pairs $\{X, \iota(X)\}$ under the
      measure-preserving involution $\iota(X_1, X_2, \dots, X_q) = (-X_1, X_2, \dots, X_q)$
      (free on $E_1$ since $3$ is odd and $X_1 \notin K$). For each pair, fix
      one representative $X^+$, pick $a_0 \in A$ with $\Gamma_1(X_1^+)(\bar{a}_0) \neq 0$,
      and pick $v_0^+ \in 3 V^q$ with $\sum_{i=1}^q e_i \beta(u_i^+, v_{0,i}^+) = -n \bar{a}_0$
      (possible as $n \bar{a}_0 \in 3^{r+1} W = 3 I(X^+)$). For $\iota(X^+)$,
      keep $a_0$ and all $(u_i, v_{0,i})$ ($i \ge 2$) unchanged and set
      $v_0^- = (-v_{0,1}^+, v_{0,2}^+, \dots, v_{0,q}^+) \in 3 V^q$ (taking exact
      inverse lifts for $u_1, v_{0,1}$). Because $3^2 \mid e_i$ and $v_{0,i} \in 3V$,
      the central constant $a_0^n \prod_{i=1}^q [u_i, v_{0,i}]^{e_i} \bmod 3^2 D$
      is well-defined independent of $A$-lifts and identical on both members of
      the pair (as $[g^{-1}, h^{-1}]^{e_1} \equiv [g, h]^{e_1} \pmod{3^2 D}$),
      while the $x$-row linear term $b_1 [a_0, X_1] \bmod 3D$ flips sign and
      all $T$-shifts carry $v_0 \in 3V$ (vanishing mod $3D$). Since $3$ is odd
      and $3 \nmid b_1$, on at least one member of each pair the shift
      $(x, v) \mapsto (x a_0^j, v \cdot v_0^j)$ has unit linear slope mod $3D$
      uniformly over the $3^r W$-kernel; Hensel lifting over $j \in \mathbb{Z}/9\mathbb{Z}$
      hits $0 \in D_2$ uniquely (exact density $1/9$ on the good member of each pair),
      giving conditional probability $\ge \frac{1}{2} \cdot (|3^r W| \cdot 3^2 \cdot |3^2 D|)^{-1} = \frac{3^m}{2|A|} \ge \frac{729}{2|A|}$
      averaged over $E_1$. On every $X \in E_2$, $n W \subseteq 3^{r+1} W = \Phi(3^r W)$
      implies $n W + I(X) \subsetneq 3^r W$ by Nakayama, so $[A \times V^q : K_W(X)] \le |3^r W|/3$.
      Whenever also $C_0(X, 0) = 0 \bmod 3$ (where $C_0 = C \bmod 3$ as in §21.1),
      §19.1 at $s = 2, h = 1$ costs $3^5$, giving conditional probability
      $\ge 3(|3^r W| \cdot 3^5 \cdot |3^2 D|)^{-1} = 3^{m-2}/|A| \ge 81/|A|$.
      Since $C_0(X_1, 0, \dots, 0) = 0$ for any $X_1 \notin K$, §8 gives
      $\Pr(X_1 \notin K \text{ and } C_0(X, 0) = 0) \ge 3^{-4} = 1/81$. Summing
      over $E_1$ and $E_2 \cap \{C_0(X, 0) = 0\}$ yields

          Pr(w = 1) · |A| ≥ (729/2) Pr(E_1) + 81 max(0, 1/81 − Pr(E_1)) ≥ 1.

This completes the unit-$x$-row case at arbitrary rank.

### 22.2. Divisible $x$-row on the enlarged domain $H$, and the case $h = 1$

Assume from now on that $p \mid b_i$ for every $i$. As in §§17 and 20.3, let
$H = \pi_V^{-1}(\Omega) \le G$, where $\Omega = (p^r V)[p]$, $|H| = |A| p^s$,
and sample $x$ uniformly in $H$. Recall modulo $p^t D$:
1. Every triple with an $H$-argument vanishes (since $\Omega \subseteq p^r V$ and $p^r D_t = 0$).
   So on this slice the triple sum involves only the residual letters, and the
   decomposition $B_0 + p^a C$ of §21.1 and its exponent $a$ apply to it as they
   stand. The exponent $a$ is defined only after $x$ has been restricted to $H$.
2. As in §20.3, $H$ centralizes $A$ modulo $p^tD$. For $x,y\in H$
   we have $[x,y]^p=[x^p,y]=1$ there since $x^p\in A$. Thus the
   class-two power correction vanishes as $p\mid\binom n2$ even at two.
   Consequently $x\mapsto x^n$ is a homomorphism $H\to E$, with
   $x^n=(x^p)^{n/p}\in p^r A$ before reduction.
3. $[x, u]$ is biadditive $H \times V \to E$ (since $\beta(\Omega, V) \subseteq p^r W$),
   and for $b_i = p b'_i$, $[x, u]^{b_i} = ([x, u]^p)^{b'_i} \equiv [x^p, u]^{b'_i} \pmod{p^t D}$
   (even at $p = 2$, because $[x^2, u] = [x, u]^2 [x, u, x]$ and $[x, u, x] \equiv 1 \pmod{2^t D}$).
   Since $x^p \in A$, $[x, u]^{b_i} \in D_t$ is biadditive on $H \times V$ modulo $p^t D$
   (at $p = 2$, $[(x_1 x_2)^2, u] \equiv [x_1^2, u][x_2^2, u][x_2, x_1, u] \equiv [x_1^2, u][x_2^2, u] \pmod{2^t D}$),
   and vanishes in $W$.
4. **Nakayama $A$-shift when $v_1$ enters the $x$-row:** If pair rotations or
   symplectic shears move $v_1$ into the $x$-row, its full coefficient $b_*$ remains
   divisible by $p$. When $t < d$ (so $t = r$), shifting $v_1 \mapsto v_1 a$ ($a \in A$)
   changes $[u_1, v_1]^{e_1} [x, v_1]^{b_*}$ by $[u_1, a]^{e_1} [x, a]^{b_*}$.
   Since $\Gamma_1(u_1) \neq 0$ and $v_p(e_1) = r$, $a \mapsto [u_1, a]^{e_1}$
   surjects onto $p^r D = p^t D$, while $x A \in p^r V$ and $p \mid b_*$ put
   $[x, a]^{b_*} \in p^{r+1} D = p(p^t D)$. By Nakayama on the cyclic $p$-group
   $p^t D$, $a \mapsto [u_1, a]^{e_1}[x, a]^{b_*}$
   still surjects onto $p^t D$ uniformly, while preserving all $V$-coordinates
   and triples. Reserve $|p^tD|=p^{d-t}$ for this final shift. Modulo
   $p^tD$ the available exponent beyond $|p^r W|$ is **$m+t+s$**.

For generator coordinates write $H_G$ for this sampling subgroup $H$.
First push $x$ uniformly to $H_G^{\rm ab}$ as in §17. All maps in $x$
above modulo $p^tD$ kill $[H_G,H_G]$. After fixing first endpoints,
restrict the power and pair homomorphism to the $W$-kernel before
regarding its values in $D_t$. No splitting of $E$ is used. Return
to uniform lifts for the final shift, which works at every lift.

**The case $h = 1$.** Run §19.2 and §19.4 with $x \in H$
instead of $x \in A$. By (3) above, for every tail $z_i \in U = \ker(v \mapsto \Gamma(v)(w))$
we have $[x, z_i]^{b_i} \equiv [x^p, z_i]^{b'_i} \in \Gamma_t(U)(W) \subseteq N_h$
and biadditive modulo $p^t D$, while $v_1$ never enters the $x$-row in §19.4.
Thus §19.4 succeeds whenever $m + s \ge 5h + 1 + 2\varepsilon(h)$. At $h = 1$,
$\varepsilon(1) = 0$, $m \ge r + 2 \ge 4$, and $s \ge 2$, so $m + s \ge 6 = 5(1) + 1$.
This settles $h = 1$.

**Arithmetic budget for $h \ge 2$.** Assume now $h \ge 2$. We claim

    m + s ≥ t + 5 + δ.                                           (22.1)

- If $\delta = 0$ ($t = d \le r$): $a_1 > r \ge t$, $a_2 \ge H = h \ge 2$,
  $a_3 \ge 1$ give $m \ge t + 3$, and $q_W \ge 1$ gives $s \ge 2$, so $m + s \ge t + 5$.
- If $\delta = 1$ ($t = r < d$): $H = h + (d - r) \ge 3$, so $a_2 \ge 3$.
  If $r \ge 3$, then $m \ge r + 3 + 1 = t + 4$ and $s \ge 2$ give $m + s \ge t + 6$.
  If $r = 2$, then $a_1 > 2$ and $a_2 \ge 3 > 2$ give $q_W \ge 2$, forcing
  $\binom{s}{2} \ge 2 \implies s \ge 3$, while $m \ge 2 + 2 + 1 = 5 = t + 3$,
  so again $m + s \ge t + 6 = t + 5 + \delta$.

By §21.3 on $x \in H$, the cases $a = t$ (cost $\delta + 2t$) and $a = t - 1$
(cost $3 + \delta + (2t + 1) = 2t + 4 + \delta$) are immediately covered by (22.1).
It remains to treat $0 \le a \le t - 2$.

### 22.3. Symplectic shears and the linear-in-$\tau$ witness lemma

Let $\mathcal{O}(w)$ be the orbit of $w$ under finite sequences of:
1. integral $\mathrm{SL}_2(\mathbb{Z})$ rotations of individual pairs $(u_m, v_m)$, and
2. integral symplectic shears $(u_i, v_i, u_j, v_j) \mapsto (u_i, v_i u_j^\eta, u_j, v_j u_i)$
   for $i \neq j$ with $v_p(e_i) \le v_p(e_j)$ and $e_i \eta \equiv e_j \pmod{\exp A}$
   (which exists since $G$ is a $p$-group).

Each move is an invertible Nielsen move in $F_k$, preserving $N_{w, G}(1)$, $x^n$,
and $p \mid b_m$ for all $m$. In class $3$,
$[u_i, v_i u_j^\eta]^{e_i} [u_j, v_j u_i]^{e_j}$ equals
$[u_i, v_i]^{e_i} [u_j, v_j]^{e_j} [u_i, u_j]^{e_i \eta - e_j}$ times triples
with coefficients $e_i \eta$, $e_j$, and $e_i \binom{\eta}{2}$. Here
$[u_i, u_j]^{e_i \eta - e_j} = 1$ in $G$, and every extra triple coefficient has
$p$-adic valuation at least $v_p(e_i) \ge r \ge t$ (including at $p = 2$, since
$\binom{\eta}{2} \in \mathbb{Z}$), so the pair part is preserved verbatim in $G$
modulo $p^t D$.

Keep $x \in H$ and work modulo $p^t D$, so that no triple contains $x$. The moves
above do not change $x$. They may change the $x$-row, which item 4 of §22.2
covers.
Replace $w$ by a representative $w^* \in \mathcal{O}(w)$ minimizing the
proportional valuation $a(w^*) \in \{0, 1, \dots, t\}$ of §21.1. If
$a(w^*) \in \{t, t - 1\}$, we are done by §22.2; assume $0 \le a = a(w^*) \le t - 2$.

**Lemma (Linear-in-$\tau$ proportional direction).** After at most two additional
symplectic shears (which preserve $a = a_{\min}$), there exist integral
$\mathrm{SL}_2(\mathbb{Z})$ pair orientations (first columns $l_m$, second
columns $w_m$), constant spare vectors $z^{(0)} \in V^\nu$, and a direction $S$
(either a partner shift $v_i \mapsto v_i + \tau X_i$ on some paired block $i$,
or a spare shift $z_s \mapsto z_s^{(0)} + \tau w_0$ on some spare $s$) such that
the proportional restriction

    g_X(τ) := C_0(X, τ S_X, z^(0)) = P_1(X) + P_2(X) τ + P_3(X) τ²  (mod p)

satisfies one of:
- *(Partner shift)* $P_3(X) \equiv 0$ identically as a polynomial in $X$, $\deg_X(P_2) \le 3$,
  and $\exists X^* \in V^q$ with $P_2(X^*) \neq 0$ (and $\Gamma_1(X_1^*) \neq 0$ if $\delta = 1$);
- *(Spare shift)* $\deg_X(P_3) \le 1$, $\deg_X(P_2) \le 2$, and $\exists X^* \in V^q$
  with $P_3(X^*) = 0$ and $P_2(X^*) \neq 0$ (and $\Gamma_1(X_1^*) \neq 0$ if $\delta = 1$).

**Proof.** Recall from §21.1 that on any two blocks $(i, j)$, the component of
$C_0$ on proportional inputs has the form
$A_{ij}(l_i, l_j) R_0(X_i, X_j) + B_{ij}(l_i, l_j) R_0(X_j, X_i)$, where $R_0$
is $R(X, Y) = T(X, Y, Y)$ divided by its $p$-adic content $p^c$ and reduced
mod $p$, and $A_{ij}, B_{ij}$ have bidegrees $(1, 2), (2, 1)$ (substituting $1$
for a singleton's direction). Write $\tilde{B}_{ij}(l_i, w_i; l_j) = B_{ij}(l_i + w_i, l_j) - B_{ij}(l_i, l_j) - B_{ij}(w_i, l_j)$.

*Case 1: Some two-block component $(i, j)$ on two paired blocks is nonzero.*
Prioritize a pair containing block $1$ if available. We first check whether
$(i, j)$ directly admits nonzero $(w_i, l_i, l_j)$ ($\det(l_i, w_i) = 1$) with
$B_{ij}(w_i, l_j) = 0$ and $(A_{ij}(w_i, l_j), \tilde{B}_{ij}(l_i, w_i; l_j)) \neq (0, 0)$,
allowing swapping $i \leftrightarrow j$.
- If $B_{ij} \equiv 0$ (and $A_{ij} \not\equiv 0$), pick any $(w_i, l_j)$ with
  $A_{ij}(w_i, l_j) \neq 0$.
- If $B_{ij}(\cdot, l_j)$ has a simple root $w_i \in \mathbb{F}_p^2 \setminus \{0\}$
  for some $l_j$, then $\tilde{B}_{ij}(l_i, w_i; l_j) \neq 0$ (even at $p = 2$).
- If $B_{ij}(w, l) = \mu(l) Q(w)$ has rank $1$ ($\mu \neq 0, Q \neq 0$), pick
  $l_j \in \ker \mu \setminus \{0\}$ (killing $B_{ij}(\cdot, l_j) \equiv 0$);
  this yields a direct witness unless $\mu(l)$ divides $A_{ij}(w, l)$, say
  $A_{ij}(w, l) = \mu(l) M(w, l)$ with $M$ bilinear. If $M \equiv 0$, swapping
  $i \leftrightarrow j$ gives $B'_{ji} = A_{ij} \equiv 0$ and $A'_{ji} = B_{ij} \not\equiv 0$
  (direct witness). If $M(w_0, \cdot)$ is linearly independent of $\mu$ for
  some $w_0$, then swapping $i \leftrightarrow j$ gives $B'_{ji}(l, w_0) = \mu(l) M(w_0, l)$
  with a simple root in $\ker \mu \setminus \{0\}$. Otherwise
  $A_{ij}(w, l) = c_1 \nu(w) \mu(l)^2$ ($c_1 \neq 0, \nu \neq 0$): swapping
  $i \leftrightarrow j$ and picking $l_i \in \ker \nu \setminus \{0\}$ kills
  $B'_{ji}(\cdot, l_i) = A_{ij}(l_i, \cdot) \equiv 0$ and gives
  $A'_{ji}(w_j, l_i) = \mu(w_j) Q(l_i) \neq 0$ (direct witness) unless $\nu \mid Q$;
  and if $\nu \mid Q$, either $Q$ has a simple root in $\ker \nu \setminus \{0\}$
  (already handled above) or $Q = c_2 \nu^2$ with $c_2 \neq 0$, which is
  *Exceptional Form 1* ($A_{ij} = c_1 \nu(w) \mu(l)^2$ and
  $B_{ij} = c_2 \nu(w)^2 \mu(l)$ with $c_1 c_2 \neq 0$).
- If $B_{ij}(w, l) = l_1 Q_1(w) + l_2 Q_2(w)$ has rank $2$ and no member has a
  simple root, then for each of the $p + 1 \ge 3$ points $[w_0] \in \mathbb{P}^1(\mathbb{F}_p)$
  the vanishing member is a nonzero scalar multiple of the square of
  a linear form vanishing at $w_0$. Over odd $p \ge 3$,
  three distinct squares are linearly independent (contradiction). Over $p = 2$,
  $B_{ij}$ must be a nondegenerate pure-square pencil $\sum N_{rs} w_r^2 l_s$,
  and applying the same cases after swapping $i \leftrightarrow j$ gives
  $A_{ij} = \sum M_{rs} w_r l_s^2$ with $M$ invertible. In the absence
  of a direct witness, for every nonzero $l$, $w^tNl=0$ implies
  $w^tMl=0$ on binary vectors. Both nonzero linear forms have the
  same kernel, hence agree over $\mathbb F_2$. Thus $Ml=Nl$ for every
  $l$, giving $M=N$ (*Exceptional Form 2*).

If $(i, j)$ is of Exceptional Form 1 or 2, orient $(i, j)$ so $\nu(l_i) = l_{i,2}$,
$\mu(l_j) = l_{j,2}$ (in Form 2, $M = N = I_2$), order $v_p(e_i) \le v_p(e_j)$,
and apply the symplectic shear $(u_i, v_i, u_j, v_j) \mapsto (u_i, v_i u_j^\eta, u_j, v_j u_i)$.
Set $u_j = 0$ (i.e., $l_{j, 1} = 0, l_{j, 2} = 1$): then $v_i + \eta u_j = v_i$,
every $B_0$-term on block $j$ vanishes (as it contains $u_j = 0$), and every
$B_0$-term on every other block remains proportional and vanishes. Hence at
$u_j = 0$, the sheared proportional component on $(i, j)$ is simply
$c_1 R(l_{i, 2} X_i, X_j + l_{i, 1} X_i) + c_2 R(X_j + l_{i, 1} X_i, l_{i, 2} X_i)$
divided by $p^c$ mod $p$ (with $c_1 = c_2 = 1$ in Form 2). By the exact identity
$R(X, Y + \lambda X) = R(X, Y) - \lambda R(Y, X)$ and $R(Y + \lambda X, X) = R(Y, X)$ (by trilinearity
and $T(X,X,X)=0$), the coefficient of $l_{j, 2} R_0(X_j, X_i)$
is $Q(l_{i, 1}, l_{i, 2}) = c_2 l_{i, 2}^2 - c_1 l_{i, 1} l_{i, 2}$. By minimality
of $a = a_{\min}$, the sheared word still has valuation $a$. Taking $l_j = (0, 1)$,
$l_i = (0, 1)$, $w_i = (-1, 0)$ (so $\det(l_i, w_i) = +1$) gives $Q(-1, 0) = 0$
and polarization $\tilde{Q}(l_i, w_i) = Q(-1, 1) - Q(0, 1) - Q(-1, 0) = c_1 \neq 0$
(in every characteristic, including $p = 2$ and alternating-mod-3 content $c \ge 1$).
If $1 \notin \{i, j\}$ and this shear turned a three-block $(1, i, j)$ term into
a new $(1, i)$ or $(1, j)$ two-block term, apply this step once more to that pair
(containing block $1$); thus after at most two shears we obtain a direct witness
$(w_i, l_i, l_j)$ on a pair $(i, j)$ such that either $1 \in \{i, j\}$ or no
paired two-block component touches block $1$.

Set $z^{(0)} = 0$ and, for every paired block $m \notin \{i, j\}$, choose a
nonzero root $l_m \in \mathbb{F}_p^2 \setminus \{0\}$ of the linear form
$B_{im}(w_i, l_m) = 0$. Then $P_3(X) = \sum_{m \neq i} B_{im}(w_i, l_m) R_0(X_m, X_i) \equiv 0$
identically, and $P_2(X_i, X_j) = \alpha R_0(X_i, X_j) + \beta R_0(X_j, X_i)$
with $(\alpha, \beta) \neq (0, 0)$ when $X_m = 0$ for $m \notin \{i, j\}$.
Check the witness $X^*$ with $X_1^* \notin K$ (when $\delta = 1$):
- If $1 \in \{i,j\}$, write the slope with $X_1$ first. For $j=1$
  interchange the two arguments and the coefficients $\alpha,\beta$,
  keeping the moving block fixed. In this order write $i=1$.
  For $\operatorname{rank} \Gamma_1 \ge 2$,
  if $\alpha \neq 0$ pick $X_j$ with $R_0(\cdot, X_j) \neq 0$, pick $X_1$ outside
  $\ker R_0(\cdot, X_j) \cup (K + \langle X_j \rangle)$, and shift $X_1 \mapsto X_1 + \lambda X_j$
  to kill $R_0(X_j, X_1)$ while preserving $R_0(X_1, X_j) \neq 0$ and $X_1 \notin K$;
  if $\alpha = 0$ pick $X_1 \notin K$ with $R_0(\cdot, X_1) \neq 0$ (§21.2) and
  $X_j$ with $R_0(X_j, X_1) \neq 0$. For $\operatorname{rank} \Gamma_1 = 1$,
  $T_0 = (\gamma \wedge \xi) \otimes \gamma$ gives
  $P_2(X_1, X_j) = (\gamma(X_1)\xi(X_j) - \xi(X_1)\gamma(X_j))(\alpha\gamma(X_j) - \beta\gamma(X_1))$;
  set $\gamma(X_1) = 1$, choose $\gamma(X_j)$ with $\alpha\gamma(X_j) - \beta \neq 0$,
  and pick $\xi(X_j)$ freely.
- If $1 \notin \{i, j\}$: no paired two-block term touches block $1$, so setting
  $X_m = 0$ ($m \notin \{1, i, j\}$) makes $P_2(X_1, X_i, X_j) = P_2(0, X_i, X_j) + L(X_1, X_i, X_j)$
  affine linear in $X_1$. For odd $p$, $P_2(X_1) + P_2(-X_1) = 2 P_2(0) \neq 0$.
  For $p = 2, \ell \ge 2$, an affine linear form nonzero at $0$ cannot vanish on
  all of $V \setminus K$. For $p=2,\ell=1$, the normalized three-block
  term still lies in the span of the cyclic permutations of
  $(\gamma\wedge\xi)\otimes\gamma$. Indeed skew symmetry and Jacobi
  reduce to the first two cyclic tensors before division. For vectors
  $e,f$ with $(\gamma,\xi)$ coordinates $(1,0),(0,1)$ the evaluations
  at $(f,e,e)$ and $(e,e,f)$ isolate the first and second tensors modulo
  two. Successive reduction therefore forces both scalar coefficients
  to be divisible by $2^a$ before normalization.
  Write $P_2(X_1, X_i, X_j) = A_1 + \xi(X_1) B_1$
  at $\gamma(X_1) = 1$; if $B_1 \not\equiv 0$ choose $\xi(X_1)$, and if $B_1 \equiv 0$
  then the coefficients of the first and third cyclic permutations
  agree since their sum times $\gamma_i\gamma_j$ is $B_1$. Jacobi
  leaves a multiple of the middle permutation. Thus
  $P_2 = (\gamma_i \xi_j + \xi_i \gamma_j)(\alpha \gamma_j + \beta \gamma_i + c)$,
  which takes value $1$ for some $(\gamma_i, \gamma_j) \neq (0, 0)$ and suitable
  $(\xi_i, \xi_j)$ for all $(\alpha, \beta) \neq (0, 0)$ and $c \in \mathbb{F}_2$.

*Case 2: No paired-paired two-block component; some paired-single $(i, s)$ component is nonzero.*
Prioritize $i = 1$ if available. Write $C_0|_{i, s} = A_{is}(l_i) R_0(X_i, z_s) + B_{is}(l_i) R_0(z_s, X_i)$.
- If $B_{is} \equiv 0$ and $A_{is} \not\equiv 0$: vary paired block $i$ along $w_i$
  with $A_{is}(w_i) \neq 0$. Choose $z_s^{(0)}$ with
  $R_0(\cdot,z_s^{(0)})\ne0$ and $X_i$ detected by this form, outside
  $K$ if required. Set other spares to zero. Then $P_3 \equiv 0$.
- If $B_{is} \not\equiv 0$ and $\exists l_i$ with $A_{is}(l_i) = 0, B_{is}(l_i) \neq 0$:
  set $z^{(0)} = 0$, vary spare $z_s = \tau w_0$, choose $l_m \in \ker A_{ms}$ ($m \neq i$);
  then $P_3 \equiv 0$ and $P_2|_{X_i} = B_{is}(l_i) R_0(w_0, X_i)$.
  Choose $X_i$ as in §21.2, outside $K$ if required, and $w_0$
  with $R_0(w_0,X_i)\ne0$.
- If $A_{is} \mid B_{is}$ with a simple root $w_i \in \ker A_{is}$: vary paired
  block $i$ along $w_i$ ($l_i \notin \ker A_{is}$, $z_s^{(0)} \neq 0$); then $P_3 \equiv 0$
  and $P_2|_{X_i} = \tilde{B}_{is}(l_i, w_i) R_0(z_s^{(0)}, X_i)$.
  Again choose $X_i$ as in §21.2 and take $z_s^{(0)}$ with
  $R_0(z_s^{(0)},X_i)\ne0$.
- If $B_{is} = c A_{is}^2$ ($c \neq 0$): set $z^{(0)} = 0$, vary spare $z_s = \tau w_0$,
  take $l_i \notin \ker A_{is}$ and $l_m \in \ker A_{ms}$ ($m \neq i$). Pick $X_i^*$
  ($X_1^* \notin K$ if $i = 1$) with $R_0(\cdot, X_i^*) \neq 0$, pick $w_0$ with
  $R_0(w_0, X_i^*) \neq 0$, and shift $w_0 \mapsto w_0 + \lambda X_i^*$ to kill
  $R_0(X_i^*, w_0) = 0$. Then $P_3(X) = A_{is}(l_i) R_0(X_i, w_0)$ has degree $\le 1$
  (possibly $P_3 \equiv 0$, so $\{P_3 = 0\}$ has codimension $\le 1$) and vanishes
  at $X^*$, while $P_2(X^*)$ is nonzero of degree $\le 2$.

When $\delta = 1$ and $i \neq 1$, no $(1, m)$ or $(1, s)$ two-block term exists,
so $P_2(X_1, X_i)$ is affine linear in $X_1$. As in Case 1, this admits $X_1^* \notin K$
except possibly at $p = 2, \ell = 1$ when the linear $X_1$-term is nonzero — in
which case the three-block component $(1, i, s)$ is nonzero, and varying block $1$
with $z_s^{(0)} \neq 0$ gives $P_3 \equiv 0$ identically (as no two-block term
touches block $1$) and a nonzero trilinear $P_2(X_1^*, X_i^*)$ with $X_1^* \notin K$.
For this fallback choose fresh orientations. Use the previously detected
direction of block $1$ as its moving column, complete to determinant one
and keep the detected block $i$ direction. Hold the detected spare vector
constant even when the previous starting value was zero. All other blocks
can be set to zero at the witness. The resulting nonzero linear form on
$X_1$ is nonzero somewhere outside $K$.

*Case 3: No two-block component involves any paired block; some single-single $(z_r, z_s)$ component is nonzero.*
Write $C_0|_{r, s} = \alpha R_0(z_r, z_s) + \beta R_0(z_s, z_r)$ with $\alpha \neq 0$.
Pick $z_s^{(0)}, w_0$ with $R_0(w_0, z_s^{(0)}) \neq 0$ and shift $w_0 \mapsto w_0 + \lambda z_s^{(0)}$
to kill $R_0(z_s^{(0)}, w_0) = 0$. Varying $z_r = \tau w_0$ (other spares $0$)
gives $P_3 \equiv 0$ identically and $P_2(0) = \alpha R_0(w_0, z_s^{(0)}) \neq 0$.
When $\delta = 1$, $P_2(X_1, 0, \dots, 0)$ is affine linear in $X_1$; if $p = 2, \ell = 1$
and its linear term is nonzero, the three-block term $(1, r, s)$ is nonzero, so
varying block $1$ instead, with the spares held at the constant values
$z_r = w_0$ and $z_s = z_s^{(0)}$, gives $P_3 \equiv 0$ and $P_2(X_1^*) \neq 0$
with $X_1^* \notin K$.

*Case 4: Purely three-block $C_0$ (no two-block components at all).*
Then $P_3 \equiv 0$ identically for every choice of varied block and directions.
Pick a surviving three-block component (prioritizing one containing block $1$
if available) and vary block $1$ (or any block in the component, leaving $X_1^* \notin K$
free if block $1$ is absent). Trilinearity and the fact that $V \setminus K$
spans $V$ yield $X^*$ with $P_2(X^*) \neq 0$ and $X_1^* \notin K$. $\square$

### 22.4. Counting, shifting the origin to $\tau_0$, and completion

Apply the Lemma of §22.3 and rotate each pair by $\mathrm{SL}_2(\mathbb{Z})$ to
match $(l_m, w_m)$. By §8 (noting that in the spare case $\deg_X(P_3) \le 1$,
so $\{P_3 = 0\}$ has codimension $0$ or $1$ and its indicator has degree $0$ or
$p - 1$), the fraction of first endpoints $X \in V^q$ satisfying
($P_2(X) \neq 0$ in the partner case, or $P_3(X) = 0$ and $P_2(X) \neq 0$ in the
spare case) and $\Gamma_1(X_1) \neq 0$ (if $\delta = 1$) is at least

    p^(−3−δ).                                                    (22.2)

For each retained $X$, since $P_3(X) = 0$ and $P_2(X) \neq 0$, the linear equation
$P_1(X) + P_2(X) \tau \equiv 0 \pmod p$ has a unique solution $\tau_0 \in \{0, \dots, p - 1\}$.
Impose the $p^r W$-equation on $Y = (x, v, z) \in H_G^{\rm ab} \times V^q \times V^\nu$
(cost $\le |p^r W|$). On its kernel $K_W(X)$, set the translated origin to

    Y_0'(X) = (1, 0, z^(0)) + τ_0 S_X ∈ K_W(X),

lifting coordinates modulo $p^M$ and including $S_X$ as a redundant generator
$e_\tau$ as in §21.3. Because $Y_0'(X) + \tau S_X = (1, 0, z^{(0)}) + (\tau_0 + \tau) S_X$
lies on the exact same proportional line, $B_X(Y_0'(X) + \tau S_X) \equiv 0 \pmod{p^t}$
vanishes coefficientwise on the $\tau$-axis, while
$C(X, Y_0'(X)) \equiv P_1(X) + P_2(X)\tau_0 \equiv 0 \pmod p$ and
$\partial_\tau C(X, Y_0'(X)) \equiv P_2(X) \not\equiv 0 \pmod p$.

Run the $a$-step singular quadratic division loop of §21.3:
- An early smooth quadratic exit at $b < a$ costs at most $2b + 3 + (t - b - 1) = t + b + 2$.
- Reaching digit $a$ preserves the $\tau$-axis and exits via the smooth cubic
  zero at $Y_0'(X)$ with cost at most $2a + 5 + (t - a - 1) = t + a + 4 \le 2t + 2$.

Combined with (22.2), the exponent beyond $|p^r W|$ for the count
modulo $p^tD$ is at most

    (3 + δ) + (2t + 2) = 2t + 5 + δ ≤ m + t + s

by (22.1). The final $A$-shift of §22.2
costs the reserved $p^{d-t}$. The product
$|p^rW|p^{m+t+s}p^{d-t}=|H_G|$ accounts for every factor. In the
unit-row application use $H_G=A$ and replace $s$ here by zero.
This gives $\Pr(w = 1 \mid x \in H_G) \ge 1/|H_G|$. Multiplying by
$\Pr(x \in H_G) = |H_G|/|G|$ proves

    Pr(w = 1) ≥ 1/|G|,

which is the bound $N_{w,G}(1) \ge |G|^{k-1}$ for the $p$-group $G$. $\square$

# Part II. The third layer is elementary abelian of rank two

## 23. Setting and slice counts

Commutators are $[a,b]=a^{-1}b^{-1}ab$ and $[a,b,c]=[[a,b],c]$. Induced
homomorphisms of abelian groups are written additively. Throughout Part II,
$G$ is a finite $p$-group of nilpotency class at most three, $p$ is any
prime, $A=G'$, $D=[A,G]\le Z(G)$, $W=A/D$, $V=G/A$, $W_1=W/pW$ and
$V_1=V/pV$. The commutator induces an alternating biadditive map
$\beta:V\times V\to W$ with spanning image, and its reduction is
$\beta_1:V_1\times V_1\to W_1$. The action is
$\Gamma_1:V_1\to\operatorname{Hom}(W_1,D/D^p)$,
$\Gamma_1(v)(\bar a)=[a,v]$. In the theorems about rank two $D\cong C_p^2$,
so $D/D^p=D$. Put

$$R_W=\bigcap_{v\in V_1}\ker\Gamma_1(v),\quad w_1=\dim W_1,\quad
w_{\mathrm{eff}}=\dim(W_1/R_W),\quad K=\ker\Gamma_1,\quad
h=\operatorname{codim}K .$$

The group $pA+D$ centralizes $G$ when $D$ has exponent $p$, so
$p^{w_{\mathrm{eff}}}=|A/(A\cap Z(G))|$. This is the paper's $p^\omega$.

A Nielsen change of variables and the Smith form for the last $k-1$ letters
bring any word to

$$w=x^n\prod_{i=1}^{q}[x,u_i]^{b_i}\prod_{j=1}^{\nu}[x,z_j]^{c_j}
\prod_{i=1}^{q}[u_i,v_i]^{e_i}\,T(x,u,v,z),$$

where $v_p(e_1)\le v_p(e_2)\le\dots$, $T$ is a product of triple
commutators, and a determinant-one change inside each pair has removed the
factors $[x,v_i]$. The $z_j$ are the spare letters. The $x$-row is
*divisible* if $p$ divides every $b_i$ and $c_j$, and is a *unit* row
otherwise.

For an element $x\in A$ every triple with an entry $x$ is trivial. If
$x$ is uniform in $A$ and the probability of $w=1$ is at least $1/|A|$ then
the probability over $G^k$ is at least $1/|G|$. The same holds for any
subgroup $H$ in place of $A$. We call this restriction to a slice.

### 23.2. A slice with a unit pair

**Lemma.** Suppose $p\mid n$ and the first $q_1\ge1$ pairs have $p\nmid e_i$.
Let $C\le V[n]$ be a subgroup with $\beta(C,C)=0$, for example a cyclic
group of order $p$, and let $\rho$ be the probability that
$\sum_{i\le q_1}[A,u_i]=D$ for independent uniform $u_i$. Then

$$\Pr_{G^k}(w=1)\ \ge\ |C|\,\rho/|G| .$$

**Proof.** Put $H=\pi_V^{-1}(C)$, so $|H|=|C||A|$ and $[H,H]\le D$. Thus
$H/D$ is abelian and $x\mapsto x^nD$ is a homomorphism $H\to W$, since
$n$ kills $C$. For fixed first endpoints and spares the word modulo $D$ is
a homomorphism $H\times G^q\to W$ in $(x,v_1,\dots,v_q)$. Its kernel has
density at least $1/|W|$. Keep the $u_i$ with $\sum_{i\le q_1}[A,u_i]=D$.
Replacing $v_i$ by $v_ia_i$, with $a_i\in A$ independent and uniform for
$i\le q_1$, preserves this kernel, the $x$-row and all triples. It
multiplies the word by $\prod_i[u_i,a_i]^{e_i}$, which is uniform on $D$
because the $e_i$ are prime to $p$. Hence the density of $w=1$ is at least

$$\frac{|C||A|}{|G|}\cdot\frac{\rho}{|W||D|}=\frac{|C|\rho}{|G|}.\qquad\square$$

### 23.3. The case $p^rW=0$

**Theorem 23.3 (All arities at $w_+ = 0$ for $D = C_p^2$).**
Let $G$ be a finite class-$\le 3$ $p$-group ($p \ge 2$) with $D = [A, G] \cong C_p^2$,
and let $w \in F_k$ ($k \ge 1$) have intermediate pair valuation
$1 \le r = v_p(e_1) < \min(v_p(n), v_p(\exp A))$ with $p^r W = 0$ ($w_+ = 0$,
so $|W| = p^m$, $\exp(A) = p^{r+1}$, $p^{r+1} \mid n$). Then $N_{w, G}(1) \ge |G|^{k-1}$.

**Proof.** On $x \in A$, $x^n = 1$, $[x, u_i]^{b_i}, [x, z_j]^{c_j} \in D$,
$[u_i, v_i]^{e_i} \in D$ (since $p^r W = 0$ and $D^p = 1$, $a \mapsto a^{p^r}$
kills $p A + D$ and induces $\mathbb{F}_p$-linear maps $\theta_i : W_1 \to D$,
so $[u_i, v_i]^{e_i} = \theta_i(\beta_1(u_i, v_i))$ is alternating bilinear on
$V_1$), and $T \in D$ is trilinear on $V_1^3$. Thus $w \in D$ everywhere on
$A \times G^{k-1}$, with target $\Pr_{A \times G^{k-1}}(w = 1) \ge p^{-(m+2)}$.
1. *$m \ge 4$:* Warning on $2$ cubics vanishing at $0$ gives $p^{-6} \ge p^{-(m+2)}$.
2. *$w_{\mathrm{eff}} = 1$:* Use §25.1, whose proof does not use this section.
3. *$m \in \{2, 3\}$ and $w_{\mathrm{eff}} \ge 2$:* Since $p^r W = 0$ and
   $\exp(A) = p^{r+1}$ force $\exp(W) = p^r$, we have $m \ge r + (w_1 - 1)$, so
   either $r = 1$ or $(r = 2, m = 3, w_1 = w_{\mathrm{eff}} = 2)$ .
   There are three arguments. Extra residual pairs add only the bilinear terms above,
   preserving the degree bounds and the common zero.
   - *Unit $x$-row (some $p \nmid b_i$ or $p \nmid c_j$):* On $x \in A$,
     $B = \sum b_i u_i + \sum c_j z_j$ is uniform in $V_1$. Lemma N11a (§R13.8) supplies a two-column minor nonzero somewhere. It is a nonzero polynomial of degree two, so the support bound of the conventions gives
     $\Pr(\operatorname{rank} \Gamma_1(B) = 2) \ge p^{-2}$, and $\bar{x} \mapsto \Gamma_1(B)(\bar{x})$
     surjects onto $D$ ($p^{-2}$), giving $p^{-4} \ge p^{-(m+2)}$.
   - *Divisible $x$-row, $r = 1$ ($W \in \{C_p^2, C_p^3\}$):* Restrict
     $x \in G_1 = \pi_V^{-1}(V[p])$ (prob $p^d / |V|$, where $\binom{d}{2} \ge w_1 \ge 2 \implies d \ge 3$).
     On $G_1 \times G^{k-1}$, $w \in D$ factors through $V[p] \times V_1^{k-1}$
     as two cubics vanishing at $0$ (including at $p = 2$, where
     $(x_1 x_2)^4 = x_1^4 x_2^4 [x_2, x_1]^2$ has degree $\le 2$ on $V[2]$);
     Warning gives $p^{-6}$, total $(p^d / |V|) p^{-6} = p^{d+m-4}/|G| \ge p/|G|$.
   - *Divisible $x$-row, $r = 2$ ($W \cong C_{p^2} \times C_p$, $m = 3$, $w_1 = w_{\mathrm{eff}} = 2$):*
     On $x \in A$, $x^n = 1$ and the $x$-row vanishes. By the splits
     constructed in the proof of Theorem N4 (§R13.3) on
     $W_1 \cong \mathbb{F}_p^2$, either $V_1 = T_0 \oplus S_0$ admits a full
     2-split with $\beta_1(T_0, T_0) = 0$ (killing both $\theta_i(\beta_1(t_{u_i}, t_{v_i}))$
     and $T(t)$, giving $p^{-4} > p^{-5}$), or $h = 3, \operatorname{rank}(A) = 1$,
     where $S_0 = K_{(0, 1)}$ (codim $1$) and a $1$-dim complement $T_0$
     ($\beta_1(T_0, T_0) = 0$) give $p^{-5}$ by the counting argument
     of Lemma N3 (§R13.3) ($c = 1$). Indeed, for fixed $T_0$ components each extra
     pair has degree at most two in the $S_0$ variables and vanishes
     when they are zero. $\square$

### 23.4. Enlarged-slice joint count, 2-split joint count, and single-pair bound ($w_+ \ge 1$)

Let $G$ be a finite class-$\le 3$ $p$-group ($p \ge 2$) with $D = [A, G] \cong C_p^{r_D}$
($r_D \ge 1$), and $w \in F_k$ ($k \ge 1$) with $1 \le r = v_p(e_1) < \min(v_p(n), v_p(\exp A))$
and $b'_i = 0$ (no $v_i$ in the $x$-row). Set $p^m = |W[p^r]|$,
$E = p^r A + D \le A$ ($|E| = |p^r W| p^{r_D}$), $P = p^r W / p^{r+1} W$
($w_+ = \dim_{\mathbb{F}_p} P \ge 1$), $\delta = \dim_{\mathbb{F}_p}(D / (D \cap p E)) \in \{0, \dots, r_D\}$
(so $|p E| = |p^r W| p^{r_D - w_+ - \delta}$), $\Omega = (p^r V)[p]$ ($s = \dim \Omega$,
$w_+ \le \binom{s}{2}$), and $H = \pi_V^{-1}(\Omega)$ ($|H| = |A| p^s = |p^r W| p^{m + s + r_D}$).

As in §17.1, on $H \times G^{k-1}$:
$[H, A] = 1$, all triples with an $H$-entry vanish, $[H, H] \le D$,
$x \mapsto x^n$ is a homomorphism $H \to E$ (since $p^2 \mid n \implies p \mid \binom{n}{2}$
for all $p \ge 2$), $(x, g) \mapsto [x, g]$ is biadditive $H \times G \to E$,
and $(u_i, v_i) \mapsto [u_i, v_i]^{e_i}$ is alternating biadditive $G \times G \to E$.
Hence $w \in E$ everywhere on $H \times G^{k-1}$, and $w \bmod p E$ factors
through the $\mathbb{F}_p$-vector space $H_{\mathrm{ab}} \times V_1^{k-1}$
(where $H_{\mathrm{ab}} = H / (H^p [H, H])$).

**Theorem 23.4 (Enlarged-slice joint counts for $D \cong C_p^{r_D}$, $w_+ \ge 1$).**
Put $\sigma(P) := \Pr_{y \in V}(p^r \beta(y, V) \text{ surjects onto } P)$.
1. *(Plain Joint Count):* $\Pr_{G^k}(w = 1) \ge \sigma(P) \cdot p^{m + s - w_+ - 2 \delta} / |G|$.
2. *(Hyperplane-Complement 2-Split Joint Count):* If a fraction $\sigma_{c_0}$
   of $y \in G$ satisfy both $p^r \beta(y, V) = P$ and the existence of a
   complementary hyperplane $S_0 \le V_1$ ($V_1 = \mathbb{F}_p \bar{y} \oplus S_0$)
   with $c_0$ independent functionals in $D^*$ killing $[[S_0, S_0], S_0]$, then
   $$\Pr_{G^k}(w = 1) \ge \frac{\sigma_{c_0} \cdot p^{m + s - w_+ - 2 \delta + \max(0, c_0 + \delta - r_D)}}{|G|}.$$
3. *(Single-Pair Enlarged-Slice Count):* If $q = 1$ and $p \mid c_j$ for all
   spares $z_j$, then $\Pr_{G^k}(w = 1) \ge p^{m + s - 2 r_D} / |G|$ (closing
   all **$m + s \ge 2 r_D$** — i.e., $m + s \ge 4$ for $D = C_p^2$).

**Proof.**
For (1), fix $y = u_1$ with $p^r \beta(y, V)$ surjecting onto $P$ (prob
$\sigma(P)$). On $H_{\mathrm{ab}} \times V_1^{k-2}$, the $w_+$ coordinates of
$w \bmod p E$ in $P$ have degree $\le 2$, the $\delta$ extra coordinates in
$D / (D \cap p E)$ have degree $\le 3$, and $(x, v_1, u_{\ge 2}, v_{\ge 2}, z) = 1$
is a common zero; Warning gives $\Pr(w \in p E \mid y) \ge p^{-(2 w_+ + 3 \delta)}$.
Let $J_y = \{[y, g]^{e_1} : g \in G\} \le E$. Since $J_y$ surjects onto $P$,
Nakayama on the finite $p$-group $p^r W$ gives $J_y+D=E$. As $pD=0$,
$pE=p(J_y+D)\subseteq pJ_y$, and $J_y\le E$ gives the reverse inclusion.
Thus the homomorphism
$g \mapsto [y, g^p]^{e_1} = ([y, g]^{e_1})^p$ surjects $G \to p E$. Shifting
$v_1 \mapsto v_1 g^p$ ($g \in G$ uniform) preserves $\{w \in p E\}$, all triples
(as $D^p = 1$), and the $x$-row (as $b'_1 = 0$), and hits $1 \in p E$ with
exact probability $1/|p E|$. Multiplying $(|H|/|G|) \sigma(P) p^{-(2 w_+ + 3 \delta)} / |p E|$
yields $\sigma(P) p^{m + s - w_+ - 2 \delta} / |G|$.

For (2), write every free variable as $y^t s$ ($t \in \{0, \dots, p-1\}$,
$s \in \tilde{S}_0$). Fixing $t$, setting $(x, s) = (1, 1)$ puts all variables
in $\langle y \rangle$ so $w = 1$; on $H_{\mathrm{ab}} \times S_0^{k-2}$, every
functional in $U_S \cap (D \cap p E)^\perp$ (dimension $c_{\mathrm{eff}} \ge \max(0, c_0 + \delta - r_D)$)
kills all cubic $s$-terms, reducing the degree sum in $E/pE$ to
$2 w_+ + 3 \delta - c_{\mathrm{eff}}$. Averaging over $t$ and applying the
same $v_1 \mapsto v_1 g^p$ fill proves (2).

For (3), fix any $y = u_1 \in G$. Because $x \in H$ has $p(x A) = 0$ and
$p \mid c_j$, $c_j \beta(x, z_j) = 0$ in $W$, so the $p^r W$-equation
$x^n D + b_1 \beta(x, y) + e_1 \beta(y, v_1) = 0 \in p^r W$ depends only on
$(x, v_1) \in H \times G$, with kernel $K_W(y)$ of index $\le |p^r W|$. On
$K_W(y)\times G^\nu$, $w$ takes values in $D$. The three factors above
together restrict to a homomorphism $K_W(y)\to D$. Each spare term
$[x,z_j]^{c_j}=[x^p,z_j]^{c_j/p}$ is biadditive into $D$ since $x^p\in A$.
Thus the field variables are the elementary abelian quotient
$K_W(y)/(K_W(y)^p[K_W(y),K_W(y)])$ and $V_1^\nu$, with the partner
coordinate in $V_1$ linear on the former. The degree is at most three,
and the identity is a common zero. Warning gives $p^{-3r_D}$, which
multiplied by $|H|/(|G|\,|p^rW|)=p^{m+s+r_D}/|G|$ gives the claim. $\square$

**Corollary 23.4a.** Let $D\cong C_p^2$,
$1\le r=v_p(e_1)<\min(v_p(n),v_p(\exp A))$ and $w_+\ge1$. Then
$N_{w,G}(1)\ge|G|^{k-1}$ in each of these cases, for every $k$ and $p$:

1. $w_+=1$ and $m+s\ge6$;
2. $w_+=2$ and $m+s\ge7$.

**Proof.** Use Theorem 23.4(1) with $\delta\le2$. For $w_+=1$ the radical of
the nonzero alternating form $p^r\beta$ on $L$ has codimension at least two,
so $\sigma(P)\ge1-p^{-2}$ and the numerator is at least
$(1-p^{-2})p\ge3/2$. For $w_+=2$, a contraction $p^r\beta(y,\cdot)$ fails to
be onto $P$ exactly when $y$ lies in the radical of $\chi\circ p^r\beta$ for
some nonzero $\chi\in P^*$. If $p\ge3$, the union bound over $p+1$ lines
gives $\sigma(P)\ge1-(p+1)/p^2\ge5/9$. If $p=2$, there are three
nonzero $\chi$, and their radicals $R_1,R_2,R_3$ have even positive
codimension. Any two of them meet in the common radical $R$ of codimension
$c$, so $\sigma(P)=1-\sum_i2^{-\operatorname{codim}R_i}+2\cdot2^{-c}$.
Suppose all three have codimension two. They are distinct, since a plane
carries only one nonzero alternating form over $\mathbb F_2$. Also $c\ne4$,
since otherwise the sum of two of the forms would have rank four. Thus $c=3$
and $\sigma(P)=1-3/4+1/4=1/2$. If exactly two have codimension two, then
$c\le4$, so the third has codimension four and
$\sigma(P)=1-9/16+2/16=9/16$. If at most one has codimension two, then
$\sigma(P)\ge1-(1/4+1/16+1/16)=5/8$. In every
case $\sigma(P)\ge1/2\ge1/p$, and the numerator
$\sigma(P)p^{m+s-6}$ is at least one. $\square$

## 24. Two generators in the middle layer

This section treats $D\cong C_p^2$ and $\dim W/pW=2$ in the intermediate
range $1\le r=v_p(e_1)<\min(v_p(n),v_p(\exp A))$. The notation is that of
§23. A *bilinear 2-split* is a decomposition $V_1=T_0\oplus S_0$ on which
$\beta_1(T_0,T_0)=\beta_1(S_0,S_0)=0$. Theorem 24.1 uses such a
decomposition to count, Lemma 24.2 constructs one, and Corollary 24.2a
combines them.

### 24.1. Bilinear 2-split joint count (arbitrary rank $r_D$, arbitrary $w_+ \ge 1$)

Keep the setup of §23.4: $G$ a finite class-$\le 3$ $p$-group with
$D = [A, G] \cong C_p^{r_D}$ ($r_D \ge 1$), $w \in F_k$ with
$1 \le r = v_p(e_1) < \min(v_p(n), v_p(\exp A))$, $b'_i = 0$ (no $v_i$ in the
$x$-row), $E = p^r A + D$, $P = p^r W / p^{r+1} W$ ($\dim P = w_+ \ge 1$),
$\delta = \dim(D / (D \cap p E)) \le r_D$, $L = V / (p V + V[p^r])$ ($\dim L = s$),
$\Omega = (p^r V)[p]$ ($\dim \Omega = s$), $H = \pi_V^{-1}(\Omega)$ ($|H| = |p^r W| p^{m + s + r_D}$).

**Theorem 24.1 (Bilinear 2-Split Joint Count).**
Suppose $V_1 = T_0 \oplus S_0$ is a subspace decomposition satisfying BOTH

    β₁(T₀, T₀) = 0   and   β₁(S₀, S₀) = 0   in W₁ = W / p W.

Put $L_S := \pi_L(S_0) \le L$, $d_T := \dim_{\mathbb{F}_p}(L / L_S)$, and
$\tau(T_0, S_0) := \Pr_{t \in T_0}(p^r \beta(t, S_0) = P)$. Then:
1. *(Divisible $x$-row: $p \mid b_i, c_j$ for all $i, j$):*
   $$\Pr_{G^k}(w = 1) \;\ge\; \frac{\tau(T_0, S_0) \cdot p^{m + s - \delta}}{|G|}.$$
2. *(Arbitrary $x$-row, unit or divisible):*
   $$\Pr_{G^k}(w = 1) \;\ge\; \frac{\tau(T_0, S_0) \cdot p^{m + s - \min(w_+, d_T) - \delta}}{|G|}.$$

**Proof.**
Write every letter $g_m \in G$ ($u_1, v_1, u_2, v_2, \dots, u_q, v_q, z_1, \dots, z_\nu$,
including $u_1$) uniquely as $g_m = t_m s_m$ with $t_m$ ranging over a fixed
set of coset representatives for $T_0$ and $s_m \in \tilde{S}_0 := \pi_{V_1}^{-1}(S_0)$.
Fix $t = (t_{u_1}, t_{v_1}, \dots, t_{z_\nu})$ such that $p^r \beta(t_{u_1}, S_0) = P$
(probability $\tau(T_0, S_0)$).

1. *Common zero at $(x, s) = (1, 1)$:* Since $\beta_1(T_0, T_0) = 0$, every
   $[t_a, t_b]$ lies in $p A + D$, so $[t_a, t_b]^{e_i} \in (p A + D)^{p^r} = p^{r+1} A \subseteq p E$
   (using $r \ge 1$ and $D^p = 1$), and every triple $T(1, t)$ vanishes in $D$.
   Thus $w(1, t) \in p E$.
2. *Invariance of $P$-surjectivity on all of $\tilde{S}_0^{k-1}$:* Since
   $\beta_1(S_0, S_0) = 0$, we have $p^r \beta(s_{u_1}, s') \in p^{r+1} W$ for
   all $s_{u_1}, s' \in \tilde{S}_0$. Hence for **every** $s_{u_1} \in \tilde{S}_0$
   and $s' \in \tilde{S}_0$,
   $$p^r \beta(t_{u_1} s_{u_1}, s') \equiv p^r \beta(t_{u_1}, s') \pmod{p^{r+1} W},$$
   so $p^r \beta(u_1, V) \supseteq p^r \beta(u_1, S_0) = p^r \beta(t_{u_1}, S_0) = P$
   holds for every $s \in \tilde{S}_0^{k-1}$, so no extra indicator polynomial is needed in Warning's theorem.
3. *Exact polynomial coordinates and degree count in $E / p E$:* Parameterize
   $x \in H$ bijectively as $x = h_1^{\xi_1} \cdots h_s^{\xi_s} a$ where
   $h_1, \dots, h_s \in H$ lift an $\mathbb{F}_p$-basis of $\Omega = H / A \cong \mathbb{F}_p^s$,
   $\xi = (\xi_1, \dots, \xi_s) \in \{0, \dots, p - 1\}^s$, and $a \in A$
   (descending to $\bar{a} \in A / (p A + D) \cong W_1$ uniformly); likewise
   parameterize each $s_m \in \tilde{S}_0$ as
   $s_m = \prod_\ell e_\ell^{\zeta_{m, \ell}} \cdot c_m$ with $e_\ell$ lifting
   an $\mathbb{F}_p$-basis of $S_0$, $\zeta_m \in \mathbb{F}_p^{\dim S_0}$, and
   $c_m \in G^p A$. Because $r \ge 1$, $\Omega = (p^r V)[p] \subseteq p V$, so
   every $h_j$ lies in $G^p A$. Since $D^p = 1$, every weight-$3$ triple
   involving any $h_j$ vanishes identically in $D$, and $x \mapsto x^n$ is an
   exact homomorphism $H \to E$ (even at $p = 2, r = 1$, where $[x_2, x_1] \in D$
   is killed by raising to $p^r \ge 2$ and $[x_2, x_1]^2 = [x_2^2, x_1][x_2, x_1, x_2]^{-1} = 1$),
   with $a^n \in p^{r+1} A \subseteq p E$. Similarly, for every $c_m \in G^p A$,
   $[h_j, c_m] \in p E$ and $[t_a, c_m]^{e_i} \in p E$; and because
   $\beta_1(S_0, S_0) = 0$, every pair term $[s_a, s_b]^{e_i}$ lies in
   $p^{r+1} A \subseteq p E$ and every pure-$S_0$ triple $[[S_0, S_0], S_0]$
   vanishes in $D$. Hence modulo $p E$, $w(x, t s)$ depends ONLY on
   $(\xi, \bar{a}, \zeta) \in \mathbb{F}_p^s \times W_1 \times S_0^{k-1}$
   (independent of $c_m$), with exact polynomial degrees:
   - $x^n \equiv \prod_j (h_j^n)^{\xi_j} \pmod{p E}$: degree $\le 1$ on $E / p E$;
   - $[t_a s_a, t_b s_b]^{e_i} \equiv [t_a, s_b]^{e_i} [s_a, t_b]^{e_i} \pmod{p E}$:
     degree $\le 1$ in $\zeta$ on $E / p E$ (since $p^r \mid e_i$ kills all
     commutator-expansion triples in $D$);
   - $T(1, t s) \in D$: degree $\le 2$ in $\zeta$ (vanishing at $\zeta = 0$);
   - $[x, t_i s_i]^{b_i} \equiv [a, t_i]^{b_i} [a, s_i]^{b_i} \prod_j [h_j, t_i]^{b_i \xi_j} \prod_{j, \ell} [h_j, e_\ell]^{b_i \xi_j \zeta_{i, \ell}} \pmod{p E}$:
     degree $\le 2$ on $D / (D \cap p E)$, and on $P$ the ONLY possible
     degree-$2$ term is $\sum_{j, \ell} b_i \xi_j \zeta_{i, \ell} \beta(h_j, e_\ell) \bmod p^{r+1} W$:
   - *(Divisible $x$-row):* Since $h_j \in H$ satisfies $p (h_j A) = 0$ in $V$,
     $p \mid b_i, c_j$ kills $b_i \beta(h_j, e_\ell)$ identically in $W$.
     Hence all $w_+$ coordinates of $P$ have **degree $\le 1$**, giving
     degree sum $w_+ + 2 \delta$ and $\Pr(w \in p E \mid t) \ge p^{-(w_+ + 2 \delta)}$.
   - *(Arbitrary $x$-row, bound $w_+$):* Allowing degree $\le 2$ on $P$ gives
     degree sum $2 w_+ + 2 \delta$ and $\Pr(w \in p E \mid t) \ge p^{-(2 w_+ + 2 \delta)}$.
   - *(Arbitrary $x$-row, bound $d_T$ via $H_S$):* Define the $\mathbb{F}_p$-linear
     map $\alpha_S : \Omega \to \operatorname{Hom}(S_0, P)$ by
     $\alpha_S(p^r v)(s') := p^r \beta(v, s') \bmod p^{r+1} W$ (well-defined
     because $p^r v = 0 \implies p^r \beta(v, s') = \beta(p^r v, s') = 0$ in $W$).
     Since $p^r \beta(L_S, L_S) = 0$, $\alpha_S(p^r v)$ depends only on
     $\pi_L(v) \bmod L_S \in L / L_S$, so $\operatorname{rank}(\alpha_S) \le d_T = \dim(L / L_S)$.
     Setting $\Omega_S := \ker(\alpha_S)$ ($\dim \Omega_S \ge s - d_T$) and
     $H_S := \pi_V^{-1}(\Omega_S)$ ($|H_S| \ge p^{s - d_T} |A|$), every
     $h_j \in H_S$ and $e_\ell \in \tilde{S}_0$ satisfy $[h_j, e_\ell] D = p^r \beta(v_{h_j}, e_\ell) \in p^{r+1} W$
     (exact in $W$ even at $p = 2$, since $G/D$ has class $\le 2$). Thus all
     $w_+$ coordinates of $P$ again have **degree $\le 1$** on
     $\mathbb{F}_p^{\dim \Omega_S} \times W_1 \times S_0^{k-1}$ (while
     $[h_j, e_\ell]$ in $D / (D \cap p E)$ stays degree $\le 2$), giving
     $\Pr_{H_S \times \tilde{S}_0^{k-1}}(w \in p E \mid t) \ge p^{-(w_+ + 2 \delta)}$.
4. *$p E$-fill:* Since $g^p \in G^p \subseteq \tilde{S}_0$, shifting
   $v_1 \mapsto v_1 g^p$ ($g \in G$ uniform) preserves $t$, $\{w \in p E\}$,
   all triples, and the $x$-row ($b'_1 = 0$), and multiplies $w$ by
   $[u_1, g^p]^{e_1} = ([u_1, g]^{e_1})^p$, which is uniform on $p J_{u_1} = p E$
   (Step 2 gives $J_{u_1}+D=E$ by Nakayama, $pD=0$ gives $pE\subseteq pJ_{u_1}$, and $J_{u_1}\le E$ gives the reverse inclusion).

Multiplying $(|H|/|G|) \tau(T_0, S_0) / |p E| = \tau(T_0, S_0) p^{m + s + w_+ + \delta} / |G|$
(or with $s - d_T$ on $H_S$) by the Warning bound yields (1) and (2). $\square$

### 24.2. Full bilinear 2-split at $w_1 = w_{\mathrm{eff}} = 2$ 

**Lemma 24.2 (Universal Full Bilinear 2-Split for $w_1 = w_{\mathrm{eff}} = 2$).**
Let $G$ be a finite class-3 $p$-group ($p \ge 2$) with $D = [A, G] \cong C_p^2$
and $w_1 = w_{\mathrm{eff}} = 2$ (so $R_W = 0$). For every $h \in \{1, 2, 3, 4\}$,
there exists a subspace decomposition $V_1 = T_0 \oplus S_0$ with
$\beta_1(T_0, T_0) = 0$ and $\beta_1(S_0, S_0) = 0$ in $W_1$.

**Proof.** For $h = 1$, $h = 2$ (both cases), $h = 4$, and $h = 3$ with
$\operatorname{rank}(A) = 2$ ($\mathfrak{sl}_2$) or $\operatorname{rank}(A) = 1, \ell = 0$,
use the splits constructed for $w_{\mathrm{eff}} = 2$ in the proof of
Theorem N4 (§R13.3), noting $R_W = 0 \implies \beta_1(K, K) = 0$.
For the remaining case $h = 3, \operatorname{rank}(A) = 1, \ell \neq 0$,
the rank-one case of that proof gives bases $(w_1, w_2)$ of $W_1$,
$(d_1, d_2)$ of $D$, and
$V_1 = \operatorname{span}(e_0, e_1, e_2, u_0) \oplus K_0$ with
$\beta_1(V_1, K_0) = 0$, $\beta_1(e_0, u_0) = \beta_1(e_2, u_0) = 0$,
$\beta_1(e_1, u_0) = w_2$, and $\beta_1(e_0, e_1) = p_2 w_2$, $\beta_1(e_1, e_2) = (r_0, s_2)$.
Replacing $e'_0 = e_0 + p_2 u_0$ and $e'_2 = e_2 - s_2 u_0$ gives
$\beta_1(e'_0, e_1) = p_2 w_2 + p_2 (-w_2) = 0$ and $\beta_1(e'_2, u_0) = 0$
. Setting
$T_0 := \operatorname{span}(e'_0, e_1)$ and $S_0 := \operatorname{span}(e'_2, u_0) \oplus K_0$
yields $V_1 = T_0 \oplus S_0$ with $\beta_1(T_0, T_0) = 0$ and $\beta_1(S_0, S_0) = 0$. $\square$

**Corollary 24.2a ($w_1 = 2$, all $p \ge 2, k \ge 1$).**
Let $D \cong C_p^2$, $w_1 = 2$, and $1 \le r = v_p(e_1) < \min(v_p(n), v_p(\exp A))$.
Then $N_{w, G}(1) \ge |G|^{k-1}$ for every $k \ge 1$ and every $p \ge 2$.

**Proof.** If $w_+ = 0$, use Theorem 23.3; if $w_{\mathrm{eff}} = 1$, use the corollary of §25.1, whose proof does not use this section. Assume $w_{\mathrm{eff}} = 2$ and $w_+ \in \{1, 2\}$, and
take the full bilinear 2-split $V_1 = T_0 \oplus S_0$ of Lemma 24.2. Note
$L = L_T + L_S$ with $L_T = \pi_L(T_0), L_S = \pi_L(S_0)$ both proper in $L$
(since $p^r \beta(L_T, L_T) = p^r \beta(L_S, L_S) = 0$ while $p^r \beta(L, L) = P \neq 0$).
- *$w_+ = 1$ ($m \ge 2, s \ge 2 \implies m + s \ge 4$):* The pairing
  $p^r \beta : T_0 \times S_0 \to P \cong \mathbb{F}_p$ is nonzero, so its left
  kernel is proper in $T_0$, giving $\tau(T_0, S_0) \ge 1 - 1/p$. Theorem 24.1(2)
  gives $(1 - 1/p) p^{m + s - 1 - \delta} / |G| \ge (1 - 1/p) p / |G| \ge 1/|G|$
  .
- *$w_+ = 2$ ($m \ge 2, s \ge 3 \implies m + s \ge 5$):* If $m + s \ge 7$, use
  Corollary 23.4a(2). Since $w_+=w_1=2$, both cyclic factors of $W$
  have order at least $p^{r+1}$, giving $|W[p^r]|=p^{2r}$ and $m=2r$.
  Thus $m+s<7$ leaves only $(m,s)=(2,3)$ or $(2,4)$.
  - At $(m, s) = (2, 3)$ ($\dim L = 3$): both $L_T$ and $L_S$ are proper and $L_T+L_S=L$, so one of them has dimension two; swapping
    $T_0 \leftrightarrow S_0$ if needed arranges $\dim L_S = 2$ and
    $d_T = \dim(L / L_S) = 1$. Since $T_0$ surjects onto $L / L_S \cong \mathbb{F}_p$
    and $p^r \beta(L_S, L_S) = 0$, every $t \in T_0$ with nonzero image in
    $L / L_S$ satisfies $p^r \beta(t, S_0) = P$, so $\tau(T_0, S_0) = 1 - 1/p$.
    Theorem 24.1(2) (bound $d_T = 1$) gives $(1 - 1/p) p^{5 - 1 - \delta} / |G| \ge (1 - 1/p) p^2 / |G| \ge 2/|G|$.
  - At $(m, s) = (2, 4)$ ($\dim L = 4$): let $B : L_T \times L_S \to P \cong \mathbb{F}_p^2$
    be $p^r \beta$, and let $a = \dim(L_T / \operatorname{Rad}_L(B))$,
    $b = \dim(L_S / \operatorname{Rad}_R(B))$. Since $B(L_T, L_S)$ spans
    $P \cong \mathbb{F}_p^2$, $a b \ge 2$; swapping $T_0 \leftrightarrow S_0$
    if needed gives $b \ge 2$. We claim $\tau(T_0, S_0) \ge p^{-2}$ for every
    prime $p \ge 2$:
    - *Existence of $t^* \in L_T$ with $B(t^*, L_S) = P$:* pick $t_1 \in L_T$
      with $B(t_1, L_S) \neq 0$. If $\dim B(t_1, L_S) = 2$, take $t^* = t_1$.
      Otherwise write $B(t_1, s) = \alpha_1(s) e_1$ ($\alpha_1 \in L_S^* \setminus \{0\}$),
      and pick $t_2 \in L_T$ with nonzero $e_2$-functional $\beta_2 \in L_S^* \setminus \{0\}$.
      If $\beta_2 \notin \langle \alpha_1 \rangle$, pick $s_1, s_2 \in L_S$
      dual to $(\alpha_1, \beta_2)$; then $\det[B(x_1 t_1 + x_2 t_2, s_1), B(x_1 t_1 + x_2 t_2, s_2)] = x_1 x_2 + c x_2^2$
      is nonzero at $(1, 1)$ (if $c = 0$) or $(0, 1)$ (if $c \neq 0$).
      If every $t \in L_T$ has $e_2$-functional $\beta_t \in \langle \alpha_1 \rangle$,
      rescale $t_2$ so $\beta_2 = \alpha_1$; since $b \ge 2$,
      $\ker(\alpha_1) \not\subseteq \operatorname{Rad}_R(B)$, so there exist
      $s_0 \in \ker(\alpha_1)$ and $t_3 \in L_T$ with $B(t_3, s_0) = \alpha_3(s_0) e_1 \neq 0$
      and $\beta_3 = \lambda \alpha_1$. Picking $s_1 \in L_S$ with $\alpha_1(s_1) = 1$,
      the $2 \times 2$ minor of $B(x t_2 + y t_3, \cdot)$ on $(s_1, s_0)$ is
      $-(x + \lambda y)(x \alpha_2(s_0) + y \alpha_3(s_0))$, a product of two
      nonzero linear forms on $\mathbb{F}_p^2$, which vanishes at most at $2$
      of the $p + 1 \ge 3$ points of $\mathbb{P}^1(\mathbb{F}_p)$ — yielding
      $t^* = x t_2 + y t_3$ with $B(t^*, L_S) = P$.
    - *Density $\tau(T_0, S_0) \ge p^{-2}$:* pick $s_1, s_2 \in L_S$ so that
      $F(t) := \det[B(t, s_1), B(t, s_2)]$ satisfies $c := F(t^*) \neq 0$, and
      decompose $L_T = \mathbb{F}_p t^* \oplus U'$. Writing
      $F(\xi t^* + u') = c \xi^2 + L(u') \xi + F(u')$ (with $L : U' \to \mathbb{F}_p$
      linear): for $p \ge 3$, every $u' \in U'$ has at most $2$ roots in $\xi$,
      giving $\Pr(F \neq 0) \ge (p - 2)/p \ge 1/p > p^{-2}$; for $p = 2$,
      every $u' \in \ker(L)$ (density $\ge 1/2$ in $U'$) satisfies
      $F(u') + F(t^* + u') = c = 1$, so exactly one of $\xi \in \{0, 1\}$ gives
      $F(\xi t^* + u') = 1$, yielding $\Pr(F \neq 0) \ge (1/2)(1/2) = 1/4 = 2^{-2}$.
    Applying Theorem 24.1(2) (bound $w_+ = 2$) then gives
    $p^{-2} p^{6 - 2 - \delta} / |G| \ge 1/|G|$. $\square$

## 25. Mixed commutator powers and the quotient by the centralizer

Use the normal form of §23. Two results are proved for $D\cong C_p^2$ and
words of every arity. If $w_{\mathrm{eff}}=1$ the bound holds for every
word (§25.1). If some residual pair has $p\nmid e_i$, the bound holds with
no restriction on the other pairs (§25.2).

### 25.1. A cyclic quotient and mixed powers

**Theorem.** Suppose D has exponent p. Let ψ be a complex character of A
and χ its restriction to D. Set

    M = {g ∈ G : χ([a,g]) = 1 for all a ∈ A}.

If [G:M] ≤ p then E ψ(w) is real and nonnegative with x uniform in A
and every other letter independent uniform in G. There is no restriction
on the number or valuation of the pairs.

**Two elementary averaging facts.** For an alternating bicharacter B on an
abelian group L and a subgroup J of index p, its mean on any two prescribed
J-cosets is nonnegative. In L/J, either the first residue is zero or the
second is an integer multiple t of the first. In the latter case shear
(u,v) ↦ (u,v−tu), preserving B and sending the second coset to J.
Averaging the zero-residue variable gives a character mean, either 0 or 1.
This also works for J = L.

On J × J the mean of B(u,v)η(u)^c η(v)^d is nonnegative for any one
character η of J and integers c,d. Use determinant-one integral shears
to send the coefficient row to (gcd(c,d),0), then average v. These
arguments do not require a splitting of an abelian group extension.

**Proof.** If M = G then χ is trivial since [A,G] generates D. The x
factor is a character, each pair contributes an alternating bicharacter
on V, and the triples vanish under ψ. Independence proves the assertion.
Henceforth [G:M] = p. On x ∈ A all triples involving x vanish and
[x,g] ∈ D. For a unit pair, independently translating either endpoint
by a uniform element of A forces its partner into M by orthogonality. This inserts both M indicators for each unit pair.
One can therefore condition on all these endpoints lying in M, with a
positive prefactor p^(−2q₁) for q₁ unit pairs.

Now condition also on the individual M-cosets of the other letters.
Pick a generator sM of G/M. Write each letter other
than x as gⱼ = s^aⱼ mⱼ with 0 ≤ aⱼ < p and mⱼ uniform in M. Let
J = M/A ≤ V. We also use gⱼ, s, mⱼ for their images in V where appropriate.
The x factor averages to 0 or 1 independently of the mⱼ since
χ([x,gⱼ]) depends only on aⱼ for fixed x.

In the χ projection every triple with two entries from M vanishes.
For the last slot this follows from the definition, and for the first two
slots it follows from the class-three Jacobi identity. Hence for the
character η(m) = χ([s,m,s]) on J,

    χ([gᵢ,gⱼ,gₗ]) = η(mⱼ)^(aᵢaₗ) η(mᵢ)^(−aⱼaₗ).

Consequently χ(T) = ∏ η(mⱼ)^dⱼ with integer coefficients satisfying
Σ aⱼdⱼ = 0 exactly, by cancellation within each triple. If η is trivial
all these twists can be taken zero. Otherwise η has order p. The letters
now average separately by pairs and spares. A nonzero spare mean forces
p | dⱼ. Unit endpoints have aⱼ = 0. On J × J the unit pair factor
ψ([u,v]^e) is an alternating bicharacter, since the product errors and
the changes of representatives are killed by χ([A,M]) = 1. The second
averaging fact handles every unit pair.

**Balancing the coefficients.** Discard the spares and the unit pairs.
Also set aside nonunit pairs with both twists trivial. Their means are
nonnegative by the first averaging fact, since for p | e the pairing

    Bₑ(u,v) = ψ([u,v]^e)

is an alternating bicharacter on all V. Indeed the representative and
product errors lie in D, killed by e. Call the remaining pairs active.
For the active endpoints the weighted sum S = Σ aⱼdⱼ is divisible by p.
Put N = exp V. We may arrange **S = 0 modulo N** without changing a twist.
If all active aⱼ vanish there is nothing to do. Otherwise pick an active
aⱼ prime to p, take b inverse to aⱼ modulo N and replace dⱼ by dⱼ − bS.
This changes dⱼ by a multiple of p and preserves the active set. This
step matters because a character on V need not have order p.

**One translation for all active pairs.** If none remain we are done.
Choose the last active Smith entry F, so every active e divides F. If
its pair mean is zero we are done as well. One endpoint twist, say that
on v, has coefficient d prime to p (interchanging endpoints replaces B
by its inverse, which works identically). For some fixed u the inner
average over v = aᵥs + m, m ∈ J, must be nonzero. Orthogonality forces

    B_F(u,m) η(m)^d = 1   for every m ∈ J.

Taking a suitable integer multiple h of u (multiplier −1/d modulo p,
or 1/d in the interchanged case) gives B_F(h,m) = η(m) on J. In particular
we have obtained a single extension θ = B_F(h,−) on V. Across all active
endpoints the product of twists is precisely ∏ θ(gⱼ)^dⱼ, since the missing
factor θ(s)^(−S) is 1. For a pair with coefficients c,d put r = F/e.
In additive notation on V,

    Bₑ(u + rd h, v − rc h) = Bₑ(u,v) θ(u)^c θ(v)^d.

This follows by bilinearity and Bₑ(h,h) = 1. The translations carry
independent uniform cosets to independent uniform cosets, possibly
different ones. Their new means are nonnegative by the first averaging
fact. This finishes the proof on every coset box and hence globally. □

**Corollary.** Suppose D ≅ Cₚ² and w_eff = 1. Then A/(A ∩ Z(G)) has
order p by the definition of w_eff, since pA centralizes G. For each
χ the map g ↦ (a ↦ χ([a,g])) takes values in the character group of
this quotient, so [G:M] ≤ p. Fourier inversion on A gives

    |A| Pr(w = 1 | x ∈ A) = Σ_ψ E(ψ(w) | x ∈ A) ≥ 1

from the trivial character alone. Multiplying by |A|/|G| proves Amit
for every word. The same proof works with any elementary abelian D
and |A/(A ∩ Z(G))| = p.

### 25.2. The partner image pays for a binary quadratic

Suppose p = 2, n is even, and d = dim V[2] ≥ 3. Allow D of arbitrary
rank and exponent. Set ρ to the probability over independent uᵢ that
Σ eᵢ[A,uᵢ] = D. Then

    |G| Pr(w = 1) ≥ 4ρ.

**Proof.** Fix all uᵢ and zⱼ, retaining those with full image in D.
Let U = nW + Σ eᵢβ(uᵢ,V), I = [W:U]. Restrict xA to V[2]. In W/U
the value of w modulo D is the function

    f(xA) = xⁿD + Σ bᵢβ(xA,uᵢA) + Σ cⱼβ(xA,zⱼA) mod U.

Indeed xⁿ ∈ A, and changing the lift of xA by a ∈ A only adds n(aD)
in W. We have f(0) = 0. By collection in the class-two group G/D the
polar difference f(X+Y) − f(X) − f(Y) equals binom(n,2)β(Y,X) modulo U.

Let M count the zeros of f. Then IM ≥ 4. For I ≥ 4 use the zero vector.
For I = 1 every element works. For I = 2 take any independent triple
a,b,c. The sum of f over the seven nonzero points of their span is zero
in C₂, since each linear coefficient occurs four times and each pair
coefficient twice. Thus at least one of those points also vanishes.

For each good xA the random A-lift of x and independent vᵢ give a
uniform element of U for the word modulo D, by the definition of U.
After imposing zero there, fresh independent A-shifts of the vᵢ preserve
the conditional measure and change the word by a uniform element of D
as in §23.2. The conditional contribution for the fixed first endpoints
and spares is at least M/(|V| |U| |D|) = MI/|G|. Average to conclude. □

**Rank two.** Suppose D ≅ Cₚ² and w_eff ≥ 2. Then d = dim V/pV =
dim V[p] ≥ 3, since the exterior square of V/pV surjects onto W/pW,
of dimension at least two. By Lemma N11a (§R13.8) there exists u with [A,u] = D. For completeness, a linear space of
matrices of rank at most one whose images span a plane must have a
common row line. Two rank-one matrices with independent images must
have proportional rows or their sum has rank two. Comparing every
other nonzero matrix with one of those two gives the common row and
contradicts w_eff ≥ 2.

With a unit first pair, at p = 2 the full-image probability ρ is at
least 1/4. A nonzero two-column minor of the action at the witness
above is a Boolean polynomial of degree at most two. Fix the other
variables arbitrarily outside a maximal-degree monomial of its
multilinear reduction. The coefficient of that monomial stays one, so
at least one setting of its at most two variables works. This gives
the inequality by §25.2 for even n. For odd p and p | n, each of the
p+1 projective characters excludes at most 1/p of first endpoints,
but their kernels need not have codimension two. Instead use the
witness minor, of total degree two, and the elementary polynomial
zero bound to get ρ ≥ 1 − 2/p ≥ 1/p. The cyclic slice of order p in
§23.2 suffices. When p ∤ n, take x ∈ A. For fixed remaining letters
the x factor is an automorphism of A, acting by n on W and D.
This covers all n, including zero. □

## 26. Intermediate powers with a common factor

Throughout G is a finite p-group of class at most three, A = G′, D = [A,G]
is elementary abelian of rank t, V = G/A and W = A/D. Use the word and
pair orientation of §25. Suppose

    1 ≤ r = vₚ(e₁) < min(vₚ(n), vₚ(exp A)),

where vₚ(0) = ∞. Put V₁ = V/pV, W₁ = W/pW, w₁ = dim W₁ and

    P = pʳW/pʳ⁺¹W,     w₊ = dim P > 0,    pᵐ = |W[pʳ]|,
    L = V/(pV + V[pʳ]),    Ω = (pʳV)[p],    s = dim L = dim Ω,
    E = pʳA + D,           δ = dim D/(D ∩ pE).

The dimensions agree by cyclic decomposition. Let π : V → V₁ and
π_L : V → L be the quotient maps. The alternating map
β₊ : L × L → P induced by pʳβ has spanning image, hence w₊ ≤ s(s−1)/2.
Let H be the preimage of Ω in G. As in §23.4, on x ∈ H the word lies in E.
Write B = Σ bᵢπ(uᵢA) + Σ cⱼπ(zⱼA) and call the x-row divisible if all
the bᵢ,cⱼ are divisible by p. Otherwise call it a unit row.

**Result for D ≅ Cₚ².** For every word of every arity in this intermediate
range with w₊ ≤ 2, the identity fibre has size at least |G|^(k−1).
Section 23.3 already treats w₊ = 0. We first prove two estimates that
do not assume small m or s.

### 26.1. Linearizing just the projected pairing

Assume there are a nonzero a ∈ L* and a linear map b : L → P such that

    β₊(u,v) = a(u)b(v) − a(v)b(u).

Then b(ker a) = P. Indeed, with a(e) = 1, subtract a(u)e and a(v)e from
the arguments of b on the right. The value is unchanged and lies in
b(ker a), and the values span P. In particular any u outside ker a
maps ker a onto P by contraction with β₊. We claim

    |G| Pr(w = 1) ≥ (1 − 1/p) p^(m+s−2δ−ε),

where ε = 0 for a divisible x-row and ε = 1 for a unit row.

**Proof.** Fix a lift of e to G. Write each letter other than x as a
power of that lift times an element over ker a, fixing all scalar
exponents in {0,…,p−1}. Keep the exponent for u₁ nonzero. This costs
the factor 1 − 1/p and guarantees β₊(u₁,−) onto throughout each retained
box. In the unit-row case also impose a(π_L(v)) = 0 for xA = pʳv.
The map Ω → L, pʳv ↦ π_L(v) is well-defined and linear since V[pʳ]
maps to zero. The extra condition costs at most p in the denominator.
Denote the resulting subgroup of H by H₀, taking H₀ = H for a divisible row.

Use the homomorphism E/pE → P given by projection modulo D and choose
linear coordinates for its δ-dimensional kernel. All w₊ projected
equations now have degree at most one. Indeed each pair has no quadratic
term left on ker a × ker a. In the x-row either p kills β(xA,−) as
xA ∈ V[p], or the change of any other letter within ker a pairs with
π_L(v) in ker a, again giving zero in P. Finally x ↦ xⁿ is a homomorphism
on H since [H,H] ≤ D and p divides binom(n,2), even at two.

Here are details on the polynomial domain for the other coordinates.
Since Ω ⊂ pV, all triples involving H vanish, [H,G] ≤ E is central
and H centralizes A. Thus each x-row term is biadditive into E.
Each pair raised to eᵢ is biadditive into E as p kills D. Modulo pE
these terms and the power map descend to H₀/(H₀ᵖ[H₀,H₀]) in the first
variable and to V₁ in the others. The remaining triples are trilinear
on V₁. The coordinates therefore have degree at most three on a uniform
vector space, with the fixed scalars giving affine translates in V₁.
There is a common zero at x = 1 and all other letters equal to the fixed
powers of the same lift. The nonzero polynomial function obtained by
multiplying 1 − f^(p−1) over the equations f gives a density of common
zeros at least p^(−w₊−3δ).

For clarity, this last bound follows directly by reducing each variable
with Xᵖ = X. Take successive leading coefficients in a fixed variable
order, with exponents dᵢ ≤ p−1 whose sum is at most (p−1)(w₊+3δ).
For every assignment making a leading coefficient nonzero, at least
p−dᵢ values of its variable work by the univariate root bound. Induction
thus gives support density at least ∏(1−dᵢ/p). Each factor is at least
p^(−dᵢ/(p−1)) by concavity of log between 0 and p−1.

For every retained u₁ the image J of g ↦ [u₁,g]^e₁ satisfies J+D = E by
surjectivity onto P and the finite p-group generator criterion. Hence
pJ = pE. The shift v₁ ↦ v₁ gᵖ for fresh uniform g preserves all scalar
choices and triples and fills pE uniformly as in §23.4. Using
|H|/|pE| = p^(m+s+w₊+δ) gives the claim. □

### 26.2. A compensated shift for a unit row

Suppose t = 2, w_eff ≥ 2, w₊ = 1 and the x-row is a unit row. Then

    |G| Pr(w = 1) ≥ p^(m+s−3).

**Proof.** Write y = π(u₁A). Let R ⊂ V₁ be the radical of β₊ pulled
back to V₁. It has codimension at least two since β₊ is a nonzero
alternating scalar form. For independent uniform first letters u and
spares z, we claim

    Pr(y ∉ R and Γ₁(B) onto D) ≥ p^(−3),

where Γ₁(v) : W₁ → D sends the class of a ∈ A to [a,g] for a lift g
of v. Take a two-column minor q of Γ₁ nonzero somewhere by §25.2.
If B and y are independent the simultaneous condition q(B) ≠ 0, y ∉ R
is attainable. Otherwise B = λy with λ nonzero. If q vanished outside R,
choose v with q(v) ≠ 0 in R and choose b,c independent modulo R.
The six values of q at b,c,v+b,v+c,b+c,v+b+c would all vanish. This
forces q(v) = 0 by the zero third difference of a quadratic with
q(0) = 0, a contradiction. Thus even in this case both conditions hold
somewhere. Pick a linear functional ℓ vanishing on R but nonzero at the
witness y. Then ℓ(y)q(B) is nonzero somewhere and has degree at most
three. Its support has density at least p^(−3). To see this, reduce
each variable using Xᵖ = X, pick a highest total degree monomial and
fix all coordinates outside it arbitrarily. Its coefficient cannot
change, so some value of the at most three remaining coordinates works.

Fix these first letters and spares. On H × G^q in (x,v₁,…,v_q), the
word modulo D is a homomorphism into pʳW, with zero probability at
least 1/|pʳW|. As y ∉ R we have pJ = pE as before. For each a ∈ A
choose g with [u₁,gᵖ]^e₁ = a^(−n), possible because nA ⊆ pE.
The bijection

    x ↦ xa,      v₁ ↦ v₁gᵖ

keeps every triple and the projected kernel fixed as a set. It changes
the word by Γ₁(B)(a mod (pA+D)) alone, since H centralizes A, the
partner is absent from the x-row, and the power change cancels the
partner change. Averaging these permutations over uniform a therefore
fills D at cost 1/|D|. Now |H|/(|pʳW| |D|) = p^(m+s), as required. □

### 26.3. Assembly and boundary

By §25 and §24 we may take w₁ ≥ 3 and w_eff ≥ 2. In particular m ≥ 3.
By Corollary 23.4a the only outstanding possibilities for w₊ = 1,2
have respectively m+s ≤ 5,6. Since w₊ ≤ s(s−1)/2 these are exactly

* w₊ = 1, m = 3, s = 2. On a plane β₊ has the form in §26.1.
  For a divisible row m+s−2δ ≥ 1. For a unit row use §26.2.
* w₊ = 2, m = 3, s = 3. The kernel of Λ²L → P is one-dimensional.
  Every nonzero bivector in dimension three spans the exterior square
  of a plane. For example in a suitable basis its first coefficient
  is one after scaling, and (1,b,c) in coordinates (12,13,23) equals
  (e₁ − c e₃) ∧ (e₂ + b e₃). Taking a with that plane as kernel and
  b(v) = β₊(e,v) for a(e) = 1 gives §26.1. Now m+s−2δ−ε ≥ 1.

In both cases (1−1/p)p ≥ 1. This proves the stated result. Remaining
intermediate cases have w₊ ≥ 3 and are treated in §27.

## 27. Intermediate commutator powers and an elementary third layer

Throughout G is a finite p-group
of class at most three, A = G′, D = [A,G] ≅ Cₚ², W = A/D, V = G/A.
Write V₁ = V/pV, W₁ = W/pW, β₁ for the induced alternating commutator,
Γ(v)(a mod D+pA) = [a,v] for the induced action into D. Use §25's word

    xⁿ ∏ [x,uᵢ]^bᵢ ∏ [x,zⱼ]^cⱼ ∏ [uᵢ,vᵢ]^eᵢ T,

where T is a product of triples and the eᵢ are ordered by divisibility.
Let 1 ≤ r = vₚ(e₁) < min(vₚ(n), vₚ(exp A)), with vₚ(0) = ∞.
As in §26 put pᵐ = |W[pʳ]|, Ω = (pʳV)[p], s = dim Ω,
H = preimage of Ω in G, P = pʳW/pʳ⁺¹W and w₊ = dim P.
On H, all triples with x vanish, H centralizes A, and the power map
x ↦ xⁿ is a homomorphism to pʳA. The x-row and residual pair powers
are biadditive there as in §23.4. We use

    |H| = |pʳW| p^(m+s+2).

### 27.1. Compensation at any independent endpoint

Assume the common kernel of Γ in W₁ has codimension at least two,
m+s ≥ 4 and the x-row B = Σ bᵢ uᵢ + Σ cⱼ zⱼ in V₁ is a nonzero
formal linear combination. Then |G| Pr(w = 1) ≥ p^(m+s−4).
In particular this treats every unit row still outstanding after §26.

Call an index i active if vₚ(eᵢ) < min(vₚ(n), vₚ(exp A)). Index 1
is active. If any active j has uⱼ independent of B as linear forms
in the input slots, then B and uⱼ are independent uniform vectors in
V₁. With probability at least p⁻⁴ the map

    g ↦ Γ(B) β₁(uⱼ,g)

is onto D. Indeed some Γ(B) is onto by §25.2. For this B the two
scalar alternating forms obtained from the displayed map by letting
uⱼ vary are independent because the values of β₁ span W₁. Some
contraction has rank two. For example, the rank-one matrix argument
of §25.2 would otherwise force a common row line, impossible for a
nonzero alternating form whose rank is at least two. A two-column
minor of the displayed map is thus nonzero somewhere and has degree
at most four in the sampled vectors. The polynomial support argument
of §26.2 gives the claimed fraction, including at two.

Fix first endpoints and spares with this property. On H × G^q for
(x,v₁,…,v_q), the word modulo D is a homomorphism into pʳW.
Its kernel costs at most |pʳW| in the denominator. Choose c with

    eⱼ c ≡ −n mod exp A,     p | c.

After dividing by p^vₚ(eⱼ) the coefficient is a unit and the right
side is divisible by p. For each fixed g in G the permutation

    x ↦ x [uⱼ,g],      vⱼ ↦ vⱼ g^c

preserves the kernel. Indeed the changes [uⱼ,g]^n and [uⱼ,g]^(eⱼ c)
cancel, triples do not change, and the only remaining change is
Γ(B) β₁(uⱼ,g) from the x-row. Averaging over g gives precisely
1/|D| on the kernel. Multiplying the estimates proves the bound.

Otherwise only index 1 is active and B is proportional to u₁.
For i > 1 choose dᵢ with n dᵢ ≡ −eᵢ mod exp A, including dᵢ = 0
when exp A divides eᵢ. Translate x on H by the product of
[uᵢ,vᵢ]^dᵢ. This triangular bijection removes those pairs and changes
only T besides the indicated cancellation. Now regard their endpoints
as spares. All spare x-row coefficients are divisible by p. The
single-pair argument of §23.4(3) gives precisely the same bound on
this slice. In detail, fix u₁, take the pʳW kernel in (x,v₁), and
leave all spares free. On the kernel times the spares the two residual
coordinates have degree at most three with a common zero at identity.
Their joint cost is at most p⁶, as required.

### 27.2. One unfilled cyclic coordinate

For the rest of §27 all bᵢ,cⱼ are divisible by p. Write
E = pʳA + D, L = V/(pV + V[pʳ]), t = w₊, and let β₊ : Λ²L → P
be induced by pʳβ. Thus dim L = s and β₊ is onto. Fix u₁ = y
with nonzero image in L, and a complementary hyperplane S in L. Put

    ρ = dim β₊(y,L),    d = dim β₊(Λ²S),
    R(y) = |H| Pr(w = 1 | u₁ = y, x ∈ H).

The required lower bound is one for the average R(y). For every such y,

    ρ = t      implies R(y) ≥ p^(m+s−4−d),
    ρ = t − 1  implies R(y) ≥ (1−p⁻²) p^(m+s−5−d).             (27.2)

We prove both estimates, including two refinements used below.

**Removing the uniform part.** Write J̃ for the image of [y,−]^e₁ in
E and put F = E/(nA + pJ̃). Translating x by A changes only its power,
since the row is divisible. Translating v₁ by p-th powers changes only
the first pair. Together the shifts fill the denominator uniformly.
It suffices to count zeros in F, multiplying their probability by
|H|/|E| times |F|, i.e. by p^(m+s) |F|. In F we may take xA uniform
in Ω. Indeed xⁿ descends modulo nA and the row is invariant under A.
Both terms have order dividing p there, the row belongs to pF and its
projection modulo D is zero. In particular its variation is biadditive
in Ω and the other letters modulo p. These facts use [H,G] central
and xᵖ ∈ A.

Use ordinary uniform coordinates as follows. Split V into its cyclic
factors of order greater than pʳ and the short factors. Sample from a
free cover of the long factors over Z/p^M for M sufficiently large,
and independently sample the shorts. The long generators can be any
lifts of a basis of L, including y itself with its possible short
component. This is a surjection with constant fibre size. Pair powers
projected to pʳW ignore the shorts. In E they are biadditive on V and
triples are trilinear on V₁. Fix arbitrarily the y coordinates of all
other letters, letting their remaining long coordinates range over S
and their shorts range freely. The all-zero choice of these remaining
coordinates and xA = 0 gives a common zero. All counts below hold
inside each such box unless explicitly averaged.

Because nA + pJ̃ ⊆ pE, the quotient F/pF maps onto P with kernel of
dimension δ = dim D/(D ∩ pE) ≤ 2. The t equations on P have degree
one or less except for at most d quadratic directions, by restricting
the varying arguments to S. The δ others have degree at most three.
As in §26.1 the support bound costs at most p^(t+d+3δ). If ρ = t,
then J̃ + D = E and F is elementary. This proves the first estimate.
The same estimate applies whenever F is elementary.

**Reduction to one congruence.** Suppose ρ = t−1. The images of J̃
and D in F are killed by p. Modulo them the group is cyclic by the
generator criterion, so pF is cyclic. In the remaining case write
F = C ⊕ F₀ with C cyclic of order p^N, N ≥ 2 and F₀ elementary of
dimension t+δ−1. Let f denote the C coordinate. Its reduction modulo
p kills J̃ and D and induces the unique quotient of P annihilating
β₊(y,L), up to a unit. The associated alternating scalar form restricted
to S is nonzero, since y belongs to its radical. Thus the elementary
equations in F₀ can be arranged with degree sum at most

    h = t−1 + (d−1) + 3δ.

Indeed choose t−1 coordinates on P supplementing this scalar form,
of which t−d annihilate β₊(Λ²S), then choose δ more coordinates.
When a coordinate on F/pF uses f mod p as well, impose it along with
f = 0. Equivalently change the elementary components by multiples of
f mod p. This accounts for all elementary equations even for a
nonsplit extension of W by D.

In C every contribution except pairs i ≥ 2 is killed by p, including
the triples. Write a for the least vₚ(eᵢ)−r for i ≥ 2, capped at N−1
(use N−1 for the empty set). If a = N−1 all values lie in C[p].
After identifying that subgroup with the field, the degree is at most
three, including possible triples. For N ≥ 3 this costs no more than
p^N. For N = 2 the additional cost is at most p. In either case the
second estimate follows since |F| = p^(N+t+δ−1).

For a < N−1 divide f by p^a, obtaining a congruence g modulo p^l,
l = N−a ≥ 2. The first digit Q is a sum over the minimal remaining
pairs of nonzero multiples of the same scalar alternating form on S.
There are no shifts in Q from fixed y coordinates. The remaining
terms of g besides bilinear pairs are killed by p. For example the
first pair is already killed by p in F. Here division means the
canonical isomorphism p^a C → Z/p^(N−a), applied separately to
each contribution, and a term killed by p stays in the socle. They have degree
at most three as field functions in the last digit. Crucially, if
l = 2 and a triple contributes to g/p on the first-digit kernel,
one cannot charge only two degrees there. We isolate this issue next.

If δ = 2, arrange that f kills D exactly. The image of D injects
into F/pF, so its map to C[p] extends linearly from that image to
F/pF. Subtract this extension from f. The correction leaves f mod p
unchanged and gives another cyclic coordinate since the endomorphism
of F so obtained is invertible modulo p. In particular the change on
pair terms is still biadditive. For δ < 2 the slack in 2δ ≤ 4 will
pay for a possible extra degree.

**Regular solutions.** Let I be the product of the field zero
indicators for the elementary equations and Q. Its reduced degree
is at most (h+2)(p−1). A regular point means that the vector of
derivatives of Q is nonzero. These derivatives are linear forms of
joint rank j ≥ 4, since a nonzero alternating form has rank at least
two and both slots of a minimal pair can vary independently. If any
regular solution exists, multiply I by each nonzero functional of
this derivative vector that is nonzero somewhere on the support.
For each such product its support has density ≥ p^(−h−3), by §26.1.
One such functional always suffices for (27.2).

More precisely, let the derivative vectors attained on the support
span dimension j₀ ≥ 1. Averaging over all functionals gives the
factor (1−p^(−j₀))/(1−1/p) on this lower bound. If j₀ = 1, or
more generally j₀ < j, the support is contained in a linear subspace
of codimension j−j₀. Removing those zero coordinates factors out
their delta functions, reducing the degree by exactly
(j−j₀)(p−1) while paying their density. This observation alone
does not give a strict gain when j₀ = 1. In the four-row application
we obtain a strict gain for this case by a different construction.

Every regular solution lifts with fraction p^(1−l) in its residue
box. Holding the other slot fixed, vary a coordinate with unit
derivative by multiples of p. The congruence changes linearly and
uniformly over all lifts, since the last-digit terms depend only on
residues. This gives total cost at most p^(h+l+2).

**Singular solutions.** If no regular solution exists, I is supported
on the radical of Q, of codimension j. On that subspace the reduced
indicator degree is at most (h+2−j)(p−1). Indeed in adapted coordinates
the unique reduced representative is the restriction times the product
of 1−Xᵢ^(p−1) in the j transverse coordinates. On the radical impose
one further condition g/p = 0 modulo p. This is well-defined on
residues because all first derivatives of the bilinear part vanish
there modulo p. To see the degree bound, take linear lifts in the
free cover of a basis of this radical. Each minimal pair has both
entries in the radical of the alternating form. The lifted bilinear
coefficients are divisible by p, as are those of the nonminimal
pairs. Dividing them by p gives degree at most two. Last-digit terms
are invisible unless l = 2, in which case only triples may have
degree three, and those are absent if δ = 2. Thus the extra degree
is at most 2+ε, with ε = 1 if δ < 2 and 0 otherwise. The all-zero
choice still works. Restoring the j transverse restrictions gives
density at least p^(−h−4−ε).

If l > 2, fix these residues. Vary both slots of one minimal pair
by multiples of p in two directions with unit alternating pairing,
holding the other coordinates fixed. After dividing the remaining
congruence by p² it is an affine bilinear equation in two independent
two-vectors modulo p^(l−2), with invertible mixed matrix. Indeed the
linear terms before division have the extra p by radical membership.
Last-digit corrections are constant. With probability 1−p⁻² the
linear coefficients of the second vector include a unit, by varying
the first. The remaining cost is then exactly p^(l−2). Including l = 2
the resulting lower bound is (1−p⁻²) p^(−h−l−2−ε). This proves
(27.2), since l ≤ N and 2δ+ε ≤ 4.

### 27.3. Three and four long coordinates

Write Y = pʳW/nW. In E/nA put D′ equal to the image of D,
δ′ = dim D′ and J = image of J̃ in Y. Here J̃ is always taken at the
fixed first endpoint y, as in §27.2. As before nA fills uniformly.
If we count in E/nA, the normalizing multiplier is |Y| p^(m+s+δ′).
The x power projects to Y[p] since xᵖ ∈ A.

**s = 3 and t = 3.** Every nonzero y in L has ρ = 2 and d = 1.
If m ≥ 4 then (1−p⁻³)(1−p⁻²)p ≥ 1 gives the claim by (27.2).
For m = 3 we use the full three rows without conditioning on y.
Here dim W₁ = 3, so W₁ → P is an isomorphism and the short factors
are in the radical of β₁. By Jacobi they act trivially on W₁ since
commutators span it. Thus triples ignore all short coordinates.

Choose long generators whose three opposite wedges, mapped via pʳβ,
give cyclic direct summands Y₁₂, Y₁₃, Y₂₃ of Y. Indeed use Smith
reduction on the map from the free three-dimensional wedge module
over Z/p^M. A required invertible change U in opposite-wedge coordinates
is realized up to a common unit by changing generators via U^(−T),
whose second exterior power in these coordinates is det(U)⁻¹ U.
Fix the first coordinates of all letters other than x. Add the second
coordinates, initially setting xA, third and short coordinates to
zero. The equation in Y₁₂ is linear, costing at most |Y₁₂|. On this
kernel the lift of the pair sum into D′ is additive. The triples have
degree at most two with every quadratic term along the single vector
Γ(e₂)β₁(e₁,e₂) for the chosen generators. Thus the extra cost is
at most p^(δ′+1), with the second row zero a witness.

Keep these solutions. Restrict xA so xⁿ projects to zero in Y₁₂,
cost at most p. Add the third coordinates and shorts. The two other
Y coordinates are additive in the new variables including xA. On
their kernel, the change in the pair powers on long generators and
the x power is additive into D′. Pair terms involving shorts take
values in D′ and have degree at most two, as does the x-row.
Triples have degree at most two since the varying long row is a
single direction. The zero increment works. Thus this step costs
at most |Y₁₃||Y₂₃| p^(2δ′), besides the one restriction on xA.
Here and below, on any additive kernel the field calculation takes
place on the kernel modulo its p multiples. The total extra cost
exponent 2+3δ′ is at most m+s+δ′.

**A four-row construction.** Suppose s = 4, ρ = 3 and t = 4 or 5.
Then Y/J has at most two generators and is generated by the three
wedges on the complement S of y. Choose long directions α,b,c in
this complement so b∧c maps to zero in Y/J. Indeed Smith reduction
leaves a primitive vector in the kernel and the same exterior-power
change as above realizes it. If Y/J is cyclic, the alternating
form on the complement is a unit multiple of a coordinate wedge
over the cyclic ring, since it has a unit entry. In that case the
residue of α can be any vector outside its radical, by choosing b
paired to it by a unit and eliminating the cross terms with c.

Fix all y-row coefficients. Introduce the α-row of every letter
except x,y,v₁. Choose the α-coordinate of v₁ to cancel the entire
pair sum, leaving other rows zero and xA = 0. This choice is linear
in the new row. Indeed all other pair coefficients are multiples of
e₁, so subtract the sum of their two-row determinants weighted by
eᵢ/e₁. The fixed y-coordinate of v₁ is immaterial to this cancellation.
The triples now have only one possible quadratic direction and vanish
at zero row. Keeping those vanishing in D′ costs at most p^(δ′+1).

Next allow arbitrary increments of v₁ in the complement and shorts,
and add b,c and short rows for other letters and xA. This parametrizes
uniform variables without loss from the preliminary adjustment of v₁.
The equation in Y/J is additive since b∧c maps to zero there, and
v₁ appears only paired with y. On its kernel we work in the inverse
image of J modulo pJ̃ and nA. This is elementary, with quotient J/pJ
and kernel the image of D, of dimension δ″ ≤ δ′. Its J/pJ coordinates
are additive except for at most one quadratic direction from b∧c.
Indeed the bilinear terms on b,c already lie over J and can be
subtracted before restricting the remaining additive expression to
the kernel. Terms involving shorts have zero projection to Y.
The δ″ further equations have degree at most three. The zero increment
is a common zero by construction. Shifts by p-th powers at v₁ fill
the removed subgroup. Relative to the uniform cost in E/nA the three
losses are at most δ′+1, one, and 2δ″. Hence

    R(y) ≥ p^(m+s−8).                                         (27.3)

The estimate holds for each fixed y-row. If the b,c wedge vanishes
in P we save the one quadratic digit as well, since J/pJ → P is
injective (J is generated by at most three elements, and ρ = 3).

For t = 5 the kernel of Λ²L → P is a line. Unless y belongs to a
single plane or is zero, ρ = 3, since a nonzero y∧v determines its
plane. Thus (27.3) suffices by m ≥ 5. For t = 4 the kernel is a
two-space. If it contains a nonzero decomposable bivector, use its
plane for b,c modulo p whenever ρ = 3. That plane misses y and is
complemented to y by one more vector. In the scalar quotient its
residue pairing vanishes, and the plane can be lifted with pairing
exactly zero. One vector has a unit pairing with some direction
since the radical of a primitive alternating form on three residues
is a line. Correct the other vector by a multiple of p times that
direction. The number of rank-three y is at least
p³. With at most two decomposable lines exclude at most 1+2(p²−1)
vectors, leaving at least p³. With three or more, any two of their
planes must meet in a line. Otherwise the sum of two nonzero opposite
wedges in a four-space has rank four, as does every combination
with both coefficients nonzero. Thus the full pencil is supported on
a three-space. Excluding that space leaves p⁴−p³ ≥ p³.
The saved digit pays for this selection.

**When the kernel has no nonzero decomposable bivector.** Here
t = 4 and every nonzero y has ρ = 3. We show R(y) ≥ 1+1/p in
each y-row box, sufficient since (1−p⁻⁴)(1+1/p) ≥ 1. Take m ≥ 4.
In (27.2) we have d ≤ 3. The elementary case of F, the case a ≥ 1
(including a = N−1), and δ < 2 each give at least 1+1/p by the
proof there. For δ < 2 in the singular case use
p(1−p⁻²) ≥ 1+1/p. We may therefore take δ = 2, N ≥ 2, a = 0.

If the attained derivatives span at least two dimensions, the
regular estimate gives the factor (1−p⁻²)/(1−1/p) = 1+1/p.
Otherwise their span has dimension at most one, including the case
of no regular solution. Here Y/J has order p^N. Indeed F modulo D
is Y/pJ, and J/pJ meets p(Y/pJ) trivially by the injection above.
Also D injects into F/pF since δ = 2. Quotienting by these elementary
subgroups preserves the order of pF, hence the assertion.

Choose α in the construction of (27.3) as follows, keeping the same
complement and y-row. On the quotient of S by the scalar radical,
the derivatives of Q recover the projections of both endpoints of
each other minimal pair by an invertible alternating pairing. If a
nonzero derivative is attained, pick a slot with nonzero projection
and take the line of α distinct from its projected line. Otherwise
take any nonradical α. Every retained preliminary two-row solution
is an exact zero before adding increments, so its derivative must
belong to the indicated span. Its minimal paired endpoints project
to multiples of α, forcing derivative zero. Consequently all their
α-coordinates vanish modulo p. In the second step the additive map
to Y/J now has image in p(Y/J). The minimal terms have divisible
coefficients, the others are already divisible, and xⁿ projects to
the socle of this cyclic group of order at least p². This saves a
factor p in (27.3), proving the bound.

### 27.4. Averaging the contraction bound

It remains to use (27.2) when t = 3, s ≥ 4 or t = 4, s = 5.
In the second situation m ≥ 4. Write U = β₊* P* ⊆ Λ²L*.
Here ρ is the rank of the contraction of U by y, and d is the
dimension of the restriction of U to a chosen complement of y.
All the following counts are on L, with no assumptions on the
higher digits of the pairing.

If U has no rank-two form, each projective form excludes at most
p^(s−4) vectors from full rank by its radical. For t = 3 and s ≥ 5
the full-rank fraction is at least 1−(p²+p+1)/p⁴ ≥ 1/p. For t = 4
and s = 5 each radical is a line so the union has size at most p⁴.
These fractions suffice by the full-rank estimate with d ≤ t. For
t = 3, s = 4 this situation cannot occur. The Pfaffian on the
three-space U is a homogeneous quadratic. It has a nontrivial
zero since the sum of its zero indicator over the field is zero
modulo p (degree at most 2(p−1), so each monomial undershoots
p−1 in some variable). A nonzero singular alternating form on
four dimensions has rank two.

Otherwise put η = a∧b in U of rank two, H₀ = ker a ∩ ker b, and let
r₀ = dim U restricted to H₀. For a nonzero pair (a(y),b(y)), write
y = e + z where e is its fixed representative in a linear complement
and z ranges over H₀. Call the projective pair its slope. Then

    ρ = 1 + rank M_e(z),

where the t−1 rows of M are the contractions of a basis supplementing
η, restricted to H₀. Indeed the restriction on covectors killing y
has one-dimensional kernel generated by the contraction of η.
Take r₀ variable rows and t−1−r₀ constant rows by basis choice.
For constant rows the combined evaluations at two distinct slopes
are injective on their coefficient space. A combination vanishing at
both would have H₀ in its radical and hence be a multiple of η.
More generally a combination zero at one slope has the form α∧v
where α ∈ span(a,b) vanishes on that slope, by restriction to
H₀ plus the representative line.

Taking S = ker α for α in this pencil nonzero at y saves one
dimension, d ≤ t−1. Every independent extra form with the same
factor saves another. A factor vanishing on one slope can thus
be used for all the other slopes.

**Three forms.** For y outside H₀, ranks 3 and 2 have weights
(lower bounds on R) at least p^(s−3) and (1−p⁻²)p^(s−4)
respectively. Any further saved dimension multiplies both by p.

* For r₀ ≥ 2 we have s ≥ 5. At least one variable row is nonzero
  on fraction ≥ 1−p⁻² at every slope. Thus the contribution is
  at least (1−p⁻²)³ p^(s−4). At p = 2, s = 5, where this is short,
  both rows are independent on at least 1/4 of each slope, since
  each of the three combinations vanishes on at most 1/4.
  This adds at least (3/4)(1/4)(4−3/2), enough.
* For r₀ = 1 the constant row is nonzero except possibly at one
  slope. On each active slope ρ ≥ 2, with ρ = 3 on fraction ≥ 1−1/p
  because the variable affine space has dimension at least two.
  If all slopes are active the lower bound is
  (1−p⁻²)((1−1/p)p + (1−p⁻²)/p) ≥ 1, already at s = 4.
  If a slope is inactive, use the extra shared factor on the
  remaining fraction 1−1/p, more than compensating for the omission.
* For r₀ = 0, a zero matrix at a slope gives two additional
  forms divisible by the same factor as η, and
  rank two matrices at all other slopes. If matrices have rank
  two everywhere, the result is immediate. If a rank-one slope
  and a rank-two slope coexist, omit one rank-one slope and gain
  a further dimension everywhere else. The contribution is at
  least (1−1/p)p(1−p⁻²) plus
  ((p−1)/p²) p (p−(1−p⁻²)), which exceeds one.
  Finally if all matrices have rank one, they have a common image
  line in H₀* since a common kernel is excluded by combined
  injectivity. Indeed two independent rank-one matrices must
  share an image or kernel if their sum has rank one. Thus
  U = Λ²T for T spanned by a,b and a lift of the image covector.
  For every y not annihilated by T, ρ = 2 and d = 1 on a complement
  defined by a member of T. The bound is at least
  (1−p⁻³)(1−p⁻²)p ≥ 1.

**Four forms on five coordinates.** We use weights p² for rank four
and p(1−p⁻²) for rank three outside H₀, with d ≤ 3.
For p ≥ 3, if r₀ ≥ 2, two variable rows are independent on fraction
at least 1−(p+1)/p² of each slope by applying the rank-two bound to
their projective combinations. If r₀ = 1 the two constant rows are
not both zero except possibly on one slope. On each remaining slope
the variable row avoids a given nonzero constant row's span with
probability ≥ 1−1/p. For r₀ = 0 at most one slope has matrix rank
below two by combined injectivity. The three resulting good fractions

    (1−p⁻²)(1−(p+1)/p²),     (1−1/p)²,     1−1/p

are each at least 1/(p(1−p⁻²)).

Here are details for the binary field. It suffices to accumulate
weight 32 across the three sets of eight vectors, using weight 3/2
for rank three, 4 for rank four, and doubling these whenever d ≤ 2.

* r₀ = 3. In suitable row coordinates the matrix is C_e plus the
  alternating three-by-three matrix with upper entries z₃,z₂,z₁.
  At most two shifts have rank at most one. The polynomial
  vᵀC_e v is unchanged as a formal polynomial and determines the
  two linear factors of any rank-one matrix up to interchange.
  The zero polynomial allows only the zero matrix among these
  low ranks. If any slope has a nonzero determinant function, it
  has at least two nonzero values by degree at most two. Hence
  the weight is at least 18·(3/2)+2·(4−3/2) = 32.
  If all determinant functions vanish, the mixed quadratic terms
  force C_e symmetric and then the reduced linear terms force
  its diagonal zero, by determinant expansion. By shifting the two
  slope generators independently in H₀ one removes both alternating
  matrices. Subtracting multiples of η removes the remaining pure
  slope components. Thus U is the direct sum of the line η and
  the exterior square of the dual of H₀ in these coordinates.
  The 21 vectors with both components nonzero have rank three and
  d ≤ 2 by a factor in the latter three-space.
* r₀ = 2. The two variable forms on H₀ can be written u∧v,u∧w in
  a dual basis, since their two factor planes meet. Let F_e be the
  constant row. If F_e is neither 0 nor u, at most one z has
  matrix rank below two. A difference of two such shifts would
  have both contractions in the line F_e, forcing first u(z−z′)=0
  by dependence and then z−z′=0. Moreover the quadratic part of the
  determinant is u(z)F_e(z), nonzero in mixed degree, so at least
  two vectors have rank four. If F_e = u, project modulo u. The
  two rows become a fixed square matrix plus u(z) times the identity.
  Either all eight have ρ ≥ 3 or four have ρ = 4 and the other
  four have ρ = 2. If F_e never vanishes, at least two slopes have
  F_e distinct from u. The total is at least
  2(7·(3/2)+2·(4−3/2))+8·(3/2) > 32.
  If F_e vanishes once, the two other slopes have d ≤ 2 by the
  shared factor. Each contributes at least 16.
* r₀ = 1. If both constant rows vanish on one slope, the other
  two have independent rows and d ≤ 2. If all three have constant
  rank two, 24 vectors suffice. If ranks one and two coexist,
  omit a rank-one slope and use its shared factor. At least
  8+4 vectors on the other two slopes have ρ ≥ 3, since the
  variable row ranges over an affine plane. If all three constant
  matrices have rank one, the same common-image argument as above
  gives Λ²T ⊂ U for a three-space T. The fourth form B has
  B(−,T^⊥) nonzero, since otherwise B belongs to Λ²T. At least
  16 vectors have nonzero contraction on T^⊥. Removing the at most
  four in T^⊥ leaves at least 12 with ρ ≥ 3 and d ≤ 2.
* r₀ = 0. One slope with matrix rank below two gives at least two
  more forms with a common factor with η, and all other slopes
  have rank at least two by combined injectivity. Otherwise all
  24 vectors have ρ ≥ 3.

These arguments use only the dimensions of the projected spaces.
They impose no limit on the number of short factors or the arity.

### 27.5. Assembly

**Theorem.** For every finite p-group G of
class at most three with [G′,G] ≅ Cₚ² and every word of arbitrary
arity k ≥ 1 in the intermediate range of §27, the number of identity
values is at least |G|^(k−1), at every prime and without an exponent
bound.

Indeed t ≤ 2 is covered by §§23.3–26. When the common kernel in W₁
has codimension one, apply §25.1. For t ≥ 3 the argument below makes
no lower bound assumption on the codimension of ker Γ in V₁.
We have m ≥ t and
t ≤ s(s−1)/2, so m+s ≥ 6. Section 27.1 treats all remaining unit rows.
For divisible rows one may assume m+s ≤ 9. To see this directly,
first set partners vᵢ and x to identity and retain first endpoints
and spares on which T vanishes. This costs at most p⁶ for two cubics.
For each such choice the equation modulo D in x ∈ H and partners
is additive, costing at most |pʳW|. On the kernel, the non-triple
part is additive into D and adding the triples gives two cubics
with a common zero, costing at most another p⁶. The resulting
normalized lower bound is p^(m+s−10).
The inequalities m ≥ t and t ≤ s(s−1)/2 leave only t = 3 with s ≥ 3, t = 4 with s = 4,5
and t = 5 with s = 4. Sections 27.2–27.4 cover them all.

### 27.6. All words when the third layer is elementary of rank two

**Theorem.** Let $G$ be a finite $p$-group of class at most three with
$[G',G]\cong C_p^2$. Then $N_{w,G}(1)\ge|G|^{k-1}$ for every $k\ge1$ and
every word $w\in F_k$.

**Proof.** Bring $w$ to the normal form of §23, with $v_p(e_1)$ least among
the residual pairs. Put $e_1=0$ and $v_p(e_1)=\infty$ if there are none.

* If $p\nmid e_1$, use §25.1 when $w_{\mathrm{eff}}=1$ and §25.2 when
  $w_{\mathrm{eff}}\ge2$. The value $w_{\mathrm{eff}}=0$ would mean that
  $A$ is central, hence $D=1$.
* If $v_p(e_1)\ge\min(v_p(n),v_p(\exp A))$, every residual pair can be
  absorbed into the power of $x$. Use Corollary N17 of §R13.11 when
  $p\mid n$ and the shift in §R13.0 when $p\nmid n$.
* Otherwise $1\le v_p(e_1)<\min(v_p(n),v_p(\exp A))$. Use §27.5.

These three alternatives are exhaustive. $\square$

## R13. The absorbable case in rank two

The section numbers of this part carry the letter R, to keep them apart
from Section 13 of Part I.

### R13.0. Setting and tools

Let $G$ be a finite $p$-group of class at most three, $A=[G,G]$,
$D=[A,G]$, $W=A/D$, $V=G/A$, $V_1=V/pV$ and $W_1=W/pW$. We assume that $D$
is elementary abelian, $D\cong C_p^r$. The commutator pairing and the action
of $G$ on $A$ induce

$$\beta:V_1\times V_1\to W_1,\qquad \Gamma:V_1\to\operatorname{Hom}(W_1,D),$$

where $\beta$ is alternating and bilinear with spanning image and
$\Gamma(v)(\bar a)=[a,v]$ is linear in $v$, with values that together span
$D$. The second map is well defined on $W_1$ because $D$ is central of
exponent $p$. We write $[[a,b],c]$ for $\Gamma(c)(\beta(a,b))$. The
Hall-Witt identity in class three gives the Jacobi identity

$$\Gamma(c)\beta(a,b)+\Gamma(a)\beta(b,c)+\Gamma(b)\beta(c,a)=0 .$$

*Absorption.* Suppose $\gcd(n,\exp A)$ divides every residual exponent
$e_{ij}$. Then there are integers $m_{ij}$ with $e_{ij}\equiv
nm_{ij}\pmod{\exp A}$. Put $R(z)=\prod_{i<j}[z_i,z_j]^{m_{ij}}\in A$. By
§11.2 the substitution $x\mapsto xR(z)^{-1}$ preserves the uniform measure on
$A\times G^{k-1}$ and removes all residual pairs. It changes only the triple
commutators among the other letters.

*Shift.* If $p\nmid n$ then $\gcd(n,\exp A)=1$, so every residual pair is
absorbed. After the absorption restrict $x$ to $D$. The word is then
$x^nT(z)$ with $T(z)\in D$, and $x^n$ is uniform on $D$ because
$c\mapsto c^n$ is a bijection of $D$. Hence
$\Pr(w=1)\ge\frac{|D|}{|G|}\cdot\frac1{|D|}=\frac1{|G|}$. From now on
$p\mid n$, so $D^n=1$.

*Warning's theorem.* Let $g_1,\dots,g_c$ be polynomials over $\mathbb F_p$ in
$N$ variables, of degrees at most $d_1,\dots,d_c$, with a common zero. Then
they vanish together on a proportion at least $p^{-(d_1+\dots+d_c)}$ of
$\mathbb F_p^N$. This is Warning's second theorem.

*Support bound.* A polynomial function on $\mathbb F_p^N$ that is not
identically zero and has degree at most $s(p-1)$ is nonzero on a proportion at
least $p^{-s}$ of $\mathbb F_p^N$. For degree at most $e<p$ the proportion is
at least $1-e/p$.

### R13.3. Arbitrary arity with absorbable residual pairs: 2-Split Lemma and $D \le C_p^2$

Now let $G$ be a finite class-$\le 3$ $p$-group with $A = G'$, $D = [A, G] \cong C_p^r$ ($r \ge 1$), $W = A / D$, $V = G / A$, $W_1 = W / p W$, $V_1 = V / p V$, and $\beta : V_1 \times V_1 \to W_1$, $\Gamma : V_1 \to \operatorname{Hom}(W_1, D)$ as in §R13.0. Let $w \in F_k$ ($k \ge 1$) concentrate exponent sums into $x^n$, with $\gcd(n, \exp A)$ dividing all residual pair coefficients $e_{ij}$ on the other $k - 1$ letters modulo weight $3$.

If $p$ does not divide $n$, then $D^n = D$ and the shift in §R13.0 gives $N_w(1) \ge |G|^{k - 1}$ (on $E = D$, shifting $x \to x c$ fills $D$ uniformly). Assume now $p | n$ (including $n = 0$), so $D^n = 1$. Put $E = \{a \in A : a^n \in D\}$ and $p^m = |W[n]|$ ($|E| = p^{r + m}$, $w_1 = \dim W[p] \le m$). By §11.2, translating $x \to x R(z)^{-1}$ cancels all residual pairs; since $\exp(D) = p$ and $p | n$, the maps $x \to x^n$ and $(x, v) \to [x, v]$ kill $D$, $E^p$, $A$, and $G^p$, inducing $\mathbb F_p$-linear maps $\alpha : X_1 \to D$ and $\iota : X_1 \to W_1$ on $X_1 = E / (D E^p)$ (note $\iota$ need not be surjective or injective when $\exp W > p$). Uniform $(x, z) \in E \times G^{k-1}$ pushes forward to uniform $(\bar{x}, z_1, \dots , z_{k-1}) \in X_1 \times V_1^{k-1}$, and it suffices to prove

$$\begin{aligned}
&\Pr_{\bar{x} \in X_1, z \in V_1^{k-1}}(f(\bar{x}, z) = 0) \ge p^{-(r + m)}, \\
&f(\bar{x}, z) = \alpha(\bar{x}) + \Gamma(\sum_i b_i z_i)(\iota(\bar{x})) + T(z) \in D = \mathbb F_p^r.
\end{aligned}\tag{R13.1}$$

**Lemma N3 (Partial 2-Split Lemma; all $r \ge 1$, all $p \ge 2$, all $k \ge 1$).**
Suppose $V_1 = T_0 \oplus S_0$ is a direct sum of subspaces with $\Gamma(T_0)(\beta(T_0, T_0)) = 0$ (i.e. $[[T_0, T_0], T_0] = 0$ in $D$), and suppose $c$ linearly independent functionals $\chi_1, \dots , \chi_c \in D^*$ vanish on $[[S_0, S_0], S_0]$. Then the left-hand side of (R13.1) is at least $p^{-(3 r - c)}$. Consequently, $N_w(1) \ge |G|^{k - 1}$ holds whenever $m \ge 2 r - c$. (In particular, $c = 0$ closes all $m \ge 2 r$; a full 2-split with $c = r$ gives $p^{-2 r}$ and closes all $m \ge r$.)

*Proof.* Write $z_i = t_i + s_i$ with $t_i \in T_0$, $s_i \in S_0$. Fix $t = (t_1, \dots , t_{k-1}) \in T_0^{k-1}$. Extend $\chi_1, \dots , \chi_c$ to a basis of $D^*$. In coordinates on $X_1 \times S_0^{k-1}$, every coordinate of $f(\bar{x}, t + s)$ has total degree $\le 3$ (since $\bar{x}$ enters only linearly and bilinearly with $s_i$), and the first $c$ coordinates have total degree $\le 2$ (since $\chi_a([[S_0, S_0], S_0]) = 0$ removes all cubic $s$-terms). At $(\bar{x}, s) = (0, 0)$, $f(0, t) = T(t) = 0$ (since $[[T_0, T_0], T_0] = 0$). Warning's theorem gives $\Pr_{\bar{x}, s}(f = 0 | t) \ge p^{-(2 c + 3 (r - c))} = p^{-(3 r - c)}$. Average over $t$. $\square$

Put $R_W = \bigcap_{v \in V_1} \ker(\Gamma(v)) \le W_1$ and $w_{\mathrm{eff}} = \dim(W_1 / R_W)$. Since $\Gamma(V_1)(W_1)$ spans $D \ne 0$, we have $1 \le w_{\mathrm{eff}} \le w_1 \le m$. Replacing $W_1$ by $\bar{W} = W_1 / R_W$ preserves surjectivity of $\beta$, spanning of $D$ by $\Gamma$, Jacobi, and $f$, while making $\bigcap_v \ker(\Gamma(v)) = 0$. Put $K = \ker(\Gamma) \le V_1$ and $h = \dim(\Gamma(V_1)) = \operatorname{codim}(K)$. By Jacobi on $(u_1, u_2, v)$ ($u_1, u_2 \in K$, $v \in V_1$), $\Gamma(v)(\beta(u_1, u_2)) = 0$ for all $v$, so $\beta(K, K) = 0$.

**Theorem N4 (arbitrary arity for $D \le C_p^2$, all $p \ge 2$, whenever $(w_{\mathrm{eff}}, m) \ne (3, 3)$).**
Let $G$ be a finite class-$\le 3$ $p$-group ($p \ge 2$, arbitrary exponent) with $\exp([G', G]) | p$ and $\operatorname{rank}([G', G]) \le 2$. Let $w \in F_k$ ($k \ge 1$) concentrate exponent sums into $x^n$, with $\gcd(n, \exp G')$ dividing all residual pair coefficients modulo weight $3$. If $[G', G]$ is cyclic ($|D| \le p$), or $p$ does not divide $n$, or $(w_{\mathrm{eff}}, m) \ne (3, 3)$ (i.e. $m \in \{1, 2\}$, or $m \ge 4$, or $w_{\mathrm{eff}} \le 2$), then $N_w(1) \ge |G|^{k - 1}$.

*Proof.* For cyclic $D$ the statement is the theorem of §11; $p \nmid n$ is noted above. Assume $D \cong C_p^2$ ($r = 2$) and $p | n$. We verify (R13.1), using the reduced $\bar{W}$ of dimension $w_{\mathrm{eff}} \le m$.
- *Case $m \ge 4$:* Lemma N3 with $c = 0$ gives $\Pr \ge p^{-6} \ge p^{-(2 + m)}$.
- *Case $w_{\mathrm{eff}} = 1$ (any $m \ge 1$):* Here $\Gamma : V_1 \to \operatorname{Hom}(\mathbb F_p, \mathbb F_p^2) = \mathbb F_p^2$ is surjective ($h = 2$). Pick $e_1, e_2$ with $\Gamma(e_a) = d_a$ (a basis of $D$), so $V_1 = \mathbb F_p e_1 \oplus \mathbb F_p e_2 \oplus K$. For $u \in K$, Jacobi $(e_1, e_2, u)$ gives $\beta(e_2, u) d_1 - \beta(e_1, u) d_2 = 0$, so $\beta(V_1, K) = 0$. By Fourier inversion on $D$, $\Pr(f = 0) = p^{-2} \sum_{\chi \in D^*} E[\zeta_p^{\chi(f)}]$. The trivial character gives $1$. For $\chi \ne 0$, pick a basis $(s_0, t_0)$ of $\mathbb F_p e_1 + \mathbb F_p e_2$ with $\chi(\Gamma(t_0)(1)) = 0$, and write $z_i = a_i s_0 + b'_i t_0 + u_i$ ($u_i \in K$). Since $\beta(V_1, K) = 0$ and $\beta$ is alternating, $\chi(\Gamma(z_l)(\beta(z_i, z_j))) = a_l (a_i b'_j - b'_i a_j) \chi(\Gamma(s_0)(\beta(s_0, t_0)))$ is homogeneous linear in $b'$ for fixed $a$, while $\chi(\alpha(\bar{x}) + \Gamma(\sum b_i z_i)(\iota(\bar{x})))$ is homogeneous linear in $\bar{x}$ and independent of $b'$. Thus for each fixed $a$, $(\bar{x}, b') \to \chi(f)$ is a homomorphism into $\mathbb F_p$, so its expectation is $0$ or $1$ ($\ge 0$). Hence $\Pr(f = 0) \ge p^{-2} > p^{-(2 + m)}$.
- *Case $w_{\mathrm{eff}} = 2$ (so $m \ge 2$; target $p^{-4}$):* Identify $\operatorname{Hom}(\bar{W}, D)$ with $M_2(\mathbb F_p)$, so $1 \le h \le 4$.
  - *$h = 1$:* Take $T_0 = \mathbb F_p e_1$ ($e_1 \notin K$), $S_0 = K$. Both have $\beta = 0$; Lemma N3 ($c = 2$) gives $p^{-4}$ (indeed linear in $(\bar{x}, s)$ gives $p^{-2}$).
  - *$h = 2$:* Write $V_1 = \mathbb F_p e_1 \oplus \mathbb F_p e_2 \oplus K$, $M_a = \Gamma(e_a)$, and $U_0 = \beta(e_1, K) + \beta(e_2, K) \le \bar{W}$.
    - If $\beta(e_1, e_2) \in U_0$, write $\beta(e_1, e_2) = \beta(e_1, u_2) + \beta(u_1, e_2)$ ($u_1, u_2 \in K$). Since $\beta(u_1, u_2) = 0$, $\beta(e_1 - u_1, e_2 - u_2) = 0$. Put $T_0 = \operatorname{span}(e_1 - u_1, e_2 - u_2)$ and $S_0 = K$ (full 2-split, giving $p^{-4}$).
    - If $\beta(e_1, e_2) \notin U_0$, since $\beta(V_1, V_1)$ spans $\bar{W}$ (dim $2$) and $\beta(K, K) = 0$, we have $\dim U_0 = 1$, say $U_0 = \mathbb F_p w_2$ ($w_2 \ne 0$). Write $\beta(e_a, u) = \ell_a(u) w_2$ ($a = 1, 2$), not both zero. Jacobi $(e_1, e_2, u)$ gives $\ell_2(u) M_1(w_2) = \ell_1(u) M_2(w_2)$ for all $u \in K$, so $M_1(w_2)$ and $M_2(w_2)$ are linearly dependent. Because $\ker M_1 \cap \ker M_2 = 0$, they are not both zero. Change basis of $\mathbb F_p e_1 + \mathbb F_p e_2$ to $(e'_1, e'_2)$ with $\Gamma(e'_2)(w_2) = 0$ and $\Gamma(e'_1)(w_2) \ne 0$ (leaving $U_0 = \mathbb F_p w_2$ unchanged). Jacobi then gives $\Gamma(e'_1)(\beta(e'_2, u)) = \Gamma(e'_2)(\beta(e'_1, u)) = 0$ for all $u \in K$, forcing $\beta(e'_2, K) = 0$. Put $T_0 = \mathbb F_p e'_1$ and $S_0 = \mathbb F_p e'_2 \oplus K$ (full 2-split, giving $p^{-4}$).
  - *$h = 4$ ($\Gamma(V_1) = M_2(\mathbb F_p)$):* Pick independent $\chi, \chi' \in D^* \setminus \{0\}$ and set $K_\chi = \ker(\chi \circ \Gamma)$, $K_{\chi'} = \ker(\chi' \circ \Gamma)$. Each has codimension $2$, $K_\chi \cap K_{\chi'} = K$, and $\chi \circ \Gamma, \chi' \circ \Gamma : V_1 \to \bar{W}^*$ are surjective. By Jacobi, $\beta(K_\chi, K_\chi) = \beta(K_{\chi'}, K_{\chi'}) = 0$. Pick a $2$-dimensional complement $T_0$ of $K$ in $K_{\chi'}$ and put $S_0 = K_\chi$ (full 2-split, giving $p^{-4}$).
  - *$h = 3$:* Write $\Gamma(V_1) = \{X \in M_2(\mathbb F_p) : \operatorname{tr}(A X) = 0\}$ for a nonzero $A \in M_2(\mathbb F_p)$.
    - *$\operatorname{rank}(A) = 2$:* Change basis so $\Gamma(V_1) = \{X : X_{00} + X_{11} = 0\}$ (valid at $p = 2$ as well), with basis $H = \operatorname{diag}(1, -1)$, $E = E_{01}$, $F = E_{10}$ lifted to $e_0, e_1, e_2$. For $u \in K$, write $\beta(e_0, u) = (h_1, h_2)$, $\beta(e_1, u) = (a_1, a_2)$, $\beta(e_2, u) = (b_1, b_2)$. Jacobi on $(e_1, e_2, u)$ gives $E(b) = F(a)$, so $a_1 = b_2 = 0$; on $(e_0, e_1, u)$ gives $H(a) = E(h)$, so $a_2 = h_2 = 0$; on $(e_0, e_2, u)$ gives $H(b) = F(h)$, so $b_1 = h_1 = 0$. Thus $\beta(V_1, K) = 0$ for every $p \ge 2$. Since $\dim \Lambda^2(\operatorname{span}(e_0, e_1, e_2)) = 3 > 2 = \dim \bar{W}$ and every nonzero element of $\Lambda^2(\mathbb F_p^3)$ is decomposable, there is a $2$-plane $S_1 \le \operatorname{span}(e_0, e_1, e_2)$ with $\beta(S_1, S_1) = 0$. Put $S_0 = S_1 \oplus K$ and $T_0$ a $1$-dimensional complement in $\operatorname{span}(e_0, e_1, e_2)$ (full 2-split, giving $p^{-4}$).
    - *$\operatorname{rank}(A) = 1$:* Choose bases $(w_1, w_2)$ of $\bar{W}$ and $(d_1, d_2)$ of $D$ so $\Gamma(V_1) = \operatorname{span}(E_{00}, E_{01}, E_{10})$, lifted to $e_0, e_1, e_2$. For $u \in K$, Jacobi on $(e_0, e_2, u)$, $(e_1, e_2, u)$, $(e_0, e_1, u)$ gives $\beta(e_0, u) = \beta(e_2, u) = 0$ and $\beta(e_1, u) = \ell(u) w_2$ for some $\ell \in K^*$. If $\ell = 0$, $\beta(V_1, K) = 0$ and the same $2$-plane $S_1$ gives a full 2-split ($p^{-4}$). Otherwise pick $u_0 \in K$ with $\ell(u_0) = 1$ and put $K_0 = \ker(\ell)$, so $\beta(V_1, K_0) = 0$. Jacobi on $(e_0, e_1, e_2)$ gives $\beta(e_0, e_1) = p_2 w_2$, $\beta(e_0, e_2) = (q_1, r_0)$, $\beta(e_1, e_2) = (r_0, s_2)$. Replacing $e_0$ by $e_0 + p_2 u_0$ and $e_2$ by $e_2 - s_2 u_0$ kills $p_2$ and $s_2$ without changing $\beta(e_0, e_2)$ or $\beta(., K)$. Writing $z_i = x_i e_0 + y_i e_1 + t_i e_2 + v_i u_0 + k_i$ ($k_i \in K_0$), $T(z) = \sum c_{ijl} [[z_i, z_j], z_l]$, $\Phi(a, b', c') = \sum c_{ijl}(a_i b'_j - b'_i a_j) c'_l$, and $q(a, b') = \Phi(a, b', a) = \sum_s b'_s Q_s(a)$ (with each $Q_s$ homogeneous quadratic), the two coordinates of $f$ are

$$\begin{aligned}
&F_2 = \alpha_2(\bar{x}) + \iota_1(\bar{x})(b . t) - q_1 q(t, x) - r_0 q(t, y), \\
&F_1 = \alpha_1(\bar{x}) + \iota_1(\bar{x})(b . x) + \iota_2(\bar{x})(b . y) \\
&\quad + q_1 q(x, t) + r_0 \Phi(y, t, x) + r_0 \Phi(x, t, y) + q(y, v).
\end{aligned}$$

      Fix any $t \in \mathbb F_p^{k-1}$.
      *Subcase 1:* Every $Q_s$ vanishes identically as a function on $\mathbb F_p^{k-1}$ (so $q$ is identically $0$). Then in $(\bar{x}, x, y, v)$, $F_2$ has degree $\le 1$, $F_1$ has degree $\le 2$, and both vanish at $0$; Warning gives $\Pr(F_1 = F_2 = 0 | t) \ge p^{-3} > p^{-4}$.
      *Subcase 2:* Some $Q_{s_0}$ is not identically $0$ as a function on $\mathbb F_p^{k-1}$. Let $H_t = \{(\bar{x}, x, y) : F_2(\bar{x}, x, y, t) = 0\}$, a linear subspace of codimension $\le 1$ ($\Pr(H_t) \ge p^{-1}$). If $Q_{s_0}(y)$ is not identically $0$ on $H_t$, its restriction to $H_t$ is a nonzero quadratic ($\deg 2 \le 2(p - 1)$ for all $p \ge 2$), so by the support bound $\Pr_{H_t}(Q_{s_0}(y) \ne 0) \ge p^{-2}$; for each such $(\bar{x}, x, y)$ and arbitrary $(v_s)_{s \ne s_0}$, $F_1 = 0$ has a unique solution $v_{s_0} \in \mathbb F_p$ (probability $p^{-1}$), giving $\Pr(F_1 = F_2 = 0 | t) \ge p^{-4}$. If instead $Q_{s_0}(y)$ vanishes identically on $H_t$, then the linear form $F_2(., ., ., t)$ must depend only on $y$ and be nonzero: hence $q_1 q(t, x) = 0$ for all $x$ while $r_0 q(t, y)$ is not identically $0$ in $y$. Thus $q(t, .)$ is nonzero, forcing $q_1 = 0$, and $H_t = \{(\bar{x}, x, y) : q(t, y) = 0\}$ leaves $\bar{x}$ and $x$ unconstrained. For each fixed $y$ with $q(t, y) = 0$ (probability $p^{-1}$), $F_1$ (with $q_1 = 0$) is a single polynomial of degree $\le 2$ in $(\bar{x}, x, v)$ vanishing at $(0, 0, 0)$, so Warning gives $\Pr(F_1 = 0 | t, y) \ge p^{-2}$, hence $\Pr(F_1 = F_2 = 0 | t) \ge p^{-3} > p^{-4}$. Averaging over $t$ finishes the proof. $\square$

### R13.5. Arbitrary arity at $(w_{\mathrm{eff}}, m) = (3, 3)$ ($D = C_p^2$, absorbable pairs)

In the setup of §R13.3 with $D \cong C_p^2$, $p | n$, and $(w_{\mathrm{eff}}, m) = (3, 3)$ (target $p^{-5}$ in (R13.1)), replace $W_1$ by $\bar{W} = W_1 / R_W \cong \mathbb F_p^3$, put $K = \ker(\Gamma)$, $h = \dim \Gamma(V_1) \in \{1, \dots , 6\}$, and for each $\chi \in D^* \setminus \{0\}$ set $K_\chi = \ker(\chi \circ \Gamma) \ge K$ and $d(\chi) = \operatorname{codim}(K_\chi) = \dim (\chi \circ \Gamma)(V_1) \in \{1, 2, 3\}$. By Jacobi on $(a, b, v)$ ($a, b \in K_\chi$, $v \in V_1$), $\beta(K_\chi, K_\chi) \le (\operatorname{im}(\chi \circ \Gamma))^\perp$; in particular, $d(\chi) = 3$ implies $\beta(K_\chi, K_\chi) = 0$ (so $[[K_\chi, K_\chi], K_\chi] = 0$), while $\chi([[K_\chi, K_\chi], K_\chi]) = 0$ always.

**Theorem N8 (closes $h \in \{1, 2, 5, 6\}$ and $\min_{\chi \ne 0} d(\chi) \le 1$ at $(w_{\mathrm{eff}}, m) = (3, 3)$, all $p \ge 2$, arbitrary $K$).**
In Theorem N4 with $(w_{\mathrm{eff}}, m) = (3, 3)$, the bound $N_w(1) \ge |G|^{k - 1}$ holds for every prime $p \ge 2$, every $k \ge 1$, and arbitrary $K = \ker(\Gamma)$ whenever $h \in \{1, 2, 5, 6\}$ or there exists $\chi \in D^* \setminus \{0\}$ with $d(\chi) \le 1$.

*Proof.*
- *Case $\exists \chi \ne 0$ with $d(\chi) \le 1$ (includes $h = 1$):* Pick a complement $T_0$ of $K_\chi$ ($\dim T_0 \le 1$, so $[[T_0, T_0], T_0] = 0$) and put $S_0 = K_\chi$ ($\chi([[S_0, S_0], S_0]) = 0$). Lemma N3 ($c = 1$) gives $p^{-5}$.
- *Case $h = 6$ ($\Gamma(V_1) = M_{2 \times 3}(\mathbb F_p)$):* Pick independent $\chi, \chi' \in D^*$. Then $d(\chi) = d(\chi') = 3$, $K_\chi \cap K_{\chi'} = K$, $\dim(K_\chi / K) = \dim(K_{\chi'} / K) = 3$, and $\beta(K_\chi, K_\chi) = \beta(K_{\chi'}, K_{\chi'}) = 0$. Taking $T_0$ a $3$-dim complement of $K$ in $K_{\chi'}$ and $S_0 = K_\chi$ gives a full 2-split ($p^{-4}$).
- *Case $h = 5$:* Write $\Gamma(V_1) = \{X \in M_{2 \times 3}(\mathbb F_p) : \operatorname{tr}(A^T X) = 0\}$ for a nonzero $A \in M_{2 \times 3}(\mathbb F_p)$.
  - *$\operatorname{rank}(A) = 1$:* Change bases so $A = E_{12}$, $\Gamma(V_1) = \operatorname{span}(E_{00}, E_{01}, E_{02}, E_{10}, E_{11})$. Then $d(1, 0) = 3$ ($\dim(K_{(1,0)}/K) = 2$, $\beta(K_{(1,0)}, K_{(1,0)}) = 0$), $d(0, 1) = 2$ ($\dim(K_{(0,1)}/K) = 3$), and $K_{(1,0)} \cap K_{(0,1)} = K$. Take $T_0$ a $2$-dim complement of $K$ in $K_{(1,0)}$ and $S_0 = K_{(0,1)}$; Lemma N3 ($c = 1$) gives $p^{-5}$.
  - *$\operatorname{rank}(A) = 2$:* Change bases so $A = E_{00} + E_{11}$, $\Gamma(V_1) = \{X : X_{00} + X_{11} = 0\}$ (valid at $p = 2$ as well), with basis $H = E_{00} - E_{11}$, $E_{01}$, $E_{10}$, $E_{02}$, $E_{12}$ lifted to $e_0, e_1, e_2, e_3, e_4$, and put $V_0 = \operatorname{span}(e_0, \dots , e_4)$. For $u \in K$, Jacobi on $(e_i, e_j, u)$ ($(i, j)$ running over $\{0, 1, 2\}$ and pairs with $3, 4$) forces $\beta(e_i, u) = 0$ for all $i = 0, \dots , 4$, i.e., $\beta(V_1, K) = 0$ for every $p \ge 2$. On $V_0$, solving the 10 triples of Jacobi equations (each with unit coefficients $\pm 1$, valid over $\mathbb Z$ and every $\mathbb F_p$) yields the exact $10$-parameter family $(a_0, \dots , a_9) \in \mathbb F_p^{10}$:
    $\beta(e_0, e_1) = (a_3, a_0, a_4)$, $\beta(e_0, e_2) = (a_1, a_2, -a_5)$, $\beta(e_1, e_2) = (a_2, a_3, -a_6)$, $\beta(e_0, e_3) = \beta(e_1, e_4) = (-a_6, a_4, a_8)$, $\beta(e_0, e_4) = (-a_5, -a_6, a_7)$, $\beta(e_2, e_3) = (a_5, a_6, -a_7)$, $\beta(e_1, e_3) = \beta(e_2, e_4) = 0$, $\beta(e_3, e_4) = (a_7, a_8, a_9)$.
    For every $\chi = (\alpha, \beta) \ne (0, 0)$, $d(\chi) = 3$ and $K_\chi = \operatorname{span}(w_\chi, v_\chi) \oplus K$ with $w_\chi = \beta e_3 - \alpha e_4$, $v_\chi = \alpha \beta e_0 + \beta^2 e_1 - \alpha^2 e_2$ ($\beta(K_\chi, K_\chi) = 0$).
    *Subcase 1: $a_7 = a_8 = a_9 = 0$.* Then $\beta(e_3, e_4) = 0$ and every $\beta(e_i, e_3), \beta(e_i, e_4)$ has third coordinate $0$. Since $\dim \Lambda^2(\operatorname{span}(e_0, e_1, e_2)) = 3 > 2$, there is a $2$-plane $T_0 \le \operatorname{span}(e_0, e_1, e_2)$ with $\beta(T_0, T_0) \le \mathbb F_p w_2$; since $\Gamma(\operatorname{span}(e_0, e_1, e_2))$ kills $w_2$, $[[T_0, T_0], T_0] = 0$. A nonzero linear form $(c_0, c_1, c_2)$ vanishing on $T_0$ evaluates on $v_\chi$ to the nonzero binary quadratic $c_0 \alpha \beta + c_1 \beta^2 - c_2 \alpha^2$, which has at most $2$ roots in $P^1(\mathbb F_p)$ ($|P^1(\mathbb F_p)| = p + 1 \ge 3$), so some $\chi$ has $v_\chi \notin T_0$. Putting $S_0 = \operatorname{span}(v_\chi, e_3, e_4) \oplus K$ gives $V_1 = T_0 \oplus S_0$ and $\chi([[S_0, S_0], S_0]) = 0$ (since $\Gamma(e_3), \Gamma(e_4)$ read only $w_2$ and $\chi \circ \Gamma(v_\chi) = 0$). Lemma N3 ($c = 1$) gives $p^{-5}$.
    *Subcase 2: $(a_7, a_8, a_9) \ne (0, 0, 0)$.* For any $\chi = (\alpha, \beta) \ne (0, 0)$ and $u \in V_0$ with $\chi \circ \Gamma(u) = (x, -y, z) \in \bar{W}^*$, direct evaluation from the $10$-parameter table gives
    $\chi([u, w_\chi, u]) = P_z(x, y, z) := a_5 x^2 - 2 a_6 x y - a_4 y^2 + 2 z (-a_7 x + a_8 y) - a_9 z^2$,
    $\chi([u, v_\chi, u]) = -\alpha P_x(x, y, z) + \beta P_y(x, y, z)$,
    where $P_x = a_1 x^2 - 2 a_2 x y + a_3 y^2 + 2 z(-a_5 x + a_6 y) + a_7 z^2$ and $P_y = -a_2 x^2 + 2 a_3 x y - a_0 y^2 + 2 z(a_6 x + a_4 y) - a_8 z^2$.
    We claim $P_z(x, y, z) = 0$ has a solution in $\mathbb F_p^3$ with $(x, y) \ne (0, 0)$: at $p = 2$, $P_z = (a_5 x + a_4 y + a_9 z)^2$, solved by $(1, 0, 0)$ if $a_4 = a_5 = 0$ and $(a_4, a_5, 0)$ otherwise; at odd $p$, if $a_9 \ne 0$ then $P_z(0, 0, 1) = -a_9 \ne 0$ so Chevalley-Warning gives a nonzero zero with $(x, y) \ne (0, 0)$, while if $a_9 = 0$ then $(a_7, a_8) \ne (0, 0)$ so choosing $(x, y)$ with $-a_7 x + a_8 y \ne 0$ solves linearly for $z$. Pick nonzero $\chi = (\alpha, \beta)$ killing $-\alpha P_x(x, y, z) + \beta P_y(x, y, z)$ and pick $u \in V_0$ with $\chi \circ \Gamma(u) = (x, -y, z)$. Then $S_0 = K_\chi \oplus \mathbb F_p u$ satisfies $\chi([[S_0, S_0], S_0]) = 0$ (since $\beta(K_\chi, K_\chi) = 0$, $\beta(V_1, K) = 0$, and $\chi \circ \Gamma(K_\chi) = 0$). For $\chi' = (\alpha', \beta')$ not proportional to $\chi$, so that $\Delta := \alpha \beta' - \beta \alpha' \ne 0$, $\chi \circ \Gamma(v_{\chi'}) = \Delta(\alpha', \beta', 0)$ and $\chi \circ \Gamma(w_{\chi'}) = (0, 0, *)$, so $u \in K_\chi + K_{\chi'}$ iff $\beta' x + \alpha' y = 0$. Since $(x, y) \ne (0, 0)$, the conditions $\Delta = 0$ and $\beta' x + \alpha' y = 0$ each exclude one point of $P^1(\mathbb F_p)$, and $|P^1(\mathbb F_p)| = p + 1 \ge 3$, so there exists $\chi'$ with $\Delta \ne 0$ and $\beta' x + \alpha' y \ne 0$; taking $T_0 = \operatorname{span}(w_{\chi'}, v_{\chi'}) \le K_{\chi'}$ ($\beta(T_0, T_0) = 0$) gives $V_1 = T_0 \oplus S_0$ and $p^{-5}$ by Lemma N3 ($c = 1$).
- *Case $h = 2$ (with $d(\chi) = 2$ for every $\chi \ne 0$):* Write $V_1 = \mathbb F_p e_1 \oplus \mathbb F_p e_2 \oplus K$, $M_a = \Gamma(e_a) \in M_{2 \times 3}(\mathbb F_p)$. Since $\ker M_1 \cap \ker M_2 = 0$ and $\operatorname{rank}(M_a) = 2$, choose nonzero $w_3 \in \ker M_1$ and $w_1 \in \ker M_2$, and set $d_2 = M_2 w_3 \ne 0$, $d_1 = M_1 w_1 \ne 0$. If $d_1, d_2$ were dependent, the functional $\chi$ killing $d_1, d_2$ would make $\chi \circ M_1, \chi \circ M_2$ both vanish on $\operatorname{span}(w_1, w_3)$, contradicting $d(\chi) = 2$; thus $(d_1, d_2)$ is a basis of $D$. Choose $w_2 \in \bar{W}$ with $M_1 w_2 = d_2$ (so $(w_1, w_2, w_3)$ is a basis of $\bar{W}$), subtract a multiple of $w_3$ from $w_2$ so $M_2 w_2 = c d_1$ ($c \ne 0$ since $\operatorname{rank} M_2 = 2$), and rescale $e_2$ and $w_3$ to get $M_1 = E_{00} + E_{11}$ and $M_2 = E_{01} + E_{12}$. For $u \in K$, Jacobi $(e_1, e_2, u)$ forces $M_1 \beta(e_2, u) = M_2 \beta(e_1, u)$, so $\beta(e_1, u) = (a_1(u), a_2(u), a_3(u))$ and $\beta(e_2, u) = (a_2(u), a_3(u), a_4(u))$ for four functionals $a_1, a_2, a_3, a_4 \in K^*$. Put $U_0 = \beta(e_1, K) + \beta(e_2, K) \le \bar{W}$.
  - *Case 1 ($\beta(e_1, e_2) \in U_0$):* Write $\beta(e_1, e_2) = \beta(e_1, v_2) + \beta(v_1, e_2)$ ($v_1, v_2 \in K$). Since $\beta(K, K) = 0$, $T_0 = \operatorname{span}(e_1 - v_1, e_2 - v_2)$ and $S_0 = K$ form a full 2-split ($p^{-4}$).
  - *Case 2 ($\beta(e_1, e_2) \notin U_0$):* Since $\beta(V_1, V_1)$ spans $\bar{W}$, $\dim U_0 = 2$, so some nonzero $(c_1, c_2, c_3) \in \mathbb F_p^3$ kills $U_0$, i.e., $c_1 a_1 + c_2 a_2 + c_3 a_3 = 0$ and $c_1 a_2 + c_2 a_3 + c_3 a_4 = 0$ in $K^*$.
    - If $c_3 = 0$, then $a_1, a_2$ are dependent, so $S_0 = \mathbb F_p e_1 \oplus K$, $T_0 = \mathbb F_p e_2$ is a 1-coord 2-split ($p^{-5}$); if $c_1 = 0$, $a_3, a_4$ are dependent and $S_0 = \mathbb F_p e_2 \oplus K$, $T_0 = \mathbb F_p e_1$ gives $p^{-5}$.
    - If $c_1 \ne 0, c_3 \ne 0$, normalize $c_3 = 1$ and consider $q(t) = t^2 + c_2 t + c_1 \in \mathbb F_p[t]$.
      - *If $q(t) = (t - r_1)(t - r_2)$ splits over $\mathbb F_p$:* Then $a_3 - r_1 a_2 = r_2(a_2 - r_1 a_1)$ and $a_4 - r_1 a_3 = r_2^2(a_2 - r_1 a_1)$. Taking $\chi = (-r_1, 1)$, $S_0 = \mathbb F_p(-r_2 e_1 + e_2) \oplus K$, and $T_0 = \mathbb F_p e_1$, we have $\chi([-r_2 e_1 + e_2, u, -r_2 e_1 + e_2]) = (r_2^2 - 2 r_2^2 + r_2^2)(a_2 - r_1 a_1) = 0$ for all $u \in K$ (valid for all $p \ge 2$), giving $p^{-5}$ by Lemma N3 ($c = 1$).
      - *If $q(t)$ is irreducible over $\mathbb F_p$:* If $a_1, a_2$ are dependent, $S_0 = \mathbb F_p e_1 \oplus K$ gives $p^{-5}$. Otherwise $u \to (a_1(u), a_2(u))$ is surjective $K \to \mathbb F_p^2$. Let $C = \begin{pmatrix}0 & -c_1 \\ 1 & -c_2\end{pmatrix}$ be the companion matrix of $q(t)$, so $\mathbb F_p[C] \cong \mathbb F_{p^2}$ is a field and $(a_2, a_3) = (a_1, a_2) C$, $(a_3, a_4) = (a_1, a_2) C^2$. Writing $z_i = x_i e_1 + y_i e_2 + u_i$ ($u_i \in K$) and $Z_i = x_i I + y_i C \in \mathbb F_{p^2}$, the $u$-dependent part of $f(\bar{x}, z)$ in (R13.1) is $\sum_s (a_1(u_s), a_2(u_s)) P_s(Z, Z)$, where $P_s(Z, Z) = \sum_{i, l} (c_{i s l} - c_{s i l}) Z_i Z_l \in \mathbb F_{p^2}$ is a homogeneous quadratic over $\mathbb F_{p^2}$. If every $P_s(Z, Z)$ vanishes identically on $\mathbb F_{p^2}^{k-1}$, then $u$ drops out of $f$; fixing $y$ makes $f$ have degree $\le 2$ in $(\bar{x}, x)$ and vanish at $(0, 0)$ (since $T(y e_2) = 0$), so Warning gives $\Pr \ge p^{-4} > p^{-5}$. If some $P_{s_0}(Z, Z)$ is nonzero, its total degree is $2 < 4 \le p^2$, so by Schwartz-Zippel over $\mathbb F_{p^2}$, $\Pr_Z(P_{s_0}(Z, Z) \ne 0) \ge 1 - 2/p^2 \ge 1/2$. For every such $Z$ and fixed $(\bar{x}, (u_s)_{s \ne s_0})$, multiplying by $P_{s_0}(Z, Z) \in \mathbb F_{p^2}^*$ is bijective and $(a_1, a_2) : K \to \mathbb F_{p^2}$ is surjective, so $\Pr_{u_{s_0}}(f = 0) = p^{-2}$. Total: $\Pr(f = 0) \ge (1 - 2/p^2) p^{-2} \ge (1/2) p^{-2} \ge p^{-3} > p^{-5}$. $\square$

- **Remark N8b ($h = 3$ $\mathbb F_{p^3}$ algebra with zero partial 2-splits, for every prime $p \ne 3$).** For $h = 3, K = 0$, identifying $\Lambda^2(V_0)$ with $V_0^*$ via a volume form turns $\Gamma \circ \beta$ into two trace-zero matrices $M_1, M_2 \in \mathfrak{sl}_3(\mathbb F_p)$ ($\operatorname{tr}(M_i) = 0$ $\Leftrightarrow$ Jacobi), and a $2$-plane $S = \ker(\lambda) \le V_0$ ($\lambda \ne 0$) admits a nonzero $\chi \in D^*$ killing $[[S, S], S]$ iff $\det(\lambda, M_1 \lambda, M_2 \lambda) = 0$. Taking $V_0 = \bar{W} = \mathbb F_{p^3}$, $\beta(u, v) = u^p v^{p^2} - u^{p^2} v^p$, and $\Gamma(z)(w) = (\operatorname{Tr}(\alpha_1 z w), \operatorname{Tr}(\alpha_2 z w))$ with $\alpha_1, \alpha_2 \in \mathbb F_{p^3}$ linearly independent over $\mathbb F_p$ and $\operatorname{Tr}(\alpha_1) = \operatorname{Tr}(\alpha_2) = 0$ (e.g. $\mathbb F_8 = \mathbb F_2[\theta]/(\theta^3 + \theta + 1)$, $\alpha_1 = \theta, \alpha_2 = \theta^2$) gives a genuine Jacobi-valid $h = 3$ algebra (for $a, b, c \in \mathbb F_{p^3}$, $\sum_{\mathrm{cyc}} c \beta(a, b) = \det(c, a, b; c^p, a^p, b^p; c^{p^2}, a^{p^2}, b^{p^2})$ is fixed by Frobenius, hence lies in $\mathbb F_p$, so $\operatorname{Tr}(\alpha_i \sum_{\mathrm{cyc}}) = 0$). On any plane $S = \{z : \operatorname{Tr}(z w) = 0\}$ ($w = \beta(u, v) \ne 0$), $(c_1, c_2)$ kills $[[S, S], S]$ iff $c_1 \alpha_1 + c_2 \alpha_2 \in \mathbb F_p \cdot 1$. For every prime **$p \ne 3$**, $\operatorname{Tr}(1) = 3 \ne 0 \pmod p$ puts $1 \notin \ker(\operatorname{Tr}) = \operatorname{span}(\alpha_1, \alpha_2)$, so $\det(\lambda, M_1 \lambda, M_2 \lambda) \ne 0$ for every $\lambda \ne 0$, and **no** partial 2-split ($c \ge 1$) exists. Thus Lemma N3 alone cannot close $h = 3$ for $p \ne 3$ (including $p = 2$; note $p = 3$ is excluded because $\operatorname{Tr}(1) = 3 = 0$ puts $1 \in \operatorname{span}(\alpha_1, \alpha_2)$, giving a killed coordinate on every plane — and Proposition N8c below closes all ternary $h = 3, K = 0$ algebras via Lemma N3).
- **Proposition N8c (complete closure of $p = 3, h = 3, K = 0$ at $(w_{\mathrm{eff}}, m) = (3, 3)$, arbitrary arity $k \ge 1$).** In the setup of §R13.5 with $p = 3$, $h = 3$, and $K = 0$ (more generally whenever $\beta(V_1, K) = 0$), every Jacobi-valid algebra admits a Lemma N3 split with $c = 1$, giving $N_w(1) \ge |G|^{k - 1}$ for every $k \ge 1$.
  *Proof.* By the criterion in Remark N8b, it suffices to show that for any $M_1, M_2 \in \mathfrak{sl}_3(\mathbb F_3)$, there exists $\lambda \in \mathbb F_3^3 \setminus \{0\}$ with $\det(\lambda, M_1 \lambda, M_2 \lambda) = 0$. If $M_1, M_2$ are linearly dependent over $\mathbb F_3$, then $\det(\lambda, M_1 \lambda, M_2 \lambda) = 0$ for every $\lambda \ne 0$. Otherwise $M_1, M_2$ are linearly independent, so no such $\lambda$ exists iff no nonzero linear combination $A \in \operatorname{span}(M_1, M_2) \setminus \{0\}$ has an eigenvalue in $\mathbb F_3$. Suppose for contradiction that this holds. For any $A \in \mathfrak{sl}_3(\mathbb F_3)$ ($\operatorname{tr}(A) = 0$), its characteristic polynomial is $\chi_A(X) = X^3 + q(A) X - \det(A)$ where $q(A) = -2 q(A) = \operatorname{tr}(A)^2 - 2 q(A) = \operatorname{tr}(A^2) \pmod 3$ is a quadratic form on $\mathfrak{sl}_3(\mathbb F_3)$. Since $x^3 = x$ for all $x \in \mathbb F_3$, $\chi_A(x) = (1 + q(A)) x - \det(A)$ has a root in $\mathbb F_3$ whenever $1 + q(A) \ne 0 \pmod 3$. Thus every nonzero $A \in \operatorname{span}(M_1, M_2)$ must satisfy $q(A) = 2 \pmod 3$. Applying the parallelogram identity $q(M_1 + M_2) + q(M_1 - M_2) = 2 q(M_1) + 2 q(M_2)$ to the four nonzero matrices $M_1, M_2, M_1 + M_2, M_1 - M_2$ yields $2 + 2 \equiv 2(2) + 2(2) \pmod 3$, i.e., $1 \equiv 2 \pmod 3$, contradiction. Taking $S_0 = \ker(\lambda) \oplus K$ and a $1$-dim complement $T_0$ gives $\Pr \ge 3^{-5}$ by Lemma N3 ($c = 1$). $\square$
- **Note on $h = 4$:** After Theorem N8, assume $\min_{\chi \ne 0} d(\chi) \ge 2$. By duality, $U = \Gamma(V_1) = P^\perp$ for a $2$-dim pencil $P \le M_{2 \times 3}(\mathbb F_p)$ with no common left kernel ($\min d(\chi) \ge 2$) and not contained in a single column ($w_{\mathrm{eff}} = 3$); there are exactly $5$ orbits (called diag, jordan, irred, L2 and L1M1 in §R13.9). In every $4$-dim $V_0$, $\dim \ker(\beta : \Lambda^2(V_0) \to \mathbb F_p^3) \ge 3$, so Chevalley-Warning on the quadratic Plucker Pfaffian $\omega_{12} \omega_{34} - \omega_{13} \omega_{24} + \omega_{14} \omega_{23} = 0$ (valid in every characteristic $p \ge 2$, including $p = 2$ where literal $\omega \wedge \omega$ vanishes identically) yields a $2$-plane $T_0 \le V_0$ with $\beta(T_0, T_0) = 0$. The case $h = 4$ is treated in §R13.9 for odd $p$ and in §R13.10 for $p = 2$, and the case $h = 3$ in §R13.11.

### R13.8. An element acting with rank two

**Lemma N11a (rank-2 existence, all $p \ge 2$).**
Let $D \cong C_p^2$, $W_1 = W / p W$, $V_1 = V / p V$, and $\Gamma_1 : V_1 \to \operatorname{Hom}(W_1, D)$ be the induced commutator map (whose images span $D$). If $w_{\mathrm{eff}} = \dim(W_1 / \bigcap_v \ker \Gamma_1(v)) \ge 2$, then there exists $v_0 \in V_1$ with $\operatorname{rank} \Gamma_1(v_0) = 2$ (equivalently $[A, v_0] = D$).

*Proof.* Suppose for contradiction $\operatorname{rank} \Gamma_1(v) \le 1$ for all $v \in V_1$. Pick $A = u_1 w_1^T \in \Gamma_1(V_1)$ of rank $1$. Since $\Gamma_1(V_1)(W_1)$ spans $D$, pick $B = u_2 w_2^T \in \Gamma_1(V_1)$ with $u_2$ independent of $u_1$. If $w_2$ is independent of $w_1$, then $A + B$ has rank $2$, contradiction. Otherwise every such $B$ has $w_2 \propto w_1$; since $w_{\mathrm{eff}} \ge 2$, pick $C = u_3 w_3^T \in \Gamma_1(V_1)$ with $w_3$ independent of $w_1$. Then $u_3 \propto u_1$, since otherwise $A + C$ would have rank $2$. Hence $u_2, u_3$ are independent, and $w_2, w_3$ are independent because $w_2$ is a nonzero multiple of $w_1$; so $B + C = u_2 w_2^T + u_3 w_3^T$ has rank $2$, contradiction. $\square$

### R13.9. Arbitrary-arity closure of $h = 4$ for all odd primes $p \ge 3$ and arbitrary $K$

**Theorem N12 (closes $h = 4$ in Theorem N4 / N8 at $(w_{\mathrm{eff}}, m) = (3, 3)$ for every odd prime $p \ge 3$, every $k \ge 1$, and arbitrary $K = \ker(\Gamma)$).**
In the setup of §R13.5 ($D \cong C_p^2$, $p | n$, $(w_{\mathrm{eff}}, m) = (3, 3)$, absorbable residual pairs), if $p \ge 3$ is odd and $h = \dim \Gamma(V_1) = 4$, then $N_w(1) \ge |G|^{k - 1}$ for every $k \ge 1$ and arbitrary $K = \ker(\Gamma)$.

*Proof.* By Theorem N8, assume $d(\chi) \ge 2$ for every $\chi \in D^* \setminus \{0\}$.

- **Step 1 (Orbit-free $K = 0$ closure, all odd $p \ge 3$):** Suppose $\beta(V_1, K) = 0$, reducing to a $4$-dim complement $V_0$ of $K$ with $\beta : \Lambda^2(V_0) \to \bar{W} \cong \mathbb F_p^3$ surjective, $\ker(\Gamma|_{V_0}) = 0$, and $\bigcap_{v \in V_0} \ker \Gamma(v) = 0$. Since $\dim \ker(\beta) \ge 6 - 3 = 3$, Chevalley-Warning on the quadratic Plucker Pfaffian $\omega_{12} \omega_{34} - \omega_{13} \omega_{24} + \omega_{14} \omega_{23} = 0$ yields a $2$-plane $T_0 = \operatorname{span}(t_1, t_2) \le V_0$ with $\beta(T_0, T_0) = 0$. Extend to $V_0 = \operatorname{span}(e_1, e_2) \oplus T_0$, and put $U = \beta(V_0, T_0) \le \bar{W}$.
  - If $\beta(e_1, e_2) \in U$, write $\beta(e_1, e_2) = -\beta(e_1, t_b) - \beta(t_a, e_2)$ ($t_a, t_b \in T_0$); then $S_0 = \operatorname{span}(e_1 + t_a, e_2 + t_b)$ satisfies $\beta(S_0, S_0) = 0$ and $V_0 = T_0 \oplus S_0$ (full 2-split, giving $p^{-4}$).
  - Otherwise $\dim U = 2$. For $x = x_1 e_1 + x_2 e_2$, let $B(x) : T_0 \to U$ be $t \to \beta(x, t)$. If $\det B(x) = 0$ for all $(x_1, x_2) \in \mathbb F_p^2$, then the $2 \times 2$ pencil $x_1 B(e_1) + x_2 B(e_2)$ is identically singular; since $\operatorname{im} B(e_1) + \operatorname{im} B(e_2) = U$ has dim $2$, $B(e_1)$ and $B(e_2)$ share a nonzero right kernel $t_* \in T_0 \setminus \{0\}$, giving $\beta(V_0, t_*) = 0$, whence Jacobi + surjectivity of $\beta$ force $\Gamma(t_*)(\bar{W}) = 0$, contradicting $\ker(\Gamma|_{V_0}) = 0$. Thus $\det B(x)$ is a nonzero binary quadratic on $P^1(\mathbb F_p)$ ($|P^1(\mathbb F_p)| = p + 1 \ge 4$), so there exist two linearly independent $e_1', e_2' \in \operatorname{span}(e_1, e_2)$ with $\beta(e_i', T_0) = U$. Set $W_3^{(i)} = \mathbb F_p e_i' \oplus T_0$ ($i = 1, 2$; note $\beta(W_3^{(i)}, W_3^{(i)}) = U$ and $W_3^{(1)} + W_3^{(2)} = V_0$).
    - If for some $i \in \{1, 2\}$ and $u \in W_3^{(i)} \setminus T_0$, $\det(\Gamma(u)|_U) \ne 0$: then $t \to \Gamma(u) \beta(u, t)$ is an isomorphism $T_0 \to D$; choose $t \in T_0$ with $\Gamma(u) \beta(u, e_{3-i}' + t) = 0$ and put $S_0 = \operatorname{span}(u, e_{3-i}' + t)$. Then $V_0 = T_0 \oplus S_0$ and $[[S_0, S_0], S_0]$ has dim $\le 1$, killed by some $\chi \ne 0$; Lemma N3 ($c = 1$) gives $p^{-5}$.
    - Otherwise, for both $i = 1, 2$, $\det(\Gamma(e_i' + a t_1 + b t_2)|_U) = 0$ for all $(a, b) \in \mathbb F_p^2$. Since $p \ge 3$ is odd, this quadratic vanishes formally, so homogenizing implies every matrix in the linear subspace $\Gamma(W_3^{(i)})|_U \le M_2(\mathbb F_p)$ has rank $\le 1$. Any singular linear subspace of $M_2(\mathbb F_p)$ has either a common left kernel $\chi_i \in D^* \setminus \{0\}$ (giving $\chi_i([[W_3^{(i)}, W_3^{(i)}], W_3^{(i)}]) = \chi_i(\Gamma(W_3^{(i)})(U)) = 0$, hence the $1 + 3$ split $V_0 = \mathbb F_p e_{3-i}' \oplus W_3^{(i)}$ and $p^{-5}$ by Lemma N3) or a common right kernel $w_*^{(i)} \in U \setminus \{0\}$ ($\Gamma(W_3^{(i)})(w_*^{(i)}) = 0$). If both $i = 1, 2$ have common right kernels: if $w_*^{(1)}, w_*^{(2)}$ are dependent, $\Gamma(V_0)(w_*^{(1)}) = 0$, contradicting $w_{\mathrm{eff}} = 3$; if independent, they span $U$, so $\Gamma(T_0)(U) = 0$, hence $\Gamma(W_3^{(1)})(U) = \Gamma(e_1')(U)$ has dim $\le 1$, giving a common left kernel $\chi_1$ and the $1 + 3$ split $V_0 = \mathbb F_p e_2' \oplus W_3^{(1)}$.

- **Lemma N12a (Vanishing-$Q_s$ Lemma; all primes $p \ge 2$, all $k \ge 1$).** For $T(z) = \sum_{i, j, l} c_{i j l} [[z_i, z_j], z_l]$ in $(R13.1)$, put $\Phi(a, b, c) = \sum_{i, j, l} c_{i j l} (a_i b_j - b_i a_j) c_l = \sum_{i, j, l} d_{i j l} a_i b_j c_l$ ($d_{i j l} := c_{i j l} - c_{j i l}$), and write $\Phi(a, b, a) = \sum_s b_s Q_s(a)$. If every $Q_s(a)$ vanishes identically as a function on $\mathbb F_p^{k - 1}$, then $T(z) \equiv 0$ identically on $V_1^{k - 1}$, and $(R13.1)$ holds with $\Pr(f = 0) \ge p^{-2}$.
  *Proof.* By hypothesis $\Phi(a, b, a) = 0$ for all $a, b \in \mathbb F_p^{k - 1}$. Evaluating at $(a, b) = (e_i, e_j)$ gives $d_{i j i} = 0$ (and $d_{i i l} = 0$, $d_{i j j} = -d_{j i j} = 0$ by first-pair antisymmetry), so every repeated-index coefficient $d_{i j l}$ vanishes. Evaluating $\Phi(e_i + e_l, e_j, e_i + e_l) = d_{i j l} + d_{l j i} = 0$ for distinct $i, j, l$ (valid in every characteristic $p \ge 2$, with no division by $2$ or $3$) gives $d_{i j l} = -d_{l j i} = d_{j l i} = d_{l i j}$. Grouping $T(z) = \sum_{i < j, l} d_{i j l} [[z_i, z_j], z_l]$ over unordered triples $\{i, j, l\}$ yields $\sum_{i < j < l} d_{i j l} ([[z_i, z_j], z_l] + [[z_j, z_l], z_i] + [[z_l, z_i], z_j]) = 0$ by Jacobi. With $T(z) \equiv 0$, $(R13.1)$ is a homogeneous linear equation in $\bar{x}$ into $D = \mathbb F_p^2$ for each fixed $z$, giving $\Pr_{\bar{x}}(f = 0 | z) \ge p^{-2}$. $\square$

- **Step 2 (Kronecker classification and arbitrary-$K$ closure, all odd $p \ge 3$):** Dually $\Gamma(V_1) = P^\perp \le M_{2 \times 3}(\mathbb F_p)$ for a $2$-dim pencil $P$ with no common left kernel ($\min d(\chi) \ge 2$) and not of the form $\mathbb F_p^2 \otimes w^T$ ($w_{\mathrm{eff}} = 3$). By Kronecker's classification of $2 \times 3$ pencils over $\mathbb F_p$, there are exactly $5$ orbits (items 1-5 below). Every application of Step 1 below has $\beta(V_1, K) = 0$ literally satisfied; whenever the $K$-coefficients $Q_s$ (or $P_s$, whose restriction to $\mathbb F_p^{k-1}$ is $Q_s$) all vanish, Lemma N12a directly closes $(R13.1)$ with $\Pr \ge p^{-2}$.

  1. **Orbit L2 ($\Gamma(V_1) = \operatorname{span}(E_{00} - E_{11}, E_{01} - E_{12}, E_{02}, E_{10})$):** Jacobi on $(e_i, e_j, u)$ ($u \in K$) forces $\beta(V_1, K) = 0$ identically; Step 1 applies.
  2. **Orbit diag ($\Gamma(V_1) = \operatorname{span}(E_{01}, E_{10}, E_{02}, E_{12})$):** Jacobi forces $\beta(e_2, K) = \beta(e_3, K) = 0$, $\beta(e_0, u) = \ell_0(u) w_1$, $\beta(e_1, u) = \ell_1(u) w_0$, $\beta(e_0, e_2) = a w_1$, $\beta(e_1, e_3) = b w_0$. If $\ell_0 \ne 0$, pick $u_0 \in K$ with $\ell_0(u_0) = 1$ and put $T_0 = \operatorname{span}(e_0, e_2 - a u_0)$ ($\beta(T_0, T_0) = 0$), $S_0 = K_{(1, 0)} = \operatorname{span}(e_1, e_3) \oplus K$ ($(1, 0)([[S_0, S_0], S_0]) = 0$), which gives $p^{-5}$. If $\ell_1 \ne 0$, symmetrically $T_0 = \operatorname{span}(e_1, e_3 - b u_1)$, $S_0 = K_{(0, 1)}$. If $\ell_0 = \ell_1 = 0$, $\beta(V_1, K) = 0$, and Step 1 applies.
  3. **Orbit L1M1 ($\Gamma(V_1) = \operatorname{span}(E_{00} - E_{12}, E_{02}, E_{10}, E_{11})$):** Jacobi forces $\beta(e_0, K) = \beta(e_1, K) = \beta(e_2, K) = 0$ and $\beta(e_3, u) = \ell(u) w_1$. If $\ell = 0$, $\beta(V_1, K) = 0$, and Step 1 applies. Otherwise pick $u_0 \in K$ with $\ell(u_0) = 1$ ($K = \mathbb F_p u_0 \oplus K_0$, $\beta(V_1, K_0) = 0$). Write $z_i = x_i e_0 + y_i e_1 + r_i e_2 + t_i e_3 + v_i u_0 + k_i$. Only $\Gamma(e_3) = E_{11}$ reads $w_1$ (into coordinate $2$ only), so $F_1$ is independent of $v$, while $F_2 = A_2 + \sum_s Q_s(t) v_s$ ($Q_s$ homogeneous quadratic). If all $Q_s(t) \equiv 0$, Lemma N12a gives $T \equiv 0$ and $\Pr \ge p^{-2}$. If some $Q_{s_0}(t^*) \ne 0$, at $(\bar{x}, x, y, r, t) = (0, 0, 0, 0, t^*)$ all $z_i \in \mathbb F_p e_3$ so $F_1 = 0$, making $P = Q_{s_0}(t)(1 - F_1^{p - 1})$ nonzero of degree $\le 2 + 3(p - 1) \le 4(p - 1)$ (since $p \ge 3$). Warning gives $\Pr(F_1 = 0 \text{ and } Q_{s_0}(t) \ne 0) \ge p^{-4}$, and solving $F_2 = 0$ in $v_{s_0}$ gives $p^{-1}$, total $\ge p^{-5}$.
  4. **Orbit jordan ($\Gamma(V_1) = \operatorname{span}(E_{00} - E_{11}, E_{10}, E_{02}, E_{12})$):** Jacobi forces $\beta(e_2, K) = \beta(e_3, K) = 0$, $\beta(e_0, u) = (-b_1(u), b_0(u), 0)$, $\beta(e_1, u) = (0, b_1(u), 0)$. Write $z_i = x_i e_0 + y_i e_1 + s_i e_2 + t_i e_3 + u_i$; since $\Gamma(e_2), \Gamma(e_3)$ read only $w_2$, the $u$-part of $(F_1, F_2)$ is $\sum_s (-Q_s(x) b_1(u_s), -R_s(x, y) b_1(u_s) - Q_s(x) b_0(u_s))$, where $R_s(x, y) = Q_s(x + y) - Q_s(x) - Q_s(y) = \nabla Q_s(x) \cdot y$. If all $Q_s \equiv 0$, Lemma N12a gives $T \equiv 0$ and $\Pr \ge p^{-2}$. Assume some $Q_{s_0} \ne 0$.
     - If $\dim \operatorname{span}(b_0, b_1) = 0$: $\beta(V_1, K) = 0$, and Step 1 applies.
     - If $\dim \operatorname{span}(b_0, b_1) = 2$: $(b_1, b_0) : K \to \mathbb F_p^2$ is surjective; Warning gives $\Pr_x(Q_{s_0}(x) \ne 0) \ge p^{-2}$, and the lower-triangular $u_{s_0}$-matrix has det $Q_{s_0}(x)^2 \ne 0$, giving $\Pr \ge p^{-2} p^{-2} = p^{-4} > p^{-5}$.
     - If $\dim \operatorname{span}(b_0, b_1) = 1$ with $b_1 = 0$: $F_1$ is independent of $v$, $F_2$ has $-\sum Q_s(x) v_s$, and at $(0, x^*, 0, 0, 0)$ $F_1 = 0$; the exact $5$-line $P = Q_{s_0}(x) (1 - F_1^{p - 1})$ argument of orbit L1M1 gives $p^{-5}$.
     - If $\dim \operatorname{span}(b_0, b_1) = 1$ with $b_1 \ne 0$: replace $F_2$ by $F_2' = F_2 - (b_0/b_1) F_1$; the $2 \times (k - 1)$ $v$-matrix has rows $(-Q_s(x))$ and $(-R_s(x, y))$. If every $2 \times 2$ minor $\Delta_{s_1, s_2}(x, y) = Q_{s_1}(x) (\nabla Q_{s_2}(x) \cdot y) - Q_{s_2}(x) (\nabla Q_{s_1}(x) \cdot y)$ vanished on $\mathbb F_p^{2(k - 1)}$, then (since $\deg_x = 3$ and every homogeneous cubic over $\mathbb F_p$ vanishes as a function iff it is formally zero, even at $p = 3$) $Q_{s_1} \nabla Q_{s_2} \equiv Q_{s_2} \nabla Q_{s_1}$ formally for all $s_1, s_2$. For odd $p \ge 3$ this forces $Q_s = c_s Q_{s_0}$ ($c_s \in \mathbb F_p$, $c_{s_0} = 1$), contradicting $\sum_s x_s Q_s(x) \equiv (\sum_s c_s x_s) Q_{s_0}(x) \equiv 0$. Hence some minor $\Delta_{s_1, s_2}$ is nonzero of degree $\le 4 \le 2(p - 1)$ ($p \ge 3$); Warning gives $\Pr(\Delta \ne 0) \ge p^{-2}$ and $v$-surjectivity gives $p^{-2}$, total $\ge p^{-4} > p^{-5}$.
  5. **Orbit irred ($\Gamma(V_1) = \operatorname{span}(X_0, X_1, E_{02}, E_{12})$ with $C = X_0^{-1} X_1$ irreducible over $\mathbb F_p$, $\mathbb F_p[C] \cong \mathbb F_{p^2}$):** Jacobi forces $\beta(e_2, K) = \beta(e_3, K) = 0$, $\beta(e_0, u) = (a_1(u), a_2(u), 0)$, $\beta(e_1, u) = C \beta(e_0, u)$. Writing $Z_i = x_i I + y_i C \in \mathbb F_{p^2}$, the $u$-part of $f$ is $\sum_s (a_1(u_s), a_2(u_s)) P_s(Z, Z) \in \mathbb F_{p^2}$ (with $\sum_s Z_s P_s(Z, Z) \equiv 0$). If all $P_s \equiv 0$, restricting to $Z = a \in \mathbb F_p^{k-1}$ gives $Q_s(a) = P_s(a, a) \equiv 0$, so Lemma N12a gives $T \equiv 0$ and $\Pr \ge p^{-2}$. Assume some $P_{s_0} \ne 0$.
     - If $\dim \beta(e_0, K) = 0$: $\beta(V_1, K) = 0$, and Step 1 applies.
     - If $\dim \beta(e_0, K) = 2$: Schwartz-Zippel over $\mathbb F_{p^2}$ ($\Pr(P_{s_0} \ne 0) \ge 1 - 2/p^2$) gives $\ge (1 - 2/p^2) p^{-2} > p^{-5}$ (as in Theorem N8 $h = 2$).
     - If $\dim \beta(e_0, K) = 1$ ($K = \mathbb F_p u_0 \oplus K_0$, $v_0 = \beta(e_0, u_0) \in \mathbb F_{p^2}^*$): the $v$-part is $\sum_s v_s (v_0 P_s(Z, Z))$. Each $2 \times 2$ minor $\Delta_{s_1, s_2}(x, y)$ over $\mathbb F_p$ has degree $\le 4 \le 2(p - 1)$ ($p \ge 3$). If all minors vanished on $\mathbb F_p^{2(k - 1)}$, pick $Z^{(0)}$ with $P_{s_0}(Z^{(0)}) \ne 0$ and put $c_s = P_s(Z^{(0)}) / P_{s_0}(Z^{(0)}) \in \mathbb F_p$. On any $\mathbb F_{p^2}$-line $Z(t) = Z^{(0)} + t U$, each value $c \in \mathbb F_p$ of $P_s(Z(t)) / P_{s_0}(Z(t))$ gives at most $2$ roots unless $P_s(Z(t)) \equiv c P_{s_0}(Z(t))$ identically, and $P_{s_0}(Z(t)) = 0$ has at most $2$ roots; since $p^2 > 2 p + 2$ for every odd $p \ge 3$, $P_s(Z(t)) \equiv c_s P_{s_0}(Z(t))$ for every $U$, hence $P_s \equiv c_s P_{s_0}$ on all of $\mathbb F_{p^2}^{k - 1}$ ($c_{s_0} = 1$), contradicting $\sum_s Z_s P_s \equiv (\sum_s c_s Z_s) P_{s_0} \equiv 0$ (since $1 - 2/p^2 > 1/p^2$). Thus some minor $\Delta_{s_1, s_2}$ is nonzero, giving $\Pr \ge p^{-2} p^{-2} = p^{-4} > p^{-5}$. $\square$

### R13.10. Closure of $h = 4$ at $p = 2$ (arbitrary arity and $K$)

**Theorem N13 (with Theorem N12 this closes $h = 4$ at $(w_{\mathrm{eff}}, m) = (3, 3)$ for every prime $p \ge 2$, every $k \ge 1$ and arbitrary $K$).**
In the setup of §R13.5 ($D \cong C_p^2$, $p | n$, $(w_{\mathrm{eff}}, m) = (3, 3)$, absorbable residual pairs), if $p = 2$ and $h = \dim \Gamma(V_1) = 4$, then $N_w(1) \ge |G|^{k - 1}$ for every $k \ge 1$ and arbitrary $K = \ker(\Gamma)$.

The proof has two reductions valid for every $p$ (Lemmas N13a and N13b), which bound $\dim K$ by a number depending only on the subspace $U = \Gamma(V_1) \le M_{2 \times 3}(\mathbb F_p)$. At $p = 2$ this leaves finitely many algebras, and a finite computation finds a Lemma N3 split with $c = 1$ in each.

**Lemma N13a (inert kernel; all $p \ge 2$, any $h$).**
- *Setup.* Put $K_0 = \{u \in K : \beta(V_1, u) = 0\}$, $V' = V_1 / K_0$ and $\pi : V_1 \to V'$. Since $\beta(V_1, K_0) = 0$ and $\Gamma(K_0) = 0$, the maps $\beta$ and $\Gamma$ descend to $\beta' : \Lambda^2 V' \to \bar{W}$ and $\Gamma' : V' \to \operatorname{Hom}(\bar{W}, D)$.
- *Invariants carry over.* The descended pair satisfies Jacobi, and $\Gamma'(V') = \Gamma(V_1)$ (same $h$, same $d(\chi)$, same $\bigcap_v \ker \Gamma'(v) = 0$). Also $\beta'(V', V')$ spans $\bar{W}$, $\ker \Gamma' = K / K_0$, and $\{u' \in \ker \Gamma' : \beta'(V', u') = 0\} = 0$.
- *Splits lift.* Suppose $V' = T' \oplus S'$ with $[[T', T'], T'] = 0$, and $c$ independent $\chi \in D^*$ kill $[[S', S'], S']$. Take any $T_0 \le V_1$ that $\pi$ maps isomorphically onto $T'$, and put $S_0 = \pi^{-1}(S')$.
  - Then $V_1 = T_0 \oplus S_0$: $T_0 \cap S_0 = 0$ because $\pi(T_0) \cap S' = 0$ and $\pi|_{T_0}$ is injective, and $\dim T_0 + \dim S_0 = \dim T' + \dim S' + \dim K_0 = \dim V_1$.
  - The trilinear map $(a, b, c) \to \Gamma(c)(\beta(a, b))$ vanishes when any argument lies in $K_0$. Hence $[[T_0, T_0], T_0] = [[T', T'], T'] = 0$ and $[[S_0, S_0], S_0] = [[S', S'], S']$.
  - So Lemma N3 applies on $V_1$ with the same $c$.
- *Conclusion.* It suffices to find splits when $K_0 = 0$.

**Lemma N13b (bounded kernel; all $p \ge 2$, $h = 4$).**
Assume $K_0 = 0$. Let $V_0$ be a complement of $K$ with basis $e_0, \dots , e_3$, so $\Gamma|_{V_0} : V_0 \to U$ is an isomorphism. Put

$$M_o = \{b \in \operatorname{Hom}(V_0, \bar{W}) : \Gamma(a)(b(c)) = \Gamma(c)(b(a)) \text{ for all } a, c \in V_0\}, m_o = \dim M_o.$$

$M_o$ is defined without a basis: a change of basis of $V_0$, $D$ or $\bar{W}$ transports it, so $m_o$ depends only on the $\operatorname{GL}(D) \times \operatorname{GL}(\bar{W})$-orbit of $U$.
- (i) $\beta(K, K) = 0$ (§R13.3: Jacobi on $(u_1, u_2, v)$ and $\bigcap_v \ker \Gamma(v) = 0$).
- (ii) The map $\phi : K \to \operatorname{Hom}(V_0, \bar{W})$, $\phi(u)(a) = \beta(a, u)$, is linear with image in $M_o$. Jacobi on $(a, c, u)$ with $\Gamma(u) = 0$ reads $\Gamma(a)(\beta(c, u)) + \Gamma(c)(\beta(u, a)) = 0$. By (i), $\ker \phi = \{u \in K : \beta(V_1, u) = 0\} = K_0 = 0$. Hence $\kappa := \dim K \le m_o$.
- (iii) Conversely, the Jacobi solutions on $V_0 \oplus K$ with $\Gamma(K) = 0$ are exactly the pairs (Jacobi solution $\beta|_{\Lambda^2 V_0}$ on $V_0$ alone, linear $\phi : K \to M_o$), with $\beta(K, K) = 0$ forced.
  - Triples inside $V_0$: Jacobi on $V_0$.
  - Triples $(a, c, u)$: the $M_o$ condition.
  - Triples $(a, u, u')$: $\Gamma(a)(\beta(u, u')) = 0$.
  - Triples $(u, u', u'')$: vanish.
  - So the solution space has dimension $\dim \operatorname{Jac}(V_0) + \kappa m_o$, and $K_0 = 0$ means $\phi$ is injective.

**Finite computation at $p = 2$.** Every case left by Lemmas N13a and N13b is enumerated. This is an exact computation over a finite list, and the proof uses its outcome as a lemma.
- *Part 1: classify $U$.*
  - Of the $651$ four-dimensional subspaces $U \le M_{2 \times 3}(\mathbb F_2)$, $623$ satisfy $\min_{\chi \ne 0} d(\chi) \ge 2$ and $\bigcap_{X \in U} \ker X = 0$.
  - The excluded subspaces are of two kinds. Those with $\min d(\chi) \le 1$ are closed by Theorem N8. Those with a common kernel contradict $w_{\mathrm{eff}} = 3$.
  - The $623$ form exactly $5$ orbits under $\operatorname{GL}_2(\mathbb F_2) \times \operatorname{GL}_3(\mathbb F_2)$, $X \to A X B^{-1}$, with sizes $63, 126, 252, 14, 168$. This matches the five Kronecker orbits of §R13.9 Step 2.
- *Invariance.* The orbit action is a change of basis of $D$ and $\bar{W}$ ($\beta \to B \beta$, $\Gamma(v) \to A \Gamma(v) B^{-1}$). Together with a change of basis of $V_1$, it preserves Jacobi, surjectivity of $\beta$, $K_0$ and the existence of a split. So one representative per orbit, with $\Gamma(e_0), \dots , \Gamma(e_3)$ any basis of it, suffices.
- *Part 2: enumerate every algebra.* For each representative, $m_o$ is computed from the definition of $M_o$, as $12$ minus the rank of its linear conditions on $\operatorname{Hom}(V_0, \bar{W})$. By (iii) it equals $\dim \operatorname{Jac}(V_0 \oplus \mathbb F_2 e_4) - \dim \operatorname{Jac}(V_0)$ with $\Gamma(e_4) = 0$. Then, for each $\kappa \in \{0, \dots , m_o\}$, one proceeds as follows:
  - Enumerate every Jacobi-valid $\beta$ on $\mathbb F_2^{4 + \kappa}$. The unknowns are $\beta(e_i, e_j)$ for $i < j$, so $\beta$ is alternating. Jacobi is imposed on every basis triple $i < j < l$. That is enough because the Jacobiator $\Gamma(c) \beta(a, b) + \Gamma(a) \beta(b, c) + \Gamma(b) \beta(c, a)$ is alternating trilinear for alternating $\beta$.
  - Keep the solutions with $K_0 = 0$ and with $\beta(V, V)$ spanning $\bar{W}$. Spanning is required because $\beta'(V', V') = \beta(V_1, V_1)$ spans $\bar{W}$ by §R13.3.
  - Search all decompositions $V = T \oplus S$ into subspaces with $[[T, T], T] = 0$ and $\dim \operatorname{span} [[S, S], S] \le 1$. At $r = 2$ the second condition says exactly that some $\chi \ne 0$ kills $[[S, S], S]$, that is $c \ge 1$. The span of the image is computed from basis evaluations by trilinearity.

| orbit | size | $\Gamma(e_0),\dots,\Gamma(e_3)$ | $\dim\operatorname{Jac}(V_0)$ | $m_o$ | algebras for $\kappa=0,1,2$, all with a split |
|---|---|---|---|---|---|
| 0 | 63 | (0,1) (0,2) (1,0) (2,4) | 10 | 2 | 864, 2,832, 5,760 |
| 1 | 126 | (0,1) (0,2) (1,0) (4,0) | 10 | 2 | 844, 2,784, 5,760 |
| 2 | 252 | (0,1) (0,2) (1,4) (4,0) | 10 | 1 | 896, 944 |
| 3 | 14 | (0,1) (1,0) (2,4) (4,6) | 10 | 2 | 884, 2,880, 5,760 |
| 4 | 168 | (0,1) (1,2) (2,4) (4,0) | 10 | 0 | 932 |

Here $(a,b)$ is the matrix whose two rows are the binary digits of $a$ and
$b$ in the coordinates of $\bar W=\mathbb F_2^3$, the unit digit first.

In total there are $31,140$ algebras, and each has a split. The Jacobi dimensions at $\kappa = 1, 2$ are $10 + \kappa m_o$ ($12, 14$; $11$ for orbit 2), as (iii) predicts. The values $m_o = 0$ (orbit 4) and $m_o = 1$ (orbit 2) agree with §R13.9 Step 2, item 1 (orbit L2: $\beta(V_1, K) = 0$) and item 3 (orbit L1M1: a single $\ell$), respectively.

*Proof of Theorem N13.*
1. By Theorem N8, assume $d(\chi) \ge 2$ for every $\chi \ne 0$.
2. By Lemma N13a, pass to $V' = V_1 / K_0$, so $K_0 = 0$.
3. By Lemma N13b, $\kappa = \dim K/K_0 \le m_o(U)$.
4. By the invariance above, the algebra is one of those enumerated in Part 2, up to the action. The finite computation gives $V' = T' \oplus S'$ with $[[T', T'], T'] = 0$ and a $\chi \ne 0$ killing $[[S', S'], S']$.
5. Lifting it by Lemma N13a and applying Lemma N3 with $r = 2$ and $c = 1$ gives $\Pr \ge 2^{-5}$, the target at $m = 3$.

The proof does not use arity: Lemma N3 holds for every $k$, and the finite computation quantifies over the algebra only. $\square$

**Repeating the computation.** The program `h4p2.cpp`, supplied beside this appendix, carries out Parts 1 and 2. It is one C++17 file that uses only the standard library, reads no input and runs on one thread. In the directory that contains it, with GCC or Clang on a 64-bit machine, run

```
c++ -O2 -std=c++17 -o h4p2 h4p2.cpp
./h4p2 && echo "exit status 0"
```

The source used for this edition has SHA-256
`6fdd39996d7bf78295dc690a8d49e1752f9fc31ecf9ef74314cf0b9cd39ac46f`.
Check the unmodified file with `shasum -a 256 h4p2.cpp` before compiling. A fresh run from those bytes reproduced all 20 lines below and exited successfully. A text extract with different bytes is insufficient to identify the program. The program should print exactly the following lines. The shell then prints "exit status 0", which it does only if the program reports success.

```
four-dimensional 651, admissible 623
orbit 0 size 63
orbit 1 size 126
orbit 2 size 252
orbit 3 size 14
orbit 4 size 168
orbit 0 m_o 2 kappa 0 dim Jac 10 split 864 / 864
orbit 0 m_o 2 kappa 1 dim Jac 12 split 2832 / 2832
orbit 0 m_o 2 kappa 2 dim Jac 14 split 5760 / 5760
orbit 1 m_o 2 kappa 0 dim Jac 10 split 844 / 844
orbit 1 m_o 2 kappa 1 dim Jac 12 split 2784 / 2784
orbit 1 m_o 2 kappa 2 dim Jac 14 split 5760 / 5760
orbit 2 m_o 1 kappa 0 dim Jac 10 split 896 / 896
orbit 2 m_o 1 kappa 1 dim Jac 11 split 944 / 944
orbit 3 m_o 2 kappa 0 dim Jac 10 split 884 / 884
orbit 3 m_o 2 kappa 1 dim Jac 12 split 2880 / 2880
orbit 3 m_o 2 kappa 2 dim Jac 14 split 5760 / 5760
orbit 4 m_o 0 kappa 0 dim Jac 10 split 932 / 932
total split 31140 / 31140
PASS
```

In a line "split $a$ / $b$", $b$ is the number of algebras and $a$ is the number of them in which a split was found. The program compares its results with the values printed above: the numbers of subspaces, the number and sizes of the orbits, and, for each orbit and each $\kappa$, the values of $m_o$ and of the Jacobi dimension, the number of algebras and the number with a split. If any value differs, it prints a line beginning with MISMATCH for each difference, then a line beginning with FAIL, and exits with status 1. Exit status 0 therefore means that every algebra in the list has a split and that the list has the stated size. It does not replace the two reductions above, which are proved by hand.

*Scope.* The computation covers every algebra left after the two reductions, with no sampling. It was carried out twice, by two programs written separately; the counts in the table agree. The programs are not formally verified, and the Lean proof of the main theorem does not use them. Theorem N13 does not depend on Theorem N12.

### R13.11. The case $h = 3$ at $(w_{\mathrm{eff}}, m) = (3, 3)$ (Theorems N14–N16 and Corollary N17)

The last case is $(w_{\mathrm{eff}}, m) = (3, 3)$ with $h = \dim \Gamma(V_1) = 3$ — for **every prime $p \ge 2$, every arity $k \ge 1$, and arbitrary $K = \ker(\Gamma)$**. By Theorem N8, assume $d(\chi) \ge 2$ for every $\chi \in D^* \setminus \{0\}$.

#### R13.11.1. Exact $3 \times 3$ Kronecker classification and $M_o$ (all primes $p \ge 2$)

Choose a $3$-dimensional complement $V_0 = \operatorname{span}(e_0, e_1, e_2)$ of $K = \ker(\Gamma)$ in $V_1$, so $\Gamma|_{V_0} : V_0 \to U \le M_{2 \times 3}(\mathbb F_p)$ is an isomorphism. Form the $3 \times 3$ matrix pencil $L(\lambda, \mu) = \lambda A + \mu B$ whose $i$-th row in $A$ (resp. $B$) is row $0$ (resp. row $1$) of $\Gamma(e_i)$ ($i = 0, 1, 2$). Changing basis of $V_0$, $\bar{W}$, and $D$ acts on $L(\lambda, \mu)$ by $(P, Q) \in \operatorname{GL}_3(\mathbb F_p) \times \operatorname{GL}_3(\mathbb F_p)$ ($L \to P L Q$) and $\operatorname{GL}_2(\mathbb F_p)$ on $(\lambda, \mu)$. Admissibility translates directly to:
- $h = 3$ $\Leftrightarrow$ no nonzero left vector kills both $A$ and $B$ (no $L_0^T$ Kronecker block);
- $w_{\mathrm{eff}} = 3$ $\Leftrightarrow$ $\ker A \cap \ker B = 0$ (no $L_0$ Kronecker block);
- $\min_{\chi \ne 0} d(\chi) \ge 2$ $\Leftrightarrow$ $\operatorname{rank}(\lambda A + \mu B) \ge 2$ for every $(\lambda, \mu) \in \mathbb F_p^2 \setminus \{(0, 0)\}$.

By Kronecker's canonical form for $3 \times 3$ matrix pencils over $\mathbb F_p$ (a classical result):
- **Singular pencil ($\det(\lambda A + \mu B) \equiv 0$ identically as a polynomial):** Without $L_0$ or $L_0^T$ blocks, a singular $3 \times 3$ pencil must contain at least one $L_\varepsilon$ ($\varepsilon \ge 1$, size $\varepsilon \times (\varepsilon + 1)$) and one $L_\eta^T$ ($\eta \ge 1$, size $(\eta + 1) \times \eta$), forcing $\varepsilon = \eta = 1$ and the unique form $L_1 \oplus L_1^T$:
  - **Family 1 (L1+L1T):** $L = \begin{pmatrix}\lambda & \mu & 0 \\ 0 & 0 & \lambda \\ 0 & 0 & \mu\end{pmatrix}$, i.e., $\Gamma(e_0) = E_{00} + E_{11}$, $\Gamma(e_1) = E_{02}$, $\Gamma(e_2) = E_{12}$.
- **Regular pencil ($\det(\lambda A + \mu B) \ne 0$ as a homogeneous cubic):**
  - *If $\det(\lambda A + \mu B)$ vanishes at all $p + 1$ points of $P^1(\mathbb F_p)$:* Since $\deg = 3$, this forces $p = 2$ and $\det = \lambda \mu (\lambda + \mu)$. At each of the three roots, $\operatorname{rank} = 2$ gives $1$-dim right kernels $w_0 \in \ker B$, $w_1 \in \ker A$, $w_2 \in \ker(A + B)$. If $w_0, w_1, w_2$ were dependent, $w_2 = w_0 + w_1$ (since $\ker A \cap \ker B = 0$) would force $A w_0 = B w_1$, whence $(\lambda A + \mu B)(\mu w_0 + \lambda w_1) = 0$ identically in characteristic $2$, contradicting regularity. Hence $(w_0, w_1, w_2)$ is a basis of $\bar{W}$, and since $\det \ne 0$ the three column vectors $(A w_0, B w_1, A w_2)$ form a basis, yielding $L = \operatorname{diag}(\lambda, \mu, \lambda + \mu)$ (**Family 2 3roots** at $p = 2$).
  - *Otherwise:* Some $(\lambda_0, \mu_0) \in \mathbb F_p^2 \setminus \{(0, 0)\}$ has $\det(\lambda_0 A + \mu_0 B) \ne 0$. Changing bases of $D$ and $V_0$ reduces the pencil to $L(\lambda, \mu) = \lambda I_3 + \mu C$ ($C \in M_3(\mathbb F_p)$). The condition $\operatorname{rank}(\lambda I_3 + \mu C) \ge 2$ says $\dim \ker(C - c I_3) \le 1$ for every $c \in \mathbb F_p$, so $C$ is cyclic (one rational canonical block) and determined up to similarity by $\chi_C$. Classifying the projective factorization of $\det(\lambda I_3 + \mu C)$ under $\operatorname{PGL}_2(\mathbb F_p)$ gives five regular families:
    - **Family 2 (3roots, three distinct $\mathbb F_p$-roots):** $\operatorname{PGL}_2(\mathbb F_p)$ sends the roots to $\{0, \infty, 1\}$, giving $L = \operatorname{diag}(\lambda, \mu, \lambda - \mu)$: $\Gamma(e_0) = E_{00}$, $\Gamma(e_1) = E_{11}$, $\Gamma(e_2) = E_{02} - E_{12}$.
    - **Family 3 (2+1, one double + one simple $\mathbb F_p$-root):** $L = \begin{pmatrix}\lambda & \mu & 0 \\ 0 & \lambda & 0 \\ 0 & 0 & \mu\end{pmatrix}$: $\Gamma(e_0) = E_{00} + E_{11}$, $\Gamma(e_1) = E_{01}$, $\Gamma(e_2) = E_{12}$.
    - **Family 4 (J3, one triple $\mathbb F_p$-root):** $L = \begin{pmatrix}\lambda & \mu & 0 \\ 0 & \lambda & \mu \\ 0 & 0 & \lambda\end{pmatrix}$: $\Gamma(e_0) = E_{00} + E_{11}$, $\Gamma(e_1) = E_{01} + E_{12}$, $\Gamma(e_2) = E_{02}$.
    - **Family 5 (1+irred2, one $\mathbb F_p$-root + irreducible quadratic):** $L = \operatorname{diag}(\lambda, \lambda I_2 + \mu C)$ with companion $C = \begin{pmatrix}0 & 1 \\ -c_0 & -c_1\end{pmatrix}$ (every irreducible $2 \times 2$ matrix over $\mathbb F_p$ is similar to its companion, so no generality is lost): $\Gamma(e_0) = E_{00}$, $\Gamma(e_1) = [0 | I_2]$, $\Gamma(e_2) = [0 | C]$.
    - **Family 6 (irred3, irreducible cubic $\chi_C$):** Here $\Gamma(z)(w) = (z^T w, (C^T z)^T w)$. Identifying $V_0 \cong \mathbb F_{p^3}$ so $C^T$ acts as multiplication by a root $\theta \in \mathbb F_{p^3} \setminus \mathbb F_p$ of $\chi_C$, and identifying $\bar{W} \cong \mathbb F_{p^3}$ via the nondegenerate trace pairing $z^T w = \operatorname{Tr}_{\mathbb F_{p^3}/\mathbb F_p}(z w)$ (valid for every prime $p \ge 2$ since $\mathbb F_{p^3}/\mathbb F_p$ is separable), gives $\Gamma(z)(w) = (\operatorname{Tr}(z w), \operatorname{Tr}(\theta z w))$ (equivalently $\Lambda(z w)$ where $\Lambda(v) = (\operatorname{Tr}(\alpha_1 v), \operatorname{Tr}(\alpha_2 v))$ for $\mathbb F_p$-independent $\alpha_1 = 1, \alpha_2 = \theta$).

Recall from Lemma N13b (valid verbatim for $h = 3$) that $\beta(K, K) = 0$ and for each $u \in K$, the linear map $b(u) : V_0 \to \bar{W}$, $b(u)(a) := \beta(a, u)$, lies in $M_o := \{b \in \operatorname{Hom}(V_0, \bar{W}) : \Gamma(a)(b(c)) = \Gamma(c)(b(a)) \text{ for all } a, c \in V_0\}$. Writing $b_i = b(e_i) = (x_i, y_i, z_i)$ in $\bar{W} = \mathbb F_p^3$, direct solution of the $3$ pairwise equations $\Gamma(e_i) b_j = \Gamma(e_j) b_i$ gives $\dim M_o = 3$ in every family for all primes $p \ge 2$:
1. **L1+L1T:** $b_0 = (a, b, c)$, $b_1 = (c, 0, 0)$, $b_2 = (0, c, 0)$ ($a, b, c \in K^*$).
2. **3roots:** $b_0 = (a_0, 0, 0)$, $b_1 = (0, a_1, 0)$, $b_2 = (0, 0, a_2)$ ($a_0, a_1, a_2 \in K^*$).
3. **2+1:** $b_0 = (a, b, 0)$, $b_1 = (b, 0, 0)$, $b_2 = (0, 0, c)$ ($a, b, c \in K^*$).
4. **J3:** $b_0 = (a, b, c)$, $b_1 = (b, c, 0)$, $b_2 = (c, 0, 0)$ ($a, b, c \in K^*$).
5. **1+irred2:** $b_0 = (a, 0, 0)$, $b_1 = (0, v)$, $b_2 = (0, C v)$ ($a \in K^*$, $v : K \to \mathbb F_p^2$; since $C$ is irreducible, $C_{10} \ne 0$, so $(x_1, 0)^T = v_0$ and $(x_2, 0)^T = C v_0$ force $x_1 = 0, v_0 = 0, x_2 = 0$, and $v_2 = C v_1$).
6. **irred3:** $b(z) = \gamma(u) \cdot z$ ($\gamma : K \to \mathbb F_{p^3}$). *Proof:* Any $\mathbb F_p$-linear $b : \mathbb F_{p^3} \to \mathbb F_{p^3}$ has the unique linearized form $b(z) = \gamma_0 z + \gamma_1 z^p + \gamma_2 z^{p^2}$ ($\gamma_j \in \mathbb F_{p^3}$). The $M_o$ condition $\operatorname{Tr}(\alpha_r (a b(c) - c b(a))) = 0$ ($r = 1, 2$) kills $\gamma_0$ identically. For fixed $a, c$, put $x = \gamma_1(a c^p - c a^p)$ and $y = \gamma_2(a c^{p^2} - c a^{p^2})$. Replacing $(a, c)$ by $(\lambda a, \lambda c)$ ($\lambda \in \mathbb F_{p^3}$) and using $\operatorname{Tr}(u) = \operatorname{Tr}(u^p)$ and $\lambda^{p^3} = \lambda$ yields $\operatorname{Tr}((\alpha_r x + (\alpha_r y)^p) \lambda^{p + 1}) = 0$ for all $\lambda \in \mathbb F_{p^3}$. Expanding the trace gives three distinct exponents $p + 1 < p^2 + 1 < p^2 + p < p^3 - 1$ (for every $p \ge 2$, since at $p = 2$ these are $3 < 5 < 6 < 7$), so vanishing on all of $\mathbb F_{p^3}$ forces $\alpha_r x + \alpha_r^p y^p = 0$ for $r = 1, 2$. With $\alpha_1 = 1, \alpha_2 = \theta$, $r = 1$ gives $y^p = -x$ and $r = 2$ gives $(\theta - \theta^p) x = 0$, forcing $x = y = 0$ since $\theta \notin \mathbb F_p$. Taking $(a, c) = (1, \theta)$ gives $\theta^p - \theta \ne 0$ and $\theta^{p^2} - \theta \ne 0$, hence $\gamma_1 = \gamma_2 = 0$. $\square$

#### R13.11.2. Theorem N15 (all $p \ge 2$, arbitrary $k \ge 1$, arbitrary $K$: Families 1–5 + Family 6 with $\beta(V_1, K) \ne 0$)

**Theorem N15 (all primes $p \ge 2$, arbitrary $k \ge 1$, arbitrary $K$).**
In the setup of §R13.5 ($D \cong C_p^2$, $p | n$, $(w_{\mathrm{eff}}, m) = (3, 3)$, absorbable residual pairs, $h = 3$, $\min_{\chi \ne 0} d(\chi) \ge 2$), the bound $N_w(1) \ge |G|^{k - 1}$ holds for every prime $p \ge 2$, every $k \ge 1$, and arbitrary $K = \ker(\Gamma)$ whenever either:
1. the pencil lies in Families 1–5 (L1+L1T, 3roots, 2+1, J3, 1+irred2), for arbitrary $K$; OR
2. the pencil lies in Family 6 (irred3) AND $\beta(V_1, K) \ne 0$.

*Proof.*
- **Part A: Families 1–5 with $\beta(V_1, K) = 0$ (all $p \ge 2$).** Every pencil in Families 1–5 has a root $(\lambda, \mu) \in P^1(\mathbb F_p)$, i.e., some $\chi = (c_1, c_2) \in D^* \setminus \{0\}$ with $d(\chi) = 2 < 3$. In the matrix representation $M_1, M_2 \in \mathfrak{sl}_3(\mathbb F_p)$ of $\Gamma \circ \beta$ on $V_0$ (Remark N8b), $M = c_1 M_1 + c_2 M_2$ has rank $\le d(\chi) = 2$, hence is singular. Picking nonzero $\lambda \in \ker(M)$ gives $M \lambda = 0$, so for $S_0 = \ker(\lambda^T) \oplus K$ and a $1$-dim complement $T_0 \le V_0$, $\chi([[S_0, S_0], S_0]) = 0$ and $[[T_0, T_0], T_0] = 0$; Lemma N3 ($c = 1$) gives $p^{-5}$.

- **Part B: Families 1–5 with $\beta(V_1, K) \ne 0$ (all $p \ge 2$).** In every subcase below we construct an explicit direct sum $V_1 = T_0 \oplus S_0$ with $[[T_0, T_0], T_0] = 0$ and $\dim [[S_0, S_0], S_0] \le 1$, so Lemma N3 ($c = 1$) yields $\Pr \ge p^{-5}$ for every $k \ge 1$. Recall $\beta(K, K) = 0$ and $\Gamma(K) = 0$, and write $\beta(e_i, e_j) = (\beta(e_i, e_j)_0, \beta(e_i, e_j)_1, \beta(e_i, e_j)_2)$ in $\bar{W} = \mathbb F_p^3$.
  1. **Family 1 (L1+L1T):** $b_0 = (a, b, c)$, $b_1 = (c, 0, 0)$, $b_2 = (0, c, 0)$.
     - *If $c \ne 0$:* Pick $u_c \in K$ with $c(u_c) = 1$. Put $T_0 = \mathbb F_p e_2 \oplus K$ ($\beta(T_0, T_0) = \beta(e_2, K) \le \mathbb F_p w_1 \le \ker \Gamma(e_2)$, so $[[T_0, T_0], T_0] = 0$) and $S_0 = \operatorname{span}(e_0, e_1 - \beta(e_0, e_1)_2 u_c)$ ($\beta(S_0, S_0)_2 = 0$, so $\Gamma(e_1) = E_{02}$ kills $\beta(S_0, S_0)$ and $[[S_0, S_0], S_0] = \Gamma(e_0)(\beta(S_0, S_0))$ has dim $\le 1$).
     - *If $c = 0$ and $(a, b) \ne (0, 0)$:* Pick $u_0 \in K$ with $v_0 := (a(u_0), b(u_0)) \ne (0, 0)$. For any $g \in \operatorname{GL}_2(\mathbb F_p)$, acting on $D$ by $g$, on $\bar{W}$ by $\operatorname{diag}(g, 1)$, and on $(e_1, e_2)$ by $g^{-1}$ preserves $\Gamma(e_0) = E_{00} + E_{11}$, $\Gamma(e_1) = E_{02}$, $\Gamma(e_2) = E_{12}$ and $b_1 = b_2 = 0$ while sending $v_0 \to g v_0$; choose $g$ so $\beta(e_0, u_0) = w_0$. Put $T_0 = \mathbb F_p e_1 \oplus K$ ($\beta(T_0, T_0) = 0$) and $S_0 = \operatorname{span}(e_0, e_2 - \beta(e_0, e_2)_0 u_0)$ ($\beta(S_0, S_0)_0 = 0$, so $\Gamma(e_0), \Gamma(e_2)$ both map $\beta(S_0, S_0)$ into $\mathbb F_p d_2$, killed by $\chi = (1, 0)$).
  2. **Family 2 (3roots):** $b_0 = (a_0, 0, 0)$, $b_1 = (0, a_1, 0)$, $b_2 = (0, 0, a_2)$. The stabilizer in $\operatorname{PGL}_2(\mathbb F_p)$ of the three lines $\mathbb F_p d_1, \mathbb F_p d_2, \mathbb F_p(d_1 - d_2)$ acts on them as $S_3$; after the matching changes of basis in $V_0$ and $\bar{W}$ the normal form is preserved and the three functionals $a_0, a_1, a_2$ on $K$ are permuted arbitrarily up to nonzero scalar multiples. Only the zero pattern of $(a_0, a_1, a_2)$ is therefore freely permuted, and that is all the two subcases use (each rescales $u_0, u_2$ afterwards).
     - *If at least two of $a_0, a_1, a_2$ are nonzero:* By $S_3$ symmetry assume $a_0(u_0) = 1$ and $a_2(u_2) = 1$ ($u_0, u_2 \in K$, not necessarily distinct). Put $T_0 = \operatorname{span}(e_0 + \beta(e_0, e_2)_2 u_2, e_2 - \beta(e_0, e_2)_0 u_0)$ and $S_0 = \mathbb F_p e_1 \oplus K$. Since $\beta(u_2, u_0) = 0$, $\beta(e_0 + \beta(e_0, e_2)_2 u_2, e_2 - \beta(e_0, e_2)_0 u_0) = \beta(e_0, e_2) - \beta(e_0, e_2)_0 w_0 - \beta(e_0, e_2)_2 w_2 \in \mathbb F_p w_1 \le \ker \Gamma(e_0) \cap \ker \Gamma(e_2)$, giving $[[T_0, T_0], T_0] = 0$; meanwhile $\Gamma(S_0) \le \mathbb F_p E_{11}$ is killed by $\chi = (1, 0)$.
     - *If exactly one is nonzero:* By $S_3$ symmetry assume $a_0(u_0) = 1$ and $a_1 = a_2 = 0$. Put $T_0 = \mathbb F_p e_2 \oplus K$ ($\beta(T_0, T_0) = 0$) and $S_0 = \operatorname{span}(e_0, e_1 - \beta(e_0, e_1)_0 u_0)$ ($\beta(S_0, S_0)_0 = 0$, so $\Gamma(e_0)$ kills it and $\Gamma(e_1)$ lands in $\mathbb F_p d_2$, killed by $\chi = (1, 0)$).
  3. **Family 3 ($2+1$):** $b_0 = (a, b, 0)$, $b_1 = (b, 0, 0)$, $b_2 = (0, 0, c)$.
     - *If $b \ne 0$:* Pick $u_b \in K$ with $b(u_b) = 1$, set $\mu = -\beta(e_0, e_1)_1$, $\lambda = \beta(e_0, e_1)_0 + \mu a(u_b)$, $T_0 = \operatorname{span}(e_0 + \lambda u_b, e_1 + \mu u_b)$, and $S_0 = \mathbb F_p e_2 \oplus K$. Then $\beta(T_0, T_0) \le \mathbb F_p w_2 \le \ker \Gamma(e_0) \cap \ker \Gamma(e_1)$ gives $[[T_0, T_0], T_0] = 0$, and $\Gamma(S_0) \le \mathbb F_p E_{12}$ is killed by $\chi = (1, 0)$.
     - *If $b = 0, c \ne 0$:* Pick $u_c \in K$ with $c(u_c) = 1$. Put $T_0 = \mathbb F_p e_1 \oplus K$ ($\beta(T_0, T_0) = 0$) and $S_0 = \operatorname{span}(e_0 + \beta(e_0, e_2)_2 u_c, e_2)$ ($\beta(S_0, S_0)_2 = 0$, killed by $\Gamma(e_2) = E_{12}$, so $\dim [[S_0, S_0], S_0] \le 1$).
     - *If $b = c = 0, a \ne 0$:* Pick $u_a \in K$ with $a(u_a) = 1$. Put $T_0 = \mathbb F_p e_1 \oplus K$ ($\beta(T_0, T_0) = 0$) and $S_0 = \operatorname{span}(e_0, e_2 - \beta(e_0, e_2)_0 u_a)$ ($\beta(S_0, S_0)_0 = 0$, so $\Gamma(e_0), \Gamma(e_2)$ both land in $\mathbb F_p d_2$, killed by $\chi = (1, 0)$).
  4. **Family 4 ($J3$):** $b_0 = (a, b, c)$, $b_1 = (b, c, 0)$, $b_2 = (c, 0, 0)$.
     - *If $c \ne 0$:* Pick $u_c \in K$ with $c(u_c) = 1$. Put $T_0 = \mathbb F_p e_2 \oplus K$ ($\beta(T_0, T_0) \le \mathbb F_p w_0 \le \ker \Gamma(e_2)$, so $[[T_0, T_0], T_0] = 0$), $\lambda_1 = -\beta(e_0, e_1)_2$, $\lambda_0 = \beta(e_0, e_1)_1 + \lambda_1 b(u_c)$, and $S_0 = \operatorname{span}(e_0 + \lambda_0 u_c, e_1 + \lambda_1 u_c)$ ($\beta(S_0, S_0) \le \mathbb F_p w_0$, killed by $\Gamma(e_1)$ while $\Gamma(e_0)(w_0) = d_1$, killed by $\chi = (0, 1)$).
     - *If $c = 0, b \ne 0$:* Pick $u_b \in K$ with $b(u_b) = 1$. Put $T_0 = \mathbb F_p e_2 \oplus K$ ($\beta(T_0, T_0) = 0$), $\lambda_1 = -\beta(e_0, e_1)_1$, $\lambda_0 = \beta(e_0, e_1)_0 + \lambda_1 a(u_b)$, and $S_0 = \operatorname{span}(e_0 + \lambda_0 u_b, e_1 + \lambda_1 u_b)$ ($\beta(S_0, S_0) \le \mathbb F_p w_2$, killed by $\Gamma(e_0)$ while $\Gamma(e_1)(w_2) = d_2$, killed by $\chi = (1, 0)$).
     - *If $c = b = 0, a \ne 0$:* Pick $u_a \in K$ with $a(u_a) = 1$, a nonzero $(s_1, s_2) \in \mathbb F_p^2$ with $s_1 \beta(e_0, e_1)_1 + s_2 \beta(e_0, e_2)_1 = 0$, and a complementary $(t_1, t_2)$ ($s_1 t_2 - s_2 t_1 \ne 0$). Put $T_0 = \mathbb F_p(t_1 e_1 + t_2 e_2) \oplus K$ ($\beta(T_0, T_0) = 0$) and $S_0 = \operatorname{span}(e_0, s_1 e_1 + s_2 e_2 - (s_1 \beta(e_0, e_1)_0 + s_2 \beta(e_0, e_2)_0) u_a)$. Then $\beta(S_0, S_0) \le \mathbb F_p w_2 \le \ker \Gamma(e_0)$, so $\dim [[S_0, S_0], S_0] \le 1$.
  5. **Family 5 (1+irred2):** $b_0 = (a, 0, 0)$, $b_1 = (0, v)$, $b_2 = (0, C v)$.
     - *If $v \ne 0$:* Pick $u_v \in K$ with $v_0 := v(u_v) \ne 0$. Because $C$ is irreducible over $\mathbb F_p$, $\{v_0, C v_0\}$ is a basis of $\operatorname{span}(w_1, w_2)$, so unique $\alpha_1, \alpha_2 \in \mathbb F_p$ satisfy $\beta(e_1 + \alpha_1 u_v, e_2 + \alpha_2 u_v) \in \mathbb F_p w_0$. Put $T_0 = \operatorname{span}(e_1 + \alpha_1 u_v, e_2 + \alpha_2 u_v)$ ($w_0 \in \ker \Gamma(e_1) \cap \ker \Gamma(e_2)$ gives $[[T_0, T_0], T_0] = 0$) and $S_0 = \mathbb F_p e_0 \oplus K$ ($\Gamma(S_0) \le \mathbb F_p E_{00}$, killed by $\chi = (0, 1)$).
     - *If $v = 0, a \ne 0$:* Pick $u_a \in K$ with $a(u_a) = 1$. Put $T_0 = \mathbb F_p e_1 \oplus K$ ($\beta(T_0, T_0) = 0$) and $S_0 = \operatorname{span}(e_0, e_2 - \beta(e_0, e_2)_0 u_a)$ ($\beta(S_0, S_0)_0 = 0$, killed by $\Gamma(e_0) = E_{00}$, so $\dim [[S_0, S_0], S_0] \le 1$).

- **Part C: Family 6 (irred3) with $\beta(V_1, K) \ne 0$ (all $p \ge 2$).**
  Here $\Gamma(Z)(w) = \Lambda(Z w)$ where $\Lambda(v) = (\operatorname{Tr}(v), \operatorname{Tr}(\theta v)) : \mathbb F_{p^3} \to \mathbb F_p^2$ is surjective with $1$-dimensional kernel $\ker \Lambda = \mathbb F_p \delta$ ($\delta \in \mathbb F_{p^3}^*$), and $\beta(Z, u) = \gamma(u) Z$ for a nonzero $\mathbb F_p$-linear map $\gamma : K \to \mathbb F_{p^3}$. Pick $u_0 \in K$ with $\gamma_0 := \gamma(u_0) \ne 0$, write $K = \mathbb F_p u_0 \oplus K_0$, and decompose $z_i = Z_i + v_i u_0 + k_i$ ($Z_i \in \mathbb F_{p^3}$, $v_i \in \mathbb F_p$, $k_i \in K_0$). Because $\Gamma(K) = 0$ and $\beta(K, K) = 0$, $v = (v_1, \dots , v_{k - 1})$ enters $f(\bar{x}, z)$ in $(R13.1)$ purely linearly, with $v_s$-coefficient $\Lambda(\gamma_0 P_s(Z))$, where
  $P_s(Z) := \sum_{i, l} d_{i s l} Z_i Z_l \in \mathbb F_{p^3}[Z_1, \dots , Z_{k - 1}]$ ($d_{i s l} = c_{i s l} - c_{s i l}$).
  Observe that: (i) restricting $Z = a \in \mathbb F_p^{k - 1}$ gives $P_s(a) = Q_s(a)$ of Lemma N12a; and (ii) $\sum_s Z_s P_s(Z) \equiv 0$ identically in $\mathbb F_{p^3}[Z]$ (since $d_{i s l} = -d_{s i l}$ and $d_{i i l} = 0$, valid at $p = 2$ as well).
  - If all $P_s$ vanish as functions on $\mathbb F_{p^3}^{k - 1}$, then all $Q_s(a) = P_s(a) = 0$ on $\mathbb F_p^{k - 1}$, so Lemma N12a directly closes $(R13.1)$ with $\Pr(f = 0) \ge p^{-2}$.
  - Otherwise some $P_{s_0}$ is a nonzero homogeneous quadratic in $\mathbb F_{p^3}[Z]$. Not all $P_s$ can lie in $\mathbb F_p P_{s_0}$, else $P_s = c_s P_{s_0}$ ($c_{s_0} = 1$) would give $0 \equiv \sum_s Z_s P_s = (\sum_s c_s Z_s) P_{s_0}$ in the domain $\mathbb F_{p^3}[Z]$, impossible. Hence there exists $s_2 \ne s_0$ such that $P_{s_2} - c P_{s_0} \ne 0$ for every $c \in \mathbb F_p$.
  - Put $E = \{Z \in \mathbb F_{p^3}^{k - 1} : P_{s_0}(Z) \ne 0 \text{ and } P_{s_2}(Z) - c P_{s_0}(Z) \ne 0 \text{ for all } c \in \mathbb F_p\}$. By Schwartz-Zippel over $\mathbb F_{p^3}$ (each of the $p + 1$ nonzero quadratics vanishes with probability $\le 2 / p^3$), $\Pr(E) \ge 1 - 2(p + 1)/p^3$ ($1/4$ at $p = 2$, $19/27$ at $p = 3$).
  - Since $P_s(\lambda Z) = \lambda^2 P_s(Z)$, $E$ is invariant under scalar multiplication by $\mathbb F_{p^3}^*$, and $r(Z) := P_{s_2}(Z) / P_{s_0}(Z) \in \mathbb F_{p^3} \setminus \mathbb F_p$ is constant on each $\mathbb F_{p^3}^*$-orbit. On any fixed orbit $\{\lambda Z : \lambda \in \mathbb F_{p^3}^*\}$, as $\lambda$ runs uniformly over $\mathbb F_{p^3}^*$, $w(\lambda) := \lambda^2 \gamma_0 P_{s_0}(Z)$ runs uniformly over a coset $C_0$ of $(\mathbb F_{p^3}^*)^2$ in $\mathbb F_{p^3}^*$ ($|C_0| = 7$ at $p = 2$; $|C_0| = (p^3 - 1)/2$ for odd $p \ge 3$). The vectors $\Lambda(w), \Lambda(r w) \in \mathbb F_p^2$ are linearly dependent iff either $w \in \mathbb F_p^* \delta$ or $(r - c) w \in \mathbb F_p^* \delta$ for some $c \in \mathbb F_p$, which occurs for exactly $(p + 1)(p - 1) = p^2 - 1$ elements $w \in \mathbb F_{p^3}^*$ (since $r \notin \mathbb F_p$). Thus at least $|C_0| - (p^2 - 1)$ elements of $C_0$ yield linearly independent $\Lambda(w), \Lambda(r w)$, for which $(v_{s_0}, v_{s_2}) \in \mathbb F_p^2$ has a unique solution to $f = 0$ ($\Pr = p^{-2}$). Averaging over orbits in $E$:
    - at $p = 2$: $\Pr(f = 0) \ge (1/4) \cdot (4/7) \cdot (1/4) = 1/28 > 1/32 = 2^{-5}$;
    - for all odd $p \ge 3$: $\Pr(f = 0) \ge (1 - 2(p + 1)/p^3) \cdot ((p^3 - 2 p^2 + 1)/(p^3 - 1)) \cdot p^{-2} \ge (19/27) \cdot (5/13) \cdot p^{-2} > p^{-5}$ (since both factors are strictly increasing in $p \ge 3$ and $(95/351) > 1/27 = 3^{-3}$). $\square$

#### R13.11.3. Lemma N14a (reduction to purely cubic $T(z)$ when $d(\chi) = 3$ for all $\chi \ne 0$, all $p \ge 2$)

**Lemma N14a (all primes $p \ge 2$, arbitrary $k \ge 1$, arbitrary $K$).**
In $(R13.1)$ with $D \cong C_p^2$, $w_{\mathrm{eff}} = m = 3$, $h = 3$, suppose $d(\chi) = 3$ for every $\chi \in D^* \setminus \{0\}$ (so $\chi \circ \Gamma|_{V_0} : V_0 \to \bar{W}^*$ is bijective for every $\chi \ne 0$). Write $f(\bar{x}, z) = \alpha(\bar{x}) + \Gamma(L(z))(\iota(\bar{x})) + T(z)$ with $L(z) = \sum_{i = 1}^{k - 1} b_i z_i$. If either $\alpha \ne 0$ or ($b \ne 0$ and $\iota \ne 0$), then $\Pr_{\bar{x}, z}(f(\bar{x}, z) = 0) \ge p^{-5}$ directly. Consequently, $(R13.1)$ reduces to the purely cubic system $T(z) = 0$.

*Proof.* Put $M(z)(\bar{x}) := \alpha(\bar{x}) + \Gamma(L(z))(\iota(\bar{x}))$ and $v = \pi_{V_0}(L(z)) \in V_0$.
- *Case 0 ($b = 0$ or $\iota = 0$):* Then $f = \alpha(\bar{x}) + T(z)$. If $\operatorname{rank}(\alpha) = 2$, $\Pr_{\bar{x}} = p^{-2} > p^{-5}$. If $\operatorname{rank}(\alpha) = 1$, pick $\chi \ne 0$ killing $\operatorname{im}(\alpha)$; Warning on the single cubic $\chi(T(z))$ gives $\Pr_z \ge p^{-3}$, and solving $\alpha(\bar{x}) = -T(z)$ gives $p^{-1}$, total $p^{-4} > p^{-5}$.
- *Case 1 ($b \ne 0$ and $\dim \operatorname{im}(\iota) = 3$):* Since $b \ne 0$, $v$ is uniform in $V_0 \cong \mathbb F_p^3$. For each of the $p + 1$ lines $[\chi] \in P(D^*)$, $\chi \circ M(z) = 0$ fixes $\chi \circ \Gamma(v) \in \bar{W}^*$ uniquely, so by bijectivity of $\chi \circ \Gamma|_{V_0}$ at most $1$ value of $v$ fails surjectivity along $[\chi]$. Thus $M(z)$ is surjective for at least $p^3 - p - 1$ values of $v$, giving $\Pr(f = 0) \ge (p^3 - p - 1)/p^5 \ge 5/p^5 > p^{-5}$ for all $p \ge 2$ ($p^3 - p - 1$ is increasing and equals $5$ at $p = 2$).
- *Case 2 ($b \ne 0$ and $\dim \operatorname{im}(\iota) = 2$):* Put $U_2 = \operatorname{im}(\iota) \le \bar{W}$. For each $[\chi] \in P(D^*)$, $v \to (\chi \circ \Gamma(v))|_{U_2} : V_0 \to U_2^*$ is surjective with $1$-dim kernel, so at most $p$ values of $v$ satisfy $\chi \circ M(z) = 0$. Hence $M(z)$ is surjective for at least $p^3 - p(p + 1)$ values of $v$, giving $\Pr(f = 0) \ge (p^3 - p^2 - p)/p^5 \ge 2/p^5 > p^{-5}$ for all $p \ge 2$.
- *Case 3 ($b \ne 0$ and $\dim \operatorname{im}(\iota) = 1$, say $\operatorname{im}(\iota) = \mathbb F_p w_0$, $w_0 \ne 0$):* Pick $x_0 \in X_1$ with $\iota(x_0) = w_0$, so $X_1 = \mathbb F_p x_0 \oplus \ker(\iota)$.
  - If $\operatorname{rank}(\alpha|_{\ker \iota}) = 2$: $M(z)|_{\ker \iota}$ is surjective for every $z$, giving $p^{-2}$.
  - If $\operatorname{rank}(\alpha|_{\ker \iota}) = 1$: let $\chi_0 \in D^* \setminus \{0\}$ kill $\operatorname{im}(\alpha|_{\ker \iota})$. Since $\chi_0 \circ \Gamma(V_0) = \bar{W}^*$ and $w_0 \ne 0$, $v \to \chi_0(\Gamma(v)(w_0))$ is a nonzero linear functional on $V_0$, so $\chi_0(\alpha(x_0) + \Gamma(v)(w_0)) \ne 0$ for $(p - 1)/p$ of $v$, making $M(z)$ surjective and giving $(p - 1)/p^3 > p^{-5}$.
  - If $\alpha|_{\ker \iota} = 0$: write $a_0 := \alpha(x_0) \in D$ and $f(\bar{x}, z) = t(a_0 + \Gamma(v)(w_0)) + T(z)$ ($t \in \mathbb F_p$). The linear map $\psi : V_0 \to D$, $\psi(v) = \Gamma(v)(w_0)$, is surjective (if $\chi \ne 0$ killed $\operatorname{im}(\psi)$, then $(\chi \circ \Gamma(V_0))(w_0) = 0$, contradicting $\chi \circ \Gamma(V_0) = \bar{W}^*$ and $w_0 \ne 0$). Hence $\psi(v)$ is uniform in $D$, partitioning $V_1^{k - 1}$ into $p^2$ affine subspaces $A_{d_0} := \{z : \Gamma(L(z))(w_0) = d_0\}$ ($d_0 \in D$), each of density $p^{-2}$. Pick $j$ with $b_j \ne 0$. For each of the $p^2 - 1$ values $d_0 \ne -a_0$, put $d' = a_0 + d_0 \ne 0$, choose $\chi_{d'} \in D^* \setminus \{0\}$ with $\chi_{d'}(d') = 0$, and choose $v_0 \in V_0$ with $\psi(v_0) = d_0$. The $1$-coordinate vector $z^{(0)}$ with $z^{(0)}_j = b_j^{-1} v_0$ and $z^{(0)}_i = 0$ ($i \ne j$) lies in $A_{d_0}$ and satisfies $T(z^{(0)}) = 0$. Warning on the single cubic $z \to \chi_{d'}(T(z))$ on $A_{d_0}$ gives $\Pr_{A_{d_0}}(T(z) \in \mathbb F_p d') \ge p^{-3}$, and solving $t d' + T(z) = 0$ in $t \in \mathbb F_p$ gives $p^{-1}$. Summing over all $p^2 - 1$ disjoint subspaces $A_{d_0}$ ($d_0 \ne -a_0$) yields $\Pr(f = 0) \ge (p^2 - 1)/p^6 > p^{-5}$ (as $p^2 - 1 > p$ for every $p \ge 2$). $\square$

#### R13.11.4. Theorem N14 ($p \ge 5$, $h = 3$, $\beta(V_1, K) = 0$, arbitrary arity $k \ge 1$)

**Theorem N14 (all primes $p \ge 5$, arbitrary $k \ge 1$).**
In the setup of §R13.5 ($D \cong C_p^2$, $p | n$, $(w_{\mathrm{eff}}, m) = (3, 3)$, absorbable residual pairs), if $p \ge 5$, $h = 3$, and $\beta(V_1, K) = 0$, then $N_w(1) \ge |G|^{k - 1}$ for every $k \ge 1$.

*Proof.* Represent $\Gamma \circ \beta$ on the $3$-dim complement $V_0 = \mathbb F_p^3$ via the cross product as $\Gamma(c)(\beta(a, b))_r = c^T M_r (a \times b)$ ($r = 1, 2$), where $M_1, M_2 \in \mathfrak{sl}_3(\mathbb F_p)$ ($\operatorname{tr}(M_r) = 0$ $\Leftrightarrow$ Jacobi) and $\Pi := \operatorname{span}(M_1, M_2) \le \mathfrak{sl}_3(\mathbb F_p)$.
- **Step 1 (Split elimination and reduction to purely cubic $T$).** If some nonzero $M = c_1 M_1 + c_2 M_2 \in \Pi \setminus \{0\}$ has an eigenvalue $\mu \in \mathbb F_p$ (with eigenvector $\lambda \ne 0$), then for $S_0 = \ker(\lambda^T) \oplus K$ and $a, b, c \in \ker(\lambda^T)$, $a \times b$ is $\kappa \lambda$ for a scalar $\kappa$, so $c^T M (a \times b) = \kappa \mu (c^T \lambda) = 0$; taking a $1$-dim complement $T_0 \le V_0$ yields a Lemma N3 split with $c = 1$ ($\Pr \ge p^{-5}$). Assume henceforth that **every $M \in \Pi \setminus \{0\}$ has an irreducible cubic characteristic polynomial over $\mathbb F_p$** (is regular elliptic). In particular $\dim \Pi = 2$, every $M \in \Pi \setminus \{0\}$ is invertible, and $d(\chi) = 3$ for every $\chi \ne 0$, so Lemma N14a reduces $(R13.1)$ to the purely cubic system $T_1(Z) = T_2(Z) = 0$ on $Z \in M_{3 \times (k - 1)}(\mathbb F_p)$ (columns $z_1, \dots , z_{k - 1} \in \mathbb F_p^3$, rows $Z_0, Z_1, Z_2 \in \mathbb F_p^{k - 1}$).

- **Step 2 ($\operatorname{GL}_3(\mathbb F_p)$-equivariant matrix $P_0(Z) \in \mathfrak{sl}_3(\mathbb F_p)$ and orbital average).** Because $p \ge 5$ ($3 \nmid p$), replace $d_{ijl} = c_{ijl} - c_{jil}$ by $\tilde{d}_{ijl} := d_{ijl} - (1/3)(d_{ijl} + d_{jli} + d_{lij})$, which preserves $\tilde{d}_{ijl} = -\tilde{d}_{jil}$, leaves $T(Z)$ unchanged by Jacobi, leaves $q(a, b) := \tilde{\Phi}(a, b, a) \equiv \Phi(a, b, a)$ unchanged, and satisfies the cyclic identity $\tilde{\Phi}(a, b, c) + \tilde{\Phi}(b, c, a) + \tilde{\Phi}(c, a, b) \equiv 0$. Define $P_0(Z) \in \mathfrak{sl}_3(\mathbb F_p)$ by $P_0(Z)_{\alpha, \gamma} := \tilde{\Phi}(Z_{\alpha + 1}, Z_{\alpha + 2}, Z_\gamma)$ (indices mod $3$). Then $\operatorname{tr}(P_0(Z)) \equiv 0$, $T_r(Z) = \operatorname{tr}(M_r P_0(Z))$ ($r = 1, 2$), and for every $g \in \operatorname{GL}_3(\mathbb F_p)$, $P_0(g Z) = (\det g) (g^T)^{-1} P_0(Z) g^T$. Since $\det g \ne 0$, $T(g Z) = 0$ iff $\operatorname{tr}((h M_r h^{-1}) P_0(Z)) = 0$ ($h = g^T$). Averaging over $h \in \operatorname{GL}_3(\mathbb F_p)$ gives $\Pr_Z(T(Z) = 0) = E_Z[\rho(P_0(Z))]$, where for $A \in \mathfrak{sl}_3(\mathbb F_p)$ and a fixed nontrivial additive character $\psi : \mathbb F_p \to \mathbb C^*$:
  $\rho(A) = p^{-2} (1 + |O|^{-1} \sum_{M \in \Pi \setminus \{0\}} S(M, A))$,   $S(M, A) := \sum_{X \in O_M} \psi(\operatorname{tr}(X A))$,
  using that every regular elliptic $M \in \Pi \setminus \{0\}$ has centralizer $\mathbb F_p[M]^* \cong \mathbb F_{p^3}^*$ and conjugacy class $O_M$ of identical size $|O| = |\operatorname{GL}_3(\mathbb F_p)| / (p^3 - 1) = p^3 (p - 1)(p^2 - 1)$.

- **Step 3 (Exact evaluation and Parseval bound for $\rho(A)$ on $\mathfrak{sl}_3(\mathbb F_p)$).** Fix regular elliptic $M \in \Pi \setminus \{0\}$.
  1. *$A = 0$:* $S(M, 0) = |O|$, so $\rho(0) = 1$.
  2. *$A$ reducible non-nilpotent:* Since $\operatorname{tr}(A) = 0$, $3 \nmid p$, and $A$ is not nilpotent, $\chi_A$ cannot have a triple root, so $\chi_A$ has a simple root $\mu \in \mathbb F_p$ (if it had a double root $\mu_1 \in \mathbb F_p$, then $\mu = -2 \mu_1 \ne \mu_1$ is a simple root in $\mathbb F_p$). By primary decomposition, $A \sim \operatorname{diag}(\mu, A_2)$ with $\mu \notin \operatorname{spec}(A_2)$. Conjugating any $X = \begin{pmatrix}x_{11} & x_{12} \\ x_{21} & X_{22}\end{pmatrix} \in O_M$ by unipotent $u(v) = \begin{pmatrix}1 & v^T \\ 0 & I_2\end{pmatrix}$ ($v \in \mathbb F_p^2$) shifts $\operatorname{tr}(X A)$ by $v^T (\mu I_2 - A_2) x_{21}$. Since $X$ has no $\mathbb F_p$-eigenvalue, $x_{21} \ne 0$, and since $\mu I_2 - A_2$ is invertible, averaging $\psi(\operatorname{tr}(u(v) X u(v)^{-1} A))$ over $v \in \mathbb F_p^2$ gives $0$ for every $X \in O_M$. Hence $S(M, A) = 0$ and $\rho(A) = p^{-2}$.
  3. *$A \sim N_1 = E_{01}$ (rank-$1$ nilpotent):* $\operatorname{tr}((h M h^{-1}) E_{01}) = \ell^T M v$, where $(v, \ell) = (h^{-1} e_0, h^T e_1)$ is uniform over nonzero pairs with $\ell^T v = 0$. Since $v, M v$ are independent (no $\mathbb F_p$-eigenvalue), $\Pr(\ell^T M v = 0) = (p - 1)/(p^2 - 1) = 1/(p + 1)$, and $\operatorname{diag}(1, c, 1)$-conjugation equalizes all $p - 1$ nonzero values, giving $S(M, N_1) = |O| (1/(p + 1) - p/(p^2 - 1)) = -p^3 (p - 1)$ (and $\rho(N_1) = 0$).
  4. *$A \sim J_3 = E_{01} + E_{12}$ (rank-$2$ nilpotent):* Let $n \le \mathfrak{sl}_3(\mathbb F_p)$ be the $3$-dim strictly upper-triangular subspace. Its trace-orthogonal complement $n^\perp$ is upper-triangular, containing no regular elliptic $X \in O_M$, so $\sum_{A \in n} S(M, A) = 0$. Counting classes in $n$ ($1$ zero, $p(p - 1)^2$ conjugate to $J_3$, and $(p - 1)(2 p + 1)$ conjugate to $N_1$) gives $0 = |O| - (p - 1)(2 p + 1) p^3 (p - 1) + p(p - 1)^2 S(M, J_3)$, hence $S(M, J_3) = +p^3$ and $\rho(J_3) = p^{-2}(1 + 1/(p - 1)) = 1/(p(p - 1)) > p^{-2}$.
  5. *$A$ regular elliptic:* Because $3 \nmid p$, $(X, Y) \to \operatorname{tr}(X Y)$ is nondegenerate on $\mathfrak{sl}_3(\mathbb F_p)$ ($\dim = 8$), so Parseval for $1_{O_A}$ gives $\sum_{O_B} |O_B| |S(A, B)|^2 = p^8 |O|$. For $B$ regular elliptic, $|O_B| = |O|$ and $S(A, B) = S(B, A)$. Subtracting the non-elliptic classes ($|O_0| = 1$, $S = |O|$; reducible non-nilpotent $S = 0$; $|O_{N_1}| = (p^3 - 1)(p + 1)$, $S = -p^3(p - 1)$; $|O_{J_3}| = p(p^3 - 1)(p^2 - 1)$, $S = p^3$) and dividing by $|O|$ gives
     $\sum_{O_B\ \text{regular elliptic}} |S(B, A)|^2 = p^8 - [(p^6 - p^5 - p^4 + p^3) + (p^6 - p^3) + (p^6 + p^5 + p^4)] = p^6 (p^2 - 3)$.
     Now bound the maximum multiplicity $m_{\max}$ of any single conjugacy class $O_B$ in $\Pi \setminus \{0\}$. For $M = s M_1 + t M_2$, $\chi_M(X) = X^3 + Q(s, t) X - D(s, t)$ ($Q(s, t) = -(1/2) \operatorname{tr}(M^2)$ quadratic, $D(s, t) = \det(M)$ irreducible cubic since $D \ne 0$ on $\mathbb F_p^2 \setminus \{0\}$), and $O_M$ is determined by $(Q(s, t), D(s, t)) = (q_0, d_0)$ ($d_0 \ne 0$).
     - *If $Q(s, t) \ne 0$ formally:* For $q_0 = 0$, $Q = 0$ has $\le 2$ lines in $P^1(\mathbb F_p)$ and $c^3 D = d_0$ has $\le 3$ solutions per line ($\le 6$). For $q_0 \ne 0$, $q_0^3 D(s, t)^2 - d_0^2 Q(s, t)^3 = 0$ is a nonzero homogeneous sextic (in the UFD $\mathbb F_p[s, t]$, irreducible cubic $D$ cannot divide $Q^3$), giving $\le 6$ lines in $P^1(\mathbb F_p)$, and on each line $c = (c^3)/(c^2)$ is unique ($\le 6$). Thus $m_{\max} \le 6$. Cauchy-Schwarz gives
       $|O|^{-1} |\sum_{M \in \Pi \setminus \{0\}} S(M, A)| \le \sqrt{6 (p^2 - 1) p^6 (p^2 - 3)} / (p^3 (p - 1)(p^2 - 1)) = \sqrt{6 (p^2 - 3)} / ((p - 1) \sqrt{p^2 - 1}) < \sqrt{6}/(p - 1) \le \sqrt{6}/4 < 4/5 \le 1 - 1/p$ (for all $p \ge 5$).
     - *If $Q(s, t) \equiv 0$ identically:* Then every $M \in \Pi \setminus \{0\}$ has irreducible $X^3 - D(s, t)$, which requires $3 | (p - 1)$ (otherwise $x \to x^3$ is surjective on $\mathbb F_p$), so $p \ge 7$. Each of the $p + 1$ lines in $P^1(\mathbb F_p)$ contributes $\le 3$ solutions to $c^3 D = d_0$, giving $m_{\max} \le 3(p + 1)$. Cauchy-Schwarz gives
       $|O|^{-1} |\sum_{M \in \Pi \setminus \{0\}} S(M, A)| \le \sqrt{3 (p + 1)(p^2 - 1) p^6 (p^2 - 3)} / (p^3 (p - 1)(p^2 - 1)) = \sqrt{3(p^2 - 3)} / (p - 1)^{3/2} < 1 - 1/p$
       for all $p \ge 7$ (squaring: $3 p^2 (p^2 - 3) < (p - 1)^5$, holding at $p = 7$ as $6762 < 7776$ and for $p \ge 8$ as $(p - 1)^5 > p^4 (p - 5) \ge 3 p^4 > 3 p^2 (p^2 - 3)$).
     In both cases, $\rho(A) > p^{-2} (1/p) = p^{-3}$ for every regular elliptic $A$.

  Summarizing Step 3: **every $A \in \mathfrak{sl}_3(\mathbb F_p)$ with $A^2 \ne 0$ satisfies $\rho(A) \ge p^{-3}$** (since $A^2 = 0$ in $\mathfrak{sl}_3(\mathbb F_p)$ forces $\operatorname{rank} A \le 1$, i.e., $A = 0$ or $A \sim N_1$).

- **Step 4 (Finish: $P_0(Z)^2 \ne 0$ vs. Rank-1 Nilpotent Rigidity Lemma).**
  - *Subcase 4a ($P_0(Z)^2$ does not vanish identically as a function on $M_{3 \times (k - 1)}(\mathbb F_p)$):* Each entry of $P_0(Z)^2$ has total degree $\le 6 \le 2(p - 1)$ (since $p \ge 5$), so Warning's support bound on a nonzero entry gives $\Pr_Z(P_0(Z)^2 \ne 0) \ge p^{-2}$. Multiplying by $\rho \ge p^{-3}$ yields $\Pr_Z(T(Z) = 0) = E_Z[\rho(P_0(Z))] \ge p^{-5}$.
  - *Subcase 4b ($P_0(Z)^2 = 0$ for all $Z \in M_{3 \times (k - 1)}(\mathbb F_p)$):* Each entry of $P_0(Z)$ has degree $\le 2$ in each individual scalar variable $Z_{\alpha, i}$, so each entry of $P_0(Z)^2$ has individual degree $\le 4 \le p - 1$ ($p \ge 5$), forcing $P_0(Z)^2 \equiv 0$ **formally** in the UFD $R = \mathbb F_p[Z_0, Z_1, Z_2]$. Hence every $2 \times 2$ minor of $P_0(a, b, c)$ vanishes formally in $\mathbb F_p[a, b, c]$. If $T \equiv 0$, $\Pr = 1$; otherwise by Lemma N12a, $q(a, b) := \tilde{\Phi}(a, b, a) \ne 0$. Evaluating the $(1, 2) \times (0, 1)$ minor of $P_0(a, b, c)$ gives
    $q(a, b) \tilde{\Phi}(c, a, b) \equiv q(b, a) q(a, c)$ in $\mathbb F_p[a, b, c]$.
    Pick $a_0 \in \mathbb F_p^{k - 1}$ so the linear form $L_0(b) := q(a_0, b)$ is nonzero ($\deg_a q = 2 < p$). At $a = a_0$, $L_0(b) \tilde{\Phi}(c, a_0, b) \equiv q(b, a_0) L_0(c)$ in the UFD $\mathbb F_p[b, c]$; since irreducible $L_0(b)$ cannot divide $L_0(c)$, $q(b, a_0) = -L_0(b) \ell_0(b)$ for a linear form $\ell_0$, whence $\tilde{\Phi}(c, a_0, b) = -L_0(c) \ell_0(b)$. Setting $b = a_0$ gives $-L_0(c) = \tilde{\Phi}(c, a_0, a_0) = -L_0(c) \ell_0(a_0)$, forcing $\ell_0(a_0) = 1$ (in particular $\ell_0 \ne 0$). Row $0$ of $P_0(a, b, a_0)$ is therefore $-L_0(b) (\ell_0(a), \ell_0(b), 1)$; vanishing of the $(0, 2) \times (0, 1)$ minor of $P_0(a, b, a_0)$ gives $L_0(b) (\ell_0(a) q(b, a) + \ell_0(b) q(a, b)) \equiv 0$, hence $q(a, b) \ell_0(b) \equiv -q(b, a) \ell_0(a)$. Multiplying $q(a, b) \tilde{\Phi}(c, a, b) \equiv q(b, a) q(a, c)$ by $\ell_0(b)$ and cancelling $q(b, a) \ne 0$ yields $\ell_0(a) \tilde{\Phi}(c, a, b) \equiv -\ell_0(b) q(a, c)$. Since irreducible $\ell_0(b)$ cannot divide $\ell_0(a)$, we get $\tilde{\Phi}(c, a, b) = \omega(c, a) \ell_0(b)$ for an alternating bilinear form $\omega$. Setting $b = a_0$ ($\ell_0(a_0) = 1$) in the cyclic identity $\omega(c, a) \ell_0(b) + \omega(a, b) \ell_0(c) + \omega(b, c) \ell_0(a) \equiv 0$ gives $\omega(c, a) = \ell_1(a) \ell_0(c) - \ell_1(c) \ell_0(a)$ ($\ell_1(x) := \omega(a_0, x)$). Thus every entry of $P_0(Z)$ vanishes whenever $\ell_0(Z_0) = \ell_0(Z_1) = \ell_0(Z_2) = 0$ ($3$ independent linear equations), yielding $\Pr_Z(T(Z) = 0) \ge p^{-3} > p^{-5}$. $\square$

#### R13.11.5. Theorem N16 ($p = 2$, $h = 3$, $\beta(V_1, K) = 0$, arbitrary arity $k \ge 1$) and Corollary N17

Kasami and Tokura describe a classification of Reed–Muller codewords of weight below twice the minimum in the abstract of their 1970 paper (see §C). We use no normal form from that paper. The arguments below establish the weight gap and the exceptional weight for spanning supports directly. For degree zero the only nonzero function is the constant one. A nonconstant affine function has support an affine hyperplane, so in degree one its weight is exactly half the size of the space.

Conventions: Boolean functions are unique multilinear polynomials over $\mathbb F_2$, $\deg$ is the multilinear degree, $\operatorname{wt}$ is the support size, and a *flat* is a nonempty affine subspace.

**Lemma N16a (first weight gap).** Let $0 \le d \le n$, let $g : \mathbb F_2^n \to \mathbb F_2$ be nonzero with $\deg(g) \le d$, and put $\Delta = 2^{n - d}$. Then $\operatorname{wt}(g) \ge \Delta$, and if $\operatorname{wt}(g) < (3/2) \Delta$ then $\operatorname{supp}(g)$ is a flat of codimension $d$ (so $\operatorname{wt}(g) = \Delta$).

*Proof.* Induct on $n$. If $g = 1$, then $\operatorname{wt}(g) = 2^n$, which is $\Delta$ with full support when $d = 0$ and is $\ge 2 \Delta$ when $d \ge 1$. Otherwise $d \ge 1$ and some flat is disjoint from $\operatorname{supp}(g)$; take one of minimum codimension $j$, so $j \ge 1$, and choose affine coordinates $(u, y) \in \mathbb F_2^j \times \mathbb F_2^{n - j}$ in which it is $\{u = 0\}$.
- For $u \ne 0$ the slice $g(u, .)$ is nonzero: otherwise $\{0, u\} \times \mathbb F_2^{n - j}$ is a disjoint flat of codimension $j - 1$ (for $j = 1$ this would say $g = 0$).
- Since $g(0, y) = 0$, every monomial of $g$ contains some $u$-variable, so every slice has degree $\le d - 1$. By induction (or trivially, if $d - 1 > n - j$) each nonzero slice has weight $\ge 2^{n - j - d + 1}$.

Hence $\operatorname{wt}(g) \ge (2^j - 1) 2^{n - j - d + 1} = 2 (1 - 2^{-j}) \Delta$, which is $\ge \Delta$, and $\ge (3/2) \Delta$ if $j \ge 2$. If $j = 1$, then $\operatorname{supp}(g)$ lies in the single half $\{u = 1\}$, where $g$ has $n - 1$ variables, degree $\le d - 1$ and the same $\Delta$; induction gives a flat of codimension $d - 1$ in that half. $\square$

**Lemma N16b (spanning supports of degree $\le 6$).** Let $m \ge 5$ and let $f : \mathbb F_2^m \to \mathbb F_2$ be nonzero with $\deg(f) \le 6$, with $\operatorname{supp}(f)$ not contained in any affine hyperplane. If $\operatorname{wt}(f) < 2^{m - 5}$, then $m \ge 12$ and $\operatorname{wt}(f) = 63 \cdot 2^{m - 11}$.

*Proof.* By Lemma N16a with $d = 5$, $\deg(f) = 6$. Take a flat disjoint from $\operatorname{supp}(f)$ of minimum codimension $s$, with coordinates $(u, y) \in \mathbb F_2^s \times \mathbb F_2^n$, $n = m - s$, in which it is $\{u = 0\}$. As $f \ne 0$ and $\operatorname{supp}(f)$ lies in no hyperplane, $s \ge 2$. As in Lemma N16a, all $2^s - 1$ slices $f_u := f(u, .)$ ($u \ne 0$) are nonzero of degree $\le 5$. So $2^s - 1 \le \operatorname{wt}(f) < 2^{m - 5}$, hence $n \ge 5$. Put $t = 2^{n - 5}$, so that $\operatorname{wt}(f) < 2^s t$.

*(a) Weights of slices.* By Lemma N16a each slice weighs exactly $t$ (a *minimum* slice, a flat of codimension $5$) or at least $(3/2) t$. Two slices of the second kind would give total weight $\ge (2^s - 3) t + 3 t = 2^s t$. So at most one slice is not minimum, and every slice weighs $< 2^s t - (2^s - 2) t = 2 t$.

*(b) Top parts.* Let $A_u \in \Lambda^5((\mathbb F_2^n)^*)$ be the degree-$5$ part of $f_u$. Every monomial of $f$ contains a $u$-variable and has degree $\le 6$, so a monomial with five $y$-variables has exactly one $u$-variable: $u \to A_u$ is linear. For a minimum slice, $f_u$ is a product of five affine forms with independent linear parts $l_1, \dots , l_5$, and $A_u = l_1 \wedge \dots \wedge l_5 \ne 0$ ($y_i^2 = y_i$ only lowers the degree). Write $L_u = \operatorname{span}(l_1, \dots , l_5)$; a linear form $l \ne 0$ divides $A_u$ iff $l \in L_u$.

*(c) A linear form $l \ne 0$ dividing $A_u$ ($u \ne 0$) is constant on $\operatorname{supp}(f_u)$.* Take $l = y_1$. Every degree-$5$ monomial of $f_u$ contains $y_1$, so $f_u$ restricted to $y_1 = 0$ and to $y_1 = 1$ has degree $\le 4$ on $\mathbb F_2^{n - 1}$. If both restrictions were nonzero, then $\operatorname{wt}(f_u) \ge 2 \cdot 2^{n - 1 - 4} = 2 t$, contradicting (a).

*(d) For independent $u, v$, no linear form $l \ne 0$ divides both $A_u$ and $A_v$.* It would also divide $A_{u + v} = A_u + A_v$, so by (c) $l$ takes constant values $a_u, a_v, a_{u + v}$ on the three supports. The points $u, v, u + v$ are affinely independent, so some affine function $g_0$ on the plane $P = \{0, u, v, u + v\}$ takes the values $1 + a_u, 1 + a_v, 1 + a_{u + v}$ at them. Then $\{(x, y) : x \in P, l(y) = g_0(x) \}$ is a flat of codimension $(s - 2) + 1 = s - 1$ disjoint from $\operatorname{supp}(f)$, contradicting the choice of $s$.

*(e) $s = 2$.* If $s \ge 3$, some plane $P = \{0, u, v, u + v\}$ of indices avoids the possible exceptional index of (a), so its three nonzero slices are minimum. By (d), $L_u \cap L_v = 0$. Contracting $A_u + A_v$ with products of four vectors of a basis dual to a basis extending $L_u \oplus L_v$ gives all ten basis forms of $L_u \oplus L_v$. But $A_u + A_v = A_{u + v}$ is a product of five linear forms, all of whose such contractions lie in the $5$-dimensional space $L_{u + v}$, a contradiction.

*(f) The third slice.* Now $s = 2$, and by (a) at least two of the three slices, say at $u$ and $v$, are minimum. By (d), $L_u \cap L_v = 0$, so $n \ge 10$. Choose linear coordinates $(x, y, r) \in \mathbb F_2^5 \times \mathbb F_2^5 \times \mathbb F_2^{n - 10}$ with $A_u = x_1 \dots x_5$ and $A_v = y_1 \dots y_5$, and put $g = f_{u + v}$, of top part $x_1 \dots x_5 + y_1 \dots y_5$ and weight $< 2 t$. For a unit vector $e$ in an $r$-direction, $g(. + e) + g$ has degree $\le 3$, as no degree-$5$ monomial of $g$ contains an $r$-variable. If it were nonzero its weight would be $\ge 2^{n - 3} = 4 t$, but it is $\le 2 \operatorname{wt}(g) < 4 t$. So $g = g(x, y)$ does not depend on $r$. View it as a $32 \times 32$ binary matrix (rows $x$, columns $y$) with $W$ ones, where $W \cdot 2^{n - 10} < 2 t$, i.e. $W < 64$.
  - *Every row and column has odd weight.* $\sum_y g(x, y)$ is the coefficient of $y_1 \dots y_5$ in $g$, which is $1$; likewise for columns.
  - *All rows with a single one have it in the same column.* For each $i$, $\sum_y y_i g(x, y)$ is the sum of the coefficients (polynomials in $x$) of $y_1 \dots y_5$ and of $\prod_{j \ne i} y_j$. The first is $1$. The second has degree $\le 1$ in $x$, and its linear terms would be mixed monomials of degree $5$, which $g$ does not have; so it is constant. Thus the sum in $\mathbb F_2^5$ of the labels of the occupied columns is the same for every row. Likewise all columns with a single one have it in the same row.
  - *Count.* Let $R$ and $C$ be the numbers of rows and of columns with more than one $1$, hence with at least three. $W$ is a sum of $32$ odd numbers, so it is even and $W \le 62$; from $W \ge 32 + 2 R$ and $W \ge 32 + 2 C$ we get $R, C \le 15$. If $R = 0$, all $32$ ones lie in one column, whose weight $32$ is even, a contradiction; so $R \ge 1$, and likewise $C \ge 1$. The common row of the $32 - C \ge 17$ single-one columns has at least $32 - C$ ones, the other $R - 1$ rows counted by $R$ have at least $3$ each, and the remaining $32 - R$ rows have one each, so $W \ge (32 - C) + 3 (R - 1) + (32 - R) = 61 + 2 R - C$. Symmetrically $W \ge 61 + 2 C - R$. Adding, $2 W \ge 122 + R + C \ge 124$, so $W = 62$.

Finally $n - 10 = m - 12 \ge 0$, and the three slices together give $\operatorname{wt}(f) = (32 + 32 + 62) \cdot 2^{m - 12} = 63 \cdot 2^{m - 11}$. $\square$

The exception does occur without further hypotheses: $x_1 \dots x_6 + y_1 \dots y_6$ on $\mathbb F_2^{12}$ has spanning support and weight $126 = 63 \cdot 2$. So the mod-$7$ input in Step 2 below is needed.

**Theorem N16 ($p = 2$, $h = 3$, $\beta(V_1, K) = 0$, arbitrary $k \ge 1$).**
In the setup of §R13.5 ($D \cong C_2^2$, $2 | n$, $(w_{\mathrm{eff}}, m) = (3, 3)$, absorbable residual pairs), if $p = 2$, $h = 3$, and $\beta(V_1, K) = 0$, then $N_w(1) \ge |G|^{k - 1}$ for every $k \ge 1$.

*Proof.*
- **Step 1 (Uniqueness of Remark N8b $\mathbb F_8$).** As in Theorem N14 Step 1, if any nonzero $M \in \Pi = \operatorname{span}(M_1, M_2) \le \mathfrak{sl}_3(\mathbb F_2)$ has an eigenvalue in $\mathbb F_2$, we obtain a Lemma N3 split ($c = 1$, $\Pr \ge 2^{-5}$). Otherwise all three nonzero elements $M_1, M_2, M_1 + M_2 \in \mathfrak{sl}_3(\mathbb F_2)$ have trace $0$ and no root in $\mathbb F_2$, hence share the unique characteristic polynomial $X^3 + X + 1$. Identifying $V_0 = \mathbb F_8 = \mathbb F_2[\theta]/(\theta^3 + \theta + 1)$ so $M_1(z) = \theta z$, write $M_2(z) = c_0 z + c_1 z^2 + c_2 z^4$ ($c_i \in \mathbb F_8$). Over $\mathbb F_8$, $M_2$ is conjugate (via the invertible Moore matrix of $(z, z^2, z^4)$) to the Dickson matrix $D(M_2) = \begin{pmatrix}c_0 & c_1 & c_2 \\ c_2^2 & c_0^2 & c_1^2 \\ c_1^4 & c_2^4 & c_0^4\end{pmatrix}$, whose invariants are $\operatorname{tr}(M_2) = \operatorname{Tr}(c_0)$, $q(M_2) = \operatorname{Tr}(c_0^3 + c_1 c_2^2)$, and $\det(M_2) = N(c_0) + N(c_1) + N(c_2) + \operatorname{Tr}(c_0 c_1^2 c_2^4)$ (where $N(x) = x^7 \in \{0, 1\}$). Since $\operatorname{Tr}(c_0) = 0$, $c_0 \in \{0, \theta, \theta^2, \theta^4\}$, where $\operatorname{Tr}(x^3) = 1$ for $x \in \{\theta, \theta^2, \theta^4\}$ and $0$ for $x = 0$. Comparing $q(M_2) = 1$ and $q(M_1 + M_2) = 1$ forces $\operatorname{Tr}(c_0^3) = \operatorname{Tr}((c_0 + \theta)^3)$, eliminating $c_0 = 0$ and $c_0 = \theta$; thus $c_0 \in \{\theta^2, \theta^4\}$ and $\operatorname{Tr}(c_1 c_2^2) = 0$. Substituting $N(c_0) = N(c_0 + \theta) = 1$ into $\det(M_2) = \det(M_1 + M_2) = 1$ yields $N(c_1) + N(c_2) = \operatorname{Tr}(c_0 u)$ and (by subtraction) $\operatorname{Tr}(\theta u) = 0$, where $u := c_1^2 c_2^4 = (c_1 c_2^2)^2$ already satisfies $\operatorname{Tr}(u) = 0$. If $c_1 = 0$ or $c_2 = 0$, then $u = 0$ forces $N(c_1) + N(c_2) = 0$, so $c_1 = c_2 = 0$; if $c_1 \ne 0$ and $c_2 \ne 0$, then $N(c_1) + N(c_2) = 0$ gives $\operatorname{Tr}(c_0 u) = 0$, and since $\{1, \theta, c_0\}$ is an $\mathbb F_2$-basis of $\mathbb F_8$, $\operatorname{Tr}(u) = \operatorname{Tr}(\theta u) = \operatorname{Tr}(c_0 u) = 0$ forces $u = 0$, contradiction. Hence $c_1 = c_2 = 0$, $M_2(z) = c_0 z$ ($c_0 \in \{\theta^2, \theta^4\}$), and $\Pi = \operatorname{span}(\theta, \theta^2)$ is uniquely the Remark N8b $\mathbb F_8$ algebra.

- **Step 2 (All-arity closure of Remark N8b $\mathbb F_8$ via Lemma N16b).** Since $d(\chi) = 3$ for all $\chi \ne 0$, Lemma N14a reduces $(R13.1)$ to the purely cubic system $T(z) = (T_1(z), T_2(z)) = (\operatorname{Tr}(\theta \Psi(z)), \operatorname{Tr}(\theta^2 \Psi(z))) = (0, 0)$ on $z \in \mathbb F_8^N$ ($N = k - 1$), where $\Psi(z) = \sum_{i, j, l} c_{i j l} z_l (z_i^2 z_j^4 + z_i^4 z_j^2) \in \mathbb F_8$.
  - For $N = k - 1 = 0$, the domain contains only the empty tuple. The sum defining $\Psi$ is empty, so both traces vanish and $\Pr(T=0)=1$.
  - For $N = 1$, $\Psi \equiv 0$ ($\Pr = 1$); for $N = 2$, the $22$ $\mathbb F_2$-dependent pairs $(z_1, z_2) \in \mathbb F_8^2$ give $z_1^2 z_2^4 + z_1^4 z_2^2 = 0$, so $\Pr \ge 22/64 = 11/32 > 2^{-5}$.
  - Let $N \ge 3$ ($m := 3 N \ge 9$), put $S = \{z \in \mathbb F_8^N : T_1(z) = T_2(z) = 0\}$, and set $f = 1_S = (1 + T_1)(1 + T_2) \in \operatorname{RM}(6, m)$ (nonzero since $0 \in S$, with $\operatorname{wt}(f) = |S|$). Suppose for contradiction that $|S| < 2^{m - 5}$. Note two properties of $S$:
    1. *Spanning support:* Every $1$-coordinate vector $(0, \dots , v, \dots , 0)$ ($v \in \mathbb F_8$) satisfies $\Psi = 0$, so $S$ contains $0$ and an $\mathbb F_2$-basis of $\mathbb F_2^m$. Hence $S$ lies in no affine hyperplane.
    2. *$\mathbb F_8^*$-invariance:* For all $\lambda \in \mathbb F_8^*$, $\Psi(\lambda z) = \lambda^{1 + 2 + 4} \Psi(z) = \lambda^7 \Psi(z) = \Psi(z)$, so $\mathbb F_8^*$ acts freely on $S \setminus \{0\}$, forcing $|S| \equiv 1 \pmod 7$.
    By (1), Lemma N16b applies to $f$ and gives $|S| = 63 \cdot 2^{m - 11} \equiv 0 \pmod 7$, contradicting (2).
    Therefore $|S| \ge 2^{m - 5} = 2^{-5} \cdot 8^N$, i.e., $\Pr(T = 0) \ge 2^{-5}$ for every $N \ge 0$. $\square$

**Corollary N17 (the absorbable case for $D \le C_p^2$, all primes $p \ge 2$, all $k \ge 1$, all $h$, arbitrary $K$).**
Let $G$ be a finite group of nilpotency class at most $3$ such that for every prime $p$, the Sylow $p$-subgroup $G_p$ has $\exp([G_p', G_p]) | p$ and $\operatorname{rank}([G_p', G_p]) \le 2$ (i.e., $[G_p', G_p] \in \{1, C_p, C_p^2\}$). Let $w \in F_k$ ($k \ge 1$) be reduced by a free automorphism to $x^n$ times a product of commutators, and suppose $\gcd(n, \exp G')$ divides every residual pair coefficient on the other $k - 1$ letters modulo weight $3$ (all residual $e_{ij} = 0$ always qualifies). Then

$$N_w(1; G) \ge |G|^{k - 1}.$$

*Scope of the gcd hypothesis.* It is a condition at each prime $p$ separately: $\gcd(n, \exp G_p') | e_{ij}$. It is automatic at every $p$ with $p \nmid n$ (the gcd is $1$). At a prime $p | n$ with $G_p' \ne 1$ it requires at least $p | e_{ij}$ for every residual pair, and exactly that when $p^2 \nmid n$ or $\exp(G_p') = p$. Neither $p^2 \nmid n$ nor $\exp(G') | p$ is sufficient by itself: for $G = \operatorname{UT}_4(\mathbb F_p) \times \operatorname{UT}_4(\mathbb F_p)$ ($D \cong C_p^2$, $\exp(G') = p$) and $w = x^p [y, z]$, $\gcd(p, p) = p$ does not divide $e_{yz} = 1$. That word is a unit-pair word, outside this corollary.

*Proof.* Factor into Sylow subgroups $G_p$. On each $G_p$, cyclic $D \le C_p$ is the theorem of §11; for $D \cong C_p^2$, Theorem N4 closes all $(w_{\mathrm{eff}}, m) \ne (3, 3)$, Theorem N8 closes $h \in \{1, 2, 5, 6\}$ and $\min d(\chi) \le 1$, Theorems N12–N13 close $h = 4$ (all $p \ge 2$, arbitrary $K$), Theorem N15 closes $h = 3$ for Families 1–5 (arbitrary $K$) and Family 6 with $\beta(V_1, K) \ne 0$ (all $p \ge 2$), and for $h = 3$ Family 6 with $\beta(V_1, K) = 0$, Proposition N8c closes $p = 3$, Theorem N14 closes all $p \ge 5$, and Theorem N16 closes $p = 2$. $\square$

## Supplement to §8. Words on three letters

In any finite group of class at most three put $A=G'$. Nielsen moves first reduce the exponent sums to $(n,0,0)$, then reduce the coefficients of $[x,y],[x,z]$ modulo weight three to $(b,0)$ by moves on $y,z$. These moves preserve counts. On restricting $x=a\in A$, all triples containing $a$ vanish and the word becomes $\phi_y(a)v(y,z)$, where $\phi_y(a)=a^n[a,y]^b$ and $v$ belongs to the derived subgroup on the other two letters.

For fixed $y$, this is an endomorphism $\phi_y$ of the abelian group $A$ since $[A,G]$ is central. It commutes with conjugation since conjugating $a$ changes it by a central factor. Its image $I$ is therefore normal in $G$. Put $d=|A:I|=|\ker\phi_y|$. In $G/I$ the conjugacy class of $yI$ lies in $yA/I$, of size $d$. Thus at least $|G|/d$ choices of $z$ commute with $y$ modulo $I$. Each gives $v(y,z)\in I$ and exactly $d$ choices of $a$. Summing over $y$ gives at least $|G|^2$ triples. Adding unused letters multiplies the count by $|G|$ per letter, which also gives the assertion for fewer letters by cancellation.

## Reading the axiom counts

The file `AmitClass3Rank2/Verify.lean` asks Lean to print the axioms used by 1,344 distinct theorems. The answers are in `AmitClass3Rank2/axioms.out`, and `AmitClass3Rank2/receipt.json` records 1,344 verified declarations. The library has 1,424 public theorems. The 80 that the file does not query are five instances, 47 generated equation or congruence lemmas and 28 constructor auxiliaries ending in `.inj`, `.injEq` or `.sizeOf_spec`. There are also six proof-valued definitions, namely three match helpers and three internal `._f` helpers. The recorded axiom output and receipt do not list these further declarations separately. We omit the common namespace below.

* Instances counted in addition to the queries are `derivedThirdLayer_normal`, `endpointPowerAmbient_normal`, `endpointPower_normal`, `instFiniteModPVec` and `torsV_normal`.
* The other additions are `slopeEquiv.match_1`, `splitSliceEquiv.match_1` and `splitSliceEquiv.match_3`.

The paper's count of $1344+5+3=1352$ declarations adds these five instances and three match helpers to the 1,344 queried theorems. The 47 generated lemmas are listed separately there, and the 28 constructor auxiliaries and three internal helpers are left out of the displayed totals. None of these totals measures claims. The two statements in `Challenge.lean` specify the comparison targets. The proofs are supplied through `Solution.lean`. Only these two statements count toward both main and abstract coverage.
