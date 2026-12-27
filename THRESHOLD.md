# A sufficient power bound for minimal additive subbases

*Supplement to the solution of JSP-000721, 27 December 2026*

## 1. Statement

For $A\subseteq\mathbb N_0$ let $R_h(A,n)$ be the number of multisets of **at most** $h$ elements of $A$ with sum $n$. Repetitions are allowed. An asymptotic basis represents every sufficiently large integer. We specify whether we require exactly $h$ terms or allow at most $h$. In either case a minimal basis is one which ceases to be a basis of the indicated kind after the deletion of any element.

**Theorem 5.** Let $h\ge2$ be an integer, and let $c,\varepsilon>0$. Suppose that

$$
R_h(A,n)\ge c n^{h-2+\varepsilon}
$$

for every sufficiently large $n$. There exists a set $B\subseteq A\setminus\{0\}$ which is simultaneously a minimal asymptotic basis for exactly $h$ and for at most $h$ terms. Its least order is $h$. In fact, for every $a\in B$ there are arbitrarily large $z\in B$ such that the only representation of $a+(h-1)z$ in $B$ by at most $h$ terms is the indicated multiset.

This answers the third question on [page 93 of Erdős and Nathanson (1987)](https://users.renyi.hu/~p_erdos/1987-25.pdf#page=7). They ask for a function tending to infinity that suffices for a minimal subbasis at order $h\ge3$. Their convention uses exactly $h$ terms. The lower bound on that count implies the displayed hypothesis. For instance one may take $u_h(n)=n^{h-3/2}$. Section 9 gives examples of least order $h$ exceeding this bound even with distinct summands. Ordered counts differ by at most a factor of $h!$ for fixed $h$, immaterial here.

[Theorem 1](PROOF.md) gives the complementary failure for every prescribed $o(n^{h-2})$ lower bound when $h\ge3$. At order three, [Theorem 4](LINEAR.md) gives failure even for a small fixed positive multiple of $n$. Thus the assertion that **every** positive constant in front of $n^\alpha$ suffices holds at order three exactly for $\alpha>1$. This leaves open what happens for larger constants at $\alpha=1$. Our positive argument requires a fixed positive excess in the exponent. It does not cover all superlinear functions at order three.

The main [Lean statements](RichBasis/Threshold/Theorem.lean) are `power_sufficient`, `power_exact` and `power_anchors`. See also [`sufficient_function`](RichBasis/Threshold/Function.lean) and [`third_power_iff`](RichBasis/Threshold/Boundary.lean). All counts and conclusions concern total representations. No independence or disjointness hypothesis is used.

## 2. How the construction works

We thin a basis by a sequence of finite modifications. At a typical step we protect an arbitrarily long initial segment, choose an element $a$ to make indispensable, and choose a much larger $z$. We want to preserve every large target while allowing only the prescribed representation at $y=a+(h-1)z$.

The difficulty is to preserve targets close to $y$. For example, simply excluding pairs that nearly sum to $y$ can remove many representations of nearby integers. Instead we assign several possible labels to a summand. Each label has to pass certain tests on the unit circle. Any unwanted representation of $y$ would force several factors close to a fixed root of unity to have product 1. For a different target $n$ we arrange the tests so that each acts on at most $h-1$ coordinates at a time. This leaves a free coordinate in a second-moment estimate. A finite averaging argument then chooses one system of tests for all the targets at once.

### The supply of candidates

Choose an integer $D\ge1$ with $D\varepsilon/2\ge6$. There is an $N_0$ such that for $n\ge N_0$ and every integer $t\ge0$,

$$
t^D\le n\quad\Longrightarrow\quad R_h(A,n)\ge t^6(n+1)^{h-2}. \tag{1}
$$

Indeed $t^6\le n^{\varepsilon/2}$ and eventually $2^{h-2}\le c n^{\varepsilon/2}$.

Write $V_n=(n+1)^{h-2}$. For a nonnegative integer $R$ let $F_R(n)$ be all ordered $h$-tuples of elements of $A$ strictly greater than $R$ whose sum is $n$. We claim that

$$
|F_R(n)|\ge t^4 V_n
\quad\text{if}\quad n\ge N_0,\quad t^D\le n,\quad
t\ge \max\{h+1,h(R+1)\}. \tag{2}
$$

Pad each multiset by zeros to length $h$, order it and record its original length. This works even if $0\in A$. Thus $R_h(A,n)$ is at most $h+1$ times the number of ordered tuples in $A\cup\{0\}$ with sum $n$. For a fixed position of value at most $R$, choose its value and any $h-2$ other entries. The sum determines the last one. At most $h(R+1)V_n$ tuples have such a position. Consequently $t^6V_n\le t(|F_R(n)|+t V_n)$, which implies (2).

See [Power](RichBasis/Threshold/Power.lean), [Tuples](RichBasis/Threshold/Tuples.lean) and [Supply](RichBasis/Threshold/Supply.lean).

## 3. A single test on the circle

Fix a primitive $(h+1)$st root of unity $\xi$. Choose $\sigma>0$ so small that

$$
h(h+1)\sigma<\min_{1\le r\le h}|\xi^r-1|,
$$

and an integer $L\ge1$ so large that $L\ge8(2/\sigma)^2(h+1)$. All are fixed from now on. For a positive integer modulus $p$ and $\lambda\in\mathbb Z/p\mathbb Z$ put

$$
\chi_\lambda(t)=\exp(2\pi i\lambda t/p).
$$

A value $t\in\mathbb Z$ passes the test at $\lambda$ if $|\chi_\lambda(t)-\xi|\le(h+1)\sigma$. We call the stricter inequality $|\chi_\lambda(t)-\xi|<\sigma$ a narrow pass. Two elementary properties will be used.

* If $1\le r\le h$ and $t_1,\ldots,t_r$ pass the same test, then $\sum t_i\ne0$. The product of the phases is within $r(h+1)\sigma$ of $\xi^r$, by telescoping.
* Suppose there are $h$ values and the phase of their sum is within $\sigma$ of $\xi^h$. If all but one give narrow passes, then the last one passes. Multiply the remaining phase by the product of the known ones, which differs from $\xi^{h-1}$ by at most $(h-1)\sigma$.

Define constants $B_d=L^{2d}$, $A_d=4B_d$ and $C_d=4B_d^3$.

**Lemma 1 (one multiplier).** Let $S$ be a nonempty family of ordered nonnegative $h$-tuples with sum $n$. Let $J$ omit at least one position. For fixed integers $Q,r\ge1$ and $b$ put

$$
T(x)=r\lfloor x/Q\rfloor-b.
$$

For all sufficiently large $p$, the fraction of multipliers $\lambda$ for which fewer than $|S|/A_h$ tuples give narrow passes on $T(x_i)$ for every $i\in J$ is at most

$$
C_h\,\frac{Q V_n}{|S|}. \tag{3}
$$

The same choice of $p$ works for all subfamilies of $S$. Also, for each fixed nonzero integer $t$, at least a fraction $1/A_1$ of the multipliers satisfy $|\chi_\lambda(t)-\xi^h|<\sigma$ for all sufficiently large $p$.

**Proof.** We give the estimates including the constants. In $d$ positions let $z_i(x)$ be unit complex numbers depending on an object $x$ in a finite family $S$. For $K\subseteq J$ consider

$$
M_K=\sum_{x\in S}\prod_{i\in K} \left|\sum_{j=0}^{L-1} z_i(x)^j\right|^2.
$$

Suppose that for each pair of distinct words $f,g$ with letters in $\{0,\ldots,L-1\}$ and supported in $J$,

$$
\left|\sum_{x\in S}\prod_i z_i(x)^{f_i-g_i}\right|\le |S|/(2B_d).
$$

The expansion of $M_K$ has $L^{|K|}$ diagonal terms of size $|S|$. All off-diagonal terms together have absolute value at most $|S|/2$, since there are at most $B_d$ pairs, including those supported in smaller sets. Hence

$$
\tfrac12 L^{|K|}|S|\le M_K\le 2 L^{|K|}|S|.
$$

When $|z_i(x)-1|\ge\sigma$, its geometric sum has modulus at most $2/\sigma$. The contribution to $M_J$ from objects failing at any such position is bounded by

$$
(2/\sigma)^2\sum_{i\in J}M_{J\setminus\{i\}}
\le \tfrac14 L^{|J|}|S|.
$$

This uses the choice of $L$ for $d\le h$, and the sum is empty if $J$ is empty. Each remaining weight is at most $B_d$. At least $|S|/A_d$ objects therefore satisfy $|z_i(x)-1|<\sigma$ throughout $J$.

Apply this with $d=h$ and $z_i(x)=\overline{\xi}\chi_\lambda(T(x_i))$. Each off-diagonal sum has, up to a constant of modulus one, the form $\sum_{x\in S}\chi_\lambda(F(x))$ with

$$
F(x)=\sum_i(f_i-g_i)T(x_i).
$$

Pick $i$ with $f_i\ne g_i$ and $j\notin J$. For a given value of $F$, fix the other $h-2$ positions in at most $V_n$ ways. This fixes $\lfloor x_i/Q\rfloor$, leaving at most $Q$ choices for $x_i$, and the tuple sum fixes $x_j$. Each fiber has size at most $Q V_n$.

Choose $p$ larger than all $|F(x)-F(x')|$ that arise. Orthogonality then gives

$$
\frac1p\sum_\lambda\left|\sum_{x\in S}\chi_\lambda(F(x))\right|^2
=\#\{(x,x')\in S^2:F(x)=F(x')\}\le |S|Q V_n.
$$

The fraction exceeding the indicated modulus bound for a given pair is at most $4B_h^2 QV_n/|S|$. Summing over at most $B_h$ pairs proves (3). For the last assertion take $d=1$ and use the multipliers themselves as objects, with $z(\lambda)=\overline{\xi^h}\chi_\lambda(t)$. All the off-diagonal sums vanish once $p>L|t|$. This completes the proof.

The Lean argument uses [orthogonality](RichBasis/Threshold/Phase.lean), [geometric sums](RichBasis/Threshold/Window.lean), [mass bounds](RichBasis/Threshold/Mass.lean), [the box estimate](RichBasis/Threshold/Box.lean), [finite frequencies](RichBasis/Threshold/Spectrum.lean), [the exceptional fraction](RichBasis/Threshold/Multiplier.lean), [two free positions](RichBasis/Threshold/Fibers.lean) and [the arc](RichBasis/Threshold/Arc.lean).

## 4. Labels and exclusion of the unwanted representations

Consider a current set $X\subseteq A\setminus\{0\}$ containing all elements of $A$ above $R$. Take $a\in X$. We shall be free to choose a sufficiently large integer $U$ and another parameter $k\ge1$. Set

$$
q_i=U^{D^{i+1}}\quad(0\le i\le h),\qquad P=q_0.
$$

In particular $q_{i+1}=q_i^D$. We require $U\ge\max\{a,R,N_0,h+1,h(R+1)\}$. Choose $z\in A$ with

$$
h q_h<z\le(h+1)h q_h,\qquad y=a+(h-1)z.
$$

Such a $z$ occurs in a positive $h$-term representation of $(h+1)h q_h$ by (2). Otherwise the sum would be at most $h^2 q_h$. We have $z\in X$.

A label consists of a row in $[h]$ and a colour in $[k]$, with $[j]=\{1,\ldots,j\}$. A word $w$ gives one colour $w_i$ for each row. Each of the following tests has its own multiplier. All use the same sufficiently large modulus.

1. For each word $w$ there is a main test acting on the labels $(i,w_i)$ for all rows. Its statistic is $h x-y$, and its cutoff is zero.
2. For each word $w$ and each omitted row $j$, auxiliary tests act on **all** labels whose row differs from $j$ and whose colour occurs anywhere in $w$. There is one with the same statistic and cutoff as the main test. There is also one for each choice of
   $0\le i,s<h$, $1\le r\le h$, $0\le u\le2h$, with cutoff $q_{i+1}$ and statistic

$$
r\lfloor x/q_i\rfloor-b,\qquad
b=\max\{0,\lfloor (y-s z)/q_i\rfloor-u\}.
$$

Here the subtractions defining $b$ are truncated as in the Lean code. In the uses below $y-s z\ge0$. Let $M$ be the number of test kinds per word, including the omitted row in the kind. It depends only on $h$.

An integer $x$ is **allowed** if it has at least one label for which every test acting on that label with cutoff at most $x$ passes at its statistic. Retain in $X$ every element at most $P$, the element $z$, every element greater than $y$, and every allowed element. Denote the resulting set by $X'$.

**Lemma 2 (forcing).** For every choice of multipliers, the sole representation of $y$ in $X'$ by at most $h$ terms is $a+(h-1)z$.

**Proof.** Pad a representation by zeros to $h$ entries. First, all $h$ entries cannot be allowed. Indeed, choose one successful label for each. If the rows cover $[h]$, the word of their colours by row yields a common main test. If they miss a row, list the colours in any order as a word and use the auxiliary test omitting that row with statistic $h x-y$. In either case the sum of the tested values is $h y-h y=0$, contradicting Section 3.

Let $s$ be the number of entries equal to $z$. We have $s<h$ since $a<z$. If $s=h-1$, the remaining entry must be $a$. Otherwise the non-$z$ entries have total $y-s z\ge z>h q_h$. For each $i$ let $S_i$ consist of positions of non-$z$ entries greater than $q_i$. They form a decreasing chain of $h+1$ nonempty subsets of $[h]$, so $S_i=S_{i+1}$ for some $i<h$. Each entry at a position in $S_i$ is larger than $P$, differs from $z$, and is at most $y$. It therefore has a successful label. By the first paragraph $1\le r=|S_i|<h$. These labels miss a row, and a word can list their colours, using arbitrary colours for spare positions.

The sum of the quotients on $S_i$ is

$$
\sum_{j\in S_i}\lfloor x_j/q_i\rfloor
=\lfloor (y-s z)/q_i\rfloor-u,\qquad 0\le u\le2h.
$$

Indeed the omitted non-$z$ entries are at most $q_i$ each, and the remainders on $S_i$ are smaller than $q_i$ each. Since $S_i=S_{i+1}$, all the chosen entries are above the cutoff of the corresponding auxiliary test for $i,s,r,u$. The sum of its $r$ statistics is zero, again impossible. Finally $a$ and $z$ are retained, as required.

See [the labels](RichBasis/Threshold/Patterns.lean), [product estimates](RichBasis/Threshold/Products.lean), [the two exclusion arguments](RichBasis/Threshold/Reject.lean), [the gap and rounding](RichBasis/Threshold/Gap.lean), [the frame](RichBasis/Threshold/Frame.lean) and [uniqueness](RichBasis/Threshold/Pin.lean).

## 5. Preserving the other targets

We now make one simultaneous choice of multipliers. Let $\mathcal V$ be a finite set of targets $n>P$ different from $y$. For each target we start with the nonempty family $F(n)=F_R(n)$. Put

$$
J_0=h^2 k^{h-1},\qquad G=1+\frac{1}{2A_1}.
$$

A pattern $t$ is a word prescribing that tuple position $i$ will carry label $(i,t_i)$. For each fixed pattern at most $J_0$ words have any colour in common with it. Indeed a common colour fixes one letter of the word after choosing a pair of positions. The same bound holds in the other direction. Thus at most $M J_0$ tests can interact with a pattern.

Suppose $U>2$ and an integer $H\ge1$ satisfy

$$
2|\mathcal V|\,2^{M k^h}<U^H,\qquad
2|\mathcal V|\,2^{H J_0}<G^{k^h}. \tag{4}
$$

For a test of scale $Q$ (equal to 1 for the statistic $hx-y$ and to $q_i$ in the rounded case), require whenever its cutoff is at most $n\in\mathcal V$ that

$$
|F(n)|\ge A_h^{M J_0}\, U k^h C_h Q V_n. \tag{5}
$$

**Lemma 3 (selection).** Under these conditions multipliers exist such that every $n\in\mathcal V$ has a tuple in $F(n)$ all of whose entries are allowed.

**Proof.** All relevant families, tests and frequencies are finite. Choose the modulus large enough for Lemma 1 on the initial families with all the subsets of positions used below, and for the nonzero integers $h(n-y)$. The second-moment calculation on each initial family then applies to every later subfamily.

For each target $n$ and pattern $t$ keep a separate subfamily, initially $F(n)$. Process the $M k^h$ tests in any fixed order. When considering one test, do nothing for targets below its cutoff. For the others, provisionally require a narrow pass at every position whose label is acted on, with one exception. For the main test with word equal to the pattern, omit position 1. Each provisional requirement now involves a proper subset of the positions. An auxiliary test misses its omitted row, and a main test with a different word misses at least one row. Requiring passes on entries below the cutoff at this point can only strengthen what we obtain.

For a fixed target, mark this test bad if **any** of its $k^h$ subfamilies would shrink to less than $1/A_h$ of its current size. In that case leave all subfamilies for this target unchanged. Otherwise perform all the proposed restrictions. In either case every subfamily remains at least $|F(n)|/A_h^{M J_0}$ in size, since only tests sharing a colour can restrict it. Conditional on all earlier decisions, Lemma 1, (5) and the union bound give

$$
\Pr(\text{bad for }n)\le k^h\,\frac{C_h Q V_n A_h^{M J_0}}{|F(n)|}\le 1/U
$$

for a uniform multiplier of the current test. For a main test, call it favourable for $n$ if

$$
|\chi_\lambda(h(n-y))-\xi^h|<\sigma .
$$

This has probability at least $1/A_1$ by Lemma 1, whether or not the same test is bad.

After $j$ tests including $l$ main tests, let $b_n$ and $g_n$ be the numbers of bad and of favourable tests for $n$. Consider the potential

$$
\sum_{n\in\mathcal V}
\left(\frac{U^{b_n}}{2^j}+\frac{G^l}{2^{g_n}}\right).
$$

It starts at $2|\mathcal V|$. The first term for each target has expected multiplier at most $(1+(U-1)/U)/2\le1$. For a main test the second has expected multiplier at most $G(1-1/(2A_1))\le1$. It is unchanged at auxiliary tests. There is thus a choice at each step keeping the potential from increasing. This argument needs no independence between patterns or between the two terms.

At the end (4) gives $b_n<H$ and $g_n>H J_0$ for every $n$. Each bad test disqualifies at most $J_0$ patterns sharing a colour with its word. Hence some favourable main word $t$ shares no colour with any bad test for this target. Choose a tuple from its surviving nonempty subfamily. With pattern $t$, bad tests act on none of its labels. All other applicable tests have been imposed with narrow passes, except possibly at position 1 for the main word $t$. But the sum of those $h$ statistics is $h(n-y)$, so favourability and the second property in Section 3 give the missing pass. Tests with cutoff above $n$ do not act on any entry because all entries are at most $n$. This proves the lemma.

The finite choice is formalized by [averaging](RichBasis/Threshold/Average.lean) and [a potential argument](RichBasis/Threshold/Engine.lean). The application is in [Screen](RichBasis/Threshold/Screen.lean), [Rate](RichBasis/Threshold/Rate.lean) and [Select](RichBasis/Threshold/Select.lean).

## 6. Choosing the parameters

Set $Z=(D^{h+1}+1)D$ and $W=U^Z=(Uq_h)^D$. We shall take

$$
\mathcal V=\{n:P<n<W,\ n\ne y\}.
$$

Thus $|\mathcal V|\le U^Z$. All the requirements below are uniform over such a set, irrespective of the eventual choice of $z$. Choose an integer $c_0\ge1$ so large that $G^{c_0^h}\ge2^{Z+2}$. For an arbitrarily large integer $N$ take

$$
U=2^{N^h},\qquad k=c_0N,\qquad H=Z+M c_0^h+1.
$$

The first inequality in (4) follows from $2<U$ and $2^{M k^h}=U^{M c_0^h}$. For all sufficiently large $N$, $H J_0\le N^h$ because $J_0=h^2 c_0^{h-1}N^{h-1}$. Consequently

$$
2|\mathcal V|\,2^{H J_0}\le 2U^{Z+1}<U^{Z+2}\le G^{k^h}.
$$

Also $A_h^{M J_0}\le U$ and $k^h C_h\le U$ eventually. For the first comparison choose an integer $d$ with $A_h\le2^d$ and use $dM J_0\le N^h$. The second follows, for example, from $m^2\le2^m$ for $m=N^h\ge4$ and $m\ge c_0^h C_h$.

For a direct test set $t=U$ in (2). For a rounded test at scale $Q=q_i$ with cutoff at most $n$, use $t=q_i$, since $q_i^D=q_{i+1}\le n$. In both cases $t\ge U$, $t\ge Q$, so $t^4\ge U^3 Q$. The two comparisons just established imply (5). This is where the cutoff permits the rounding scale to be large without exhausting the supply of candidates.

Finally we require $U\ge h(h^2(h+1)+1)$. Since $y\le hz\le h^2(h+1)q_h$, we have $h(y+1)\le Uq_h$. For every $n\ge W$, use (2) with $R$ replaced by $y$ and $t=Uq_h$. A tuple wholly above $y$ exists and is retained. See [Tuning](RichBasis/Threshold/Tuning.lean), [Tower](RichBasis/Threshold/Tower.lean) and [Pass](RichBasis/Threshold/Pass.lean).

## 7. Finite modification and the infinite intersection

Take the initial set $X_0=A\setminus\{0\}$. By (2) it represents every $n\ge N_*=N_0+(h+1)^D$ by exactly $h$ terms. At stage $i$ take $X=X_i$ and any $R$ above which $X$ agrees with $A$. Assume $X$ has the same coverage from $N_*$ on. Schedule a nonnegative integer $a$ using the first coordinate of a fixed enumeration of all pairs of nonnegative integers, so each possible $a$ is scheduled arbitrarily late. If $a\notin X$, put $X_{i+1}=X$. Otherwise choose the parameters above with the additional requirement $P\ge i$. Use Lemma 3 to choose the multipliers and put $X_{i+1}=X'$.

The set can only shrink, remains unchanged up to $i$ and agrees with $A$ above $y$. Each $n\ge N_*$ is still represented by exactly $h$ elements.

* For $n\le P$ any old representation is intact.
* At $n=y$ the designated multiset survives, uniquely even among short representations by Lemma 2.
* For $P<n<W$, $n\ne y$, use Lemma 3. Its tuple is above $R$, so belongs to $X$ and survives in $X'$.
* For $n\ge W$ use the last paragraph of Section 6.

This proves the induction. Put $B=\bigcap_i X_i$. For any $n\ge N_*$ a representation of $n$ in $X_n$ uses only entries at most $n$. Every later stage keeps them. Thus $B$ is an exact basis from the same point onwards.

For $a\in B$ take arbitrarily late stages scheduling $a$. They all perform the modification, with $z>P\ge i$. At all sufficiently late such stages, $y\ge N_*$, so $B$ represents $y$. Since $B\subseteq X_{i+1}$, Lemma 2 forces exactly the prescribed multiset. In particular $z\in B$. Deleting $a$ destroys representations of arbitrarily large integers, even among sums of at most $h$ terms. The same witnesses show that order $h-1$ is insufficient. This proves Theorem 5.

The infinite argument uses [State](RichBasis/Threshold/State.lean), [Limit](RichBasis/Threshold/Limit.lean) and [Minimal](RichBasis/Threshold/Minimal.lean).

## 8. Where the exponent changes

For real $\alpha$, write $P_h(\alpha)$ for the assertion that for every constant $c>0$ and every asymptotic basis $A$ of order at most $h$ satisfying $R_h(A,n)\ge c n^\alpha$ eventually, there is a minimal subbasis for at most $h$ terms.

**Corollary 6.** For every $h\ge3$, $P_h(\alpha)$ holds when $\alpha>h-2$ and fails when $\alpha<h-2$. Moreover $P_3(\alpha)$ holds if and only if $\alpha>1$.

**Proof.** Above the boundary take $\varepsilon=\alpha-(h-2)$ in Theorem 5. Below the boundary apply [Theorem 1](PROOF.md) with $f(n)=n^\alpha$. Its lower bound on distinct-term representations also holds for $R_h$. At equality for $h=3$, the example in [Theorem 4](LINEAR.md) gives failure with $c=1/1\,600\,000\,000\,000$. The exact-length variant has the same conclusions by the same examples and the exact-length conclusion of Theorem 5. The [formal corollary](RichBasis/Threshold/Boundary.lean) states the at-most version.

## 9. Why the sufficient condition has examples

Put $m=h-1$ and $d=m+2$. Let

$$
A=\{d v+b:v\ge1,\ b\in\{0,1\}\}.
$$

No sum of at most $m$ terms can be $m+1$ modulo $d$. Yet for $n\ge d^3$, write $n=d w+e$ with $0\le e<d$, and take $q=\lfloor n/d^3\rfloor$. We have $w\ge d^2 q>m^2q+mq$. Choose $m$ bits $b_i$ with sum $\min(e,m)$, and a last bit $r=e-\min(e,m)$.

For each $i=0,\ldots,m-1$ choose independently $v_i$ from the $q$ integers $i q+1,\ldots,(i+1)q$. Use $d v_i+b_i$ and complete the sum with

$$
d\left(w-\sum_i v_i\right)+r.
$$

The final quotient is greater than $mq$. The unordered set therefore recovers all $m$ choices, and all entries are distinct. Since $q\ge n/(2d^3)$, the count is at least $(n/(2d^3))^m$. This eventually exceeds $c n^{h-2+\varepsilon}$ for every $c>0$ and $0<\varepsilon<1$. The [Lean example](RichBasis/Threshold/Example.lean) includes the least-order assertion and the injection into unordered sets.

## 10. Scope and attribution

* P. Erdős and M. B. Nathanson, [*Problems and results on minimal bases in additive number theory*](https://users.renyi.hu/~p_erdos/1987-25.pdf#page=7) (1987), p. 93, pose the sufficient-function question. For fixed $h\ge3$ the positive result here uses only the total number of representations. The classical order-two logarithmic bound is stronger than our order-two specialization.
* P. Erdős, M. B. Nathanson and P. Tetali, [*Independence of solution sets and minimal asymptotic bases*](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1995-84.pdf), Acta Arithmetica 69 (1995), study additional hypotheses involving solution sets. The argument above uses a uniform estimate for an arbitrary surviving family of representations at one target. It does not require a bound on the overlap of solution sets at different targets.
* For the earlier negative answers to the logarithmic question, including the work of David Turturean and Bennet Luis Koch, and the separate issue of disjoint representations studied by George Vengrovski, see [the prior-work discussion](PROOF.md#6-scope-and-earlier-work) and [the order-three supplement](LINEAR.md#7-scope-and-attribution).

The submitting account [jackanderson123456](https://github.com/jackanderson123456) commissioned and authorized the work. OpenAI Codex devised the argument in this supplement, wrote the exposition and Lean files, and ran the checks. This is an AI-generated contribution. Mathematical review, historical priority and prize eligibility are separate matters. No independent human verification is claimed.
