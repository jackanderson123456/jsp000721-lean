# A subpower sufficient condition and a common minimal subbasis

27 December 2026 UTC · JSP-000721 · [Finite selection lemma](THRESHOLD.md#5-preserving-the-other-targets) · [Counterexample at a diverging multiplier](DIVERGENCE.md)

## 1. Statements

Let $A\subseteq\mathbb N_0$ and $h\ge2$. Let $R_h(A,n)$ count unordered multisets of **at most** $h$ elements of $A$ summing to $n$. Zero is permitted if present in $A$. Repeated terms are allowed. Write $r_h^*(B,n)$ for the number of sets of exactly $h$ distinct elements of $B$ summing to $n$.

We seek one $B\subseteq A\setminus\{0\}$ with both properties below.

1. For every sufficiently large $n$, we have $r_h^*(B,n)\ge1$.
2. For every $a\in B$, there are arbitrarily large $y$ with $R_h(B,y)=1$ whose only representation consists of $h$ distinct elements including $a$.

Such a $B$ has least order $h$ and is simultaneously minimal for at most $h$ terms with repetition, exactly $h$ terms with repetition, and exactly $h$ distinct terms. Indeed, removing any element destroys coverage even for the first convention, and arbitrarily large targets have no shorter representation.

**Theorem 13.** If $c>0$ and $\alpha>h-2$, then the eventual bound $R_h(A,n)\ge c n^\alpha$ implies the existence of such a $B$. For $h\ge3$ and each fixed $c>0$ this range of exponents is exact, even if one requires only a minimal subbasis for a single one of the three conventions and uses the count for that convention in the hypothesis.

**Theorem 14.** Put
$$
\beta=1-\frac{1}{h(h+2)}.
$$
There exists $K_h>0$ such that, for any $c>0$, the eventual bound
$$
R_h(A,n)\ \ge\ c n^{h-2}\exp\bigl(K_h(\log n)^\beta\bigr)
\tag{1}
$$
implies the same conclusion. The multiplier in (1) is $o(n^\varepsilon)$ for every $\varepsilon>0$.

See [the Lean statements](RichBasis/Strict/Theorem.lean) and the two earlier [fixed-power equivalences](RichBasis/Wide/Theorem.lean). Theorem 14 implies the positive part of Theorem 13. For the converse take [Theorem 11](DIVERGENCE.md). Its one example for each $h\ge3$ eventually exceeds every constant multiple of $n^{h-2}$ even for the smallest of the three counts, and contains no minimal subbasis of order $h$ for any of the conventions. This also explains the need to distinguish a sufficient rate of divergence from mere divergence. We do not determine a threshold among all subpower functions.

## 2. Two changes to the power argument

[The earlier power argument](THRESHOLD.md) preserves a basis while making $a+(h-1)z$ uniquely representable. When $h>2$, the repetitions in this sum prevent its use as a witness for the distinct-terms convention. We will replace those copies of $z$ by a separated set of $h-1$ summands. A word of bounded length records the possible uses of these summands in a competing representation, even with repetitions.

The second change concerns the range of estimates required at a single step. We will need a power estimate only for a **bounded range of auxiliary parameters**. Its exponent can be chosen anew at each step. This is how the sufficient condition drops below every positive power of $n$ times $n^{h-2}$.

Fix integers $U>2$ and $D\ge1$. Set
$$
q_i=U^{D^{i+1}}\quad(0\le i\le h),\qquad
P=q_0,\quad T=Uq_h,\quad W=T^D=U^Z,\quad Z=(1+D^{h+1})D.
$$
We require the following supply for integers $n\ge U$ and $0\le t\le T$:
$$
t^D\le n\quad\Longrightarrow\quad R_h(A,n)\ge t^6 V_n,\qquad V_n=(n+1)^{h-2}.
\tag{2}
$$
The range of $n$ is unbounded. Section 7 will obtain (2) from (1) with arbitrarily large $U$, together with the numerical conditions for the selection argument.

Let $F_R(n)$ be the family of ordered tuples of $h$ **distinct** elements of $A$ greater than $R$ with sum $n$. Under (2), whenever $n,t$ meet its requirements and $t\ge\max\{h+1,h(R+1)\}$, we have
$$
|F_R(n)|\ge t^4 V_n.
\tag{3}
$$
To see this, pad each multiset with zeros, order it and record the original length. There are at least $t^5 V_n$ ordered tuples in $A\cup\{0\}$ of length $h$ with sum $n$, since the length has at most $h+1\le t$ choices. At most $h(R+1)V_n$ tuples have a small entry, by fixing that entry and $h-2$ others. At most $h^2 V_n$ have an equal pair, since fixing all other entries determines the two equal entries. Use $t\ge3$ and $t^4+t+t^2\le t^5$. This proves (3). See [Diagonal](RichBasis/Strict/Diagonal.lean).

## 3. A separated set of special summands

At a finite step let $X\subseteq A\setminus\{0\}$ contain all elements of $A$ above $R$, and let $a\in X$. We must preserve an arbitrary initial segment. Take $U$ larger than the length of this segment and at least $a,R,h+1,h(R+1)$ and a constant depending only on $h$ specified below. Put $L=hq_h$.

There is a set $E\subseteq A$ of $h-1$ distinct elements above $L$, with sum $S$, such that any multiset of at most $h$ terms from $E$ of sum $s\le S+L$ satisfies
$$
\text{either it is exactly } E \text{ once each, or } s+L<S .
\tag{4}
$$
We may ensure $S\le b_{h-1}L$, where $b_0=0$ and
$$
b_{d+1}=b_d+(h+1)h(b_d+1).
$$

Start with the empty set. Given the current sum $S_0$, adjoin a term $z\in A$ with
$$
h(S_0+L)<z\le(h+1)h(S_0+L).
$$
Apply (3) at the upper endpoint with $R=0$ and $t=U$. Its hypotheses hold since $U^D=P\le L$. Some entry must exceed the lower endpoint. The recurrence gives the asserted size bound. A competing multiset in (4) cannot contain $z$ twice, since $z>S_0+L$. If it contains $z$ once, remove it and apply induction. If it omits $z$, its sum is at most $hS_0$, so the strict inequality follows. This proves (4).

Put $y=a+S$. All of $E$ lies in $X$ and $a\notin E$. We have $y>P$ and
$$
h(y+1)\le Uq_h=T
\tag{5}
$$
provided $U\ge h((b_{h-1}+1)h+1)$. See [Separated](RichBasis/Strict/Separated.lean) and [Setup](RichBasis/Strict/Setup.lean).

## 4. Making the prescribed representation unique

We recall the [circle test](THRESHOLD.md#3-a-single-test-on-the-circle). Fix a primitive $(h+1)$st root of unity $\xi$ and $\sigma>0$ such that
$$
h(h+1)\sigma<\min_{1\le r\le h}|1-\xi^r|.
$$
A test has an integer statistic $f(x)$, a cutoff, and its own multiplier $\lambda$ modulo a large common modulus $p$. It passes at $x$ if
$$
|\exp(2\pi i\lambda f(x)/p)-\xi|\le(h+1)\sigma.
$$
No $1\le r\le h$ values passing the same test can have their statistics sum to zero, by multiplying the phases.

Use $h$ rows and $k$ colours. A label is a row and a colour. For each word $w$ assigning a colour to every row, use these tests.

* The main test acts on the label $(j,w_j)$ in each row $j$. Its statistic is $hx-y$, with cutoff zero.
* For each omitted row, auxiliary tests act on every label outside that row whose colour occurs anywhere in $w$. One has statistic $hx-y$ and cutoff zero. The others are as follows.

Choose $0\le i<h$, $1\le r\le h$, $0\le u\le2h$ and a second word $s$ of length $h$ over $E\cup\{0\}$. Write $m(s)$ for its sum, with multiplicities. Take cutoff $q_{i+1}$ and statistic
$$
r\lfloor x/q_i\rfloor-b,\qquad
b=\max\{0,\lfloor (y-m(s))/q_i\rfloor-u\}.
\tag{6}
$$
The value of $b$ is zero if $m(s)>y$. The alphabet has exactly $h$ letters, so the number $M$ of test kinds per colour word, counting omitted rows, depends only on $h$.

Call $x$ allowed if some label passes all tests acting on it with cutoff at most $x$. Retain in $X$ precisely the elements which are at most $P$, belong to $E$, exceed $y$, or are allowed. Call the new set $X'$.

**Uniqueness.** Whatever the multipliers, the only representation of $y$ in $X'$ by at most $h$ terms is $\{a\}\cup E$.

Pad a competing representation by zeros to length $h$. If all entries are allowed, select passing labels. If their rows cover every row, use the main test with these colours in row order. Otherwise use the unrounded auxiliary test omitting a missing row, with a word listing the colours. The $h$ statistics sum to zero, which is impossible.

Now record the terms in $E$ in their positions in $s$, using zero elsewhere. Their sum $m(s)$ is at most $y\le S+L$. If they are exactly $E$ once each, the remaining entry has to be $a$. Otherwise (4) gives $y-m(s)>L=h q_h$. For $0\le i\le h$, let $I_i$ be the positions outside $E$ whose entries exceed $q_i$. These sets are nonempty. All entries there must be allowed since they are above $P$, at most $y$, and outside $E$. Each $I_i$ is thus proper. They decrease, so $I_i=I_{i+1}$ for some $i<h$. With $r=|I_i|$,
$$
\sum_{j\in I_i}\lfloor x_j/q_i\rfloor
=\lfloor(y-m(s))/q_i\rfloor-u
$$
for some $0\le u\le2h$. Indeed the omitted entries outside $E$ are at most $q_i$ each and the selected remainders are smaller than $q_i$ each. Choose successful labels at these $r<h$ positions and a colour word containing all their colours. An omitted row exists. All $r$ entries exceed the cutoff in (6) since $I_i=I_{i+1}$. Their statistics in that auxiliary test sum to zero. This contradiction proves uniqueness, since $a$ and $E$ are retained. See [Word](RichBasis/Strict/Word.lean), [Force](RichBasis/Strict/Force.lean) and [Locked](RichBasis/Strict/Locked.lean).

## 5. Keeping every other target covered

We use [Lemma 3 and its proof](THRESHOLD.md#5-preserving-the-other-targets) for the targets $P<n<W$ different from $y$, with the candidate families $F_R(n)$ from (3). Let $A_h,C_h$ be the constants of [Lemma 1](THRESHOLD.md#3-a-single-test-on-the-circle), $G=1+1/(2A_1)$ and $J_0=h^2 k^{h-1}$. Suppose $k,H$ are positive integers satisfying
$$
A_h^{M J_0}\le U,\qquad k^h C_h\le U,
\tag{7}
$$
$$
2U^Z 2^{M k^h}<U^H,\qquad 2U^Z 2^{H J_0}<G^{k^h}.
\tag{8}
$$
We explain why the lemma still applies and why these inequalities suffice.

For any active test of scale $Q$ at $n$, meaning its cutoff is at most $n$, we need
$$
|F_R(n)|\ge A_h^{M J_0}\, U k^h C_h Q V_n .
$$
For an unrounded test take $Q=1$ and $t=U$. For (6) take $Q=t=q_i$. In either case $U\le t\le T$, $t^D\le n$ and $Q\le t$. Thus (3) and (7) imply the estimate. There are at most $U^Z$ targets, so (8) covers both bounds for the potential in Lemma 3.

For clarity, the argument of that lemma uses only the following facts about the tests and tuples. The main test has the same statistic as before, and its sum at $n$ is the nonzero integer $h(n-y)$. Every auxiliary test omits a row and has statistic $r\lfloor x/Q\rfloor-b$ for a fixed positive $r$ and fixed $b$. A colour pattern for the tuple can interact with at most $M J_0$ tests, since any common colour fixes a letter after a pair of positions is chosen. The fiber estimate in Lemma 1 only uses the fixed sum of the tuples and the free position. It holds for any subfamily, including tuples with distinct entries. The lemma therefore yields a single choice of multipliers for which every target in the indicated range has an allowed tuple in $F_R(n)$. Its entries belong to $X$ because they exceed $R$.

For $n\ge W$ apply (3) with $R$ replaced by $y$ and $t=T$, using (5). Every entry of the resulting tuple exceeds $y$ and is retained. For $n\le P$ all earlier representations survive. Section 4 covers $y$ itself by distinct terms. This proves that the step preserves coverage by distinct terms at every required target. It changes only finitely many elements. See [Select](RichBasis/Threshold/Select.lean), [Setup](RichBasis/Strict/Setup.lean) and [Pass](RichBasis/Strict/Pass.lean).

## 6. Passing to a common minimal subbasis

Suppose (2), (7) and (8) hold together for arbitrarily large $U$. Apply (3) once with $R=0$ and $t=U$. It gives an initial threshold $n_0$ above which $A\setminus\{0\}$ always represents by $h$ distinct terms. Keep this threshold throughout.

Start with that positive set and schedule each natural number $a$ infinitely often. At step $i$ skip an absent $a$. Otherwise use Sections 3–5 with $U$ large enough also to protect every element at most $i$. The current set still contains the entire tail of $A$, so there is always a finite $R$ to use. Each successful step produces $y>P\ge i$ with a unique representation of the prescribed kind.

Take the intersection $B$ of the decreasing sets. For every $n\ge n_0$, a distinct representation at stage $n$ survives forever, since every entry is at most $n$. Each $a\in B$ is addressed at arbitrarily late stages. For the associated $y\ge n_0$, coverage in $B$ ensures a representation survives, and uniqueness at the earlier step forces it to be the one containing $a$. This proves both properties in Section 1. See [State](RichBasis/Strict/State.lean), [Limit](RichBasis/Strict/Limit.lean) and [Theorem](RichBasis/Strict/Theorem.lean).

## 7. Choosing the scales and proving the subpower estimate

Here all constants will depend only on $h$. Choose an integer $d\ge1$ such that $G^{d^h}\ge2^4$. Let $b$ be an arbitrarily large positive integer and set
$$
D=b^h,\qquad X_0=b^{h+2},\qquad N=K X_0^{h-1},\qquad
U=2^{N^h},\qquad k=dX_0 N,\qquad H=(3+M d^h)X_0^h .
$$
The integer $K$ is fixed sufficiently large independently of $b$. We have
$$
X_0^h=D^{h+2},\qquad Z\le2X_0^h,\qquad
J_0=h^2d^{h-1}X_0^{h-1}N^{h-1}.
$$
Since $X_0^{h-1}=N/K$, we can make $M J_0\log_2 A_h\le N^h$ and $H J_0\le X_0^h N^h$ by increasing $K$. Also $X_0\le N$, and for large $K$,
$$
k^h C_h\le (N^h)^3\le 2^{N^h}.
$$
This proves (7). The first left side in (8) is at most $2U^{(2+Md^h)X_0^h}<U^H$. The second is at most
$$
2U^{3X_0^h}<U^{4X_0^h}\le G^{k^h}.
$$
This proves (8).

Put $s=h(h+2)-1$ and $B_0=2K^h$. The essential saving comes from bounding $T$, the largest value of $t$ we will ever use at this step. We have
$$
\log T\le\log_2 T=N^h(1+D^{h+1})\le B_0 D^s,
$$
since $(h+2)(h-1)+(h+1)=s$. Now $1\le t\le T$ and $t^D\le n$ imply, for $x=\log t$,
$$
x^{s+1}\le B_0(Dx)^s\le B_0(\log n)^s .
$$
Taking roots and using $B_0\ge1$ gives $x\le B_0(\log n)^\beta$ with $\beta=s/(s+1)$. In particular,
$$
t^6\le t^7\le\exp\bigl(7B_0(\log n)^\beta\bigr).
$$
Take $K_h=7B_0+1$. For all sufficiently large $n$ we have $c\exp((\log n)^\beta)\ge 2^{h-2}$. Thus (1) implies (2) for all $n\ge U$ as soon as $U$ exceeds this threshold and the one in (1). The case $t=0$ is immediate. All parameters can be chosen with $U$ arbitrarily large, as required.

Finally $\beta<1$ implies $K_h(\log n)^\beta-\varepsilon\log n\to-\infty$ for every $\varepsilon>0$. This proves the little-oh assertion and completes the proof of Theorems 13 and 14. $\square$

The estimates are in [Scale](RichBasis/Strict/Scale.lean), [Tune](RichBasis/Strict/Tune.lean), [Tilt](RichBasis/Strict/Tilt.lean), [Growth](RichBasis/Strict/Growth.lean) and [Slow](RichBasis/Strict/Slow.lean). The power case also has a direct formal proof with fixed $D$ via [Power](RichBasis/Threshold/Power.lean) and [Setup](RichBasis/Strict/Setup.lean).

## 8. Context and contributions

See [the earlier discussion of the sufficient-function question](THRESHOLD.md#10-scope-and-attribution), the [examples of least order](THRESHOLD.md#9-why-the-sufficient-condition-has-examples) and the [counterexample with a diverging multiplier](DIVERGENCE.md). The earlier examples with any fixed positive power surplus below one also show that (1) is attainable by sets of least order $h$.

The submitting GitHub account directed and authorized this project. OpenAI Codex developed the argument, wrote the exposition and Lean sources, and performed the checks. No independent human review, mathematical priority or prize eligibility is claimed.
