# Many representations and unavoidable summands in higher order additive bases

A quantitative result for [Erdős problem 870](https://www.erdosproblems.com/870) and [JSP-000721](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md).

## 1. Statement

Let $h\ge 3$ be an integer. Write $r_h^*(A,n)$ for the number of **sets of $h$ distinct elements** of $A$ with sum $n$. We say that $B$ is a basis of order $h$ if every sufficiently large integer is the sum of at most $h$ of its elements, with repetitions allowed. Minimality means that deleting any one element destroys the basis property.

**Theorem 1.** Given any real function $f$ on the nonnegative integers with $f(n)=o(n^{h-2})$, there is a set $A$ of positive integers with the following properties.

1. For every $B\subseteq A$ with $A\setminus B$ finite, and every $c>0$, we have $r_h^*(B,n)\ge c|f(n)|$ for all sufficiently large $n$. Such a $B$ is a basis even with exactly $h$ distinct summands.
2. If $B\subseteq A$ is a basis of order $h$, then $A\setminus B$ is finite.
3. The least order of $A$ is $h$. There is no minimal subbasis of order $h$ under any of the three conventions of at most $h$ terms, exactly $h$ terms, or exactly $h$ distinct terms.

The set may depend on $h$ and $f$. The starting point may also depend on $B$ and $c$. In particular, take $f(n)=\log n$ for $n\ge 1$. One set defeats every proposed logarithmic constant, even if we use the smaller count $r_h^*$ in the hypothesis. The result concerns total counts. Different representations may have a common summand.

The [converse and sharpness proof](ENDPOINT.md) shows that $n^{h-2}$ is the critical power for property 2. We prove the following integer version of the construction. Put $k=h-2\ge 1$. Given **any** $g\colon\mathbb N\to\mathbb N$ tending to infinity, the set can be chosen to satisfy

$$
n^k\le g(n)\,r_{k+2}^*(B,n)
$$

eventually for each cofinite $B\subseteq A$, together with properties 2 and 3. Here cofinite always means relative to $A$.

## 2. One test per block

Start by accepting the integers $1,\ldots,5$ and excluding zero. The successive blocks test $s=5,6,7,\ldots$. At the start of a block all membership decisions through $P$ have been made, with $P\ge s$. Its last integer $Y$ becomes the next value of $P$.

Let $C=100(k+2)^3$, and take

$$
\begin{aligned}
M &= C(P+1)+10, & D &= CMQ, & L &= CD,\\
B_0 &= 2L+48(k-1)D+9D, & H &= B_0+48D, & J &= (k+2)MQ,\\
Y+1 &= kH+2L+D &= (k+1)B_0+40D .
\end{aligned}
$$

Here $B_0$ is the left endpoint called `B` in the Lean block. The positive integer $Q$ is still free. The quantities $D,L,B_0,H$ are multiples of $M$. Also $kJ\le D$, $H+2D\le 3L$ and $Y>H$.

Let $F=C(3k+3)C^2M$. Then $C(Y+1)\le FQ$. Since $F$ is independent of $Q$, choose $Q$ large enough that $g(n)\ge F^k$ whenever $n\ge D$. This choice uses only convergence to infinity.

For $P<x\le Y$, accept exactly the integers in the following three rows, with residues taken modulo $M$.

| Row | Interval | Allowed residues |
| --- | --- | --- |
| Low | $(P,L]$ | All except $M-1$, also excluding $s$ if $s$ was accepted |
| Left | $[B_0,B_0+J]$ | $0$ |
| Right | $[B_0+32D,H]$ | $0$ and $M-1-s$ |

This rule is well founded since $s\le P$. The endpoints strictly increase. In the next block every integer in $(Y,C(Y+1)]$ is accepted. Each lies below the next forbidden residue $M_{\rm next}-1$, and above the next tested integer.

## 3. Why the target forces the tested element

Suppose $s\in A$. Consider any representation of $Y$ by at most $k+2$ elements of $A$, with repetitions allowed. Count elements of the two high rows with multiplicity.

* If at most $k$ terms are high, the sum is at most $kH+2L=Y+1-D<Y$.
* If all $k+2$ terms are high, the sum is at least $(k+2)B_0>Y$.

There must be $k+1$ high terms. At most one of them lies in the right row, since two would raise the sum to at least $(k+1)B_0+64D$. The sum of the high terms is therefore congruent to $0$ or $M-1-s$. The possible remaining low term, interpreted as zero if absent, cannot have residue $M-1$. This holds for the old prefix since $P<M-1$.

As $Y\equiv M-1\pmod M$, the remaining term must have residue $s$. The only possibility is the old element $s$. In particular, it is present and all $h$ terms are used. The proof uses only the prefix through $Y$, since all summands are positive.

## 4. Counting without permutations

For each of $k$ labelled slots we produce $q$ choices in its own range. Two further terms will complete the sum. They will be distinct from each other and outside **all** slot ranges. Thus the resulting set of $k+2$ elements recovers the choice in each slot and there are at least $q^k$ different sets.

Label the choice $v$ in slot $i$ by $\ell=iq+v$, for $0\le i<k$ and $0\le v<q$. We will always keep the smallest summand at least $s$.

Call a residue good if it is neither $s$ nor $M-1$. In three consecutive integers at most one fails this test, because $5\le s\le M-10$. We use two consequences.

* In two consecutive integers at least one has a good residue.
* If $z\ge 10$, we can split $2t+z$ as $a+c$ with $t\le a<c\le t+z$, both residues good. Try $a=t+e$ and $c=t+z-e$ for $e=0,1,2$. Each test excludes at most one choice.

### 4.1. Below the central interval

Use $j$ right slots and $k-j$ low slots, and set $d=k-j+2$. Consider

$$
jH+T\le n\le jH+dL-T .
$$

We use this with the following parameters.

| Range | $j$ | $T$ | $q$ | $U$ | $W$ |
| --- | --- | --- | --- | --- | --- |
| $C(P+1)\le n\le D$ | $0$ | $n$ | $\lfloor n/C\rfloor$ | $q$ | $12(k+2)q$ |
| $D\le n\le kH+2L-D$ | $0,\ldots,k$ | $D$ | $Q$ | $MQ$ | $J$ |

In the first row $2n\le(k+2)L$. In the second row the intervals cover the stated range because, for $j<k$, $d\ge3$ and $H+2D\le3L$.

In both rows $P<U$, $CU\le T$ and $12(k+2)q\le W\le12(k+2)U$. In particular,

$$
(k+2)(P+W+1)\le T,\qquad (k+2)(kW+k+2)\le T.
$$

To see this, bound $P+1$ and $1$ by $U$ and use $C=100(k+2)^3$. Set $t=\lfloor(n-jH)/d\rfloor$. Dividing the two band inequalities by $d$ gives $P+W<t$ and $t+kW+k+2\le L$.

In a right slot take $H-M(\ell+1)$. It lies in the right row since its deficit from $H$ is between $10$ and $J\le D$. In a low slot choose a good integer from the pair

$$
t-(2\ell+12),\qquad t-(2\ell+12)+1 .
$$

Both lie strictly above $P$. Their deficits from $t$ are between $10$ and $W$. Distinct labels give disjoint choices within each row.

The amount still needed is $2t+z$, where $z$ is the sum of the $k$ deficits plus the division remainder. Hence $10\le z\le kW+k+2$. The two good summands from the splitting rule lie in $[t,L]$. All free low terms are below $t$ and all right terms are above $L$. This proves the count.

### 4.2. The central interval

Suppose $Y-3D\le n\le Y+4D$. Take $q=Q$ and all $k$ free terms from the left row, using $B_0+M(\ell+1)$. Their sum $u$ is a multiple of $M$ between $kB_0$ and $kB_0+D$.

Choose residue $r=n\bmod M$ unless it equals $M-1$, in which case take $r=s$. We can choose $v\in A$ with residue $r$ and $s\le v\le2M$. Use $s$ when $r=s$ and $s\in A$, and $M+r$ otherwise. The last term $w=n-u-v$ has residue $0$ or $M-1-s$. The identity $Y+1=(k+1)B_0+40D$ and $100M\le D$ give

$$
B_0+32D\le w\le H .
$$

Thus $w$ is in the right row. The two completing terms lie on opposite sides of all free choices. This covers the target whether or not the tested integer belongs to $A$.

### 4.3. The tail

For $Y+4D\le n\le C(Y+1)$ take $q=Q$ and the free low multiples $M(\ell+1)$, all at most $J$. Choose one more low multiple $J+M$. These terms exceed $P$, have good residue zero, and have sum at most $kJ+J+M<4D$. The last term therefore belongs to the unrestricted interval $(Y,C(Y+1)]$. All the ranges are disjoint as required.

## 5. Passing to the infinite set

The preceding intervals overlap and cover $[C(P+1),C(Y+1)]$. The next block starts its counting interval at the same right endpoint. For a cofinite $B\subseteq A$, eventually $s$ exceeds every removed element. Thus all the counted sets in those blocks are contained in $B$.

In the early range $n\le2Cq$, and eventually $g(n)\ge(2C)^k$. In the other ranges $n\le FQ$ and $g(n)\ge F^k$. This yields the asserted integer inequality on every sufficiently large $n$. Its left side is positive, so $B$ is a basis even under the distinct-term convention.

Conversely, any subbasis in the weakest convention must represent all sufficiently late targets. Section 3 forces it to contain every sufficiently large $s\in A$. Thus the subbases are precisely the cofinite subsets. Removing any one further element preserves the basis property. Also there are arbitrarily large accepted $s$ by the unrestricted intervals, and the corresponding targets require all $h$ summands. This gives the least order.

Finally choose $g(n)$ to be the largest integer $a\in[0,n]$ with $a^2|f(n)|\le n^k$. Every fixed integer eventually qualifies, so $g(n)\to\infty$. For large $n$,

$$
g(n)^2|f(n)|\le n^k\le g(n)\,r_h^*(B,n).
$$

Cancel $g(n)>0$ and use $g(n)\ge c$ eventually. This proves Theorem 1.

## 6. Scope and earlier work

The logarithmic question already had negative answers. Our contribution is the quantitative construction in Theorem 1 and its Lean proof. We make no claim to have supplied the first counterexample or the first Lean solution of problem 870.

* [David C. Turturean, paper and Lean proof](https://github.com/davidturturean/erdos-870/tree/a732dee4fbbef41e8a300aef264a3bc1bf505862) gave a negative answer for total counts.
* [Bennet Luis Koch, Theorem 1, version 2.0](https://doi.org/10.5281/zenodo.24667305) obtains a lower bound $n^\gamma$ for any fixed $0<\gamma<1/(h-1)$ and characterizes the subbases as cofinite. See also the [problem and literature review](https://erdosproblems.ai/wiki/problems/additive_bases/E0870).
* [George Vengrovski](https://hexagonmath.org/2612.06338v1) obtains growing numbers of **pairwise disjoint** representations. That is a separate condition. Our test integers have a common required summand whenever $s\in A$. We used his paper as a reference for the earlier work and for the idea of separated rows around a forced target.
* The mechanism of assigning later integers to require old elements has earlier precedents, including Erdős and Nathanson as discussed in the above papers. Here each block uses one old test, two exceptional residues, and two high intervals. Enlarging the block after fixing its modulus permits an arbitrary divergent loss.

The question in the [problem list, number 870](https://www.erdosproblems.com/870) asks about a logarithmic lower bound for at most $h$ summands. The broader catalog wording should be read with that source. Theorem 1 does not classify all possible sufficient growth conditions for minimality.
