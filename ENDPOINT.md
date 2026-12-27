# The critical exponent for cofinite subbases

This complements [Theorem 1](PROOF.md#1-statement). All results here allow zero in the original set. Write $R_{\le h}(A,n)$ for the number of multisets of at most $h$ elements of $A$ summing to $n$. Count once per multiset, including those with repeated entries. The empty multiset contributes only to $n=0$.

## 1. A converse at the critical scale

**Theorem 2.** Fix $h\ge3$. Suppose that for some $c>0$ and all sufficiently large $n$,

$$
R_{\le h}(A,n)\ge c n^{h-2}.
$$

There exists a basis $B\subseteq A$ of order $h$ such that $A\setminus B$ is infinite. If the lower bound holds for representations of length exactly $h$, one may require sums of length exactly $h$ in $B$, allowing repetitions.

Thus every basis whose subbases are all cofinite satisfies

$$
\liminf_{n\to\infty}\frac{R_{\le h}(A,n)}{n^{h-2}}=0 .
$$

Together with Theorem 1 this is sharp for the cofinite property. Every prescribed smaller order of growth $o(n^{h-2})$ can be exceeded eventually by arbitrarily large constant factors, even counting only distinct-term sets. Theorem 2 guarantees an infinite deletion. At order three [Theorem 4](LINEAR.md) gives an example satisfying this hypothesis with **no minimal subbasis**.

We prove a simultaneous version. For $B\subseteq A$ call an original representation of $n$ **lost** if $B$ has no representation of $n$ of the same length. Let $L_h(A,B,n)$ count such representations among the multisets of at most $h$ terms. It is the disappearance of an entire length that matters here. The number of multisets that simply contain a deleted element can be much larger.

**Theorem 3.** For every infinite $A\subseteq\mathbb N_0$ and integer $m\ge1$ there exists $B\subseteq A$, with $A\setminus B$ infinite, such that simultaneously for all $h\ge3$ and $n\ge0$,

$$
m L_h(A,B,n)\le 9(n+2)^{h-2}.
$$

In particular, whenever a family of representations of $n$ in $A$ has size strictly greater than $9(n+2)^{h-2}/m$, at least one of its lengths is available in $B$. To deduce Theorem 2, the hypothesis first implies that $A$ is infinite because a finite set has bounded sums of bounded length. Choose $m>9\cdot 3^{h-2}/c$ and use $n+2\le3n$ for $n\ge1$. Apply Theorem 3 to the full family or to the specified fixed length.

## 2. A pattern at positive upper density

Put $A_n=A\cap[0,n]$. Say that $A$ has positive upper density if some integer $c\ge1$ satisfies $n+1\le c|A_n|$ for arbitrarily large $n$.

First we show that some positive shift $d$ gives positive upper density to $A(d)=\{x\in A:x+d\in A\}$. Put $p=4c$. For $x\in A_n$ outside all $A(d)$, $1\le d\le p$, the intervals $[x,x+p-1]$ are disjoint. They lie in $[0,n+p]$. Counting the remaining $x$ by the union bound gives

$$
p|A_n|\le n+p+1+p\sum_{d=1}^p |A(d)_n|.
$$

If all the shifted intersections have zero upper density, for all sufficiently large $n$ each has size at most $(n+1)/p^2$. The right side is at most $2(n+1)+p$, whereas the left side is at least $4(n+1)$ infinitely often. This proves the shift assertion.

For any cutoff $P$ and size $w$ we can now find $x\in A$, $x>P$, and a finite $T\subseteq[0,x]$, with $0\in T$ and $|T|\ge w$, such that

$$
a,b\in T,\quad a\le b\quad\Longrightarrow\quad x+a-b\in A\cap(P,x].
$$

Use induction on $w$. The singleton $\{0\}$ works to start. Given a positive shift as above, use induction in $A(d)$, obtaining $x,T$. In $A$ use $x+d$ and $\{0\}\cup(T+d)$. For two shifted elements, the old witness lies in $A(d)$ and hence its shift by $d$ lies in $A$. For $0$ paired with $b+d$ the new witness is $x-b$, which was already in $A(d)$. This increases the size by one.

## 3. Choosing the deletions

Fix $m$. For $j=0,1,\ldots$ put $w_j=m(j+1)(j+2)$. Choose a cutoff $P_j\ge w_j(j+1)$ at least as large as all previous deletions. Choose a new $x_j\in A$ with $x_j>P_j$ as follows.

* If $A$ has zero upper density, take $x_j$ so large that $w_j|A_n|\le n+1$ for every $n\ge x_j$.
* Otherwise take $x_j,T_j$ from the pattern in Section 2 for $P_j,w_j$.

Put $B=A\setminus\{x_0,x_1,\ldots\}$. Every element of $A$ strictly between $P_j$ and $x_j$ remains in $B$.

For $n\ge x_j$ let $E_j(n)$ consist of those $a\in B\cap[0,n]$ for which $x_j+a$ has no expression as $y+z$ with $y,z\in B$. We claim

$$
w_j |E_j(n)|\le 2(n+1).
$$

This follows from the choice of $x_j$ in the zero-density case. In the other case the map $(u,a)\mapsto u+a$ on $T_j\times E_j(n)$ is injective. Indeed, if $u+a=v+b$ with $u<v$, the pattern gives $y=x_j+u-v\in A\cap(P_j,x_j)\subseteq B$. Then $x_j+b=y+a$ contradicts the definition of $E_j(n)$. All images lie in $[0,2n]$, proving the claim.

The partner list $V_j(n)$ is empty for $n<x_j$. Otherwise take $E_j(n)\cup\{x_0,\ldots,x_j\}$. Since $w_j(j+1)\le P_j<x_j$, we have

$$
w_j|V_j(n)|\le3(n+1),\qquad
m\sum_{j=0}^n |V_j(n)|\le3(n+1).
$$

The last inequality uses $1/((j+1)(j+2))=1/(j+1)-1/(j+2)$. Lean proves the finite sum bound after clearing denominators.

## 4. Counting lost multisets

Every lost multiset contains a deleted entry, say $x_j$. Because the $x_j$ are strictly increasing, $j\le x_j\le n$.

* With two or more deleted entries, take any two, allowing equal entries, and label them $x_j,x_i$ with $i\le j$. The partner $x_i$ is in $V_j(n)$.
* With one deleted entry and at least one other entry, take any other entry $a$. Every other entry belongs to $B$. If $x_j+a$ were a sum of two elements of $B$, substitution would preserve the length. Thus $a\in E_j(n)$.
* A singleton $\{x_j\}$ is charged to the partner $x_j$ as a bookkeeping choice only.

For fixed $x_j$ and partner $a$, put $k=h-3$. The singleton and the two-term multiset account for at most two possibilities. In longer representations remove the two specified entries and one more term. At most $k$ entries remain, and the sum uniquely determines the extra removed term. There are at most $(n+2)^k$ multisets with at most $k$ terms from $[0,n]$, by writing the terms in sorted order and padding to $k$ positions with a separate blank symbol. The Lean proof uses the equivalent induction of either adding a term or leaving the multiset unchanged.

Counting by all choices, with overcounting allowed, gives

$$
\begin{aligned}
m L_h(A,B,n)
&\le 3(n+2)^k\,m\sum_{j=0}^n |V_j(n)|\\
&\le 9(n+2)^k(n+1)\\
&\le 9(n+2)^{h-2}.
\end{aligned}
$$

This proves Theorem 3. The same deletion works for all the indicated $h$ and $n$.

## 5. Lean correspondence

The files [Density](RichBasis/Density.lean), [Deletion](RichBasis/Deletion.lean) and [Multisets](RichBasis/Multisets.lean) cover Sections 2, 3 and 4. In [Endpoint](RichBasis/Endpoint.lean), `Thinning.Deletion.threshold` is the loss inequality for the constructed deletion and `simultaneous_deletion` gives its family version. Theorems `critical` and `critical_distinct` give the two applications, with the second starting from distinct-term representations and concluding exact length with repetitions allowed. The intermediate result `critical_family` also permits arbitrary families of a specified length. Theorems `Robust.dips` and `sharp_cofinite` give the sharpness statement. All names are relative to `RichBasis`.
