# Linear growth without a minimal subbasis of order three

**Supplement to the proof of Erdős problem 870, 27 December 2026**

[Lean statement](RichBasis/Linear/Theorem.lean) · [Definitions](RichBasis/Linear/Core.lean) · [Finite checks](RichBasis/Linear/Tables.lean) · [Build instructions](README.md#reproduce)

## 1. Statement

Let $r_3^*(A,n)$ count three-element subsets of $A$ with sum $n$. Let $R_3(A,n)$ count multisets of **at most** three elements with sum $n$, repetitions allowed. A basis represents every sufficiently large integer. A minimal basis has no proper subset that is a basis of the same order.

**Theorem 4.** There exists a set $A$ of positive integers, of least order three, with all the following properties.

* $A$ contains the two complete progressions $208+377i$ and $354+377i$, $i\ge0$.
* For every sufficiently large $n$,

$$
n\ \le\ 1\,600\,000\,000\,000\,r_3^*(A,n).
$$

* For infinitely many $n$, $R_3(A,n)\le\lfloor n/2\rfloor+1$.
* Some order-three subbasis omits infinitely many elements of $A$.
* **No order-three subbasis is minimal.** This holds both for at most three terms and for exactly three terms, allowing repetition in the definition of a basis.

The lower bound counts only representations with distinct summands. The last assertion does not address minimality when all representations of the subbasis are required to have distinct summands.

The [earlier construction](PROOF.md) works for every $h\ge3$ and any prescribed growth $o(n^{h-2})$. It forces each subbasis to omit at most finitely many elements. The [deletion theorem](ENDPOINT.md) shows that this last property is impossible at a fixed positive multiple of $n^{h-2}$. At $h=3$ the new example attains a linear lower bound by concentrating the finite-deletion obstruction on just **one sequence**. Many elements outside it can be discarded.

### A stronger deletion statement

Write $p_j$ for the sequence defined below. Every subbasis $B\subseteq A$ of order three contains all but finitely many $p_j$. For the at-most convention and any set $I$ of indices,

$$
 B\setminus\{p_j:j\in I\}\text{ is a basis of order three}
 \quad\Longleftrightarrow\quad I\text{ is finite}.
$$

See §6 and [Linear.pin_criterion](RichBasis/Linear/Minimal.lean). In particular, every such subbasis contains infinitely many elements which are individually dispensable.

## 2. Construction

The two coordinates of a summand $x$ are its label $\tau(x)=(x+7)\bmod 29$ and its colour $\nu(x)=x\bmod13$. For targets of two or three terms use

$$
 \tau_2(n)=(n+14)\bmod29,\qquad
 \tau_3(n)=(n+21)\bmod29.
$$

Both coordinates add when the lengths add. The colour needs no shift. Each prescribed label and colour specifies one progression modulo $377=29\cdot13$.

Use scales $S_j=37\,700\,000\,000\cdot10\,000^j$ for $j=0,1,\ldots$. At scale $S=S_j$ write $[u,v]S$ for $[uS,vS]\cap\mathbb Z$. Set

$$
 p_j=450S_j+114,\qquad N_j=3000S_j+361.
$$

We have $(\tau(p_j),\nu(p_j))=(5,10)$ and $(\tau_3(N_j),\nu(N_j))=(5,10)$.

In the following table take **all positive** integers satisfying their row. Each set of intervals is a union over all scales.

| Label | Colour | Allowed values |
| --- | --- | --- |
| 0 | variable | The set $E$ described below |
| 1 | 0 | $[960,1040]S$ or $[1960,2040]S$ |
| 3 | 0 | $286$ |
| 5 | 10 | All $p_j$ |
| 7 | 0 | $377$ |
| 9 | 6 | $292$ |
| 10 | 9 | $61$ |
| 12 | 0 | All in this progression |
| 13 | 3 | All in this progression |
| 15 | 0 | $182$ |

The row $E$ has label zero. Impose these additional conditions, taking the union of the following three possibilities over all scales.

1. In $[1,1480]S$ allow every colour, except that $[1100,1300]S$ excludes colour zero.
2. In $[1750,1850]S$ allow colour zero only.
3. In $[3020,5\,000\,000]S$ allow every colour.

Denote the label set by $T=\{0,1,3,5,7,9,10,12,13,15\}$ and put $W=\{1,12,13\}$, $C=\{3,7,9,10,15\}$ and $H=\{3,7,9\}$. Write $v_t$ for the fixed colour of each nonzero label and $a_t$ for the singleton in row $t\in C$.

We temporarily permit $0$ to pad a short representation. Its coordinates are $(7,0)$. Thus row 7 may contain either or both of $0,377$ in a padded subbasis. All other singleton rows are unchanged. The construction of $A$ and the lower bound use only positive integers.

## 3. Counting representations

For $n\ge400S_1$ choose $j\ge1$ with $400S_j\le n\le4\,000\,000S_j$. The successive intervals meet. Put $S=S_j$.

**Counting observation.** Fix $a\in A$ and put $m=n-a$. It suffices to find a closed interval of length at least $S/200$ and one label and colour such that every $x$ in that progression in the interval has $x,m-x\in A$. It contains at least $q=\lfloor S/100\,000\rfloor$ choices, since the step is $377$. A coincidence among $a,x,m-x$ can exclude at most the three choices $a,m-a,m/2$. Every other choice lies in the union of the supports of the three-element sets counted by $r_3^*$. Hence

$$
 q\le 3r_3^*(A,n)+3,\qquad S\le400\,000r_3^*(A,n).
$$

The lower bound on $S$ absorbs the rounding and the additive constant. Multiplying the second estimate by $4\,000\,000$ proves the advertised bound. See [Progression.lean](RichBasis/Linear/Progression.lean).

### 3.1. Two terms from E

Suppose $\tau_2(m)=0$ and $300S\le m\le4\,000\,000S$. Choose $\tau(x)=0$, so $m-x$ has label zero as well. The following choices give the counting observation except possibly when $2940S<m<3060S$ and $\nu(m)=0$.

* For $m\le2940S$, use $[\lfloor m/2\rfloor,\lfloor m/2\rfloor+S]$ and any colour different from $0$ and $\nu(m)$. Both terms have nonzero colour and belong to $[1,1480]S$.
* For $m\ge3060S$, use $[10,20]S$, colour zero. The complement is in $[3020,5\,000\,000]S$.
* In the intervening range with $\nu(m)\ne0$, use $[1790,1810]S$, colour zero. The low complement has nonzero colour.

### 3.2. One term of label w and one from E

Suppose $\tau_2(m)=w\in W$ and $390S\le m\le4\,000\,000S$. Choose $x$ in row $w$ with colour $v_w$. Its complement has label zero. Use the previous scale $S'=S/10\,000$ as well as $S$.

| Range of $m/S$ | Interval for $x$ |
| --- | --- |
| $[390,1080]$ | $[960,1040]S'$ |
| $[1080,2070]$ | $[1000,1002]S$ |
| $[2070,3080]$ | $[2000,2002]S$ |
| $[3080,4\,000\,000]$ | $[960,1040]S'$ |

The smallest length is $80S'=0.008S$. In the first three ranges the complement lies between $S$ and $1100S$ with strict upper inequality. In the last it lies in the unrestricted high interval. These strips are valid even for the restricted row 1.

### 3.3. Covering the labels

A finite check gives all residues modulo 29 in $\{0,5\}\cup H\cup(W+T)$. All sums needed for $W+T$ are ordinary sums at most 28. Every label $t\in T$ occurs at some $a\le2000S_0\le S$. Write $r=\tau_3(n)$.

* If $r=w+t$ with $w\in W$, fix such a small $a$ of label $t$ and use §3.2.
* If $r=0$, take $a$ of label zero in $[1,2]S_0$ with colour different from $\nu(n)$. Use §3.1.
* If $r=5$, take $a=p_0$ when $n\le2940S$ or $n\ge3061S$. Otherwise take $a=p_j$. In each case $m=n-a$ is in a good range of §3.1.
* If $r\in H$, try $a=a_r$ and §3.1. The only outstanding case has $2940S\le n\le3061S$ and $\nu(n)=v_r$. Use the following triples of labels.

| $r$ | Labels $(u,w,w)$ | Colour sum modulo 13 |
| --- | --- | --- |
| 3 | $1,1,1$ | 0 |
| 7 | $12,12,12$ | 0 |
| 9 | $12,13,13$ | 6 |

For the last case take $a$ from row $u$ between $1000S$ and $1000S+754$. Take $x$ of row $w$ in $[\lfloor m/2\rfloor,\lfloor m/2\rfloor+S]$. The congruences put $m-x$ in the required progression, and all three terms are within $[960,1040]S$. This completes the lower bound. The formal interval checks are in [PairCount.lean](RichBasis/Linear/PairCount.lean) and [TripleCount.lean](RichBasis/Linear/TripleCount.lean).

## 4. A missing pair forces each late pin

There is no sum of two terms from $E$ with colour zero in $[2990,3010]S$. For a term at most $3010S$, earlier scales contribute at most $500S$, later scales contribute nothing, and the current scale contributes either a low term at most $1480S$ or a term in $[1750,1850]S$. Two low terms are too small and two high terms too large. A mixed pair requires its low term to be in $[1140,1260]S$ with colour zero. That colour was excluded.

At $(\tau_3,\nu)=(5,10)$ every triple contains a term of label 5. This is one of the finite checks in §5. The residual label is zero, whose sole pair of labels from $T$ is $0,0$. Thus any representation of $N_j$ must have the form $p_i+e+e'$ with $e,e'\in E$. Padding by zero is impossible. Future pins exceed $N_j$, and for $i<j$, $N_j-p_i$ has colour zero in the missing interval. Hence $i=j$.

In particular every subbasis must contain all late $p_j$, and the set has least order three. A representation of $N_j$ is determined by the smaller of the two remaining terms, so even allowing repetitions the total count is at most $\lfloor(N_j-p_j)/2\rfloor+1$. In the formalization [Geometry.lean](RichBasis/Linear/Geometry.lean) excludes the wrong scales, [Forced.lean](RichBasis/Linear/Forced.lean) forces the pin, and [Theorem.lean](RichBasis/Linear/Theorem.lean) bounds the full multiset count.

## 5. Forcing pairs in an arbitrary subbasis

Let $B$ be any subset of $A\cup\{0\}$ which represents every sufficiently large target by three terms. For an ordinary at-most-three subbasis take its union with $\{0\}$ here. For the exact convention take it as it stands.

The next table lists a label $w$ desired for a pair of sum $m$, and two possible translations. Each translates $m$ to $a_c+m$. A column headed $D_c$ lists exceptional **pair colours**, measured before the translation.

| $w$ | First $c$ | $D_c$ | Second $c$ | $D_c$ |
| --- | --- | --- | --- | --- |
| 0 | 3 | $0,3,5,9,10$ | 9 | $0,4,6,7$ |
| 1 | 3 | $0,6,8,12$ | 10 | $1,4,7,10,11$ |
| 12 | 9 | $4,7,10,12$ | 15 | $0,3,5,6$ |
| 13 | 10 | $0,1,4,7,10$ | 15 | $3,6,8,9$ |

For each translation, any triple representing $a_c+m$ must contain the term $a_c$ unless $\nu(m)\in D_c$. Here $c$ is never 7, so its label has just one possible value even after padding.

### How to check the tables

If one label in a triple is zero, the other two labels sum to $w+c$ modulo 29. Among unordered pairs of labels from $T$, the sole possibility in each column is $\{w,c\}$, with multiplicities understood. For triples without zero labels the entries are obtained by the finite rule

$$
 D_c=\{(v_i+v_k+v_l-v_c)\bmod13:
 i,k,l\in T\setminus\{0,c\},\quad i+k+l\equiv w+c\pmod {29}\}.
$$

For example, for $w=0,c=3$ the triples avoiding 3 and 0 are $(1,1,1)$, $(5,12,15)$, $(7,10,15)$, $(7,12,13)$, $(9,10,13)$ and $(10,10,12)$, up to permutation. Only the first has colour zero. The exceptional sets in the last three rows are disjoint. In the first row their intersection is $\{0\}$.

Three other short checks are useful.

1. A triple with coordinates $(5,10)$ contains label 5. A triple with coordinates $(r,v_r)$ for $r\in H$ avoids label 5.
2. At total colour 1 the following target labels force the indicated labels.

| Target label | Required labels |
| --- | --- |
| 4 | 1 and 3 |
| 21 | 12 and 9 |
| 23 | 13 and 10 |
| 27 | 15 |
| 7 | 7 |

3. If a pair has label in $\{0\}\cup W$ and contains label 5, its other label must be 7. If its label is zero then both terms have label zero.

These statements can be checked by enumerating the labels from the table in §2. If a zero label occurs in a triple, allow every total colour and put the zero label first. Otherwise sum the three fixed colours. [Tables.lean](RichBasis/Linear/Tables.lean) verifies these cases by kernel reduction, with $10^2\cdot13$ and $9^3$ entries respectively. [Pairs.lean](RichBasis/Linear/Pairs.lean) justifies the reordering and the deductions below.

### Consequences for B

For every sufficiently large $m$ with $\tau_2(m)\in W$, at least one of the two translations must use its translating term. Removing that term gives a pair from $B$ of sum $m$. For $\tau_2(m)=0$, this also holds unless $\nu(m)=0$ and

$$
 m+286=x+y+z
$$

for three numbers in the union of the two bands for label 1. Call $m$ **blocked** if this last equation holds with band membership alone. Indeed, if $\nu(m)=0$ the only way to avoid the translating term in row $c=3$ uses three labels 1.

There is at least one term in $B$ of each label. For nonzero labels other than 5 use the colour-1 checks and arbitrarily large targets with the indicated coordinates. For label 5 use §4. For label 0 we need a little more. For each colour $b$, choose a large $m$ with pair label zero and colour outside $\{0,2b\bmod13\}$. Its forced pair consists of two terms of label zero, at least one of which has colour different from $b$.

## 6. Removing the initial pins

Fix an arbitrary cutoff $L$ and discard all elements in $B$ of label 5 smaller than $L$. Call the remaining set $B'$. The large pairs just proved still exist in $B'$. A lost pair would have used a discarded pin and a term of label 7, hence its sum would be less than $L+377$.

The set $B'$ still has all the representatives at the end of §5. Fix one per label and one of label zero with a different colour for each possible target colour. These are finitely many fixed terms. Take $n$ large enough that subtracting any of them leaves an integer beyond all the pair thresholds. Again write $r=\tau_3(n)$.

* For $r=w+t\in W+T$, subtract the fixed term of label $t$ and use the forced pair of label $w$.
* For $r=0$, subtract a fixed term of label zero and different colour, so the remaining pair has nonzero colour.
* For $r\in H$ with $\nu(n)\ne v_r$, subtract the fixed term of label $r$ and use a pair of nonzero colour. If $\nu(n)=v_r$, the original representation in $B$ avoids label 5 by §5, so it survives intact. This step also works when the fixed term of label 7 is zero.
* For $r=5$, let $p$ be the fixed surviving pin. If $n-p$ is not blocked, its pair exists. The blocked case requires the following shift.

### Escaping a blocked remainder

Choose $S=S_j$ with $400S\le n\le4\,000\,000S$. As $n$ tends to infinity, so does $S$, so assume $p\le S$, $p_j\in B'$ and $S$ beyond the pair thresholds. Every blocked $m\le4\,000\,000S$ satisfies

$$
 |m-1000kS|\le121S\qquad\text{for some integer }k\ge0.
$$

Indeed, each of the three summands is at most $m+286\le5\,000\,000S$. Later scales are impossible. Earlier scales contribute at most $2040S/10\,000$, and terms of the current scale are within $40S$ of $1000S$ or $2000S$. Sum these errors and include the translation by 286.

If $n-p$ is blocked, $k\ge1$ since $n-p\ge399S$. Consequently $n-p_j\ge S$. The two remainders differ by $450S+114-p$, strictly between $448S$ and $452S$. Two blocked numbers at this scale differ either by at most $242S$ or by at least $758S$. Thus $n-p_j$ is unblocked. It has pair label zero and its pair exists in $B'$. Adding $p_j$ completes the representation.

This proves that $B'$ still represents every sufficiently large integer. The proof uses no uniform threshold across subbases. Removing the padding zero from a sum gives a representation of length at most three. In the exact convention we never added the padding zero. Since each subbasis must contain all late pins, deleting any one of those pins is possible by taking $L$ just above it and restoring the other discarded terms. This proves nonminimality in both conventions. The same argument permits any finite list of deletions of pins. Deleting an infinite list violates §4.

Finally, [Theorem 2](ENDPOINT.md) applies to the linear lower bound and supplies a subbasis missing infinitely many elements. The formal result [critical_distinct](RichBasis/Endpoint.lean) even gives an exact-length subbasis, with repetitions allowed. The infinitely many omissions must occur outside the pins apart from at most finitely many exceptions.

## 7. Scope and attribution

The previous literature and the origin of the logarithmic question are described in [§6 of the general proof](PROOF.md#6-scope-and-earlier-work). The present result addresses **total** representations. All representations of a test integer share one term, so this example cannot give a growing bound for pairwise disjoint representations. See [Vengrovski](https://hexagonmath.org/2612.06338v1) for that separate problem.

The supplementary result is the explicit linear lower bound at order three together with the deletion criterion on the pins. It leaves open what stronger hypotheses may imply minimality. In particular, the small fixed constant in the lower bound is part of this statement. The example alone gives no conclusion for every possible coefficient of $n$.

OpenAI Codex devised the construction, used a finite constraint search to select labels and colours, wrote this proof and the Lean files, and performed the verification under the repository owner's direction. The search software is not a dependency of the proof. The finite checks are repeated in Lean. We claim no priority for the original logarithmic counterexample or its formalization.
