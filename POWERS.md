# Sharp power conditions for minimal additive subbases

**27 December 2026** · [Lean statements](RichBasis/Powers/Theorem.lean) · [Deletion criteria](RichBasis/Powers/Pruning.lean) · [How to reproduce the checks](README.md#reproduce)

## 1. The result

Let $h\ge3$. For $A\subseteq\mathbb N_0$, let $R_h(A,n)$ count multisets of at most $h$ elements of $A$ with sum $n$. Write $r_h^*(A,n)$ for the number of $h$-element subsets with sum $n$. A basis of order $h$ represents every sufficiently large integer. It is minimal if deleting any one element destroys this property.

**Theorem 7.** For each $h\ge3$ there are a set $A$ of positive integers of least order $h$ and a constant $c_h>0$ such that

$$
r_h^*(A,n)\ge c_h n^{h-2}
\quad\text{for every sufficiently large }n,
\qquad
R_h(A,n)\le n^{h-2}
\quad\text{for infinitely many }n.
$$

No subbasis of order $h$ is minimal. This holds separately for at most $h$ terms with repetitions allowed, exactly $h$ terms with repetitions allowed, and exactly $h$ distinct terms.

In fact there is a strictly increasing sequence of elements $p_i\in A$, called pins, with the following property in all three conventions. For every subbasis $B\subseteq A$ of order $h$ and every $J\subseteq\mathbb N_0$,

$$
B\setminus\{p_i:i\in J\}\text{ is still a basis of order }h
\quad\Longleftrightarrow\quad J\text{ is finite}.
$$

**Corollary 8.** Fix $h\ge3$ and $\alpha\in\mathbb R$. Consider the assertion that for **every** $c>0$ and **every** basis $A\subseteq\mathbb N_0$ of order $h$, the eventual inequality $R_h(A,n)\ge c n^\alpha$ guarantees a minimal subbasis of order $h$ in the at-most convention. This assertion holds if and only if

$$
\alpha>h-2.
$$

Indeed, [Theorem 5](THRESHOLD.md) proves sufficiency with $\varepsilon=\alpha-(h-2)$. For $\alpha\le h-2$, use Theorem 7 with $c=c_h$ and $R_h\ge r_h^*$. The quantifier on $c$ matters. Theorem 7 supplies one coefficient per order. [Theorem 9](COEFFICIENT.md) gives another construction handling every prescribed coefficient, however large. The marker moduli and the pin marker below have been adjusted so both constructions can use the same finite labels. The argument of Theorem 7 is unchanged.

**Why the construction changes at equality.** The [subcritical examples](PROOF.md) forced every subbasis to be cofinite. The [deletion theorem](ENDPOINT.md) rules that out under the lower bound of Theorem 7. Instead we force the retention of almost every member of one sequence. The main difficulty is to recover representations after deleting an early pin in an *arbitrary* subbasis, where even dense parts of $A$ may have been thinned out. We do this by translating a desired remainder in $h$ different ways. The arithmetic of the labels identifies a single type of failure, and the spacing of the pins handles it.

## 2. A finite complement on each axis

Put $m=h-1\ge2$ and $K=\{0,\ldots,m+3\}$. We work on $m$ axes, numbered $0$ to $m-1$. On each axis $j$ take a group $C_j$ with one cyclic coordinate for every colour in $K$, with distinct prime moduli greater than $4m+10$. Write $e_c$ for the unit vector at colour $c$ and $\rho_j=m e_0$. All groups and labels below are additive. All primes for different coordinates throughout the construction are distinct.

**Lemma 1.** We can choose $S_j\subset C_j$ with the following properties.

1. Every $r\in C_j$ is $s+e_c$ for some $s\in S_j$. For every $s\in S_j$ there is some $c$ for which this decomposition of $s+e_c$ is unique.
2. $\rho_j\in S_j$ and every $\rho_j+e_c$ has the displayed unique decomposition. Also $\rho_j+e_c\notin S_j$.
3. Among sums of at most $m+1$ unit vectors, including the empty sum, the only point in $S_j$ is $\rho_j$. To reach that point takes exactly $m$ copies of $e_0$.

**Proof.** Call $\rho_j$ available. For $s\ne\rho_j$, require both of the following for availability.

* Either some coordinate of $s$ is $-1$, or at most one coordinate is zero.
* For all $c,d$ we have $s+e_c\ne\rho_j+e_d$.

The available points plus the unit vectors cover $C_j$. Use the displayed decomposition for $r=\rho_j+e_d$. For any other $r$ with a zero coordinate $c$, take $s=r-e_c$. Its $-1$ at $c$ shows that a translation of $s$ to any $\rho_j+e_d$ would have to use $e_c$, which would give back $r$. If $r$ has full support, take $s=r-e_0$. It has at most one zero and cannot equal $\rho_j+e_d-e_c$, which is supported on at most three coordinates.

Choose an inclusion-minimal subset of the available points that still gives the cover. If an $s$ had no uniquely represented translate, it could be removed. Availability forces the special decompositions in part 2. Finally a sum of at most $m+1$ unit vectors has at least three zeros and no coordinate $-1$. It can be available only at $\rho_j$, and there is no wraparound. This proves all three assertions. $\square$

See [Palette.lean](RichBasis/Powers/Palette.lean).

## 3. Labels and scales

A label has a marker in

$$
M=\mathbb Z/(4m+8)\mathbb Z\times\mathbb Z/(4m+9)\mathbb Z
$$

and a coarse vector in $C_j$ and a phase vector in $P_j$ on each axis $j$. A key $u=(g,c)$ consists of a marker $g\in M$ and one colour $c_j\in K$ for each axis. Let $P_j$ have one cyclic coordinate, with a fresh prime modulus greater than $4m+10$, for every pair $(u,l)$ of a key and an index $0\le l<h$. Write $b_{u,l}$ for the corresponding unit vector in a phase group and $b_u=\sum_l b_{u,l}$.

Call a label a **core** if its marker is zero and its coarse vectors lie in their respective $S_j$. Its phases are unrestricted. Write $R$ for the core with coarse vectors $\rho_j$ and all phases zero.

We use three types of summand labels.

* An **arm** on axis $j$ has zero marker, coarse vector $s\in S_j$ and arbitrary phase on axis $j$, and zero vectors on all other axes. Its distinguished label has $s=\rho_j$ and phase zero. Every core is a sum of one arm on each axis.
* The **anchor** $H_u$ of key $u$ has marker $g$, coarse vectors $e_{c_j}$ and phase $b_u$ on every axis. The pin key $P$ has marker $(1,3)$ and every colour equal to 1. The padding key $O$ has marker $(0,0)$ and every colour equal to 0.
* For each $u\ne P$ we use a packet of $h$ **band** labels $F_{u,l}$. At $l=0$ use marker $(g_1,0)$ and coarse vectors $e_{c_j}$. At $l=1$ use marker $(0,g_2)$, and for $l\ge2$ use zero marker. All $l\ne0$ use coarse vectors $e_0$. The phase on every axis is $b_{u,l}$.

The packet therefore satisfies

$$
\sum_{l=0}^{h-1}F_{u,l}=H_u+R. \tag{1}
$$

Anchors and bands are called special. The key of any special label means its actual marker and array of coarse colours. For a band this can differ from the key indexing its packet. A key with both marker coordinates nonzero can occur only on its own anchor. No arm is special, since an arm vanishes in the coarse coordinates off its axis and $m\ge2$. Its own coarse vector is nonzero by Lemma 1. The phase units distinguish the packet members.

Let $Q$ be the product of all coordinate moduli, including the two coprime marker moduli. Write $[n]$ for simultaneous reduction. For a target represented by $k$ terms use

$$
\lambda_k(n)=[n]+kH_O.
$$

These labels add when lengths add. The Chinese remainder theorem gives one residue class modulo $Q$ for each prescribed label at a fixed length. In particular $\lambda_1(0)=H_O$.

At stage $i\ge0$ set $J_0=2000h^3$ and define integers

$$
q_i=J_0^i,\quad T_i=Qq_i,\quad U_i=10hT_i,\quad
L_i=hU_i,\quad D_i=100L_i,\quad N_i=hD_i .
$$

Thus $T_{i+1}=2N_i$. Choose the unique $p_i\in(40L_i,40L_i+Q]$ with label $H_P$ and the unique test target $n_i\in(N_i,N_i+Q]$ with $\lambda_h(n_i)=H_P+R$. The pins increase strictly.

Take the following positive integers for $A$, always using $\lambda_1$ for the summand labels.

| Label | Integers taken |
| --- | --- |
| Ordinary anchor $H_u$, $u\ne P$ | Just its representative $a_u\in[1,Q]$ |
| Anchor $H_P$ | All the pins $p_i$ |
| Band | All values within $6U_i$ of $D_i$ at some stage $i$ |
| Arm other than its distinguished label | All values |
| Distinguished arm | All values in $E$ as defined below |

An integer $x$ belongs to $E$ when, at **every** stage $i$,

$$
mx+2U_i\le N_i\quad\text{or}\quad x\ge N_i+2U_i. \tag{2}
$$

Two consequences will be used. First, a sum of $m$ elements of $E$ cannot be in $[N_i-U_i,N_i+U_i]$. A high term alone overshoots, and $m$ low terms sum to at most $N_i-2U_i$. Second, on $[T_i,20L_{i+1}]$ it suffices to check (2) at stage $i$. All earlier upper cutoffs are at most $T_i$. For later $j$, the inequality $x\le20L_j$ gives $mx+2U_j\le100hL_j=N_j$.

See [Digits.lean](RichBasis/Powers/Digits.lean), [Labels.lean](RichBasis/Powers/Labels.lean), [Scales.lean](RichBasis/Powers/Scales.lean) and [Integers.lean](RichBasis/Powers/Integers.lean).

## 4. Counting all large targets

Use a window $20L_i\le n\le20L_{i+1}$ with $i\ge1$, and suppress the index $i$ on the stage parameters. By Lemma 1 choose a key $u$ with the marker of $\lambda_h(n)$ such that subtracting **any** special label of key $u$ leaves a core. The phases impose no constraint in this step.

Initially use $a=a_u$ for an ordinary key and $a=p_0$ for the pin key. In either case $a\le T$. We shall have one fixed term and $m-1$ independent choices from prescribed progressions. Each interval $(b,b+T]$ for an integer $b$ gives exactly $q_i$ choices of a given label. After those choices, the last summand, called the pivot, is determined by subtraction. Its label is correct by additivity of the $\lambda_k$. Within each construction the $h$ labels are distinct, so the resulting unordered sets recover all the choices.

Put $y=n-a$, so $10L\le y\le20L_{i+1}$. Write the residual core $\lambda_m(y)$ as the sum of its $m$ arms.

* If $y+4U\le N$, put $b=\lfloor y/m\rfloor$. Choose the $m-1$ free arms in $(b,b+T]$. The pivot lies between $b-(m-1)T$ and $b+m-1$. Here $b\ge U$, $m\le Q\le T$ and $mT\le U/10$. Thus all terms are at least $T$, and for each of them $mx+2U\le y+mT+2U\le N$. They are also at most $y$, so they satisfy (2).
* If $y\ge N+4U$, take the free arms in $(T,2T]$. They satisfy the low inequality in (2) at this stage and lie in the range of the local check. Their sum is at most $2(m-1)T\le U$. The pivot is at least $N+2U$, so it also belongs to $E$.
* Whenever the residual core differs from $R$, at least one arm has an unrestricted label. Use it as pivot and again take the free arms in $(T,2T]$. The pivot is positive since $y\ge10L$.

The only remaining case has $\lambda_h(n)=R+H_u$ and $|n-N|\le5U$. For $u=P$, replace $p_0$ by $p_i$. The remainder is still a core and now lies between $10L$ and $N-4U$. Use the first construction. For $u\ne P$, use (1). Fix one packet member in $(D,D+T]$, take $m-1$ others freely in that same interval, and complete with the remaining member. Its distance from $D$ is at most $5U+mT\le6U$.

This yields $q_i^{m-1}$ unordered representations by distinct terms. With $C_h=20L_1$, we have $n\le C_h q_i$. Thus $c_h=C_h^{-(m-1)}$ works in Theorem 7.

The counting injection is [choices](RichBasis/Powers/Choices.lean). See also [Intervals.lean](RichBasis/Powers/Intervals.lean), [CountArms.lean](RichBasis/Powers/CountArms.lean) and [CountAll.lean](RichBasis/Powers/CountAll.lean).

## 5. Reading an arbitrary representation

For sums with at most $h$ terms we may pad by zero, treating it as an additional representative of the padding anchor. For the two exact conventions we use no padding. All the arguments below allow the padded ambient set, and use only representations actually present in the chosen subbasis.

An axis is **missing** if no summand is an arm on that axis. Two basic rules control representations of length $m$ or $h$.

* On a missing axis, the coarse and phase coordinates just count contributions from special terms. Every coordinate count is between $0$ and $h$, below its modulus. In particular a zero phase on a missing axis implies that there are no special terms at all.
* If no axis is missing, pick one arm on each axis. Their sum is a core. For length $m$ this exhausts the terms. For length $h$ just one further term remains.

**Core rule.** In any length-$m$ representation of a core, no term is a pin. Indeed, if an axis is missing, its coarse vector is a sum of at most $m$ unit vectors lying in $S_j$. Lemma 1 forces exactly $m$ such vectors, all $e_0$. So every term is special. Applying the same argument to each axis shows that all the coarse vectors of the sum are $\rho_j$ and all special colours are zero. The pin has colour 1. Moreover no band was created for the pin packet, so the phase coordinate $(P,0)$ of the sum is zero on every axis. Call a core with these coarse vectors and these particular zero phase coordinates **clean**. For the core $R$ itself, the all-special possibility is excluded by its zero phases. It must consist of one distinguished arm per axis.

**Test rule.** A length-$h$ representation of $R+H_P$ has one pin and $m$ distinguished arms. If no axis is missing, the extra term must be special by the marker. Lemma 1, applied to $\rho_j+e_1$ on each axis, identifies its key as $P$. Its marker excludes bands. If an axis is missing, its phase coordinate $(P,0)$ is 1, so a pin must again occur. Removing the pin in either case leaves $R$, and the core rule applies.

Apply this to $n_i$. No later pin can occur because it is too large. For $l<i$ we have $p_l\le T_i$, so $n_i-p_l$ is in the interval forbidden to sums of $m$ elements of $E$. Thus the pin must be $p_i$. There is no padding zero in such a representation, proving least order $h$. Even allowing repetitions, after removing $p_i$ the first $m-1$ entries in an ordering determine the last one. Hence

$$
R_h(A,n_i)\le(n_i-p_i+1)^{m-1}\le n_i^{h-2}.
$$

In particular every subbasis contains all sufficiently late pins.

**Representatives.** Every subbasis also contains a special term of each key, allowing the padding zero in the padded setting. For $u=(g,c)$ take a sufficiently large target with marker $g$, coarse vectors $\rho_j+e_{c_j}$ and phases zero. If an axis were missing, zero phase would exclude all specials, contradicting the nonzero coarse vector on that axis. After selecting one arm per axis, the remaining term cannot be another arm. There is an axis different from its own, on which the coarse target would then belong to $S_j$, contradicting Lemma 1. Thus the term is special. Its marker and the unique coarse decompositions force its key to be $u$.

**Preservation rule.** Suppose the target label is a clean core plus a special label of key $u\ne P$. No representation by $h$ terms can contain a pin. On a missing axis this follows from the zero coordinate $(P,0)$, since the chosen special term also contributes zero there. If all axes occur, a pin would have to be the additional term, and uniqueness at each $\rho_j+e_{c_j}$ and equality of markers would force $u=P$.

These rules are proved in [Missing.lean](RichBasis/Powers/Missing.lean), [Full.lean](RichBasis/Powers/Full.lean), [Pins.lean](RichBasis/Powers/Pins.lean) and [TestCount.lean](RichBasis/Powers/TestCount.lean).

## 6. Forcing a remainder in any subbasis

Let $B$ be an arbitrary subbasis, with padding if appropriate. In the distinct convention take distinct representations throughout. Let $L_*$ be a threshold above which every integer is represented in $B$.

Call a nonnegative integer $y$ **blocked** if, for some $a\in[0,Q]$, the integer $y+a$ is a sum of $h$ values in the numerical bands. This definition ignores the labels.

**Lemma 2.** Suppose $y\ge L_*$ and $X=\lambda_m(y)$ is a core. Either $y$ is a sum of $m$ terms of $B$ in the chosen convention, or $X=R$ and $y$ is blocked.

**Proof.** On each axis choose a colour $c_j$ giving a unique translate of the coarse vector of $X$ as in Lemma 1. With this fixed colour array use the $m+1$ keys $u$ whose markers are

$$
(r+2,1),\qquad 0\le r\le m.
$$

These are distinct, avoid both the pin and padding keys and have both coordinates nonzero. For each $u$ take a representation of $y+a_u$ in $B$. If it contains $a_u$, remove that term and finish. Suppose all these translations fail to supply their anchors.

For a given translation, if no axis is missing, the extra term must be special by its marker. The chosen uniqueness on each axis forces its key to be $u$. The two nonzero marker coordinates exclude bands, and the key has just one representative $a_u$. Thus every failure has a missing axis. Two failures, for distinct keys $u,v$, share a missing axis $j$.

On axis $j$, compare the coordinates $(u,l)$ for all $0\le l<h$. The count in the first representation equals the count in the second plus one, since their labels are $X+H_u$ and $X+H_v$. This equality holds over the integers, as the counts even after adding one are below the modulus. Hence the first representation supplies every bit of $u$. It omits its anchor, so each of its $h$ terms must supply a different bit via the corresponding band. By (1) this representation sums to the label $R+H_u$. Cancelling gives $X=R$, and the numerical representation shows that $y$ is blocked. $\square$

The extra translation beyond the number of axes is what permits this conclusion without any density assumption on the subbasis. See [Recover.lean](RichBasis/Powers/Recover.lean).

## 7. The shift and the deletion criterion

Delete any finitely many pins from $B$ to obtain $B'$. All sufficiently late pins remain. Fix one surviving representative of each key, including a pin $p$ for $P$. Such representatives exist by Section 5 because only the pin key loses terms. Take $n$ sufficiently large in a window $[20L_i,20L_{i+1}]$. We may assume $p_i\in B'$ and that $L_i$ exceeds $L_*$ and all fixed representatives.

Choose the key $u$ by the same cover as in Section 4, and subtract its fixed representative $x\in B'$. The remainder $y=n-x$ has core label $X$ and is at least $L_*$. Every length-$m$ representation supplied by Lemma 2 is pin-free by the core rule, so it survives in $B'$.

For $u\ne P$, if Lemma 2 gives an all-arm representation, append $x$. This preserves distinctness because a special term cannot be an arm. In the other cases the core is clean, either because all $m$ terms are special, or because the core is $R$. By the preservation rule the original representation of $n$ in $B$ already avoids all pins and survives intact.

For $u=P$ we can append $p$ to any recovered representation, since the remainder contains no pin. The only case left has $y=n-p$ blocked. Write $L=L_i$ and $D=100L$. Every blocked $z\le20L_{i+1}$ satisfies

$$
|z-kD|\le7L\quad\text{for some integer }k\ge0. \tag{3}
$$

Indeed, in the blocking representation no summand is from a later stage. Such a summand would be at least $94L_{i+1}$, larger than $z+Q$. Earlier bands lie below $6U_i$ because $T_i=2N_{i-1}$ when $i>0$. Each contribution is therefore within $6U_i$ of either zero or $D$. Add the errors and the translating offset to obtain $6hU_i+Q\le7L$.

Since $y\ge19L$, equation (3) gives $k\ge1$ and $y\ge93L$. Consequently $n-p_i\ge10L$. The shift from $n-p$ to $n-p_i$ has magnitude between $39L$ and $41L$. Two numbers satisfying (3) differ by at most $14L$ or by at least $86L$. Thus $n-p_i$ is unblocked. It still has label $X$ because the two pins have the same label. Apply Lemma 2 to it and append $p_i$. This completes the repair for every sufficiently large $n$.

If zero was added for padding, remove it from the representations to recover sums of at most $h$ terms. Conversely deletion at infinitely many pin indices destroys the basis property by the test rule. Every subbasis has a surviving pin it can delete individually. This proves Theorem 7. $\square$

See [Repair.lean](RichBasis/Powers/Repair.lean), [Pruning.lean](RichBasis/Powers/Pruning.lean) and [Theorem.lean](RichBasis/Powers/Theorem.lean).

## 8. Scope and attribution

The new endpoint construction works at every order $h\ge3$. For $h=3$ the earlier [linear construction](LINEAR.md) has a simpler explicit coefficient. The examples here concern **total** representation counts. All representations at $n_i$ share $p_i$, so these examples cannot give a growing lower bound on pairwise disjoint representations.

The [1987 question of Erdős and Nathanson, p. 93](https://users.renyi.hu/~p_erdos/1987-25.pdf#page=7) asks for sufficient growth. The earlier [logarithmic counterexamples and related work](PROOF.md#6-scope-and-earlier-work) and [sources for the positive theorem](THRESHOLD.md#10-scope-and-attribution) remain relevant. In particular David Turturean's negative logarithmic answer and its formalization predate this work. See also [Bennet Luis Koch](https://doi.org/10.5281/zenodo.24667305) on cofinite subbases and [George Vengrovski](https://hexagonmath.org/2612.06338v1) on disjoint representations.

The submitting account commissioned and authorized the project. OpenAI Codex developed the all-order construction and its proof, wrote the exposition and Lean files and performed the self-checks. The statements and their correspondence to the question are submitted for review. No independent verification, priority or award is asserted.
