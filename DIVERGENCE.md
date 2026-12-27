# A diverging multiplier at the critical exponent still does not force a minimal subbasis

27 December 2026 UTC · JSP-000721 · [Finite labels and conventions](COEFFICIENT.md#2-the-finite-labels) · [Positive power theorem](THRESHOLD.md)

## 1. The result

Write $r_h^*(A,n)$ for the number of **sets** of $h$ distinct elements of $A$ with sum $n$. An asymptotic basis of order $h$ represents every sufficiently large integer. We will specify the permitted lengths and repetitions. Minimality means that no proper subset remains a basis of that order.

**Theorem 11.** For every $h\ge3$ there is one set $A$ of positive integers of least order $h$ with
$$
\lim_{n\to\infty}\frac{r_h^*(A,n)}{n^{h-2}}=+\infty
$$
which contains no minimal asymptotic basis of order $h$. This holds simultaneously for at most $h$ terms with repetitions, exactly $h$ terms with repetitions and exactly $h$ distinct terms.

In fact the construction below can achieve, for all sufficiently large $n$,
$$
r_h^*(A,n)\gg_h n^{h-2}\frac{\log\log n}{\log\log\log n}.
\tag{1}
$$
This rate is attained to within constant factors along an unbounded sequence of targets, even for the larger count that allows shorter sums and repetitions. Section 10 gives the estimates. The full statements are [critical_divergence and critical_resilience](RichBasis/Rising/Theorem.lean). For the complementary sufficient condition see [Theorem 14](SIMULTANEOUS.md).

The distinction from [Theorem 9](COEFFICIENT.md) is the order of quantifiers. Here one set works for **every** positive coefficient. A fixed finite set cannot meet all the representations on any infinite sequence of targets. Indeed, each specified summand accounts for at most $n^{h-2}$ representations by distinct positive integers. Even a maximal family of pairwise disjoint representations has size at least $r_h^*(A,n)/(h n^{h-2})$. Vengrovski gives much larger disjoint counts in a different construction.

Here is the main idea. Translate a finite but growing list of offsets into many blocks. If a subbasis misses a point in every block then many blocks miss **the same index**. For each index and each sufficiently large subset of the blocks, a later integer tests that index in those blocks. This requires just two possible angles for all the offsets, independently of the number of indices. It keeps a positive density of choices for each of the free summands. To overcome the absence of permanent finite blocks, we separately force many representations of certain two-term sums inside any subbasis.

## 2. Ingredients retained from the fixed-coefficient construction

Set $m=h-1$. Use the finite labels of [Section 2 of the fixed-coefficient proof](COEFFICIENT.md#2-the-finite-labels), including the four rules proved there. We recall the notation so as to specify exactly how they enter.

* Every integer $x$ has a summand label $\lambda_1(x)$ in a fixed finite abelian group. The label $\lambda_k(n)$ of a sum of $k$ terms is the sum of their labels. A prescribed label at fixed length determines a residue modulo $Q$. The label of zero is the padding key's anchor label.
* A core $X$ is the sum of one arm label on each of $m$ axes. The distinguished arms sum to $R$. Every target label at length $h$ decomposes as $X+H_u$, where $H_u$ is the anchor label of a key $u$. The second marker of $u$ is its level. Levels 0, 1, 2 are low. All other keys are high. One high key $P$, called the pin key, has level 3. Packets are available only for low keys. A packet has $h$ different labels with sum $R+H_u$. Every packet label has level at most 2. Arms have level zero.
* The only length-$h$ decompositions of $R+H_u$ at a high key use one anchor of $u$ and the $m$ distinguished arms. These labels are all distinct. In particular no padding zero can occur. The low keys used as translations in [Lemma 5](COEFFICIENT.md#7-translating-a-failed-deletion) differ from the padding key.
* No length-$m$ representation of a core contains a pin. The two families of low translations in Lemma 5 of that proof give the packet conclusion whenever the low-anchor possibility has been excluded. In Section 8 we check this exclusion anew.

Use $f=1000h$ and widely separated positive multiples $V_i$ of $Q$ for $i\ge0$. Within stage $i$ write
$$
U=fV,\quad G=fU,\quad D=fG,\quad N=hD .
$$
Take $V_0>Q$ and $V_{i+1}>400hN_i$. We will impose additional separation in Section 6. A target $n_i\in(N,N+Q]$ is specified by $\lambda_h(n_i)=R+H_u$, where $u$ is the stage's test key.

Angles have period $\ell=20H$, where $b=100m$ and $H=mb$. Write $\phi(x)=\theta_i x$ and $\delta(x)=\phi(x)-\phi(n_i)$ at a given stage. Angle distances are circular. Fix
$$
s=\frac{1}{100\cdot100h},\qquad r=s/10,\qquad \eta=s/1000,\qquad
\sigma(v)=v/(100h).
$$
All these quantities are fixed before any block sizes are chosen.

Take exactly the arms and packet summands described by (4) and (5) in [Section 5](COEFFICIENT.md#5-the-remaining-summands-and-the-tests), using this one radius $r$ at every stage. In the packet rule $a_u\in[1,Q]$ remains the positive representative of $H_u$. It need not be in $A$. For convenient reference, the two relevant consequences of those numerical restrictions are as follows.

1. If $N-78U\le y\le N+9U$ is a sum of the distinguished arms, $\delta(y)$ has a representative in $[-1.1r,1.1r]\cup[90m,H+m]$.
2. Call $y$ blocked if both packet representations of $y+a_v$ in [Lemma 5](COEFFICIENT.md#7-translating-a-failed-deletion) exist, one for a key $v$ at each of levels 1 and 2. If $U_i/2\le y\le U_{i+1}$ is blocked, then
$$
N-115U\le y\le N+16U,\qquad \|\delta(y)-H\|_\ell>3/20 .
\tag{2}
$$

These are Lemmas 3 and 6 of that proof. They use only the arms, packets and stage separation. In particular any anchor $x\le60U$ used at the test $n_i$ must have phase in
$$
\mathcal D=[-1.1r,1.1r]\cup[-H-m,-90m]\pmod\ell .
\tag{3}
$$

## 3. The growing families of anchors

An object's age is the stage when it is introduced. We use one common positive offset $d_j$ of each age $j$, divisible by $Q$, with $U_j\le d_j\le2U_j$. The low anchors of key $u$ are all $a_u+d_j$. At age $j$ a block at base $x$ means the $j+1$ integers
$$
x+d_k\quad (0\le k\le j).
$$
Only these points need be included. The base is a reference point. All anchors of key $u$ have label $H_u$.

Choose a finite $1/100$-net of $[7H,13H]$ in $[6H,14H]$ and a finite table of reserve angles as in Section 5 below. Use
$$
L_j=(j+2)^2+2h+2
$$
independent copies in each family of age $j$. The following lists specify all the high anchors.

* For each high key there is a group of $L_j$ blocks with positive bases below $V_j$. For $P$ include also an upper group with bases in $[N_j+3U_j,N_j+4U_j]$, and one lower group for each net point $w$ with bases in $[55U_j,56U_j]$.
* The $L_j$ pin candidates $p$ are separate singletons of key $P$ in $[N_j+3U_j,N_j+4U_j]$, with $j\ge1$.
* For each high key take two banks of singletons below $V_j$, of types 0 and 1. Each bank has $L_j$ members. For each high key take stocks of singletons below $V_j$ for the reserve table, with $L_j$ copies per entry and type. Stocks and banks have different roles. Bank members of keys other than $P$ will serve as replacements. The two banks of $P$ are harmless extra singletons. They are never selected for replacement or given their own tests. Stocks guarantee the representation count. We use two types for the stocks as well.
* Call any high anchor of a key $v\ne P$ an ordinary anchor $q$. The members of an ordinary block are of type 0. For each pin candidate $p$ and ordinary anchor $q$, put $j=\max(\operatorname{age}(p),\operatorname{age}(q))\ge1$. For each member $z$ of the bank of key $v$ of age $j-1$ and type **opposite** to $q$, include the additional anchor
$$
p+q-z
\tag{4}
$$
of key $P$. Here $q$ is an actual member of a block, bank or stock. No additional anchor ever serves as $p$ or $q$ in this rule.

The independent small positions of each stage, including the offsets from the stated multiples of $U_j$ in the other positions, all exceed $400hN_{j-1}$ when $j>0$. They are below $V_j$. Thus (4) is positive since at least one of $p,q$ is new at $j$. It exceeds $n_j$ if $p$ is new. Otherwise it is at most $59U_j$ since the ordinary anchor is at most $58U_j$ and the old pin is below $V_j$. At a test all anchors of earlier ages are below $2V_i$. All current high anchors that fit are at most $60U_i$, and later ones do not fit. These statements follow by the same separation, including for (4), since the subtracted bank member has age strictly below the maximum. Blocks contain distinct elements, and values at the same index in different blocks of a group are distinct. The members of a bank, pin group or stock are distinct, as are the alternatives in (4) for fixed $p,q$ and different $z$.

## 4. Tests and their consequences

Each test specifies a key and a list of anchors of that key. Its index $i$ is at least two beyond the largest age in its data. Our aim is to allow at $n_i$ only anchors from the list, while giving all listed anchors phase zero to accuracy $\eta$.

1. **Block test.** For each group of age $j$, each $k\le j$ and each subset of $j+1$ blocks, list index $k$ in just those blocks.
2. **Pin test.** For each $j\ge1$ list any subset of $j+1$ pin candidates of age $j$. Test every such subset.
3. **Bank test.** In each bank of age $a$ of a key other than $P$, list any subset of $a+1$ members. Test every such subset.
4. **Pair test.** For fixed $p,q$ and $j$ as in (4), list the anchors (4) for any subset of $j$ bank members. Test every such subset. The key is $P$.

There are only finitely many tests with data of bounded age. Group the tests by largest age $j$, and number the tests in each group from $v=0$ in any order. Schedule test $(j,v)$ at index $i=2+\pi(j,v)$, where
$$
\pi(j,v)=\begin{cases}v^2+j&j<v,\\ j^2+j+v&j\ge v.\end{cases}
$$
These indices are distinct since the pairs with maximum $b$ fill $[b^2,(b+1)^2)$ before adding 2. This gives the required delay. Unused indices have key $P$ and no list restriction. For the qualitative result we use only that every test is scheduled, the two-stage delay holds, and the size of any scheduled list tends to infinity apart from unused indices. A pin group is tested for its own presence only finitely often. See [Catalog](RichBasis/Rising/Catalog.lean) and [Schedule](RichBasis/Rising/Schedule.lean).

Suppose these requirements on the list are met. Let $B\subseteq A$ be any subbasis under one of the three conventions. In the at-most convention insert zero for padding. Above its threshold $B$ must meet every test list, by the high-key label rule. It follows that

* in each sufficiently late group there is a whole block in $B$. Otherwise, fixing one missing index per block gives at least $j+1$ blocks sharing a missing index, since $L_j>j(j+1)$. The block test at that index fails.
* a pin candidate $p$ belongs to $B$ at each sufficiently late age. Fix one such $p$ late enough that all tests on the preceding bank age and later are above the threshold.
* for every ordinary anchor $q$ of any age, at most $j-1$ members of its corresponding bank of age $j-1$ are absent from $B$, and at most $j-1$ of the associated values (4) are absent. Thus there are more than $2h$ choices of $z$ with both $z$ and $p+q-z$ in $B$. They have different labels. Given any representation of length $h$ containing $p,q$, we may replace them by this pair, avoiding every original value, because each old value excludes at most two choices.

These implications hold even if $B$ is extremely sparse away from the tests.

## 5. Simultaneous angular assignments

We give the assignments in detail. The test for a single shared index is what makes the angular error independent of the length of a block.

The following instructions prescribe *ideal* angles. Each independent position and each base can be realized to within $\eta/10$. Thus a block member and every expression (4) have error at most $\eta$. Angular separation below is with this error allowed.

**Stock angles.** We use a finite list containing 0 and angles outside (3) at distance more than $\eta$ from (3). For any $\delta$ represented in $[-10H,10H]$ with $|\delta|>0.8r$, some nonzero entry $a$ has
$$
\|\delta-a'\|_\ell\le0.9r
\quad\hbox{or}\quad
\|\delta-a'-H\|_\ell\le1/2
\quad\text{whenever}\quad \|a'-a\|_\ell\le\eta .
\tag{5}
$$
Indeed for $\delta>0.8r$ use $\delta+r/2$, for $-10m\le\delta<-0.8r$ use $\delta-r/2$, and for $\delta<-10m$ use $\delta-H$. Round to a mesh of accuracy $\eta$ and keep the rounded choices actually used. The first two choices have distance at least $1.3r$ from zero before rounding and avoid the second interval of (3). The third is below $-H-10m$ before rounding and remains outside both intervals even across the cut. For $|\delta|\le0.8r$, angle 0 gives (5). The formal construction uses the finite, possibly redundant table in [Nets.lean](RichBasis/Wide/Nets.lean). For each retained starting point it includes a full row of $1/s$ entries at spacing $s$, all outside (3) even with error $\eta$. It includes zero separately.

At a tested key give the current stocks all these angles except 0, substituting $10H$ for that entry. The test list itself supplies many positions near 0. At the other keys give the stocks the full table. At an unused index do so at every high key. A choice of type for ordinary stocks will be made below. Older stock angles are assigned afresh at each stage.

**Common conventions.** Except when specified, give $d_l$ angle 0. In a block test at index $k$ give $d_k$ angle $s$ and the selected bases angle $-s$. This assigns zero only to the listed indices within these blocks. The other entries of the selected blocks have ideal angle $-s$, which is outside (3) by much more than the allowed error. At a bank test give just the selected members angle zero in that bank. For uniform indexing a singleton has index 0. A bank test, or a pair test involving a singleton, may give $d_0$ the angle $s$. This changes only block members, by at most $s$. When the tested key is ordinary, assign its remaining blocks and older stocks and banks angle $10H$ except for the selections just made. No extra anchor (4) has this key.

Give the bases in a newly born lower group their net angle $w$, and the other new bases of key $P$ angle $10H$. Use $10H$ also at the banks of $P$, and at all old bases and old stocks of $P$ unless selected. Give pin candidates angle $9.5H$ by default. Use zero for just the selected pins at their pin test. A pair test makes one further exception below. In particular, the phase of each fixed $p$ is eventually within $\eta$ of some $b_0\in[9H,11H]$ at every subsequent stage.

**Tests of key $P$.** It remains to check (4). Use nominal angles 0 and $6.5H$ for the two types of ordinary anchors, respectively, assigning these at the base for a block. For now, set aside the current stocks. An ordinary block has type 0, and the possible small angular increment $s$ will be harmless.

At a pair test for $p,q$, assign $p$ angle $11H$, assign $q$ angle $3H$, and assign the selected bank members angle $14H$. To assign $q$ when it is in a block at index $k$, use $s$ for $d_k$ and $3H-s$ for its base. The other indices in that same block now give errors of $-s$ relative to $3H$. The selected bank members cannot include $q$ since the types are opposite.

Here is an explicit check. Ignore increments of size at most $s$ in block members for the moment. In units of $H/2$, the possible numbers for $p',q',z'$ in any expression $p'+q'-z'$ are
$$
a\in\{0,19,22\},\qquad c,d\in\{0,6,13,28\}.
$$
If $a=0$ this is a pin test, so $c,d$ are 0 and 13 in some order. For $a=19$, no difference $c-d$ makes $a+c-d$ equal to $0,38$ or $39$ modulo 40. For $a=22$ the only occurrence of these residues is $0$ at $(c,d)=(6,28)$. Indeed the absolute differences are $0,6,7,13,15,22,28$. Consequently every unselected case apart from the other indices of the selected block lies between $H/2$ and $18.5H$ modulo $20H$, with error at most $s+\eta$. All these avoid (3). The exceptional triple identifies the selected $p$, the selected $q$ or its block, and a selected bank member. The actual listed values have ideal angle 0. The remaining indices give $-s$, which is excluded. Thus (4) creates no extra choices.

**Current ordinary stocks in a test of $P$.** Fix any desired table angle $a$ at such a stock. If the candidate $p'$ in (4) is current, (4) already exceeds the test. Otherwise the bank used for this stock member is from the immediately preceding age, hence has its nominal angle. The two available bank angles are 0 and $6.5H$. Use one for which
$$
a+cH-\text{bank angle}\quad\bmod 20H
$$
stays outside $[-H-m-1,1]$ for all $c\in\{0,9.5,11\}$. Such a choice always exists. Indeed the interval has length less than $1.5H$. A failure for both types would give two of these $c$'s with difference within $1.5$ of $6.5$ modulo 20. The possible differences are $0,\pm1.5,\pm9.5,\pm11$. None works. Assign $a$ at all copies of the corresponding opposite type and give the other copies their nominal angles. Stocks cannot serve as bank members. This proves that the full table can be used at each untested key without spoiling a test of $P$.

When an ordinary key is tested the stocks at that key use both types for the prescribed angles. For other ordinary keys one may use the same type rule as above. There is then no restriction on (4). Together with (3), this proves the claims about the lists. See [Angles](RichBasis/Rising/Angles.lean), [Direct](RichBasis/Rising/Direct.lean), [Regular](RichBasis/Rising/Regular.lean) and [Exceptional](RichBasis/Rising/Exceptional.lean).

## 6. Realizing the angles

Choose a closed interval of positive length of allowed frequencies $\theta$ so that the reduced step $\theta Q$ lies between two positive constants and is at most $\sigma(r)$. For any such frequency, any summand label and any angle, every interval of $M$ consecutive integers contains a point of that label within $\sigma(r)$ of that angle. Here $M$ is fixed. Indeed, from the first integer in the required residue class advance by steps of $Q$ until the angle has made one turn.

Within stage $i$, first introduce independent positions of the prescribed labels for all the singletons, all the block bases and the common offset. For a lower or upper base add $55U_i$ or $N_i+3U_i$ to its independent position. For a pin candidate add $N_i+3U_i$. For the offset add $U_i$ to an independent positive multiple of $Q$. The last independent position of the stage is $V_i$, also a multiple of $Q$. These additions preserve labels. Their multipliers of $V_i$ are bounded in terms of $h$. Always prescribe angle 0 for $V_i$.

Take the independent positions in this order with successive ratios greater than a sufficiently large constant, depending only on $h$ and $Q$. In particular each position in stage $i+1$ exceeds $400hN_i$. Choose the first large enough. On an interval of frequencies of length at least $(\ell+\varepsilon)/x$, one can prescribe the angle of $x$ to accuracy $\varepsilon$ by restricting to a subinterval of length $\varepsilon/x$. This follows by lifting the desired angle into the first full turn in the image. Iterating suffices if the successive ratios exceed $(\ell+\varepsilon)/\varepsilon$. Take $\varepsilon$ small enough for the accuracy $\eta/10$ after adding the multiples of $V_i$. Each stage uses only the finite prefix up to $V_i$ and chooses its own frequency afresh. The positions themselves are fixed for all stages. One can also use any fixed multiple of $Q$ for the short angular step, as in [Rotation](RichBasis/Wide/Rotation.lean), and start each progression at the first occurrence of its prescribed label. See [Slots](RichBasis/Rising/Slots.lean) and [Site](RichBasis/Rising/Site.lean). In particular the assignments to an old offset at different tests are compatible with one set of integers.

## 7. Counting at every sufficiently large target

Use the window $U_i\le n<U_{i+1}$. Fix any positive integer $t$. We claim that, for all sufficiently large $i$, each high key has $t$ distinct anchors $x\le2V_i$ satisfying (5) with $\delta=\delta(n)$ and $a'=\phi(x)$. For an untested key use the appropriate current stock. For a tested key use its stock away from the central arc. When $|\delta|\le0.8r$, use the test list. Its anchors are from stages at most $i-2$, the list sizes tend to infinity, and their phases are within $\eta$ of zero. For a low key take $x=a_u+d_k$ for $0\le k<t$. These are at most $2V_i$ for $i\ge t$, and $\phi(d_k)$ is within $1/20$ of zero.

We include details of the count to make the uniformity in $t$ clear. Write $L=100h^2 f^3$, $T=\lfloor n/L\rfloor$ and $q_0=\lfloor T/M\rfloor$, eventually at least $t$. For each free summand with prescribed label and angle in an interval of length $T$, there are at least $q_0$ choices, by dividing into intervals of length $M$. We will obtain
$$
r_h^*(A,n)\ \ge\ t q_0^{m-1}.
\tag{6}
$$
For $\lambda_h(n)=X+H_u$ use an anchor $x$ and write $y=n-x$. The remaining $m$ labels are the arms of $X$. Choose $m-1$ arms freely and determine the last by subtraction, calling it the pivot. The labels of all $h$ terms are distinct, so the unordered set determines every choice, including the anchor. The same observation holds for packets.

Use the intervals verified in [Section 6 of the fixed-coefficient proof](COEFFICIENT.md#6-counting-every-large-target). We summarize the cases. A balanced choice at $Z$ uses $(\lfloor Z/m\rfloor,\lfloor Z/m\rfloor+T]$ for the free arms. Usually $Z=y$. When $n>100hN$ all balanced terms exceed $N+10U$. Otherwise $T\le V$ and the following cases apply.

* When $X\ne R$ take a nondistinguished arm as pivot and the other arms in $(V,V+T]$. This interval also works if $y\ge N+12U$, since the pivot can then use the upper unrestricted region.
* For $y\le N-200mU$ balance at $y$, using the lower unrestricted region. For $N-200mU\le y\le N-110U$ balance at $N$, taking the nonpivot arms near angle $b$ and leaving axis zero as pivot in the lower unrestricted region.
* These choices cover the range outside $N-110U\le n\le N+13U$ or $X\ne R$. Inside that range with $X=R$, balance at $y$. All arms then satisfy the numerical upper bound $mx_j\le N+20U$. For a high key use (5). In its first alternative take all free arms within $\sigma(r)$ of zero, so the axis-zero pivot has angular error at most $0.9r+(m-1)\sigma(r)\le r$. In its second take the free arms near $b$ so the pivot is within $1/2+(m-1)\sigma(r)\le1$ of $b$.
* For a low key, if $\delta(n-a_u)$ is within $2/5$ of $H$, then each of the $t$ low choices gives $\delta(y)$ within $1/2$ of $H$. Use the same wide choice. Otherwise use a packet of $u$ as in the cited proof. Its $m$ free terms lie in $(D+g,D+g+T]$ near angle 0, with $g=G$ at level 2 and $g=0$ otherwise. The exclusion at the pivot follows from $2/5>1/5+m\sigma(1)$. This gives $q_0^m\ge t q_0^{m-1}$ choices.

The interval checks at the other stages are unchanged. Thus (6) holds. See [Families](RichBasis/Rising/Families.lean), [Lower](RichBasis/Rising/Lower.lean) and [Supply](RichBasis/Rising/Supply.lean). Since $q_0\ge n/(2LM)$ eventually and $t$ is arbitrary, the ratio in Theorem 11 tends to infinity. The test labels prevent order $h-1$, even with repetitions and shorter lengths.

## 8. Two consequences of a failed deletion

Take $B$ and $p$ as in Section 4. Suppose there are arbitrarily large $n$ that cannot be represented in $B'=B\setminus\{p\}$ under the chosen convention. Choose such an $n$ in its window $[U_i,U_{i+1})$. Let $L_0$ be a basis threshold for $B$. We take $i$ large enough that $p+L_0\le V_i$, all current block groups contain a full block in $B$, and the stated eventual phase condition holds at $p$. The current blocks are wholly above $p$.

Choose a representation in $B$ with the fewest occurrences of $p$. It cannot contain an ordinary anchor, by the replacements in Section 4. All second markers therefore lie between 0 and 3, at least one is 3, and their sum does not wrap modulo $4m+9$. Hence $\lambda_h(n)=X+H_u$ with $X$ a core and $u$ high.

Let $x$ be the base of a full current block of $u$, with $y=n-x\ge L_0$. Use the translations of [Lemma 5](COEFFICIENT.md#7-translating-a-failed-deletion). For each of the special low keys $v$ represent $y+a_v$ in $B$. The only way its own anchor can occur is as $a_v+d_k$. This forces $d_k\le y\le n<U_{i+1}$, hence $k\le i$. Therefore $x+d_k$ is present in $B'$. Replacing the anchor by that point gives $n$. The other $m$ terms have a core label and contain no pin. The distinctness check in that lemma applies without change, since the new point has label $H_u$. This contradicts failure at $n$.

For clarity, each translation must consequently have a missing axis. A full set of axes would leave just one extra term, which the private translates and two nonzero markers identify as the missing anchor. In each family there are $m+1$ translations, so two have the same missing axis. On that axis the label comparison forces the entire packet for one of them. Thus $X=R$, and the clean-core rule forces $u=P$ because a representation of $n$ contains the pin. The two families give blockage at $y$.

First apply this to the full block with base below $V_i$. It gives
$$
\lambda_h(n)=R+H_P,\qquad N-115U\le n\le N+17U
$$
by (2). It also shows that $n-p$ is a sum of the distinguished arms. The same translation argument gives blockage for **every** full current block of $P$ with $n-x\ge L_0$.

## 9. Escaping the blocked region

If $n>N+6U$, a full upper block supplies a base $x$ with $2U<n-x\le14U$, outside (2). If $n<N-60U$, a full lower block gives $U<n-x<N-115U$, also outside (2).

In the remaining range $N-60U\le n\le N+6U$, take the representative $z$ of $\delta(n-p)$ given by the first consequence in Section 2. We have $-1\le z\le H+m$. The phase of $p$ is within $\eta$ of $b_0\in[9H,11H]$, so
$$
7H\le z+b_0-H\le13H .
$$
Take a lower group at a net point within $1/100$ of this value, and a full block in it. Its base $x$ has phase within $1/100$ of that point. Hence $\delta(n-x)$ is within $3/100$ of $H$. Here $U<n-x<U_{i+1}$ and $n-x\ge L_0$. This contradicts (2).

Thus removing $p$ preserves coverage of all sufficiently large integers. For the padded convention remove the padding zeros. The proof works for every subbasis and all three conventions. See [Full](RichBasis/Rising/Full.lean), [Force](RichBasis/Rising/Force.lean) and [Escape](RichBasis/Rising/Escape.lean). $\square$

## 10. The size of the divergence and the cost of destroying coverage

Put $F(n)=\log\log n/\log\log\log n$ for large $n$. We first make the lower bound (1) quantitative. In Section 6 choose each independent position as the first integer of the prescribed label above a fixed large multiple of the preceding position. The overshoot is at most $Q$. The initial choice and all subsequent ratios can thus be bounded in terms of $h$. Each stage uses $O_h((i+2)^2)$ independent positions. All the members of one block use a common base and the offsets already counted. The expressions (4) need no new positions. The total through stage $i+1$ is $O_h((i+3)^3)$. In particular, for large $i$ and $U_i\le n<U_{i+1}$,
$$
\log n\le (i+3)^9.
$$

At an unused index put $t=i$. At a test of largest age $j$ put $t=j$ except for pair tests, for which $t=j-1$. Then $t\to\infty$ with $i$, and $t\le i$. The lists have size $t+1$ at a test. All uses of $t$ in Section 7 remain valid with these choices, since $q_0\gg_h n$ and $U_i\ge4^i$.

The number of tests of largest age $j$ is bounded by
$$
\operatorname{poly}_h(j+2)\left(\binom{L_j}{j}+\binom{L_j}{j+1}\right).
$$
Indeed the numbers of groups, possible indices and bank types are at most polynomial, as are the numbers of $p,q$ up to age $j$, including every member of each ordinary block. For a pair test we may use $L_j$ in place of $L_{j-1}$ in this upper bound. Since $j\le t+1$ and eventually $L_j\le t^4$, the number is at most $t^{30t}$ for all large $t$. By $\pi(j,v)<(\max(j,v)+1)^2$ we get $i+3\le t^{100t}$, also true at unused indices. Hence
$$
Z=\log\log n\le900t\log t.
$$
If $Z\ge t$, divide by $\log Z\ge\log t$. Otherwise use $\log Z\ge1$. Thus $F(n)\le900t$, and (6) gives (1). See [Delay](RichBasis/Rising/Delay.lean), [Speed](RichBasis/Rising/Speed.lean), [Iterated](RichBasis/Rising/Iterated.lean) and [Rate](RichBasis/Rising/Rate.lean).

**Theorem 12.** The same example has the following properties for some $c>0$.

* At every sufficiently large $n$, after deleting **any** set of at most $cF(n)$ integers, at least $cF(n)n^{h-2}$ representations by $h$ distinct elements remain. The deleted set may depend on $n$. Before deletion there are at least $2cF(n)/h$ pairwise disjoint representations.
* At arbitrarily large $n$ there is a set of at most $4F(n)$ integers meeting **all** representations, even when repetitions and shorter sums are allowed. All these representations have length $h$ and there are at most $4F(n)n^{h-2}$ of them.

**Proof.** Choose $2c$ as a lower-bound constant in (1). Among representations of length $h$ a specified positive integer lies in at most $n^{h-2}$ unordered multisets. Remove one occurrence and order the remaining entries. Each of the first $h-2$ entries has at most $n$ choices and the last is determined. Summing this estimate over the deleted set gives the first assertion. The union of a maximal family of disjoint representations by distinct elements meets every such representation. The same estimate applied to that union gives the disjoint count.

For the upper bound take any large $j$. There are
$$
\binom{L_j}{j+1}\ge(j+1)^{j+1}>j^j
$$
pin tests of this age, since each numerator factor in the falling factorial is at least $(j+1)^2$. At least one test has index $i\ge j^j$. Take $n=n_i$. Since $n\ge4^i$ we have $\log n\ge i$ and $Z=\log\log n\ge j\log j$. Using $\log(Z/j)\le Z/j$ gives
$$
j\log Z\le j\log j+Z\le2Z,\qquad j+1\le4F(n).
$$
Every representation allowed by the most permissive convention uses the tested high anchor and $m$ arms, by the label rule. No padding zero is possible. The list of $j+1$ pin candidates therefore meets every representation. Apply the preceding bound per specified integer. This proves both assertions. $\square$

See [LongWait](RichBasis/Rising/LongWait.lean), [Support](RichBasis/Rising/Support.lean), [Matching](RichBasis/Rising/Matching.lean), [Resistance](RichBasis/Rising/Resistance.lean) and [Resilience](RichBasis/Rising/Resilience.lean). In particular the order of the number of deletions required to destroy a target is sharp along a sequence **for this construction**.

## 11. Relation to prior work

The original sufficient-function question of Erdős and Nathanson, the earlier logarithmic counterexamples and the disjoint-count question are distinct. The [fixed-coefficient article](COEFFICIENT.md#9-interpretation-and-credit) and the [positive result](THRESHOLD.md#10-scope-and-attribution) give the background, including Turturean and Koch. The use of later tests for families of earlier choices is related to the method discussed by [George Vengrovski, Sections 2–3](https://hexagonmath.org/2612.06338v1). His large lower bound concerns disjoint representations. Here it is the total number of representations by $h$ distinct terms that exceeds every fixed multiple of $n^{h-2}$. This does not settle the sharp slowly growing factor between (1) and the [sufficient condition in Theorem 14](SIMULTANEOUS.md).

The submitting GitHub account directed and authorized the project. OpenAI Codex devised the argument, wrote the text and Lean code and performed the checks. No independent human verification, mathematical priority or prize eligibility is claimed.
