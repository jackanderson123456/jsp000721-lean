# No fixed coefficient suffices at the critical power

27 December 2026 UTC · [Lean statements](RichBasis/Wide/Theorem.lean) · [Build and replay](README.md#reproduce) · [The finite labels](POWERS.md#2-a-finite-complement-on-each-axis)

## 1. The result and the obstruction

Fix $h\ge3$. Write $R_h(A,n)$ for the number of multisets of at most $h$ elements of $A$ with sum $n$. Write $r_h^*(A,n)$ for the number of $h$-element subsets with sum $n$. Under any specified representation convention, a basis of order $h$ represents all sufficiently large integers. It is minimal if deleting any one element destroys this property.

**Theorem 9.** For every $h\ge3$ and **every prescribed $C>0$**, there is a set $A$ of positive integers of least order $h$ such that

$$
r_h^*(A,n)\ \ge\ C n^{h-2}\qquad(n\ \text{sufficiently large}).
$$

There is no minimal subbasis of order $h$. This holds separately for at most $h$ terms with repetition, exactly $h$ terms with repetition, and exactly $h$ distinct terms.

Moreover, there are positive integers $a,d_0$ and a finite set $F$ such that, at every $n=a+d_0 j$ with $j\ge0$, every representation counted by $R_h(A,n)$ has length $h$ and meets $F$. On this entire progression

$$
R_h(A,n)\ \le\ |F| n^{h-2}.
$$

The set can depend on $C$. In particular, this theorem does not give a single example with $r_h^*(A,n)/n^{h-2}$ tending to infinity.

**Corollary 10.** Fix $h\ge3$ and $C>0$ before choosing the exponent. For which real $\alpha$ does the eventual lower bound $R_h(A,n)\ge Cn^\alpha$ guarantee a minimal subbasis of the same order in every basis $A\subseteq\mathbb N_0$? The answer is exactly

$$
\alpha>h-2.
$$

The same criterion holds if both the count and minimality use exactly $h$ terms with repetition. For sufficiency apply [Theorem 5](THRESHOLD.md) with $\varepsilon=\alpha-(h-2)$. For necessity apply Theorem 9, since both counts dominate $r_h^*$.

**What changes with the coefficient?** In [Theorem 7](POWERS.md), every representation of each test integer used the same summand, called a pin. That feature limits the count to at most $n^{h-2}$ there. Here each test gives a list of alternatives. We force a whole block of consecutive positions in an arithmetic progression to survive in an arbitrary subbasis, without naming which block. The number of alternatives at each test can then be made arbitrarily large.

There are two difficulties. First, the choices that survive in one subbasis may be quite different from those in another. We will use a test for each transversal of a finite family of blocks. Second, even the remaining arms of a representation may be very sparse in a subbasis. We will first turn failure of a deletion into two simultaneous packet representations. Their numerical positions and their angles will then contradict each other.

## 2. The finite labels

Put $m=h-1\ge2$. We use the finite construction proved in [Sections 2, 3 and 5 of the preceding paper](POWERS.md#2-a-finite-complement-on-each-axis). We state the ingredients here. The two marker moduli in this version are $4m+8$ and $4m+9$ and the auxiliary primes exceed $4m+10$. These choices are independent of $C$ and of all block sizes below.

There are $m$ axes. On each axis $j$, the coarse group has one cyclic coordinate for each of $m+4$ colours, with unit vectors $e_c$. Put $\rho_j=me_0$. There is a set $S_j$ in this group such that

* every point is $s+e_c$ for some $s\in S_j$, and each $s\in S_j$ has at least one such translate with a unique decomposition,
* $\rho_j\in S_j$ and **every** translate $\rho_j+e_c$ has a unique decomposition,
* the only sum of at most $h$ units in $S_j$ is $\rho_j$, and it requires exactly $m$ copies of $e_0$.

For the proof, choose a minimal complement inside the available points of [Lemma 1](POWERS.md#2-a-finite-complement-on-each-axis).

A key $u$ consists of a two-coordinate marker $g$ and one colour $c_j$ per axis. Each axis has a second group, with a coordinate for each pair $(u,l)$, $0\le l<h$. Write $b_{u,l}$ for its unit vectors and $b_u=\sum_l b_{u,l}$. All individual coordinate moduli across all axes are distinct primes. Together with the marker moduli they are pairwise coprime. Let $Q$ be their product, including the markers.

The summand labels are as follows.

* An **arm** on axis $j$ has marker zero and is supported on $j$, with coarse component in $S_j$ and arbitrary second component. Its distinguished label has components $(\rho_j,0)$.
* An **anchor** $H_u$ has marker $g$ and components $(e_{c_j},b_u)$ on each axis.
* Read the second marker as a least nonnegative integer. A key is **low** at levels $0,1,2$ and **high** at all other levels. Only low keys have **packets**. The $l$-th label $F_{u,l}$ of such a packet has second component $b_{u,l}$ on every axis. At $l=0$ it has marker $(g_1,0)$ and uses the colours of $u$. At $l=1$ it has marker $(0,g_2)$, and at $l\ge2$ marker zero. All $l\ne0$ use colour zero.

A **core** has marker zero, coarse components in $S_j$ and arbitrary second components. Let $R$ denote the sum of the $m$ distinguished arms. A packet satisfies $\sum_l F_{u,l}=R+H_u$. The pin key $P$ has marker $(1,3)$ and all colours 1. The padding key $O$ has marker zero and all colours zero. The length-$k$ label of $x$ is

$$
\lambda_k(x)=[x]+kH_O,
$$

where brackets denote simultaneous reduction. These labels add when the lengths add. For a prescribed label and length there is exactly one residue class modulo $Q$. In particular zero has summand label $H_O$.

We record the rules we need. A missing axis is one on which no arm occurs. On it, counts in both groups are ordinary integer counts for sums of at most $h$ terms. The prime moduli prevent wraparound.

1. Every length-$h$ label can be written $X+H_u$ for a core $X$, by coarse coverage. Every core decomposes into one arm per axis.
2. A length-$m$ representation of a core contains no pin. Indeed it either has one arm per axis or has a missing axis. In the latter case the short-sum property forces all $m$ terms to be anchors or packet members, all with colour zero on every axis. Then the core is **clean**, meaning all its coarse components are $\rho_j$ and the coordinates $(P,0)$ are zero. For $R$ the second possibility is impossible because all second components of $R$ vanish. Thus a representation of $R$ consists of the distinguished arms.
3. A length-$h$ representation of a clean core plus $H_u$ for $u\ne P$ cannot use a pin. On a missing axis use the zero coordinate $(P,0)$. If all axes occur, the pin would be the extra term and the unique coarse decompositions together with the marker would force $u=P$.
4. For a **high** key $u$, any length-$h$ representation of $R+H_u$ consists of one anchor of $u$ and the $m$ distinguished arms. With a missing axis the coordinate $(u,0)$ forces the anchor since there is no packet of $u$. Otherwise the nonzero marker forces an extra special term, and the unique coarse decompositions force its key. Packet members are low. Removing the anchor leaves $R$.

These rules hold with zero allowed for padding. Distinct arms on different axes have different labels, no arm is an anchor, and the $h$ members of a packet are distinct. See [Full.lean](RichBasis/Powers/Full.lean), [Basics.lean](RichBasis/Wide/Basics.lean) and [Tests.lean](RichBasis/Wide/Tests.lean).

## 3. Two angular resolutions

Let $W,t$ be positive integers, $t\ge W$. We will choose $W$ and then $t$. Use the following notation.

$$
B_0=100(m+1),\quad K=100WB_0,\quad s=1/K,\quad
r_b=1/B_0=100Ws,\quad r_f=s/10,\quad \eta=s/1000.
$$

The subscripts denote broad and fine tests. Put $\sigma(r)=r/(100h)$. Angles lie on the circle of circumference $\ell=20H$, where

$$
b=100m,\qquad H=mb,\qquad P_0=10H.
$$

We use $\|x\|_\ell$ for distance to $\ell\mathbb Z$. Write $x\sim_r z$ for $\|x-z\|_\ell\le r$. All references to real intervals for an angle mean that a lift lies in that interval.

**Lemma 2.** There is a positive integer $M$ depending only on $m,Q$. After choosing $W$ there are a positive multiple $d$ of $Q$, a positive integer $M_f$ and a nondegenerate closed interval of frequencies $\theta$ with all the following properties.

* $\theta d\sim_{\eta/(4K)}s$.
* For every residue modulo $Q$ and every desired angle, every interval of $M$ consecutive integers has a member of that residue whose angle $\theta x$ is within $\sigma(r_b)$ of the desired angle.
* The same holds for $M_f$ and $\sigma(r_f)$.

**Proof.** For a progression step of angle $u$ with $0<\rho\le u\le r$, successive steps from a first point hit every angle to accuracy $r$ within $1+\lceil\ell/\rho\rceil$ steps. Indeed, lift the desired forward displacement into $[0,\ell)$ and divide by $u$, rounding down. For any step that is a multiple of $Q$, begin at the first integer of the required residue. This gives a bound in ordinary integers.

Choose $J$ so large that $(\ell+1)/J<\sigma(r_b)$. An unreduced step $\theta Q$ in $[\ell/J,(\ell+1)/J]$ gives the first gap bound $M$. After choosing $W$, take $B$ so large that $s/B<\sigma(r_f)$. Put $d=QJB$ and let

$$
B\ell+s-\eta/(4K)\le d\theta\le B\ell+s.
$$

This ensures the required bound on $\theta Q$. The step $QJ$ has reduced angle between $s/(2B)$ and $s/B$, so it gives $M_f$. The interval has positive length. $\square$

The order of choices in this lemma is important. The loss in the broad count is fixed **before** $W$ is increased. See [Gaps.lean](RichBasis/Wide/Gaps.lean) and [Rotation.lean](RichBasis/Wide/Rotation.lean).

## 4. Blocks, scales and tests

A block of length $k$ at $x$ consists of $x+jd$ for $0\le j<k$. All its terms have the same summand label. The set $A$ includes the following anchors.

* For a low key $u$, take one block of length $K$ at the representative $a_u\in[1,Q]$ of $H_u$.
* For every high key, including $P$, take finitely many **fixed** blocks of length $K$ with the appropriate label. Of these, $t$ are main blocks. The remaining blocks are two copies of a finite reserve specified below.
* At each stage $i\ge0$ add several groups of **moving** blocks of $P$. Each group consists of $t$ blocks of length $2K+1$.

Let $V=V_i$ be a large integer multiple of $Q$ at stage $i$. Put

$$
f=1000h,\quad U=fV,\quad G=fU,\quad D=fG,\quad N=hD.
$$

Write $N_i$ and similarly for the other quantities when indices are needed. Take $V_i$ larger than $Q+2Kd$, than every fixed anchor, and than $400hN_{i-1}$ when $i>0$. There is one upper group with all terms in $[N+3U,N+4U]$. For each point $w$ of a finite $1/100$-net of $[7H,13H]$ lying in $[6H,14H]$, there is a lower group with all terms in $[55U,56U]$. Use the same net at every stage. In particular all anchors from earlier stages are at most $2V$. The finitely many blocks of each fixed key and the blocks in any one moving group are disjoint.

At a stage choose a high key $u$ and a type of test. Let $n_i$ be the integer in $(N,N+Q]$ with $\lambda_h(n_i)=R+H_u$. The frequency $\theta_i$ is chosen in the interval of Lemma 2. Write $\phi(x)=\theta_i x$ and $\delta(x)=\phi(x)-\phi(n_i)$ at this stage.

The following are all the tests.

1. For a high key other than $P$, use a **fine test** for every choice of one index in each of its $t$ main blocks. Repeat each choice infinitely often.
2. For each individual fixed block of every high key other than $P$, use **broad tests** centred at the indices
   $$
   k_l=(500l+200)W,\qquad 0\le l\le 2h.
   $$
   Repeat each infinitely often. These are inside the block with over $100W$ positions to spare on the right.
3. For each moving group use a fine test for each choice of one index in each of its $t$ blocks. Each of these tests occurs **once**, strictly after the birth of the group.

For instance, encode the finite list of fixed tests and the finite list of moving test types, the latter including group and all chosen indices. For each $j\ge0$, place each code $c$ at $1+\langle j,c\rangle$ using an injective pairing of natural numbers at least its first argument. For a moving test, $j$ is the stage of birth. Use a fixed test in all unused slots.

### Angular assignments

We prescribe the angle of the base of each fixed high-key block and of each moving block born by this stage to within $\eta/2$. By Lemma 2, if the prescribed base angle is $v$, every index $j$ in that block then has angle within $\eta$ of $v+js$.

* In a fine test, give a tested block with chosen index $k$ base angle $-ks$. In a broad test give the selected block base angle $-k_l s$. Send the remaining main blocks of the tested key to $P_0$. The main blocks of other keys have base angle zero.
* Newly born lower groups have the base angles $w$ indexing them. The upper group and all older moving blocks outside the test have base angle $P_0$.
* Use the reserve angles described below, except that a broad test of a reserve block overrides its own assignment. The other copy is still available.

Put $r=r_b$ or $r_f$ according to the test. Call a phase **possible** at the test if it belongs to

$$
[-1.1r,1.1r]\ \cup\ [-H-m,-90m]\pmod\ell. \tag{2}
$$

The purpose of the reserves is to cover all other targets without giving any extra choice at the test. For every angle $\delta$ lifted to $[-10H,10H]$ with $|\delta|>0.8r$, we need $t$ anchors of the chosen high key, in fixed blocks, such that

$$
\delta-\phi(x)\sim_{0.9r}0
\quad\text{or}\quad
\delta-\phi(x)\sim_{1/2}H. \tag{3}
$$

Here are ideal assignments, with $t$ separate blocks at each choice.

| Range | Prescribed position |
| --- | --- |
| $\delta>0.8r$ | First index at $\delta+r/2$ |
| $-10m\le \delta<-0.8r$ | Last index at $\delta-r/2$ |
| $\delta<-10m$ | First index at $\delta-H$ |

For the last-index prescription subtract $(K-1)s$ to get the base angle. Round each base angle to a finite mesh of accuracy $\eta$ on $[-\ell,\ell]$. It suffices to retain those rounded assignments actually needed, with two copies of $t$ blocks per mesh point. The same finite stock can be used for both radii by filling unused positions with base angle $P_0$.

The selected index now has angular error at most $2\eta$ from the table, which gives (3). In the first two rows the contiguous block extends away from zero, has span less than 1 before rounding, and starts at distance greater than $1.3r$ from zero at its nearer end. In the third row the entire block is below $-H-10m+1+2\eta$. Thus no reserve index meets (2), even allowing for the circular wrap. The same exclusion holds for blocks sent to $P_0$ or to the net in $[6H,14H]$.

When $|\delta|\le0.8r$, the $t$ selected fine positions or the $t$ zero assignments on an untested key give the first option in (3). In a broad test on the tested key use the $W$ indices $k_l,\ldots,k_l+W-1$ instead. Their ideal angles lie in $[0,Ws]$ with $Ws=r_b/100$. Conversely a possible index in a broad test must satisfy $|(j-k_l)s|\le 2r_b$. These $2h+1$ windows are disjoint since adjacent centres have separation $5r_b$ in angle. In a fine test only the selected position in a tested block is possible since $s=10r_f$ and the span is at most 2. We used $2\eta\le0.02r$ throughout.

### Realizing the assignments

The integer positions can be fixed in advance. We explain why the many assignments at later stages do not conflict. For prescribed positions $x_0,x_1,\ldots$ growing with a sufficiently large fixed ratio, every finite prefix of angle assignments with tolerance $\epsilon>0$ is realizable by a frequency in the original interval. Indeed, on an interval of length at least $(\ell+\epsilon)/x_j$ the angle at $x_j$ travels far enough to contain an entire interval of length $\epsilon$ beginning at the desired angle modulo $\ell$. Restrict to its preimage of length $\epsilon/x_j$ and continue. Take $x_0$ large enough for the first step. Arbitrarily large positions of any prescribed label exist by the residue construction.

List first all fixed block bases, then at each stage a separate **offset** for each new moving block, followed by $V_i$. Give the offsets label $H_P$ and take $V_i$ divisible by $Q$. The moving bases are their offsets plus $55U$ or $N+3U$. These added quantities are multiples of $V_i$ with fixed integer multipliers at most $J_*=(hf^2+60)f$. In every finite prefix ending at $V_i$, prescribe angle zero to every $V_j$ in it and the desired base angles to the offsets. With $\epsilon=\eta/(4J_*)$ the error at a base is at most $\eta/2$. Increase the successive ratios to exceed $400h^2 f^3$ and the first position to exceed $Q+2Kd$. This gives all stated bounds and separation. The frequency can be chosen afresh for each stage.

See [Schedule.lean](RichBasis/Wide/Schedule.lean), [TestsPhase.lean](RichBasis/Wide/TestsPhase.lean), [Nets.lean](RichBasis/Wide/Nets.lean), [Lacunary.lean](RichBasis/Wide/Lacunary.lean), [Offsets.lean](RichBasis/Wide/Offsets.lean) and [Supply.lean](RichBasis/Wide/Supply.lean).

## 5. The remaining summands and the tests

We complete the definition of $A$. All summands are positive. In all membership conditions use $\lambda_1$.

**Arms.** Take every integer with a nondistinguished arm label. For a distinguished arm on axis $j$, impose the following rule at every stage. Use axis zero as pivot. Put $\phi_j(x)=\phi(x)$ for $j\ne0$ and $\phi_0(x)=\delta(x)$. Let $r_0=r$ and $r_j=\sigma(r)$ for $j\ne0$. At least one of the three lines must hold.

$$
\begin{aligned}
x&\le N/m-100U,\\
x&\ge N+10U,\\
x&\le N/m+20U/m
\quad\text{and}\quad
\big(\phi_j(x)\sim_{r_j}0\ \text{or}\ \phi_j(x)\sim_1 b\big).
\end{aligned} \tag{4}
$$

We call the last two angular options narrow and wide. For $V_i\le x\le U_{i+1}$, it suffices to check the rule at stage $i$. Earlier stages admit the second line and later ones the first.

**Packets.** For each low key $u$, set $g=G$ if its level is 2 and $g=0$ otherwise. Take an integer with label $F_{u,l}$ if it satisfies the corresponding rule at **some** stage.

* For $l\ne0$ require $D+g\le x\le D+g+V$ and $\phi(x)\sim_{\sigma(1)}0$.
* For $l=0$ require $D-113U\le x+mg\le D+14U$ and
  $$
  \|\delta(x)-\phi(a_u)-H\|_\ell>1/5. \tag{5}
  $$

There are no other terms. See [Set.lean](RichBasis/Wide/Set.lean).

**Lemma 3.** Suppose $y$ is a sum of the $m$ distinguished arms and $N-78U\le y\le N+9U$. Then $\delta(y)$ has a lift in

$$
[-1.1r,1.1r]\ \cup\ [90m,H+m].
$$

**Proof.** The second line of (4) overshoots. If even one summand is at most $N/m-100U$, the upper bound in the third line for the others gives a total at most $N-80U$. Thus all terms satisfy the third line. Sum their angular lifts. If all are narrow the total absolute error is at most $r+(m-1)\sigma(r)\le1.1r$. Otherwise at least one contributes at least $100m-1$ while the negative contributions total at worst $-1.1r$. The sum is at most $m(100m+1)=H+m$. $\square$

**Lemma 4.** Let $B\subseteq A$ be a basis under any of the three conventions. Add zero to $B$ for padding in the at-most case only. Then

1. for each high key other than $P$, at least one of its main blocks is wholly in $B$,
2. every fixed block of every high key other than $P$ has at least $2h+1$ terms in $B$,
3. in every sufficiently late moving group at least one block is wholly in $B$.

**Proof.** Take a test $n_i$ above the basis threshold. By the high-key rule its representation consists of one anchor $x$ of the tested key and $m$ distinguished arms. No future moving anchor or current upper anchor fits. All others satisfy $x\le60U$, so Lemma 3 applies to $n_i-x$. As $\delta(n_i-x)=-\phi(x)$, the anchor satisfies (2).

For a fine test, one of its selected indices must therefore occur in $B$. If none of the tested blocks were full, choosing a missing index in each would contradict this. Every fixed transversal is tested arbitrarily late. For a sufficiently late moving group every one of its tests is beyond the threshold since they all follow its birth. The broad tests force one surviving term in each of the $2h+1$ disjoint index windows. This proves the lemma. $\square$

The same test rule excludes padding in any representation of $n_i$ in $A$. Thus $A$ cannot have order at most $h-1$. There is also a simple reason for the upper bound in Theorem 9. Fix any high key $u\ne P$ and let $F$ be its finite stock of anchors. The equation $\lambda_h(n)=R+H_u$ defines a residue class modulo $Q$. On this class one term comes from $F$, and after subtracting it, the first $m-1$ terms in any ordering of the remaining terms determine the last. Each has at most $n$ choices since the subtracted term is positive. This bounds the number of multisets by $|F|n^{m-1}$.

See [StripeSum.lean](RichBasis/Wide/StripeSum.lean), [Blocks.lean](RichBasis/Wide/Blocks.lean) and [Progression.lean](RichBasis/Wide/Progression.lean).

## 6. Counting every large target

Use the window $U_i\le n<U_{i+1}$. Put

$$
L=100h^2 f^3,\qquad T=\lfloor n/L\rfloor,\qquad
q=\lfloor T/M\rfloor,\qquad q_f=\lfloor T/M_f\rfloor .
$$

We may take $n$ sufficiently large that $q\ge W$ and $q_f\ge1$. At this stage any prescribed summand label in a free interval of $T$ consecutive integers can be realized in at least $q$ ways at angular accuracy $\sigma(r_b)$ and at least $q_f$ ways at accuracy $\sigma(r_f)$, by Lemma 2 on successive disjoint subintervals.

Write $\lambda_h(n)=X+H_u$ with $X$ a core. In the arm constructions we begin with an anchor $x\le2V$ of label $H_u$, so the remaining $m$ labels are the arms of $X$. Write $y=n-x$. There are $m-1$ free arm choices. Their labels and the sum determine the label of the remaining term, or pivot, by cancellation. All $h$ labels are distinct. For fixed $n,X,u$, the resulting unordered set recovers both $x$ and every free choice by its label. The same argument works in a given packet. We therefore multiply the numbers of choices directly.

### The numerical intervals

Here are details guaranteeing enough room even if successive stages are extremely far apart. If $n\le100hN$ then $T\le V$. In all cases $100h^2T\le n$. The normal balanced construction chooses the free terms in

$$
(\lfloor Z/m\rfloor,\lfloor Z/m\rfloor+T].
$$

Usually $Z=y$. In one mixed case $Z=N$ with $N-200mU\le y\le N$. In both cases

$$
n\le2Z,\quad Z+mT\le2n,\quad y\le Z,\quad 4m(Z-y)\le n .
$$

For the mixed case these follow from $N\ge10^6m^2 U$ and $x\le2V$. For each free term $v$ we have $Z<mv\le Z+mT$. Multiplying the pivot by $m$ gives a value between $Z-m(Z-y)-m(m-1)T$ and $Z-m(Z-y)$. Thus **all** these terms have $n/5\le mv\le2n$, hence $V\le v\le n$. It suffices to check (4) here.

### Away from the central case

For a high key use the first $W$ positions of a fixed main block. For a low key use the first $W$ positions of its single block. The following constructions work separately for each such $x$, with at least $q$ choices per free term.

* If $n>100hN$, balance at $Z=y$. Every term is above $N+10U$ by the preceding estimate.
* Otherwise $T\le V$. When $X\ne R$, take any nondistinguished arm as pivot and the free terms in $(V,V+T]$. These are in the first line of (4) and the pivot is positive. This construction also works when $y\ge N+12U$, using the second line for the pivot.
* If $y\le N-200mU$, balance at $Z=y$. Then $mv\le y+mT\le N-100mU$ for each term.
* If $N-200mU\le y\le N-110U$, balance at $Z=N$. Take the nonpivot arms in their wide angular intervals, with pivot axis zero. They meet the upper bound in (4). For the pivot, $mv\le N-m(N-y)\le N-110mU$, so it needs no angular restriction.

These cases give at least $Wq^{m-1}$ representations whenever $n$ lies outside $[N-110U,N+13U]$ or $X\ne R$.

### In the central case

Now $X=R$ and $N-110U\le n\le N+13U$. Balance at $Z=y$ with axis zero as pivot. The numerical upper limit in (4) holds since $mv\le y+mT\le N+20U$.

For a high key, apply (3) with $\delta=\delta(n)$. All selected anchors are fixed or older moving anchors, so are at most $2V$. For the first option choose the $m-1$ nonpivot terms at angle zero to accuracy $\sigma(r)$. The pivot has error at most $0.9r+(m-1)\sigma(r)\le r$. For the second option choose the $m-1$ angles at $b$ to the same accuracy. The pivot is within $1/2+(m-1)\sigma(r)\le1$ of $b$. We get at least $tq_f^{m-1}$ representations in a fine test, and at least $Wq^{m-1}$ in a broad test.

For a low key first consider $y_0=n-a_u$. If $\delta(y_0)\sim_{2/5}H$, then every $x=a_u+jd$ for $0\le j<W$ has $\delta(n-x)\sim_{1/2}H$ since $\phi(jd)\sim_{1/20}0$. Use the wide construction with accuracy $\sigma(r_b)$ on each free arm. This again gives $Wq^{m-1}$.

Otherwise take the packet of $u$. For all $m$ nonzero indices, choose values in $(D+g,D+g+T]$ at angle zero to accuracy $\sigma(1)$. At least $q$ choices are available for each. Their sum lies between $m(D+g)$ and $m(D+g)+mV$. The pivot $v$ defined by subtraction therefore satisfies $D-113U\le v+mg\le D+14U$ and is positive. If (5) failed, adding the free angular errors would give $\delta(y_0)\sim_{1/5+m\sigma(1)}H$, contradicting the case assumption. The pivot label is correct by the packet identity. Thus $q^m\ge Wq^{m-1}$ representations are available.

### Choosing the sizes

Fix a positive integer $c\ge C$. Choose $M$ by Lemma 2 before choosing

$$
W=c(2LM)^{m-1}.
$$

Now obtain $d,M_f$ and the frequency interval. Choose $t=W+c(2LM_f)^{m-1}$. Only after this do we need the finite stocks, the test schedule and the actual positions. Since $n\le 2LMq$ and $n\le 2LM_fq_f$ for sufficiently large $n$, **both** counts above are at least $cn^{m-1}$. This proves the required estimate and the basis assertion.

See [Counting.lean](RichBasis/Wide/Counting.lean), [Boxes.lean](RichBasis/Wide/Boxes.lean), [Middle.lean](RichBasis/Wide/Middle.lean), [PacketCount.lean](RichBasis/Wide/PacketCount.lean), [Lower.lean](RichBasis/Wide/Lower.lean) and [Constants.lean](RichBasis/Wide/Constants.lean).

## 7. Translating a failed deletion

Fix a subbasis $B$ with the padding convention of Lemma 4. Choose a full moving block from some sufficiently late upper group and let $p$ be its middle term, of index $K$. We will show that $B'=B\setminus\{p\}$ still represents every sufficiently large integer. All the arguments use only representations available under the chosen convention, with distinct terms throughout in the distinct case.

Let $n$ be large and suppose that every representation of $n$ in $B$ uses $p$. Choose one with **the fewest occurrences** of $p$. It cannot contain a high anchor $q$ of a key other than $P$. Indeed, replace $q$ by a surviving $q'$ in its block and one $p$ by $p'=p+q-q'$. The change in index is at most $K-1$ and our block at $p$ is full in $B$. Choose $q'$ so that neither new value is in the old representation. At most $h$ choices are excluded for each new value. Lemma 4 gives $2h+1$ surviving values. The two new values have different labels, so this also preserves distinctness. We have reduced the number of occurrences of $p$, a contradiction.

All second markers in this chosen representation are therefore between 0 and 3. One of them is 3. Their sum is between 3 and $3h<4m+9$, so there is no wraparound. Write

$$
\lambda_h(n)=X+H_u,\qquad X\ \text{a core}.
$$

The key $u$ must be high. A block is **available** if its first $K$ positions are in $B'$. Every high key has a fixed choice of an available block by Lemma 4, using another sufficiently late group for $P$. Take $n$ large enough that subtracting the base of any of those finitely many chosen blocks leaves at least the basis threshold of $B$.

**Lemma 5.** Let $x$ be the base of any available block of $u$ with $y=n-x$ at least the threshold. Then $u=P$, $X=R$, and the following two representations exist. For each of the levels 1 and 2, there is a low key $v$ of that level such that $y+a_v$ is the sum of a complete packet of $v$, one integer of each packet label satisfying its numerical and angular rule. At this point the stages for the entries may differ.

**Proof.** For every axis choose a colour giving the coarse component of $X$ a unique translate. Use this same colour array with each of the $m+1$ markers $(r+2,l)$, $0\le r\le m$, first with $l=1$ and then with $l=2$. Write $v$ for such a key. Represent $y+a_v$ in $B$.

If it uses its own anchor at $a_v+jd$, replace that term by $x+jd$. The sum becomes $n$, and the remaining $m$ terms have label $X$. Thus they contain no pin. The replacement belongs to $B'$. If $u=P$, no collision with these terms is possible. If $u\ne P$ and the terms are arms, collision is again impossible. In the remaining case $X$ is clean, so by rule 3 in Section 2 the original target $n$ could not have used $p$ at all. Thus no translation can use its own anchor.

Each translation must have a missing axis. Otherwise, the additional term after selecting one arm per axis is special by its marker. The unique coarse translates identify its key as $v$, and the two nonzero marker coordinates exclude a packet member. This would be the omitted anchor.

Two translations in the same family share a missing axis, by the pigeonhole principle. Take their distinct keys $v,w$ and compare their labels $X+H_v$ and $X+H_w$ on this axis. At every coordinate $(v,l')$ the first count is one more than the second, over the integers. Hence every bit of $v$ occurs in the first representation. Since it has no anchor of $v$, there is one term for each of its $h$ packet labels. These exhaust the terms and the packet identity gives $X=R$. Finally $R$ is clean, so rule 3 forces $u=P$. $\square$

Call $y$ **blocked** when both packet sums from Lemma 5 exist. In particular a failure of deletion makes $n-x$ blocked for every sufficiently small available base $x$ of $P$.

See [Swaps.lean](RichBasis/Wide/Swaps.lean), [Translations.lean](RichBasis/Wide/Translations.lean) and [Pin.lean](RichBasis/Wide/Pin.lean).

## 8. Reading and escaping the obstruction

**Lemma 6.** If $U_i/2\le y\le U_{i+1}$ is blocked, then at stage $i$

$$
N-115U\le y\le N+16U,\qquad \|\delta(y)-H\|_\ell>3/20. \tag{6}
$$

**Proof.** Every term of a packet at stage $j$ is between $3U_j$ and $2N_j$. For the two sums $y+a_v$ no future term fits and every earlier term is at most $V_i$. In one packet let $c$ be the number of current terms, and $p_0=h$ if its pivot is current and $p_0=0$ otherwise. The nonpivot terms of this stage are within $V$ above $D+g$. The pivot when current is in $[D-mg-113U,D-mg+14U]$. Adding the errors of all terms and allowing for $a_v\le Q$ gives

$$
-115U\ \le\ y+p_0g-cD-cg\ \le\ 16U.
$$

Here $1\le c\le h$ since $hV<U/2$. Let $c_1,c_2$ be the two counts. The first packet has $g=0$, the second $g=G$. Thus $|(c_1-c_2)D|\le hG+131U<D$. The counts are equal. Now $|(c_2-p_0)G|\le131U<G$, so $c_2=p_0=h$. Both packets are entirely current.

The first gives the numerical interval in (6). If $\delta(y)\sim_{3/20}H$, subtracting the $m$ free angles from this packet would place $\delta(x)-\phi(a_v)$ for its pivot $x$ within $3/20+m\sigma(1)<1/5$ of $H$. This contradicts (5). $\square$

We finish the proof of Theorem 9. Take $U_i\le n<U_{i+1}$ with $i$ sufficiently large. The chosen pin $p$, the fixed available bases and the threshold of $B$ are all negligible compared with $V_i$. The group of $p$ has finished its finite list of tests, so

$$
\phi(p)\sim_{1/100}P_0+1
$$

by the middle index $K$ and $Ks=1$. Each current group has an available block by Lemma 4.

Apply Lemmas 5 and 6 to a fixed available base of $P$. They give $u=P$, $X=R$ and

$$
N-115U\le n\le N+17U.
$$

If $n>N+6U$, take an available base $x$ of the current upper group. Then $2U<n-x\le14U$, above the threshold and below the interval in (6). This contradicts blockage. If $n<N-60U$, an available lower-group base $x$ gives $U<n-x<N-115U$, again impossible.

In the remaining range, $n-p$ is a sum of the distinguished arms by rule 4 since the original representation uses $p$. It lies between $N-78U$ and $N+9U$. By Lemma 3 let $z\in[-1,H+m]$ lift $\delta(n-p)$. We have

$$
7H\le z+P_0+1-H\le 13H .
$$

Choose a net point $w$ within $1/100$ of this value. In the lower group indexed by $w$ take an available base $x$. Then $\phi(x)\sim_{1/100} w$ and

$$
\delta(n-x)\sim_{3/100} H.
$$

The remainder is above the basis threshold, is between $U$ and $U_{i+1}$, and violates the angular exclusion in (6). This last contradiction proves that $p$ can be removed. In the padded convention suppress the zeros after the repair. Every subbasis under each convention therefore fails to be minimal. $\square$

See [Zones.lean](RichBasis/Wide/Zones.lean), [Sealed.lean](RichBasis/Wide/Sealed.lean), [Escape.lean](RichBasis/Wide/Escape.lean) and [Nonminimal.lean](RichBasis/Wide/Nonminimal.lean).

## 9. Interpretation and credit

The [1987 question on sufficient growth](https://users.renyi.hu/~p_erdos/1987-25.pdf#page=7) is addressed by [Theorem 5](THRESHOLD.md). The present result determines the effect of every fixed coefficient in the power family. It leaves room between $Cn^{h-2}$ and $n^{h-2+\varepsilon}$ for factors tending to infinity more slowly than every positive power. The finite set $F$ in Theorem 9 bounds the number of pairwise disjoint representations along a progression. Our lower bound is for the **total** count.

The negative logarithmic answer and its Lean proof predate this work. See [David Turturean](https://github.com/davidturturean/erdos-870) and [Bennet Luis Koch](https://doi.org/10.5281/zenodo.24667305) for earlier counterexamples, [George Vengrovski](https://hexagonmath.org/2612.06338v1) for disjoint counts and [the earlier comparison](PROOF.md#6-scope-and-earlier-work). The finite labels and private translations build on [Theorem 7 in this project](POWERS.md).

The account owner commissioned and authorized the project and its submission. OpenAI Codex developed the argument, wrote the exposition and Lean files and conducted the local checks. Independent assessment of the mathematics, attribution, priority and scope of the prize is requested.
