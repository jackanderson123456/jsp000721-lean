# Many representations and unavoidable summands

This repository gives sufficient conditions and counterexamples for minimal additive subbases, with complete proofs and Lean 4 formalizations. It covers the logarithmic question in [Erdős problem 870](https://www.erdosproblems.com/870), corresponding to [JSP-000721](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md#JSP-000721).

## Two bounds beyond powers

Let $h$ be the order. All bounds here hold for every sufficiently large target. There is still a gap between the two multipliers below.

* **Sufficient condition for $h\ge2$.** [Theorems 13 and 14](SIMULTANEOUS.md) give a constant $K_h>0$ for which the following lower bound, for any $c>0$, suffices even counting unordered multisets of at most $h$ terms with repetition.

$$
c\,n^{h-2}\exp\bigl(K_h(\log n)^{1-1/(h(h+2))}\bigr).
$$

One positive subset is minimal for **all three conventions**. It covers every large target by $h$ distinct summands. For each retained element, arbitrarily large targets have just one representation even allowing shorter sums and repetitions, and that representation uses the element and has $h$ distinct terms. The extra factor above $n^{h-2}$ is smaller in order than every positive power of $n$.

* **Counterexample for $h\ge3$.** [Theorems 11 and 12](DIVERGENCE.md) give one basis of least order $h$ whose count of unordered sets of $h$ distinct summands is at least

$$
c_h\, n^{h-2}\frac{\log\log n}{\log\log\log n}
$$

for some $c_h>0$. It has no minimal subbasis of order $h$ under **any** of the three conventions. This same example exceeds every fixed coefficient at the critical power. The rate also measures, up to constants along a sequence, how many elements one must delete to destroy coverage at a target.

For $h\ge3$ the two results give the exact power criterion below also for the distinct-terms convention and for a common minimal subbasis. The Lean statements are in [Strict](RichBasis/Strict/Theorem.lean) and [Rising](RichBasis/Rising/Theorem.lean).

## Earlier results in this project

**The sharp power criterion for every fixed coefficient.** Fix any order $h\ge3$ and any $C>0$. For which real $\alpha$ does an eventual lower bound $C n^\alpha$ on the number of unordered representations guarantee a minimal subbasis of order $h$? [Theorem 9 and Corollary 10](COEFFICIENT.md) give the answer

$$
\alpha>h-2.
$$

This holds for at most $h$ summands with repetition, and also for exactly $h$ summands with repetition. At equality, **however large the prescribed coefficient**, a basis of least order $h$ can satisfy the bound even counting only $h$-element subsets and yet have no minimal subbasis under any of the three conventions. On an entire infinite arithmetic progression the count is also bounded above by a constant times $n^{h-2}$. The construction depends on $C$. See the [Lean statements](RichBasis/Wide/Theorem.lean).

[Theorem 7 and Corollary 8](POWERS.md) give an earlier construction with one coefficient per order and an explicit criterion for which of the specified summands can be discarded from each subbasis.

**Sufficient growth for minimality.** [Theorem 5 and its proof](THRESHOLD.md) answer the [1987 sufficient-function question, p. 93](https://users.renyi.hu/~p_erdos/1987-25.pdf#page=7). Let $h\ge2$ and fix $c,\varepsilon>0$. Suppose every sufficiently large $n$ has at least $c n^{h-2+\varepsilon}$ unordered representations by **at most** $h$ elements of $A\subseteq\mathbb N_0$, allowing repetition. Then some $B\subseteq A\setminus\{0\}$ is **simultaneously minimal** for exactly $h$ and for at most $h$ terms. For each $a\in B$, arbitrarily large $z\in B$ give a sum $a+(h-1)z$ whose displayed representation is unique even among short sums. [An explicit family](THRESHOLD.md#9-why-the-sufficient-condition-has-examples) of least order $h$ meets the hypothesis for every $0<\varepsilon<1$.

[Theorem 1](PROOF.md) gives the negative result. For every integer $h\ge3$ and every prescribed $f(n)=o(n^{h-2})$, there is an additive basis $A$ of positive integers whose subbases of order $h$ are **precisely its cofinite subsets**. For every such subset $B$ and every $c>0$, each sufficiently large $n$ has at least $c|f(n)|$ representations by **unordered sets of $h$ distinct elements** of $B$.

Consequently, arbitrarily large constant multiples of $\log n$ cannot ensure a minimal subbasis. Even allowing repeated summands and fewer than $h$ of them in the definition of a subbasis does not help. The least order of the constructed set is $h$.

**The power $h-2$ is sharp for the cofinite conclusion.** Suppose the number of representations by at most $h$ summands, even allowing repetitions, is at least a fixed positive multiple of $n^{h-2}$ for every sufficiently large $n$. There is then a subbasis omitting infinitely many elements. The [simultaneous deletion theorem](ENDPOINT.md#1-a-converse-at-the-critical-scale) gives a finite estimate valid for all orders and targets. Theorem 7 shows why this deletion result alone does not imply the existence of a minimal subbasis.

**Supplement on order three.** [Theorem 4](LINEAR.md) gives a different example. Every sufficiently large $n$ has at least $n/1\,600\,000\,000\,000$ unordered representations by three distinct elements. Every subbasis of order three contains all but finitely many members of a prescribed sequence, yet it can discard any finite selection of them. Thus there is no minimal subbasis either for at most three terms or for exactly three terms, allowing repetition. All representations of certain test integers share a term. This is a result about the total count.

## Inspect the formal statement

All names below are in the `RichBasis` namespace.

| Result | Source |
| --- | --- |
| `slow_simultaneous`, `power_simultaneous`, `simultaneous_iff`, `fixed_distinct_iff` | [Strict/Theorem.lean](RichBasis/Strict/Theorem.lean) |
| Separated summands, uniqueness, subpower estimate | [Separated](RichBasis/Strict/Separated.lean), [Force](RichBasis/Strict/Force.lean), [Growth](RichBasis/Strict/Growth.lean), [Slow](RichBasis/Strict/Slow.lean) |
| `critical_divergence`, `critical_resilience` | [Rising/Theorem.lean](RichBasis/Rising/Theorem.lean) |
| Growing test lists, nonminimality and matching rates | [Catalog](RichBasis/Rising/Catalog.lean), [Force](RichBasis/Rising/Force.lean), [Rate](RichBasis/Rising/Rate.lean), [Matching](RichBasis/Rising/Matching.lean) |
| `critical_arbitrary`, `fixed_power_iff`, `fixed_exact_iff` | [Wide/Theorem.lean](RichBasis/Wide/Theorem.lean) |
| The coefficient and counts in every interval | [Constants.lean](RichBasis/Wide/Constants.lean), [Lower.lean](RichBasis/Wide/Lower.lean), [Progression.lean](RichBasis/Wide/Progression.lean) |
| The set, tests and surviving blocks | [Set.lean](RichBasis/Wide/Set.lean), [Blocks.lean](RichBasis/Wide/Blocks.lean) |
| Simultaneous translations and removal in every subbasis | [Translations.lean](RichBasis/Wide/Translations.lean), [Escape.lean](RichBasis/Wide/Escape.lean), [Nonminimal.lean](RichBasis/Wide/Nonminimal.lean) |
| `power_iff`, `critical_counterexample` | [Powers/Theorem.lean](RichBasis/Powers/Theorem.lean) |
| The three pin deletion criteria and least order | [Pruning.lean](RichBasis/Powers/Pruning.lean), [Repair.lean](RichBasis/Powers/Repair.lean) |
| Critical lower and upper counts | [CountAll.lean](RichBasis/Powers/CountAll.lean), [TestCount.lean](RichBasis/Powers/TestCount.lean) |
| Construction and forced translations | [Integers.lean](RichBasis/Powers/Integers.lean), [Recover.lean](RichBasis/Powers/Recover.lean), [Pins.lean](RichBasis/Powers/Pins.lean) |
| `power_sufficient`, `power_exact`, `power_anchors` | [Threshold/Theorem.lean](RichBasis/Threshold/Theorem.lean) |
| `sufficient_function` with a non-vacuity witness | [Function.lean](RichBasis/Threshold/Function.lean), [Example.lean](RichBasis/Threshold/Example.lean) |
| `above_power`, `below_power`, `third_power_iff` | [Boundary.lean](RichBasis/Threshold/Boundary.lean) |
| Finite selection and the passage to a minimal basis | [Select.lean](RichBasis/Threshold/Select.lean), [Pass.lean](RichBasis/Threshold/Pass.lean), [Limit.lean](RichBasis/Threshold/Limit.lean) |
| `linear_counterexample`, test upper bound and infinite omission | [Linear/Theorem.lean](RichBasis/Linear/Theorem.lean) |
| `Linear.pin_criterion`, arbitrary subbases and deletions | [Minimal.lean](RichBasis/Linear/Minimal.lean), [Removal.lean](RichBasis/Linear/Removal.lean), [Forced.lean](RichBasis/Linear/Forced.lean) |
| Linear lower bound for unordered triples | [TripleCount.lean](RichBasis/Linear/TripleCount.lean), [PairCount.lean](RichBasis/Linear/PairCount.lean), [Progression.lean](RichBasis/Linear/Progression.lean) |
| Finite checks, translated targets and scales | [Tables.lean](RichBasis/Linear/Tables.lean), [Pairs.lean](RichBasis/Linear/Pairs.lean), [Geometry.lean](RichBasis/Linear/Geometry.lean), [Core.lean](RichBasis/Linear/Core.lean), [Residues.lean](RichBasis/Linear/Residues.lean) |
| `sharp_cofinite`, `critical`, `critical_family` and `simultaneous_deletion` | [Endpoint.lean](RichBasis/Endpoint.lean) |
| Deletion argument and count of lost multisets | [Density.lean](RichBasis/Density.lean), [Deletion.lean](RichBasis/Deletion.lean), [Multisets.lean](RichBasis/Multisets.lean) |
| `subcritical` for any prescribed little-oh function, and `logarithmic` | [Asymptotic.lean](RichBasis/Asymptotic.lean) |
| `arbitrary_loss` for any integer loss tending to infinity | [Construction.lean](RichBasis/Construction.lean) |
| `erdos_870`, `exact_version`, `distinct_version` and the at-most count | [Problem.lean](RichBasis/Problem.lean) |
| Basis conventions, `Robust`, `Robust.iff_cofinite` and `Robust.no_minimal` | [Basis.lean](RichBasis/Basis.lean) |
| Distinct-term representations and the injection into unordered sets | [Counting.lean](RichBasis/Counting.lean) |
| Every representation of a test integer uses its tested element | [Forcing.lean](RichBasis/Forcing.lean) |
| Coverage below, around and above a test integer | [Bands.lean](RichBasis/Bands.lean), [Central.lean](RichBasis/Central.lean), [Coverage.lean](RichBasis/Coverage.lean) |
| The scales and the well-founded infinite construction | [Scale.lean](RichBasis/Scale.lean), [Schedule.lean](RichBasis/Schedule.lean) |

The proof files are arranged in chronological order. The general endpoint theorem in [POWERS.md](POWERS.md) extends the earlier discussion of powers in [THRESHOLD.md](THRESHOLD.md). [COEFFICIENT.md](COEFFICIENT.md) settles the fixed-coefficient question for the two conventions with repetition. [DIVERGENCE.md](DIVERGENCE.md) and [SIMULTANEOUS.md](SIMULTANEOUS.md) extend the results beyond powers.

## Reproduce

Use the commit under review. The toolchain is Lean 4.31.0 and the exact mathlib revision is `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. The manifest pins all dependencies. With Elan and Git available, run the following in the checkout.

```sh
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker --fresh --verbose Audit
```

[Audit.lean](Audit.lean) imports the project and prints the axiom dependencies of the main theorems. Every reported list is a subset of `[propext, Classical.choice, Quot.sound]`. The mathematical interpretation, originality and eligibility for any prize remain subject to review.

## Prior work and contributions

The original logarithmic question already had negative answers and Lean proofs. [Section 6 of the proof](PROOF.md#6-scope-and-earlier-work) discusses Turturean, Koch and Vengrovski. In particular, Koch obtained the cofinite characterization with polynomial counts. Here the lower bound can dominate every constant multiple of a prescribed $o(n^{h-2})$ function. Vengrovski's result concerns pairwise disjoint representations, a different statistic.

The submitting repository owner is [jackanderson123456](https://github.com/jackanderson123456). The owner commissioned and authorized this work and its submission. OpenAI Codex carried out the literature search, devised the quantitative construction, converse, linear example, sufficient-condition proofs, critical counterexamples, and the two bounds beyond powers using the background cited above, wrote the mathematical exposition and Lean sources, and ran the verification. This is an AI-generated contribution. No human coauthor, prior independent review or priority for the original problem is asserted. No third-party Lean proof files were imported or copied into this project.
