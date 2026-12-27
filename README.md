# Many representations and unavoidable summands

This repository contains a quantitative theorem about additive bases, the complete proofs of [the construction](PROOF.md) and [its sharpness for cofinite subbases](ENDPOINT.md) and a Lean 4 formalization. It covers the logarithmic question in [Erdős problem 870](https://www.erdosproblems.com/870), corresponding to [JSP-000721](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md#JSP-000721).

For every integer $h\ge3$ and every prescribed $f(n)=o(n^{h-2})$, there is an additive basis $A$ of positive integers whose subbases of order $h$ are **precisely its cofinite subsets**. For every such subset $B$ and every $c>0$, each sufficiently large $n$ has at least $c|f(n)|$ representations by **unordered sets of $h$ distinct elements** of $B$.

Consequently, arbitrarily large constant multiples of $\log n$ cannot ensure a minimal subbasis. Even allowing repeated summands and fewer than $h$ of them in the definition of a subbasis does not help. The least order of the constructed set is $h$.

**The power $h-2$ is sharp for the cofinite conclusion.** Suppose the number of representations by at most $h$ summands, even allowing repetitions, is at least a fixed positive multiple of $n^{h-2}$ for every sufficiently large $n$. There is then a subbasis omitting infinitely many elements. The [simultaneous deletion theorem](ENDPOINT.md#1-a-converse-at-the-critical-scale) gives a finite estimate valid for all orders and targets. A fixed positive multiple at order three can still fail to guarantee a minimal subbasis.

**Supplement on order three.** [Theorem 4](LINEAR.md) gives a different example. Every sufficiently large $n$ has at least $n/1\,600\,000\,000\,000$ unordered representations by three distinct elements. Every subbasis of order three contains all but finitely many members of a prescribed sequence, yet it can discard any finite selection of them. Thus there is no minimal subbasis either for at most three terms or for exactly three terms, allowing repetition. All representations of certain test integers share a term. This is a result about the total count.

## Inspect the formal statement

All names below are in the `RichBasis` namespace.

| Result | Source |
| --- | --- |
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

The submitting repository owner is [jackanderson123456](https://github.com/jackanderson123456). The owner commissioned and authorized this work and its submission. OpenAI Codex carried out the literature search, devised the quantitative construction, converse and linear example using the background cited above, wrote the mathematical exposition and Lean sources, and ran the verification. This is an AI-generated contribution. No human coauthor, prior independent review or priority for the original problem is asserted. No third-party Lean proof files were imported or copied into this project.
