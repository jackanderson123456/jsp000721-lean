# Many representations and unavoidable summands

This repository contains a quantitative theorem about additive bases, a complete [mathematical proof](PROOF.md) and a Lean 4 formalization. It covers the logarithmic question in [Erdős problem 870](https://www.erdosproblems.com/870), corresponding to [JSP-000721](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md#JSP-000721).

For every integer $h\ge3$ and every prescribed $f(n)=o(n^{h-2})$, there is an additive basis $A$ of positive integers whose subbases of order $h$ are **precisely its cofinite subsets**. For every such subset $B$ and every $c>0$, each sufficiently large $n$ has at least $c|f(n)|$ representations by **unordered sets of $h$ distinct elements** of $B$.

Consequently, arbitrarily large constant multiples of $\log n$ cannot ensure a minimal subbasis. Even allowing repeated summands and fewer than $h$ of them in the definition of a subbasis does not help. The least order of the constructed set is $h$.

## Inspect the formal statement

All names below are in the `RichBasis` namespace.

| Result | Source |
| --- | --- |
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

[Audit.lean](Audit.lean) imports the project and prints the axiom dependencies of the main theorems. The expected list is `[propext, Classical.choice, Quot.sound]`. The mathematical interpretation, originality and eligibility for any prize remain subject to review.

## Prior work and contributions

The original logarithmic question already had negative answers and Lean proofs. [Section 6 of the proof](PROOF.md#6-scope-and-earlier-work) discusses Turturean, Koch and Vengrovski. In particular, Koch obtained the cofinite characterization with polynomial counts. Here the lower bound can dominate every constant multiple of a prescribed $o(n^{h-2})$ function. Vengrovski's result concerns pairwise disjoint representations, a different statistic.

The submitting repository owner is [jackanderson123456](https://github.com/jackanderson123456). The owner commissioned and authorized this work and its submission. OpenAI Codex carried out the literature search, devised the quantitative construction using the background cited above, wrote the mathematical exposition and Lean sources, and ran the verification. This is an AI-generated contribution. No human coauthor, prior independent review or priority for the original problem is asserted. No third-party Lean proof files were imported or copied into this project.
