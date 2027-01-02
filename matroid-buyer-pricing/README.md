# Prices for two strongly base-orderable matroids

Let two matroids on a finite set $S$ be strongly base-orderable. Suppose $S$ splits into a base
of the first matroid and a base of the second. Then a single vector of real prices works in
both orders of arrival. **Every** cheapest base of either buyer leaves a base for the other,
including every way of breaking ties.

[Solution.lean](Solution.lean) proves `OMA.S_finance_matroid_buyer_pricing.main_of_stronglyBaseOrderable`.
Kristóf Bérczi, Naonori Kakimura and Yusuke Kobayashi proved this result in
[*Market Pricing for Matroid Rank Valuations*](https://arxiv.org/abs/2007.08759).
It is [Conjecture 1](https://arxiv.org/pdf/2007.08759#page=2) under the hypotheses of
[Theorem 2](https://arxiv.org/pdf/2007.08759#page=10) in the preprint, and
[Conjecture 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.39/LIPIcs.ISAAC.2020.39.pdf#page=3) under [Theorem 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.39/LIPIcs.ISAAC.2020.39.pdf#page=4) in
[ISAAC 2020](https://doi.org/10.4230/LIPIcs.ISAAC.2020.39).

## Scope

The authors credit P. Dütting and L. A. Végh with the original question in a
[2017 private communication](https://arxiv.org/pdf/2007.08759#page=16). They asked for distinct
prices on distinct items. [Footnote 2](https://arxiv.org/pdf/2007.08759#page=2) describes a perturbation
that would give distinct prices. Lean follows the printed conjecture, allowing repeated and negative
prices. It treats $S$ as a subset of a finite type in universe zero. Only prices on $S$ affect the sums.

For each pair of bases $A,B$, [strong base orderability](https://arxiv.org/pdf/2007.08759#page=7)
requires a bijection $f$ from $A$ to $B$ such that $(A ∖ X) ∪ f(X)$ is a base for every $X ⊆ A$.
These two hypotheses are the only mathematical additions to the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/6182803d14b4de8e9241516c37842ea12a1a51d6/statements/finance-matroid-buyer-pricing.lean).
The unrestricted conjecture, injectivity, arbitrary bundles and utility, the running time with an
oracle for the bijections, and the weighted version are outside the scope of the proof.

## Proof

Let $M$ be the first matroid and $N$ the dual of the second. The first part of the given split
is a common base. Strong base orderability passes to the dual. Choose common bases $C,D$ minimizing
$|C ∩ D|$. For $x ∈ C ∩ D$ and $y ∈ S ∖ (C ∪ D)$, draw $x → y$ if replacing $x$ by $y$ in $C$ gives
a base of $M$, and $y → x$ if the same replacement in $D$ gives a base of $N$.

A shortest directed cycle has no chord. The unique exchanges along it work simultaneously by the
[exchange lemmas](Precios/Intercambio.lean). They replace the same nonempty set $U$ by the same
set $W$ in both bases, giving $C'$ in $M$ and $D'$ in $N$ ([Descenso](Precios/Descenso.lean)).
The pairs $(C',D)$ and $(C,D')$ have the same union and the same double elements $I=(C ∩ D) ∖ U$.

Each pair gives a perfect matching on the elements that occur once, since its strong exchange
bijection fixes $I$. Write $p,q$ for the matching involutions and $T=q ∘ p$.
[Matching.bicolor](Precios/Bicoloracion.lean) separates the orbits of $x$ and $p(x)$ under $T$.
An equality $T^n(x)=p(x)$ would give a fixed point for $n=0,1$. For $n≥2$ it implies
$T^{n-2}(T(x))=p(T(x))$. The neighbors $p(x)$ and $q(x)$ share an orbit. Ordering the orbits
therefore gives a two-coloring alternating along both matchings, even if the matchings coincide.

Each color selects one endpoint of each pair. By strong base orderability, adjoining $I$ to either
color gives a base in both matroids ([common_decomposition](Precios/Bases.lean)). Their intersection
is $I$, contradicting minimality. This proves acyclicity without parallel extension or the preprint's
Theorems 6 and 8.

Finally [prices_of_acyclic](Precios/PreciosOMA.lean) uses counts of strict predecessors, with extreme
prices on $C ∖ D$ and $D ∖ C$, following [Claim 12](https://arxiv.org/pdf/2007.08759#page=9).
It forces $C$ and $S ∖ D$ as the respective cheapest bases. The proof handles the second buyer
by exchanging elements in complementary bases.

## Reused Lean code

The [OMA sources](https://github.com/lefttosolve2/open-math-agents/tree/6182803d14b4de8e9241516c37842ea12a1a51d6) are copyright 2026 Guillaume Baud and the Left to Solve
contributors. The [original notice](https://github.com/lefttosolve2/open-math-agents/blob/6182803d14b4de8e9241516c37842ea12a1a51d6/NOTICE) and [Apache 2.0 license](https://github.com/lefttosolve2/open-math-agents/blob/6182803d14b4de8e9241516c37842ea12a1a51d6/LICENSE) are
included as [NOTICE-OMA](NOTICE-OMA) and [LICENSE-OMA](LICENSE-OMA).

| Contributor and source | Use in this proof |
| --- | --- |
| @nlhoahiep, [statement](https://github.com/lefttosolve2/open-math-agents/blob/6182803d14b4de8e9241516c37842ea12a1a51d6/statements/finance-matroid-buyer-pricing.lean), [PR 356825](https://github.com/lefttosolve2/open-math-agents/pull/356825) | [Statement](Statement.lean) and [Challenge](Challenge.lean) retain both definitions. [Cotejo](Cotejo.lean) independently checks the type with both extra hypotheses. |
| @zebramaster, [R1](https://github.com/lefttosolve2/open-math-agents/blob/6182803d14b4de8e9241516c37842ea12a1a51d6/reductions/finance-matroid-buyer-pricing.R1.lean#L31), [PR 394563](https://github.com/lefttosolve2/open-math-agents/pull/394563) | [PreciosOMA](Precios/PreciosOMA.lean) uses the proposition H1. |
| @ckpxgfnksd-max, [R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/6182803d14b4de8e9241516c37842ea12a1a51d6/proofs/finance-matroid-buyer-pricing.R1.H1.lean), [PR 395529](https://github.com/lefttosolve2/open-math-agents/pull/395529) | The proof of H1, renamed `prices_of_acyclic`, and its auxiliary lemmas. |
| @zebramaster, [R1.H3](https://github.com/lefttosolve2/open-math-agents/blob/6182803d14b4de8e9241516c37842ea12a1a51d6/proofs/finance-matroid-buyer-pricing.R1.H3.lean), [PR 395635](https://github.com/lefttosolve2/open-math-agents/pull/395635) | [Ciclo](Precios/Ciclo.lean) extracts the [shortest cycle](https://github.com/lefttosolve2/open-math-agents/blob/6182803d14b4de8e9241516c37842ea12a1a51d6/proofs/finance-matroid-buyer-pricing.R1.H3.lean#L3167). [Intercambio](Precios/Intercambio.lean) takes `ExchangeEdge` and [two exchange lemmas](https://github.com/lefttosolve2/open-math-agents/blob/6182803d14b4de8e9241516c37842ea12a1a51d6/proofs/finance-matroid-buyer-pricing.R1.H3.lean#L653). |

The excerpts use selective imports, the Lean 4.37.0 module system, adapted comments and updated
conditional lemma names. The proof depends on neither the open OMA theorem nor the other branches.

- The Formal Papers Authors, [Formal Papers](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/CITATION.cff). Seven modules in [PaperLib](PaperLib)
  are verbatim copies under [Apache 2.0](LICENSE-PaperLib). The [project](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/README.md#L5) describes
  its use of AI. The [BaseOrderable](https://github.com/google-deepmind/formal-papers/commits/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/MatroidColoring/BaseOrderable.lean) and
  [Rank](https://github.com/google-deepmind/formal-papers/commits/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Matroid/Rank.lean) histories credit the Formal Papers Team (@a-googler).
  The [header](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/MatroidColoring/BaseOrderable.lean#L1-L4) credits The PaperLib contributors. The module
  [cites](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/MatroidColoring/BaseOrderable.lean#L46-L49) [Bence Garami](https://arxiv.org/abs/2610.07318).
  [Challenge.lean](Challenge.lean) reproduces the [definition](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/MatroidColoring/BaseOrderable.lean#L84-L86) directly so that
  it imports only Mathlib. The solution uses that definition, [exists_bijOn_id_inter](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/MatroidColoring/BaseOrderable.lean#L231)
  and [dual](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/MatroidColoring/BaseOrderable.lean#L617). [Ejemplos](Ejemplos.lean) uses the [loopy, free and uniform cases](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/MatroidColoring/BaseOrderable.lean#L729-L740),
  [unifOn](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Matroid/Rank.lean#L826) and [unifOn_isBase_iff_of_le](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Matroid/Rank.lean#L875).
- The mathlib Community, [*The Lean Mathematical Library*](https://doi.org/10.1145/3372885.3373824),
  CPP 2020. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) is under [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/LICENSE).
- The [Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8), [Apache 2.0](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/LICENSE),
  for dependencies of the included PaperLib modules.

On 31 December 2026 we searched Left to Solve, GitHub code and pull requests,
Palomar, Formal Papers and its collections by year, ATLAS, Tau Ceti and
Prove2Me by title, authors, arXiv number and terms for pricing and strong
base orderability. We found partial results but no other Lean proof of this
pricing theorem in those sources. Indexing and terminology limit the search.
We claim no priority.

## Local checks

Run these commands from this directory. The last command uses Bubblewrap on Linux.

```sh
lake exe @mathlib/cache get
lake --wfail build
lake comparator
```

The placeholder in [Challenge.lean](Challenge.lean) marks the statement that Comparator checks
against [Solution.lean](Solution.lean). The proofs use only `propext`, `Classical.choice` and
`Quot.sound`. See the [Apache 2.0 license](../LICENSE). This project is AI-assisted, as recorded
in [formalization.yaml](formalization.yaml).
