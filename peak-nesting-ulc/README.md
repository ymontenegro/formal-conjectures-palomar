# Failure of ultra log-concavity for peak-nesting polynomials

Alexandersson and Leite study unit interval graphs through their
*peak-cliques*. The *peak-nesting* of a graph is the largest number of
peak-cliques with a common vertex. The polynomial $\mathrm{Pnest}_n(t)$ sums
$t^{\text{peak-nesting}}$ over the graphs $\Gamma_a$ given by area sequences $a$
of size $n$, and $\mathrm{Pnest}^c_n(t)$ does the same over the connected ones.
[Conjecture 3.14](https://arxiv.org/abs/2609.38084v1) says that the
coefficients of both are ultra log-concave for all positive integers $n$.

[The statement](Challenge.lean) uses the definitions of the paper and says that
the conjecture is false. It also records an explicit failure for each family,
at $n=130$ for all graphs and at $n=139$ for connected graphs.
[The proof](Solution.lean) starts from the same definitions.

## Earlier work

The refutation is not new. A [public issue of 3 November
2026](https://github.com/the-omega-institute/trureturing/issues/25927) gives an
informal asymptotic argument and lists a finite counterexample and a Lean proof
as open tasks. A preprint by Z. He, *Failure of ultra-log-concavity for
peak-nesting polynomials*, had the DOI
[10.5281/zenodo.24807248](https://doi.org/10.5281/zenodo.24807248). Zenodo
removed that record and we could not read it. The contribution here is the
formalization. The [metadata](formalization.yaml) records the sources, scope
and checks.

The paper reports a computer check of the conjecture for $n\le 200$. This
disagrees with the two failures proved here.

## Proof outline

1. For an area sequence $a$, let $L(i)=i-a_i$ be the leftmost neighbour of $i$,
   or $i$ itself. The peak-edges are the pairs $(L(j),j)$ with $L(j)<L(j+1)$.
   See [Cliques](PeakNesting/Cliques.lean).
2. Between consecutive vertices a peak-clique may end and another may start.
   These two facts give one step of a bicolored Motzkin path. The
   [bijection](PeakNesting/Bijection.lean) holds for every $n$, takes
   peak-nesting to the height plus one, and takes connected graphs to paths
   with no marked level step at height zero. This is Theorem 3.8 (i) of the
   paper, with a direct proof that the map is injective.
3. A [recurrence on the length](PeakNesting/Paths.lean) counts paths of bounded
   height. The Lean kernel evaluates it for lengths 129 and 138.
4. With $b_i$ the coefficient of $t^i$, ultra log-concavity at $i$ in degree at
   most $D$ would give
   $b_i^2\,i(D-i)\ge b_{i-1}b_{i+1}(i+1)(D-i+1)$. This fails for
   $n=130$, $i=15$, $D=65$ and for $n=139$, $i=16$, $D=70$. The
   [last step](PeakNesting/Refutation.lean) transfers the failures to the
   polynomials defined through graphs.

[Checks](PeakNesting/Checks.lean) proves that the definitions reproduce Example
3.5 and the entries for $t^2,\dots,t^5$ of Table 2 at $n=10$. It also proves the
same two failures when the zero coefficient $b_0$ is dropped.

## Local checks

From this directory, with the pinned Lean toolchain and Bubblewrap on Linux,
run the following commands.

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The placeholders in `Challenge.lean` mark the statements to compare.
The solution uses only `propext`, `Classical.choice` and `Quot.sound`.
The [repository license](../LICENSE) is Apache-2.0.
The project is AI-assisted, as recorded in the metadata.
