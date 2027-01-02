# Coherent colorings of matroids

Let $M$ be a matroid with finite ground set $E$, let $X,Y$ be subsets of $E$, and take $k≥1$.
Suppose that each of $E ∖ X$ and $E ∖ Y$ is a union of $k$ independent sets. Then $E$ can be
partitioned into at most $k+⌈k/2⌉$ classes $F$ such that both $F ∖ X$ and $F ∖ Y$ are independent.

[Coherent.main](Solution.lean) proves the existence assertion of
[Theorem 1.2, p. 4](https://arxiv.org/pdf/2612.26857v1#page=4) of Kristóf Bérczi, Karthekeyan
Chandrasekaran, Tamás Király and Daniel P. Szabo, [*Coherent Colorings of Matroids*](https://arxiv.org/abs/2612.26857v1)
(16 December 2026). The oracle algorithm, its polynomial running time and the stronger
bound of Theorem 1.3 are outside the scope of the proof.

## Statement and context

Only $E$ must be finite. The two marked sets can overlap. Each initial cover can be made disjoint
by assigning each element to one set containing it. The output classes are pairwise disjoint with
union exactly $E$. Empty classes are allowed. Algorithm 1 assumes $k≥1$. For $k=0$ and a single
loop with $X=Y=E$, both deletions are empty and zero classes cannot cover $E$.
[Statement.lean](Statement.lean) checks this example, the free matroid on two elements and the first
three values of the bound.

Making the elements of $X$ coloops in one copy of $M$ and those of $Y$ coloops in another gives
the pair of matroids in [the paper, p. 3](https://arxiv.org/pdf/2612.26857v1#page=3).
For two arbitrary matroids with covering numbers $2≤k≤ℓ$, Ron Aharoni, Eli Berger and Ran Ziv
[conjectured](https://doi.org/10.1016/j.disc.2011.03.036) that $\max(k+1,ℓ)$ common independent sets
suffice in the worst case and that the bound is sharp (Conjecture 1.4, 2012). They credit the
earlier proposal to Aharoni and Berger. In [their 2006 paper](https://doi.org/10.1090/S0002-9947-06-03833-5),
Conjecture 8.12 on p. 4909 uses the sum of the expansion numbers from Definition 8.1.
The general conjecture remains outside this formalization.

## Proof

The argument follows [Section 2.2](https://arxiv.org/pdf/2612.26857v1#page=7) and
[Section 3](https://arxiv.org/pdf/2612.26857v1#page=9). First restrict to $E ∖ (X ∩ Y)$.
This leaves both deletions unchanged. At the end we can put the whole intersection into the
first class, since either deletion removes it.

For disjoint marks, partition $E ∖ X$ into independent sets $F_i$. Put $T=E ∖ Y$ and
$Z_i=F_i ∖ Y$. We seek a partition of $T$ into $k$ independent classes $P_i ⊆ X ∪ Z_i$
and $b=⌈k/2⌉$ further independent classes. Given $S ⊆ T$, put $A=S ∩ X$, $R=r(S)$,
$a=r(A)$ and $σ=\sum_i r(A ∪ (S ∩ Z_i))$.

[Rangos.lean](Rangos.lean) adds the pieces one at a time. Subadditivity of cardinality and
submodularity of rank give $|S|≤|A|+σ$ and $R+ka≤a+σ$. The other cover gives
$|A|≤ka$ and $|S|≤kR$. Adding these bounds and using $a≤R$ gives $2|S|≤2σ+kR$.
This direct addition of inequalities gives $|S|≤σ+bR$ even at rank zero, avoiding division
in Lemma 3.5.

[Particion.lean](Particion.lean) derives the partition criterion from the rank formula for
matroid union. Applying it to the restrictions to $X ∪ Z_i$ and $b$ copies of the restriction
to $T$ gives both directions of Lemma 3.2 and then (4). Different ground sets are allowed,
so auxiliary loops are unnecessary. Finally add $F_i ∩ Y$ to $P_i$. Deleting $Y$ leaves $P_i$,
and deleting $X$ leaves a subset of $F_i$.

## Code and related work

The [PaperLib directory](PaperLib) contains the six modules used by this proof, copied verbatim
from [the pinned revision](https://github.com/google-deepmind/formal-papers/tree/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib).
Their original headers and [license](LICENSE-PaperLib) are retained. This keeps the build independent
of the rest of the Formal Papers corpus. Tau Ceti and Mathlib remain pinned Git dependencies.

- The Formal Papers Authors, [Formal Papers](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/CITATION.cff), [Apache 2.0](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/LICENSE).
  PaperLib provides [Rank](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Matroid/Rank.lean) for natural rank, submodularity and nullity,
  and [FinsetUnion](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Matroid/FinsetUnion.lean) for matroid union, rank and disjoint decomposition.
- Peter Nelson and other [Mathlib contributors](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/Matroid/Constructions.lean),
  [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/LICENSE), for matroids, cardinalities, finite sums and tactics.
- The Tau Ceti contributors, [Apache 2.0](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/LICENSE), for
  [Submodular](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Order/Lattice/Submodular.lean) and
  [Deficiency](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Combinatorics/Hall/Deficiency.lean), imported by PaperLib.

The search on 31 December 2026 covered Palomar, Prove2Me, Formal Papers,
Mathlib, Tau Ceti, ATLAS, Left to Solve and GitHub code and pull requests.
We searched by title, arXiv number, authors and variants of coherent coloring.
We found no other Lean proof of the full existence assertion in these sources.
The search was limited by indexing and some incomplete queries. We claim no priority.

Two special cases in Naitik Gupta's SolvedMath give $k$ colors for every positive $k$.
[Independent.coloring](https://github.com/desenyon/SolvedMath/blob/a4b79bb3d31405064dde801f67c614bb6652522e/papers/53-paving-colorings/lean/Fidelity.lean#L27-L39) treats paving matroids on a finite type.
[Independent.singleton](https://github.com/desenyon/SolvedMath/blob/c10d29e60c5a9040cf640ab4e3525708fbfc253b/papers/57-coherent-forests/lean/Fidelity.lean#L58-L62) treats forests with two singleton marks.
We read the statements without rebuilding them. Neither proof is used here.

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
