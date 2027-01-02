# Packing edge-disjoint T-joins

Let $T$ be an even set of vertices of a finite multigraph. A **T-join** is a set of edges
whose odd-degree vertices are exactly $T$. A **T-cut** consists of the edges crossing a set $X$
with $|X ∩ T|$ odd. Write $τ$ for the minimum size of such a cut, when it exists.

[Theorem 1.1](https://www.sfu.ca/~mdevos/papers/pack-tjoin.pdf#page=2) of Matt DeVos and Paul Seymour, *On Packing T-Joins*, gives at least
$⌊τ/2⌋$ pairwise edge-disjoint T-joins if all degrees are even or $T$ is exactly the set of
odd-degree vertices of the graph. The authors identify this as resolving Cun-Quan Zhang's
Conjecture A.7.3 in [*Integer Flows and Cycle Covers of Graphs*](https://books.google.com/books/about/Integer_Flows_and_Cycle_Covers_of_Graphs.html?id=ZOZJTLE5rQ8C), p. 300,
as cited in [reference 8](https://www.sfu.ca/~mdevos/papers/pack-tjoin.pdf#page=14).

## Statements and scope

[Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) give three forms.

- `packing_of_lower` gives $k$ indexed T-joins when $|T|$ is even, one of the two degree
  conditions holds and every T-cut has size at least $2k$.
- `devos_seymour` gives an indexed family of size $⌊τ/2⌋$ for an attained minimum.
- `devos_seymour_set` produces a set of exactly $⌊τ/2⌋$ distinct joins under the same hypotheses.
  This gives the stated lower bound on the maximum packing size.

As in the abstract and the notation $(V,S)$, $S$ is an edge set. The introduction's $S ⊆ V$
appears to be a typo. Each label has two endpoints. Parallel edges have distinct labels, and a loop
contributes twice to degree and zero to cuts. Isolated vertices and disconnected graphs are
allowed. Eulerian means all degrees are even. If any component contains an odd number of terminals,
it defines an empty T-cut, forcing $τ=0$.

By `minimum_iff`, the minimum exists exactly when $T$ is nonempty. Then every join is nonempty,
so disjoint members are distinct. For empty $T$ there are no T-cuts. An indexed family may repeat
the empty join arbitrarily often. [Examples](Examples.lean) checks both degree conditions,
parallel edges, loops, a doubled path, $τ=0$, $τ=1$ and empty $T$.

The broader [Open Problem Garden question](https://www.openproblemgarden.org/op/packing_t_joins) recorded by Matt DeVos asks for a universal
constant $c$ guaranteeing at least $2k/3-c$ joins for every graft with all T-cuts of size at least
$k$, without degree restrictions. That question is outside this theorem.

## Proof and mathematical sources

DeVos and Seymour give the connector, tree packing and contraction arguments in
[Section 2](https://www.sfu.ca/~mdevos/papers/pack-tjoin.pdf#page=3), especially Lemmas 2.4 and 2.7 and Theorem 2.5.

**Xiaoxiao Yang** gives the uncrossing argument for the odd-degree case for every $k≥1$ in
[Appendix B.1](https://hexagonmath.org/pdf/2612.04143v1#page=12) of [*A (3/2 − ε)-approximation for the windy postman problem*](https://hexagonmath.org/2612.04143v1)
(Hexagon v1, 19 December 2026, HEX 1.0). [Theorem 4.1](https://hexagonmath.org/pdf/2612.04143v1#page=5) credits DeVos and Seymour
and is applied there with $k=11$. Yang treats both intersection parities, the strict inequality
from a common edge, the maximal tight side through a fixed neighbor, the second endpoint outside it
and parallel copies. Appendix B.2 reserves trees and contracts, correcting the parity of each join
on expansion. The analysis of polynomial time for fixed $k$ belongs to that preprint. This Lean
proof establishes existence.

1. [Parity](Packing/Parity.lean) counts endpoints. Internal edges contribute twice. A cut has
   the parity of $p|X ∩ T|$, with $p=0$ or $1$ according to the degree condition. The lower bound
   on T-cuts becomes $r=2k+p$. After contraction a demand function $D$ counts original terminals
   in the preimage. Its parity is additive under symmetric difference.
2. [Uncross](Packing/Uncross.lean) and [Partner](Packing/Partner.lean) fix a nonloop edge $ua$
   at a vertex $u$ of even demand. Tight odd-demand sides containing $a$ and avoiding $u$ are
   closed under union. For odd intersection demand this follows by submodularity. Otherwise
   the two differences have odd demand and the common edge $ua$ forces their cut sizes to sum
   to less than $2r$, a contradiction. A maximal such side misses a neighbor $b$ of $u$, since
   adding $u$ would otherwise shrink its cut. If no such side exists, even degree gives another
   edge. Parallel edges are allowed.
3. [Split](Packing/Split.lean) replaces $ua,ub$ by $ab$ and a loop. Only cuts separating $u$
   from both endpoints lose two. No affected T-cut was tight, so parity preserves the bound.
   A connector meets every T-cut. Each connector using the shortcut gets both original labels.
4. [Induction](Packing/Induction.lean) calls a vertex active when its singleton cut is positive.
   For $k=0$ the family has no indices. If there are no active vertices and $k>0$, all cuts are
   empty and the bound excludes odd demand, so take empty connectors. Otherwise split at an active
   vertex with cut below $2k$ if possible. When all active vertices reach $2k$, choose a minimal
   nonempty set $X$ of active vertices with cut below $2k$. All active vertices together qualify
   and $X$ has at least two vertices. For a partition into $t≥2$ parts, [Trees](Packing/Trees.lean)
   proves $2kt≤\sum_i|δ(X_i)|≤|δ(X)|+2e(P)$, where $e(P)$ counts internal edges crossing parts.
   Thus $e(P)≥k(t-1)$ and Nash-Williams and Tutte give $k$ edge-disjoint spanning trees on $X$.
5. [Contract](Packing/Contract.lean) identifies $X$ to one vertex. Cuts constant on $X$ lift
   from the contracted graph. All others meet each internal tree. Each connector takes its
   external edges and the corresponding tree. Both reductions decrease the number of nonloop labels.
6. [Join](Packing/Join.lean) extracts a join from each connector by elimination modulo two.
   Discard a dispensable edge. For an indispensable edge some T-cut meets the connector only there.
   Symmetric difference with that side shows that the remaining labels meet every cut of the
   corrected demand. Reinsert the edge after recursion and use singleton cuts to read off degrees.

Related arguments include [Francisco Barahona, *Fractional Packing of T-Joins*](https://optimization-online.org/wp-content/uploads/2002/06/493.pdf#page=5),
Lemmas 2 and 3 on the two intersection parities for minimum cuts in fractional packing, and
[Cun-Quan Zhang, *Circular flows of nearly Eulerian graphs and vertex-splitting*](https://doi.org/10.1002/jgt.10040),
Lemma 2.2 on a consecutive pair preserving odd-cut connectivity under degree conditions.

## Code used

- The [Lean 4 team](https://github.com/leanprover/lean4/tree/8ace68f13a4e75a6379035dc8cb6366221ca8c1d), release 4.37.0, [Apache 2.0](https://github.com/leanprover/lean4/blob/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/LICENSE).
- [Mathlib contributors](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/LICENSE), for finite sets,
  sums and [Graph](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/Graph/Basic.lean#L4) by Peter Nelson and Jun Kwon.
- [The Formal Papers Authors](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/CITATION.cff#L2) and The PaperLib contributors.
  [PaperLib](PaperLib) contains eight verbatim modules under [Apache 2.0](LICENSE-PaperLib).
  [TreePacking](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Graph/TreePacking.lean#L435) provides `Graph.exists_pairwiseDisjoint_isSpanningTree_iff_fin`.
  The [annotation](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/annotations/PaperLib/Combinatorics/Graph/TreePacking.jsonl#L3) credits
  [C. St. J. A. Nash-Williams](https://doi.org/10.1112/jlms/s1-36.1.445) and [W. T. Tutte](https://doi.org/10.1112/jlms/s1-36.1.221), J. London Math. Soc. 36 (1961),
  pp. 445–450 and 221–230. The matrix result of Seth Chaiken in that annotation is unused.
- The Tau Ceti contributors, [Apache 2.0](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/LICENSE).
  [Connectivity.EdgeCut.Basic](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Combinatorics/Graph/Connectivity/EdgeCut/Basic.lean#L143) supplies `Graph.Reachable.edgeCut_nonempty`.

## Other formalizations consulted

[Angelic890, *The windy postman problem in Lean 4*](https://github.com/Angelic890/wpp-lean/blob/a700ae0b4f3bdaa8c52432ea74e9d5bed590267b/README.md#L53), linked on
[p. 11 of Yang's paper](https://hexagonmath.org/pdf/2612.04143v1#page=11), fixes [eleven indices](https://github.com/Angelic890/wpp-lean/blob/a700ae0b4f3bdaa8c52432ea74e9d5bed590267b/WPP/Color.lean#L5) and
requires [at least 23 edges in every odd cut](https://github.com/Angelic890/wpp-lean/blob/a700ae0b4f3bdaa8c52432ea74e9d5bed590267b/WPP/Contract.lean#L6).
[PackTheorem](https://github.com/Angelic890/wpp-lean/blob/a700ae0b4f3bdaa8c52432ea74e9d5bed590267b/WPP/PackTheorem.lean#L64) expands positive integral capacities into copies.
Unit capacities give eleven joins. For $τ=25$, Theorem 1.1 gives twelve.
[Uncross](https://github.com/Angelic890/wpp-lean/blob/a700ae0b4f3bdaa8c52432ea74e9d5bed590267b/WPP/Uncross.lean#L50), [Pair](https://github.com/Angelic890/wpp-lean/blob/a700ae0b4f3bdaa8c52432ea74e9d5bed590267b/WPP/Pair.lean#L21) and
[SplitOff](https://github.com/Angelic890/wpp-lean/blob/a700ae0b4f3bdaa8c52432ea74e9d5bed590267b/WPP/SplitOff.lean#L6) already use related uncrossing, turning a label into a loop,
reassigning labels and induction on nonloops. WPP uses forest exchange in the contraction branch.
We consulted the code without copying or importing it. That revision has no root license file.
HEX 1.0 applies to the preprint.

The [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/a827a2a289013ca1ec477ca2e922dd8bb007c84a/statements/opg-packing-t-joins.lean#L35) by [@shc261392](https://github.com/lefttosolve2/open-math-agents/blob/a827a2a289013ca1ec477ca2e922dd8bb007c84a/statements/opg-packing-t-joins.lean#L6) of the broader question quantifies
$c$ before the graph and $k$, excludes loops and uses indexed families. See also
[PR 144102](https://github.com/lefttosolve2/open-math-agents/pull/144102) and [PR 285957](https://github.com/lefttosolve2/open-math-agents/pull/285957) on that question.
ATLAS, copyright Meta Platforms and affiliates, treats loopless multigraphs and multisets in
[TJoinCutParity](https://github.com/facebookresearch/atlas-lean/blob/97ec02d03393309886ba140f7e76d8f2a7438b6f/library/MathlibExt/Combinatorics/Graph/TJoinCutParity.lean#L146). Its [Apache 2.0 license](https://github.com/facebookresearch/atlas-lean/blob/97ec02d03393309886ba140f7e76d8f2a7438b6f/LICENSE) includes an initial notice
on machine learning. It uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
We prove extraction for sets of labels, retaining loops and the toolchain used by PaperLib.
Neither OMA nor ATLAS code is used.

On 31 December 2026 we searched GitHub, the web, PaperLib, Tau Ceti, ATLAS,
Palomar, Prove2Me and Lean Zulip using the title, authors, packing T-joins,
TJoin and isTJoin. We found no other Lean proof of Theorem 1.1 for arbitrary
k and both degree conditions in those sources. This search depends on public
indexing and terminology. We claim no priority.

## Local checks

Run these commands from this directory. The last command uses Bubblewrap on Linux.

```sh
lake exe @mathlib/cache get
lake --wfail build
lake comparator
```

The three placeholders in [Challenge.lean](Challenge.lean) mark the statements that Comparator checks
against [Solution.lean](Solution.lean). The proofs use only `propext`, `Classical.choice` and
`Quot.sound`. See the [Apache 2.0 license](../LICENSE). This project is AI-assisted, as recorded
in [formalization.yaml](formalization.yaml).
