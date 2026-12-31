# Short augmenting paths in expanders

This project is a Lean proof of a theorem of Endre Csóka and Gabor Lippner, *Invariant random perfect matchings in
Cayley graphs* ([Groups Geom. Dyn. 11 (2017), 211–243](https://doi.org/10.4171/GGD/395);
[arXiv:1211.2374](https://arxiv.org/abs/1211.2374)). It is Theorem 1.4 there, in the following form:

> Let $c_0>0$ and let $d\ge 3$ be an integer. There is a constant $C=C(c_0,d)$ such that the following holds for
> every finite $d$-regular graph $G$ on an even number $N$ of vertices in which at least $c_0|A|(N-|A|)/N$ edges
> leave every set $A$ of vertices. Suppose that a matching leaves at least $\varepsilon N$ vertices free, with
> $0<\varepsilon\le1$. Then there is an augmenting path of length at most $C\log^3(2/\varepsilon)$, or there is a
> set $A$ of odd size, with $3\le|A|<N-1$, that at most $d$ edges leave.

An augmenting path joins two free vertices, does not repeat vertices, and its edges are alternately outside the
matching and in it. The bound does not depend on the size of the graph. For bipartite graphs a logarithmic bound
was known, and there is a later one for regular graphs with strong spectral expansion (see [Credits](#credits)). The
difficulty of the general case is that an alternating path can return to its own vertices along an
odd cycle.

The theorem and the main ideas of the proof are due to Csóka and Lippner. The article is the source of the route
followed here. Some steps are not correct as printed, or needed another argument. They are listed
[below](#differences-from-the-text-of-the-article), and their corrections were made in this work.

## Statement

[The statement](Challenge.lean) uses only Mathlib. It has two differences from the text of Theorem 1.4.

- **$N$ is even.** Theorem 1.4 does not state it. Remark 1.5, which follows it, mentions finite graphs of even size in the
  published version, and not in the arXiv version. Without this condition the statement fails: in the complete graph on
  five vertices, a matching with two edges leaves one vertex free, so there is no augmenting path, and $6>4$ edges leave every set of three vertices.
- **The bound has $\log(2/\varepsilon)$**, and the article has $\log(1/\varepsilon)$, which is $0$ for
  $\varepsilon=1$. For $\varepsilon\le1/2$ the two bounds differ by a constant factor.

The constant $C$ is explicit in the proof, but we did not try to make it small.

## Outline of the proof

The numbers are those of the published article. From here on $G$ is *admissible*: more than $d$ edges leave every
set of odd size between $3$ and $N-3$. Otherwise the second alternative of the theorem holds.

### 1. Heads, tails and tough vertices (Sections 4.2 and 4.3)

Let $S$ be a set of free vertices. The sets $S=X_0\subseteq X_1\subseteq\cdots$ grow by pairs of matched vertices:
$X_{n+1}$ adds the pairs that end an alternating path of even length at most $2n+2$ that starts in $S$ and is in
$X_n$ up to that pair. A vertex of $X_n$ is a *head* if it ends an odd alternating path of length at most $2n$
in $X_n$, and a *tail* if it ends an even one. Let $H_n$ be the set of vertices that are only heads, $T_n$ of those
that are only tails, and $B_n$ of those that are both. Without short augmenting paths, $X_n$ is the disjoint union of
$S$, $H_n$, $T_n$ and $B_n$, and the matching gives $|T_n|=|H_n|$.

An edge that leaves $X_n$ from $S\cup T_n\cup B_n$ makes $X_{n+1}$ grow. An edge within $S\cup T_n$ makes $B_{n+1}$ grow
(Lemma 4.5), and so does an edge between $B_n$ and $S\cup T_n$, unless its end $x$ in $S\cup T_n$ is *tough*: $x$ has a
neighbour in $B_n$ and still is not a head at time $n+1$.

The *family* $F_n(x)$ of a tough vertex $x$ consists of vertices that $x$ reaches by both an odd and an even
alternating path, whose lengths have a bounded sum. Families are contained in $B_n$ (Claim 4.12), are pairwise
disjoint (Claim 4.14), and contain the neighbours of $x$ in $B_n$ (Claim 4.11). No other tough vertex is adjacent
to $F_n(x)$ (Corollary 4.15). Large families are therefore few.

### 2. First round: exponential growth (Section 4.4)

Suppose that $S$ has one vertex and $|X_k|\le N/2$ for $k<n$. If the family of $x$ is small and no edge joins it to the
rest of $B_k$, admissibility gives more edges from the family to the rest of the graph than to $x$. A family with such
an edge grows soon (Claim 4.16), which bounds the number $e_k(x)$ of these moments (Corollary 4.18). The invariant
$|X_k|+|B_k|+\tfrac12\sum_xe_k(x)$ then grows by a constant factor in each step, and
$$|X_n|\ge \frac{c_0^2}{16d^2(d+1)^2}\Bigl(1+\frac{c_0^3}{128d^3(d+1)^3}\Bigr)^n .$$
This remains true when at most $d$ edges are forbidden in each step, under the hypotheses of Theorem 4.4. The next step
needs it.

### 3. Families grow exponentially (Section 4.5)

While $x$ is tough, some sets $FX_0\subseteq FX_1\subseteq\cdots$ are contained in its family. They follow the process
of step 2 for the matching without the edge of $x$, starting from $x$, where an edge is forbidden if it does not end
in $B$. The process waits at each stage until at most $d$ edges are forbidden. In the meantime the family is
*dormant*, and otherwise it is *active*.

That $FX_k$ is contained in the family (Claim 4.21) depends on a splicing lemma for two alternating paths that end
with the same matched edge in opposite directions (Lemma 4.22). Step 2 then gives exponential growth of the family in
terms of the number of completed stages (Corollary 4.23). While a family has fewer than $1/\varepsilon$ vertices, up to
a constant factor, it has $O(\log(2/\varepsilon))$ stages, and it is active at $O(\log^2(2/\varepsilon))$ moments.

### 4. Second round (Section 4.6)

Now $S$ is one half of the free vertices, there are no forbidden edges, and $s=|S|$. Suppose that there is no short
augmenting path, so that $|X_n|\le N-s$. Let $f_n(x)$ be the number of moments before $n$ at which the family of $x$ is small
and active, and let
$$J(n)=|X_n|+|B_n|+\tfrac12\sum_xf_n(x).$$
Write $\partial A$ for the set of edges that leave $A$. A comparison of the degrees of $S\cup T_n$ and $H_n$ gives
$$\tfrac12|\partial X_n|+\eta\,|\partial B_n|\le 2d(1+\eta)\bigl(J(n+1)-J(n)\bigr),\qquad \eta=\frac{c_0}{4d(d+1)},\quad c_0\le1.$$

### 5. The recurrence

By expansion, the left-hand side is at least a multiple of $x_n(1-x_n)+b_n(1-b_n)$, where $x_n=|X_n|/N$ and $b_n=|B_n|/N$.
The sum in $J$ can absorb the growth only for a limited time, since it changes only at vertices that enter $B$ or
stay tough. Hence there is $K=O(\log^2(2/\varepsilon))$ such that, in each block of $K$ steps, $x$ or $b$ grows by at
least a fixed proportion of $x_n(1-x_n)$ or of $b_n(1-b_n)$ (Corollary 4.26). After $O(\log(2/\varepsilon))$ initial steps
$b$ is not too small, and after $O(\log(2/\varepsilon))$ blocks one of the two sequences exceeds $1-s/(2N)$ (Lemma 4.25).
This contradicts $|B_n|\le|X_n|\le N-s$. The total number of steps is $O(\log^3(2/\varepsilon))$.

## Differences from the text of the article

We refer to the pages and numbers of the published version. In Section 4 the numbers of the arXiv version are
different. In the first group the text, according to our reading, is not correct as printed or does not
justify the step. The conclusion of the theorem for graphs of even order is not affected.

| Place | In the text | Here |
|---|---|---|
| Definition 4.8, p. 225, and Claim 4.11, p. 226 | The age of $x$ is $n$ minus the first time at which $x\in T_k\cup S$. With forbidden edges a vertex can enter late although its path is short, and Claim 4.11 can fail (example 1) | The age is $n$ minus half the length of the shortest even alternating path to $x$ in $X_n$. Without forbidden edges the two definitions agree |
| Claim 4.21, p. 233 | The path $q$ passes through $x$, "otherwise $x$ would not be tough at $n=m_k+k$". The reason is valid when $q$ does not meet $p$ before their last edge $vw$: then $q$ followed by $p$ backwards is an odd path to $x$. The other case is not discussed, and there the reason is not valid for an arbitrary path of length at most $2m_k$ (example 2). The article takes a shortest path. For it we found neither a proof nor a counterexample | The splicing lemma is extended to the case in which $q$ avoids $x$. It gives the paths for the family, or an odd path to $x$ that contradicts toughness |
| Lemma 4.22, proof, last line of p. 234 | $U=q'\setminus p$. This set does not contain $v$ and $w$, which are on $p$ and must belong to $U$ | $U=q'\setminus\lbrace x'\rbrace$. The two paths of the article and its bound for their lengths are valid for this set |
| Use of Theorem 4.4 for a family, p. 235 | Hypothesis (2) of that theorem excludes short augmenting paths that start in $S$, and the text does not discuss it. After the edge $xy$ of $x$ is removed from the matching, $y$ is free, and there can be a short augmenting path from $x$ to $y$. Proposition 4.19 asks for less, no short augmenting path inside $X_n$, and this holds here, because $x$ is the only free vertex of $\lbrace x\rbrace\cup FX_k$ | The omitted justification is written out. Hypothesis (2) is replaced by the condition that the edges that leave $X_k$ and are not forbidden end at matched vertices. It holds because these edges end in $B$, which does not contain $y$ |
| Inequality (10), p. 238 | It follows from (9) on division by $d+1$, which turns $d\lvert S\rvert$ into $d\lvert S\rvert/(d+1)$. The text has $\lvert S\rvert$, and the bound $\lvert TB\rvert\le\lvert S\rvert$ is no longer enough to obtain (12) on p. 239 | The inequality of step 4, where $\lvert\partial B\rvert$ has the smaller weight $\eta$. The remaining multiple of $\lvert TB\rvert$ is absorbed by $\tfrac12\lvert\partial X\rvert$ |
| Lemma 4.25, pp. 239–240 | The number of good indices has the denominator $\log\frac1{1-c}$. The proof needs $\log(1+c)$, which is smaller, and the lemma is false as printed (example 3) | The denominator is $\log(1+c)$ |
| Inequality (13), p. 240 | If $f_{n+K}(x)>f_n(x)$, then $x$ entered $B$ or is tough at time $n+K$. It can stop being tough at the last step | $x$ entered $B$ or is tough at time $n+K-1$. The bound for the number of these vertices is the same |

The three examples can be checked by hand.

1. Let the matching be $\lbrace 1,2\rbrace,\lbrace 3,4\rbrace,\lbrace 5,6\rbrace,\lbrace 7,8\rbrace$, let the other edges be $01,07,23,45,26$, and let $S=\lbrace 0\rbrace$. The
   edge $01$ is forbidden only in the first step. At time $3$ the vertex $2$ is tough and $3\in B_3$ is its neighbour.
   The age of $2$ in the text is $3-2=1$. The only two alternating paths from $2$ to $3$ are $2,3$ and $2,6,5,4,3$. The
   sum of their lengths is $5>2\cdot1+1$, so $3$ is not in the family of $2$. The graph is not regular, but the proof of
   Claim 4.11 does not use regularity.
2. Let $S=\lbrace 0,1\rbrace$, let the matching be $\lbrace 2,3\rbrace,\lbrace 4,5\rbrace,\dots,\lbrace 14,15\rbrace$, and let the other edges be
   $\lbrace 0,2\rbrace,\lbrace 0,6\rbrace,\lbrace 1,12\rbrace,\lbrace 2,15\rbrace,\lbrace 3,4\rbrace,\lbrace 3,5\rbrace,\lbrace 3,11\rbrace,\lbrace 7,8\rbrace,\lbrace 9,10\rbrace,\lbrace 13,14\rbrace$. The path $1,12,13,14,15,2,3,5,4$ has
   length $8$, ends with a matched edge in $B_4$ and avoids $x=0$. But $0$ is tough at times $4$ and $5$. This is the case
   $k=1$, $m_1=4$. The graph is not regular. The shortest path that ends with the same edge in the same direction is
   $0,2,3,5,4$, which passes through $x$, so the example refutes the reason given for the claim, and not the claim.
3. Let $c=1/2$ and $a_0,a_1,a_2=\frac14,\frac7{16},\frac{175}{256}$. The indices $0$ and $1$ are good, and two good
   indices are enough according to the lemma, but $a_2<\frac34=1-a_0$.

The other changes are smaller.

| Place | In the text | Here |
|---|---|---|
| Proposition 4.19, p. 229 | No augmenting paths of length at most $2n-1$. The step from $n$ to $n+1$ uses Lemma 4.5, which needs $2n+1$. Theorem 4.4 is not affected | Only one starting vertex is used in the first round, and the condition is not needed |
| Definition 4.20, p. 233 | $m_k$ is the first moment after $n_k$ at which at most $d$ edges leave without ending in $B$. For $k=0$ this holds at once, because $x$ has only $d$ edges | $m_0$ is the first moment at which $x$ is tough, and $m_k\ge n_k$. The first choice follows the description on p. 232, where the family starts when $x$ becomes tough |
| Corollary 4.23, p. 235 | Constants with $d^4$ and $d^6$ | $d^2(d+1)^2$ and $d^3(d+1)^3$, which are those of Theorem 4.4 |
| After Definition 4.24, p. 236 | $f_n(x)\le c(n)^2$ | $f_n(x)\le c(n)(c(n)+1)$, which counts the stage in progress |
| Dormant families, pp. 236–237 | $k$ is the number of edges from $x$ to $FX_{c(n)}$, and is used as the number of edges from $x$ to $F_n(x)$ | $k$ is the second number. The same argument applies |
| Growth of $X_n$, pp. 230 and 238 | Every vertex outside $X_n$ that is adjacent to $B_n\cup T_n\cup S$ enters $X_{n+1}$ (on p. 230, along an edge that is not forbidden) | This holds if the vertex is matched. If it is free, there is a short augmenting path |
| Corollary 4.26, pp. 240–241 | The estimates use $c_0\le1$ | $c_0$ is replaced by $\min(c_0,1)$ |
| Initial phase, p. 242 | The condition is $\lvert S\rvert\ge4\lvert B_n\rvert$, and the inequality to which it is applied contains $\lvert B_{n+1}\rvert$ | The condition is $2\lvert B_{n+1}\rvert\le\lvert S\rvert$ |

The proof given here covers every even $N$ and does not treat small graphs separately. It does not use the theorem of Tutte,
which the article mentions in Remark 1.5.

## Credits

- **Csóka and Lippner** for the theorem and for the proof on which this one is based
  ([Groups Geom. Dyn. 11 (2017), 211–243](https://doi.org/10.4171/GGD/395),
  [arXiv:1211.2374](https://arxiv.org/abs/1211.2374)).
- **Jerrum and Vazirani**, *A mildly exponential approximation algorithm for the permanent*
  ([Algorithmica 16 (1996), 392–401](https://doi.org/10.1007/BF01940871)), for the bipartite antecedent, as the article
  says after Remark 1.5. Their proof of Lemma 2 joins the two free vertices of a near-perfect matching of a bipartite
  $\alpha$-expander by an alternating path of length $O(\alpha^{-1}\log n)$. At the end they point out that this proof does not
  extend to nonbipartite graphs.
- **Lyons and Nazarov**, *Perfect matchings as IID factors on non-amenable groups*
  ([European J. Combin. 32 (2011), 1115–1125](https://doi.org/10.1016/j.ejc.2011.03.008),
  [arXiv:0911.0092](https://arxiv.org/abs/0911.0092)), for the bipartite case of Theorem 1.1 of the article, whose proof
  bounds the measure of the free vertices by means of expansion and augmenting paths. Csóka and Lippner say that their basic
  strategy for Theorem 1.1 is similar.
- **Elek and Lippner**, *Borel oracles. An analytical approach to constant-time algorithms*
  ([Proc. Amer. Math. Soc. 138 (2010), 2939–2947](https://doi.org/10.1090/S0002-9939-10-10291-3)), whose construction of
  almost maximal matchings the article cites for the same strategy. This package does not use it.

Later work related to the theorem: Ebrahimnejad, Nagda and Oveis Gharan, *Counting and Sampling Perfect Matchings in Regular
Expanding Non-Bipartite Graphs* ([arXiv:2103.08683](https://arxiv.org/abs/2103.08683), Lemma 1.6), obtain augmenting paths of
logarithmic length in $d$-regular graphs, not necessarily bipartite, that are $\epsilon$-spectral expanders with
$\epsilon\le1/11$. The bound is better than the one here and the hypothesis on expansion is stronger, so it does not imply
Theorem 1.4.

## What is formalized, and conventions

All the steps of the outline are formalized, for finite graphs. The variant of the theorem for graphings, and Theorem 1.1 of
the article, on factor of IID perfect matchings in non-amenable Cayley graphs, are not.

- **Graphs.** The statement is for simple graphs on `Fin n`. The proof is for any finite type of vertices. It does not
  assume that the graph is connected, which follows from expansion.
- **Matching.** It is a subgraph in which every vertex has at most one neighbour. A vertex is free if it has none.
- **Expansion.** The condition $|\partial A|\ge c_0|A|(N-|A|)/N$ is the one of Section 1.1 of the article, where sizes are
  divided by $N$.
- **Odd sets.** The article asks for $1<|H|<|G|-1$ with $|H|$ odd, which is the same as $3\le|A|$ and $|A|+1<N$.
- **Forbidden edges.** They are ordered pairs that point out of the set. Theorem 4.4 is proved for one starting vertex, which
  is the case that the families need. The second round does not have forbidden edges.

| Files | Content |
|---|---|
| [Statement](CsokaLippner/Statement.lean) | Definitions of the statement |
| [AlternatingPaths](CsokaLippner/AlternatingPaths.lean) | Alternating paths, the splicing lemma, Lemmas 4.13 and 4.22 |
| [Families](CsokaLippner/Families.lean), [ExpandingFamilies](CsokaLippner/ExpandingFamilies.lean) | Step 1, Claim 4.16 and Corollary 4.18 |
| [EdgeCounts](CsokaLippner/EdgeCounts.lean), [EdgeSums](CsokaLippner/EdgeSums.lean) | Numbers of edges between sets, and parity |
| [FirstRoundStep](CsokaLippner/FirstRoundStep.lean), [FirstRound](CsokaLippner/FirstRound.lean) | Step 2 |
| [SpecialMoments](CsokaLippner/SpecialMoments.lean), [PathSplicing](CsokaLippner/PathSplicing.lean), [InnerProcess](CsokaLippner/InnerProcess.lean), [FamilyGrowth](CsokaLippner/FamilyGrowth.lean) | Step 3 |
| [SecondRoundStep](CsokaLippner/SecondRoundStep.lean), [SecondRound](CsokaLippner/SecondRound.lean) | Step 4, and the hypotheses of step 5 |
| [Recurrence](CsokaLippner/Recurrence.lean), [Constants](CsokaLippner/Constants.lean) | Step 5 |
| [Main](CsokaLippner/Main.lean) | The theorem |

## Related formalizations

All the Lean files were written for this project. On 30 December 2026 we searched Mathlib, formal-papers and its
collections by year, Tau Ceti, cslib-frontier, ATLAS, openai/math, open-math-agents, the Archive of Formal Proofs, the metadata
of the Rocq packages, and code, repositories and pull requests on GitHub, by terms and authors. We did not find a
formalization of this theorem. The search was limited, and we claim no priority.

The closest result on augmenting paths in expanders that we found is
[`exists_short_augmenting_path_of_expander`](https://github.com/google-deepmind/formal-papers-2026/blob/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2608.22524/Papers/arxiv_2608_22524/ExpanderUpperBound.lean#L740),
in formal-papers-2026. It belongs to a formalization of the article of Baligács, Bosek, Putra, Sokołowski and
Zych-Pawlewicz, *A tight lower bound for malicious online bipartite matching with limited recourse budget*
([arXiv:2608.22524](https://arxiv.org/abs/2608.22524)). For **bipartite** graphs with a regular expanding spanning subgraph,
it gives an augmenting path of logarithmic length. That bound is stronger than the one here, and it does not apply to
graphs with odd cycles. We did not use code from it.

Another result of the same article has a formalization in ATLAS.
[`invariantRandomPerfectMatching_holds`](https://github.com/facebookresearch/atlas-lean/blob/708a927117120ecc5610bfd3adc584d71075c265/library/MathlibExt/Probability/InvariantRandomPerfectMatchingAMR11Problem0027.lean)
says that every Cayley graph of an infinite group, with a finite generating set, has an invariant random perfect matching.
This is Corollary 1.3 of the article for infinite groups. The proof there is different: it minimizes the probability that
a vertex is free, and does not use expansion or short augmenting paths. It gives neither Theorem 1.4 nor the factor of
IID of Theorem 1.1. We did not use code from it.

## Sources

We read the introduction, Section 1.1 and Section 4 of the article of Csóka and Lippner in the published version, and
Section 4 also in arXiv. From Jerrum and Vazirani we read Lemma 2 with its proof and the final remarks, and from Lyons and
Nazarov the parts of Section 2 on augmenting paths, in the arXiv version. We know the article of Elek and Lippner only through
that of Csóka and Lippner. From Ebrahimnejad, Nagda and Oveis Gharan we read Lemma 1.6 and the overview of its proof.

## Local checks

From this directory, with the pinned Lean toolchain and Bubblewrap on Linux, run the following commands.

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The placeholder in `Challenge.lean` marks the statement to compare. The solution uses only `propext`,
`Classical.choice` and `Quot.sound`. The [repository license](../LICENSE) is Apache-2.0.

The project is AI-assisted, as recorded in the metadata.
