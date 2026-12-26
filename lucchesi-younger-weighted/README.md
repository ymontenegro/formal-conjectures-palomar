# The weighted Lucchesi–Younger theorem

Let $D=(V,A)$ be a finite directed multigraph. Loops and parallel arcs are allowed, and $D$ need not
be connected. A directed cut is a nonempty set formed by all the arcs that leave a set $X$ of
vertices that no arc enters. We call $X$ its shore. A dijoin is a set of arcs that meets every
directed cut. For weights $w:A\to\mathbb N$, zero included, this project proves in Lean that
$$\min\Bigl\{\sum_{a\in J}w(a):J\text{ is a dijoin}\Bigr\}$$
is the maximum number of directed cuts, with repetitions allowed, such that each arc $a$ is in at
most $w(a)$ of them. For $w=1$ this is the theorem of Lucchesi and Younger (1978): the minimum size
of a dijoin is the maximum number of pairwise disjoint directed cuts.

[The statements](Challenge.lean) use Mathlib and four short definitions.

- `weighted`, the main theorem. There are a dijoin $J$ and a family of $k$ directed cuts such that
  each arc $a$ is in at most $w(a)$ cuts of the family and the weight of $J$ is $k$.
- `weighted_min_max`: the minimum and the maximum are attained and equal.
- `unweighted`: the case $w=1$, with the size of the dijoin and pairwise disjoint cuts.

## What is new here

The mathematics is known. The case $w=1$ already had Lean proofs, listed
[below](#earlier-lean-proofs), and the weighted theorem follows from that case by a standard
subdivision: contract the arcs of weight zero and replace each arc $a$ of positive weight by a
directed path of $w(a)$ arcs. One of the earlier proofs, by mattdorman, is also close to the
weighted theorem as it stands: with small changes to one lemma and a short final step, it gives the
weighted equality for weakly connected digraphs. We did not find the weighted theorem stated and
proved in Lean elsewhere. This project states and proves it for arbitrary natural weights, with both
optima attained, for multigraphs with loops, parallel arcs and any number of components. The proof
is combinatorial, by induction on the sum of the weights. It uses no linear programming, contraction
or subdivision.

## Conventions

- **Nonempty cuts.** `IsShore` asks that some arc leave $X$ and that none enter it. In the notes of
  Abdi, as in many texts, $X$ is instead nonempty and proper, and the cut may be empty. The two
  definitions agree if $D$ is weakly connected. If it is not, a union of weak components has an
  empty cut, which no set of arcs meets, so with the other definition there would be no dijoins.
  With ours, $J$ is a dijoin if and only if contracting $J$ makes every weak component strongly
  connected. This equivalence is a remark, and is not proved in Lean.
- **Families.** A family of cuts is a function from `Fin k` to sets of vertices, so a shore may be
  repeated. If $w(a)=2$ for the only arc $a$ from one vertex to another, the family has the same cut
  twice.
- **Arcs.** The arcs form a type `A`, with functions `tail head : A → V`. Parallel arcs are
  different elements of `A`, with their own weights. A loop is in no cut.
- **Degenerate cases.** `V` and `A` may be empty. If there are no directed cuts, the empty set is a
  dijoin and both optima are zero. Arcs of weight zero are free for the dijoin and cannot be used by
  the family.

## Proof outline

We say that a family of shores respects $w$ if each arc $a$ is in at most $w(a)$ of its cuts.

1. **Easy inequality** ([WeakDuality](LucchesiYounger/WeakDuality.lean)). A dijoin has an arc in
   each cut of the family, and each arc $a$ is counted at most $w(a)$ times.
2. **Uncrossing** ([Uncrossing](LucchesiYounger/Uncrossing.lean)). Replacing two shores $X,Y$ by
   $X\cap Y$ and $X\cup Y$ does not change the number of cuts that contain any given arc. If neither
   shore contains the other, the sum of the squares of the cardinalities increases by
   $2|X\setminus Y||Y\setminus X|$. We take a family with the largest sum among those with the same
   number of members and the same number of cuts at every arc. For any two of its members, one
   contains the other, or the intersection or the union has an empty cut. This condition is weaker
   than the usual one, which asks for disjoint sets or a union equal to $V$, and it lets us treat
   disconnected digraphs without separating the components.
3. **Coloring** ([Coloring](LucchesiYounger/Coloring.lean)). Suppose that such a family has at most
   $k\,w(a)$ cuts that contain $a$, for each arc $a$. The height of a member $X$ is the number of
   members $Y$ that contain $X$ strictly, or are equal to $X$ with a larger index, or have $X\cup Y$
   with an empty cut. The members whose cut contains $a$ form a chain. On that chain the height is a
   constant, the number of members that contain the head of $a$, plus the position in the chain.
   Hence it takes consecutive values, and coloring by the height modulo $k$ gives $k$ families that
   respect $w$.
4. **An essential arc** ([EssentialArc](LucchesiYounger/EssentialArc.lean)). Let $\nu>0$ be the
   largest size of a family that respects $w$, and let $W=\sum_a w(a)$. Suppose that, for every arc
   $e$ with $w(e)>0$, there is a family of size $\nu$ that respects $w$ with one unit less at $e$.
   Take $w(e)$ copies of it for each $e$. This gives $W\nu$ cuts, with at most $(W-1)w(a)$ of them
   at each arc $a$. If $W=1$, no arc is in any of these cuts, which is impossible. Otherwise,
   uncross the family and color it with $W-1$ colors. Some color has more than $\nu$ members, a
   contradiction.
5. **Induction** ([Induction](LucchesiYounger/Induction.lean)). If $\nu=0$, the arcs of weight zero
   form a dijoin. Otherwise take $e$ as in step 4, and let $w'$ be $w$ with one unit less at $e$. By
   induction, some dijoin $J$ has $w'$-weight equal to the size of a family that respects $w'$,
   which is less than $\nu$. So $w(J)\le\nu$, and the easy inequality gives $w(J)\ge\nu$.

## Sources

The theorem is due to Lucchesi and Younger ([J. London Math. Soc. (2) 17 (1978),
369–374](https://doi.org/10.1112/jlms/s2-17.3.369)). Abdi's notes, cited below, credit the coloring
lemma to Lucchesi and Younger, and the proof by uncrossing and an essential arc to Lovász ([J.
Combin. Theory Ser. B 21 (1976), 96–103](https://doi.org/10.1016/0095-8956(76)90049-6)). We did not
read these two papers. We read in full the exposition by Ahmad Abdi, [CO 750 Packing and Covering,
Lecture 13](https://ahmadabdi.com/co750/lecture_13.pdf) (2017), and followed its Lemma 8.2, Theorem
8.3 and Corollary 8.4. Our proof differs from it in three points:

- Abdi proves the case $w=1$ by induction on the number of arcs, contracting an essential arc, and
  deduces the weighted case by contraction and subdivision. We lower the weight of an essential arc
  by one.
- Abdi colors by the layers of a directed tree that represents the family. We compute the color by
  counting.
- Abdi reduces to connected digraphs. We use the weaker condition of step 2.

## Earlier Lean proofs

We know of five Lean proofs of the case $w=1$. We read their statements and parts of the proofs, and
used no code from them. We compiled only the modified copy mentioned below.

- [open-math-agents, pull request
  189708](https://github.com/lefttosolve2/open-math-agents/blob/8c9e1008945c311e520b09e13b4192818b128890/proofs/arxiv-1909.08373.R1.H1.lean),
  by dynamicwebpaige, 4 December 2026, not merged when we looked on 26 December. Weakly connected
  finite multigraphs without loops, by linear programming. A lemma gives an optimal family of cuts
  for every natural weight function. A dijoin is constructed only for weights one.
- [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/e208a108b215b8924f2118be215c53a3fc053a92/proofs/arxiv-1909.08373.R1.H1.lean),
  by mattdorman, merged on 24 December 2026. Weakly connected finite multigraphs without loops. The
  proof uses linear programming. One of its lemmas gives, for every natural capacity function, a
  family of cuts that attains the optimum of the linear program. The lemma that constructs the
  dijoin is stated only for capacities one, but its argument works for all natural capacities. We
  checked this in Lean on a modified copy, which gives the weighted equality for weakly connected
  digraphs.
- [multiagent-comparator-jones](https://github.com/fuglede/multiagent-comparator-jones/blob/2cce3ddebb1c33992ab12aab68471c1d27efd107/topology/ArborescentTopology/LucchesiYounger.lean),
  by fuglede, 17 December 2026. Weakly connected finite multigraphs, with a set of arcs that the
  cuts must avoid, which amounts to weights zero and one. It also colors by counting, without a
  tree.
- [lean-aportes](https://github.com/GurdjieffTrader/lean-aportes/blob/10a2cee73900a096a5a7e7aba6b340533eafb597/LeanAportes/LucchesiYounger/Solution.lean),
  by GurdjieffTrader, 20 December 2026. The statement of Formal Conjectures, for digraphs without
  parallel arcs: if every dijoin has at least $k$ arcs, there are $k$ disjoint directed cuts. Its
  general form counts only the arcs of a chosen set. A lemma that halves a family of cuts allows
  arbitrary capacities, but the theorem is for capacities one.
- [lucchesi-younger-lean](https://github.com/dumbjack/lucchesi-younger-lean/blob/2c1901fc9b15abb2d14bcfcf740c5316b948a576/Solution.lean),
  by dumbjack, 26 December 2026. The same statement. A lemma that keeps at least half of a family of
  cuts allows arbitrary capacities, but the theorem is for capacities one.

We found no Lean proof of the weighted statement. In
[ATLAS](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/library/WantedExt/GraphTheory/LucchesiYoungerWanted.lean)
it is stated without proof. The search was partial and is described in the
[metadata](formalization.yaml).

## Local checks

From this directory, with the pinned Lean toolchain and Bubblewrap on Linux, run the following
commands.

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The placeholders in `Challenge.lean` mark the statements to compare. The solution uses only
`propext`, `Classical.choice` and `Quot.sound`. The [repository license](../LICENSE) is Apache-2.0.

The project is AI-assisted, as recorded in the metadata.
