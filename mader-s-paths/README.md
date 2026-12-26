# Mader's theorem on disjoint S-paths

Let $G=(V,E)$ be a finite simple graph and let $\mathcal S$ be a family of disjoint sets of vertices,
the classes. The vertices of the classes are called terminals. An $\mathcal S$-path is a path whose
ends are in different classes. Mader (1978) proved that the maximum number of pairwise
vertex-disjoint $\mathcal S$-paths is the minimum of
$$|U_0|+\sum_{i=1}^n\left\lfloor\frac{|B_i|}2\right\rfloor$$
over the partitions $U_0,U_1,\dots,U_n$ of $V$ such that every $\mathcal S$-path that avoids $U_0$
traverses an edge with both ends in the same $U_i$. Here $B_i$ is the set of vertices of $U_i$ that
are terminals or have a neighbour outside $U_0\cup U_i$. This project proves the theorem in Lean.

[The statements](Challenge.lean) use Mathlib and six short definitions.

- `mader_S_paths`, the main theorem. For every $m$, there are $m$ disjoint $\mathcal S$-paths if and
  only if every admissible partition has value at least $m$.
- `mader_min_max`: there are a number $m$, a family of $m$ disjoint $\mathcal S$-paths and an
  admissible partition of value $m$. No family of disjoint $\mathcal S$-paths is larger and no
  admissible partition has a smaller value.
- `mader_S_paths_strict`: the main theorem for $\mathcal S$-paths with no terminal in their interior.
- `gallai_T_paths`, the theorem of Gallai (1961). For a set $T$ of vertices, there are $m$ disjoint
  paths, each with two different ends in $T$ and no other vertex in $T$, if and only if
  $m\le|W|+\sum_K\lfloor|K\cap T|/2\rfloor$ for every $W\subseteq V$, where $K$ runs over the
  components of $G-W$.

## Conventions

- The classes are the nonempty fibres of a function `s : V → Option ι`: `s v = some i` means that $v$
  is in class $i$, and `s v = none` that $v$ is in no class.
- A partition is a function `U : V → ℕ`, and $U_i$ is the set of vertices with label $i$. The set
  $U_0$ may be empty. The sum runs over the nonzero values of `U`, so labels that are not used do not
  count.
- Disjoint paths share no vertex, ends included.
- In `SPath`, terminals are allowed in the interior of a path, as in the
  [article of Schrijver](https://doi.org/10.1006/jctb.2000.2029). In his
  [notes](https://homepages.cwi.nl/~lex/files/mader_gallai_tutteb.pdf) they are not. We call the
  paths of the notes strict. Every $\mathcal S$-path contains a strict one, with vertices and edges
  among those of the first path: if an interior terminal $c$ is not in the class of one end, keep the
  part between $c$ and that end, and repeat. Hence the two conventions give the same admissible
  partitions and the same maximum, and `mader_S_paths_strict` follows from `mader_S_paths`.
- The empty graph and an empty family of classes are allowed. With at most one nonempty class the
  maximum is zero, and the partition into single vertices, with $U_0$ empty, has value zero. For
  $m=0$ the empty family of paths is allowed. In Gallai's theorem, $|T|\le1$ also gives maximum zero.

## Proof outline

The proof follows Schrijver.

1. **Easy inequality** ([Partitions](Mader/Partitions.lean)). A path of the family that meets $U_0$
   uses one of its vertices. A path that avoids $U_0$ has an edge inside some $U_i$, and then it
   contains two vertices of $B_i$.
2. **Tutte–Berge formula** ([TutteBerge](Mader/TutteBerge.lean)). This file is adapted from LeanPool;
   see below.
3. **Classes with one vertex** ([Duplication](Mader/Duplication.lean), [Gallai](Mader/Gallai.lean)).
   Keep $G$ and add a second copy of each vertex outside $T$. Join the two copies of each such vertex,
   and make any two copies of adjacent vertices adjacent. If
   $m\le|W|+\sum_K\lfloor|K\cap T|/2\rfloor$ for all $W$, the Tutte–Berge formula gives a matching
   with at least $m+|V\setminus T|$ edges. To check the bound of the formula for an arbitrary set of
   deleted copies, we take $W$ to be the set of vertices whose copies are all deleted, and count the
   vertices with only one deleted copy in the parity estimate. The notes follow alternating paths in
   the union of this large matching and the matching that joins the two copies of each vertex outside
   $T$. We instead project the large matching to $G$ and count the matched copies over each component
   of the projection: at least $m$ components contain two vertices of $T$, and each of them contains
   a path between two such vertices. Trimming these paths gives paths with no interior vertex in $T$.
4. **Descent** ([Descent](Mader/Descent.lean)). We use induction on the number of edges plus the
   number of ordered pairs of vertices that are not terminals in different classes. An edge inside a
   class is deleted: a strict path does not use it, and its ends belong to the sets $B_i$ in any case.
   If each class has one vertex, step 3 applies. If only one class is nonempty, there are no
   $\mathcal S$-paths, and the partition into single vertices, with $U_0$ empty, has value 0.
   Otherwise a class $X$ has two vertices $x\ne y$. Let $\mathcal S'$ be the family in which $X$ is
   replaced by $\{x\}$ and $X\setminus\{x\}$. By induction it has $m$ disjoint paths, and we make them
   strict. If they are not all $\mathcal S$-paths, exactly one of them, $P_0$, joins $x$ to another
   vertex of $X$. It has an interior vertex $u$, which is not a terminal. Let $\mathcal S''$ be the
   family in which $u$ is added to $X$. By induction it also has $m$ disjoint paths.
5. **Exchange** ([Walks](Mader/Walks.lean), [Exchange](Mader/Exchange.lean)). Let $\mathcal P$ be
   the strict family for $\mathcal S'$. Among the strict families of $m$ disjoint
   $\mathcal S''$-paths, let $\mathcal Q$ have the least number of edges not used by $\mathcal P$. If $u$ is
   on no path of $\mathcal Q$, then $\mathcal Q$ consists of $\mathcal S$-paths. Otherwise $u$ is an
   end of a path of $\mathcal Q$, and since it is not an end of $\mathcal P$, some end $r$ of a path
   $P\in\mathcal P$ is not an end of $\mathcal Q$, and so it is on no path of $\mathcal Q$. If $P$
   does not meet $\mathcal Q$, it replaces the path that contains $u$. If it does, let $w$ be its
   first vertex, from $r$, on a path $Q$ of $\mathcal Q$, and let $b$ be an end of $Q$ that is not
   in the class of $r$ in $\mathcal S''$. Suppose that the part of $Q$ from $w$ to the other end
   uses an edge outside $\mathcal P$. Replacing that part by the part of $P$ from $r$ to $w$ gives
   $m$ disjoint $\mathcal S''$-paths with fewer edges outside $\mathcal P$. The Lean proof does not
   check that the new path is strict. It trims the new family to strict paths, which adds no edges
   and keeps the paths disjoint, and this contradicts the choice of $\mathcal Q$. Thus that part of
   $Q$ uses only edges of $\mathcal P$. Since it starts at $w\in P$ and the paths of $\mathcal P$
   are disjoint, it is contained in $P$, also when its length is zero. This leads to $P=P_0$, and
   the other end is $u$. Replacing that part of $Q$ by the part of $P$ from $r$ to $w$ gives $m$
   disjoint $\mathcal S$-paths.

**The step from $\mathcal S$ to $\mathcal S''$.** The induction needs that the minimum does not
decrease when $\mathcal S$ is replaced by $\mathcal S''$. The notes deduce this from the assertion
that every $\mathcal S$-path is an $\mathcal S''$-path. With their definition, which excludes
interior terminals, this fails for a path $a\,u\,b$ with $a\in X$ and $b$ in another class: once $u$
is in $X$, it is a terminal in the interior. The conclusion still holds, because the part $u\,b$ is
an $\mathcal S''$-path, and in general every $\mathcal S$-path contains a strict
$\mathcal S''$-path. In the article, which allows interior terminals, the assertion is true. The Lean proof
uses that convention in the induction (`MinGe.relabel`). It trims the two families used in the
exchange, and each rerouted family before it is compared with the minimum. It also uses that
admissibility can be tested on strict paths when an edge inside a class is deleted. The step from
$\mathcal S$ to $\mathcal S'$ does not have this difficulty, because the set of terminals does not
change.

## Sources

The mathematics is known, and we claim no priority. The theorem is due to
[Mader (1978)](https://doi.org/10.1007/BF01226465), and the case of classes with one vertex to
[Gallai (1961)](https://doi.org/10.1007/BF02066678). We did not read these two papers, and cite them
through Schrijver. We read in full Schrijver's article
([J. Combin. Theory Ser. B 82 (2001), 319–321](https://homepages.cwi.nl/~lex/files/mader5.pdf)) and
his notes [Tutte-Berge ⇒ Gallai ⇒ Mader](https://homepages.cwi.nl/~lex/files/mader_gallai_tutteb.pdf),
which guided the formalization.

[TutteBerge.lean](Mader/TutteBerge.lean) is adapted from
[LeanPool](https://github.com/LeanPool/lean-pool/blob/8fdef0c2313f559cc2e3a45ef7676f57c8d19abd/LeanPool/ClassicalMatchingFactors/Matching/Berge.lean),
which takes it from
[berge-matching](https://github.com/jtraverso/berge-matching/blob/b9c91bfbbe08ee7266ee3cb3543dff4e4ca8bc8c/BergeLib/Berge.lean)
([PALOMAR-2026-10-16-000011, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000011&version=1)). Its author is Juan
Pablo Traverso Gianini, and its license is Apache-2.0. The file keeps the copyright notice and lists
our changes: we removed the theorem on augmenting paths and added one corollary. It deduces the
formula from Tutte's theorem in Mathlib.

We found no earlier formalization of Mader's theorem on disjoint $\mathcal S$-paths. The search was
partial and is described in the [metadata](formalization.yaml).

## Local checks

From this directory, with the pinned Lean toolchain and Bubblewrap on Linux, run the following
commands.

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The placeholders in `Challenge.lean` mark the statements to compare.
The solution uses only `propext`, `Classical.choice` and `Quot.sound`.
The [repository license](../LICENSE) is Apache-2.0.

The project is AI-assisted, as recorded in the metadata.
