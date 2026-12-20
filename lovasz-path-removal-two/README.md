# Induced paths whose deletion preserves 2-connectivity

In a finite 5-connected simple graph, any two vertices can be joined by an
induced path whose deletion leaves a 2-connected graph. This means that at
least three vertices remain and deleting any one of them still leaves a
connected graph.

[The statement](Challenge.lean) includes equal endpoints, when the path
consists of just one vertex. For adjacent endpoints it consists of one edge.
Deletion includes both endpoints and all interior vertices.

Kriesell proved the [induced path result](https://onlinelibrary.wiley.com/doi/10.1002/1097-0118%28200101%2936%3A1%3C52%3A%3AAID-JGT5%3E3.0.CO%3B2-N).
[The Lean proof](Solution.lean) adapts the argument in
[Chen, Gould and Yu, Section 3](https://yu.math.gatech.edu/Papers/tightpath.pdf#page=12).
Their Theorem 8 asks for a path. Its proof shows that the path chosen by the
third extremal condition is induced. Here we choose induced paths directly,
including when we replace part of a path. The [metadata](formalization.yaml)
records which sources we consulted and which Lean results we reused.

## Proof outline

1. [Find an initial core](LovaszPathRemoval/Initial.lean). A vertex has at
   most three neighbours on a shortest path, since two neighbours farther
   apart would give a shortcut. Minimum degree five leaves every vertex
   outside the path with at least two neighbours there. An endpoint of a
   longest path in the remaining graph has two neighbours on that path.
   This gives a cycle and hence a 2-connected set with at least three vertices.
2. [Choose a largest core](LovaszPathRemoval/Best.lean) $B$ disjoint from an
   induced path $P$ between the prescribed vertices. For this $B$, choose $P$
   to maximize the sum of vertex weights outside $P$ and $B$. Each vertex in
   a component of size $d$ has weight $2^d$.
3. If any such components remain, take a smallest one $C$. Between its first
   and last contacts on $P$, [route through the component](LovaszPathRemoval/Interval.lean)
   and take an induced path in the allowed set. This keeps $B$ intact and
   frees the open interval $I$ between the contacts. The argument also
   allows an empty interval.
4. An edge from $I$ to any other old component would
   [increase the sum](LovaszPathRemoval/Potential.lean). The old vertices of
   that component at least double their weights, covering the possible loss
   of $C$, and the newly freed vertex contributes a positive amount.
5. Each of $C$ and $I$ can meet at most one vertex of $B$ by an edge.
   Two distinct contacts would [enlarge the core](LovaszPathRemoval/Ear.lean)
   using a path through the corresponding set. Since $P$ is induced, its two
   end contacts and at most two core vertices now
   [separate](LovaszPathRemoval/Cut.lean) $C$ from a surviving vertex of $B$.
   This contradicts 5-connectivity, so $B$ is the entire graph left after
   deleting $P$.

## Local checks

Run these commands from this directory with the pinned Lean toolchain and
Bubblewrap on Linux.

```sh
lake exe cache get
lake --wfail build Challenge Solution
lake comparator
```

The only placeholder is the theorem to compare in `Challenge.lean`.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
All local Lean modules belong to this directory. The project is licensed
under [Apache-2.0](../LICENSE).
