# A counterexample to Ádám's conjecture for oriented graphs

Ádám conjectured that every directed graph with a directed cycle has an
arc whose reversal reduces the number of directed cycles. [The statement](Challenge.lean)
refutes the claim for finite oriented graphs.
[The proof](Solution.lean) gives a counterexample in which
every reversal strictly increases the count. A directed cycle visits distinct
vertices, and cyclic rotations count as the same cycle.

## The graph

Start with ten left vertices numbered modulo 10. For each index $i$, add six
right vertices with the same neighbours. Each receives arcs from $i$ and
$i+1$ and sends arcs to $i+5$ and $i+6$. There are no other arcs.

This gives 70 vertices and 240 arcs. The graph is bipartite, so the
question for tournaments remains open. The construction adapts the graph
$D_{20}$ in [Thomassen, Section 2](https://doi.org/10.1016/j.jctb.2023.01.005).
His Theorem 1 gives an infinite family. Here we use one finite example
and a direct count. The [metadata](formalization.yaml) records the scope,
the earlier Lean statement and the checks performed.

## Counting the change

Consider the arc from left vertex 0 to one right vertex $r$ of type 0.
[Cancellation](Adam/Cancellation.lean) removes the common cycles from the
comparison. [Cutting a cycle at $r$](Adam/Anchored.lean) gives a simple
directed path in the graph without $r$. The reversal leaves this smaller
graph unchanged.

Before the reversal, a cycle using the arc must leave $r$ for 5 or 6.
After the reversal, a cycle using the new arc must enter $r$ from 1.
These indices refer to the left vertices.

| Change | Path after cutting at $r$ | Number |
|---|---|---:|
| Lost | 5 to 0 | 114,276,366 |
| Lost | 6 to 0 | 196,142,952 |
| Gained | 0 to 1 | 333,784,566 |

The net increase is 23,365,248. [The recurrence](Adam/Recurrence.lean)
removes each visited vertex and multiplies by the number of remaining
twins of the chosen type. [Lean checks the three values](Adam/Numbers.lean)
by kernel reduction. [The comparison](Adam/Reduction.lean) proves strict
increase for this arc. [The symmetry argument](Adam/Symmetry.lean)
uses rotations, a reflection, permutations of twins and reversal of all
arcs to cover every arc. It does not require the total number of cycles.

## Local checks

From this directory, with the pinned Lean toolchain and Bubblewrap on Linux,
run the following commands.

```sh
lake exe cache get
lake --wfail build Challenge Solution
lake comparator
```

The placeholder in `Challenge.lean` marks the statement to compare.
The solution uses only `propext`, `Classical.choice` and `Quot.sound`.
The [repository license](../LICENSE) is Apache-2.0.
