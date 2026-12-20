# An induced path whose edges can be deleted

Let $k$ be a nonnegative integer. In a finite simple graph with vertex
connectivity at least $7776k^4+k+2$, any two vertices are joined by an
induced path whose **edges** can be deleted while leaving a $k$-connected
graph. All vertices remain, including both endpoints. Here $k$-connectivity
requires more than $k$ vertices and connectivity after the removal of any
set of fewer than $k$ vertices. Equal endpoints allow a path of length zero.

[The statement](Challenge.lean) asks for the existence of a sufficient
function of $k$. It comes from an [earlier revision of Formal Conjectures](https://github.com/ymontenegro/formal-conjectures/blob/51026fe44d2898028c71990db380829f39b7aca4/FormalConjectures/Other/LovaszPathRemoval.lean).
[The Lean proof](Solution.lean) adapts [Theorem 1.3 of Kawarabayashi, Lee,
Reed and Wollan](https://doi.org/10.1016/j.jctb.2007.11.003). Their proof
uses $1600k^4+k+2$. The larger [bound used here](LovaszEdge/Bounds.lean)
allows room to find highly connected subgraphs and route paths with
repeated terminals. The result concerns edge deletion only.

## Proof outline

1. Handle $k=0$ directly. For positive $k$, start with an induced path $P$
   between the given vertices. Deleting its edges costs at most two
   neighbours per vertex. In the remaining graph $H$, find a set $S$ of
   more than $2k$ vertices that induces a $2k$-connected graph. The
   [core lemma](LovaszEdge/Core.lean) minimizes the size of a nonempty set
   subject to a bound on its [boundary weight](LovaszEdge/Weight.lean).
2. Fix $S$. Consider induced paths for which the surviving graph on $S$
   stays connected after fewer than $k$ vertex deletions. The
   [rank](EdgeRanks/Rank.lean) of $v$ is the largest $t\le k$ for which
   deleting fewer than $t$ vertices other than $v$ from $H$ always leaves
   a path from $v$ to $S$. Choose $P$ to [maximize](EdgeRanks/Score.lean)
   the sum of $(|V|+1)^{\mathrm{rank}(v)}$ over all vertices.
3. If the minimum rank is $m<k$, choose a largest side $D$ separated
   from $S$ in $H$ by $m$ vertices. Apply the core lemma again, this time
   to the original graph on $D$. It gives a $q$-connected set $F$ with
   small internal boundary, where $q=36k^2$. Use
   [Menger's theorem on both sides](EdgeRanks/Packing.lean) to obtain
   disjoint paths to $F$ and to $S$. A common terminal of two sets
   can supply a path of length zero.
4. [Route a detour](EdgeRanks/Connector.lean) and repair paths through
   $F$. The [requests](EdgeRanks/Terminals.lean) include the endpoints
   needed to preserve higher ranks. To handle repeated terminals, reserve
   a set $T$ and assign distinct neighbours outside it to the incidences.
   The [linkage argument](LovaszEdge/Bridge.lean) uses the Thomas–Wollan
   theorem with connectivity $16r$ for $r$ pairs of distinct terminals.
   The two counts satisfy $16r+|T|\le q$.
5. The new induced path frees an edge that gives a vertex of $F$ an
   [extra route to the core](EdgeRanks/Gain.lean). Higher ranks are
   [preserved](EdgeRanks/High.lean). Improving even one minimum rank
   outweighs the entire old contribution of rank $m$. This contradicts
   maximality. Every vertex therefore has rank $k$, which together with
   connectivity inside $S$ [gives the result](EdgeRanks/Finish.lean).

## Sources and verification

The [metadata](formalization.yaml) credits the earlier path removal
proofs and records the source revisions. Juan Pablo Traverso Gianini
wrote the bundled [Menger](MengerHamilton/Menger.lean) and
[Thomas–Wollan](ThomasWollan/Main.lean) libraries, both under Apache-2.0.
All eleven Thomas–Wollan modules and the two Menger proof modules are
unchanged. [Hamiltonian.lean](MengerHamilton/Hamiltonian.lean) retains
the original connectivity definition and omits unrelated imports and
Hamiltonian cycle results. The original licenses are included in
[MengerHamilton](MengerHamilton/LICENSE) and [ThomasWollan](ThomasWollan/LICENSE).

Run these commands from this directory with the pinned Lean toolchain
and Bubblewrap on Linux.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

The only placeholder is the target in `Challenge.lean`. The solution
uses only `propext`, `Classical.choice` and `Quot.sound` as axioms.
The upstream Thomas–Wollan files produce warnings on Lean 4.37.1.
The project is licensed under [Apache-2.0](LICENSE).
