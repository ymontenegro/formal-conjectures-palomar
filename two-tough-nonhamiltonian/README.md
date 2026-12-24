# Not every 2-tough graph is Hamiltonian

A graph $G$ is *$t$-tough* if $|S|\ge t\,c(G-S)$ for every set $S$ of vertices
whose deletion leaves $c(G-S)>1$ components. Every Hamiltonian graph is 1-tough.
The conjecture that every 2-tough graph is Hamiltonian, usually attributed to
Chvátal, was refuted by
[Bauer, Broersma and Veldman](https://doi.org/10.1016/S0166-218X(99)00141-9) in
2000. They proved that for every $\varepsilon>0$ there is a
$(9/4-\varepsilon)$-tough graph without a Hamilton path.

This directory contains a Lean proof of their result. [The statement](Challenge.lean)
follows the paper, and [the solution](Solution.lean) starts from the same
definitions. The graph $G(L,u,v,\ell,m)$ consists of $m$ copies of a graph $L$ on
8 vertices, a clique on the copies of $u$ and $v$, and $\ell$ vertices adjacent
to all others.

| Theorem | Paper | Content |
|---|---|---|
| `exists_tough_nontraceable` | Corollary 5 | $(9/4-\varepsilon)$-tough graphs without a Hamilton path |
| `bbv_tough_iff` | Theorem 4 | The toughness is $(\ell+4m)/(2m+1)$ for $\ell\ge2$, $m\ge1$ |
| `bbv_two_five` | Remark 1 | $\ell=2$, $m=5$: 42 vertices, 2-tough, not Hamiltonian |
| `bbv_nontraceable` | Theorem 3, $H=L$ | No Hamilton path if $m\ge2\ell+3$ |
| `bbv_nonhamiltonian` | Remark 1, $H=L$ | No Hamilton cycle if $\ell\ge1$, $m\ge2\ell+1$ |

## Proof outline

1. **No Hamilton path.** Number the vertices along the path. Some copy of $L$
   contains no end of the path and no vertex next to one of the $\ell$ universal
   vertices, since at most $2\ell+2$ copies are excluded. In this copy, every
   vertex other than $u$ and $v$ has its predecessor and its successor in the
   same copy. [In $L$ this is impossible](TwoTough/Block.lean), because these
   edges would close a cycle. The paper uses instead the segment of the path in
   the copy. See [Paths](TwoTough/Paths.lean).
2. **No Hamilton cycle.** Start the cycle at a universal vertex. Now at most
   $2\ell$ copies are excluded.
3. **Toughness.** Let $S$ leave more than one component. Then $S$ contains all
   universal vertices. If $\omega_i$ components of the $i$-th copy avoid $u$ and
   $v$, then $|S_i|\ge2\omega_i$ and $\omega_i\le2$. The Lean kernel checks this
   over the 256 subsets of $L$. The bound follows from
   $c(G-S)\le1+\sum\omega_i$. Deleting the universal vertices and the vertices
   of degree 4 in each copy of $L$ gives equality. See
   [Components](TwoTough/Components.lean).
4. **Corollary 5.** For $m=2\ell+3$ the toughness is $(9\ell+12)/(4\ell+7)$,
   which tends to $9/4$. [The last module](TwoTough/Main.lean) also proves that
   the graph with $\ell=2$ and $m=7$, on 58 vertices, is 2-tough and has no
   Hamilton path.

## Related work

The mathematical results are due to Bauer, Broersma and Veldman. The
contribution here is the formalization.

- [RayVR/tsp-lean](https://github.com/RayVR/tsp-lean/blob/cf82b493dc43e9e2ed41c94f882b8b3e856c469e/ToughGraph.lean)
  defines the same graph on 42 vertices in Lean and proves a bound for weights
  on its nonedges. It states the toughness and the absence of a Hamilton cycle
  in the accompanying text.
- [Altifina-Dev/chvatal-toughness](https://github.com/Altifina-Dev/chvatal-toughness/tree/b58499eaf96430f48b4f4937f251541e7b001300)
  treats the opposite direction: a large constant toughness implies a Hamilton
  cycle. The corresponding [preprint](https://arxiv.org/abs/2612.22466v3) cites
  the 2000 paper for the lower bound $9/4$ on any such constant.
- PALOMAR-2026-12-15-000058 proves that toughness polylogarithmic in the number
  of vertices implies Hamilton-connectedness.

The [metadata](formalization.yaml) records the sources, scope and checks.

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
