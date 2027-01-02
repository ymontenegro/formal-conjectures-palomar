# Lean 4 proofs

Each directory is a Lean 4 project. In each one, `Challenge.lean` states the result for review and
`Solution.lean` proves it. The tables give the status of each project with
[Palomar](https://palomar-registry.org).

The mathematics is due mainly to the authors named in the tables, and the main contribution here is the
Lean proof.
The README or the metadata of each project gives full sources, earlier Lean work and differences with the
papers.

## Paths and connectivity in graphs

| Project | Result | Mathematics | Palomar |
| --- | --- | --- | --- |
| [Lovász path removal, k = 1](lovasz-path-removal) | In a 3-connected graph, any two vertices are joined by an induced path whose deletion leaves a connected graph on at least two vertices | Known; recorded by [Kriesell](https://users.fmf.uni-lj.si/mohar/Problems/P0504Kriesell1.pdf), and related to a theorem of [Tutte](https://doi.org/10.1112/plms/s3-13.1.743) (1963) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000098&version=1) |
| [Lovász path removal, k = 2](lovasz-path-removal-two) | In a 5-connected graph, any two vertices are joined by an induced path whose deletion leaves a 2-connected graph | [Kriesell](https://onlinelibrary.wiley.com/doi/10.1002/1097-0118%28200101%2936%3A1%3C52%3A%3AAID-JGT5%3E3.0.CO%3B2-N) (2001); the proof adapts [Chen, Gould and Yu](https://yu.math.gatech.edu/Papers/tightpath.pdf#page=12) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000097&version=1) |
| [Path removal, edge version](lovasz-path-removal-edge) | With connectivity at least 7776k⁴ + k + 2, any two vertices are joined by an induced path whose edges can be deleted leaving a k-connected graph | [Kawarabayashi, Lee, Reed and Wollan](https://doi.org/10.1016/j.jctb.2007.11.003) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000155&version=1) |
| [Short augmenting paths in expanders](csoka-lippner) | In a finite d-regular expander on an even number N of vertices, with d ≥ 3, if a matching leaves a proportion ε > 0 of the vertices free, then there is an augmenting path of length at most C log³(2/ε), where C depends only on d and the expansion constant, or at most d edges leave some set of odd size between 3 and N − 3 | [Csóka and Lippner](https://doi.org/10.4171/GGD/395) (2017), Theorem 1.4; the proof corrects some steps, listed in the project | [Verified on GitHub](https://github.com/ymontenegro/formal-conjectures-palomar/actions/runs/53054939757); submission to Palomar pending |
| [Mader's theorem on disjoint S-paths](mader-s-paths) | A min-max formula for the number of vertex-disjoint paths joining different classes of vertices | [Mader](https://doi.org/10.1007/BF01226465) (1978); see also [Schrijver](https://doi.org/10.1006/jctb.2000.2029) | Awaiting registration |
| [Strong orientation theorem](nash-williams-strong-orientation) | Every finite multigraph has an orientation that keeps, for every pair of vertices, at least half of the edge connectivity, rounded down | [Nash-Williams](https://doi.org/10.4153/CJM-1960-049-6) (1960) | Awaiting registration |

## Directed graphs and hypergraphs

| Project | Result | Mathematics | Palomar |
| --- | --- | --- | --- |
| [Counterexample to Ádám's conjecture](adam-conjecture) | An oriented graph on 70 vertices in which reversing any arc increases the number of directed cycles | Conjecture of Ádám; the construction adapts one of [Thomassen](https://doi.org/10.1016/j.jctb.2023.01.005) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000096&version=1) |
| [Gallai's circuit cover conjecture](gallai-circuit-cover) | The vertices of a finite strong digraph with at least two vertices are covered by α directed circuits, where α is the stability number | Conjecture of Gallai; [Bessy and Thomassé](https://doi.org/10.1007/s00493-007-2073-3) (2007) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000082&version=1) |
| [Partition into α − 1 paths](thomasse-path-partition) | The vertices of a strong digraph with stability number α ≥ 2 are partitioned into α − 1 directed paths | Conjecture of Las Vergnas; [Thomassé](https://doi.org/10.1006/jctb.2001.2055) (2001) | Awaiting registration |
| [Weighted Lucchesi–Younger theorem](lucchesi-younger-weighted) | The minimum weight of a dijoin is the maximum packing of directed cuts within the weights | [Lucchesi and Younger](https://doi.org/10.1112/jlms/s2-17.3.369) (1978) | Awaiting registration |
| [Counterexample on the Kőnig property](konig-hypergraph-counterexample) | A conjecture on the Kőnig property of infinite hypergraphs fails, even when every hyperedge has exactly three vertices. Also a special case of the infinite Lucchesi–Younger conjecture | Conjecture of [Gollin and Heuer](https://arxiv.org/abs/1909.08373v3); hypergraphs of [Hollom and Randall Shaw](https://arxiv.org/abs/2511.13709) (2026) and of [Ahlswede and Khachatrian](https://doi.org/10.1016/0012-365X(95)00243-P) (1996) | Awaiting registration |
| [Special cases on the Kőnig property](konig-property-special-cases) | A hypergraph with only finite hyperedges has the Kőnig property if all its finite subhypergraphs do, when its intersection graph is chordal or is the comparability or incomparability graph of a partial order | Special cases of a conjecture of [Gollin and Heuer](https://arxiv.org/abs/1909.08373v3); prior results of Zaguia, Aharoni and Korman, and Aharoni and Loebl are credited in the package. No claim of priority | Awaiting registration |

## Hamiltonicity, degrees and polynomials of graphs

| Project | Result | Mathematics | Palomar |
| --- | --- | --- | --- |
| [Not every 2-tough graph is Hamiltonian](two-tough-nonhamiltonian) | For every ε > 0 there is a (9/4 − ε)-tough graph without a Hamiltonian path | [Bauer, Broersma and Veldman](https://doi.org/10.1016/S0166-218X(99)00141-9) (2000) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000083&version=1) |
| [Counterexample to Tutte's conjecture](tutte-bicubic-counterexample) | A cubic, bipartite, 3-connected graph on 54 vertices that is not Hamiltonian | [Ellingham and Horton](https://doi.org/10.1016/0095-8956(83)90046-1) (1983) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000087&version=2) |
| [Stiebitz's theorem](stiebitz-partition) | If every vertex v has degree at least a(v) + b(v) + 1, the vertices split into two parts that keep degrees at least a(v) and b(v) | [Stiebitz](https://doi.org/10.1002/%28SICI%291097-0118%28199611%2923:3%3C321::AID-JGT12%3E3.0.CO;2-H) (1996) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000096&version=1) |
| [Peak-nesting polynomials](peak-nesting-ulc) | A conjecture on ultra log-concavity fails at 130 vertices, and at 139 for connected graphs | Conjecture of [Alexandersson and Leite](https://arxiv.org/abs/2609.38084v1); the refutation was [already public](https://github.com/the-omega-institute/trureturing/issues/25927) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000183&version=1) |

## Matroids and combinatorial optimization

| Project | Result | Mathematics | Palomar |
| --- | --- | --- | --- |
| [Coherent colorings of matroids](coherent-matroid-coloring) | If two deletions of a finite matroid are each k-colorable for k ≥ 1, at most ⌈3k/2⌉ colors suffice to make each class independent after either deletion | [Bérczi, Chandrasekaran, Király and Szabo](https://arxiv.org/abs/2612.26857v1) (2026), Theorem 1.2 (existence) | [GitHub checks](https://github.com/ymontenegro/formal-conjectures-palomar/actions/workflows/coherent-matroid-coloring.yml) · Submission pending |
| [Prices for two matroid buyers](matroid-buyer-pricing) | For two strongly base-orderable matroids whose common ground set splits into one base of each, a single price vector makes the complement of every cheapest base of either a base of the other | [Bérczi, Kakimura and Kobayashi](https://arxiv.org/abs/2007.08759) (2020), Theorem 2 for Conjecture 1 of Dütting and Végh | [GitHub checks](https://github.com/ymontenegro/formal-conjectures-palomar/actions/workflows/matroid-buyer-pricing.yml) · Submission pending |
| [Integer Carathéodory and clique covers](integer-caratheodory) | A lattice point in a pointed rational cone of dimension n ≥ 1 uses at most 2n − 1 members of a given Hilbert basis. In an n-vertex perfect graph, some minimum cover for natural vertex weights uses at most n distinct cliques | [Cook, Fonlupt and Schrijver](https://ir.cwi.nl/pub/10058/10058D.pdf) (1986), Theorems 1 and 4 | [GitHub checks](https://github.com/ymontenegro/formal-conjectures-palomar/actions/workflows/integer-caratheodory.yml) · Submission pending |
| [Packing T-joins](t-join-packing) | For an even terminal set T with minimum T-cut size τ, there are ⌊τ/2⌋ edge-disjoint T-joins when all degrees are even or T consists of the odd-degree vertices | [DeVos and Seymour](https://www.sfu.ca/~mdevos/papers/pack-tjoin.pdf#page=2), Theorem 1.1, resolving a conjecture of Zhang. Odd-degree uncrossing in [Yang](https://hexagonmath.org/pdf/2612.04143v1#page=12) | [GitHub checks](https://github.com/ymontenegro/formal-conjectures-palomar/actions/workflows/t-join-packing.yml) · Submission pending |

## Geometry and set theory

| Project | Result | Mathematics | Palomar |
| --- | --- | --- | --- |
| [Two-point sets](two-point-sets) | Some subset of the plane meets every line in exactly two points, and each line can be given its own cardinal from 2 to the continuum | Mazurkiewicz (1914); [Sierpiński](https://doi.org/10.4064/fm-40-1-1-2) (1953) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000217&version=1) |
| [Three clouds and the continuum hypothesis](clouds-continuum) | Three clouds cover the plane if and only if the continuum hypothesis holds | Komjáth (2001); [Schmerl](https://doi.org/10.4064/fm177-3-2) (2003) | [Registered](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000218&version=1) |
| [Borel circle squaring](borel-circle-squaring) | A disc can be cut into finitely many Borel pieces that are translated to form a square of the same area | [Marks and Unger](https://arxiv.org/abs/1612.05833v2) (2017), after [Laczkovich](https://doi.org/10.1515/crll.1990.404.77) (1990) | Awaiting registration |
| [Conway–Sloane tetralattices](conway-sloane-tetralattices) | Two lattices in dimension 4 with the same number of vectors of each length are isometric only when two parameters coincide | Conjecture of Conway and Sloane; [Cerviño and Hein](https://arxiv.org/abs/0910.2127) (2011) | Awaiting registration |

## Groups, algebra and matrices

| Project | Result | Mathematics | Palomar |
| --- | --- | --- | --- |
| [The Gaboriau–Lyons theorem](gaboriau-lyons) | For every countable nonamenable group, almost every orbit of its Bernoulli action on [0,1]^Γ is a union of orbits of an essentially free ergodic action of the free group on two generators | [Gaboriau and Lyons](https://doi.org/10.1007/s00222-009-0187-5) (2009); the proof follows a different route, described in the project | Awaiting registration |
| [Asymptotic cones with fundamental group ℤ](lacunary-hyperbolic-cone) | Some group with two generators has, for a suitable scaling sequence, asymptotic cones that are bi-Lipschitz equivalent to the product of a real tree and a circle, which answers a question of Gromov | [Ol'shanskii, Osin and Sapir](https://doi.org/10.2140/gt.2009.13.2051) (2009); uses adapted code from [formal-papers](https://github.com/google-deepmind/formal-papers) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) | Awaiting registration |
| [The Nagata automorphism is wild](nagata-wild-automorphism) | In characteristic zero, it is not a composition of elementary automorphisms | Conjecture of Nagata; [Shestakov and Umirbaev](https://doi.org/10.1090/S0894-0347-03-00440-5) (2004); the proof follows [Kuroda](https://arxiv.org/abs/0801.0117v2) | Awaiting registration |
| [Danielewski surfaces](danielewski-surfaces) | Two complex surfaces can be non-isomorphic even though their products with a line are isomorphic | Danielewski (1989); see also [Fieseler](https://doi.org/10.1007/BF02564471) | Awaiting registration |
| [The unitaries of Voiculescu](voiculescu-unitaries) | For n ≥ 2, the distance from Voiculescu's n × n pair to the commuting pairs of unitaries is exactly 2cos(π/2n) | [Voiculescu](https://acta.bibl.u-szeged.hu/14910/1/math_045_429-431.pdf) (1983); [Loring](https://doi.org/10.3842/SIGMA.2014.077) (2014); [preprint](https://hexagonmath.org/2612.01180v1) with the exact value | Awaiting registration |

## Checking a proof

With the Lean toolchain manager installed, run these commands from the repository root, with the
directory of the project you want to check. The last command uses Bubblewrap on Linux.

```sh
cd nagata-wild-automorphism
lake exe cache get
lake --wfail build
lake comparator
```

The placeholder in `Challenge.lean` marks the statement that Comparator checks against the solution. The
solutions use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

All projects use the [Apache License 2.0](LICENSE). They are AI-assisted, as recorded in the metadata of
each project.
