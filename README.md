# Formal Conjectures proofs

Each directory contains a Lean project with a statement for review in `Challenge.lean`
and a proof in `Solution.lean`. The projects use the Apache License 2.0.

## Induced non-separating paths

[Lovász path removal, k = 1](lovasz-path-removal/Challenge.lean) proves that in a
finite 3-connected graph one can join any two prescribed vertices by an induced
path and delete all its vertices while leaving a connected graph on at least
two vertices. The [proof](lovasz-path-removal/LovaszPathRemoval/One.lean)
chooses a path with a largest possible component outside it. If another component
remains, the attachment points on the path give a cut of size at most two.

The [metadata](lovasz-path-removal/formalization.yaml) links to the original
Formal Conjectures statement and the source of the vertex connectivity definition.

## Checking the proof

With the Lean toolchain manager installed, run the following commands from the
repository root. The last command uses Bubblewrap on Linux.

```sh
cd lovasz-path-removal
lake exe cache get
lake --wfail build Challenge Solution
lake comparator
```

The deliberate placeholder in the challenge marks the theorem that Comparator
checks against the solution. The solution may use only `propext`,
`Classical.choice` and `Quot.sound`.
