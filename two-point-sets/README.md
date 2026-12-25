# Two-point sets of Mazurkiewicz and prescribed intersections with lines

Mazurkiewicz proved in 1914 that some subset of the plane meets every line in
exactly two points. Such a set is called a *two-point set*. Sierpiński
[proved in 1953](https://doi.org/10.4064/fm-40-1-1-2) that one can prescribe a
separate cardinal between 2 and the continuum $\mathfrak c$ for each line.
Bagemihl and Erdős [obtained the same theorem in 1955](https://doi.org/10.4064/fm-41-1-57-67)
as a corollary of a more general one, and also allowed the cardinal 1 on some
lines.

[The statements](Challenge.lean) are the following.

- `extension_prescribed`, the main theorem: assign to each line $L$ a cardinal
  $\kappa(L)$ with $2\le\kappa(L)\le\mathfrak c$. Every set with fewer than
  $\mathfrak c$ points that meets each $L$ in at most $\kappa(L)$ points is
  contained in a set that meets each $L$ in exactly $\kappa(L)$ points. The
  theorem of Sierpiński is the case of the empty initial set.
- `extension`: every set with fewer than $\mathfrak c$ points that meets each
  line in at most two points is contained in a two-point set.
- `mazurkiewicz`: two-point sets exist.
- `exists_not_extendable`: `extension` fails for sets with $\mathfrak c$ points.
  The proof uses the unit circle.
- `no_one_point_set`: no set meets every line in exactly one point.
- `extension_prescribed_one`: the cardinal 1 is also allowed on some lines, if
  few of them pass through each point.
- `exists_curve_prescribed` and `exists_curve_two`: some function
  $f:\mathbb R\to\mathbb R$ has a graph that meets each nonvertical line in the
  prescribed number of points, for example in exactly two.

## Proof outline

The proof is the classical transfinite recursion, with one new point at a time.
Sierpiński proves his theorem with a recursion of this kind.

1. There is one task for each line $L$ and each element of a set of size
   $\kappa(L)$. There are at most $\mathfrak c$ tasks. Well-order them so that
   every initial segment has fewer than $\mathfrak c$ elements.
2. A task of $L$ adds a point of $L$ if $L$ still has fewer than $\kappa(L)$
   points. The new point avoids every other line that already has two points.
   It exists because the earlier points are fewer than $\mathfrak c$.
3. If $L$ ended with fewer than $\kappa(L)$ points, each of its tasks would have
   added a point, which gives $\kappa(L)$ points.
4. If $\kappa(L)=n$ is finite and $L$ ended with $n+1$ points, the last of them
   to enter found $n$ points on $L$. A task of $L$ would not have added it, and a
   task of another line allows at most one earlier point on $L$.
5. If $\kappa(L)$ is infinite, tasks of other lines add at most two points to $L$.

[Incidence](TwoPointSets/Incidence.lean) carries this out for families of sets
that pairwise meet in at most one point. [Lines](TwoPointSets/Lines.lean) applies
it to affine spaces over an infinite field, and [Main](TwoPointSets/Main.lean) to
the plane. [Sharpness](TwoPointSets/Sharpness.lean) has the two negative results.

## Lines with one prescribed point

In [Ones](TwoPointSets/Ones.lean) the new point also avoids the lines of cardinal
1 that already have a point. This needs a hypothesis. For each point $p$ count the
lines of cardinal 1 through $p$. The sum of these numbers over any set of fewer
than $\mathfrak c$ points must be less than $\mathfrak c$.

This corresponds to Corollary 2 of Bagemihl and Erdős. They associate with each
point $p$ a set $S_p$ of $f_p$ lines through $p$, bound the numbers $f_p$, and
allow the cardinal 1 on the union $S'$ of the sets $S_p$. We read $S_p$ as the
set of all lines of $S'$ through $p$, as in their application in Corollary 3,
where $S'$ is the set of all vertical lines and $f_p=1$. The theorem
`fails_for_assigned_lines` shows why all these lines must be counted: one can
choose a single line through each point so that every nonvertical line is
chosen.

## Sources

The mathematics is known, and we claim no priority. The theorem with prescribed
cardinals is due to Sierpiński, who generalized results of Mazurkiewicz and
Bagemihl.

Dijkstra, Kunen and van Mill
[attribute](https://doi.org/10.4064/fm-157-1-43-60) the extension theorem to the
proof of Mazurkiewicz and give the circle as the standard example of a set that
does not extend. We did not find the combination of prescribed cardinals and an
initial set stated in the sources that we read. The contribution is the
formalization. The [metadata](formalization.yaml) records which sources we read
and which we cite through others.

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
