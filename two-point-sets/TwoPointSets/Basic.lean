/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lines of the Euclidean plane
-/

@[expose] public section

namespace TwoPointSets

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A line of the plane is an affine subspace whose direction has dimension 1. -/
def IsLine (L : AffineSubspace ℝ Plane) : Prop := Module.finrank ℝ L.direction = 1

end TwoPointSets
