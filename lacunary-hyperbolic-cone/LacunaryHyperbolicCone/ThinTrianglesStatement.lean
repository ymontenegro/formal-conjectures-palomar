/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.CayleyCells

@[expose] public section

/-!
# Statement about thin triangles

Geodesic triangles in `HH hR` are `rₙ`-thin at scales smaller than a multiple of `rₙ₊₁`.
-/
noncomputable section
namespace LacunaryHyperbolic

namespace Thin
open Relators CellGeometry

/-- The sides are geodesic words `α : x → y`, `β : y → z`, `γ : z → x`. A point of `α` is
`x * ev u` with `α = u ++ v`. One side is enough: the others follow by rotating the triangle. -/
def ThinTriangles : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (R : ℕ → Word) (hR : ClassicalData R),
    StrictMono (fun n ↦ (R n).length) → (∀ n, 1000 ≤ (R n).length) →
    ∀ (n : ℕ) (x y z : HH hR) (α β γ : Word),
      Geo (sg hR) α → Geo (sg hR) β → Geo (sg hR) γ →
      x * ev (sg hR) α = y → y * ev (sg hR) β = z → z * ev (sg hR) γ = x →
      (len (sg hR) x : ℝ) ≤ c * (R (n + 1)).length →
      (len (sg hR) y : ℝ) ≤ c * (R (n + 1)).length →
      (len (sg hR) z : ℝ) ≤ c * (R (n + 1)).length →
      ∀ u v : Word, α = u ++ v → ∃ u' v' : Word,
        (β = u' ++ v' ∧
          len (sg hR) ((x * ev (sg hR) u)⁻¹ * (y * ev (sg hR) u')) ≤ (R n).length) ∨
        (γ = u' ++ v' ∧
          len (sg hR) ((x * ev (sg hR) u)⁻¹ * (z * ev (sg hR) u')) ≤ (R n).length)

end Thin

end LacunaryHyperbolic
