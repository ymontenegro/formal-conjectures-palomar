/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoPointSets.Ones

/-!
# Two-point sets of Mazurkiewicz and prescribed intersections with lines

The proofs are in `TwoPointSets.Main`, `TwoPointSets.Sharpness` and `TwoPointSets.Ones`.
-/

public section

open Cardinal

namespace TwoPointSets

/-- **Main theorem.** To each line `L` assign a cardinal `κ L` between `2` and `𝔠`. A set `A` with
fewer than `𝔠` points that meets each line `L` in at most `κ L` points is contained in a set that
meets each line `L` in exactly `κ L` points. For `A = ∅` this is the theorem of
Sierpiński (1953), which is also Corollary 1 of Bagemihl and Erdős. -/
theorem extension_prescribed (κ : AffineSubspace ℝ Plane → Cardinal.{0})
    (hκ2 : ∀ L, IsLine L → 2 ≤ κ L) (hκc : ∀ L, IsLine L → κ L ≤ 𝔠)
    (A : Set Plane) (hA : #A < 𝔠)
    (hAκ : ∀ L : AffineSubspace ℝ Plane, IsLine L → #↥((L : Set Plane) ∩ A) ≤ κ L) :
    ∃ M : Set Plane, A ⊆ M ∧ ∀ L : AffineSubspace ℝ Plane, IsLine L →
      #↥((L : Set Plane) ∩ M) = κ L :=
  Proofs.extension_prescribed κ hκ2 hκc A hA hAκ

/-- Every set with fewer than `𝔠` points that meets each line in at most two points is contained in
a set that meets each line in exactly two points. -/
theorem extension (A : Set Plane) (hA : #A < 𝔠)
    (h2 : ∀ L : AffineSubspace ℝ Plane, IsLine L → ((L : Set Plane) ∩ A).encard ≤ 2) :
    ∃ M : Set Plane, A ⊆ M ∧ ∀ L : AffineSubspace ℝ Plane, IsLine L →
      ((L : Set Plane) ∩ M).encard = 2 :=
  Proofs.extension A hA h2

/-- **Mazurkiewicz (1914).** Some subset of the plane meets every line in exactly two points. -/
theorem mazurkiewicz :
    ∃ M : Set Plane, ∀ L : AffineSubspace ℝ Plane, IsLine L →
      ((L : Set Plane) ∩ M).encard = 2 :=
  Proofs.mazurkiewicz

/-- The hypothesis `#A < 𝔠` in `extension` cannot be weakened to `#A ≤ 𝔠`. -/
theorem exists_not_extendable :
    ∃ A : Set Plane, #A = 𝔠 ∧
      (∀ L : AffineSubspace ℝ Plane, IsLine L → ((L : Set Plane) ∩ A).encard ≤ 2) ∧
      ¬ ∃ M : Set Plane, A ⊆ M ∧ ∀ L : AffineSubspace ℝ Plane, IsLine L →
        ((L : Set Plane) ∩ M).encard = 2 :=
  Proofs.exists_not_extendable

/-- No subset of the plane meets every line in exactly one point. -/
theorem no_one_point_set :
    ¬ ∃ M : Set Plane, ∀ L : AffineSubspace ℝ Plane, IsLine L →
      ((L : Set Plane) ∩ M).encard = 1 :=
  Proofs.no_one_point_set

/-- The cardinal `1` may be prescribed on some lines. For each point `p` count the lines of
cardinal `1` through `p`. The sum of these numbers over any set of fewer than `𝔠` points must be less than `𝔠`.
Compare Corollary 2 of Bagemihl and Erdős. -/
theorem extension_prescribed_one (κ : AffineSubspace ℝ Plane → Cardinal.{0})
    (hκ1 : ∀ L, IsLine L → 1 ≤ κ L) (hκc : ∀ L, IsLine L → κ L ≤ 𝔠)
    (hU : ∀ D : Set Plane, #D < 𝔠 → Cardinal.sum (fun p : D =>
      #{L : AffineSubspace ℝ Plane // IsLine L ∧ κ L = 1 ∧ (p : Plane) ∈ L}) < 𝔠)
    (A : Set Plane) (hA : #A < 𝔠)
    (hAκ : ∀ L : AffineSubspace ℝ Plane, IsLine L → #↥((L : Set Plane) ∩ A) ≤ κ L) :
    ∃ M : Set Plane, A ⊆ M ∧ ∀ L : AffineSubspace ℝ Plane, IsLine L →
      #↥((L : Set Plane) ∩ M) = κ L :=
  Proofs.extension_prescribed_one κ hκ1 hκc hU A hA hAκ

/-- To each line `y = m x + b` assign a cardinal between `2` and `𝔠`. The graph of some function
`ℝ → ℝ` meets each of these lines in exactly the assigned number of points. This is Corollary 3 of
Bagemihl and Erdős. -/
theorem exists_curve_prescribed (κ : ℝ → ℝ → Cardinal.{0}) (hκ2 : ∀ m b, 2 ≤ κ m b)
    (hκc : ∀ m b, κ m b ≤ 𝔠) :
    ∃ f : ℝ → ℝ, ∀ m b, #{x : ℝ | f x = m * x + b} = κ m b :=
  Proofs.exists_curve_prescribed κ hκ2 hκc

/-- The graph of some function `ℝ → ℝ` meets every nonvertical line in exactly two points. -/
theorem exists_curve_two :
    ∃ f : ℝ → ℝ, ∀ m b, {x : ℝ | f x = m * x + b}.encard = 2 :=
  Proofs.exists_curve_two

end TwoPointSets
