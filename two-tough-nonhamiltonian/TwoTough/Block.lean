/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoTough.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FinCases

/-!
# The local obstruction in `L`

`L` has no numbering of the kind that a Hamilton path would leave on a copy that it crosses without
meeting `T` and without ending there.
-/

public section

namespace Toughness.Impl

/-- No injective numbering of `L` gives every vertex other than `u` and `v` both a successor and a
predecessor among its neighbours in `L`: these edges would close a cycle. -/
theorem no_local (p : Fin 8 → ℤ) (hp : Function.Injective p)
    (hs : ∀ x, term x = false → ∃ y, adjL x y = true ∧ p y = p x + 1)
    (hq : ∀ x, term x = false → ∃ y, adjL x y = true ∧ p y = p x - 1) : False := by
  have ne : ∀ x y, x ≠ y → p x ≠ p y := fun x y h e => h (hp e)
  have s1 : p 4 = p 1 + 1 ∨ p 5 = p 1 + 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hs 1 rfl
  have q1 : p 4 = p 1 - 1 ∨ p 5 = p 1 - 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hq 1 rfl
  have s3 : p 6 = p 3 + 1 ∨ p 7 = p 3 + 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hs 3 rfl
  have q3 : p 6 = p 3 - 1 ∨ p 7 = p 3 - 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hq 3 rfl
  have s4 : p 0 = p 4 + 1 ∨ p 1 = p 4 + 1 ∨ p 5 = p 4 + 1 ∨ p 7 = p 4 + 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hs 4 rfl
  have q4 : p 0 = p 4 - 1 ∨ p 1 = p 4 - 1 ∨ p 5 = p 4 - 1 ∨ p 7 = p 4 - 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hq 4 rfl
  have s5 : p 1 = p 5 + 1 ∨ p 2 = p 5 + 1 ∨ p 4 = p 5 + 1 ∨ p 6 = p 5 + 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hs 5 rfl
  have q5 : p 1 = p 5 - 1 ∨ p 2 = p 5 - 1 ∨ p 4 = p 5 - 1 ∨ p 6 = p 5 - 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hq 5 rfl
  have s6 : p 2 = p 6 + 1 ∨ p 3 = p 6 + 1 ∨ p 5 = p 6 + 1 ∨ p 7 = p 6 + 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hs 6 rfl
  have q6 : p 2 = p 6 - 1 ∨ p 3 = p 6 - 1 ∨ p 5 = p 6 - 1 ∨ p 7 = p 6 - 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hq 6 rfl
  have s7 : p 0 = p 7 + 1 ∨ p 3 = p 7 + 1 ∨ p 4 = p 7 + 1 ∨ p 6 = p 7 + 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hs 7 rfl
  have q7 : p 0 = p 7 - 1 ∨ p 3 = p 7 - 1 ∨ p 4 = p 7 - 1 ∨ p 6 = p 7 - 1 := by
    simpa [Fin.exists_fin_succ, adjL] using hq 7 rfl
  have n01 := ne 0 1 (by decide)
  have n02 := ne 0 2 (by decide)
  have n03 := ne 0 3 (by decide)
  have n04 := ne 0 4 (by decide)
  have n05 := ne 0 5 (by decide)
  have n06 := ne 0 6 (by decide)
  have n07 := ne 0 7 (by decide)
  have n12 := ne 1 2 (by decide)
  have n13 := ne 1 3 (by decide)
  have n14 := ne 1 4 (by decide)
  have n15 := ne 1 5 (by decide)
  have n16 := ne 1 6 (by decide)
  have n17 := ne 1 7 (by decide)
  have n23 := ne 2 3 (by decide)
  have n24 := ne 2 4 (by decide)
  have n25 := ne 2 5 (by decide)
  have n26 := ne 2 6 (by decide)
  have n27 := ne 2 7 (by decide)
  have n34 := ne 3 4 (by decide)
  have n35 := ne 3 5 (by decide)
  have n36 := ne 3 6 (by decide)
  have n37 := ne 3 7 (by decide)
  have n45 := ne 4 5 (by decide)
  have n46 := ne 4 6 (by decide)
  have n47 := ne 4 7 (by decide)
  have n56 := ne 5 6 (by decide)
  have n57 := ne 5 7 (by decide)
  have n67 := ne 6 7 (by decide)
  clear hs hq ne hp
  generalize p 0 = a0 at *
  generalize p 1 = a1 at *
  generalize p 2 = a2 at *
  generalize p 3 = a3 at *
  generalize p 4 = a4 at *
  generalize p 5 = a5 at *
  generalize p 6 = a6 at *
  generalize p 7 = a7 at *
  grind

end Toughness.Impl
