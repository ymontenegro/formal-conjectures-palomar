/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Families of relators

The classical C'(1/24) condition for an infinite family of words in two letters, and the relators
of the central extension used in Section 5 of Ol'shanskii, Osin and Sapir, *Lacunary hyperbolic
groups*. The condition is stated for oriented occurrences, so it also excludes proper powers and
repeated relators.
-/
namespace LacunaryHyperbolic

namespace Relators
abbrev Word := List (Fin 2 × Bool)
def oriented (w : Word) (b : Bool) : Word := if b then w else FreeGroup.invRev w
def IsCyclicallyReduced (w : Word) : Prop :=
  ∀ i : ℕ, FreeGroup.IsReduced (w.rotate i)

def ClassicalData (R : ℕ → Word) : Prop :=
  (∀ n, (R n).length > 0 ∧ IsCyclicallyReduced (R n)) ∧
  ∀ (n m : ℕ) (b c : Bool) (i j : ℕ),
    i < (R n).length → j < (R m).length →
    (n, b, i) ≠ (m, c, j) → ∀ p : Word,
      p.IsPrefix ((oriented (R n) b).rotate i) →
      p.IsPrefix ((oriented (R m) c).rotate j) →
      24 * p.length < (R n).length

def rels (R : ℕ → Word) (k : ℕ → ℕ) : Set (FreeGroup (Fin 2)) :=
  {w | (∃ n, w = FreeGroup.mk (R n) ^ k n) ∨
    ∃ n s, w = FreeGroup.mk (R n) * FreeGroup.of s *
      (FreeGroup.mk (R n))⁻¹ * (FreeGroup.of s)⁻¹}

def eval (R : ℕ → Word) (k : ℕ → ℕ) (w : Word) : PresentedGroup (rels R k) :=
  PresentedGroup.mk (rels R k) (FreeGroup.mk w)

end Relators

end LacunaryHyperbolic
