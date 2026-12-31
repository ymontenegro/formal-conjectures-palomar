/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.Main

@[expose] public section

/-!
# Solution

The statement of `Challenge.lean`, with the definitions of `CsokaLippner.Statement`.
-/

namespace CsokaLippner

noncomputable section
open scoped Classical

/-- **Csóka–Lippner, Theorem 1.4, for graphs of even order.** For every `c₀ > 0` and every integer
`d ≥ 3` there is a constant `C > 0` with the following property. Let `G` be a `d`-regular graph on
an even number `n` of vertices such that at least `c₀ |A| (n - |A|) / n` edges leave every set `A`
of vertices. If a matching `M` leaves at least `ε n` vertices free, with `0 < ε ≤ 1`, then there is
an augmenting path of length at most `C log³ (2 / ε)`, or there is a set `A` of odd size, with
`3 ≤ |A| < n - 1`, that at most `d` edges leave. -/
theorem short_augmenting_path :
    ∀ c₀ : ℝ, 0 < c₀ → ∀ d : ℕ, 3 ≤ d →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → Even n →
    ∀ G M : SimpleGraph (Fin n),
    (∀ v, (Finset.univ.filter fun w => G.Adj v w).card = d) →
    (∀ A : Finset (Fin n), c₀ * A.card * (n - (A.card : ℝ)) / n ≤ boundary G A) →
    matching G M → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ε * n ≤ (Finset.univ.filter (free M)).card →
    (∃ ℓ : ℕ, (ℓ : ℝ) ≤ C * (Real.log (2 / ε)) ^ 3 ∧
      ∃ p : Fin (ℓ + 1) → Fin n, augments G M p) ∨
    (∃ A : Finset (Fin n), 3 ≤ A.card ∧ A.card + 1 < n ∧ Odd A.card ∧ boundary G A ≤ d) :=
  Main.short_augmenting_path

end
end CsokaLippner
