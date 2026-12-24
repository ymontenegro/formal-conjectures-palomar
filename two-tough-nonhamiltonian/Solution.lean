/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoTough.Main

/-!
# Not every 2-tough graph is Hamiltonian

The proofs are in the modules `TwoTough.Paths`, `TwoTough.Components` and `TwoTough.Main`.
-/

public section

namespace Toughness

/-- **Theorem 3 for `H = L`.** If `m ≥ 2ℓ + 3`, then `G(L, u, v, ℓ, m)` has no Hamilton path. -/
theorem bbv_nontraceable {l m : ℕ} (h : 2 * l + 3 ≤ m) :
    ¬ ∃ (a b : Vert l m) (p : (bbv l m).Walk a b), p.IsHamiltonian :=
  Impl.bbv_nontraceable h

/-- **Remark 1 for `H = L`.** If `ℓ ≥ 1` and `m ≥ 2ℓ + 1`, then `G(L, u, v, ℓ, m)` has no Hamilton
cycle. -/
theorem bbv_nonhamiltonian {l m : ℕ} (hl : 1 ≤ l) (h : 2 * l + 1 ≤ m) :
    ¬ (bbv l m).IsHamiltonian :=
  Impl.bbv_nonhamiltonian hl h

/-- **Theorem 4.** For `ℓ ≥ 2` and `m ≥ 1`, the toughness of `G(L, u, v, ℓ, m)` is
`(ℓ + 4m) / (2m + 1)`: this is the largest `t` for which the graph is `t`-tough. -/
theorem bbv_tough_iff {l m : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) (t : ℝ) :
    IsTough (bbv l m) t ↔ t ≤ (l + 4 * m) / (2 * m + 1) :=
  Impl.bbv_tough_iff hl hm t

/-- **Remark 1.** `G(L, u, v, 2, 5)` has 42 vertices, is 2-tough and is not Hamiltonian. This
refutes the conjecture that every 2-tough graph is Hamiltonian. -/
theorem bbv_two_five : Fintype.card (Vert 2 5) = 42 ∧ IsTough (bbv 2 5) 2 ∧
    ¬ (bbv 2 5).IsHamiltonian :=
  Impl.bbv_two_five

/-- **Corollary 5.** For every `ε > 0` there is a `(9/4 - ε)`-tough graph without a Hamilton
path. -/
theorem exists_tough_nontraceable (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      3 ≤ Fintype.card V ∧ IsTough G (9 / 4 - ε) ∧
        ¬ ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian :=
  Impl.exists_tough_nontraceable ε hε

end Toughness
