module

public import Rounding
public import CliqueBound

/-! # Análogo entero del teorema de Carathéodory -/

public section

namespace CFS

/-- Cook, Fonlupt y Schrijver, teorema 1.
El soporte cuenta índices distintos, sin multiplicidad. -/
theorem cook_fonlupt_schrijver {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℤ)
    (hh : IsHilbertBasis a) (hp : ConePointed a) (hn : 0 < coneDim a)
    (w : ι → ℤ) (hw : InRealCone a (realVec w)) :
    ∃ y : κ → ℕ, (∑ i, y i • a i = w) ∧
      (Finset.univ.filter (fun i => y i ≠ 0)).card ≤ 2 * coneDim a - 1 := by
  obtain ⟨y, hy, hc, hmax⟩ := basic_optimum hp hw
  obtain ⟨z, hz, hsmall⟩ := round_optimum hh hn hy hc hmax
  refine ⟨fun i => z i + whole y i, hz, (combined_support y z).trans ?_⟩
  omega

/-- Comprobación contra el enunciado fijado en Challenge. -/
theorem solved : TheoremOne := @cook_fonlupt_schrijver

end CFS

#print axioms CFS.cook_fonlupt_schrijver
#print axioms CFS.solved
#print axioms CFS.Graph.cook_fonlupt_schrijver_four
#print axioms CFS.Graph.solved_four
