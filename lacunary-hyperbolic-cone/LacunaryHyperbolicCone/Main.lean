/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.LengthComparison
public import LacunaryHyperbolicCone.CentralCircle
public import LacunaryHyperbolicCone.TreeCirclePi
public import LacunaryHyperbolicCone.Realizations
public import LacunaryHyperbolicCone.ConeNontrivial
public import LacunaryHyperbolicCone.Hyperbolicity
public import LacunaryHyperbolicCone.ExplicitFamily

@[expose] public section

/-!
# The main theorem

Each argument of `Assembly.main_of_steps` is the proof of one step.
-/

namespace LacunaryHyperbolic

/-- The main statement for `ConeModels.ConeModel`. -/
theorem mainStatement : ConeModels.MainStatement :=
  Assembly.main_of_steps Hyperbolicity.localHyperbolicity Cone.fourPointLimit Cone.coneExists
    Cone.coneIsTree Cone.coneProduct Family.familyExists Cone.coneNontrivial
    (CentralCircle.kernelCircle Shortening.lengthComparison) TreeCirclePi.treeCirclePi1

/-- Theorem 5.12 of the paper, in the form of `LacunaryCone.Statement`. -/
theorem statement : LacunaryCone.Statement :=
  Realizations.statement_of mainStatement

/-- The consequence for Gromov's question, in the form of `LacunaryCone.GromovAnswer`. -/
theorem gromovAnswer : LacunaryCone.GromovAnswer := statement.gromovAnswer

end LacunaryHyperbolic
