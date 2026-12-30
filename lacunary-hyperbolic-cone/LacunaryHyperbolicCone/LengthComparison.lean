/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.Shortening
public import LacunaryHyperbolicCone.Assembly

@[expose] public section

/-! # The step `LengthComparison` -/

namespace LacunaryHyperbolic

/-- Lemma 5.10 for a classical C'(1/24) family, as a step of the proof. -/
theorem Shortening.lengthComparison : Assembly.LengthComparison := Shortening.length_le_of_periodic

end LacunaryHyperbolic
