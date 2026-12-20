/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Adam.Graph

@[expose] public section

namespace AdamConjecture.Example

set_option maxHeartbeats 3000000

theorem count_five : count 5 0 = 114276366 := by decide +kernel
theorem count_six : count 6 0 = 196142952 := by decide +kernel
theorem count_zero : count 0 1 = 333784566 := by decide +kernel

end AdamConjecture.Example
