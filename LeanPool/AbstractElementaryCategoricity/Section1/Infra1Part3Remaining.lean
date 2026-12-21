/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.Results

/-!
# The qualitative categoricity tail

Theorem 1.3 is Theorem 14.5. Forgetting the pointed base at the end of Section 14 is the
qualitative tail.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- Apply the categoricity-tail theorem to an unboundedly categorical class. -/
theorem infra_1_3_remaining (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K :=
  theorem_14_5 K

end
end AEC
