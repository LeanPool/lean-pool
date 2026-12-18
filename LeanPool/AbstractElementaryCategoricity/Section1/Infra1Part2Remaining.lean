/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.Infra1Part3Remaining
public import LeanPool.AbstractElementaryCategoricity.Section2.Results

/-!
# Uniform threshold from qualitative categoricity

Theorem 1.2 is the right-to-left direction of Proposition 2.3: the uniform threshold is built
from the qualitative statement that unbounded categoricity yields a categorical tail.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- Convert eventual tail categoricity for every class to a uniform threshold. -/
theorem infra_1_2_remaining : ∃ μ : Cardinal.{u} → Cardinal.{u}, IsUniformThreshold μ :=
  proposition_2_3.mpr fun K => infra_1_3_remaining K

end
end AEC
