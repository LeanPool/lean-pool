/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.UniformThreshold
public import LeanPool.AbstractElementaryCategoricity.Section1.CategoricalTail
public import LeanPool.AbstractElementaryCategoricity.Section1.UnboundedCategoricity
public import LeanPool.AbstractElementaryCategoricity.Section1.Infra1Part2Remaining
public import LeanPool.AbstractElementaryCategoricity.Section1.Infra1Part3Remaining

/-!
# Eventual categoricity for abstract elementary classes

The uniform threshold and qualitative tail results of the source paper.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- **Theorem 1.2** (Uniform eventual categoricity). For every infinite cardinal `lam` there is
a cardinal `μ(lam) ≥ lam` such that, for every AEC `K` with `LS(K) ≤ lam`, categoricity at
one cardinal `≥ μ(lam)` implies categoricity at every cardinal `≥ μ(lam)`. -/
theorem theorem_1_2 : ∃ μ : Cardinal.{u} → Cardinal.{u}, IsUniformThreshold μ :=
  infra_1_2_remaining

/-- **Theorem 1.3** (The qualitative form). An AEC categorical in unboundedly many cardinals
is categorical on a tail of the cardinals. -/
theorem theorem_1_3 (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K :=
  infra_1_3_remaining K

end
end AEC
