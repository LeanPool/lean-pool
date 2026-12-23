/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Product.Local

/-!
# Uniqueness of Sobolev product elements
-/

public section

namespace PLaplace

section

open MeasureTheory
open Filter Topology Set
variable {n : ℕ}

/-- Uniqueness: two graph elements that are both the product `η w` are equal. -/
theorem eq_of_isMulOf {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {η : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} {w z z' : SobolevSpace Ω r}
    (hz : IsMulOf η H w z) (hz' : IsMulOf η H w z') : z = z' := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext (Lp.ext (hz.1.trans hz'.1.symm)) (Lp.ext ?_)
  filter_upwards [hz.2, hz'.2] with x h1 h2
  apply WithLp.ofLp_injective
  exact h1.trans h2.symm

end

end PLaplace

end
