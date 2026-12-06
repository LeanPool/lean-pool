/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.Phi43.Stochastic.ConstantsComparisonLimits

/-!
# Comparison of the renormalisation constants

The constants in Armstrong's Definition 2.5 use the massive heat kernel. For each polynomial
moment cutoff `N`, the comparison constants use the spatial periodisation of the full
causal dyadic shell sum `hairerKernel N` and the torus analogues of Hairer's formulas
(10.33) and (10.41). The cancelled moments have parabolic degree less than `N`.
The differences between the corresponding constants converge as `ε ↓ 0` to limits that
are independent of the mollifier. The same holds for the difference of the two counterterms.

This is a torus version of Armstrong's Section 7 (V1).
-/

public section

namespace RegularityStructures.Phi43

open scoped Topology

/-- For each polynomial moment cutoff, the differences between the massive-kernel constants
and the constants of the spatially periodised full causal dyadic shell sum converge to
mollifier-independent limits. The difference of the associated counterterms converges to such
a limit as well. -/
theorem Statements.constantsComparison :
    ∀ N : ℕ, ∃ L₁ L₂ κ : ℝ, ∀ (ρ : RegularityStructures.ParabolicSpace → ℝ),
      RegularityStructures.Phi43.IsMollifier ρ →
      Filter.Tendsto (fun ε : ℝ => RegularityStructures.Phi43.wickConstant ρ ε -
          RegularityStructures.Phi43.hairerWickConstant N ρ ε) (𝓝[>] 0) (𝓝 L₁) ∧
      Filter.Tendsto (fun ε : ℝ => RegularityStructures.Phi43.sunsetConstant ρ ε -
          RegularityStructures.Phi43.hairerSunsetConstant N ρ ε) (𝓝[>] 0) (𝓝 L₂) ∧
      Filter.Tendsto
        (fun ε : ℝ => 3 * RegularityStructures.Phi43.wickConstant ρ ε -
            9 * RegularityStructures.Phi43.sunsetConstant ρ ε -
          (3 * RegularityStructures.Phi43.hairerWickConstant N ρ ε -
            9 * RegularityStructures.Phi43.hairerSunsetConstant N ρ ε))
        (𝓝[>] 0) (𝓝 κ) :=
  by exact RegularityStructures.Phi43.constantsComparison_limits

end RegularityStructures.Phi43

end
