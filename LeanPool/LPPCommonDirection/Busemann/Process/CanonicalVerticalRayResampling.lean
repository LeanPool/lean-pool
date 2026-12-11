/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.CoalescingCocycleRepresentation
import LeanPool.LPPCommonDirection.Busemann.Process.CanonicalRayResampling
import LeanPool.LPPCommonDirection.Busemann.Geometry.CrossedGeodesicCoalescenceAtRoots
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicOrder
import LeanPool.LPPCommonDirection.Busemann.Process.GeodesicFamilyVerticalResampling
import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPathMeasurability
import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPathCovariance
import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPathGeodesic
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicMeasurability
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentVerticalHalfPlaneCoupling
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.ErgodicPositiveEventReturns
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

/-! The original selected zero-root ray survives vertical half-plane resampling. -/

@[expose] public section
open MeasureTheory LPPDifferentiability Filter

namespace LPP.Busemann

/-- The original east-tie selected zero-root ray is unchanged almost surely
when the environment left of the vertical axis is independently resampled.
Public Strong Existence, line 999. -/
theorem ae_rightmostCocyclePath_eq_vertical_halfPlane_resample
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : Lattice → Lattice → Environment → ℝ)
    (hB : IsGeneralizedBusemann (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω)
      (fun ω : Environment => ω) B)
    (hCoal : HasCoalescingRightmostPaths (environmentLaw μ) B) :
    ∀ᵐ p : Environment × Environment ∂
      (((environmentLaw μ).prod (environmentLaw μ)).map
        (fun q : Environment × Environment =>
          (q.1, fun z : Lattice => if 0 ≤ z.1 then q.1 z else q.2 z))),
      rightmostCocyclePath (fun x y => B x y p.1) (0, 0) =
        rightmostCocyclePath (fun x y => B x y p.2) (0, 0) := by
  have hSystem := rightmostCocyclePath_is_shift_covariant_family μ B hB hCoal
  exact hSystem.ae_eq_vertical_halfPlane_resample

end LPP.Busemann
