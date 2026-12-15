/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.CoalescingCocycleRepresentation
public import LeanPool.LPPCommonDirection.Busemann.Process.ShiftCovariantCoalescingGeodesicSystem
public import LeanPool.LPPCommonDirection.Busemann.Geometry.HalfPlaneGeodesicOrder
public import LeanPool.LPPCommonDirection.Busemann.Geometry.HalfPlaneGeodesicLocality
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CrossedGeodesicCoalescence
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentHalfPlaneCouplingErgodic
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentHalfPlaneCouplingSymmetry
import LeanPool.LPPCommonDirection.Busemann.Process.GeodesicFamilyHorizontalResampling
import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPathMeasurability
import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPathCovariance
import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPathGeodesic
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicMeasurability
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.ErgodicPositiveEventReturns
import Mathlib.MeasureTheory.Measure.Prod
import Lean.Elab.Tactic.Omega

/-! The original selected zero-root ray survives resampling below the axis. -/

@[expose] public section
open MeasureTheory LPPDifferentiability Filter
namespace LPP.Busemann

/-- The measurable rightmost rays of a recovering cocycle form a shift-covariant coalescing
family whenever coalescence holds for every pair of roots. -/
theorem rightmostCocyclePath_is_shift_covariant_family
    (μ : Measure ℝ)
    (B : Lattice → Lattice → Environment → ℝ)
    (hB : IsGeneralizedBusemann (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) (fun ω : Environment => ω) B)
    (hCoal : HasCoalescingRightmostPaths (environmentLaw μ) B) :
    IsShiftCovariantCoalescingGeodesicSystem μ
      (fun u ω => rightmostCocyclePath (fun x y => B x y ω) u) := by
  have hBMeas (x y : Lattice) : Measurable (B x y) := by
    have hSection : Measurable (fun ω : Environment => ((x, y), ω)) :=
      measurable_const.prodMk measurable_id
    exact hB.1.1.comp hSection
  have hCovAE : ∀ᵐ ω ∂environmentLaw μ, ∀ z x y : Lattice,
      B (x + z) (y + z) ω = B x y (environmentTranslationEquiv z ω) :=
    ae_all_iff.mpr fun z => ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => hB.1.2.1 x y z
  refine ⟨fun u => measurable_pi_iff.mpr (measurable_rightmostCocyclePath B hBMeas u), ?_, ?_, ?_⟩
  · intro u
    filter_upwards [hB.1.2.2, hB.2.1] with ω hadd hrec
    exact isLocallyRightmostGeodesic_rightmostCocyclePath ω _ hadd hrec u
  · intro u
    filter_upwards [hCovAE] with ω hcov
    funext n
    simpa only [zero_add] using
      (rightmostCocyclePath_translate (fun x y => B x y ω)
        (fun x y => B x y (environmentTranslationEquiv u ω)) u
        (fun x y => (hcov u x y).symm) 0 n).symm
  · intro u v
    filter_upwards [hCoal] with ω h
    exact h u v

/-- The canonical selected zero-root ray is unchanged almost surely when the
environment below the horizontal axis is independently resampled. Public
Strong Existence, lines 985–998. -/
theorem ae_rightmostCocyclePath_eq_horizontal_halfPlane_resample
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : Lattice → Lattice → Environment → ℝ)
    (hB : IsGeneralizedBusemann (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω)
      (fun ω : Environment => ω) B)
    (hCoal : HasCoalescingRightmostPaths (environmentLaw μ) B) :
    ∀ᵐ p : Environment × Environment ∂
      (((environmentLaw μ).prod (environmentLaw μ)).map
        (fun q : Environment × Environment =>
          (q.1, fun z : Lattice => if 0 ≤ z.2 then q.1 z else q.2 z))),
      rightmostCocyclePath (fun x y => B x y p.1) (0, 0) =
        rightmostCocyclePath (fun x y => B x y p.2) (0, 0) := by
  have hSystem := rightmostCocyclePath_is_shift_covariant_family μ B hB hCoal
  exact hSystem.ae_eq_horizontal_halfPlane_resample

end LPP.Busemann
