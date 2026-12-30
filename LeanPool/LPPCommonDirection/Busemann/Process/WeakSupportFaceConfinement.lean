/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ApproachesFaceInterval
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteTiltCoordinate
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessEnvironment
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessShift
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RandomCocycle
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RecoveryAE
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFace
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import LeanPool.LPPCommonDirection.Busemann.Geometry.EndpointSequenceBounds
import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportFaceContactInterval
import LeanPool.LPPCommonDirection.Busemann.Process.RecoveringCocycleEdgeMeans
import LeanPool.LPPCommonDirection.Busemann.Process.WeakCalibratedConfinementApplications
import LeanPool.LPPCommonDirection.Martin2004.Probability.ShapeAboveMean
import LeanPool.LPPCommonDirection.Martin2004.Probability.WeakNegativeShape
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.PositiveMomentTail

/-!
# Confinement to an extreme support face

Under separate positive and negative moment assumptions, calibrated endpoints approach the
contact interval of an extreme supporting tilt. The interval has interior endpoints, as needed
for Theorem A.4(a) of arXiv:1908.09040v3.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability
open scoped NNReal

namespace LPP.Busemann

/-- The fixed extreme tilt has a support face with interior endpoints.
On one almost-sure event, every calibrated finite-path family of length
`n` approaches the interval of that face, from every lattice start.
The strict axis gaps for the contact-interval theorem follow from the
prescribed edge means and the nondegenerate weight law.
This is the fixed-tilt confinement step for Theorem A.4(a) of arXiv:1908.09040v3. -/
theorem ae_calibrated_endpoints_approach_support_face_of_weak_moments
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hneg : LPPStatements.HasNegativePartMomentAbove μ 1)
    (hpos : LPPStatements.HasPositivePartMomentAbove μ 2)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hB : isShiftCovariantCocycle P processShift B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (hRec : recoversWeightMapAE P processEnvironment B)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (η : InteriorDirection) (h : SupportTilt g)
    (hh : SupportsAt g η h.val)
    (hext : (∀ k : SupportTilt g, SupportsAt g η k.val → h.val.1 ≤ k.val.1) ∨
      (∀ k : SupportTilt g, SupportsAt g η k.val → k.val.1 ≤ h.val.1))
    (hMean : ∀ i : Fin 2,
      (∫ s, B 0 (finiteEdgeStep i) s ∂P) = -finiteTiltCoordinate h.val i) :
    ∃ left right : InteriorDirection,
      left ∈ supportFace g h ∧ right ∈ supportFace g h ∧
      (∀ ζ ∈ supportFace g h, (left.val.1 : ℝ) ≤ (ζ.val.1 : ℝ)) ∧
      (∀ ζ ∈ supportFace g h, (ζ.val.1 : ℝ) ≤ (right.val.1 : ℝ)) ∧
      ∀ᵐ s ∂P, ∀ x : Lattice, ∀ d : ℕ → ℕ × ℕ,
        (∀ n, (d n).1 + (d n).2 = n) →
        ∀ p : (n : ℕ) → LPPDifferentiability.Path x (d n),
          (∀ n, ∀ k : Fin ((d n).1 + (d n).2),
            B ((p n).vertex k.castSucc) ((p n).vertex k.succ) s =
              processEnvironment s ((p n).vertex k.castSucc)) →
          approachesFaceInterval d left right := by
  -- The moment assumptions give a square-root tail, finite mean, and the given shape's axis values.
  obtain ⟨q, hq, hqMoment⟩ := hpos
  have hTail : LPPStatements.HasSqrtUpperTail μ :=
    LPPDifferentiability.positive_integrated_sqrt_tail_lt_top_of_moment μ hq hqMoment
  have hFiniteMean := integrable_id_of_negative_moment_and_positive_tail μ hneg hTail
  have hAxes := shape_axes_eq_weight_mean μ hFiniteMean g hShape
  -- Strict edge means and the prescribed means give the two strict axis gaps.
  have hEdgeMean := recovering_cocycle_edge_mean_gt_weight_mean
    μ hμ P processShift processEnvironment measurable_fst hMarginal hShift B hB
    (fun x i => hInt x (x + finiteEdgeStep i)) hRec
  have hGapEast : g (1, 0) < -h.val.1 := by
    have hEast := hEdgeMean (0 : Fin 2)
    rw [hMean 0] at hEast
    rw [hAxes.1]
    exact hEast
  have hGapNorth : g (0, 1) < -h.val.2 := by
    have hNorth := hEdgeMean (1 : Fin 2)
    rw [hMean 1] at hNorth
    rw [hAxes.2]
    exact hNorth
  -- The gaps yield the actual support-face endpoints and their contact characterization.
  have hHom (c : ℝ≥0) (z : Quadrant) :
      g (c • z) = (c : ℝ) * g z := hShape.2.1 c z
  have hConc (x y : Quadrant) (a b : ℝ≥0) (hab : a + b = 1) :
      (a : ℝ) * g x + (b : ℝ) * g y ≤ g (a • x + b • y) :=
    hShape.2.2.1 x y a b hab
  obtain ⟨left, right, hLeft, hRight, hLeftMin, hRightMax, hContact⟩ :=
    exists_support_face_interval_with_contact_characterization
      g hShape.1 hConc hHom h hGapEast hGapNorth
  -- The given shape is continuous along the unit boundary segment used by confinement.
  have hQ : Continuous (fun t : ℝ =>
      ((Real.toNNReal t, Real.toNNReal (1 - t)) : Quadrant)) :=
    continuous_real_toNNReal.prodMk
      (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))
  have hContinuous : ContinuousOn (fun t : ℝ =>
      g (Real.toNNReal t, Real.toNNReal (1 - t))) (Set.Icc 0 1) :=
    (hShape.1.comp hQ).continuousOn
  -- Weak calibrated confinement gives endpoint bands on one event for every start and family.
  have hBands := ae_calibrated_endpoints_confined_of_extreme_support_lower
    μ hneg P hMarginal hShift B hB hInt hRec g hShape η h hh hext hMean
    left right hContinuous hContact
  -- Convert the contact bands to convergence toward the face interval.
  refine ⟨left, right, hLeft, hRight, hLeftMin, hRightMax, hBands.mono ?_⟩
  intro s hs x d hlen p hcal
  exact approachesFaceInterval_of_contact_bands d left right hlen (hs x d hlen p hcal)

end LPP.Busemann
