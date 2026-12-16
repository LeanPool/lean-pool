/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Selection
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The two offers and the endpoint expense in the adapted chart (pl:1122–1150). -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The adapted strip data at a fixed sequence index. -/
structure UpperZeroFrame where
  /-- Integer parameter of the shear defining this chart. -/
  chart : ℤ
  /-- Longitudinal length of the strip in lattice layers. -/
  length : ℕ
  /-- Slope of the strip centerline. -/
  slope : ℝ
  /-- Symmetric secant of the time constant at the angular scale of the strip. -/
  secant : ℝ
  /-- Passage-time fluctuation scale for this strip. -/
  Q : ℝ
  /-- Transverse width in the original coordinates. -/
  width : ℝ

/-- Transverse displacement of the centerline over the longitudinal frame length. -/
noncomputable def UpperZeroFrame.offset (b : UpperZeroFrame) : ℝ :=
  b.slope * b.length / (1 + (b.chart : ℝ) * b.slope)

/-- Transverse grid width after the chart change. -/
noncomputable def UpperZeroFrame.gridWidth (b : UpperZeroFrame) : ℝ :=
  b.width / (1 + (b.chart : ℝ) * b.slope)

/-- Rescale the height of an initial grid endpoint. -/
noncomputable def UpperZeroFrame.startHeight (b : UpperZeroFrame) (i : ℤ) : ℝ :=
  i / b.gridWidth

/-- Rescale the terminal grid height relative to the displacement of the centerline. -/
noncomputable def UpperZeroFrame.endHeight (b : UpperZeroFrame) (j : ℤ) : ℝ :=
  ((j : ℝ) - b.offset) / b.gridWidth

/-- Upper strip kernel from initial grid height `i` to terminal grid height `j`. -/
noncomputable def UpperZeroFrame.kernel (b : UpperZeroFrame) (μ : PtNorm 1)
    (ω : Config 1) (i j : ℤ) : EReal :=
  upperStripKernel μ b.chart b.slope b.secant b.Q 0 b.length ω i j

/-- Strip kernel with both endpoint penalties included. -/
noncomputable def UpperZeroFrame.penaltyPair (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : EReal :=
  b.kernel μ ω i j + ((φ 0 (b.startHeight i - z 0) + φ 1 (b.endHeight j - z 1) : ℝ) : EReal)

/-- Infimum of the penalized kernel over all pairs of endpoint heights. -/
noncomputable def UpperZeroFrame.penalized (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ⨅ i : ℤ, ⨅ j : ℤ, b.penaltyPair μ φ ω z i j

/-- Penalty for the selected initial offer and the common terminal penalty. -/
noncomputable def UpperZeroFrame.offerPenalty (b : UpperZeroFrame)
    (φ : Fin 2 → ℝ → ℝ) (ξ r : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (a : ScOfferIndex) : ℝ :=
  let X := b.startHeight a.2.1 - z 0
  let Y := b.endHeight a.2.2 - z 1
  (if a.1 then φ 0 (X + ξ) else φ 0 (X - ξ) + 2 * ξ * r) + φ 1 Y

/-- Strip kernel with the chosen offer's penalties. -/
noncomputable def UpperZeroFrame.twoOffer (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (ξ r : ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) (first : Bool) (i j : ℤ) : EReal :=
  b.kernel μ ω i j + (b.offerPenalty φ ξ r z (first, i, j) : EReal)

/-- Infimum over the two initial offers and all endpoint grid heights. -/
noncomputable def UpperZeroFrame.twoMin (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (ξ r : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ⨅ a : Bool, ⨅ i : ℤ, ⨅ j : ℤ, b.twoOffer μ φ ξ r ω z a i j

/-- Real-valued offer cost in the configuration paired with its shift parameter. -/
noncomputable def UpperZeroFrame.twoOfferReal (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (v : Config 1 × ℝ) (a : ScOfferIndex) : ℝ :=
  (b.kernel μ v.1 a.2.1 a.2.2).toReal + b.offerPenalty φ ξ v.2 z a

/-- Derivative contribution of the endpoint penalties for the first offer. -/
noncomputable def UpperZeroFrame.shiftGradient (b : UpperZeroFrame)
    (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (a : ScOfferIndex) : ℝ :=
  if a.1 then deriv (φ 0) (b.startHeight a.2.1 - z 0 + ξ) +
    deriv (φ 1) (b.endHeight a.2.2 - z 1) else 0

/-- Value of the centering linear form on the vertical chart direction. -/
noncomputable def UpperZeroFrame.vertical (b : UpperZeroFrame) (μ : PtNorm 1) : ℝ :=
  upperForm μ b.slope b.secant (point (corVtx b.chart 0 1))

/-- Initial endpoint reward used in the shifted strip kernel. -/
noncomputable def UpperZeroFrame.shiftStart (b : UpperZeroFrame) (μ : PtNorm 1)
    (g : ℝ → ℝ) (s : ℝ) (i : ℤ) : ℝ :=
  b.vertical μ * i + b.Q * g (b.startHeight i - s)

/-- Terminal endpoint reward used in the shifted strip kernel. -/
noncomputable def UpperZeroFrame.shiftEnd (b : UpperZeroFrame) (μ : PtNorm 1)
    (g : ℝ → ℝ) (s : ℝ) (j : ℤ) : ℝ :=
  -(b.vertical μ) * j + b.Q * g (b.endHeight j - s)

/-- Longitudinal linear correction from the chosen secant slope. -/
noncomputable def UpperZeroFrame.shiftOffset (b : UpperZeroFrame) (μ : PtNorm 1) : ℝ :=
  (slopeCost μ b.slope - b.slope * b.secant) * b.length

end FPPCurvature
