/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Patch
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.CopyLaw
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Space
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Placement
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Comparison
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Normalization

/-!
# Spectral-space inputs

The class `SpectralPrice` collects the spectral comparison and geometry laws.

Tensor rates use binary logarithms. Plane prices use natural logarithms.
We set the rate of the zero tensor to zero, so comparisons of logarithmic
values concern nonzero tensors unless specified otherwise.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

/-- Shared parameters. The class fields can be used as instances via
`open scoped SpectralPrice` when given an instance of `SpectralPrice`. -/
class SpectralPrice : Prop where
  canon : PriceCorrespondence
  world : PriceHull
  placements : Placements
  flat : FlatLaw
  copy : CopyLaw
  joint : JointConvexity
  triangle : TriangleWidthLaw
  cloning : LabelCopyBound
  widthScale : WidthScale
  spectral : Spectral

namespace SpectralPrice

attribute [scoped instance] canon world placements cloning widthScale spectral

end SpectralPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
