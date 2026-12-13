/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.SpectralPrice.Laws
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Convexity
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Copy.Cost
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Entropy
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.FlatLaw
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Triangle
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.StrictComparison

/-!
# Unconditional spectral-space inputs

The tensor rate estimates imply all the spectral comparison laws.
-/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

theorem spectralPrice : SpectralPrice where
  canon := priceCorrespondence
  world := priceHull
  placements := placementRules
  flat := flatLaw_of_jointConvexity labelCopyBound (jointConvexity priceHull) triangleWidthLaw
  copy := entropyCopyLaw labelCopyBound
  joint := jointConvexity priceHull
  triangle := triangleWidthLaw
  cloning := labelCopyBound
  widthScale := widthScale
  spectral := spectralComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis
