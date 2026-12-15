/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.Bound
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMain
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityMain
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldProof
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddProof
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.MeanWidth
public import LeanPool.ExtendedRiemannHypothesis.SpectralPrice.Existence

/-!
# The mirror bound

Unconditional synthesis.
-/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice

theorem mirrorBound : MirrorBound := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.spectralPrice
  let correspondence := OAI.NumberTheory.ExtendedRiemannHypothesis.spectralPrice.canon
  have widthLaw := widLaw_of_rates correspondence SpectralPrice.placements SpectralPrice.cloning
    SpectralPrice.triangle SpectralPrice.flat
  let hull := OAI.NumberTheory.ExtendedRiemannHypothesis.spectralPrice.world
  have twist : Twist.Statement := Twist.statement correspondence SpectralPrice.copy
    (Capacity.controlledVectors widthLaw hull add_point)
  intro q hq J T K₀ K₁ S h
  exact mirrorBound_of unfold_pages twist widthLaw hull J h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
