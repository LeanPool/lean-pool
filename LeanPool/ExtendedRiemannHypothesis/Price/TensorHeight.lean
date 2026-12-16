/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorHeight.Obstruction
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Geometry.Transference
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorPrice.Square
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorHeight.Existence
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.Cube.Amplification
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.DiskPanel
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.DiskRouting
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.Final
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.GrammarStep
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.HostSimulate
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.PatchFinish
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.PhaseA
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.PhaseBOutput
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorConstruction
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorMeso
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorNumeric
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorTree
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Robust.Final
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Tropical.Crossing
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.WireGeometry.Crossing
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.WireGeometry.Kirsz

/-!
# A tensor profile with a height obstruction

Combine the diagonal estimates with the geometric price bounds and
transference. Cube amplification then provides the height obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

private theorem noCrossing : NoCrossing := by
  have compression := PatchImpliesCompression.assemblyStep
  have meso := HasMeso.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

/-- A tight conic profile with a height obstruction on each number field containing `i`. -/
public theorem heightObstruction : TensorHeight.HeightObstruction := by
  have block := Tropical.assemblyStepBlock MetricResults.assemblyStep noCrossing
  have laws := @TensorPrice.of_estimates
    (RobustPrice.assemblyStep block) PriceGeometry.assemblyStep
  exact TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates laws)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
