/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

import LeanPool.OddZetaValues.Arith.Diophantine.Fixed
public import LeanPool.OddZetaValues.Arith.Diophantine.Transfer
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Geometry.Transfer
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Geometry.Transference
import LeanPool.OddZetaValues.Compiler.Core.Pack
public import LeanPool.OddZetaValues.Compiler.Spec
import LeanPool.OddZetaValues.PadicLogarithms.Consequences.GrossKuzmin
import LeanPool.OddZetaValues.PadicLogarithms.Consequences.Leopoldt
public import LeanPool.OddZetaValues.PadicLogarithms.Consequences.Measure
import LeanPool.OddZetaValues.PadicLogarithms.Consequences.Reduction
import LeanPool.OddZetaValues.PadicLogarithms.Consequences.Relations
import LeanPool.OddZetaValues.PadicLogarithms.Consequences.Specialization
public import LeanPool.OddZetaValues.PadicLogarithms.LocalLaw
import LeanPool.OddZetaValues.PadicLogarithms.Proof
public import LeanPool.OddZetaValues.PadicLogarithms.Spec.GrossKuzmin
public import LeanPool.OddZetaValues.PadicLogarithms.Spec.Leopoldt
public import LeanPool.OddZetaValues.PadicLogarithms.Spec.Main
public import LeanPool.OddZetaValues.PadicLogarithms.Spec.Specialization
import LeanPool.OddZetaValues.PadicLogarithms.Torus.Proof
public import LeanPool.OddZetaValues.PadicLogarithms.Torus.Spec
public import LeanPool.OddZetaValues.Mobile.Spec
import LeanPool.OddZetaValues.Mobile.Transfer
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.DiskPanel
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.DiskRouting
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.DiskSpec
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.Final
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.GrammarSpec
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.GrammarStep
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.Host
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.HostSimulate
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.MesoSpec
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.PatchCrossing
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.PatchFinish
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.PatchSpec
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.PhaseA
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.PhaseBOutput
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorConstruction
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorGraded
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorMeso
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorNumeric
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorSpec
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorTree
public import LeanPool.OddZetaValues.Tensor.Dual.LaurentSpec
import LeanPool.OddZetaValues.Tensor.Dual.Multiplicity
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Robust.BlockSpec
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Robust.Final
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Robust.Spec
import LeanPool.OddZetaValues.Tensor.Sensor.Core
public import LeanPool.OddZetaValues.Tensor.Sensor.Game
public import LeanPool.OddZetaValues.Tensor.Sensor.Principle
import LeanPool.OddZetaValues.Tensor.Sensor.Transfer
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Tropical.Crossing
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.WireGeometry.Crossing
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.WireGeometry.Defs
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.WireGeometry.Kirsz
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.WireGeometry.LogPrice
public import LeanPool.OddZetaValues.MixedTate.Kalman
import LeanPool.OddZetaValues.MixedTate.Kalman.Game
public import LeanPool.OddZetaValues.MixedTate.Kalman.Reach
import LeanPool.OddZetaValues.MixedTate.LoopD.Scales
public import LeanPool.OddZetaValues.MixedTate.LoopD.World
public import LeanPool.OddZetaValues.MixedTate.LoopD.WorldProof

/-! # Algebraic independence and regulators of p-adic logarithms -/

public section

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assemblyStep

theorem OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled)

theorem OAI.NumberTheory.Transcendence.Compiler.Principle.assembled :
    OAI.NumberTheory.Transcendence.Compiler.Principle :=
  @OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled)

theorem OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled :
    OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple :=
  @OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Compiler.Principle.assembled)

theorem OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled :
    OAI.NumberTheory.Transcendence.LoopD.WorldScales :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldScales.assemblyStep

theorem OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled :
    OAI.NumberTheory.Transcendence.LoopD.WorldLaw :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw :=
  @OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw :=
  @OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled)
    (@OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Independence :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Relations.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Relations :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Relations.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Leopoldt.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Leopoldt :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Leopoldt.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled :
    OAI.NumberTheory.Transcendence.Arith.FiniteTransfer :=
  @OAI.NumberTheory.Transcendence.Arith.Dioph.assemblyStepFixed

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.MeasureBound.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.MeasureBound :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.MeasureBound.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assembled)
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.FourExponentials.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.FourExponentials :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.FourExponentials.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)
