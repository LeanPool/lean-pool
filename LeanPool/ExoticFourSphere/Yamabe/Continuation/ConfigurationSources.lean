/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Continuation.ProbeSource
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.FamilyDef
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.ConfigurationAction
import LeanPool.ExoticFourSphere.Yamabe.Continuation.SourceRegularity

/-!
# Resolvent probe sources on configuration space
-/

namespace ExoticFourSphere

public section

namespace Yamabe.Continuation.ResolventProbe.Source
open Manifolds Sobolev Monopole Gauge
open scoped Yamabe.NormedInstances
open scoped ContDiff

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
variable {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} {m : ℕ} [HighOrder m]
variable (σ : Source P) {q : Equation X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem configurationOperator_val (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P)
    (x : ConfigurationSpace B (m + 1)) :
    (σ.configurationOperator q B m x).val = σ.eval q B (configuration x) :=
  configurationOperator_val_aux σ hB hr hq x

omit [MeasurableSpace X] [BorelSpace X] in
theorem configurationOperator_apply (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P)
    (x : ConfigurationSpace B (m + 1)) (y : X) :
    σ.configurationOperator q B m x y = σ.eval q B (configuration x) y :=
  congrFun (σ.configurationOperator_val hB hr hq x) y

omit [MeasurableSpace X] [BorelSpace X] in
theorem mul_configurationOperator_apply (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P)
    {a : X → ℝ} (ha : Smooth ⊤ a) (x : ConfigurationSpace B (m + 1)) (y : X) :
    (σ.mul ha).configurationOperator q B m x y = a y • σ.configurationOperator q B m x y := by
  rw [configurationOperator_apply _ hB hr hq, configurationOperator_apply _ hB hr hq, mul_eval]

omit [MeasurableSpace X] [BorelSpace X] in
theorem configurationOperator_contDiff (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    {f : ℝ → Equation X} (hf : Equation.RegularFamily P f) :
    ContDiff ℝ ∞ (fun z : ℝ × ConfigurationSpace B (m + 1) => σ.configurationOperator (f z.1) B m
      z.2) :=
  configurationOperator_contDiff_aux σ hB hr hf

omit [MeasurableSpace X] [BorelSpace X] in
theorem configurationOperator_compact (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P)
    (x : ConfigurationSpace B (m + 1)) :
    IsCompactOperator (fderiv ℝ (σ.configurationOperator q B m) x) :=
  configurationOperator_compact_aux σ hB hr hq x

omit [MeasurableSpace X] [BorelSpace X] in
theorem configurationOperator_equivariant [Fact (B.Regular ⊤)] (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P)
    (g : SobolevGaugeGroup B (m + 2)) (x : ConfigurationSpace B (m + 1)) :
    σ.configurationOperator q B m ((configurationAction B (m + 1)).act g x) =
      (outputRepresentation B m).lin g (σ.configurationOperator q B m x) :=
  configurationOperator_equivariant_aux σ hr hq g x

omit [MeasurableSpace X] [BorelSpace X] in
/-- Sources vanish at configurations with trilinear spinor identically zero. -/
theorem configurationOperator_zero (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P)
    {x : ConfigurationSpace B (m + 1)} (hx : x ∉ trilinearLocus B (m + 1)) :
    σ.configurationOperator q B m x = 0 :=
  configurationOperator_zero_aux σ hB hr hq hx

end Yamabe.Continuation.ResolventProbe.Source

end

end ExoticFourSphere
