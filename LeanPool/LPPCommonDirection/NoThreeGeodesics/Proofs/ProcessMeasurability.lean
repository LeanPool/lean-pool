/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BranchField

/-!
# Measurable evaluation of Busemann branches

Each process branch is jointly measurable in its direction, environment, and pair of lattice
sites. Composition with measurable inputs gives the branch evaluations required in Theorem 3.5
of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPP.Busemann

namespace LPP.NoThreeGeodesics

/--
The selected process branch is jointly measurable in direction, environment, and both lattice
sites (Theorem 3.5).
-/
theorem measurable_branchField
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (plus : Bool) :
    Measurable
      (fun p : Direction × WeightEnvironment × Lattice × Lattice =>
        let (ξ, ω, x, y) := p
        branchField P ξ plus ω x y) := by
  cases plus with
  | false =>
      simpa [branchField, busemannMinus] using P.measurable_minus
  | true =>
      simpa [branchField, busemannPlus] using P.measurable_plus

/-- A measurable tuple of process inputs gives a measurable branch evaluation (Theorem 3.5). -/
theorem measurable_branchField_comp
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (plus : Bool)
    {Ω : Type*} [MeasurableSpace Ω]
    (inputs : Ω → Direction × WeightEnvironment × Lattice × Lattice)
    (hinputs : Measurable inputs) :
    Measurable (fun ω : Ω =>
      let (ξ, environment, x, y) := inputs ω
      branchField P ξ plus environment x y) := by
  exact (measurable_branchField P plus).comp hinputs

/--
For a fixed direction and pair of sites, branch evaluation is measurable in the environment
(Theorem 3.5).
-/
theorem measurable_branchField_fixed
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction)
    (plus : Bool) (x y : Lattice) :
    Measurable (fun ω : WeightEnvironment => branchField P ξ plus ω x y) := by
  have hInputs : Measurable
      (fun ω : WeightEnvironment =>
        ((ξ, ω, x, y) : Direction × WeightEnvironment × Lattice × Lattice)) := by
    fun_prop
  exact (measurable_branchField P plus).comp hInputs

end LPP.NoThreeGeodesics
