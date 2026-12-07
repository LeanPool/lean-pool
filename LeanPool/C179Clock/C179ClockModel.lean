/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The native quotient-area and anonymous clock model of C179 Theorem 1. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Polynomial Matrix Metric
open scoped UpperHalfPlane MatrixGroups NNReal

namespace C179Clock

/-- The quotient of the upper half-plane by the actual deck action. -/
abbrev Surface (G : Subgroup PGL(2, ℝ)) := Quotient (MulAction.orbitRel G ℍ)

/-- The Borel measurable space on the orbit quotient. -/
abbrev surfaceBorel (G : Subgroup PGL(2, ℝ)) : MeasurableSpace (Surface G) :=
  borel (Surface G)

/-- The upper half-plane measurable structure induced by the complex plane. -/
abbrev upperBorel : MeasurableSpace ℍ := .comap UpperHalfPlane.coe inferInstance

attribute [local instance] upperBorel surfaceBorel

/-- Hyperbolic area on the upper half-plane. -/
def portArea : Measure ℍ :=
  (volume.comap UpperHalfPlane.coe).withDensity fun z =>
    ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)

/-- Quotient pushforward of hyperbolic area restricted to a lift region. -/
def portLaw (G : Subgroup PGL(2, ℝ)) (A : Set ℍ) : Measure (Surface G) :=
  (portArea.restrict A).map (@Quotient.mk' ℍ (MulAction.orbitRel G ℍ))

/-- Upper bound on the quotient distance, written in arbitrary lifts. -/
def diameterLe (G : Subgroup PGL(2, ℝ)) (D : ℝ) : Prop :=
  ∀ u v : ℍ, infDist u (MulAction.orbit G v) ≤ D

/-- Every deck transformation preserves orientation. -/
def orientationPreserving (G : Subgroup PGL(2, ℝ)) : Prop :=
  ∀ g : G, ProjGenLinGroup.signDet g.val = 1

/-- Anonymous displacement catalogue from the two lifted ports. -/
def arrivals (G : Subgroup PGL(2, ℝ)) (u v : ℍ) : Set ℝ :=
  range (fun g : G => dist u (g • v))

end C179Clock
