/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.FormsCholesky
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ProductGeometry.SurfaceCylinder
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.CoframeWedge

/-!
Pointwise momentum-angle coframes for the toric corners.
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

open Manifolds ProductGeometry

/-- Abbreviation for `(ℝ × ℝ) × (ℝ × ℝ)`. -/
abbrev CornerTangent := (ℝ × ℝ) × (ℝ × ℝ)

/-- Momentum defined by `![x.1.1, x.2.1]`. -/
def momentum (x : Cyl × Cyl) : Vec := ![x.1.1, x.2.1]
/-- Momentum component defined by `![v.1.1, v.2.1]`. -/
def momentumComponent (v : CornerTangent) : Vec := ![v.1.1, v.2.1]
/-- Angular component defined by `![v.1.2, v.2.2]`. -/
def angularComponent (v : CornerTangent) : Vec := ![v.1.2, v.2.2]

/-- The value of `Alternating.pull (ContinuousLinearMap.fst ℝ _ _) Cyl.dp`. -/
def dp₀ : Alternating CornerTangent ℝ 1 := Alternating.pull (ContinuousLinearMap.fst ℝ _ _) Cyl.dp
/-- The value of `Alternating.pull (ContinuousLinearMap.snd ℝ _ _) Cyl.dp`. -/
def dp₁ : Alternating CornerTangent ℝ 1 := Alternating.pull (ContinuousLinearMap.snd ℝ _ _) Cyl.dp
/-- The value of `Alternating.pull (ContinuousLinearMap.fst ℝ _ _) Cyl.dt`. -/
def dt₀ : Alternating CornerTangent ℝ 1 := Alternating.pull (ContinuousLinearMap.fst ℝ _ _) Cyl.dt
/-- The value of `Alternating.pull (ContinuousLinearMap.snd ℝ _ _) Cyl.dt`. -/
def dt₁ : Alternating CornerTangent ℝ 1 := Alternating.pull (ContinuousLinearMap.snd ℝ _ _) Cyl.dt

/-- The first complex coframe form determined by the scale and shear coefficients. -/
def MetricCoefficients.firstForm (d : MetricCoefficients) : Alternating CornerTangent ℂ 1 :=
  complexPair (d.firstScale • dp₀) (d.firstScale⁻¹ • (dt₀ - d.shearCoefficient • dt₁))

/-- The second complex coframe built from the scale and shear coefficients. -/
def MetricCoefficients.secondForm (d : MetricCoefficients) : Alternating CornerTangent ℂ 1 :=
  complexPair (d.secondScale • (dp₁ + d.shearCoefficient • dp₀)) (d.secondScale⁻¹ • dt₁)

/-- Alpha defined by `p 0 • dt₀ + p 1 • dt₁`. -/
def alpha (p : Vec) : Alternating CornerTangent ℝ 1 := p 0 • dt₀ + p 1 • dt₁

theorem continuous_momentum : Continuous momentum := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst.fst
  · exact continuous_snd.fst

end Yamabe.Surgery.ToricCorner

end

end

end ExoticFourSphere
