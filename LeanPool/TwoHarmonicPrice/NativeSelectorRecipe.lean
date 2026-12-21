/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorPhysicalMarginal

/-! # Native Selector Recipe -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Indexes the two horizontal coordinates and the single selector coordinate. -/
abbrev Axis :=
  Fin 2 ⊕ Unit
/-- A real matrix indexed by the three coordinates of the product state. -/
abbrev A3 :=
  Matrix Axis Axis ℝ

/-- The cell data, patch scale, mixture parameter, and selector diffusivity of a smooth
elliptic construction. -/
structure Recipe (ι : Type) [Fintype ι] [Nonempty ι] where
  /-- The family of cell densities and parameterized mixture weights. -/
  D : Cells ι Horizontal
  /-- The constant horizontal drift vector in each cell. -/
  J : ι → CellVector
  /-- The two horizontal Brownian noise vectors in each cell. -/
  σ : ι → Fin 2 → CellVector
  smooth : ∀ i, ContDiff ℝ ∞ (fun y => D.d i (quotient y))
  ell : ∀ i, (blockA σ i).PosDef
  /-- The natural-number parameter controlling the width of the patch transitions. -/
  k : ℕ
  /-- The planar parameter that selects the mixture weights. -/
  p : Plane
  /-- The positive diffusivity of the selector coordinate. -/
  γ : ℝ
  hγ : 0 < γ

/-- Chooses a covering-space representative for each physical position. -/
def reprPt (q : Pt) : CoverPt :=
  (liftPoint q.1, ((AddCircle.measurableEquivIco 1 0) q.2).1)
theorem repr_meas : Measurable reprPt :=
  (measurable_liftPoint.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco _ _).measurable.comp measurable_snd))

@[simp]
theorem project_repr (q : Pt) : projectPt (reprPt q) = q :=
  Prod.ext (quotient_lift q.1) ((AddCircle.measurableEquivIco _ 0).symm_apply_apply q.2)

namespace Recipe
variable (R : Recipe ι)

/-- The blend built from the cell family at the chosen patch scale. -/
abbrev B :=
  R.D.blend R.k
/-- The periodic density, current, and mobility data assembled on the covering space. -/
abbrev S :=
  R.D.coefficients R.J R.σ quotient R.smooth R.ell R.k R.p R.hγ
/-- The stationary physical probability law of the selector sample. -/
abbrev ν :=
  Cells.law R.D R.k R.p R.γ
/-- The stationary density on the product torus for the chosen recipe. -/
abbrev π :=
  Cells.rho R.D R.k R.p

/-- The cell’s mixture weight times its normalized selector patch rate. -/
def rate (s : SelectorCircle) (i : ι) : ℝ :=
  (R.D.w R.p i : ℝ) * R.B.a i s
/-- The block mobility before division by the density, with selector block γ. -/
def A (s : SelectorCircle) : A3 :=
  selectorBlock (mixedMatrix (R.rate s) (blockA R.σ)) R.γ
/-- The weighted horizontal drift sum extended by zero in the selector coordinate. -/
def b (s : SelectorCircle) : Axis → ℝ :=
  selectorFlux (mixedFlux (R.rate s) R.J)
/-- The physical mobility obtained by dividing the block matrix by the local density. -/
def M (q : Pt) : A3 :=
  (R.π q)⁻¹ • R.A q.2
/-- The physical current velocity obtained by dividing the drift sum by the local density. -/
def v (q : Pt) : Axis → ℝ :=
  (R.π q)⁻¹ • R.b q.2

theorem lift_rho (x : CoverPt) : R.S.density x = R.π (projectPt x) := by
  unfold SelectorData.density
  simp_rw [show ∀ i s, R.S.c i s = R.rate s i from
      R.D.coefficient_rate R.J R.σ quotient R.smooth R.ell R.k R.p R.hγ]
  rfl
theorem lift_M (x : CoverPt) : R.S.mobility x = R.M (projectPt x) := by
  unfold SelectorData.mobility
  rw [R.lift_rho]
  simp_rw [show ∀ i s, R.S.c i s = R.rate s i from
      R.D.coefficient_rate R.J R.σ quotient R.smooth R.ell R.k R.p R.hγ]
  rfl
theorem lift_v (x : CoverPt) : R.S.current x = R.v (projectPt x) := by
  unfold SelectorData.current
  rw [R.lift_rho]
  simp_rw [show ∀ i s, R.S.c i s = R.rate s i from
      R.D.coefficient_rate R.J R.σ quotient R.smooth R.ell R.k R.p R.hγ]
  rfl

theorem entropy_cont : Continuous (fun x => fluxCost (R.S.mobility x) (R.S.current x)) := by
  have hM : Continuous R.S.mobility :=
    continuous_pi fun i => continuous_pi fun j => (R.S.mobility_smooth i j).continuous
  have hi : Continuous fun x => (R.S.mobility x)⁻¹ := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact
      (hM.matrix_det.inv₀ fun x => (R.S.mobility_posDef x).det_pos.ne').smul
        hM.matrix_adjugate
  have hv (i : Axis) := (continuous_apply i).comp R.S.current_smooth.continuous
  unfold fluxCost Matrix.mulVec dotProduct
  exact
    continuous_finsetSum _ fun i _ =>
      (hv i).mul
        (continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp ((continuous_apply i).comp hi)).mul (hv j))

theorem actual_rate :
    (∫ x, fluxCost (R.M (origin x)) (R.v (origin x)) ∂R.ν) =
      ∫ z,
        R.S.density z *
          fluxCost (R.S.mobility z) (R.S.current z) ∂liftLaw.prod selectorIntervalHaar := by
  have h := R.entropy_cont.measurable.comp repr_meas
  simp only [Function.comp_def, R.lift_M, R.lift_v, project_repr] at h
  simpa only [R.lift_rho, R.lift_M, R.lift_v] using Cells.expectation R.D R.k R.p R.γ _ h

theorem actual_mean :
    (∫ x, R.M (origin x) (.inl 0) (.inl 0) ∂R.ν) =
      ∫ z,
        R.S.density z * R.S.mobility z (.inl 0) (.inl 0) ∂liftLaw.prod selectorIntervalHaar := by
  have h := (R.S.mobility_smooth (.inl 0) (.inl 0)).continuous.measurable.comp repr_meas
  simp only [Function.comp_def, R.lift_M, project_repr] at h
  simpa only [R.lift_rho, R.lift_M] using Cells.expectation R.D R.k R.p R.γ _ h

end Recipe
end C201.AppendixB.Selector.Common
