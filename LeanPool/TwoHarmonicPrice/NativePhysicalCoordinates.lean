/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalClock
public import LeanPool.TwoHarmonicPrice.NativePeriodicWhitening

/-! # Native Physical Coordinates -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

open _root_.C201.AppendixB.Path.Bridge
variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

/-- Identifies the three vector indices with the two horizontal axes and selector axis. -/
def ix : Fin 3 ≃ Axis where
  toFun := ![.inl 0, .inl 1, .inr ()]
  invFun := Sum.elim ![0, 1] (fun _ => 2)
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by
    rcases j with i | u
    · fin_cases i <;> rfl
    · cases u
      rfl

/-- Splits a three-coordinate vector into its horizontal pair and selector coordinate. -/
def unpack (x : State 3) : CoverPt :=
  (![x 0, x 1], x 2)
@[simp]
theorem uv (x : CoverPt) : unpack (vec x) = x := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl
@[simp]
theorem vu (x : State 3) : vec (unpack x) = x := by
  funext i
  fin_cases i <;> rfl
theorem us : ContDiff ℝ ∞ unpack := by
  refine
    ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
theorem vs : ContDiff ℝ ∞ vec := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : CoverPt => x.1 0)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : CoverPt => x.1 1)
    fun_prop
  · exact contDiff_snd

theorem pp (i : Fin 3) : 0 < p i := by fin_cases i <;> simp [p, Real.pi_pos]
theorem proj_per (x : State 3) (z : Fin 3 → ℤ) :
    projectPt (unpack (x + nativeRectPeriod p z)) = projectPt (unpack x) := by
  change
    dec (liftedPathTorusQuotient p (vec (unpack _))) =
      dec (liftedPathTorusQuotient p (vec (unpack _)))
  rw [vu, vu, map_add]
  have eq : liftedPathTorusQuotient p (nativeRectPeriod p z) = 0 := by
    funext i
    exact
      (AddCircle.coe_eq_zero_iff (p i)).mpr
        ⟨z i, by simp [nativeRectPeriod, zsmul_eq_mul, mul_comm]⟩
  rw [eq, add_zero]

theorem per_desc {f : State 3 → ℝ} (per : ∀ x m, f (x + nativeRectPeriod p m) = f x)
    {x y : CoverPt} (e : projectPt x = projectPt y) : f (vec x) = f (vec y) := by
  have l : liftedPathTorusQuotient p (vec x - vec y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (dinj e)
  have a (i : Fin 3) := (AddCircle.coe_eq_zero_iff (p i)).mp (congrFun l i)
  choose z hz using a
  have b : vec y + nativeRectPeriod p z = vec x := by
    funext i
    specialize hz i
    rw [zsmul_eq_mul, mul_comm] at hz
    rw [Pi.add_apply, nativeRectPeriod, hz, Pi.sub_apply, add_sub_cancel]
  exact (congrArg f b.symm).trans (per _ _)

/-- Writes the selector density, mobility and current in three periodic coordinates. -/
def fields : Fields p where
  ρ x := R.S.density (unpack x)
  M x := (R.S.mobility (unpack x)).submatrix ix ix
  v x j := R.S.current (unpack x) (ix j)
  pp := pp
  rp _ := R.S.density_pos _
  rc := (R.S.density_smooth.comp us).of_le (by simp)
  mc i j := ((R.S.mobility_smooth (ix i) (ix j)).comp us).of_le (by simp)
  vc
    i :=
    (((contDiff_apply ℝ (fun _ : Axis => ℝ) (ix i)).comp R.S.current_smooth).comp us).of_le
      (by simp)
  mp x := (R.S.mobility_posDef _).submatrix ix.injective
  rper x z := by rw [R.lift_rho, R.lift_rho, proj_per]
  mper x z := by rw [R.lift_M, R.lift_M, proj_per]
  vper x z := by simp only [R.lift_v, proj_per]

theorem field_cost (x : CoverPt) :
    fluxCost ((fields R).M (vec x)) ((fields R).v (vec x)) =
      fluxCost (R.M (projectPt x)) (R.v (projectPt x)) := by
  simp only [fields, uv, ← R.lift_M, ← R.lift_v, fluxCost]
  rw [show (R.S.mobility x).submatrix ix ix = Matrix.reindex ix.symm ix.symm (R.S.mobility x)
      by rfl,
    Matrix.inv_reindex]
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  conv_rhs =>
    rw [← ix.sum_comp]
    arg 2; ext i; arg 2; rw [← ix.sum_comp]

end Actual
end C201.AppendixB.Selector.Common.Restart
