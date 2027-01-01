/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.UniformSpace.Uniformizable

/-! # Integration by parts for locally smooth coordinate fields -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ} {Y : E → E}
local notation "B" => Module.finBasis ℝ E
local notation "J" => Fin (Module.finrank ℝ E)

/-- The indicated coordinate of the vector field in the fixed basis. -/
def coeff (Y : E → E) (i : J) (z : E) := (B).coord i (Y z)
/-- The divergence computed by differentiating the coordinate coefficients. -/
def divE (Y : E → E) (z : E) : ℝ := ∑ i : J, fderiv ℝ (coeff Y i) z (B i)

theorem coeff_smooth {z : E} (h : ContDiffAt ℝ ∞ Y z) (i : J) :
    ContDiffAt ℝ ∞ (coeff Y i) z :=
  ((B).coord i).toContinuousLinearMap.contDiff.contDiffAt.comp z h

theorem divE_smooth {z : E} (h : ContDiffAt ℝ ∞ Y z) :
    ContDiffAt ℝ ∞ (divE Y) z :=
  ContDiffAt.sum fun i _ =>
    ((coeff_smooth h i).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem divE_pair (Y : E → E) (f : E → ℝ) (z : E) :
    fderiv ℝ f z (Y z) = ∑ i : J, coeff Y i z * fderiv ℝ f z (B i) := by
  calc
    _ = fderiv ℝ f z (∑ i : J, coeff Y i z • B i) := by rw [show
        (∑ i : J, coeff Y i z • B i) = Y z from (B).sum_repr _]
    _ = _ := by simp [map_sum,smul_eq_mul]

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_supported (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (k : HasCompactSupport f) {g : E → ℝ} (s : tsupport g ⊆ tsupport f)
    (c : ∀ z ∈ tsupport f, ContinuousAt g z) : Integrable g ν := by
  have t : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ tsupport f
    · exact c x h
    exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp (mt (@s x) h)).symm
  exact t.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact k.isCompact (subset_closure.trans s))

theorem divE_integral (ν : Measure E) [ν.IsAddHaarMeasure] (k : HasCompactSupport f)
    (c : ContDiff ℝ ∞ f) (p : ∀ z ∈ tsupport f, ContDiffAt ℝ ∞ Y z) :
    (∫ z, fderiv ℝ f z (Y z) ∂ν) = -(∫ z, divE Y z * f z ∂ν) := by
  have L (i : J) : Integrable (fun z => coeff Y i z * fderiv ℝ f z (B i)) ν := by
    apply integrable_supported ν k
    · apply closure_minimal _ (isClosed_tsupport _)
      intro z hz
      by_contra e
      have h : z ∉ tsupport (fderiv ℝ f) := fun j => e (tsupport_fderiv_subset ℝ j)
      exact hz (by simp [image_eq_zero_of_notMem_tsupport h])
    exact fun z hz => (coeff_smooth (p z hz) i).continuousAt.mul
      ((c.continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const)
  have R (i : J) : Integrable (fun z => fderiv ℝ (coeff Y i) z (B i) * f z) ν :=
    integrable_supported ν k (tsupport_mul_subset_right)
      fun z hz => (((coeff_smooth (p z hz) i).fderiv_right (m:=∞) (by simp)).continuousAt.clm_apply
        continuousAt_const).mul c.continuous.continuousAt
  simp only [divE_pair Y f,divE,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => L i),integral_finsetSum _ (fun i _ => R i),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (R i) (L i)
    (integrable_supported ν k tsupport_mul_subset_right fun z hz =>
      (coeff_smooth (p z hz) i).continuousAt.mul c.continuous.continuousAt)
    (fun z hz => (coeff_smooth (p z hz) i).differentiableAt (by simp))
    (fun z _ => c.differentiable (by simp) z)

end
end LiYau.VectorForm
