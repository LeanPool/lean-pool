/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ProductLpPartialCoefficient
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # Eq14 Product Lp Inner And Total -/

public section
noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace C181Broader

/-- Integrable Fubini identifies the inner product against the actual
product vector with the inner product against the partial coefficient.
The hypothesis on T is the proved a.e. simple-tensor readback, not a
replacement of the product L² model. -/
theorem eq14_inner_product_partial {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) (T w : Lp ℂ 2 (μ.prod ν))
    (hT : ⇑T =ᵐ[μ.prod ν] fun z => u z.1 * v z.2) :
    let part (x : X) := ∫ y, inner ℂ (v y) (w (x, y)) ∂ν
    inner ℂ T w = inner ℂ u ((eq14_product_lp_partial_coefficient μ ν w v).toLp part) := by
  intro part
  let P := (eq14_product_lp_partial_coefficient μ ν w v).toLp part
  have hP : ⇑P =ᵐ[μ] part := (eq14_product_lp_partial_coefficient μ ν w v).coeFn_toLp
  let f (z : X × Y) := inner ℂ (u z.1 * v z.2) (w z)
  have hTf : (fun z : X × Y => inner ℂ (T z) (w z)) =ᵐ[μ.prod ν] f := by
    filter_upwards [hT] with z hz
    exact congrArg (fun t : ℂ => inner ℂ t (w z)) hz
  have hI : Integrable f (μ.prod ν) := (L2.integrable_inner T w).congr hTf
  calc
    _ = ∫ z : X × Y, f z ∂(μ.prod ν) := by
      rw [L2.inner_def]
      exact integral_congr_ae hTf
    _ = ∫ x, ∫ y, f (x, y) ∂ν ∂μ := integral_prod f hI
    _ = ∫ x, inner ℂ (u x) (part x) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      calc
        _ = ∫ y, conj (u x) * inner ℂ (v y) (w (x, y)) ∂ν := by
          apply integral_congr_ae
          refine Eventually.of_forall fun y => ?_
          simp only [f, RCLike.inner_apply', map_mul, mul_assoc]
        _ = conj (u x) * part x := integral_const_mul _ _
        _ = _ := (RCLike.inner_apply' _ _).symm
    _ = inner ℂ u P := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hP] with x hx
      exact congrArg (inner ℂ (u x)) hx.symm

/-- Vanishing coefficients against the genuine separated products of two
Hilbert bases force the product vector to be zero. The only countability
needed is for the second basis, in the union of exceptional null sets. -/
theorem eq14_product_family_total {X Y I J : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable J]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) (c : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (T : I × J → Lp ℂ 2 (μ.prod ν))
    (hT : ∀ i j, ⇑(T (i, j)) =ᵐ[μ.prod ν] fun z => b i z.1 * c j z.2)
    (w : Lp ℂ 2 (μ.prod ν)) (hW : ∀ i j, inner ℂ (T (i, j)) w = 0) :
    w = 0 := by
  have hPart (j : J) :
      ∀ᵐ x ∂μ, (∫ y, inner ℂ (c j y) (w (x, y)) ∂ν) = 0 := by
    let part (x : X) := ∫ y, inner ℂ (c j y) (w (x, y)) ∂ν
    let P := (eq14_product_lp_partial_coefficient μ ν w (c j)).toLp part
    have hP : ⇑P =ᵐ[μ] part :=
      (eq14_product_lp_partial_coefficient μ ν w (c j)).coeFn_toLp
    have hZ : P = 0 := by
      apply b.repr.injective
      apply lp.ext
      funext i
      simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
      exact (eq14_inner_product_partial μ ν (b i) (c j) (T (i, j)) w (hT i j)).symm.trans (hW i j)
    rw [hZ] at hP
    exact hP.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  have hSq : Integrable (fun z : X × Y => ‖w z‖ ^ 2) (μ.prod ν) :=
    (Lp.memLp w).integrable_norm_pow (p := 2) two_ne_zero
  have hSecs : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, w (x, y) = 0 := by
    filter_upwards [ae_all_iff.2 hPart, (Lp.aestronglyMeasurable w).prodMk_left,
      hSq.prod_right_ae] with x hZero hSm hSqx
    have hx : MemLp (fun y => w (x, y)) 2 ν :=
      (memLp_two_iff_integrable_sq_norm hSm).2 hSqx
    let wx := hx.toLp (fun y => w (x, y))
    have hxEq : ⇑wx =ᵐ[ν] (fun y => w (x, y)) := hx.coeFn_toLp
    have hWx : wx = 0 := by
      apply c.repr.injective
      apply lp.ext
      funext j
      simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
      rw [L2.inner_def]
      have hEq : (fun y => inner ℂ (c j y) (wx y)) =ᵐ[ν]
          (fun y => inner ℂ (c j y) (w (x, y))) := by
        filter_upwards [hxEq] with y hy
        exact congrArg (inner ℂ (c j y)) hy
      exact (integral_congr_ae hEq).trans (hZero j)
    rw [hWx] at hxEq
    exact hxEq.symm.trans (Lp.coeFn_zero ℂ 2 ν)
  have hm : MeasurableSet {z : X × Y | w z = 0} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable w).measurable measurable_const
  have hAll : ∀ᵐ z ∂μ.prod ν, w z = 0 := (Measure.ae_prod_iff_ae_ae hm).2 hSecs
  have hAll' : ⇑w =ᵐ[μ.prod ν] (0 : X × Y → ℂ) := hAll
  exact Lp.ext (hAll'.trans (Lp.coeFn_zero ℂ 2 (μ.prod ν)).symm)

end C181Broader
