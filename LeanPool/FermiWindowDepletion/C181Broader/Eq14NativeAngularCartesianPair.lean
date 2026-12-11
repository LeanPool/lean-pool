/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularCountKernel
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Eq14 Native Angular Cartesian Pair -/

public section
noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace C181Broader

/-- Flat physical coordinates in dimension `a+b`, split into the first
`a` and last `b` original coordinates, with their exact Euclidean metric. -/
@[expose] def eq14NativePairIso (a b : ℕ) :
    PhysicalSpace (a + b) ≃ₗᵢ[ℝ] WithLp 2 (PhysicalSpace a × PhysicalSpace b) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)).symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin a ⊕ Fin b => ℝ))

/-- Cartesian block chart for the manuscript's ordinary product of sets
and measures. This uses true unscaled Lebesgue measure on the two blocks. -/
@[expose] def eq14NativePairCoordinates (a b : ℕ) :
    PhysicalSpace (a + b) ≃ᵐ (PhysicalSpace a × PhysicalSpace b) :=
  (eq14NativePairIso a b).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

theorem eq14_native_pair_coordinates_measure (a b : ℕ) :
    MeasurePreserving (eq14NativePairCoordinates a b)
      volume ((volume : Measure (PhysicalSpace a)).prod (volume : Measure (PhysicalSpace b))) :=
  ((eq14NativePairIso a b).measurePreserving).trans
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
      (PhysicalSpace a) (PhysicalSpace b))

private theorem eq14_native_pair_inner {a b : ℕ} (k x y : PhysicalSpace (a + b)) :
    inner ℝ k (x-y) =
      inner ℝ (eq14NativePairCoordinates a b k).1
        ((eq14NativePairCoordinates a b x).1 - (eq14NativePairCoordinates a b y).1) +
      inner ℝ (eq14NativePairCoordinates a b k).2
        ((eq14NativePairCoordinates a b x).2 - (eq14NativePairCoordinates a b y).2) := by
  simpa only [eq14NativePairCoordinates, MeasurableEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toMeasurableEquiv, MeasurableEquiv.coe_toLp_symm,
    map_sub, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    using ((eq14NativePairIso a b).inner_map_map k (x-y)).symm

/-- Actual binary Cartesian product of the original C181 angular
correlation kernel. The phase is `+i⟪k,x-y⟫`, the restricted-volume
Fubini is exact, and the normalization is the printed `(2π)⁻ᵈ`.
This factorizes the kernel, not yet its full compact-operator spectrum. -/
theorem eq14_native_angular_count_kernel_pair {a b : ℕ}
    (F : Set (PhysicalSpace a)) (L : Set (PhysicalSpace b))
    (x y : PhysicalSpace (a + b)) :
    let e := eq14NativePairCoordinates a b
    eq10AngularCountKernel (e ⁻¹' (F ×ˢ L)) x y =
      eq10AngularCountKernel F (e x).1 (e y).1 *
        eq10AngularCountKernel L (e x).2 (e y).2 := by
  intro e
  let f (k : PhysicalSpace a) := Complex.exp (↑(inner ℝ k ((e x).1 - (e y).1)) * Complex.I)
  let g (k : PhysicalSpace b) := Complex.exp (↑(inner ℝ k ((e x).2 - (e y).2)) * Complex.I)
  have hR : MeasurePreserving e (volume.restrict (e ⁻¹' (F ×ˢ L)))
      (((volume : Measure (PhysicalSpace a)).prod (volume : Measure (PhysicalSpace b))).restrict
        (F ×ˢ L)) :=
    ⟨e.measurable, by rw [← e.restrict_map, (eq14_native_pair_coordinates_measure a b).map_eq]⟩
  have hPhase (k : PhysicalSpace (a + b)) :
      Complex.exp (↑(inner ℝ k (x-y)) * Complex.I) = f (e k).1 * g (e k).2 := by
    simp only [f, g, e, eq14_native_pair_inner, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hIntegrate :
      (∫ k in e ⁻¹' (F ×ˢ L), Complex.exp (↑(inner ℝ k (x-y)) * Complex.I)) =
        (∫ k in F, f k) * (∫ k in L, g k) := calc
    _ = ∫ k in e ⁻¹' (F ×ˢ L), f (e k).1 * g (e k).2 := by
      exact integral_congr_ae (Filter.Eventually.of_forall hPhase)
    _ = ∫ z in F ×ˢ L, f z.1 * g z.2
        ∂((volume : Measure (PhysicalSpace a)).prod (volume : Measure (PhysicalSpace b))) :=
      hR.integral_comp' (fun z : PhysicalSpace a × PhysicalSpace b => f z.1 * g z.2)
    _ = _ := setIntegral_prod_mul f g F L
  change (((2 * Real.pi)^(a + b))⁻¹ : ℝ) •
      (∫ k in e ⁻¹' (F ×ˢ L), Complex.exp (↑(inner ℝ k (x-y)) * Complex.I)) =
    ((((2 * Real.pi)^a)⁻¹ : ℝ) • (∫ k in F, f k)) *
      ((((2 * Real.pi)^b)⁻¹ : ℝ) • (∫ k in L, g k))
  rw [hIntegrate, pow_add, mul_inv]
  simp only [Algebra.smul_def, map_mul]
  ac_rfl

end C181Broader
