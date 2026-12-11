/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedGram
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentGram
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.Abel

/-! # Eq50 Fixed Cell Weighted Monic -/

public section
noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the weighted monic calculation. -/
local instance eq50WeightedMonicHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance eq50WeightedMonicProbability : IsProbabilityMeasure (volume : Measure
  UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem eq50_weighted_mode_memLp {d : ℕ} (I : Set (UnitAddTorus (Fin d)))
    (τ : ℝ) (k : Fin d → ℤ) :
    MemLp (UnitAddTorus.mFourier k) 2
      ((volume : Measure (UnitAddTorus (Fin d))).restrict I +
        ENNReal.ofReal τ • (volume : Measure (UnitAddTorus (Fin d))).restrict Iᶜ) := by
  let μ : Measure (UnitAddTorus (Fin d)) := volume
  let : IsFiniteMeasure (ENNReal.ofReal τ • μ.restrict Iᶜ) :=
    (μ.restrict Iᶜ).smul_finite ENNReal.ofReal_ne_top
  change MemLp (UnitAddTorus.mFourier k) 2 (μ.restrict I + ENNReal.ofReal τ • μ.restrict Iᶜ)
  refine MemLp.of_bound (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun z =>
    ((UnitAddTorus.mFourier k).norm_coe_le_norm z).trans_eq (UnitAddTorus.mFourier_norm (n := k))

/-- The unchanged Laurent character in L² of the exact two-level Haar
measure used by the weighted determinant, with no operator substitution. -/
def eq50FixedCellWeightedMode {d : ℕ} (I : Set (UnitAddTorus (Fin d))) (τ : ℝ)
    (k : Fin d → ℤ) :
    Lp ℂ 2 ((volume : Measure (UnitAddTorus (Fin d))).restrict I +
      ENNReal.ofReal τ • (volume : Measure (UnitAddTorus (Fin d))).restrict Iᶜ) :=
  (eq50_weighted_mode_memLp I τ k).toLp _

private theorem eq50_weighted_mode_ae {d : ℕ} (I : Set (UnitAddTorus (Fin d))) (τ : ℝ)
    (k : Fin d → ℤ) :
    ⇑(eq50FixedCellWeightedMode I τ k) =ᵐ[
      (volume : Measure (UnitAddTorus (Fin d))).restrict I +
        ENNReal.ofReal τ • (volume : Measure (UnitAddTorus (Fin d))).restrict Iᶜ]
      UnitAddTorus.mFourier k :=
  (eq50_weighted_mode_memLp I τ k).coeFn_toLp

theorem eq50_fixed_cell_weighted_gram_readback {d : ℕ}
    (I : Set (UnitAddTorus (Fin d))) (K : Finset (Fin d → ℤ)) (e : Fin K.card ≃ K) (τ : ℝ) :
    let μ : Measure (UnitAddTorus (Fin d)) := volume
    let μτ := μ.restrict I + ENNReal.ofReal τ • μ.restrict Iᶜ
    let v := fun j : Fin K.card => eq50FixedCellWeightedMode I τ (e j).val
    Matrix.gram ℂ v = Matrix.of (fun i j : Fin K.card => ∫ z,
      conj (UnitAddTorus.mFourier (e i).val z) * UnitAddTorus.mFourier (e j).val z ∂μτ) := by
  intro μ μτ v
  ext i j
  rw [Matrix.gram_apply, Matrix.of_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eq50_weighted_mode_ae I τ (e i).val,
    eq50_weighted_mode_ae I τ (e j).val] with z hi hj
  change inner ℂ (eq50FixedCellWeightedMode I τ (e i).val z)
    (eq50FixedCellWeightedMode I τ (e j).val z) = _
  rw [hi, hj]
  exact RCLike.inner_apply' _ _

/-- In the supplied original enumeration e, the two-level Haar weighted
Gram determinant is the product of attained squared monic residual norms.
The final line identifies this same product with the exact tilted aperture
determinant and its original τ^|K| normalization. -/
theorem eq50_fixed_cell_weighted_gram_monic_product {d : ℕ}
    (I : Set (UnitAddTorus (Fin d))) (hI : MeasurableSet I)
    (K : Finset (Fin d → ℤ)) (e : Fin K.card ≃ K) {τ : ℝ} (hτ : 0 < τ) :
    let μ : Measure (UnitAddTorus (Fin d)) := volume
    let μτ := μ.restrict I + ENNReal.ofReal τ • μ.restrict Iᶜ
    let v := fun j : Fin K.card => eq50FixedCellWeightedMode I τ (e j).val
    let P := Matrix.of (fun i j : Fin K.card => ∫ z in I,
      conj (UnitAddTorus.mFourier (e i).val z) * UnitAddTorus.mFourier (e j).val z)
    let W := Matrix.of (fun i j : Fin K.card => ∫ z,
      conj (UnitAddTorus.mFourier (e i).val z) * UnitAddTorus.mFourier (e j).val z ∂μτ)
    ∃ q : Fin K.card → Lp ℂ 2 μτ,
      (∀ j, ∃ w ∈ Submodule.span ℂ (v '' Set.Iio j), q j = v j + w) ∧
      (∀ j w, w ∈ Submodule.span ℂ (v '' Set.Iio j) → ‖q j‖^2 ≤ ‖v j + w‖^2) ∧
      W.det = ∏ j, ((‖q j‖^2 : ℝ) : ℂ) ∧
      (τ : ℂ)^K.card *
        ((1 : Matrix (Fin K.card) (Fin K.card) ℂ) + ((τ : ℂ)⁻¹ - 1) • P).det =
          ∏ j, ((‖q j‖^2 : ℝ) : ℂ) := by
  classical
  intro μ μτ v P W
  let q := gramSchmidt ℂ v
  have adjustment (j : Fin K.card) : v j - q j ∈ Submodule.span ℂ (v '' Set.Iio j) := by
    change v j - gramSchmidt ℂ v j ∈ _
    rw [gramSchmidt_def ℂ v j, sub_sub_cancel, ← span_gramSchmidt_Iio ℂ v j]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    rw [Submodule.starProjection_singleton]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)
  have prodW : W.det = ∏ j, ((‖q j‖^2 : ℝ) : ℂ) := by
    calc
      _ = (Matrix.gram ℂ v).det := congrArg Matrix.det (eq50_fixed_cell_weighted_gram_readback I
        K e τ).symm
      _ = _ := det_gram_eq_gs v
  refine ⟨q, ?_, ?_, prodW, ?_⟩
  · intro j
    refine ⟨q j - v j, ?_, ?_⟩
    · simpa only [neg_sub] using (Submodule.span ℂ (v '' Set.Iio j)).neg_mem (adjustment j)
    · abel
  · intro j w hw
    have hw' : v j - q j + w ∈ Submodule.span ℂ (v '' Set.Iio j) :=
      Submodule.add_mem _ (adjustment j) hw
    let l := innerₛₗ ℂ (q j)
    have ortho : Submodule.span ℂ (v '' Set.Iio j) ≤ LinearMap.ker l := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact gramSchmidt_inv_triangular ℂ v hi
    have hz : inner ℂ (q j) (v j - q j + w) = 0 := ortho hw'
    rw [show v j + w = q j + (v j - q j + w) by abel]
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  · exact (eq50_fixed_cell_weighted_gram_det I hI K e hτ).symm.trans prodW

end C181Broader
