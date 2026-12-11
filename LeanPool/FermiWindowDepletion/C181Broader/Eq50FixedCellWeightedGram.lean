/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentGram
import Mathlib.Tactic.Ring

/-! # Eq50 Fixed Cell Weighted Gram -/

public section
noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the weighted torus Gram determinant. -/
local instance eq50WeightedGramHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The true two-level weighted Haar Gram determinant in the original
enumeration, with its exact finite positive-field normalization. -/
theorem eq50_fixed_cell_weighted_gram_det {d : ℕ}
    (I : Set (UnitAddTorus (Fin d))) (hI : MeasurableSet I)
    (K : Finset (Fin d → ℤ)) (e : Fin K.card ≃ K) {τ : ℝ} (hτ : 0 < τ) :
    let μ : Measure (UnitAddTorus (Fin d)) := volume
    let μτ := μ.restrict I + ENNReal.ofReal τ • μ.restrict Iᶜ
    let P := Matrix.of (fun i j : Fin K.card => ∫ z in I,
      conj (UnitAddTorus.mFourier (e i).val z) * UnitAddTorus.mFourier (e j).val z)
    let W := Matrix.of (fun i j : Fin K.card => ∫ z,
      conj (UnitAddTorus.mFourier (e i).val z) * UnitAddTorus.mFourier (e j).val z ∂μτ)
    W.det = (τ : ℂ)^K.card *
      ((1 : Matrix (Fin K.card) (Fin K.card) ℂ) + ((τ : ℂ)⁻¹ - 1) • P).det := by
  classical
  intro μ μτ P W
  have hm : W = P + (τ : ℂ) • ((1 : Matrix (Fin K.card) (Fin K.card) ℂ) - P) := by
    ext i j
    let f : UnitAddTorus (Fin d) → ℂ := fun z =>
      conj (UnitAddTorus.mFourier (e i).val z) * UnitAddTorus.mFourier (e j).val z
    let u := UnitAddTorus.mFourierLp (d := Fin d) 2 (e i).val
    let v := UnitAddTorus.mFourierLp (d := Fin d) 2 (e j).val
    have rep : (fun z : UnitAddTorus (Fin d) => inner ℂ (u z) (v z)) =ᵐ[volume] f := by
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 (e i).val,
        UnitAddTorus.coeFn_mFourierLp 2 (e j).val] with z hi hj
      rw [show u z = UnitAddTorus.mFourier (e i).val z from hi,
        show v z = UnitAddTorus.mFourier (e j).val z from hj]
      exact RCLike.inner_apply' _ _
    have hf : Integrable f := (L2.integrable_inner (𝕜 := ℂ) u v).congr rep
    have hi : Integrable f (μ.restrict I) := hf.restrict
    have hc : Integrable f (ENNReal.ofReal τ • μ.restrict Iᶜ) :=
      (hf.restrict (s := Iᶜ)).smul_measure ENNReal.ofReal_ne_top
    have hs := congrArg (fun M : Matrix (Fin K.card) (Fin K.card) ℂ => M i j)
      (fixedCell_hard_gram_eq_complement I hI K e)
    change (1 : Matrix (Fin K.card) (Fin K.card) ℂ) i j - (∫ z in I, f z) =
      (∫ z in Iᶜ, f z) at hs
    change (∫ z, f z ∂(μ.restrict I + ENNReal.ofReal τ • μ.restrict Iᶜ)) =
      (∫ z in I, f z) + (τ : ℂ) *
        ((1 : Matrix (Fin K.card) (Fin K.card) ℂ) i j - (∫ z in I, f z))
    rw [integral_add_measure hi hc, integral_smul_measure, ENNReal.toReal_ofReal hτ.le,
      Complex.real_smul, ← hs]
  have hz : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hnorm : (τ : ℂ) * ((τ : ℂ)⁻¹ - 1) = 1 - (τ : ℂ) := by
    rw [mul_sub, mul_inv_cancel₀ hz, mul_one]
  have hfactor : W = (τ : ℂ) •
      ((1 : Matrix (Fin K.card) (Fin K.card) ℂ) + ((τ : ℂ)⁻¹ - 1) • P) := by
    rw [hm]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_add (τ : ℂ), ← mul_assoc (τ : ℂ) ((τ : ℂ)⁻¹ - 1), hnorm]
    ring
  rw [hfactor, Matrix.det_smul, Fintype.card_fin]

end C181Broader
