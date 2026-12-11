/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedMonic
import all LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedMonic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # Eq50 Fixed Cell Weighted Monic Log -/

public section
noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the weighted logarithmic estimates. -/
local instance eq50WeightedLogHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The positive-weight measure dominates a strictly positive multiple of
the true whole normalized Haar, not another reference aperture. -/
theorem eq50_fixed_cell_weighted_dominates_haar {d : ℕ}
    (I : Set (UnitAddTorus (Fin d))) (hI : MeasurableSet I) (τ : ℝ) :
    let μ : Measure (UnitAddTorus (Fin d)) := volume
    ENNReal.ofReal (min 1 τ) • μ ≤ μ.restrict I + ENNReal.ofReal τ • μ.restrict Iᶜ := by
  intro μ
  let c := ENNReal.ofReal (min 1 τ)
  have h1 : c ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (min_le_left (1 : ℝ) τ)
  have hτ : c ≤ ENNReal.ofReal τ := ENNReal.ofReal_le_ofReal (min_le_right (1 : ℝ) τ)
  calc
    _ = c • μ.restrict I + c • μ.restrict Iᶜ := by
      rw [← smul_add, Measure.restrict_add_restrict_compl hI]
    _ ≤ _ := by
      apply Measure.le_iff.mpr
      intro s _
      simp only [add_apply, smul_apply, smul_eq_mul]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 zero_le)
        (mul_le_mul_of_nonneg_right hτ zero_le)

/-- An actual weighted integral monic residual has strictly positive norm:
its whole-Haar representative retains coefficient one in the same Laurent mode. -/
theorem eq50_fixed_cell_weighted_monic_pos {d : ℕ}
    (I : Set (UnitAddTorus (Fin d))) (hI : MeasurableSet I)
    (K : Finset (Fin d → ℤ)) (e : Fin K.card ≃ K) {τ : ℝ} (hτ : 0 < τ)
    (j : Fin K.card) :
    let μ : Measure (UnitAddTorus (Fin d)) := volume
    let μτ := μ.restrict I + ENNReal.ofReal τ • μ.restrict Iᶜ
    let v := fun i : Fin K.card => eq50FixedCellWeightedMode I τ (e i).val
    ∀ q : Lp ℂ 2 μτ, (∃ w ∈ Submodule.span ℂ (v '' Set.Iio j), q = v j + w) →
      0 < ‖q‖^2 := by
  classical
  intro μ μτ v q hq
  let c := ENNReal.ofReal (min 1 τ)
  have hc : 0 < (min 1 τ : ℝ) := lt_min zero_lt_one hτ
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmain : c • μ ≤ μτ := eq50_fixed_cell_weighted_dominates_haar I hI τ
  have hle : μ ≤ c⁻¹ • μτ := by
    calc
      μ = c⁻¹ • (c • μ) := by rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
      _ ≤ _ := smul_le_smul_left _ hmain
  have hi : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
  have hac : μ ≪ μτ := Measure.absolutelyContinuous_of_le_smul hle
  let D₀ : Lp ℂ 2 μτ →L[ℝ] Lp ℂ 2 μ := Lp.LpToLpOfMeasureLeSMul hi hle
  have hDae (f : Lp ℂ 2 μτ) : ⇑(D₀ f) =ᵐ[μ] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hi hle f
  let D : Lp ℂ 2 μτ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := D₀
      map_add' := fun f g => map_add D₀ f g
      map_smul' := by
        intro a f
        change D₀ (a • f) = a • D₀ f
        apply Lp.ext
        filter_upwards [hDae (a • f), (Lp.coeFn_smul a f).filter_mono hac.ae_le,
          Lp.coeFn_smul a (D₀ f), hDae f] with z h1 h2 h3 h4
        simp only [h1, h2, h3, Pi.smul_apply, h4] }
  let u := fun i : Fin K.card => UnitAddTorus.mFourierLp (d := Fin d) 2 (e i).val
  have hu : Orthonormal ℂ u := UnitAddTorus.orthonormal_mFourier.comp
    (fun i : Fin K.card => (e i).val) (Subtype.val_injective.comp e.injective)
  have hm (i : Fin K.card) : D (v i) = u i := by
    apply Lp.ext
    change ⇑(D₀ (v i)) =ᵐ[μ] ⇑(u i)
    exact (hDae (v i)).trans
      (((eq50_weighted_mode_ae I τ (e i).val).filter_mono hac.ae_le).trans
        (UnitAddTorus.coeFn_mFourierLp 2 (e i).val).symm)
  let l := (innerₛₗ ℂ (u j)).comp D
  have hspan : Submodule.span ℂ (v '' Set.Iio j) ≤ LinearMap.ker l := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hij, rfl⟩
    change inner ℂ (u j) (D (v i)) = 0
    rw [hm]
    exact hu.inner_eq_zero (ne_of_gt hij)
  obtain ⟨w, hw, hadd⟩ := hq
  have hwz : inner ℂ (u j) (D w) = 0 := hspan hw
  have hself : inner ℂ (u j) (u j) = 1 := by
    simpa using (orthonormal_iff_ite.mp hu j j)
  have hread : inner ℂ (u j) (D q) = 1 := by
    rw [hadd, map_add, hm, inner_add_right, hwz, add_zero, hself]
  have hnonzero : q ≠ 0 := by
    intro hh
    have zz : (0 : ℂ) = 1 := by simpa only [hh, map_zero, inner_zero_right] using hread
    exact zero_ne_one zz
  exact pow_pos (norm_pos_iff.mpr hnonzero) 2

/-- Real logarithms of the exact finite native weighted Gram and aperture
determinants. Both determinants and each minimizing monic factor are
strictly positive before taking the logarithms. -/
theorem eq50_fixed_cell_weighted_monic_log {d : ℕ}
    (I : Set (UnitAddTorus (Fin d))) (hI : MeasurableSet I)
    (K : Finset (Fin d → ℤ)) (e : Fin K.card ≃ K) {τ : ℝ} (hτ : 0 < τ) :
    let μ : Measure (UnitAddTorus (Fin d)) := volume
    let μτ := μ.restrict I + ENNReal.ofReal τ • μ.restrict Iᶜ
    let v := fun j : Fin K.card => eq50FixedCellWeightedMode I τ (e j).val
    let P := Matrix.of (fun i j : Fin K.card => ∫ z in I,
      conj (UnitAddTorus.mFourier (e i).val z) * UnitAddTorus.mFourier (e j).val z)
    let W := Matrix.of (fun i j : Fin K.card => ∫ z,
      conj (UnitAddTorus.mFourier (e i).val z) * UnitAddTorus.mFourier (e j).val z ∂μτ)
    let T := (1 : Matrix (Fin K.card) (Fin K.card) ℂ) + ((τ : ℂ)⁻¹ - 1) • P
    ∃ q : Fin K.card → Lp ℂ 2 μτ,
      (∀ j, ∃ w ∈ Submodule.span ℂ (v '' Set.Iio j), q j = v j + w) ∧
      (∀ j w, w ∈ Submodule.span ℂ (v '' Set.Iio j) → ‖q j‖^2 ≤ ‖v j + w‖^2) ∧
      (∀ j, 0 < ‖q j‖^2) ∧
      0 < W.det.re ∧ 0 < T.det.re ∧
      Real.log W.det.re = ∑ j, Real.log (‖q j‖^2) ∧
      Real.log T.det.re = (∑ j, Real.log (‖q j‖^2)) - (K.card : ℝ) * Real.log τ := by
  classical
  intro μ μτ v P W T
  obtain ⟨q, ha, hm, hW, hT⟩ := eq50_fixed_cell_weighted_gram_monic_product I hI K e hτ
  have hq (j : Fin K.card) : 0 < ‖q j‖^2 :=
    eq50_fixed_cell_weighted_monic_pos I hI K e hτ j (q j) (ha j)
  let B : ℝ := ∏ j, (‖q j‖^2)
  have hB : 0 < B := Finset.prod_pos (fun j _ => hq j)
  have hw : W.det.re = B := by
    rw [← Complex.ofReal_prod] at hW
    simpa only [Complex.ofReal_re] using congrArg Complex.re hW
  have ht : τ^K.card * T.det.re = B := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_prod] at hT
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      congrArg Complex.re hT
  have hp : 0 < τ^K.card := pow_pos hτ _
  have hprodpos : 0 < τ^K.card * T.det.re := by
    rw [ht]
    exact hB
  have htpos : 0 < T.det.re := (mul_pos_iff_of_pos_left hp).mp hprodpos
  have blog : Real.log B = ∑ j, Real.log (‖q j‖^2) :=
    Real.log_prod (fun j _ => (hq j).ne')
  have htl : Real.log (τ^K.card * T.det.re) = ∑ j, Real.log (‖q j‖^2) := by
    rw [ht]
    exact blog
  rw [Real.log_mul hp.ne' htpos.ne', Real.log_pow] at htl
  refine ⟨q, ha, hm, hq, ?_, htpos, ?_, ?_⟩
  · rw [hw]
    exact hB
  · rw [hw]
    exact blog
  · linarith only [htl]

end C181Broader
