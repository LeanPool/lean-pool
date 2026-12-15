/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPhysicalPeriodTiling
public import LeanPool.FermiWindowDepletion.C181Broader.ForwardTransfer
import all LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPhysicalPeriodTiling
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Eq14 Wide Physical Torus Gram -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise

namespace C181Broader

/-- Actual wide finite torus space at the chosen physical cube center.
Coefficients use the authentic pre-existing Haar-normalized forward basis. -/
@[expose] def eq14WidePhysicalTorusPolynomial {d : ℕ} (L : ℝ) (c : PhysicalSpace d)
    (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (x : PhysicalSpace d) : ℂ :=
  forwardTorusPolynomial L⁻¹ K (physicalForwardCoefficients L⁻¹ a) (x-c)

private theorem eq14_half_open_period_cell_ae {d : ℕ} {L : ℝ} (hL : 0 < L) :
    (frequencyCell L (0 : Fin d → ℤ)) =ᵐ[volume] (centralSpatialCell (d:=d) (inv_pos.mpr hL)) := by
  have h₁ : frequencyCell L (0 : Fin d → ℤ) =
      (WithLp.ofLp : PhysicalSpace d → Fin d → ℝ) ⁻¹'
        univ.pi (fun _ => Ico (-(L / 2)) (L / 2)) := by
    unfold frequencyCell
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_sub, zero_add]
  have h₂ : centralSpatialCell (d:=d) (inv_pos.mpr hL) =
      (WithLp.ofLp : PhysicalSpace d → Fin d → ℝ) ⁻¹'
        univ.pi (fun _ => Ioc (-(L / 2)) (L / 2)) := by
    ext x
    rw [centralSpatialCell_inv_iff hL]
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  have ha : (univ.pi (fun _ : Fin d => Ico (-(L / 2)) (L / 2))) =ᵐ[volume]
      (univ.pi (fun _ : Fin d => Ioc (-(L / 2)) (L / 2))) :=
    Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  rw [h₁, h₂]
  exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.tendsto_ae.eventually ha

/-- The actual physical polynomial is pointwise invariant under every
integer period translation, including locations on the fundamental faces. -/
theorem eq14_wide_physical_polynomial_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (c : PhysicalSpace d) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (x : PhysicalSpace d) (j : Fin d → ℤ) :
    eq14WidePhysicalTorusPolynomial L c K a (eq14PhysicalPeriodTranslate L j + x) =
      eq14WidePhysicalTorusPolynomial L c K a x := by
  unfold eq14WidePhysicalTorusPolynomial forwardTorusPolynomial
  have hQ : (fun i : Fin d =>
      ((L⁻¹ * (eq14PhysicalPeriodTranslate L j + x - c).ofLp i : ℝ) : UnitAddCircle)) =
      fun i : Fin d => ((L⁻¹ * (x-c).ofLp i : ℝ) : UnitAddCircle) := by
    funext i
    have hArg : L⁻¹ * (eq14PhysicalPeriodTranslate L j + x - c).ofLp i =
        ((j i : ℤ) : ℝ) + L⁻¹ * (x-c).ofLp i := by
      change L⁻¹ * (L * (j i : ℝ) + x.ofLp i-c.ofLp i) = (j i : ℝ) + L⁻¹ * (x.ofLp i-c.ofLp i)
      field_simp [hL.ne']
      ring
    have hInt : (((j i : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨j i, by simp [zsmul_eq_mul]⟩
    rw [hArg, AddCircle.coe_add, hInt, zero_add]
  rw [hQ]

private theorem eq14_forward_torus_source_norm_sq {d : ℕ} (K : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) :
    ‖forwardTorusSource K a‖ ^ 2 = ∑ k ∈ K, ‖a k‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), forwardTorusSource]
  rw [UnitAddTorus.mFourierBasis.orthonormal.inner_sum]
  change (∑ k ∈ K, conj (a k) * a k).re = _
  rw [← Complex.reCLM_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact Gram norm for the *whole* wide space on the literal physical
fundamental cube, not just a bound on individual Fourier modes. -/
theorem eq14_wide_physical_polynomial_gram {d : ℕ} {L : ℝ} (hL : 0 < L)
    (c : PhysicalSpace d) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    (∫⁻ x in eq14PhysicalPeriodFundamental L c,
      ENNReal.ofReal (‖eq14WidePhysicalTorusPolynomial L c K a x‖^2)) =
      ENNReal.ofReal (∑ k ∈ K, ‖a k‖^2) := by
  let Q := centralSpatialCell (d:=d) (inv_pos.mpr hL)
  let z := forwardTorusSource K a
  let S := scaledApertureRestriction (inv_pos.mpr hL) Q Subset.rfl z
  let p := forwardTorusPolynomial L⁻¹ K (physicalForwardCoefficients L⁻¹ a)
  have hQ : ⇑S =ᵐ[volume.restrict Q] p :=
    torusForward_readback (inv_pos.mpr hL) Q Subset.rfl K a
  have hIntegrable : Integrable (fun x => ‖S x‖^2) (volume.restrict Q) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable S)).1 (Lp.memLp S)
  calc
    _ = ∫⁻ x in frequencyCell L (0 : Fin d → ℤ),
        ENNReal.ofReal (‖eq14WidePhysicalTorusPolynomial L c K a (c + x)‖^2) :=
      eq14_lintegral_translate (frequencyCell_measurable L 0) c _
    _ = ∫⁻ x in frequencyCell L (0 : Fin d → ℤ), ENNReal.ofReal (‖p x‖^2) := by
      simp only [eq14WidePhysicalTorusPolynomial, add_comm c, add_sub_cancel_right, p]
    _ = ∫⁻ x in Q, ENNReal.ofReal (‖p x‖^2) := by
      rw [Measure.restrict_congr_set (eq14_half_open_period_cell_ae hL)]
    _ = ∫⁻ x in Q, ENNReal.ofReal (‖S x‖^2) := by
      apply lintegral_congr_ae
      filter_upwards [hQ] with x hx
      rw [hx]
    _ = ENNReal.ofReal (∫ x in Q, ‖S x‖^2) :=
      (ofReal_integral_eq_lintegral_ofReal hIntegrable (Eventually.of_forall fun _ => sq_nonneg
        _)).symm
    _ = ENNReal.ofReal (‖S‖^2) :=
      congrArg ENNReal.ofReal (C182TriadOp.normSq_of_rep S EventuallyEq.rfl).symm
    _ = _ := by
      change ENNReal.ofReal (‖scaledApertureRestriction (inv_pos.mpr hL) Q Subset.rfl z‖^2) = _
      rw [scaledApertureRestriction_central_norm, eq14_forward_torus_source_norm_sq]

end C181Broader
