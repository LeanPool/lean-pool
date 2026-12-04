/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112BandUniqueness
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The squared-momentum substitution for the first component in C112 Appendix B.1. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace C112

/-- The integrable density obtained from the positive-momentum band by the substitution
(x=u^2) in the first component of (B.1). -/
def squareBandDensity (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((2 * Real.sqrt x : ℝ) : ℂ)⁻¹) * f (Real.sqrt x)

private theorem square_image_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun u : ℝ ↦ u ^ 2) '' Ioo a b = Ioo (a ^ 2) (b ^ 2) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(sq_lt_sq₀ ha (ha.trans hu.1.le)).2 hu.1,
      (sq_lt_sq₀ (ha.trans hu.1.le) (ha.trans (hu.1.trans hu.2).le)).2 hu.2⟩
  · intro hx
    have hx0 : 0 ≤ x := (sq_nonneg a).trans hx.1.le
    have hsx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
    refine ⟨Real.sqrt x, ⟨?_, ?_⟩, hsx⟩
    · exact (sq_lt_sq₀ ha (Real.sqrt_nonneg x)).1 (by simpa only [hsx] using hx.1)
    · exact (sq_lt_sq₀ (Real.sqrt_nonneg x) hb).1 (by simpa only [hsx] using hx.2)

private theorem square_monotoneOn {a b : ℝ} (ha : 0 ≤ a) :
    MonotoneOn (fun u : ℝ ↦ u ^ 2) (Ioo a b) := by
  intro u hu v hv huv
  exact (sq_le_sq₀ (ha.trans hu.1.le) (ha.trans hv.1.le)).2 huv

private theorem square_derivWithinAt {s : Set ℝ} (u : ℝ) :
    HasDerivWithinAt (fun v : ℝ ↦ v ^ 2) (2 * u) s u := by
  simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt (s := s)

private theorem squareBandDensity_pullback {a b : ℝ} {f : ℝ → ℂ} {u : ℝ}
    (ha : 0 ≤ a) (hu : u ∈ Ioo a b) :
    (2 * u) • squareBandDensity f (u ^ 2) = f u := by
  have hu0 : 0 < u := ha.trans_lt hu.1
  have h₂u : ((↑(2 * u : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [squareBandDensity, Real.sqrt_sq hu0.le, Complex.real_smul, ← mul_assoc,
    mul_inv_cancel₀ h₂u, one_mul]

theorem squareBandDensity_integrable {a b : ℝ} {f : ℝ → ℂ} (ha : 0 ≤ a) (hab : a < b)
    (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (squareBandDensity f) (Ioo (a ^ 2) (b ^ 2)) := by
  rw [← square_image_Ioo ha (ha.trans hab.le),
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun u _ ↦ square_derivWithinAt u) (square_monotoneOn ha)]
  exact hf.congr_fun (fun u hu ↦ (squareBandDensity_pullback ha hu).symm) measurableSet_Ioo

theorem boundedFourierIntegral_squareBandDensity {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (f : ℝ → ℂ) (z : ℂ) :
    boundedFourierIntegral (a ^ 2) (b ^ 2) (squareBandDensity f) z =
      ∫ u in Ioo a b, Complex.exp (Complex.I * (u : ℂ) ^ 2 * z) * f u := by
  rw [boundedFourierIntegral, ← square_image_Ioo ha (ha.trans hab.le),
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun u _ ↦ square_derivWithinAt u) (square_monotoneOn ha)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  simp only [Complex.ofReal_pow]
  calc
    _ = Complex.exp (Complex.I * (u : ℂ) ^ 2 * z) *
        ((2 * u : ℝ) • squareBandDensity f (u ^ 2)) := by simp [Complex.real_smul]; ring
    _ = _ := by rw [squareBandDensity_pullback ha hu]

/-- Injectivity of the literal first component of (B.1) on the bounded positive-momentum band. -/
theorem bandFirstComponent_ae_zero {a b : ℝ} {f : ℝ → ℂ} (ha : 0 ≤ a) (hab : a < b)
    (hf : IntegrableOn f (Ioo a b))
    (hzero : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (-1 : ℝ) 1),
      (∫ u in Ioo a b, Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ) ^ 2) * f u) = 0) :
    f =ᵐ[volume.restrict (Ioo a b)] 0 := by
  let q := squareBandDensity f
  let F := boundedFourierIntegral (a ^ 2) (b ^ 2) q
  have hq : IntegrableOn q (Ioo (a ^ 2) (b ^ 2)) := squareBandDensity_integrable ha hab hf
  have hF : AnalyticOnNhd ℂ F univ := boundedFourierIntegral_entire hq
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun z ↦ (hF z trivial).continuousAt
  have hreal : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (-1 : ℝ) 1), F (-(t : ℂ)) = 0 := by
    filter_upwards [hzero] with t ht
    change boundedFourierIntegral _ _ (squareBandDensity f) _ = 0
    rw [boundedFourierIntegral_squareBandDensity ha hab]
    convert ht using 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    have hphase : Complex.I * (u : ℂ) ^ 2 * -(t : ℂ) =
        -Complex.I * (t : ℂ) * (u : ℂ) ^ 2 := by ring
    simp only [hphase]
  have hpoint : EqOn (fun t : ℝ ↦ F (-(t : ℂ))) (fun _ ↦ 0) (Ioo (-1 : ℝ) 1) :=
    volume.eqOn_open_of_ae_eq hreal isOpen_Ioo
      (hFc.comp Complex.continuous_ofReal.neg).continuousOn continuousOn_const
  have hsq : ∀ᵐ u : ℝ ∂volume.restrict (Ioo (-1 : ℝ) 1),
      F ((u : ℂ) ^ 2) + (u : ℂ) * (0 : ℂ → ℂ) ((u : ℂ) ^ 2) = 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo]
      with u hu
    have hsq' : -(u ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · change - 1 < -(u ^ 2)
        nlinarith [mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1] : 0 < 1 + u)]
      · change - (u ^ 2) < 1
        linarith [sq_nonneg u]
    simpa using hpoint hsq'
  obtain ⟨hFzero, _⟩ := band_entire_pair_zero (by norm_num : (-1 : ℝ) < 1)
    hF analyticOnNhd_const hsq
  have hqzero : q =ᵐ[volume.restrict (Ioo (a ^ 2) (b ^ 2))] 0 :=
    boundedFourierIntegral_ae_eq_zero hq hFzero
  have hnorm0 : (∫ u in Ioo a b, ‖f u‖) = 0 := by
    calc
      _ = ∫ u in Ioo a b, (2 * u) • ‖q (u ^ 2)‖ := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u hu
        have hu0 : 0 ≤ 2 * u := mul_nonneg (by norm_num) (ha.trans hu.1.le)
        have heq := congrArg norm (squareBandDensity_pullback (f := f) ha hu)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0] at heq
        simpa only [q, smul_eq_mul] using heq.symm
      _ = ∫ x in Ioo (a ^ 2) (b ^ 2), ‖q x‖ := by
        rw [← square_image_Ioo ha (ha.trans hab.le),
          integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
            (fun u _ ↦ square_derivWithinAt u) (square_monotoneOn ha)]
      _ = 0 := by
        calc
          _ = ∫ x in Ioo (a ^ 2) (b ^ 2), (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards [hqzero] with x hx
            simp [hx]
          _ = 0 := by simp
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun u ↦ norm_nonneg (f u)) hf.norm).1 hnorm0
  filter_upwards [hz] with u hu
  simpa using hu

end C112

end

end
