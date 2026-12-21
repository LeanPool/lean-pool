/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Defs
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.AiryProfile
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.AiryVertical
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.CompactContinuum
import Mathlib.Tactic.FieldSimp

/-!
# NQR's Airy profile as an integral over a vertical line

`S_{−t,x}(u) = (2π)^{−1} ∫ e^{tζ³/3 + xζ² − uζ} ds`, `ζ = c + is`, for `c > 0`, `tc + x > 0`.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.RBM.KernelLimit

open KPZDirectedLandscape KPZIdentification.RBM.LimitKernel

/-- The Airy integrand `e^{tζ³/3 + xζ² − uζ}`. -/
@[expose] noncomputable def klAiry (t x u : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (t * ζ ^ 3 / 3 + x * ζ ^ 2 - u * ζ)

theorem nqrAiryProfile_eq_integral (t : Ioi (0 : ℝ)) {x c : ℝ} (hc : 0 < c)
    (hcx : 0 < t.val * c + x) (u : ℝ) :
    nqrAiryProfile t x u =
      (2 * Real.pi)⁻¹ * (∫ s : ℝ, klAiry t.val x u (c + s * Complex.I)).re := by
  have h := nqrAiryOp_eq_airyKernel t x u 0
  rw [nqrAiryOp, sub_zero] at h
  rw [h, airyKernel,
    KPZFixedPoint.integral_mqrAiryIntegrand_eq_vertical t x (-u) (-0) c hc hcx]
  have hi (s : ℝ) : KPZFixedPoint.mqrVerticalIntegrand t x (-u) (-0) c s =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * klAiry t.val x u (c + s * Complex.I) := by
    unfold KPZFixedPoint.mqrVerticalIntegrand KPZFixedPoint.mqrContour klAiry
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI := Complex.I_ne_zero
    push_cast
    rw [show (-(u : ℂ) - -0) = -u by ring, neg_mul, ← sub_eq_add_neg]
    field_simp
  simp_rw [hi]
  rw [integral_const_mul, Complex.re_ofReal_mul]

/-- The Airy profile `nqrAiryProfile t x` is continuous. -/
theorem continuous_nqrAiryProfile (t : Ioi (0 : ℝ)) (x : ℝ) :
    Continuous (nqrAiryProfile t x) := by
  have h : nqrAiryProfile t x = fun u => airyKernel t x (-u) 0 := by
    funext u
    have := nqrAiryOp_eq_airyKernel t x u 0
    rwa [nqrAiryOp, sub_zero, neg_zero] at this
  rw [h]
  exact (KPZFixedPoint.packedFactors_airy_continuous t).comp
    (by fun_prop : Continuous fun u : ℝ => ((x, -u, 0) : ℝ × ℝ × ℝ))

end KPZIdentification.RBM.KernelLimit

end
