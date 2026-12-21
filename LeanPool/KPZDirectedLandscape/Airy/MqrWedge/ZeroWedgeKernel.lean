/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.MqrWedge.ZeroSite
public import LeanPool.KPZDirectedLandscape.Airy.Gram.Kernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
The first-hit product on the negative half-line becomes the Airy Gram integral
by reflection and positive dilation. Each free factor contributes one power
of the scale, and the change of variables contributes its reciprocal.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem zeroWedge_neg_preimage_Ioi :
    (fun z : ℝ => -z) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
  ext z
  exact neg_pos

private theorem zeroWedge_scaled_free_product
    (h_freeAiry_zeroSpace_eq : ∀ (r : Ioi (0 : ℝ)) (z v : ℝ),
      airyKernel r 0 z v = r.val ^ (-(1 / 3) : ℝ) *
        airyAi (r.val ^ (-(1 / 3) : ℝ) * (v - z)))
    (r : Ioi (0 : ℝ)) (v w z : ℝ) :
    let a := r.val ^ (-(1 / 3) : ℝ)
    airyKernel r 0 z v * airyKernel r 0 z w =
      a ^ 2 * (airyAi (a * v + a * (-z)) * airyAi (a * w + a * (-z))) := by
  let a := r.val ^ (-(1 / 3) : ℝ)
  change airyKernel r 0 z v * airyKernel r 0 z w = _
  rw [h_freeAiry_zeroSpace_eq r z v, h_freeAiry_zeroSpace_eq r z w]
  change (a * airyAi (a * (v - z))) * (a * airyAi (a * (w - z))) = _
  rw [show a * (v - z) = a * v + a * (-z) by ring,
    show a * (w - z) = a * w + a * (-z) by ring]
  ring

/-- The product integrated in the singleton kernel is absolutely integrable. -/
theorem integrableOn_freeAiry_zeroSpace_mul_of_inputs
    (h_freeAiry_zeroSpace_eq : ∀ (r : Ioi (0 : ℝ)) (z v : ℝ),
      airyKernel r 0 z v = r.val ^ (-(1 / 3) : ℝ) *
        airyAi (r.val ^ (-(1 / 3) : ℝ) * (v - z)))
    (r : Ioi (0 : ℝ)) (v w : ℝ) :
    IntegrableOn (fun z => airyKernel r 0 z v * airyKernel r 0 z w) (Iic (0 : ℝ)) := by
  let a := r.val ^ (-(1 / 3) : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos r.property _
  let F : ℝ → ℝ := fun u => airyAi (a * v + u) * airyAi (a * w + u)
  have hF : IntegrableOn F (Ioi (0 : ℝ)) := integrableOn_airyAi_mul (a * v) (a * w)
  have hscaled : IntegrableOn (fun t => a ^ 2 * F (a * t)) (Ioi (0 : ℝ)) := by
    apply Integrable.const_mul
    exact (integrableOn_Ioi_comp_mul_left_iff F 0 ha).2 (by simpa only [mul_zero] using hF)
  have hreflect := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg).2 hscaled
  rw [zeroWedge_neg_preimage_Ioi] at hreflect
  unfold IntegrableOn
  rw [← restrict_Iio_eq_restrict_Iic]
  exact hreflect.congr (Eventually.of_forall fun z =>
    (zeroWedge_scaled_free_product h_freeAiry_zeroSpace_eq r v w z).symm)

/-- The one-point zero-wedge kernel is the Airy Gram kernel at the duration scale. -/
theorem mqrExtendedKernel_zeroWedge_of_inputs
    (h_freeAiry_zeroSpace_eq : ∀ (r : Ioi (0 : ℝ)) (z v : ℝ),
      airyKernel r 0 z v = r.val ^ (-(1 / 3) : ℝ) *
        airyAi (r.val ^ (-(1 / 3) : ℝ) * (v - z)))
    (r : Ioi (0 : ℝ)) (v w : ℝ) :
    mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0)
        strictMono_zeroObservation (0, v) (0, w) =
      r.val ^ (-(1 / 3) : ℝ) *
        airyGramKernel (r.val ^ (-(1 / 3) : ℝ) * v) (r.val ^ (-(1 / 3) : ℝ) * w) := by
  let a := r.val ^ (-(1 / 3) : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos r.property _
  let F : ℝ → ℝ := fun u => airyAi (a * v + u) * airyAi (a * w + u)
  rw [mqrExtendedKernel_zeroWedge_eq_integral]
  change (∫ z in Iic (0 : ℝ), airyKernel r 0 z v * airyKernel r 0 z w) =
    a * airyGramKernel (a * v) (a * w)
  calc
    _ = ∫ z in Iio (0 : ℝ), a ^ 2 * F (a * (-z)) := by
      rw [restrict_Iio_eq_restrict_Iic]
      exact integral_congr_ae (Eventually.of_forall
        (zeroWedge_scaled_free_product h_freeAiry_zeroSpace_eq r v w))
    _ = ∫ t in Ioi (0 : ℝ), a ^ 2 * F (a * t) := by
      have hreflect := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        measurableEmbedding_neg (fun t => a ^ 2 * F (a * t)) (Ioi (0 : ℝ))
      rwa [zeroWedge_neg_preimage_Ioi] at hreflect
    _ = a * airyGramKernel (a * v) (a * w) := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi F 0 ha, mul_zero, smul_eq_mul]
      change a ^ 2 * (a⁻¹ * airyGramKernel (a * v) (a * w)) = _
      rw [← mul_assoc, pow_two, mul_assoc a a a⁻¹, mul_inv_cancel₀ ha.ne', mul_one]

end KPZDirectedLandscape.Airy

end
