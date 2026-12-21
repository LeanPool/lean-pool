/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.TranslationPhase
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.AnchorIntegral
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.KernelIdentity

/-! Joint translation invariance of the finite-wedge MQR CDF. -/

public section

namespace KPZDirectedLandscape.KPZFixedPoint

theorem mqrCdf_translate {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (x : ℝ) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    mqrCdf h r ξ hξ b =
      mqrCdf (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h) r (fun i => ξ i - x)
        (fun _ _ hij => sub_lt_sub_right (hξ hij) x) b :=
  mqrCdf_translate_of_inputs integrable_wedgeTransform_prod
    mqrExtendedKernel_eq_wedgeScatterKernel h r x ξ hξ b

end KPZDirectedLandscape.KPZFixedPoint
