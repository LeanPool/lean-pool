/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianEndpointBound
public import LeanPool.C187.C187FreeEndpoint

/-! The positive-time endpoint bound for the actual continuous configuration path. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μB" => configBrownianMeasure L
local notation "μX" => (volume : Measure X)

/-- The native endpoint pulls any real Lebesgue (L^2) representative back to
path (L^2), with the square root of the exact free density peak as its bound. -/
theorem continuousConfigBrownian_endpoint_memLp_and_size {T : ℝ} (hT : 0 < T)
    (a : X) {F : X → ℝ} (hF : MemLp F 2 μX) :
    MemLp (fun ω => F (continuousConfigBrownian a T.toNNReal ω)) 2 μB ∧
      C187.realL2Size μB (fun ω => F (continuousConfigBrownian a T.toNNReal ω)) ≤
        Real.sqrt (((2 : ℝ) * Real.pi * T)⁻¹ ^ L) * ‖hF.toLp F‖ := by
  let E : Ω → X := continuousConfigBrownian a T.toNNReal
  let D : ℝ := ((2 : ℝ) * Real.pi * T)⁻¹ ^ L
  have hD : 0 ≤ D := pow_nonneg (inv_nonneg.mpr (by positivity)) _
  have hE : Measurable E :=
    (measurable_continuousConfigBrownian a).comp (measurable_const.prodMk measurable_id)
  have hdom : (μB).map E ≤ ENNReal.ofReal D • μX :=
    continuousConfigBrownian_endpoint_le_peak hT a
  have habs : (μB).map E ≪ μX :=
    hdom.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  have hEq : (fun ω => hF.toLp F (E ω)) =ᵐ[μB] (fun ω => F (E ω)) :=
    ae_eq_comp hE.aemeasurable (habs.ae_eq (MemLp.coeFn_toLp hF))
  have hBound := C187.endpoint_l2_of_density_bound μB μX E hE.aemeasurable
    (configFreeDensity T a) hD (ae_of_all _ (configFreeDensity_le_peak hT a))
    (continuousConfigBrownian_hasDensity a hT).map_eq (hF.toLp F)
  refine ⟨(memLp_congr_ae hEq).1 hBound.1, ?_⟩
  have hSize : C187.realL2Size μB (fun ω => hF.toLp F (E ω)) =
      C187.realL2Size μB (fun ω => F (E ω)) := by
    unfold C187.realL2Size
    apply congrArg Real.sqrt
    exact integral_congr_ae (hEq.mono fun _ h => congrArg (fun v : ℝ => ‖v‖ ^ 2) h)
  calc
    _ = C187.realL2Size μB (fun ω => hF.toLp F (E ω)) := hSize.symm
    _ ≤ _ := hBound.2

end C187.PassB
