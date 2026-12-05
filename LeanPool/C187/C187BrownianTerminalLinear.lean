/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianTerminalSub

/-! Addition and scalar multiplication of real terminal data for the exact path integral. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μB" => configBrownianMeasure L
local notation "μX" => (volume : Measure X)

/-- The exact positive-time path value preserves addition on real square-integrable
terminals when the path weight has finite second moment. -/
theorem continuousConfigBrownianFeynmanKacValue_add_terminal
    {T : ℝ} (hT : 0 < T) (a : X) {V F G : X → ℝ} (hV : Measurable V)
    (hF : MemLp F 2 μX) (hG : MemLp G 2 μX)
    (hweight : (∫⁻ ω, ENNReal.ofReal
      ((Real.exp (-continuousConfigBrownianAction a T V ω)) ^ 2) ∂μB) ≠ ∞) :
    continuousConfigBrownianFeynmanKacValue a T V (F + G) =
      continuousConfigBrownianFeynmanKacValue a T V F +
      continuousConfigBrownianFeynmanKacValue a T V G := by
  have hFi := integrable_continuousConfigBrownianFeynmanKac_terminal hT a hV hF hweight
  have hGi := integrable_continuousConfigBrownianFeynmanKac_terminal hT a hV hG hweight
  simp_rw [continuousConfigBrownianFeynmanKacValue, Pi.add_apply, mul_add]
  exact integral_add hFi hGi

/-- Scalar multiplication commutes with the real Bochner path value. -/
theorem continuousConfigBrownianFeynmanKacValue_smul_terminal
    (a : X) (T : ℝ) (V F : X → ℝ) (c : ℝ) :
    continuousConfigBrownianFeynmanKacValue a T V (c • F) =
      c * continuousConfigBrownianFeynmanKacValue a T V F := by
  let W (ω : Ω) := Real.exp (-continuousConfigBrownianAction a T V ω)
  let Y (ω : Ω) := F (continuousConfigBrownian a T.toNNReal ω)
  change (∫ ω, W ω * (c * Y ω) ∂μB) = c * ∫ ω, W ω * Y ω ∂μB
  calc
    _ = ∫ ω, c * (W ω * Y ω) ∂μB :=
      integral_congr_ae (ae_of_all μB fun ω => mul_left_comm (W ω) c (Y ω))
    _ = _ := integral_const_mul _ _

end C187.PassB
