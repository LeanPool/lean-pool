/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-! Analytic detail of the Melnikov density, source §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Analysis

/-- A simple zero contributes two powers and the clock removes one power.
This is the product-of-limits calculation in the source endpoint estimate. -/
theorem weightedSimpleZero_limit (w q J v : ℝ → ℝ) (β L V q' : ℝ)
    (hq : HasDerivAt q q' 0) (hq0 : q 0 = 0) (hJ : ContinuousAt J 0)
    (hw : Tendsto (fun r ↦ w r / r ^ β) (𝓝[>] 0) (𝓝 L))
    (hv : Tendsto (fun r ↦ r * v r) (𝓝[>] 0) (𝓝 V)) :
    Tendsto (fun r ↦ w r * q r ^ 2 * J r * v r / r ^ (β + 1))
      (𝓝[>] 0) (𝓝 (L * q' ^ 2 * J 0 * V)) := by
  have hq' : Tendsto (fun r ↦ q r / r) (𝓝[>] 0) (𝓝 q') := by
    simpa [hq0, div_eq_mul_inv, mul_comm] using hq.tendsto_slope_zero_right
  have H := ((hw.mul (hq'.pow 2)).mul (hJ.tendsto.mono_left nhdsWithin_le_nhds)).mul hv
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  rw [Real.rpow_add hr0, Real.rpow_one]
  field_simp

end Hilbert16.Analysis
