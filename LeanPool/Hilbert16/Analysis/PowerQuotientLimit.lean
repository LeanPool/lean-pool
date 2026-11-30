/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Analytic detail of the Melnikov density, source §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Analysis

/-- A positive power quotient limit implies a zero endpoint limit. -/
theorem tendsto_zero_of_powerQuotient (h : ℝ → ℝ) (p L : ℝ) (hp : 0 < p)
    (hlim : Tendsto (fun r ↦ h r / r ^ p) (𝓝[>] 0) (𝓝 L)) :
    Tendsto h (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ ↦ r ^ p) (𝓝[>] 0) (𝓝 0) := by
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hp
  have H := hlim.mul ht
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hr _))

end Hilbert16.Analysis
