/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.ExtendFrom

/-! Analytic detail of the Melnikov density, source §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. -/

@[expose] public section

noncomputable section
open Set Filter
open MeasureTheory
open scoped Topology
namespace Hilbert16.Analysis

/-- Finite endpoint limits give an integrable continuous interior density.
Extend continuously to the compact closed interval and restrict its integral. -/
theorem integrableOn_Ioo_of_endpointLimits (h : ℝ → ℝ)
    (hc : ContinuousOn h (Ioo (0 : ℝ) 1))
    (h0 : Tendsto h (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun r ↦ h (1 - r)) (𝓝[>] 0) (𝓝 0)) :
    IntegrableOn h (Ioo (0 : ℝ) 1) := by
  have h1' : Tendsto h (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_id.mono_left nhdsWithin_le_nhds :
            Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1))
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_pos.mpr (show r < 1 from hr)
    simpa only [Function.comp_def, sub_sub_cancel] using h1.comp ht
  have he := continuousOn_Icc_extendFrom_Ioo hc h0 h1'
  apply ((he.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
  · intro r hr
    exact extendFrom_eq (subset_closure hr) (hc r hr)
  · exact measurableSet_Ioo

end Hilbert16.Analysis
