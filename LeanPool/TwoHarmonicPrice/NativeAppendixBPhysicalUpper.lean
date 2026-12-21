/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeStationaryUpperAttainment

/-! Appendix B clock units, exact first correlation and arbitrary interior second-mode curve.
The physical witness records the stationary path and coefficients separately. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided Cells

theorem stationary_upper_original_targets {r E : ℝ} (hr : 0 < r) (hr4 : r < 4) (hE : 0 < E)
    (C₂ : ℝ → ℝ) (ht : Tendsto (fun m => (1 - C₂ m) / m) (𝓝[>] 0) (𝓝 r)) :
    ∀ᶠ m in 𝓝[>] (0 : ℝ),
      PhysicalWitness m (m * ((lowerFrontier r).toReal + E)) ((1 + m)⁻¹, C₂ m) := by
  have h₁ : Tendsto (fun m : ℝ => (1 - (1 + m)⁻¹) / m) (𝓝[>] 0) (𝓝 1) := by
    have hm : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h : Tendsto (fun m : ℝ => (1 + m)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add hm).inv₀ (by norm_num)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hp
    have hp' : 0 < m := hp
    have ht' : 0 < 1 + m := by linarith
    field_simp
    ring
  have hz : Tendsto (fun m => normalized m ((1 + m)⁻¹, C₂ m)) (𝓝[>] 0) (𝓝 (1, r)) :=
    h₁.prodMk_nhds ht
  rw [eventually_iff_seq_eventually]
  intro x hx
  have hxpos : ∀ᶠ k in atTop, 0 < x k := hx.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.1 hxpos
  let y := fun k => x (k + N)
  have hp (k : ℕ) : 0 < y k := hN _ (Nat.le_add_left _ _)
  have hy : Tendsto y atTop (𝓝[>] 0) := hx.comp (tendsto_add_atTop_nat N)
  have hit :=
    stationary_upper_sequence hr hr4 hE hp (hy.mono_right nhdsWithin_le_nhds)
      (fun k => ((1 + y k)⁻¹, C₂ (y k))) (hz.comp hy)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hit
  refine eventually_atTop.2 ⟨K + N, fun n hn => ?_⟩
  have h := hK (n - N) (by omega)
  simpa only [y, Nat.sub_add_cancel (show N ≤ n by omega)] using h

end C201.AppendixB.Selector.Common
