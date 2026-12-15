/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LeftRightNhds

/-! Positive two-sided power bounds from a right-sided Theta comparison.
Source: the endpoint density comparison in §2.3, line 249. -/

@[expose] public section

open Set Filter Asymptotics
open scoped Topology

namespace Hilbert16.Melnikov

/-- A nonnegative function comparable to a real power has explicit positive upper
and lower constants on one right interval.
Source: §2.3, line 249; DAG `G06_PositiveThetaBounds`.
Proof: take positive Big-O constants in both directions, remove the norms using
nonnegativity, invert the reverse constant, and shrink the common right neighborhood
to an interval of radius less than one. No continuity or exponent sign is needed. -/
theorem positiveThetaBounds (f : ℝ → ℝ) (β : ℝ)
    (hf : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ f r)
    (hΘ : f =Θ[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ β)) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧
      ∀ r ∈ Ioo 0 δ, c * r ^ β ≤ f r ∧ f r ≤ C * r ^ β := by
  obtain ⟨C, hC, hupper⟩ := hΘ.1.exists_pos
  obtain ⟨K, hK, hlower⟩ := hΘ.2.exists_pos
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      K⁻¹ * r ^ β ≤ f r ∧ f r ≤ C * r ^ β := by
    filter_upwards [hupper.bound, hlower.bound, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)]
      with r hu hl hr
    have hp : 0 ≤ r ^ β := Real.rpow_nonneg hr.1.le _
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf r hr), abs_of_nonneg hp] at hu hl
    exact ⟨(inv_mul_le_iff₀ hK).mpr hl, hu⟩
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨K⁻¹, C, min ε (1 / 2), inv_pos.mpr hK, hC,
    lt_min hε (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro r hr
  exact hεsub ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩

end Hilbert16.Melnikov
