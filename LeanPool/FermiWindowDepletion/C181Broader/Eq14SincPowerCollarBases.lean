/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eq14 Sinc Power Collar Bases -/

public section
noncomputable section
open Set Filter
open scoped Topology

namespace C181Broader

/-- For every actual positive dimensionless collar a, |sinc| has a uniform
strict gap outside [-a,a]. The bound uses strict sine loss on the compact
annulus and the literal 1/|x| bound beyond it. -/
theorem eq14_sinc_exterior_uniform_gap {a : ℝ} (ha : 0 < a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x : ℝ, a ≤ |x| → |Real.sinc x| ≤ ρ := by
  let A := max a 2
  have haA : a ≤ A := le_max_left _ _
  obtain ⟨s, hs, hsMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 haA)
    Real.continuous_sinc.abs.continuousOn
  have hNe : s ≠ 0 := (ha.trans_le hs.1).ne'
  have hStrict : |Real.sinc s| < 1 := by
    rw [Real.sinc_of_ne_zero hNe, abs_div, div_lt_iff₀ (abs_pos.mpr hNe), one_mul]
    exact Real.abs_sin_lt_abs hNe
  let ρ := max (1 / 2 : ℝ) |Real.sinc s|
  refine ⟨ρ, (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _), ?_, ?_⟩
  · exact max_lt (by norm_num) hStrict
  · intro x hx
    by_cases hA : |x| ≤ A
    · have hx' : |x| ∈ Icc a A := ⟨hx, hA⟩
      have hsx : Real.sinc |x| = Real.sinc x := by
        by_cases hPos : 0 ≤ x
        · rw [abs_of_nonneg hPos]
        · rw [abs_of_nonpos (le_of_not_ge hPos), Real.sinc_neg]
      have hSbound : abs (Real.sinc (abs x)) ≤ |Real.sinc s| := hsMax hx'
      rw [hsx] at hSbound
      exact hSbound.trans (le_max_right _ _)
    · have hx₂ : (2 : ℝ) ≤ |x| := (le_max_right a 2).trans (le_of_lt (lt_of_not_ge hA))
      have hxp : 0 < |x| := zero_lt_two.trans_le hx₂
      have hx0 : x ≠ 0 := abs_pos.mp hxp
      have hx' : |Real.sinc x| ≤ (1 / 2 : ℝ) := by
        rw [Real.sinc_of_ne_zero hx0, abs_div, div_le_iff₀ hxp]
        exact (Real.abs_sin_le_one x).trans (by linarith only [hx₂])
      exact hx'.trans (le_max_left _ _)

/-- Simultaneously choose an exterior sinc decay base and a strictly larger
base on a nonzero central interval. The strict ratio, rather than a claimed
uniform normalization, gives exponential normalized tail for its powers. -/
theorem eq14_sinc_core_exterior_bases {a : ℝ} (ha : 0 < a) :
    ∃ (ρ q r : ℝ), 0 < ρ ∧ ρ < q ∧ q < 1 ∧ 0 < r ∧
      (∀ x : ℝ, a ≤ |x| → |Real.sinc x| ≤ ρ) ∧
      ∀ x : ℝ, x ∈ Icc (-r) r → q ≤ Real.sinc x := by
  obtain ⟨ρ, hρ, hρ₁, hOut⟩ := eq14_sinc_exterior_uniform_gap ha
  let q := (ρ + 1) / 2
  have hρq : ρ < q := by dsimp [q]; linarith only [hρ₁]
  have hq : q < 1 := by dsimp [q]; linarith only [hρ₁]
  have hMem : {x : ℝ | q < Real.sinc x} ∈ 𝓝 0 := by
    exact Real.continuous_sinc.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by simpa only [Real.sinc_zero] using hq))
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.1 hMem
  refine ⟨ρ, q, ε / 2, hρ, hρq, hq, half_pos hε, hOut, ?_⟩
  intro x hx
  have hAbs : |x| ≤ ε / 2 := abs_le.2 hx
  have hBall' : x ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hAbs.trans_lt (half_lt_self hε)
  exact (show q < Real.sinc x from hBall hBall').le

/-- Pointwise one-dimensional exterior even-sinc-power envelope; the
retained two powers give the actual integrable Plancherel majorant. -/
theorem eq14_sinc_exterior_even_power_bound {a ρ : ℝ}
    (hOut : ∀ x : ℝ, a ≤ |x| → |Real.sinc x| ≤ ρ)
    (n : ℕ) {x : ℝ} (hx : a ≤ |x|) :
    (Real.sinc x)^(2 * n + 2) ≤ ρ^(2 * n) * (Real.sinc x)^2 := by
  have hb : (|Real.sinc x|^2)^n ≤ (ρ^2)^n :=
    pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) (hOut x hx) 2) n
  rw [sq_abs, ← pow_mul, ← pow_mul] at hb
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end C181Broader
