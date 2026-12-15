/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
import LeanPool.FPPFluctuations.Lattice.ScLargeLower
import LeanPool.FPPFluctuations.Lattice.ScLargeUpper
import LeanPool.FPPFluctuations.Lattice.ScWidth.Violator
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Large-parameter record exclusion

The one-sided estimates of SC-5 exclude failures at large tail parameters in
`scales.tex`, lines 306 and 354–355. Under a putative failure, the width
estimate supplies a common length and two smallness bounds for both tails.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

/-- At sufficiently large amplitude and tail parameter, a record satisfies the quarter-envelope
bound.
-/
theorem sc_large_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A → ScRecordTail P μ ρ n A →
      ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, X₀ ≤ x →
        P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨Xupper, εupper, nupper, hXupper, hεupper, hnupper, upper⟩ :=
    sc_large_upper_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨Xlower, εlower, nlower, hXlower, hεlower, _hnlower, lower⟩ :=
    sc_large_lower_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  let X₀ := max Xupper Xlower
  let n₀ := max nupper nlower
  have hn₀pos : 0 < (n₀ : ℝ) := by
    exact_mod_cast (show 0 < n₀ from (Nat.zero_lt_of_lt hnupper).trans_le (le_max_left _ _))
  let ε := min (min εupper εlower) (1 / (n₀ : ℝ))
  have hε : 0 < ε := lt_min (lt_min hεupper hεlower) (one_div_pos.mpr hn₀pos)
  have hεu : ε ≤ εupper := (min_le_left _ _).trans (min_le_left _ _)
  have hεl : ε ≤ εlower := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨A₁, hA₁, small⟩ :=
    sc_violator_small_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ' ε hε
  have hX₀ : 1 ≤ X₀ := hXupper.trans (le_max_left _ _)
  refine ⟨X₀, A₁, hX₀, hA₁, ?_⟩
  intro n A hn hA hrecord y hy x hx
  by_contra! hfail
  obtain ⟨hnε, hxε, _, hwε⟩ := small n A x y hn hA (hX₀.trans hx) hy hfail
  have hn₀n : n₀ ≤ n := by
    have hrecip := one_div_le_one_div_of_le hε (show ε ≤ 1 / (n₀ : ℝ) from min_le_right _ _)
    rw [one_div_div, div_one] at hrecip
    exact_mod_cast hrecip.trans hnε
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hεun := mul_le_mul_of_nonneg_right hεu hnnonneg
  have hεln := mul_le_mul_of_nonneg_right hεl hnnonneg
  have hupper := upper n A x y ((le_max_left _ _).trans hn₀n) (hA₁.trans hA)
    ((le_max_left _ _).trans hx) hy hrecord (hxε.trans hεun) (hwε.trans hεun)
  have hlower := lower n A x y ((le_max_right _ _).trans hn₀n) (hA₁.trans hA)
    ((le_max_right _ _).trans hx) hy hrecord (hxε.trans hεln) (hwε.trans hεln)
  let t := (y : ℝ) / n
  let q := envelopeB μ ρ (A * x) n t / 4
  let p := fun ω : Config 1 => (passageTime ω 0 (vtx n y) : ℝ)
  let m := n * slopeCost μ t
  have hsplit : {ω | q < |p ω - m|} = {ω | q < p ω - m} ∪ {ω | q < m - p ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, abs_eq_max_neg, neg_sub, lt_max_iff]
  apply hfail.not_ge
  change P {ω | q < |p ω - m|} ≤ ENNReal.ofReal (Real.exp (-x))
  rw [hsplit]
  calc
    _ ≤ P {ω | q < p ω - m} + P {ω | q < m - p ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-x) / 2) + ENNReal.ofReal (Real.exp (-x) / 2) :=
      add_le_add hupper hlower
    _ = _ := by
      have hhalf := div_nonneg (Real.exp_nonneg (-x)) (zero_le_two : (0 : ℝ) ≤ 2)
      rw [← ENNReal.ofReal_add hhalf hhalf, add_halves]

end FPPLattice

end
