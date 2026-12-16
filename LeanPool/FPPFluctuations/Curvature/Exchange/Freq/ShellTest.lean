/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.Main
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Generic
import LeanPool.FPPFluctuations.Curvature.Identity.One.Bounds

/-! The exchange shell-test frequency bound from the interval tail (pl:4956–4972). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
/-- **Lemma x:freq, conditional form** (pl:4956–4972; AUD-P4c P13). Given the interval tail `htail`
at
`c₁, u_*, ε, C_ε` (the tail clause of G1a X7's first conjunct; measurability and locality of
  `intervalZ`
are the landed deterministic `measurable_intervalZ` and `one_intervalZ_congr`): for every `δ₁,
  P₀ > 0` there is `Z`,
independent of `D`, such that with probability at least `1 − C n^{−P₀}` every pair of sites passes
`E_r` on at least a fraction `1 − δ₁` of `𝒟`. -/
theorem shellTest_freq_of_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (c₁ uStar ε Cε : ℝ) (hc₁ : 0 < c₁) (huStar : 0 < uStar) (huStar' : uStar ≤ 1 / 4)
    (hε : 0 < ε) (hε' : ε < 1) (hCε : 0 < Cε)
    (htail : ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀
        h : ℝ,
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω}
          ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) :
    ∀ lam : ℝ, 0 < lam → ∀ δ₁ P₀ : ℝ, 0 < δ₁ → 0 < P₀ → ∃ Z : ℝ, 1 ≤ Z ∧
    ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
    ∀ m : ℕ, respLayers (h₀ / 100) k ≤ m → m < 2 * respLayers (h₀ / 100) k →
      pairLaw F {z | ∃ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) m, ∃ ō ∈ siteSet h₀ (k ^
      20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
        δ₁ * (markRadii h₀ k).card < (((markRadii h₀ k).filter fun r =>
          z ∉ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r).card : ℝ)} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-P₀)) := by
  exact shellTest_freq_of_tail_of_inputs measure_frac_exceed_le one_intervalZ_congr
    F hU P hP μ hμ h₀ hh₀ hh₀' c₁ uStar ε Cε hc₁ huStar huStar' hε hε' hCε htail

end FPPCurvature
