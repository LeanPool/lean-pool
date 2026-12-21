/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Probability.GaussianAbsoluteMoments

/-! # Brownian increment moment -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal


/-- The fourth increment moment of the Brownian finite laws is bounded by the
squared time distance, as used in the continuous-law construction (Krätschmer–Urusov, Proposition 2.1). -/
theorem brownian_projectiveFamily_fourth_moment_le :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℝ≥0,
      (∫⁻ w, ENNReal.ofReal (abs (w ⟨u, by simp⟩ - w ⟨v, by simp⟩)^4)
        ∂(BrownianReal.projectiveFamily ({u,v} : Finset ℝ≥0))) ≤
        ENNReal.ofReal (C * dist u v ^ (2 : ℕ)) := by
  -- Use one Gaussian moment constant for every pair of times.
  obtain ⟨C, hC, hmom⟩ :=
    GaussianAnalysis.gaussianReal_abs_rpow_moment_le 4 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro u v
  have hint : Integrable (fun x : ℝ => |x| ^ (4 : ℕ))
      (gaussianReal 0 (nndist u v)) := by
    simpa only [Real.rpow_ofNat] using (hmom 0 (nndist u v)).1
  have hbound : (∫ x : ℝ, |x| ^ (4 : ℕ) ∂gaussianReal 0 (nndist u v)) ≤
      C * dist u v ^ (2 : ℕ) := by
    simpa only [show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_ofNat,
      abs_zero, zero_pow (by decide : (4 : ℕ) ≠ 0), add_zero,
      coe_nndist] using (hmom 0 (nndist u v)).2
  -- Transfer the increment through its Gaussian pushforward, including equal times.
  have hmap := BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily
    ({u,v} : Finset ℝ≥0) ⟨u, by simp⟩ ⟨v, by simp⟩
  rw [hmap.lintegral_comp (by fun_prop :
    Measurable (fun x : ℝ => ENNReal.ofReal (|x| ^ (4 : ℕ))))]
  -- Convert the finite nonnegative Gaussian integral to the lower integral.
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun x => pow_nonneg (abs_nonneg x) 4))]
  exact ENNReal.ofReal_le_ofReal hbound

end PathLaws
