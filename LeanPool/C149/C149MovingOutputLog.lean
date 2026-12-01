/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41OutputLog

/-! A moving-model consequence of the uniform quantitative output-log estimate.

The rates, spectral frame and congruence may change at every index. The conclusion
approximates the moving finite layer operator without asserting a limit of that operator or
a general all-pairs physical entropy theorem. -/

@[expose] public section



noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingOutputLog
open C149.DRE41.OutputLog

variable {n : ℕ}

/-- The accepted estimate is uniform over all rates and spectral frames.
Each rate list is ordered separately; its entries and eigenvectors need
not be fixed, converge or vary continuously with T. Nonnegative or bounded
rates are not required by this logarithmic approximation. -/
theorem moving_normalized_log_error
    (rho : ℝ → Fin (n + 1) → ℝ)
    (E : ℝ → Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hrho : ∀ T : ℝ, 0 < T → Antitone (rho T))
    (hV : ∀ T : ℝ, 0 < T → IsUnit (V T))
    (hlo : ∀ T : ℝ, 0 < T →
      a • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) ≤ (V T)ᴴ * V T)
    (hhi : ∀ T : ℝ, 0 < T →
      (V T)ᴴ * V T ≤ b • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
    (T : ℝ) (hT : 0 < T) :
    ‖(-(T⁻¹)) • CFC.log (exponentialModel (rho T) (E T) (V T) T) -
      rateLayerOperator (rho T) (E T) (V T)‖ ≤
      max |Real.log a| |Real.log b| / T := by
  exact fixed_exponent_normalized_log_error (rho T) (hrho T hT)
    (E T) (V T) (hV T hT) a b ha hb (hlo T hT) (hhi T hT) T hT

/-- Along an arbitrary real-indexed moving family, the normalized logarithm
and its own moving finite layer operator have vanishing norm difference.
This assumes no convergence of the layer operator. -/
theorem moving_normalized_log_error_tendsto_zero
    (rho : ℝ → Fin (n + 1) → ℝ)
    (E : ℝ → Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hrho : ∀ T : ℝ, 0 < T → Antitone (rho T))
    (hV : ∀ T : ℝ, 0 < T → IsUnit (V T))
    (hlo : ∀ T : ℝ, 0 < T →
      a • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) ≤ (V T)ᴴ * V T)
    (hhi : ∀ T : ℝ, 0 < T →
      (V T)ᴴ * V T ≤ b • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) :
    Tendsto (fun T : ℝ =>
      ‖(-(T⁻¹)) • CFC.log (exponentialModel (rho T) (E T) (V T) T) -
        rateLayerOperator (rho T) (E T) (V T)‖) atTop (𝓝 0) := by
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖(-(T⁻¹)) • CFC.log (exponentialModel (rho T) (E T) (V T) T) -
        rateLayerOperator (rho T) (E T) (V T)‖ ≤
        max |Real.log a| |Real.log b| / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact moving_normalized_log_error rho E V a b ha hb hrho hV hlo hhi T hT
  have hconstant : Tendsto (fun T : ℝ => max |Real.log a| |Real.log b| / T)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).const_mul
        (max |Real.log a| |Real.log b|)
  exact squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) hbound hconstant

/-- A genuinely sequential version: arbitrary data at each k and any
positive time scale tending to infinity. No interpolating moving family is
needed, and no output limit is assumed. -/
theorem moving_sequence_normalized_log_error_tendsto_zero
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (rho : ℕ → Fin (n + 1) → ℝ)
    (E : ℕ → Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hrho : ∀ k : ℕ, Antitone (rho k))
    (hV : ∀ k : ℕ, IsUnit (V k))
    (hlo : ∀ k : ℕ,
      a • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) ≤ (V k)ᴴ * V k)
    (hhi : ∀ k : ℕ,
      (V k)ᴴ * V k ≤ b • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) :
    Tendsto (fun k : ℕ =>
      ‖(-((time k)⁻¹)) • CFC.log (exponentialModel (rho k) (E k) (V k) (time k)) -
        rateLayerOperator (rho k) (E k) (V k)‖) atTop (𝓝 0) := by
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖(-((time k)⁻¹)) • CFC.log (exponentialModel (rho k) (E k) (V k) (time k)) -
        rateLayerOperator (rho k) (E k) (V k)‖ ≤
        max |Real.log a| |Real.log b| / time k := by
    filter_upwards [htime.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact fixed_exponent_normalized_log_error (rho k) (hrho k) (E k) (V k)
      (hV k) a b ha hb (hlo k) (hhi k) (time k) hk
  have hconstant : Tendsto
      (fun k : ℕ => max |Real.log a| |Real.log b| / time k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).comp
        htime).const_mul (max |Real.log a| |Real.log b|)
  exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) hbound hconstant


end C149.DRE44.MovingOutputLog
