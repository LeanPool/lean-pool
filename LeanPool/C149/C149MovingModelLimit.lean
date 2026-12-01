/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingOutputLog
public import LeanPool.C149.C149RateLayerContinuity

/-! C149 / DRE44 moving finite spectral model limit. The output limit is
proved from convergence of the rates, full frames and invertible congruences,
not assumed. Physical pair feasibility, input cost and entropy transfer are
separate interfaces. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingModelLimit
open C149.DRE41.OutputLog
open C149.DRE44.MovingOutputLog C149.DRE44.RateLayerContinuity
variable {n : ℕ}

/-- Normalized logarithm limit for an arbitrary moving spectral model along
any diverging time sequence. Rates can tie, split or vanish. Each frame is
chosen independently before taking the assumed convergent subsequence. -/
theorem moving_normalized_log_tendsto
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (rho : ℕ → Fin (n + 1) → ℝ) (rhoInf : Fin (n + 1) → ℝ)
    (E : ℕ → Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (EInf : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (VInf : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hrho : ∀ k, Antitone (rho k)) (hrhoInf : Antitone rhoInf)
    (hV : ∀ k, IsUnit (V k)) (hVInf : IsUnit VInf)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ k, a • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ≤ (V k)ᴴ * V k)
    (hhi : ∀ k, (V k)ᴴ * V k ≤ b • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (hrhoLim : Tendsto rho atTop (𝓝 rhoInf))
    (hELim : Tendsto (fun k => (E k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      atTop (𝓝 (EInf : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)))
    (hVLim : Tendsto V atTop (𝓝 VInf)) :
    Tendsto (fun k => (-((time k)⁻¹)) •
      CFC.log (exponentialModel (rho k) (E k) (V k) (time k)))
      atTop (𝓝 (rateLayerOperator rhoInf EInf VInf)) := by
  have hk := rateLayerOperator_tendsto rho rhoInf E EInf V VInf
    hrho hrhoInf hV hVInf hrhoLim hELim hVLim
  have herr := moving_sequence_normalized_log_error_tendsto_zero
    time htime rho E V a b ha hb hrho hV hlo hhi
  apply hk.congr_dist
  simpa only [dist_eq_norm, norm_sub_rev] using herr

/-- The normalized cross-entropy coefficient also converges for a moving
comparison. This uses ordinary trace continuity and retains all coherences;
no positivity, comparison diagonalization or output coefficient is assumed. -/
theorem moving_normalized_log_trace_tendsto
    (time : ℕ → ℝ)
    (rho : ℕ → Fin (n + 1) → ℝ)
    (E : ℕ → Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V R : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (KInf RInf : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hlog : Tendsto (fun k => (-((time k)⁻¹)) •
      CFC.log (exponentialModel (rho k) (E k) (V k) (time k))) atTop (𝓝 KInf))
    (hR : Tendsto R atTop (𝓝 RInf)) :
    Tendsto (fun k => C003B.BlockGap.rTr
      (R k * ((-((time k)⁻¹)) • CFC.log
        (exponentialModel (rho k) (E k) (V k) (time k)))))
      atTop (𝓝 (C003B.BlockGap.rTr (RInf*KInf))) := by
  have hm := hR.mul hlog
  have hc : Continuous (C003B.BlockGap.rTr :
      Matrix (Fin (n+1)) (Fin (n+1)) ℂ → ℝ) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact (hc.tendsto (RInf*KInf)).comp hm

end C149.DRE44.MovingModelLimit
