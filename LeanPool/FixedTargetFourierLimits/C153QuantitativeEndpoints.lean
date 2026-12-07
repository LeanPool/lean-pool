/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153MinimumMemory
public import LeanPool.FixedTargetFourierLimits.C153PreparedClockBound

/-! The exact finite and asymptotic noisy-shift lower bounds in Theorem 2. -/

@[expose] public section

open Asymptotics Filter
open scoped Topology ENNReal
open C153.FiniteSampleCH C153.FourierTV C153.NoisyTargetPMF C153.PhysicalTimeK

namespace C153.Memory

/-- The literal Appendix A rate-independent positive lower bound holds at
some time in the first `q` physical samples, with one arbitrary preparation. -/
theorem noisy_shift_explicit_finite_floor {q R : ℕ} (model : Model q R)
    (D : ℝ) (hq : 0 < q) (hR : 0 < R) (hD : 0 < D) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ q ∧
      witnessError R D (witnessProduct R q) q ≤
        tvDistance (physicalTimeLaw model n) (noisyShiftLaw D hD.le n) := by
  rw [witnessError_eq_finiteWitnessError hR D]
  exact C153.FiniteTVWitness.finite_tv_floor model D hq hR hD.le

/-- The same certificate is positive and has the exact leading logarithmic
coefficient in Eq. (10), at fixed positive range and diffusion. -/
theorem noisy_shift_certificate_asymptotics {R : ℕ} (hR : 0 < R)
    {D : ℝ} (hD : 0 < D) :
    (∀ q : ℕ, 0 < q → 0 < witnessError R D (witnessProduct R q) q) ∧
      (fun q : ℕ => Real.log (witnessError R D (witnessProduct R q) q)⁻¹ -
        4 * (R : ℝ) * (q : ℝ) ^ 2 * Real.log q)
        =O[atTop] (fun q : ℕ => (q : ℝ) ^ 2) := by
  refine ⟨?_, literal_error_log_expansion hR hD⟩
  intro q hq
  rw [witnessError_eq_finiteWitnessError hR D]
  exact C153.FiniteTVWitness.finiteWitnessError_pos hq hR D hD.le

end C153.Memory
