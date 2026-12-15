/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.C109Prime31SurvivorR

/-!
C109 / C109-review-026 DRE21: same-model second chart-coordinate recovery.
The source Closure's prime_forces_v is isolated here after accepted u/r.
The exact source Recovery lambda/mu evaluations discharge the lambda guard
only at the already isolated u. No branch, rational-competitor, lambda,
or compatible-model-existence premise is assumed.
-/

@[expose] public section

namespace C109DRE21.Prime31Closure
open Polynomial
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.PhysicalFirstElimination
open C109DRE20.PhysicalSecondElimination
open C109DRE21.Prime31Data C109DRE21.Prime31Rows
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Literal source lambda evaluation, at the accepted isolated coordinate. -/
theorem survivor_lambda_value :
    (sourceLambda primeData x0 q0 z0 (sourceRecoveredR primeData x0)).eval
      (-609/11338 : ℝ) =
      (303635502921084055950769695/1541549666860753212730459818594319616 : ℝ) := by
  rw [lambda_source]
  norm_num [lam0, poly]

/-- Literal source mu evaluation, in the same source orientation. -/
theorem survivor_mu_value :
    (sourceMu primeData x0 q0 z0 (sourceRecoveredR primeData x0)).eval
      (-609/11338 : ℝ) =
      (-8032685262462541162718775/1541549666860753212730459818594319616 : ℝ) := by
  rw [mu_source]
  norm_num [mu0, poly]

/-- The recovery guard is checked at the survivor, never assumed of a model. -/
theorem survivor_lambda_ne :
    (sourceLambda primeData x0 q0 z0 (sourceRecoveredR primeData x0)).eval
      (-609/11338 : ℝ) ≠ 0 := by
  rw [survivor_lambda_value]
  norm_num

/-- Every SAME actual compatible physical model has the source-oriented v.
This is physicalH m 3 / physicalH m 0; no physical existence is inferred. -/
theorem prime_forces_v (m : PhysicalTwoPort n E)
    (hc : Compatible31 PRIME31 m) : physicalV m = (5/189 : ℝ) := by
  have hn := prime_numerator_at_survivor m hc
  have hr : physicalR m = sourceRecoveredR primeData x0 :=
    (prime_forces_r m hc).trans r0_exact.symm
  have h := physical_sourceLambdaMu_zero PRIME31 m hc prime_nonflat
    (all_signal_guards 0) x0 q0 z0 (m.B 0 3) hn
  rw [hr, prime_forces_u m hc] at h
  have hv : physicalV m =
      -(sourceMu primeData x0 q0 z0 (sourceRecoveredR primeData x0)).eval
        (-609/11338 : ℝ) /
      (sourceLambda primeData x0 q0 z0 (sourceRecoveredR primeData x0)).eval
        (-609/11338 : ℝ) := by
    apply (eq_div_iff survivor_lambda_ne).2
    nlinarith [h]
  rw [hv, survivor_mu_value, survivor_lambda_value]
  norm_num

end
end C109DRE21.Prime31Closure
