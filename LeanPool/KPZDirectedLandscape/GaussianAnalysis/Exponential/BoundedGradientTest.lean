/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.BoundedGradientTest
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Bounded gradient test -/

@[expose] public section

/-!
# Bounded-gradient tests and second moments

The Lipschitz, linear-growth and centering steps used in Z,
`thm:multilevel-identity` and `eq:mollified-ibp`.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace GaussianAnalysis

/-- A bounded-gradient test is globally Lipschitz; the linear-growth step
in Z, `thm:multilevel-identity`. -/
theorem bounded_gradient_test_lipschitz {m : ℕ} (test : BoundedGradientTest m) :
    ∃ B : ℝ≥0, LipschitzWith B test.val := by
  obtain ⟨C, hC⟩ := test.property.2
  let B : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  -- The uniform differential bound controls differences along line segments.
  refine ⟨B, lipschitzWith_of_nnnorm_fderiv_le
    (test.property.1.differentiable one_ne_zero) ?_⟩
  intro u
  exact_mod_cast (hC u).trans (le_max_left C 0)

/-- A bounded-gradient test grows at most linearly from its value at zero;
Z, `thm:multilevel-identity`, and pinned ZH-E6 (11). -/
theorem bounded_gradient_test_linear_growth {m : ℕ} (test : BoundedGradientTest m) :
    ∃ B : ℝ≥0, ∀ v, |test.val v| ≤ |test.val 0| + (B : ℝ) * ‖v‖ := by
  obtain ⟨B, hLip⟩ := bounded_gradient_test_lipschitz test
  refine ⟨B, fun v => ?_⟩
  -- Compare with zero and add back the constant value of the test.
  have hd := hLip.dist_le_mul v 0
  simp only [Real.dist_eq, dist_zero_right] at hd
  have ha := abs_add_le (test.val v - test.val 0) (test.val 0)
  rw [sub_add_cancel] at ha
  linarith only [hd, ha]

/-- A bounded-gradient test preserves finite-dimensional `L²` integrability;
the moment step in Z, `thm:multilevel-identity` and `eq:mollified-ibp`. -/
theorem bounded_gradient_test_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ}
    (X : Ω → Fin m → ℝ) (hX : MemLp X 2 P) (test : BoundedGradientTest m) :
    MemLp (fun ω => test.val (X ω)) 2 P := by
  obtain ⟨B, hLip⟩ := bounded_gradient_test_lipschitz test
  -- Center the test so the Lipschitz composition vanishes at zero.
  have hcenter : LipschitzWith B (fun u => test.val u - test.val 0) := by
    intro u v
    simpa only [edist_sub_right] using hLip u v
  have ht := (hcenter.comp_memLp (sub_self _) hX).add
    (memLp_const (test.val 0) : MemLp (fun _ : Ω => test.val 0) 2 P)
  -- The probability-measure hypothesis makes the added constant square-integrable.
  exact ht.ae_eq (Eventually.of_forall fun _ => sub_add_cancel _ _)

end GaussianAnalysis
