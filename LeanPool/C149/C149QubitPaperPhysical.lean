/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitPaperScalar
public import LeanPool.C149.C149DRE46ClosedCurveInterval

/-! C149 current manuscript-facing physical interface. The actual supported
full coherent exact/budget profile converges to the existing literal H on[0,1].
The scalar curved identity is proved independently, then joined here. The
zero-input endpoint retains eventual nonnegative requested input. No general
parameter, faithful-only-profile, later branch or all-rank equality is asserted. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.QubitPaperPhysical
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.FixedAnchorSupport
open C149.DRE44.AnchorPhysicalLimit
open C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper
open C149.DRE46Scalar
open C149.DRE46SameWitness.ParametricPhysicalCurve

/-- The fixed-control physical curve through input one, in the paper's literal
H notation and its unchanged supported exact/budget domain. -/
theorem physical_profile_literalH_tendsto
    (xi : ℝ) (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (H xi)) := by
  by_cases hi : xi ≤ (16/25:ℝ)
  · exact C149.DRE40EarlyB.PhysicalLimit.physical_profile_initial_literalH_tendsto
      xi hxi0 hi mode sigma0 sigma1 hkappa hK hnoise x hx0 hx
  · have hilo : (16/25:ℝ) ≤ xi := le_of_lt (lt_of_not_ge hi)
    by_cases ha : xi ≤ (24/25:ℝ)
    · exact C149.DRE40LambdaA.PhysicalLimit.physical_profile_lambda_a_literalH_tendsto
        xi hilo ha mode sigma0 sigma1 hkappa hK hnoise x hx0 hx
    · have hac : (24/25:ℝ) ≤ xi := le_of_lt (lt_of_not_ge ha)
      obtain ⟨v,hv,hCv,hFin,_⟩ :=
        C149.DRE46SameWitness.ClosedCurveInterval.physical_profile_closed_curve_interval
          xi ⟨hac,hxi1⟩ mode sigma0 sigma1 hkappa hK hnoise x hx
      have hH : H xi = Y v := by
        rw [← hCv]
        exact C149.QubitPaperScalar.H_at_capacity v hv
      rw [hH]
      exact hFin

/-- The same physical value and full supported domain in repeated-helper-one
coordinates; neither cost nor preparation is changed by transport. -/
theorem repeatedHelper_profile_literalH_tendsto
    (xi : ℝ) (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (H xi)) := by
  apply (physical_profile_literalH_tendsto xi hxi0 hxi1 mode sigma0 sigma1
    hkappa hK hnoise x hx0 hx).congr'
  filter_upwards [sourceNoise_qubit_profile_eventually_eq
    (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
  rw [hT]

/-- On the positive-input part of the interval, the input-ratio limit itself
supplies eventual nonnegativity; there is no redundant domain hypothesis. -/
theorem physical_profile_positive_literalH_tendsto
    (xi : ℝ) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (H xi)) := by
  have hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_order.mp hx).1 0 hxi0] with T hT hxT
    exact le_of_lt ((div_pos_iff_of_pos_right hT).mp hxT)
  exact physical_profile_literalH_tendsto xi hxi0.le hxi1 mode sigma0 sigma1
    hkappa hK hnoise x hx0 hx

end C149.QubitPaperPhysical
