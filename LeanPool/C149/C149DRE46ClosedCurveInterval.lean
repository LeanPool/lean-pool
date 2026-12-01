/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46ParametricPhysicalCurve
public import LeanPool.C149.C149DRE46CapacityRange
public import LeanPool.C149.C149DRE40LambdaAPhysicalLimit

/-! Actual fixed-control curved physical profile on the closed input interval
[24/25,1]. The interior uses the strict capacity-range witness and the actual
parametric physical equality. The endpoint uses the already verified affine
physical branch and an exact Y(d) evaluation, never interior SQ at d.
Both supported exact/budget input modes and the same SourceNoise family are
preserved. Arbitrary real input paths need only x(T)/T -> xi; eventual
nonnegative input is derived from positive xi for the affine endpoint.
No global scalar H evaluation, later branch, all-parameter or derivative
claim is made. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE46SameWitness.ClosedCurveInterval
open C149.DRE46Scalar
open C149.DRE46SameWitness.ParametricPhysicalCurve
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.AnchorPhysicalLimit
open C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper

/-- Exact agreement of the parametric endpoint with the affine physical value. -/
theorem Y_at_d : Y d = (3/4:ℝ)*(24/25)+108/2275 := by
  norm_num [Y,B,a,mcap,d]

private theorem eventual_input_nonneg
    (xi : ℝ) (hxi : 0 < xi) (x : ℝ → ℝ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∀ᶠ T : ℝ in atTop, 0≤x T := by
  have hratio := (tendsto_order.mp hx).1 0 hxi
  filter_upwards [hratio,eventually_gt_atTop (0:ℝ)] with T hr hT
  have hp := mul_pos hr hT
  have he : x T/T*T=x T := by field_simp [ne_of_gt hT]
  rw [he] at hp
  exact hp.le

/-- The actual Fin2 physical limit at every closed capacity parameter.
The v=d proof is the accepted affine endpoint, separately from interior SQ. -/
theorem physical_profile_closed_capacity_tendsto
    (v : ℝ) (hv : v ∈ Set.Icc d z1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (Y v)) := by
  rcases lt_or_eq_of_le hv.1 with hvi|hvd
  · exact physical_profile_curve_tendsto v hvi hv.2 mode sigma0 sigma1
      hkappa hK hnoise x hx
  · subst v
    have hxd : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (24/25:ℝ)) := by
      simpa only [C_at_d] using hx
    have hx0 := eventual_input_nonneg (24/25) (by norm_num) x hxd
    rw [Y_at_d]
    exact C149.DRE40LambdaA.PhysicalLimit.physical_profile_lambda_a_tendsto
      (24/25) (by norm_num) le_rfl mode sigma0 sigma1 hkappa hK hnoise x hx0 hxd

/-- The same actual closed-parameter convergence in EReal. -/
theorem physical_profile_closed_capacity_tendsto_ereal
    (v : ℝ) (hv : v ∈ Set.Icc d z1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Tendsto
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop
      (𝓝 (Y v:EReal)) :=
  EReal.tendsto_coe.mpr
    (physical_profile_closed_capacity_tendsto v hv mode sigma0 sigma1
      hkappa hK hnoise x hx)

/-- The unchanged exact/budget domain in repeatedHelper1 coordinates gives
the identical closed-parameter physical profile limit. -/
theorem repeatedHelper_profile_closed_capacity_tendsto
    (v : ℝ) (hv : v ∈ Set.Icc d z1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (Y v)) := by
  apply (physical_profile_closed_capacity_tendsto v hv mode sigma0 sigma1
    hkappa hK hnoise x hx).congr'
  filter_upwards [sourceNoise_qubit_profile_eventually_eq
    (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
  rw [hT]

/-- Every xi in [24/25,1] is covered by an actual parametric curved physical
limit, simultaneously in Fin2 and repeatedHelper1 coordinates. For xi>24/25
the capacity witness lies in d<v<=z1; xi=24/25 is handled by v=d. -/
theorem physical_profile_closed_curve_interval
    (xi : ℝ) (hxi : xi ∈ Set.Icc (24 / 25 : ℝ) 1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ v ∈ Set.Icc d z1, C v=xi ∧
      Tendsto
        (fun T => noisyProfile (sigma0 T) (sigma1 T)
          (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (Y v)) ∧
      Tendsto
        (fun T => noisyProfile (sigma0 T) (sigma1 T)
          (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (Y v)) := by
  obtain ⟨v,hv,hCv⟩ : ∃ v ∈ Set.Icc d z1, C v=xi := by
    by_cases he : xi=(24/25:ℝ)
    · refine ⟨d,⟨le_rfl,?_⟩,?_⟩
      · have hz := z1_bounds.1
        dsimp [d]
        linarith
      · rw [C_at_d,he]
    · have hstrict : (24/25:ℝ)<xi := lt_of_le_of_ne hxi.1 (Ne.symm he)
      obtain ⟨v,hv,hCv⟩ := capacity_range_strict xi hstrict hxi.2
      exact ⟨v,⟨hv.1.le,hv.2⟩,hCv⟩
  have hxv : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v)) := by
    simpa only [hCv] using hx
  exact ⟨v,hv,hCv,
    physical_profile_closed_capacity_tendsto v hv mode sigma0 sigma1 hkappa hK hnoise x hxv,
    repeatedHelper_profile_closed_capacity_tendsto v hv mode sigma0 sigma1
      hkappa hK hnoise x hxv⟩

end C149.DRE46SameWitness.ClosedCurveInterval
