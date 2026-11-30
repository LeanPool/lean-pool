/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46ProfileSupremum
public import LeanPool.C149.C149DRE46ScalarSquare
public import LeanPool.C149.C149AnchorPhysicalLimit
public import LeanPool.C149.C149QubitPhysicalProfileLower

/-! DRE46: actual fixed-control parametric curved physical equality.
For d<v<=z1 and every real-time input path x(T)/T->C(v), the supported
full-coherent exact/budget noisy Umegaki profile divided by T converges to
Y(v)=B(v)*v+a*mcap(v). The upper uses the same source noise and the accepted
Fin2/repeatedHelper1 coordinate transport. The lower is the actual faithful
fixed-angle construction at z=v, with its two caps evaluated at C(v).
No lambda inversion, all-input interval coverage, general-parameter theorem,
faithful-only supremum equality, scalar globalH evaluation or later branch
is asserted. All dependency source/object pairs are accepted cold406/focused408/410. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE46SameWitness.ParametricPhysicalCurve
open C149.DRE46Scalar
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.AnchorPhysicalLimit
open C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.QubitFaithfulExactLower
open C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper

/-- Literal parametric output coordinate at the fixed source controls. -/
def Y (v : ℝ) : ℝ := B v*v+a*mcap v

private theorem mcap_nonneg (v : ℝ) (hv : d < v) : 0 ≤ mcap v := by
  have hroot := Real.sqrt_nonneg (v*(v-d))
  have hv0 : 0<v := by dsimp [d] at hv; linarith
  unfold mcap
  linarith

/-- The input coordinate is strictly positive throughout the stated branch. -/
theorem C_pos (v : ℝ) (hv : d < v) : 0<C v := by
  have hm := mcap_nonneg v hv
  have hv0 : 0<v := by dsimp [d] at hv; linarith
  unfold C
  linarith

/-- The evaluated tangent support equals the literal parametric output. -/
theorem slope_support_value (v : ℝ) (hv : d < v) (hv1 : v ≤ z1) :
    slope v*C v+Phi (slope v)=Y v := by
  rw [(Phi_slope_value v hv hv1).1]
  unfold C S Y
  ring

private theorem fixedZ_form (z x : ℝ) (hz : d ≤ z) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x =
      (3/(3+z))*min x z + (3/4:ℝ)*
        min (max (x-z) 0) ((z+Real.sqrt (z*(z-(16/25:ℝ))))/2) := by
  have hd : 3+z ≠ 0 := by dsimp [d] at hz; linarith
  unfold fixedZValue C149.DRE43LocalPhysicalObjective.bValue
    C149.OnePlaneScalar.mPlus
  field_simp
  ring_nf

/-- At the source capacity coordinate C(v), both literal fixed-z caps saturate.
This supplies the exact value of the existing actual lower construction. -/
theorem fixedZ_at_capacity (v : ℝ) (hv : d < v) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 v (C v)=Y v := by
  rw [fixedZ_form v (C v) hv.le]
  change B v*min (C v) v+a*min (max (C v-v) 0) (mcap v)=Y v
  have hm := mcap_nonneg v hv
  have hmin : min (C v) v=v := min_eq_right (by unfold C; linarith)
  have hc : C v-v=mcap v := by unfold C; ring
  rw [hmin,hc,max_eq_left hm,min_self]
  rfl

/-- Actual finite-time exact/budget value sets are nonempty and bounded above
on a tail. This is derived from the source faithful lower witness and noise,
not imposed as an additional domain hypothesis on the input path. -/
theorem physical_profile_curve_domain
    (v : ℝ) (hv : d < v) (hv1 : v ≤ z1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    ∀ᶠ T : ℝ in atTop,
      (noisyOutputValues (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)).Nonempty ∧
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)) := by
  have hzlo : 4*(4/5:ℝ)*(1/5)≤v := by dsimp [d] at hv; linarith
  have hzhi : v≤1 := by linarith [z1_bounds.2]
  have h := fixedZ_physical_profile_lower (4/5) (1/5) (1/2) 1 2 v (C v)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hzlo hzhi (C_pos v hv)
    sigma0 sigma1 hkappa hK hnoise x hx mode 1 (by norm_num)
  filter_upwards [h] with T hT
  exact ⟨hT.1,hT.2.1⟩

/-- The actual fixed-angle physical lower equals Y(v) at xi=C(v). -/
theorem physical_profile_curve_liminf
    (v : ℝ) (hv : d < v) (hv1 : v ≤ z1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    (Y v:EReal)≤Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop := by
  have hzlo : 4*(4/5:ℝ)*(1/5)≤v := by dsimp [d] at hv; linarith
  have hzhi : v≤1 := by linarith [z1_bounds.2]
  have h := fixedZ_physical_profile_liminf (4/5) (1/5) (1/2) 1 2 v (C v)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hzlo hzhi (C_pos v hv)
    sigma0 sigma1 hkappa hK hnoise x hx mode
  rwa [fixedZ_at_capacity v hv] at h

/-- The physical support upper at lambda=slope(v), evaluated by the interior
SQ theorem, transports to the actual Fin2 supported exact/budget profile. -/
theorem physical_profile_curve_limsup
    (v : ℝ) (hv : d < v) (hv1 : v ≤ z1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤
      (Y v:EReal) := by
  have he : (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T:EReal)) =ᶠ[atTop]
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) := by
    filter_upwards [sourceNoise_qubit_profile_eventually_eq
      (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
    rw [hT]
  rw [← limsup_congr he]
  have hs := slope_signs v hv hv1
  have h := C149.DRE46SameWitness.ProfileSupremum.physical_profile_support_limsup
    1 (by norm_num) (slope v) hs.2.2.1.le hs.2.2.2 mode sigma0 sigma1
    hkappa hK hnoise x (C v) (C_pos v hv).le hx
  simpa only [← EReal.coe_mul, ← EReal.coe_add, slope_support_value v hv hv1] using h

/-- Matched actual physical lower and support upper give the parametric
curved limit. The path is arbitrary subject only to its ratio limit. -/
theorem physical_profile_curve_tendsto_ereal
    (v : ℝ) (hv : d < v) (hv1 : v ≤ z1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Tendsto
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop
      (𝓝 (Y v:EReal)) :=
  tendsto_of_le_liminf_of_limsup_le
    (physical_profile_curve_liminf v hv hv1 mode sigma0 sigma1 hkappa hK hnoise x hx)
    (physical_profile_curve_limsup v hv hv1 mode sigma0 sigma1 hkappa hK hnoise x hx)

/-- Ordinary real convergence of the actual noisy Umegaki profile supremum/T
at every d<v<=z1, at the unchanged fixed source controls and helper. -/
theorem physical_profile_curve_tendsto
    (v : ℝ) (hv : d < v) (hv1 : v ≤ z1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (Y v)) :=
  EReal.tendsto_coe.mp
    (physical_profile_curve_tendsto_ereal v hv hv1 mode sigma0 sigma1 hkappa hK hnoise x hx)

/-- The identical actual physical limit in repeatedHelper1 coordinates. -/
theorem repeatedHelper_profile_curve_tendsto
    (v : ℝ) (hv : d < v) (hv1 : v ≤ z1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (Y v)) := by
  apply (physical_profile_curve_tendsto v hv hv1 mode sigma0 sigma1 hkappa hK hnoise x hx).congr'
  filter_upwards [sourceNoise_qubit_profile_eventually_eq
    (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
  rw [hT]

end C149.DRE46SameWitness.ParametricPhysicalCurve
