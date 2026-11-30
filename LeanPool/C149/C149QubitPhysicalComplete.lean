/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitPaperPhysical
public import LeanPool.C149.C149QubitProductTail

/-! Joined fixed-control physical qubit curve at every finite nonnegative
input coefficient. The initial and earlier curved branches use the accepted
physical limits; the later curve and tail use the actual rank-retaining upper.
The limit is the existing literal compact H, with no new surrogate definition.
At zero the requested input path is eventually nonnegative. This does not
assert general-parameter, all-rank, derivative or finite-noise optimizer results. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.QubitPhysicalComplete
open C149.DRE46Scalar C149.QubitLateScalar
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.FixedAnchorSupport
open C149.DRE44.AnchorPhysicalLimit
open C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper

/-- The actual normalized supported exact/budget physical profile at all
finite nonnegative input coefficients, for the fixed source controls. -/
theorem physical_profile_literalH_tendsto
    (xi : ℝ) (hxi : 0 ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (H xi)) := by
  by_cases hi : xi≤1
  · exact C149.QubitPaperPhysical.physical_profile_literalH_tendsto xi hxi hi
      mode sigma0 sigma1 hkappa hK hnoise x hx0 hx
  · by_cases hm : xi≤(9/5:ℝ)
    · exact C149.QubitLatePhysical.physical_profile_late_literalH_tendsto xi
        ⟨(lt_of_not_ge hi).le,hm⟩ mode sigma0 sigma1 hkappa hK hnoise x hx
    · have ht : (9/5:ℝ)≤xi := (lt_of_not_ge hm).le
      rw [C149.QubitProductTail.H_product_tail xi ht]
      exact C149.QubitProductTail.physical_profile_product_tendsto xi ht
        mode sigma0 sigma1 hkappa hK hnoise x hx

/-- Coordinate transport preserves the full physical pair domain and exact
or budget input cost, giving the identical all-input limit. -/
theorem repeatedHelper_profile_literalH_tendsto
    (xi : ℝ) (hxi : 0 ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (H xi)) := by
  apply (physical_profile_literalH_tendsto xi hxi mode sigma0 sigma1
    hkappa hK hnoise x hx0 hx).congr'
  filter_upwards [sourceNoise_qubit_profile_eventually_eq
    (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
  rw [hT]

/-- Positive limiting input derives eventual nonnegativity internally. -/
theorem physical_profile_positive_literalH_tendsto
    (xi : ℝ) (hxi : 0 < xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (H xi)) := by
  have hx0 : ∀ᶠ T : ℝ in atTop, 0≤x T := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_order.mp hx).1 0 hxi] with T hT hxT
    exact le_of_lt ((div_pos_iff_of_pos_right hT).mp hxT)
  exact physical_profile_literalH_tendsto xi hxi.le mode sigma0 sigma1 hkappa hK hnoise x hx0 hx

/-- An exact interior rational capacity point, not a numerical curve replay. -/
theorem H_at_six_fifths : H (6/5)=(729/775:ℝ) := by
  have hc : C (18/25)=(6/5:ℝ) := by norm_num [C,mcap,d]
  have hy : Y (18/25)=(729/775:ℝ) := by norm_num [Y,B,mcap,d,a]
  have h := C149.QubitLatePhysical.H_at_capacity (18/25) (by norm_num [d]) (by norm_num)
  rwa [hc,hy] at h

theorem H_at_nine_fifths : H (9/5)=(27/20:ℝ) := by
  rw [C149.QubitProductTail.H_product_tail (9/5) le_rfl]
  norm_num

theorem H_at_two : H 2=(3/2:ℝ) := by
  rw [C149.QubitProductTail.H_product_tail 2 (by norm_num)]
  norm_num

/-- The fixed-control limiting physical curve is nonconcave. The exact
three-point witness uses inputs6/5,9/5,2; no derivative/corner claim is needed. -/
theorem literalH_not_concave : ¬ConcaveOn ℝ (Set.Ici (0:ℝ)) H := by
  intro h
  have hj := h.2
    (by norm_num : (6/5:ℝ)∈Set.Ici (0:ℝ))
    (by norm_num : (2:ℝ)∈Set.Ici (0:ℝ))
    (by norm_num : (0:ℝ)≤1/4) (by norm_num : (0:ℝ)≤3/4)
    (by norm_num : (1/4:ℝ)+3/4=1)
  have he : (1/4:ℝ)*(6/5)+(3/4)*2=(9/5:ℝ) := by norm_num
  simp only [smul_eq_mul,he,H_at_six_fifths,H_at_nine_fifths,H_at_two] at hj
  norm_num at hj

end C149.QubitPhysicalComplete
