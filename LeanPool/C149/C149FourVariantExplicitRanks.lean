/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FaithfulProfileTransport
public import LeanPool.C149.C149RankFourAllocation

/-! Public clients of the same actual four-domain theorem: the complete
rank-four piecewise leading profile and the exact rank-eight control value.
This does not assert a singularity of any finite-noise profile. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology
namespace C149.FourVariantExplicitRanks
open C149.FaithfulAllocationComplete C149.RankFourAllocation
open C149.DRE44.PhysicalProfileSupremum C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper C149.RepeatedAllocationProfileUpper
open C149.RepeatedVariationalAllocation

theorem four_variant_rankFour_tendsto
    (domain : StateDomain) (mode : InputMode) (xi : ℝ) (hxi : 0 ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper 2 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (rankFourValue xi)) := by
  simpa only [allocationValue_two_piecewise xi hxi] using
    four_variant_allocation_tendsto domain mode 2 (by norm_num) xi hxi
      sigma0 sigma1 hkappa hK hnoise x hx0 hx

theorem allocationValue_four_nine_fifths :
    allocationValue 4 (9/5) = (8433/6200:ℝ) := by
  rw [allocationValue,ite_eq_left (by norm_num : (9/5:ℝ) ≤ 2)]
  exact C149.RepeatedAllocationRankEightPoint.finiteAllocation_four_nine_fifths

theorem four_variant_rankEight_control_tendsto
    (domain : StateDomain) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (9/5:ℝ))) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper 4 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (8433/6200:ℝ)) := by
  have h := four_variant_positive_variational_tendsto domain mode 4 (by norm_num) (9/5)
    (by norm_num) sigma0 sigma1 hkappa hK hnoise x hx
  rw [scalarAllocation_sSup (by norm_num : 0 < 4) _ (by norm_num),
    allocationValue_four_nine_fifths] at h
  exact h

end C149.FourVariantExplicitRanks
