/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedProfileUpperN
public import LeanPool.C149.C149RepeatedAllocationScalar
public import LeanPool.C149.C149DRE40EarlyBProfileSupremum
public import LeanPool.C149.C149DRE40LambdaAProfileSupremum
public import LeanPool.C149.C149DRE46ProfileSupremum
public import LeanPool.C149.C149DRE40EarlyBScalarLower
public import LeanPool.C149.C149DRE40LambdaAScalarLower
public import LeanPool.C149.C149DRE46CapacityRange
public import LeanPool.C149.C149QubitPaperScalar

/-! Actual repeated-helper profile upper for the manuscript's finite allocation
candidate at every finite input coefficient. The early scalar envelope is used
only through input one; the later proof retains each actual extracted rank
before selecting its multiplier. No allocation lower or equality is assumed. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.RepeatedAllocationProfileUpper
open C149.DRE44.PhysicalProfileSupremum C149.TwoEigenvalueGeometricWrapper
open C149.DRE41.FixedOutputUmegaki
open C149.DRE44.FixedAnchorSupport
open C149.RepeatedAllocationScalar

/-- Source finite maximum on [0,2], followed by its saturation plateau. -/
def allocationValue (N : ℕ) (xi : ℝ) : ℝ :=
  if xi ≤ 2 then finiteAllocation N xi else 3/2

theorem H_le_finiteAllocation (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) :
    H xi ≤ finiteAllocation N xi := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have he : C149DRE43AnchorRounding.activeInput N N 2 xi=xi := by
    unfold C149DRE43AnchorRounding.activeInput
    field_simp [hn]
    ring
  have hh := rankValue_le_finiteAllocation (N:=N) (m:=N) xi (by omega) le_rfl
    (by rw [he]; exact hxi)
  simpa [C149DRE43AnchorRounding.rankValue,he,hn] using hh

/-- All fixed repeated helpers have the same literal-H early upper. -/
theorem physical_profile_initial_limsup
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Filter.limsup (fun T => (noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤ (H xi:EReal) := by
  by_cases hi : xi≤(16/25:ℝ)
  · rw [C149.DRE40EarlyB.ScalarLower.literalH_initial xi hxi hi]
    exact C149.DRE40EarlyB.ProfileSupremum.physical_profile_early_b_limsup
      N hN mode sigma0 sigma1 hkappa hK hnoise x xi hxi hx
  · by_cases ha : xi≤(24/25:ℝ)
    · rw [C149.DRE40LambdaA.ScalarLower.literalH_lambda_a xi (by linarith) ha]
      exact C149.DRE40LambdaA.ProfileSupremum.physical_profile_lambda_a_limsup
        N hN mode sigma0 sigma1 hkappa hK hnoise x xi hxi hx
    · obtain ⟨v,hv,hCv⟩ := C149.DRE46Scalar.capacity_range_strict xi (by linarith) hxi1
      have hs := C149.DRE46Scalar.slope_signs v hv.1 hv.2
      have hp := (C149.DRE46Scalar.Phi_slope_value v hv.1 hv.2).1
      have hval : C149.DRE46Scalar.slope v*xi+C149.DRE46Scalar.Phi (C149.DRE46Scalar.slope
        v)=H xi := by
        rw [hp,←hCv,C149.QubitPaperScalar.H_at_capacity v ⟨hv.1.le,hv.2⟩]
        unfold C149.DRE46Scalar.S C149.DRE46Scalar.C
        ring
      have hu := C149.DRE46SameWitness.ProfileSupremum.physical_profile_support_limsup
        N hN (C149.DRE46Scalar.slope v) hs.2.2.1.le
        (by have := hs.1; norm_num [C149.DRE46Scalar.a] at *; linarith)
        mode sigma0 sigma1 hkappa hK hnoise x xi hxi hx
      have heval : (C149.DRE46Scalar.slope v:EReal)*(xi:EReal)+
          (C149.DRE46Scalar.Phi (C149.DRE46Scalar.slope v):EReal)=(H xi:EReal) := by
        exact_mod_cast hval
      exact hu.trans_eq heval

/-- Actual supported exact/budget physical profile upper on the nontrivial
allocation interval. Scalar premises are fully discharged for literal H. -/
theorem physical_profile_middle_limsup
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 1 ≤ xi) (hxi2 : xi < 2)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Filter.limsup (fun T => (noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤
        (finiteAllocation N xi:EReal) := by
  refine C149.RepeatedProfileUpperN.physical_profile_limsup N hN xi
    (finiteAllocation N xi) (by linarith) ?_ ?_ mode sigma0 sigma1
    hkappa hK hnoise x hx
  · exact (mul_le_mul_of_nonneg_left (min_le_left xi 2) (by norm_num)).trans
      (product_le_finiteAllocation N xi)
  · intro j hj _ Y hs
    exact positive_support_family_upper hN xi hxi hxi2 hj Y hs

/-- Input-independent actual saturation upper for every fixed repeated helper. -/
theorem physical_profile_saturation_limsup
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Filter.limsup (fun T => (noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤ ((3/2:ℝ):EReal) := by
  have hu := C149.DRE46SameWitness.ProfileSupremum.physical_profile_support_limsup
    N hN 0 (by norm_num) (by norm_num) mode sigma0 sigma1 hkappa hK hnoise x xi hxi hx
  simpa only [EReal.coe_zero,zero_mul,zero_add,C149.QubitLateScalar.Phi_zero] using hu

/-- Joined actual upper at every finite nonnegative coefficient, with no
physical-allocation or final-profile-equality premise. -/
theorem physical_profile_allocation_limsup
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Filter.limsup (fun T => (noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤
        (allocationValue N xi:EReal) := by
  by_cases hb : xi≤2
  · rw [allocationValue,ite_eq_left hb]
    by_cases h1 : xi≤1
    · exact (physical_profile_initial_limsup N hN xi hxi h1 mode sigma0 sigma1
        hkappa hK hnoise x hx).trans (EReal.coe_le_coe_iff.mpr (H_le_finiteAllocation N hN xi hxi))
    · by_cases he : xi<2
      · exact physical_profile_middle_limsup N hN xi (by linarith) he mode sigma0 sigma1
          hkappa hK hnoise x hx
      · have heq : xi=2 := by linarith
        subst xi
        have hH : H 2 = (3 / 2 : ℝ) := by
          rw [C149.QubitProductTail.H_product_tail 2 (by norm_num)]
          norm_num
        have hh := H_le_finiteAllocation N hN 2 (by norm_num)
        rw [hH] at hh
        exact (physical_profile_saturation_limsup N hN 2 (by norm_num) mode sigma0 sigma1
          hkappa hK hnoise x hx).trans (EReal.coe_le_coe_iff.mpr hh)
  · rw [allocationValue,ite_eq_right hb]
    exact physical_profile_saturation_limsup N hN xi hxi mode sigma0 sigma1 hkappa hK hnoise x hx

end C149.RepeatedAllocationProfileUpper
