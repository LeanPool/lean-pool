/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedAllocationComplete
public import LeanPool.C149.C149RepeatedAllocationCandidates
public import LeanPool.C149.C149QubitNoiseWitness

/-! Literal fixed-control repeated allocation maximum. The scalar domain is
all nonnegative finite allocations whose average input is at most xi. Its
upper bound is obtained from actual exact-input direct-sum paths embedded in
the budget domain, so no scalar allocation formula is a premise. The finite
rank maximum is then realized by explicit two-level allocations. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.RepeatedVariationalAllocation
open C149.RepeatedAllocationScalar C149.RepeatedAllocationProfileUpper
open C149.RepeatedAllocationLower C149.RepeatedAllocationCandidates
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.QubitPhysicalProfileLower
open C149.DRE41.FixedOutputUmegaki C149.DRE41.NoisyOutputOrder
open C149.TwoEigenvalueGeometricWrapper C149.DRE44.FixedAnchorSupport
open C149DRE43AnchorRounding

/-- The manuscript's literal finite allocation value set, with its budget
inequality rather than an equality imposed on average input. -/
def scalarAllocationValues (N : ℕ) (xi : ℝ) : Set ℝ :=
  {y | ∃ v : Fin N → ℝ, (∀ i,0≤v i) ∧
    (N:ℝ)⁻¹ * ∑ i, v i ≤ xi ∧ (N:ℝ)⁻¹ * ∑ i, H (v i)=y}

theorem allocationValue_nonneg (N : ℕ) (xi : ℝ) (hxi : 0 ≤ xi) :
    0≤allocationValue N xi := by
  unfold allocationValue
  split_ifs
  · exact (mul_nonneg (by norm_num) hxi).trans (product_le_finiteAllocation N xi)
  · norm_num

private theorem proportional_input_tendsto (z : ℝ) :
    Tendsto (fun T : ℝ => (z*T)/T) atTop (𝓝 z) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (mul_div_cancel_right₀ z hT.ne').symm

/-- A scalar allocation is bounded by the actual budget profile at the larger
coefficient xi. In particular the path's mean need not equal the full budget. -/
theorem allocation_le_with_noise {N : ℕ} (hN : 0 < N)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (xi : ℝ) (hxi : 0 ≤ xi)
    (hmean : (N : ℝ)⁻¹ * ∑ i, v i ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1) :
    (N:ℝ)⁻¹ * ∑ i, H (v i) ≤ allocationValue N xi := by
  let eta : ℝ := (N:ℝ)⁻¹ * ∑ i, v i
  have heta0 : 0≤eta := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg (fun i _ => hv i))
  by_cases heta : 0<eta
  · let : NeZero N := ⟨hN.ne'⟩
    obtain ⟨Q,hQ,hlim⟩ := exists_allocation_path hN v hv eta heta rfl
      sigma0 sigma1 hkappa hK hnoise (fun T => eta*T) (proportional_input_tendsto eta)
    have hbudget0 : ∀ᶠ T : ℝ in atTop,0≤xi*T := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
      exact mul_nonneg hxi hT
    have hprofile := C149.RepeatedAllocationComplete.physical_profile_allocation_tendsto
      N hN xi hxi .budget sigma0 sigma1 hkappa hK hnoise
      (fun T => xi*T) hbudget0 (proportional_input_tendsto xi)
    have htau := repeatedHelper_posDef N hN (4/5) (1/5) (by norm_num) (by norm_num)
    have ht := repeatedHelper_trace_one hN
    apply le_of_tendsto_of_tendsto hlim hprofile
    filter_upwards [hQ,hnoise,eventually_gt_atTop (0:ℝ)] with T hQT hn hT
    have hmode : Q T ∈ admissiblePairs (repeatedHelper N (4/5) (1/5)) .budget (xi*T) := by
      refine ⟨hQT.1,hQT.2.1,?_⟩
      change extendedInputCost (Q T) ≤ (xi*T:EReal)
      rw [hQT.2.2]
      exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hmean hT.le)
    have hb := noisyOutputValues_bddAbove (repeatedHelper N (4/5) (1/5)) htau ht
      .budget (xi*T) (sigma0 T) (sigma1 T) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
      (kappa*Real.exp (-T*1)) (kappa*Real.exp (-T*2))
      (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
      hn.2.2.2.2.1 hn.2.2.2.2.2.1
    have hsup := le_csSup hb
      (show noisyOutputValue (sigma0 T) (sigma1 T) (Q T) ∈
        noisyOutputValues (sigma0 T) (sigma1 T)
          (repeatedHelper N (4/5) (1/5)) .budget (xi*T) from ⟨Q T,hmode,rfl⟩)
    exact div_le_div_of_nonneg_right hsup hT.le
  · have hetaeq : eta=0 := le_antisymm (le_of_not_gt heta) heta0
    have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
    have hsum : ∑ i, v i=0 := (mul_eq_zero.mp hetaeq).resolve_left (inv_ne_zero hn)
    have hzero (i : Fin N) : v i=0 := by
      have hi := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
      rw [hsum] at hi
      exact le_antisymm hi (hv i)
    simpa only [hzero,C149.DRE44.QubitFaithfulHPath.H_zero,Finset.sum_const_zero,mul_zero]
      using allocationValue_nonneg N xi hxi

/-- Pure scalar upper: a concrete proved native noise family discharges all
physical existence assumptions used in deriving the scalar inequality. -/
theorem allocation_le {N : ℕ} (hN : 0 < N)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (xi : ℝ) (hxi : 0 ≤ xi)
    (hmean : (N : ℝ)⁻¹ * ∑ i, v i ≤ xi) :
    (N:ℝ)⁻¹ * ∑ i, H (v i) ≤ allocationValue N xi := by
  obtain ⟨kappa,K,hkappa,hK,hnoise⟩ := C149.QubitNoiseWitness.exists_sourceNoise
  exact allocation_le_with_noise hN v hv xi hxi hmean
    (C149.QubitNoiseWitness.sigma 0 1) (C149.QubitNoiseWitness.sigma 1 2)
    hkappa hK hnoise

/-- The finite candidate value is attained by a genuine nonnegative allocation.
When the fallback product candidate wins, the uniform allocation realizes it. -/
theorem exists_maximizing_allocation {N : ℕ} (hN : 0 < N)
    (xi : ℝ) (hxi : 0 ≤ xi) :
    ∃ v : Fin N → ℝ, (∀ i,0≤v i) ∧
      (N:ℝ)⁻¹ * ∑ i, v i ≤ xi ∧
      (N:ℝ)⁻¹ * ∑ i, H (v i)=allocationValue N xi := by
  classical
  by_cases hxi2 : xi≤2
  · have hne : (Finset.range (N+1)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
    obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup' hne (candidateValue N xi)
    change finiteAllocation N xi=candidateValue N xi m at hmax
    by_cases ha : 1 ≤ m ∧ m ≤ N ∧ 0≤activeInput N m 2 xi
    · obtain ⟨v,hv,hmean,hvalue⟩ := exists_rank_allocation hN ha.1 ha.2.1 xi ha.2.2
      refine ⟨v,hv,hmean.le,?_⟩
      rw [allocationValue,ite_eq_left hxi2,hmax,candidateValue,ite_eq_left ha]
      exact hvalue
    · have hmax' : finiteAllocation N xi=(3/4:ℝ)*xi := by
        simpa only [candidateValue,ite_eq_right ha] using hmax
      have hp : (3/4:ℝ)*xi≤H xi := by
        unfold H
        rw [min_eq_left hxi2]
        exact le_max_left _ _
      have he : H xi=finiteAllocation N xi :=
        le_antisymm (H_le_finiteAllocation N hN xi hxi) (by rw [hmax']; exact hp)
      refine ⟨fun _ => xi,fun _ => hxi,?_,?_⟩
      · exact (constant_allocation_mean hN xi).le
      · rw [constant_allocation_mean hN (H xi),he,allocationValue,ite_eq_left hxi2]
  · refine ⟨fun _ => xi,fun _ => hxi,?_,?_⟩
    · exact (constant_allocation_mean hN xi).le
    · rw [constant_allocation_mean hN (H xi),allocationValue,ite_eq_right hxi2,
        C149.QubitProductTail.H_product_tail xi (by linarith),min_eq_right (by linarith : 2≤xi)]
      norm_num

/-- The paper's literal scalar maximum exists and equals the independently
constructed finite allocation formula, including the saturation plateau. -/
theorem allocationValue_isGreatest {N : ℕ} (hN : 0 < N)
    (xi : ℝ) (hxi : 0 ≤ xi) :
    IsGreatest (scalarAllocationValues N xi) (allocationValue N xi) := by
  refine ⟨exists_maximizing_allocation hN xi hxi,?_⟩
  rintro y ⟨v,hv,hmean,rfl⟩
  exact allocation_le hN v hv xi hxi hmean

/-- Supremum notation for the same attained manuscript maximum. -/
theorem scalarAllocation_sSup {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) :
    sSup (scalarAllocationValues N xi)=allocationValue N xi :=
  (allocationValue_isGreatest hN xi hxi).csSup_eq

/-- Literal physical-to-variational join at the certified controls. The target
supremum is attained by allocationValue_isGreatest, so it is a maximum over
the manuscript's full nonnegative average-budget allocation domain. -/
theorem physical_profile_variational_tendsto
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T) atTop
      (𝓝 (sSup (scalarAllocationValues N xi))) := by
  rw [scalarAllocation_sSup hN xi hxi]
  exact C149.RepeatedAllocationComplete.physical_profile_allocation_tendsto
    N hN xi hxi mode sigma0 sigma1 hkappa hK hnoise x hx0 hx

end C149.RepeatedVariationalAllocation
