/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedAllocationProfileUpper
public import LeanPool.C149.C149RepeatedFiniteAllocationLower
public import LeanPool.C149.C149RepeatedAllocationRankEightPoint

/-! Joined fixed-control all-input finite allocation for every fixed repeated
helper N>0. Real faithful block constructions supply the finite candidate lower;
the actual extracted-rank upper is independent. At zero, eventual nonnegative
requested input is retained; no joint input/N limit or general parameters are claimed. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.RepeatedAllocationComplete
open C149.DRE44.PhysicalProfileSupremum C149.TwoEigenvalueGeometricWrapper
open C149.DRE41.FixedOutputUmegaki
open C149.DRE44.FixedAnchorSupport C149.DRE44.QubitPhysicalProfileLower
open C149.RepeatedAllocationScalar C149.RepeatedAllocationProfileUpper
open C149.RepeatedAllocationLower C149.DRE44.QubitFaithfulHPath

/-- The finite maximum is genuinely zero at zero input; infeasible ranks
cannot contribute through a totalized division or negative active input. -/
theorem finiteAllocation_zero (N : ℕ) (hN : 0 < N) : finiteAllocation N 0=0 := by
  apply le_antisymm
  · apply finiteAllocation_le 0 0 (by norm_num)
    intro m hm hmN hy
    have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hbound : (N:ℝ)*2/(m:ℝ)≤2 := by
      dsimp [C149DRE43AnchorRounding.activeInput] at hy
      linarith
    have hmul := (div_le_iff₀ hmp).mp hbound
    have hNm : N≤ m := by exact_mod_cast (show (N:ℝ)≤ m by linarith)
    have he : m=N := by omega
    subst m
    have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
    simp [C149DRE43AnchorRounding.rankValue,C149DRE43AnchorRounding.activeInput,hn,H_zero]
  · simpa using product_le_finiteAllocation N 0

theorem allocationValue_zero (N : ℕ) (hN : 0 < N) : allocationValue N 0=0 := by
  simp [allocationValue,finiteAllocation_zero N hN]

/-- The actual profile is nonnegative on the physical source/noise and input
tail; nonemptiness and finite boundedness are derived, not assumed. -/
theorem physical_profile_nonneg
    (N : ℕ) (hN : 0 < N) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T) :
    ∀ᶠ T : ℝ in atTop,0≤ noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
  let : NeZero N := ⟨hN.ne'⟩
  have htau := repeatedHelper_posDef N hN (4/5) (1/5) (by norm_num) (by norm_num)
  have ht := repeatedHelper_trace_one hN
  filter_upwards [hnoise,hx0,eventually_gt_atTop (0:ℝ)] with T hn hxT hT
  obtain ⟨P,hP⟩ := C149.DRE44.ExactDomainProduct.repeatedHelper_nonempty N hN
    (4/5) (1/5) (by norm_num) (by norm_num) (by norm_num) mode (x T) hxT
  have hb := noisyOutputValues_bddAbove _ htau ht mode (x T) (sigma0 T) (sigma1 T)
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*1)) (kappa*Real.exp (-T*2))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1
  have hnval := C149.DRE40EarlyB.ScalarLower.noisyOutputValue_nonneg _ htau ht mode (x T) P hP
    (sigma0 T) (sigma1 T) hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*1)) (kappa*Real.exp (-T*2))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1
  have hm : noisyOutputValue (sigma0 T) (sigma1 T) P∈
      noisyOutputValues (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T) :=
    ⟨P,hP,rfl⟩
  exact div_nonneg (hnval.trans (le_csSup hb hm)) hT.le

/-- Actual all-input finite allocation at the certified source controls for
N fixed before the noise limit. Both supported exact/budget modes use the same
helper, requested path and preparations. The zero endpoint keeps x(T)>=0 eventually. -/
theorem physical_profile_allocation_tendsto
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (allocationValue N xi)) := by
  let : NeZero N := ⟨hN.ne'⟩
  have hu := physical_profile_allocation_limsup N hN xi hxi mode sigma0 sigma1
    hkappa hK hnoise x hx
  have hlo : (allocationValue N xi:EReal)≤ Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)/T:EReal)) atTop := by
    by_cases hz : xi=0
    · subst xi
      rw [allocationValue_zero N hN]
      apply ereal_le_liminf_of_eventual_eps_lower
      intro eps heps
      filter_upwards [physical_profile_nonneg N hN mode sigma0 sigma1 hkappa hnoise x hx0]
        with T hT
      change (0:ℝ)-eps ≤ noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)/T
      linarith
    · have hxp : 0< xi := lt_of_le_of_ne hxi (Ne.symm hz)
      by_cases h2 : xi≤2
      · rw [allocationValue,ite_eq_left h2]
        exact C149.RepeatedFiniteAllocationLower.finiteAllocation_profile_liminf hN xi hxp h2
          sigma0 sigma1 hkappa hK hnoise x hx mode
      · rw [allocationValue,ite_eq_right h2]
        have htau := repeatedHelper_posDef N hN (4/5) (1/5) (by norm_num) (by norm_num)
        have ht := repeatedHelper_trace_one hN
        have hp := C149.DRE44.ProductPhysicalLower.product_physical_profile_liminf
          (repeatedHelper N (4/5) (1/5)) htau ht (1/2) 1 2 xi
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxp
          sigma0 sigma1 hkappa hK hnoise x hx mode
        have hmin : min xi (2:ℝ)=2 := min_eq_right (by linarith)
        rw [hmin] at hp
        have he : ((3/2:ℝ):EReal)=(1-((1/2:ℝ):EReal)^2)*((2:ℝ):EReal) := by
          exact_mod_cast (show (3/2:ℝ)=(1-(1/2:ℝ)^2)*2 by norm_num)
        exact he.trans_le hp
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hlo hu)

/-- At positive input the ratio limit supplies eventual nonnegative x itself. -/
theorem physical_profile_positive_allocation_tendsto
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 < xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (allocationValue N xi)) := by
  have hx0 : ∀ᶠ T : ℝ in atTop,0≤ x T := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_order.mp hx).1 0 hxi] with T hT hxT
    exact le_of_lt ((div_pos_iff_of_pos_right hT).mp hxT)
  exact physical_profile_allocation_tendsto N hN xi hxi.le mode sigma0 sigma1 hkappa hK
    hnoise x hx0 hx

/-- Actual helper-rank-eight normalized physical value at the source input9/5.
The scalar finite maximum selects one active qubit and three product blocks. -/
theorem physical_profile_rank_eight_control
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ((9/5:ℝ)))) :
    Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper 4 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 ((8433/6200:ℝ))) := by
  have h := physical_profile_positive_allocation_tendsto 4 (by norm_num) (9/5)
    (by norm_num) mode sigma0 sigma1 hkappa hK hnoise x hx
  simpa only [allocationValue,show (9/5:ℝ)≤2 by norm_num,ite_true,
    C149.RepeatedAllocationRankEightPoint.finiteAllocation_four_nine_fifths] using h

end C149.RepeatedAllocationComplete
