/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRepeatedAllocationLower
public import LeanPool.C149.C149GeneralNoiseWitness
public import LeanPool.C149.C149GeneralAllocationRankUpper

/-! The full average-budget allocation domain is joined to the actual repeated
physical rate profile. Noise existence is proved by a concrete source family.
The middle-interval equality below leaves only scalar qubit geometry to be
specialized: no matrix or physical allocation equality is a premise. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology
namespace C149.GeneralRepeatedAllocationClassical
open C149.GeneralRepeatedAllocationLower C149.GeneralRateProfile
open C149.GeneralAllocationScalar C149.GeneralAllocationRankUpper
open C149.TwoEigenvalueGeometricWrapper C149.DRE44.QubitFaithfulExactLower
open C149.ScalarSupportMax C149DRE43AnchorRounding

/-- The mean profile outputs from nonnegative allocations whose mean is at most `xi`. -/
def scalarAllocationValues (H : ℝ → ℝ) (N : ℕ) (xi : ℝ) : Set ℝ :=
  {y | ∃ v : Fin N → ℝ, (∀ i, 0 ≤ v i) ∧
    (N:ℝ)⁻¹ * ∑ i, v i ≤ xi ∧ (N:ℝ)⁻¹ * ∑ i, H (v i)=y}

theorem constant_mean {N : ℕ} (hN : 0 < N) (z : ℝ) :
    (N:ℝ)⁻¹ * ∑ _i : Fin N, z=z := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [hn]

/-- The average-budget inequality is derived for every nonnegative finite
list, including zero mean; it is independent of the supplied noise family. -/
theorem allocation_le_repeated_profile {N : ℕ} (hN : 0 < N)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (xi : ℝ) (hxi : 0 ≤ xi)
    (hmean : (N : ℝ)⁻¹ * ∑ i, v i ≤ xi) :
    (N:ℝ)⁻¹ * ∑ i, profile (C149.DRE44OnePlane.tau p q) c alpha beta (v i) ≤
      profile (repeatedHelper N p q) c alpha beta xi := by
  let : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl ⟨0,hN⟩⟩
  let eta : ℝ := (N:ℝ)⁻¹ * ∑ i, v i
  have heta : 0 ≤ eta := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg (fun i _ => hv i))
  have htau := repeatedHelper_posDef N hN p q hp hq
  by_cases hep : 0 < eta
  · obtain ⟨kappa,K,hkappa,hK,hnoise⟩ :=
      C149.GeneralNoiseWitness.exists_sourceNoise c alpha beta hc.le hc1 ha.le (ha.le.trans hab)
    have hl := allocation_le_with_noise hN p q hp hq hpq c alpha beta hc hc1 ha hab
      v hv eta hep rfl (C149.GeneralNoiseWitness.sigma c 0 alpha)
      (C149.GeneralNoiseWitness.sigma c 1 beta) hkappa hK hnoise
    exact hl.trans (profile_mono_budget (repeatedHelper N p q) c alpha beta eta xi
      htau.posSemidef hc.le hc1 ha.le (ha.le.trans hab) heta hmean)
  · have he0 : eta=0 := le_antisymm (le_of_not_gt hep) heta
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hs : ∑ i, v i=0 := (mul_eq_zero.mp he0).resolve_left (inv_ne_zero hn)
    have hz (i : Fin N) : v i=0 := by
      have hi := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
      rw [hs] at hi
      exact le_antisymm hi (hv i)
    have hqzero := profile_zero (C149.DRE44OnePlane.tau p q) c alpha beta
      (tau_faithful p q hp hq hpq).1.posSemidef hc.le hc1 ha.le (ha.le.trans hab) hab
    simpa only [hz,hqzero,Finset.sum_const_zero,mul_zero] using
      profile_nonneg (repeatedHelper N p q) c alpha beta xi htau.posSemidef hc.le hc1
        ha.le (ha.le.trans hab) hxi

/-- Every literal qubit allocation is an actual repeated-spectrum lower
bound as soon as the independently established qubit profile is identified. -/
theorem literal_allocation_le_repeated_profile {N : ℕ} (hN : 0 < N)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (H : ℝ → ℝ)
    (hH : ∀ z, 0 ≤ z → profile (C149.DRE44OnePlane.tau p q) c alpha beta z = H z)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (xi : ℝ) (hxi : 0 ≤ xi)
    (hmean : (N : ℝ)⁻¹ * ∑ i, v i ≤ xi) :
    (N:ℝ)⁻¹ * ∑ i, H (v i) ≤ profile (repeatedHelper N p q) c alpha beta xi := by
  have hh := allocation_le_repeated_profile hN p q hp hq hpq c alpha beta hc hc1 ha hab
    v hv xi hxi hmean
  simpa only [hH _ (hv _)] using hh

theorem finiteAllocation_le_repeated_profile {N : ℕ} (hN : 0 < N)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (H : ℝ → ℝ)
    (hH : ∀ z, 0 ≤ z → profile (C149.DRE44OnePlane.tau p q) c alpha beta z = H z)
    (hHbeta : H beta = (1 - c ^ 2) * beta)
    (xi : ℝ) (hxi : 0 ≤ xi) (hproduct : (1 - c ^ 2) * xi ≤ H xi) :
    finiteAllocation H (1-c^2) beta N xi ≤
      profile (repeatedHelper N p q) c alpha beta xi := by
  apply finiteAllocation_le H (1-c^2) beta N xi _
  · have hh := literal_allocation_le_repeated_profile hN p q hp hq hpq c alpha beta hc hc1 ha hab
      H hH (fun _ => xi) (fun _ => hxi) xi hxi (constant_mean hN xi).le
    rw [constant_mean hN (H xi)] at hh
    exact hproduct.trans hh
  · intro m hm hmN hy
    obtain ⟨v,hv,hmean,hvalue⟩ := exists_rank_allocation H (1-c^2) beta
      (ha.le.trans hab) hHbeta hN hm hmN xi hy
    rw [← hvalue]
    exact literal_allocation_le_repeated_profile hN p q hp hq hpq c alpha beta hc hc1 ha hab
      H hH v hv xi hxi hmean.le

theorem profile_middle_eq_finiteAllocation {N : ℕ} (hN : 0 < N) (p q c alpha beta : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta)
    (H : ℝ → ℝ)
    (hH : ∀ z, 0 ≤ z → profile (C149.DRE44OnePlane.tau p q) c alpha beta z = H z)
    (hHbeta : H beta = (1 - c ^ 2) * beta)
    (ya ys lambdaA : ℝ)
    (g : AnchorGeometry H
      (fun lambda => supportMax p q c alpha beta lambda (hq.trans hqp) hq hpq hc.le hc1)
      (1 - c ^ 2) beta ya ys (sourceMargin p q c) lambdaA)
    (xi : ℝ) (hxi : ya ≤ xi) (hxib : xi < beta)
    (hproduct : (1 - c ^ 2) * xi ≤ H xi) :
    profile (repeatedHelper N p q) c alpha beta xi =
      finiteAllocation H (1-c^2) beta N xi := by
  exact le_antisymm (profile_middle_upper hN p q c alpha beta hq hqp hpq hc.le hc1 ha hab
    H ya ys lambdaA g xi hxi hxib)
    (finiteAllocation_le_repeated_profile hN p q (hq.trans hqp) hq hpq c alpha beta hc hc1
      ha hab.le H hH hHbeta xi (g.anchor_nonneg.trans hxi) hproduct)

/-- The formula's maximizing list is constructed, including the product
fallback. This theorem does not assume an allocation-domain maximum. -/
theorem exists_maximizing_allocation (H : ℝ → ℝ) (a beta : ℝ)
    (hb : 0 ≤ beta) (hHbeta : H beta = a * beta)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi)
    (hproduct : a * xi ≤ H xi) :
    ∃ v : Fin N → ℝ, (∀ i, 0 ≤ v i) ∧ (N:ℝ)⁻¹ * ∑ i, v i ≤ xi ∧
      (N:ℝ)⁻¹ * ∑ i, H (v i)=finiteAllocation H a beta N xi := by
  classical
  obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.range (N+1)).Nonempty from ⟨0,Finset.mem_range.mpr (by omega)⟩)
    (candidateValue H a beta N xi)
  change finiteAllocation H a beta N xi=candidateValue H a beta N xi m at hmax
  by_cases hmfeas : 1 ≤ m ∧ m ≤ N ∧ 0 ≤ activeInput N m beta xi
  · obtain ⟨v,hv,hmean,hvalue⟩ := exists_rank_allocation H a beta hb hHbeta
      hN hmfeas.1 hmfeas.2.1 xi hmfeas.2.2
    refine ⟨v,hv,hmean.le,?_⟩
    rwa [hmax,candidateValue,ite_eq_left hmfeas]
  · have hmax' : finiteAllocation H a beta N xi=a*xi := by
      simpa only [candidateValue,ite_eq_right hmfeas] using hmax
    have he : H xi=finiteAllocation H a beta N xi :=
      le_antisymm (H_le_finiteAllocation H a beta hN xi hxi) (by rw [hmax']; exact hproduct)
    exact ⟨fun _ => xi,fun _ => hxi,(constant_mean hN xi).le,
      by rw [constant_mean hN (H xi),he]⟩

end C149.GeneralRepeatedAllocationClassical
