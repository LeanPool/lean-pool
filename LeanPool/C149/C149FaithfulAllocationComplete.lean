/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FaithfulProfileDomain
public import LeanPool.C149.C149FaithfulExactNonempty
public import LeanPool.C149.C149RepeatedFaithfulWitnessPath
public import LeanPool.C149.C149RepeatedVariationalAllocation

/-! Actual faithful-restricted and supported exact/budget profile limits at the
certified controls, for every fixed repeated helper and finite input ratio.
All four domains share helper, cost, source noise and input path. Faithful
nonemptiness is proved at every finite nonnegative exact cost, including zero. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.FaithfulAllocationComplete
open C149.DRE44.PhysicalProfileSupremum C149.TwoEigenvalueGeometricWrapper
open C149.DRE41.FixedOutputUmegaki
open C149.DRE44.FixedAnchorSupport C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.FaithfulProfileDomain C149.DRE44.FaithfulExactNonempty
open C149.RepeatedAllocationScalar C149.RepeatedAllocationProfileUpper
open C149.RepeatedAllocationLower C149.RepeatedAllocationCandidates
open C149.RepeatedVariationalAllocation C149.RepeatedFaithfulWitnessPath
open C149DRE43AnchorRounding

/-- The finite maximizing construction can spend exactly the requested leading
budget. This strengthens mean<=xi attainment without assuming H monotonicity. -/
theorem exists_exact_mean_maximizing_allocation {N : ℕ} (hN : 0 < N)
    (xi : ℝ) (hxi : 0 ≤ xi) :
    ∃ v : Fin N → ℝ, (∀ i,0≤v i) ∧
      (N:ℝ)⁻¹ * ∑ i, v i = xi ∧
      (N:ℝ)⁻¹ * ∑ i, H (v i)=allocationValue N xi := by
  classical
  by_cases hxi2 : xi≤2
  · have hne : (Finset.range (N+1)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
    obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup' hne (candidateValue N xi)
    change finiteAllocation N xi=candidateValue N xi m at hmax
    by_cases ha : 1 ≤ m ∧ m ≤ N ∧ 0≤activeInput N m 2 xi
    · obtain ⟨v,hv,hmean,hvalue⟩ := exists_rank_allocation hN ha.1 ha.2.1 xi ha.2.2
      refine ⟨v,hv,hmean,?_⟩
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
      · exact constant_allocation_mean hN xi
      · rw [constant_allocation_mean hN (H xi),he,allocationValue,ite_eq_left hxi2]
  · refine ⟨fun _ => xi,fun _ => hxi,?_,?_⟩
    · exact constant_allocation_mean hN xi
    · rw [constant_allocation_mean hN (H xi),allocationValue,ite_eq_right hxi2,
        C149.QubitProductTail.H_product_tail xi (by linarith),min_eq_right (by linarith : 2≤xi)]
      norm_num

/-- Genuine faithful nonemptiness at every finite source input. -/
theorem faithful_domain_nonempty
    (N : ℕ) (hN : 0 < N) (mode : InputMode) (x : ℝ) (hx : 0 ≤ x) :
    (faithfulAdmissiblePairs (repeatedHelper N (4/5) (1/5)) mode x).Nonempty := by
  obtain ⟨P,hP,hC,hR⟩ := repeatedHelper_faithful_nonempty N hN (4/5) (1/5)
    (by norm_num) (by norm_num) (by norm_num) mode x hx
  exact ⟨P,hP,hC,hR⟩

/-- Both faithfulness and the exact requested cost survive on the same path. -/
theorem exists_faithful_maximizing_path
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 < xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ P : ℝ → PSDPair (Fin N ⊕ Fin N),
      (∀ᶠ T : ℝ in atTop,
        P T ∈ faithfulAdmissiblePairs (repeatedHelper N (4/5) (1/5)) mode (x T)) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T)
        atTop (𝓝 (allocationValue N xi)) := by
  obtain ⟨v,hv,hmean,hvalue⟩ := exists_exact_mean_maximizing_allocation hN xi hxi.le
  obtain ⟨P,hP,hl⟩ := exists_faithful_allocation_path hN v hv xi hxi hmean
    sigma0 sigma1 hkappa hK hnoise x hx
  refine ⟨P,?_,?_⟩
  · filter_upwards [hP] with T hT
    refine ⟨⟨hT.2.2.1,hT.2.2.2.1,?_⟩,hT.1,hT.2.1⟩
    cases mode with
    | exact => exact hT.2.2.2.2
    | budget => exact hT.2.2.2.2.le
  · rwa [hvalue] at hl

/-- The faithful profile has the same actual zero-input upper and lower,
including arbitrary eventually nonnegative sublinear requested inputs. -/
theorem faithful_profile_nonneg_and_le_supported
    (N : ℕ) (hN : 0 < N) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T) :
    ∀ᶠ T : ℝ in atTop,
      0 ≤ faithfulNoisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T ∧
      faithfulNoisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T ≤
        noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
  let : NeZero N := ⟨hN.ne'⟩
  have htau := repeatedHelper_posDef N hN (4/5) (1/5) (by norm_num) (by norm_num)
  have ht := repeatedHelper_trace_one hN
  filter_upwards [hnoise,hx0,eventually_gt_atTop (0:ℝ)] with T hn hxT hT
  obtain ⟨P,hP⟩ := faithful_domain_nonempty N hN mode (x T) hxT
  have hb := noisyOutputValues_bddAbove _ htau ht mode (x T) (sigma0 T) (sigma1 T)
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*1)) (kappa*Real.exp (-T*2))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1
  have hnon := C149.DRE40EarlyB.ScalarLower.noisyOutputValue_nonneg _ htau ht mode (x T) P hP.1
    (sigma0 T) (sigma1 T) hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*1)) (kappa*Real.exp (-T*2))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1
  have hs := faithfulWitness_normalized_sandwich (sigma0 T) (sigma1 T)
    _ mode (x T) T hT P hP hb
  exact ⟨(div_nonneg hnon hT.le).trans hs.1,hs.2⟩

/-- The actual faithfully restricted exact/budget profile converges to the
same allocation value for every fixed N and every finite nonnegative ratio. -/
theorem faithful_profile_allocation_tendsto
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (allocationValue N xi)) := by
  let : NeZero N := ⟨hN.ne'⟩
  have hu := C149.RepeatedAllocationComplete.physical_profile_allocation_tendsto
    N hN xi hxi mode sigma0 sigma1 hkappa hK hnoise x hx0 hx
  by_cases hz : xi=0
  · subst xi
    rw [C149.RepeatedAllocationComplete.allocationValue_zero N hN] at hu ⊢
    have hs := faithful_profile_nonneg_and_le_supported N hN mode sigma0 sigma1 hkappa hnoise x hx0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hs.mono (fun _ h => h.1)) (hs.mono (fun _ h => h.2))
  · obtain ⟨P,hP,hl⟩ := exists_faithful_maximizing_path N hN xi (lt_of_le_of_ne hxi (Ne.symm hz))
      mode sigma0 sigma1 hkappa hK hnoise x hx
    have htau := repeatedHelper_posDef N hN (4/5) (1/5) (by norm_num) (by norm_num)
    have ht := repeatedHelper_trace_one hN
    have hb := (sourceNoise_outputValues_bddAbove _ htau ht (1/2) 1 2 kappa K hkappa
      sigma0 sigma1 hnoise mode x).mono (fun _ h => h.1)
    exact faithfulProfile_tendsto_of_witness_and_supported _ mode x sigma0 sigma1 P hP hb
      (allocationValue N xi) hl hu

/-- The state-domain choice combines with the existing exact/budget input
mode to name all four manuscript profile variants without changing the cost. -/
inductive StateDomain where
  | supported
  | faithful
  deriving DecidableEq

/-- Select the supported or faithful noisy profile for the given state domain and input mode. -/
def physicalProfile (domain : StateDomain)
    {H : Type*} [Fintype H] [DecidableEq H]
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ) (tau : Matrix H H ℂ)
    (mode : InputMode) (x : ℝ) : ℝ :=
  match domain with
  | .supported => noisyProfile sigma0 sigma1 tau mode x
  | .faithful => faithfulNoisyProfile sigma0 sigma1 tau mode x

/-- Public four-variant limit at the certified controls. Each domain retains
all coherent inputs allowed by its stated support/faithfulness condition. -/
theorem four_variant_allocation_tendsto
    (domain : StateDomain) (mode : InputMode)
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (allocationValue N xi)) := by
  cases domain with
  | supported =>
    exact C149.RepeatedAllocationComplete.physical_profile_allocation_tendsto
      N hN xi hxi mode sigma0 sigma1 hkappa hK hnoise x hx0 hx
  | faithful =>
    exact faithful_profile_allocation_tendsto N hN xi hxi mode sigma0 sigma1
      hkappa hK hnoise x hx0 hx

/-- The public limit written directly as the manuscript's attained maximum
of literal H over all nonnegative average-budget allocations. -/
theorem four_variant_variational_tendsto
    (domain : StateDomain) (mode : InputMode)
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T) atTop
      (𝓝 (sSup (scalarAllocationValues N xi))) := by
  rw [scalarAllocation_sSup hN xi hxi]
  exact four_variant_allocation_tendsto domain mode N hN xi hxi
    sigma0 sigma1 hkappa hK hnoise x hx0 hx

/-- For a positive limiting ratio no separate eventual-nonnegativity premise
is required; the zero endpoint keeps that genuine admissible-domain condition. -/
theorem four_variant_positive_variational_tendsto
    (domain : StateDomain) (mode : InputMode)
    (N : ℕ) (hN : 0 < N) (xi : ℝ) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T) atTop
      (𝓝 (sSup (scalarAllocationValues N xi))) := by
  have hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_order.mp hx).1 0 hxi] with T hT hxT
    exact le_of_lt ((div_pos_iff_of_pos_right hT).mp hxT)
  exact four_variant_variational_tendsto domain mode N hN xi hxi.le
    sigma0 sigma1 hkappa hK hnoise x hx0 hx

/-- A one-block exact-mean allocation has no allocation choice: the target
is literally the fixed-control qubit H. -/
theorem allocationValue_one (xi : ℝ) (hxi : 0 ≤ xi) : allocationValue 1 xi = H xi := by
  obtain ⟨v,hv,hm,hval⟩ := exists_exact_mean_maximizing_allocation
    (N := 1) (by norm_num) xi hxi
  have hv0 : v 0 = xi := by simpa using hm
  simpa [hv0] using hval.symm

/-- The same public four variants reduce to literal H for one physical
high-low helper plane, without another conditional scalar-profile join. -/
theorem four_variant_oneplane_tendsto
    (domain : StateDomain) (mode : InputMode) (xi : ℝ) (hxi : 0 ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (H xi)) := by
  rw [←allocationValue_one xi hxi]
  exact four_variant_allocation_tendsto domain mode 1 (by norm_num) xi hxi
    sigma0 sigma1 hkappa hK hnoise x hx0 hx

end C149.FaithfulAllocationComplete
