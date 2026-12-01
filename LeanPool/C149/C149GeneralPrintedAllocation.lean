/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PrintedAnchor

/-!
Exact finite allocation values and their relation to the four physical profiles.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology
namespace C149.GeneralQubitScalar.Params
open C149.GeneralAllocationScalar C149.GeneralAllocationRankUpper
open C149.GeneralRepeatedAllocationClassical C149.GeneralRateProfile
open C149.TwoEigenvalueGeometricWrapper C149.GeneralRepeatedAllocationLower
variable (P : C149.GeneralQubitScalar.Params)

/-- All nonnegative inputs, all positive block counts, literal source rate
profile. The only additional regime assumptions are the printed anchor tests. -/
theorem repeated_profile_eq_allocationValue {ya : ℝ} (h : P.PrintedAnchor ya)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) :
    profile (repeatedHelper N P.p P.q) P.c P.alpha P.beta xi=
      allocationValue P.H P.a P.beta N xi := by
  have hg := P.printedAnchor_geometry h
  have hHbeta : P.H P.beta=P.a*P.beta := P.H_product P.beta ⟨P.Cap_one_le_beta,le_rfl⟩
  have hsat : profile (repeatedHelper N P.p P.q) P.c P.alpha P.beta xi≤P.a*P.beta :=
    profile_saturation_upper hN P.p P.q P.c P.alpha P.beta P.hq h.spectrum P.hpq P.hc P.hc1
      P.ha h.exponents (hg.slope.1.trans hg.slope.2) (P.Cap 1) P.Cap_one_le_beta P.S_zero xi hxi
  by_cases hxb : xi≤P.beta
  · rw [allocationValue, ite_eq_left hxb]
    have hlo := finiteAllocation_le_repeated_profile hN P.p P.q P.hp P.hq P.hpq
      P.c P.alpha P.beta h.noise P.hc1 P.ha P.hab P.H (P.profile_eq_H) hHbeta xi hxi
      (P.H_ge_product xi hxb)
    apply le_antisymm _ hlo
    by_cases hxa : xi≤ya
    · exact (P.repeated_profile_le_H_through_anchor N hN h.spectrum h.noise h.exponents
        ya h.upper xi ⟨hxi,hxa⟩).trans (H_le_finiteAllocation P.H P.a P.beta hN xi hxi)
    · by_cases hxb' : xi<P.beta
      · exact profile_middle_upper hN P.p P.q P.c P.alpha P.beta P.hq h.spectrum P.hpq
          P.hc P.hc1 P.ha h.exponents P.H ya (P.Cap 1) (deriv P.H ya) hg xi
          (le_of_not_ge hxa) hxb'
      · have he : xi=P.beta := le_antisymm hxb (le_of_not_gt hxb')
        exact hsat.trans (by rw [he]; exact product_le_finiteAllocation P.H P.a P.beta N P.beta)
  · rw [allocationValue,ite_eq_right hxb]
    apply le_antisymm hsat
    have htau := repeatedHelper_posDef N hN P.p P.q P.hp P.hq
    have hprod := C149.GeneralRawPadding.product_output_le_profile (repeatedHelper N P.p P.q)
      htau.posSemidef (repeatedHelper_trace_one hN P.p P.q P.hpq) P.c P.alpha P.beta xi
      P.hc P.hc1 P.ha.le P.beta_pos.le hxi
    simpa [min_eq_right (le_of_not_ge hxb),a,C149.ScalarSupportMax.aValue] using hprod

/-- The finite allocation formula is the actual attained maximum over every
nonnegative allocation list with average input at most xi. -/
theorem allocationValue_isGreatest {ya : ℝ} (h : P.PrintedAnchor ya)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) :
    IsGreatest (scalarAllocationValues P.H N xi) (allocationValue P.H P.a P.beta N xi) := by
  constructor
  · by_cases hxb : xi≤P.beta
    · rw [allocationValue, ite_eq_left hxb]
      exact exists_maximizing_allocation P.H P.a P.beta P.beta_pos.le
        (P.H_product P.beta ⟨P.Cap_one_le_beta,le_rfl⟩) hN xi hxi (P.H_ge_product xi hxb)
    · refine ⟨fun _=>P.beta,fun _=>P.beta_pos.le,?_,?_⟩
      · rw [constant_mean hN P.beta]; exact le_of_not_ge hxb
      · rw [constant_mean hN (P.H P.beta),P.H_product P.beta ⟨P.Cap_one_le_beta,le_rfl⟩,
          allocationValue,ite_eq_right hxb]
  · intro y hy
    obtain ⟨v,hv,hm,he⟩ := hy
    rw [←he,←P.repeated_profile_eq_allocationValue h hN xi hxi]
    exact literal_allocation_le_repeated_profile hN P.p P.q P.hp P.hq P.hpq
      P.c P.alpha P.beta h.noise P.hc1 P.ha P.hab P.H (P.profile_eq_H) v hv xi hxi hm

/-- Source noise tends to zero first at each fixed N. Both exact/budget
modes, each with the full supported and faithfully restricted domain, converge
to the same literal attained maximum, on arbitrary eventually nonnegative paths. -/
theorem four_physical_profiles_tendsto_allocationValue {ya : ℝ} (h : P.PrintedAnchor ya)
    {N : ℕ} (hN : 0 < N) (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise P.c P.alpha P.beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi) (hxnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T:ℝ=>x T/T) atTop (𝓝 xi)) :
    ∀ mode : C149.DRE44.PhysicalProfileSupremum.InputMode,
      Tendsto (fun T=>C149.DRE44.PhysicalProfileSupremum.noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N P.p P.q) mode (x T)/T) atTop
        (𝓝 (allocationValue P.H P.a P.beta N xi)) ∧
      Tendsto (fun T=>C149.DRE44.FaithfulProfileDomain.faithfulNoisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N P.p P.q) mode (x T)/T) atTop
        (𝓝 (allocationValue P.H P.a P.beta N xi)) := by
  let : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl ⟨0,hN⟩⟩
  rw [←P.repeated_profile_eq_allocationValue h hN xi hxi]
  exact C149.GeneralPhysicalProfileLimit.four_physical_profiles_tendsto
    (repeatedHelper N P.p P.q) (repeatedHelper_posDef N hN P.p P.q P.hp P.hq)
    (repeatedHelper_trace_one hN P.p P.q P.hpq) P.alpha P.beta P.ha P.hab P.c h.noise P.hc1
    kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hxnonneg hx

end C149.GeneralQubitScalar.Params
