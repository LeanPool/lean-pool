/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralPrintedGrid
public import LeanPool.C149.C149GeneralPrintedRounding
public import LeanPool.C149.C149CertifiedPrintedAnchor
public import LeanPool.C149.C149FourVariantExplicitRanks
public import LeanPool.C149.C149RankFourNumericalCertificate
public import LeanPool.C149.Venue.Shared

/-! Checked versions of the allocation, anchor, rank controls, and rounding claims for C149 v0.6. -/

@[expose] public section

noncomputable section

namespace C149Pilot.Allocation

open Matrix Filter C149.GeneralQubitScalar C149.GeneralAllocationScalar
  C149.GeneralAllocationRankUpper
open C149.GeneralRepeatedAllocationClassical C149.GeneralRateProfile
  C149.TwoEigenvalueGeometricWrapper
open C149.GeneralAllocationAdjacent C149.GeneralAllocationTaylor C149IntegerRounding
open C149.DRE41.FixedOutputUmegaki C149.DRE44.PhysicalProfileSupremum
  C149.FaithfulAllocationComplete
open C149.RankFourSwitch C149.QubitLiteralHDerivatives
open scoped MatrixOrder ComplexOrder Topology

/-- The open-interval contact root and the paper's six sufficient anchor inequalities. -/
structure AnchorAt (P : Params) (ya z : ℝ) : Prop where
  spectrum : P.q < P.p
  noise : 0 < P.c
  exponents : P.alpha < P.beta
  root : z ∈ Set.Ioo P.zs 1 ∧ P.J z = 0
  lower : P.Cap P.zs < ya
  upper : ya < P.Cap z
  midpoint : (P.beta+ya)/2 < P.Cap 1
  slope_pos : 0 < deriv P.H ya
  slope_margin : deriv P.H ya < sourceMargin P.p P.q P.c
  gap : 0 < C149DRE43AnchorRounding.roundingGap P.H P.a P.beta ya

/-- The rank-four piecewise value at the specified crossing s. -/
def rankFourAt (s x : ℝ) : ℝ :=
  if x ≤ s then literalH x else if x ≤ (19/10 : ℝ) then asymmetric x
  else if x ≤ 2 then (3/4 : ℝ)*x else 3/2

private theorem contact_eq_of_root (P : Params) {z : ℝ}
    (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (hz : z ∈ Set.Ioo P.zs 1 ∧ P.J z = 0) :
    P.contactInput hqp hc hab = P.Cap z := by
  change P.Cap (P.contactAngle hqp hc hab) = P.Cap z
  apply congrArg P.Cap
  exact (P.existsUnique_contact hqp hc hab).unique
    ⟨P.contactAngle_mem hqp hc hab, P.J_contactAngle hqp hc hab⟩ hz

private theorem anchor_contact_eq {P : Params} {ya z : ℝ} (h : AnchorAt P ya z) :
    P.contactInput h.spectrum h.noise h.exponents = P.Cap z :=
  contact_eq_of_root P h.spectrum h.noise h.exponents h.root

private theorem native_anchor {P : Params} {ya z : ℝ} (h : AnchorAt P ya z) :
    P.PrintedAnchor ya where
  spectrum := h.spectrum
  noise := h.noise
  exponents := h.exponents
  lower := h.lower
  upper := by rw [anchor_contact_eq h]; exact h.upper
  midpoint := h.midpoint
  slope_pos := h.slope_pos
  slope_margin := h.slope_margin
  gap := h.gap

/-- For every positive block count, the full repeated-spectrum matrix optimum equals the finite
allocation formula at every nonnegative input. -/
theorem repeated_profile_eq_allocationValue (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) :
    profile (repeatedHelper N P.p P.q) P.c P.alpha P.beta xi=
      allocationValue P.H P.a P.beta N xi := by
  exact P.repeated_profile_eq_allocationValue (native_anchor h) hN xi hxi

/-- The optimum is attained among every nonnegative allocation with mean input at most the
budget. -/
theorem repeated_profile_isGreatest (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) :
    IsGreatest (C149.GeneralRepeatedAllocationClassical.scalarAllocationValues P.H N xi)
      (C149.GeneralRateProfile.profile
        (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N P.p P.q)
        P.c P.alpha P.beta xi) := by
  exact P.repeated_profile_isGreatest (native_anchor h) hN xi hxi

/-- The noise tends to zero at each fixed block count. Both input modes and both state domains
have this limit. -/
theorem four_physical_profiles_tendsto_allocationValue (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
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
  exact P.four_physical_profiles_tendsto_allocationValue (native_anchor h) hN kappa K hkappa hK
    sigma0 sigma1 hnoise x xi hxi hxnonneg hx

/-- Saturation includes the endpoint. -/
theorem allocationValue_saturation (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : P.beta ≤ xi) :
    allocationValue P.H P.a P.beta N xi=P.a*P.beta := by
  exact P.allocationValue_saturation (native_anchor h) hN xi hxi

/-- The paper’s exact controls satisfy all six inequalities at anchor input one. -/
theorem certified_anchor : ∃ z : ℝ, AnchorAt C149.CertifiedPrintedAnchor.control 1 z := by
  let P := C149.CertifiedPrintedAnchor.control
  let h : P.PrintedAnchor 1 := C149.CertifiedPrintedAnchor.printedAnchor
  refine ⟨P.contactAngle h.spectrum h.noise h.exponents, h.spectrum, h.noise, h.exponents,
    ⟨P.contactAngle_mem h.spectrum h.noise h.exponents,
      P.J_contactAngle h.spectrum h.noise h.exponents⟩,
    h.lower, h.upper, h.midpoint, h.slope_pos, h.slope_margin, h.gap⟩

/-- At the certified controls there is a unique crossing inside the printed open interval. -/
theorem rank_four_unique_crossing : ∃! s : ℝ, s ∈ Set.Ioo (3/2 : ℝ) (9/5) ∧ delta s = 0 := by
  exact C149.RankFourSwitch.existsUnique_switch

/-- The physical rank-four leading limit has the four displayed branches at the exact crossing. -/
theorem four_variant_rankFour_tendsto (s : ℝ)
    (hs : s ∈ Set.Ioo (3 / 2 : ℝ) (9 / 5)) (he : delta s = 0)
    (domain : StateDomain) (mode : InputMode) (xi : ℝ) (hxi : 0 ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper 2 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (rankFourAt s xi)) := by
  rw [C149.RankFourSwitch.switchInput_unique s hs he]
  exact C149.FourVariantExplicitRanks.four_variant_rankFour_tendsto domain mode xi hxi
    sigma0 sigma1 hkappa hK hnoise x hx0 hx

/-- The crossing has the certified decimal enclosure and the upward jump in one-sided
derivatives exceeds 47/1000. -/
theorem source_rankFour_quantitative_certificate (s : ℝ)
    (hs : s ∈ Set.Ioo (3 / 2 : ℝ) (9 / 5)) (he : delta s = 0) :
    (1.5078395258455228083149281136527265:ℝ) < s ∧
    s < (1.5078395258455228083149283618069103:ℝ) ∧
    (47/1000:ℝ) <
      derivWithin (rankFourAt s) (Set.Ici s) s-
      derivWithin (rankFourAt s) (Set.Iic s) s := by
  rw [C149.RankFourSwitch.switchInput_unique s hs he]
  exact C149.RankFourNumericalCertificate.source_rankFour_quantitative_certificate

/-- At rank eight and input 9/5 every physical variant tends to exactly 8433/6200. -/
theorem four_variant_rankEight_control_tendsto
    (domain : StateDomain) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (9/5:ℝ))) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper 4 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (8433/6200:ℝ)) := by
  exact C149.FourVariantExplicitRanks.four_variant_rankEight_control_tendsto domain mode
    sigma0 sigma1 hkappa hK hnoise x hx

/-- The finite allocation meets the contact chord exactly at integral allocation weights,
including both ends. -/
theorem allocationValue_eq_contactLine_iff_integer_closed (P : Params)
    {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxi : xi ∈ Set.Icc (P.Cap z) P.beta) :
    allocationValue P.H P.a P.beta N xi=
      contactLine P.H P.a P.beta (P.Cap z) xi ↔
      ∃ k : ℤ, (N:ℝ)*theta P.beta (P.Cap z) xi=(k:ℝ) := by
  rw [←anchor_contact_eq h] at hxi ⊢
  exact P.allocationValue_eq_contactLine_iff_integer_closed (native_anchor h) hN xi hxi

/-- On the open chord only the adjacent floor and ceiling candidates and the product fallback
are needed. -/
theorem allocationValue_adjacent (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    {N : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxc : P.Cap z < xi) (hxb : xi < P.beta) :
    allocationValue P.H P.a P.beta N xi=max (P.a*xi)
      (max (candidateValue P.H P.a P.beta N xi
        (Nat.floor ((N:ℝ)*theta P.beta (P.Cap z) xi)))
       (candidateValue P.H P.a P.beta N xi
        (Nat.ceil ((N:ℝ)*theta P.beta (P.Cap z) xi)))) := by
  rw [←anchor_contact_eq h] at hxc ⊢
  exact P.allocationValue_adjacent (native_anchor h) hN xi hxc hxb

/-- After the fixed-rank noise limit, the deficit has a uniform cubic remainder on compact
interior intervals. -/
theorem allocationValue_uniform_rounding (P : Params) {ya z : ℝ} (h : AnchorAt P ya z)
    (L U : ℝ) (hL : P.Cap z < L) (hU : U < P.beta) :
    ∃ C≥0, ∀ᶠ N:ℕ in atTop, ∀ xi∈Set.Icc L U,
      |contactLine P.H P.a P.beta (P.Cap z) xi-
        allocationValue P.H P.a P.beta N xi-
        coefficient P.H P.beta (P.Cap z) xi*
          distanceZ ((N:ℝ)*theta P.beta (P.Cap z) xi)^2/
            (N:ℝ)^2|≤C/(N:ℝ)^3 := by
  rw [←anchor_contact_eq h] at hL ⊢
  exact P.allocationValue_uniform_rounding (native_anchor h) L U hL hU

/-- The coefficient multiplying the squared distance to the integer grid is positive. -/
theorem actual_rounding_coefficient_pos (P : Params)
    (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    {z : ℝ} (hz : z ∈ Set.Ioo P.zs 1 ∧ P.J z = 0)
    (xi : ℝ) (hxb : xi < P.beta) :
    0<coefficient P.H P.beta (P.Cap z) xi := by
  rw [←contact_eq_of_root P hqp hc hab hz]
  exact P.actual_rounding_coefficient_pos hqp hc hab xi hxb

end C149Pilot.Allocation

namespace C149PortBinding

section
open C149.DRE44.QubitPhysicalProfileLower

/-- Literal definition binding for `C149.DRE44.FixedAnchorSupport.H`. -/
theorem fixed_control_curve (x : ℝ) :
    C149.DRE44.FixedAnchorSupport.H x = (
    max ((3/4:ℝ)*min x 2) (angleMaximum (4/5) (1/5) (1/2) 1 2 x)) := by
  rfl
end


section
/-- The fixed paper controls are the five displayed numerical values. -/
theorem fixed_controls :
    C149.CertifiedPrintedAnchor.control.p = 4/5 ∧
    C149.CertifiedPrintedAnchor.control.q = 1/5 ∧
    C149.CertifiedPrintedAnchor.control.c = 1/2 ∧
    C149.CertifiedPrintedAnchor.control.alpha = 1 ∧
    C149.CertifiedPrintedAnchor.control.beta = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
end


section
open C149.GeneralAllocationScalar

/-- The allocation candidate is the attained maximum of the literal finite list. -/
theorem finite_candidate_maximum (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi : ℝ) :
    IsGreatest (candidateValue H a beta N xi '' (↑(Finset.range (N+1)) : Set ℕ))
      (finiteAllocation H a beta N xi) := by
  unfold finiteAllocation
  constructor
  · obtain ⟨i, hi, hvalue⟩ := Finset.exists_mem_eq_sup' _ (candidateValue H a beta N xi)
    exact ⟨i, hi, hvalue.symm⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact Finset.le_sup' (candidateValue H a beta N xi) hi
end

section
open C149.GeneralAllocationAdjacent

/-- Literal definition binding for `C149.GeneralAllocationTaylor.coefficient`. -/
theorem rounding_coefficient (H : ℝ → ℝ) (beta contact xi : ℝ) :
    C149.GeneralAllocationTaylor.coefficient H beta contact xi = (
    -deriv (deriv H) contact*(beta-contact)^2/(2*theta beta contact xi)) := by
  rfl
end

section
open C149.QubitLiteralHDerivatives

/-- Literal definition binding for `C149.RankFourSwitch.asymmetric`. -/
theorem rank_four_asymmetric (x : ℝ) :
    C149.RankFourSwitch.asymmetric x = (
    (3/4:ℝ)+(1/2:ℝ)*literalH (2*x-2)) := by
  rfl
end

section
open C149.RankFourSwitch C149.QubitLiteralHDerivatives

/-- Literal definition binding for `C149Pilot.Allocation.rankFourAt`. -/
theorem rank_four_curve (s x : ℝ) :
    C149Pilot.Allocation.rankFourAt s x = (
    if x ≤ s then literalH x else if x ≤ (19/10 : ℝ) then asymmetric x
      else if x ≤ 2 then (3/4 : ℝ)*x else 3/2) := by
  rfl
end

section


/-- Literal definition binding for `C149DRE43AnchorRounding.roundingGap`. -/
theorem anchor_gap (H : ℝ → ℝ) (a beta ya : ℝ) :
    C149DRE43AnchorRounding.roundingGap H a beta ya = (
    2 * H ((beta + ya) / 2) - H ya - a * beta) := by
  rfl
end

section


/-- Literal definition binding for `C149.DRE43TraceScalar.chi`. -/
theorem trace_loss_coefficient (K : ℝ) :
    C149.DRE43TraceScalar.chi K = (
    if K ≤ 2 then 0 else (Real.sqrt K - Real.sqrt 2) ^ 2 / (K - 1)) := by
  rfl
end

end C149PortBinding
