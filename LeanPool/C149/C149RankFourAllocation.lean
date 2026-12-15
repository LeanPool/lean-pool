/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RankFourSwitch

/-! Actual fixed-control N=2 finite allocation, with the unique exact switch
from the preceding module. The existing physical all-input theorem separately
joins this scalar formula to the supported exact/budget physical limits. -/

@[expose] public section


noncomputable section
namespace C149.RankFourAllocation
open C149.RankFourSwitch C149.QubitLiteralHDerivatives
open C149DRE43AnchorRounding C149DRE43AnchorScalar
open C149.DRE44.FixedAnchorSupport C149.RepeatedAllocationScalar
open C149.RepeatedAllocationProfileUpper

private theorem rankValue_two (x : ℝ) :
    rankValue literalH 2 2 (3/4) 2 x=literalH x := by
  have hy : activeInput 2 2 2 x=x := by norm_num [activeInput]
  rw [rankValue,hy]
  norm_num

private theorem rankValue_one (x : ℝ) :
    rankValue literalH 2 1 (3/4) 2 x=asymmetric x := by
  have hy : activeInput 2 1 2 x=2*x-2 := by norm_num [activeInput]; ring
  rw [rankValue,hy]
  norm_num [asymmetric]
  ring

private theorem product_le_H (x : ℝ) (hx : x ≤ 2) : (3/4:ℝ)*x≤literalH x := by
  have h := le_max_left (((1-(1/2:ℝ)^2))*min x 2)
    (C149.DRE44.QubitPhysicalProfileLower.angleMaximum (4/5) (1/5) (1/2) 1 2 x)
  norm_num [literalH,H,min_eq_left hx] at h ⊢

/-- The under-anchor exclusion compares the same two actual N=2 candidates;
its winning rounded rank is forced to be two. -/
theorem asymmetric_lt_H_early (x : ℝ) (hx : 1 ≤ x) (hx3 : x < (3 / 2 : ℝ)) :
    asymmetric x<literalH x := by
  have hy : activeInput 2 1 2 x<1 := by norm_num [activeInput]; linarith
  have hh := C149.DRE44.LiteralAnchorConcavity.literal_under_anchor_exclusion
    (N:=2) (j:=1) x (by norm_num) (by norm_num) (by norm_num) hx (by linarith) hy
  rcases hh with ⟨hk2,hkN,_,_,_,hgap,hgappos⟩
  have hk : roundedRank 2 2 1 x=2 := by omega
  rw [hk,rankValue_two] at hgap
  have hsupport := H_global_support (2*x-2) (by linarith)
  have ha : asymmetric x≤anchorUpper literalH 2 1 (3/4) 2 1 anchorSlope x := by
    unfold asymmetric anchorUpper anchorGain
    change (3/4:ℝ)+(1/2:ℝ)*H (2*x-2)≤_
    dsimp only [literalH]
    rw [H_at_anchor]
    norm_num
    nlinarith
  linarith

/-- No asymmetric N=2 allocation beats replication before the unique crossing. -/
theorem asymmetric_le_H_before (x : ℝ) (hx : 1 ≤ x) (hxc : x ≤ switchInput) :
    asymmetric x≤literalH x := by
  by_cases he : x<(3/2:ℝ)
  · exact (asymmetric_lt_H_early x hx he).le
  · have hx3 : (3/2:ℝ)≤x := le_of_not_gt he
    have hx9 : x<(9/5:ℝ) := hxc.trans_lt switchInput_spec.1.2
    have hd := delta_strictMono.monotoneOn ⟨hx3,hx9⟩
      ⟨switchInput_spec.1.1.le,switchInput_spec.1.2⟩ hxc
    rw [switchInput_spec.2] at hd
    exact sub_nonpos.mp hd

/-- After crossing and before the qubit product tail, asymmetry wins. -/
theorem H_le_asymmetric_after (x : ℝ) (hxc : switchInput ≤ x) (hx9 : x < (9 / 5 : ℝ)) :
    literalH x≤asymmetric x := by
  have hx3 : (3/2:ℝ)≤x := switchInput_spec.1.1.le.trans hxc
  have hd := delta_strictMono.monotoneOn
    ⟨switchInput_spec.1.1.le,switchInput_spec.1.2⟩ ⟨hx3,hx9⟩ hxc
  rw [switchInput_spec.2] at hd
  exact sub_nonneg.mp hd

/-- Exact finite maximum when the same-input candidate dominates. -/
theorem finiteAllocation_two_before (x : ℝ) (hx : 0 ≤ x) (hxc : x ≤ switchInput) :
    finiteAllocation 2 x=literalH x := by
  have hx2 : x≤2 := by linarith [switchInput_spec.1.2]
  apply le_antisymm
  · apply finiteAllocation_le x (literalH x) (product_le_H x hx2)
    intro m hm hm2 hy
    have hms : m=1 ∨ m=2 := by omega
    rcases hms with rfl|rfl
    · rw [rankValue_one]
      have hx1 : 1≤x := by norm_num [activeInput] at hy; linarith
      exact asymmetric_le_H_before x hx1 hxc
    · rw [rankValue_two]
  · exact H_le_finiteAllocation 2 (by norm_num) x hx

/-- The asymmetric candidate dominates the product whenever its active input
is feasible and at most the product cap. -/
theorem product_le_asymmetric (x : ℝ) (_hx : 1 ≤ x) (hx2 : x ≤ 2) :
    (3/4:ℝ)*x≤asymmetric x := by
  have h := product_le_H (2*x-2) (by linarith)
  unfold asymmetric
  linarith

/-- The exact finite maximum follows the asymmetric allocation until its
active qubit reaches the product tail at input9/5. -/
theorem finiteAllocation_two_middle (x : ℝ) (hxc : switchInput ≤ x)
    (hx19 : x ≤ (19 / 10 : ℝ)) : finiteAllocation 2 x=asymmetric x := by
  have hx1 : 1≤x := by linarith [switchInput_spec.1.1]
  have hx2 : x≤2 := by linarith
  apply le_antisymm
  · apply finiteAllocation_le x (asymmetric x) (product_le_asymmetric x hx1 hx2)
    intro m hm hm2 hy
    have hms : m=1 ∨ m=2 := by omega
    rcases hms with rfl|rfl
    · rw [rankValue_one]
    · rw [rankValue_two]
      by_cases hx9 : x<(9/5:ℝ)
      · exact H_le_asymmetric_after x hxc hx9
      · dsimp only [literalH]
        rw [C149.QubitProductTail.H_product_tail x (le_of_not_gt hx9),min_eq_left hx2]
        exact product_le_asymmetric x hx1 hx2
  · have hy : 0≤activeInput 2 1 2 x := by norm_num [activeInput]; linarith
    have h := rankValue_le_finiteAllocation (N:=2) (m:=1) x
      (by norm_num) (by norm_num) hy
    rwa [rankValue_one] at h

/-- Once the active input is in the qubit tail, the two candidates coincide
with the product line until saturation. -/
theorem finiteAllocation_two_tail (x : ℝ) (hx19 : (19 / 10 : ℝ) ≤ x) (hx2 : x ≤ 2) :
    finiteAllocation 2 x=(3/4:ℝ)*x := by
  have hH : literalH x=(3/4:ℝ)*x := by
    dsimp only [literalH]
    rw [C149.QubitProductTail.H_product_tail x (by linarith),min_eq_left hx2]
  have ha : asymmetric x=(3/4:ℝ)*x := by
    unfold asymmetric
    dsimp only [literalH]
    rw [C149.QubitProductTail.H_product_tail (2*x-2) (by linarith),
      min_eq_left (by linarith : 2*x-2≤(2:ℝ))]
    ring
  apply le_antisymm
  · apply finiteAllocation_le x ((3/4:ℝ)*x) le_rfl
    intro m hm hm2 hy
    have hms : m=1 ∨ m=2 := by omega
    rcases hms with rfl|rfl
    · rw [rankValue_one,ha]
    · rw [rankValue_two,hH]
  · exact product_le_finiteAllocation 2 x

/-- Source equation(6.rankfour) with an exact, uniquely specified crossing.
The decimal enclosure and >47/1000 jump estimate are deliberately unclaimed. -/
def rankFourValue (x : ℝ) : ℝ :=
  if x≤ switchInput then literalH x else
    if x≤(19/10:ℝ) then asymmetric x else
      if x≤2 then (3/4:ℝ)*x else 3/2

theorem allocationValue_two_piecewise (x : ℝ) (hx : 0 ≤ x) :
    allocationValue 2 x=rankFourValue x := by
  unfold rankFourValue
  split_ifs with hxc hx19 hx2
  · have hx2 : x≤2 := by linarith [switchInput_spec.1.2]
    rw [allocationValue,ite_eq_left hx2,finiteAllocation_two_before x hx hxc]
  · have hx2 : x≤2 := by linarith
    rw [allocationValue,ite_eq_left hx2,finiteAllocation_two_middle x (lt_of_not_ge hxc).le hx19]
  · rw [allocationValue,ite_eq_left hx2,finiteAllocation_two_tail x (lt_of_not_ge hx19).le hx2]
  · rw [allocationValue,ite_eq_right hx2]

/-- Ordinary left derivative of the resulting scalar allocation at its switch. -/
theorem hasDerivWithinAt_rankFour_left :
    HasDerivWithinAt rankFourValue (deriv literalH switchInput)
      (Set.Iic switchInput) switchInput := by
  have hx : switchInput ∈ Set.Ioo (24/25:ℝ) (9/5) :=
    ⟨by linarith [switchInput_spec.1.1],switchInput_spec.1.2⟩
  have hh : HasDerivWithinAt literalH (deriv literalH switchInput)
      (Set.Iic switchInput) switchInput :=
    (differentiableAt_literalH_interior _ hx).hasDerivAt.hasDerivWithinAt
  apply hh.congr_of_mem
  · intro y hy
    exact ite_eq_left hy
  · exact Set.mem_Iic.mpr (le_refl switchInput)

/-- Ordinary right derivative of the resulting scalar allocation. The local
upper bound19/10 is used only as a neighborhood of the interior crossing. -/
theorem hasDerivWithinAt_rankFour_right :
    HasDerivWithinAt rankFourValue (deriv asymmetric switchInput)
      (Set.Ici switchInput) switchInput := by
  have hcut : switchInput<(19/10:ℝ) := by linarith [switchInput_spec.1.2]
  have hlocal : HasDerivWithinAt rankFourValue (deriv asymmetric switchInput)
      (Set.Icc switchInput (19/10:ℝ)) switchInput := by
    have hh : HasDerivWithinAt asymmetric (deriv asymmetric switchInput)
        (Set.Icc switchInput (19/10:ℝ)) switchInput :=
      (hasDerivAt_asymmetric _ switchInput_spec.1).differentiableAt.hasDerivAt.hasDerivWithinAt
    apply hh.congr_of_mem
    · intro y hy
      unfold rankFourValue
      by_cases hyc : y≤ switchInput
      · rw [ite_eq_left hyc]
        have he : y=switchInput := le_antisymm hyc hy.1
        rw [he]
        have hz := switchInput_spec.2
        change asymmetric switchInput-literalH switchInput=0 at hz
        exact (sub_eq_zero.mp hz).symm
      · rw [ite_eq_right hyc,ite_eq_left hy.2]
    · exact ⟨le_rfl,hcut.le⟩
  have hnb : Set.Iic (19/10:ℝ) ∈ nhds switchInput := Iic_mem_nhds hcut
  exact (hasDerivWithinAt_inter hnb).mp hlocal

/-- The exact one-sided derivative jump of the actual leading allocation
function is positive. No quantitative47/1000 lower bound is asserted. -/
theorem rankFour_derivative_jump_pos :
    0<derivWithin rankFourValue (Set.Ici switchInput) switchInput-
      derivWithin rankFourValue (Set.Iic switchInput) switchInput := by
  rw [hasDerivWithinAt_rankFour_right.derivWithin (uniqueDiffWithinAt_Ici _),
    hasDerivWithinAt_rankFour_left.derivWithin (uniqueDiffWithinAt_Iic _)]
  exact derivative_jump_pos

theorem rankFour_not_differentiableAt_switch :
    ¬DifferentiableAt ℝ rankFourValue switchInput := by
  intro hd
  have h := rankFour_derivative_jump_pos
  rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),sub_self] at h
  exact lt_irrefl 0 h

open Matrix Filter
open scoped Topology
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper

/-- The accepted fixed-control physical exact/budget limit now has the
explicit rank-four expression at every finite nonnegative input. This uses
the supported physical domain and N fixed before the noise limit. -/
theorem physical_profile_rankFour_tendsto
    (xi : ℝ) (hxi : 0 ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper 2 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (rankFourValue xi)) := by
  simpa only [allocationValue_two_piecewise xi hxi] using
    C149.RepeatedAllocationComplete.physical_profile_allocation_tendsto
      2 (by norm_num) xi hxi mode sigma0 sigma1 hkappa hK hnoise x hx0 hx

end C149.RankFourAllocation
