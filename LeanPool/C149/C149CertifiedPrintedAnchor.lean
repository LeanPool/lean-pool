/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PrintedAnchor
public import LeanPool.C149.C149QubitLiteralHContact
public import LeanPool.C149.C149QubitRankUpper

/-! The manuscript's exact rational control satisfies the general printed
anchor assumptions at ya=1. The actual generic contact ordering is proved
from its sign theorem and the exact certified tangent residual, not assumed
from a numerical contact value or identified by a default-value convention. -/

@[expose] public section


noncomputable section
namespace C149.CertifiedPrintedAnchor
open C149.GeneralQubitScalar C149.GeneralQubitScalar.Params
open C149DRE43AnchorScalar

/-- The printed anchor with `p = 4/5`, `q = 1/5`, `c = 1/2`, `alpha = 1` and `beta = 2`. -/
def control : Params where
  p := 4/5
  q := 1/5
  c := 1/2
  alpha := 1
  beta := 2
  hp := by norm_num
  hq := by norm_num
  hqp := by norm_num
  hpq := by norm_num
  hc := by norm_num
  hc1 := by norm_num
  ha := by norm_num
  hab := by norm_num

theorem H_eq : control.H=C149.DRE44.FixedAnchorSupport.H := by
  funext xi
  norm_num [Params.H,Params.a,C149.ScalarSupportMax.aValue,control,
    C149.DRE44.FixedAnchorSupport.H]

theorem a_eq : control.a=(3/4:ℝ) := by
  norm_num [Params.a,C149.ScalarSupportMax.aValue,control]

theorem zs_eq : control.zs=(16/25:ℝ) := by
  have h := branchStart_eq
  simpa only [branchStart,Params.zs,Params.d,Params.t,Params.a,
    C149.ScalarSupportMax.aValue,control,
    show 1-(1/2:ℝ)^2=(3/4:ℝ) by norm_num,
    show 4*(4/5:ℝ)*(1/5)=(16/25:ℝ) by norm_num] using h

theorem Cap_eq (z : ℝ) : control.Cap z=fixedC z := by
  norm_num [Params.Cap,C149.ScalarSupportMax.capacity,C149.OnePlaneScalar.mPlus,
    control,fixedC]
  ring

theorem capacity_start : control.Cap control.zs=(24/25:ℝ) := by
  rw [zs_eq,Cap_eq]
  norm_num [fixedC]

theorem capacity_one : control.Cap 1=(9/5:ℝ) := by
  rw [Cap_eq]
  exact capacity_at_one

theorem derivative_anchor : deriv control.H 1=anchorSlope := by
  rw [H_eq]
  have h := C149.QubitLiteralHDerivatives.hasDerivAt_literalH_capacity
    C149.DRE46Scalar.z1 C149.QubitUniqueContact.d_lt_z1 C149.QubitUniqueContact.z1_lt_one
  rw [C149.QubitLateScalar.C_at_anchor,C149.QubitLateScalar.slope_z1_eq_anchorSlope] at h
  exact h.deriv

/-- The exact accepted residual places 1 strictly before the actual generic
contact chosen by its existence theorem. No approximate contact is supplied. -/
theorem anchor_before_generic_contact :
    (1:ℝ)<control.contactInput (by norm_num [control]) (by norm_num [control])
      (by norm_num [control]) := by
  have hy : (1:ℝ)∈Set.Ioo (control.Cap control.zs) (control.Cap 1) := by
    rw [capacity_start,capacity_one]
    norm_num
  have hp : 0<control.tangentResidual 1 := by
    unfold Params.tangentResidual
    rw [derivative_anchor,H_eq,a_eq,C149.DRE44.FixedAnchorSupport.H_at_anchor]
    change 0<anchorValue+((2:ℝ)-1)*anchorSlope-(3/4:ℝ)*2
    linarith [tangent_residual]
  by_contra hn
  have hle := le_of_not_gt hn
  rcases eq_or_lt_of_le hle with he | hl
  · have hz := control.tangentResidual_contact (by norm_num [control])
      (by norm_num [control]) (by norm_num [control])
    rw [he] at hz
    linarith
  · have hs := control.tangentResidual_neg_after (by norm_num [control])
      (by norm_num [control]) (by norm_num [control]) 1 hy hl
    linarith

/-- The certified rational control discharges every general source anchor
condition, including strict contact, midpoint, multiplier and rounding gaps. -/
theorem printedAnchor : control.PrintedAnchor 1 := by
  refine ⟨by norm_num [control],by norm_num [control],by norm_num [control],?_,
    anchor_before_generic_contact,?_,?_,?_,?_⟩
  · rw [capacity_start]
    norm_num
  · rw [capacity_one]
    norm_num [control]
  · rw [derivative_anchor]
    exact anchorSlope_pos
  · rw [derivative_anchor]
    change anchorSlope<C149.QubitRankUpper.sourceMargin
    rw [C149.QubitRankUpper.sourceMargin_eq]
    exact C149.DRE44.FixedAnchorSupport.anchor_multiplier_margin.2
  · rw [H_eq,a_eq]
    change 0<C149DRE43AnchorRounding.roundingGap C149.DRE44.FixedAnchorSupport.H (3/4) 2 1
    linarith [C149.DRE44.FixedAnchorSupport.literal_rounding_gap]

end C149.CertifiedPrintedAnchor
