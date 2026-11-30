/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE43AnchorScalar
public import LeanPool.C149.C149.ScalarSupportMax
public import LeanPool.C149.C149QubitPhysicalProfileLower
public import LeanPool.C149.AnchorRounding

/-! C149/C003-B DRE39--43: literal fixed-control anchor support.
The only controls used are p=4/5, q=1/5, c=1/2, alpha=1, beta=2.
The radical tangent is proved on the closed angle interval before squaring.
No concavity, derivative/contact, early-input envelope or physical upper is
assumed or asserted. H is the literal maximum in source (39.1). -/

@[expose] public section


noncomputable section

namespace C149.DRE44.FixedAnchorSupport
open C149DRE43AnchorScalar
open C149.DRE44.QubitFaithfulExactLower
open C149.DRE44.QubitPhysicalProfileLower

/-- The maximum of the product and angle branches at the fixed anchor controls. -/
def H (x : ℝ) : ℝ :=
  max ((3/4:ℝ)*min x 2) (angleMaximum (4/5) (1/5) (1/2) 1 2 x)

/-- The maximum of output minus `lambda` times input cost over angles at the fixed anchor
controls. -/
def S (lambda : ℝ) : ℝ :=
  C149.ScalarSupportMax.supportMax (4/5) (1/5) (1/2) 1 2 lambda
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def rad (z : ℝ) : ℝ := Real.sqrt (z*(z-(16/25:ℝ)))
private def m (z : ℝ) : ℝ := (z+rad z)/2
private def w (z : ℝ) : ℝ := 3*z/(3+z)
private def B (z : ℝ) : ℝ := 3/(3+z)
private def R : ℝ := rad anchorZ
private def t : ℝ := (2*anchorZ-(16/25:ℝ))/(2*R)
private def mp : ℝ := (1+t)/2

private theorem anchor_mem : anchorZ ∈ Set.Icc (16/25:ℝ) 1 :=
  ⟨selected_angles_mem.1.le, selected_angles_mem.2.1.le.trans selected_angles_mem.2.2.le⟩

private theorem rad_square (z : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    (rad z)^2=z*(z-(16/25:ℝ)) := by
  apply Real.sq_sqrt
  exact mul_nonneg (by linarith) (sub_nonneg.mpr hz)

private theorem R_pos : 0<R := by
  apply Real.sqrt_pos.mpr
  exact mul_pos (by linarith [selected_angles_mem.1])
    (sub_pos.mpr selected_angles_mem.1)

private theorem t_pos : 0<t := by
  apply div_pos _ (mul_pos (by norm_num) R_pos)
  linarith [selected_angles_mem.1]

/-- The radical tangent has positive ordinate throughout the closed interval.
This sign is established before its square is compared with the radicand. -/
private theorem radical_tangent (z : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    rad z  ≤  R+t*(z-anchorZ) := by
  have hR := R_pos
  have hR2 : R^2=anchorZ*(anchorZ-(16/25:ℝ)) := rad_square _ anchor_mem.1
  have hbase : R+t*((16/25:ℝ)-anchorZ)=
      (16/25:ℝ)*(anchorZ-(16/25:ℝ))/(2*R) := by
    dsimp [t]
    apply (eq_div_iff (ne_of_gt (mul_pos (by norm_num) hR))).mpr
    field_simp [ne_of_gt hR]
    nlinarith only [hR2]
  have hbasepos : 0<R+t*((16/25:ℝ)-anchorZ) := by
    rw [hbase]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr selected_angles_mem.1))
      (mul_pos (by norm_num) hR)
  have hell : 0<R+t*(z-anchorZ) := by
    have hh := mul_nonneg t_pos.le (sub_nonneg.mpr hz)
    nlinarith
  have hid : (R+t*(z-anchorZ))^2-z*(z-(16/25:ℝ))=
      (16/25:ℝ)^2*(z-anchorZ)^2/(4*R^2) := by
    calc
      _ = (R^2-anchorZ*(anchorZ-(16/25:ℝ)))+
          (((2*anchorZ-(16/25:ℝ))^2-4*R^2)*(z-anchorZ)^2)/(4*R^2) := by
        dsimp [t]
        field_simp [ne_of_gt hR]
        ring
      _ = _ := by rw [hR2]; ring
  have hrem : 0 ≤ (16/25:ℝ)^2*(z-anchorZ)^2/(4*R^2) := by positivity
  have hr := rad_square z hz
  have hr0 : 0 ≤ rad z := Real.sqrt_nonneg _
  by_contra hn
  have hh : R+t*(z-anchorZ)<rad z := lt_of_not_ge hn
  have hp := mul_pos (sub_pos.mpr hh) (by linarith : 0<rad z+(R+t*(z-anchorZ)))
  nlinarith [hid]

private theorem m_tangent (z : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    m z ≤ m anchorZ+mp*(z-anchorZ) := by
  have hh := radical_tangent z hz
  change rad z  ≤  rad anchorZ+t*(z-anchorZ) at hh
  dsimp [m,mp]
  nlinarith

/-- Exact rational tangent remainder, valid also at both angle endpoints. -/
private theorem w_tangent (z : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    w z ≤ w anchorZ+(9/(3+anchorZ)^2)*(z-anchorZ) := by
  have hden : 0<3+z := by linarith
  have hsden := anchor_denominator_pos
  have hid : w z-w anchorZ-(9/(3+anchorZ)^2)*(z-anchorZ)=
      -9*(z-anchorZ)^2/((3+z)*(3+anchorZ)^2) := by
    dsimp [w]
    field_simp [ne_of_gt hden,ne_of_gt hsden]
    ring
  have hneg : -9*(z-anchorZ)^2/((3+z)*(3+anchorZ)^2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg (z-anchorZ)]
    · positivity
  linarith

private theorem slope_cancellation :
    9/(3+anchorZ)^2-anchorSlope+((3/4:ℝ)-anchorSlope)*mp=0 := by
  let k : ℝ := (3*Real.sqrt 41-13)/(4*Real.sqrt 41)
  have hspos : 0<Real.sqrt (41:ℝ) := by linarith [sqrt41_bounds.1]
  have hnorm : k*(1+mp)=1 := by
    dsimp [k,mp,t,R,rad]
    rw [sqrt_anchor_angle]
    dsimp [anchorZ]
    have hnum : 3*Real.sqrt (41:ℝ)-13≠0 := by linarith [sqrt41_bounds.1]
    field_simp [ne_of_gt hspos,hnum]
    ring
  have hf := anchorSlopeFormula_eq
  change (3/4:ℝ)+(9/(3+anchorZ)^2-(3/4:ℝ))*k=anchorSlope at hf
  have hh := congrArg (fun y : ℝ => y*(1+mp)) hf
  have he : ((3/4:ℝ)+(9/(3+anchorZ)^2-(3/4:ℝ))*k)*(1+mp)=
      (3/4:ℝ)*(1+mp)+(9/(3+anchorZ)^2-(3/4:ℝ))*(k*(1+mp)) := by ring
  rw [he,hnorm] at hh
  nlinarith only [hh]

private theorem A_nonneg : 0 ≤ (3/4:ℝ)-anchorSlope := by
  linarith [anchorSlope_bounds.2]

private theorem capacity_eq (z : ℝ) : fixedC z=z+m z := by
  dsimp [fixedC,m,rad]
  ring

private theorem objective_anchor :
    w anchorZ-anchorSlope*anchorZ+((3/4:ℝ)-anchorSlope)*m anchorZ=
      anchorValue-anchorSlope := by
  have hc := capacity_at_anchor
  rw [capacity_eq] at hc
  have hv : (3/4:ℝ)*1+(w anchorZ-(3/4:ℝ)*anchorZ)=anchorValue := by
    have hh := anchor_branch_value
    dsimp [branchValue,fixedL] at hh
    dsimp [w]
    nlinarith only [hh]
  nlinarith [congrArg (fun y : ℝ => y*((3/4:ℝ)-anchorSlope)) hc]

private theorem objective_upper (z : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    w z-anchorSlope*z+((3/4:ℝ)-anchorSlope)*m z ≤ anchorValue-anchorSlope := by
  have hw := w_tangent z hz
  have hm := mul_le_mul_of_nonneg_left (m_tangent z hz) A_nonneg
  have hc := congrArg (fun y : ℝ => y*(z-anchorZ)) slope_cancellation
  have hv := objective_anchor
  nlinarith only [hw,hm,hc,hv]

private theorem m_eq (z : ℝ) : C149.OnePlaneScalar.mPlus (4/5) (1/5) z=m z := by
  norm_num [C149.OnePlaneScalar.mPlus,m,rad]

private theorem B_eq (z : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    C149.ScalarSupportMax.bValue (1/2) z=B z := by
  have hd : 3+z≠0 := by linarith
  dsimp [C149.ScalarSupportMax.bValue,C149.ScalarSupportMax.aValue,B]
  field_simp [hd]
  ring

private theorem local_B_eq (z : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    C149.DRE43LocalPhysicalObjective.bValue (1/2) z=B z := by
  exact B_eq z hz

private theorem supportObjective_eq (z : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    C149.ScalarSupportMax.supportObjective (4/5) (1/5) (1/2) 1 2 anchorSlope z=
      w z-anchorSlope*z+((3/4:ℝ)-anchorSlope)*m z := by
  rw [C149.ScalarSupportMax.supportObjective_eq_source_formula,B_eq z hz,m_eq]
  norm_num [C149.ScalarSupportMax.aValue,w,B]
  ring

/-- The actual accepted compact-angle support S, evaluated at the anchor slope.
The maximizer is derived from the existing compact maximum, not supplied. -/
theorem support_at_anchor : S anchorSlope=anchorValue-anchorSlope := by
  apply le_antisymm
  · unfold S C149.ScalarSupportMax.supportMax
    have hz := C149.ScalarSupportMax.maximizer_mem_interval
      (4/5:ℝ) (1/5) (1/2) 1 2 anchorSlope
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hz
    rw [supportObjective_eq _ hz.1]
    exact objective_upper _ hz.1
  · have hz : anchorZ∈Set.Icc (4*(4/5:ℝ)*(1/5)) 1 := by
      norm_num
      exact anchor_mem
    have h := C149.ScalarSupportMax.objective_le_supportMax
      (4/5:ℝ) (1/5) (1/2) 1 2 anchorSlope
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) anchorZ hz
    rw [supportObjective_eq anchorZ anchor_mem.1,objective_anchor] at h
    exact h

private theorem fixedZ_eq (z x : ℝ) (hz : (16 / 25 : ℝ) ≤ z) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x=
      B z*min x z+(3/4:ℝ)*min (max (x-z) 0) (m z) := by
  unfold fixedZValue
  rw [local_B_eq z hz,m_eq]
  norm_num

/-- The two min/max pieces consume at most the input. -/
private theorem pieces_le_input (x z : ℝ) (hz : 0 ≤ z) :
    min x z+min (max (x-z) 0) (m z) ≤ x := by
  by_cases h : x ≤ z
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    have hm : 0 ≤ m z := by dsimp [m,rad]; positivity
    rw [min_eq_left hm]
    linarith
  · have hzx : z ≤ x := le_of_not_ge h
    rw [min_eq_right hzx,max_eq_left (sub_nonneg.mpr hzx)]
    have hh := min_le_left (x-z) (m z)
    linarith only [hh]

/-- Every literal fixed-angle value lies below the same global affine support.
All min/max kinks, the zero input and the saturated tail are included. -/
theorem fixedZ_global_support (z x : ℝ)
    (hz : z ∈ Set.Icc (16 / 25 : ℝ) 1) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x ≤ anchorValue+anchorSlope*(x-1) := by
  have hden : 0<3+z := by linarith [hz.1]
  have hB : (3/4:ℝ) ≤ B z := by
    apply (le_div_iff₀ hden).mpr
    linarith [hz.2]
  have hBl : 0 ≤ B z-anchorSlope := by linarith [A_nonneg]
  let u := min x z
  let v := min (max (x-z) 0) (m z)
  have hsum : u+v ≤ x := pieces_le_input x z (by linarith [hz.1])
  have hu : u ≤ z := min_le_right _ _
  have hv : v ≤ m z := min_le_right _ _
  have h1 := mul_le_mul_of_nonneg_left hu hBl
  have h2 := mul_le_mul_of_nonneg_left hv A_nonneg
  have h3 := mul_le_mul_of_nonneg_left hsum anchorSlope_pos.le
  have hobj := objective_upper z hz.1
  have hw : B z*z=w z := by dsimp [B,w]; ring
  rw [fixedZ_eq z x hz.1]
  change B z*u+(3/4:ℝ)*v ≤ _
  nlinarith only [h1,h2,h3,hobj,hw]

private theorem product_global_support (x : ℝ) (_hx : 0 ≤ x) :
    (3/4:ℝ)*min x 2 ≤ anchorValue+anchorSlope*(x-1) := by
  have hm := min_le_right x (2:ℝ)
  have hmx := min_le_left x (2:ℝ)
  have ha := mul_le_mul_of_nonneg_left hm A_nonneg
  have hl := mul_le_mul_of_nonneg_left hmx anchorSlope_pos.le
  have hv := tangent_residual
  nlinarith only [ha,hl,hv]

/-- Literal H of native (39.1), with the accepted angleMaximum sSup. -/
theorem H_global_support (x : ℝ) (hx : 0 ≤ x) :
    H x ≤ anchorValue+anchorSlope*(x-1) := by
  unfold H
  apply max_le (product_global_support x hx)
  obtain ⟨z,hz,he⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 x
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hz
  rw [←he]
  exact fixedZ_global_support z x hz

private theorem fixedZ_at_capacity (z : ℝ) (hz : z ∈ Set.Icc (16 / 25 : ℝ) 1) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z (fixedC z)=
      branchValue (fixedC z) z := by
  have hz0 : 0 ≤ z := by linarith [hz.1]
  have hm : 0 ≤ m z := by dsimp [m,rad]; positivity
  rw [fixedZ_eq z (fixedC z) hz.1,capacity_eq]
  rw [min_eq_right (by linarith : z ≤ z+m z)]
  have hh : z+m z-z=m z := by ring
  rw [hh,max_eq_left hm,min_self]
  dsimp [branchValue,fixedL,B]
  ring

private theorem fixedZ_le_H (z x : ℝ) (hz : z ∈ Set.Icc (16 / 25 : ℝ) 1) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x ≤ H x := by
  have hb : BddAbove ((fun z => fixedZValue (4/5) (1/5) (1/2) 1 2 z x) ''
      Set.Icc (4*(4/5:ℝ)*(1/5)) 1) := by
    refine ⟨anchorValue+anchorSlope*(x-1),?_⟩
    rintro y ⟨v,hv,rfl⟩
    norm_num at hv
    exact fixedZ_global_support v x hv
  have hz' : z∈Set.Icc (4*(4/5:ℝ)*(1/5)) 1 := by norm_num; exact hz
  have hh := le_csSup hb (show fixedZValue (4/5) (1/5) (1/2) 1 2 z x ∈
      ((fun v => fixedZValue (4/5) (1/5) (1/2) 1 2 v x) ''
        Set.Icc (4*(4/5:ℝ)*(1/5)) 1) from ⟨z,hz',rfl⟩)
  exact hh.trans (le_max_right _ _)

/-- The actual literal H takes the exact accepted anchor value. -/
theorem H_at_anchor : H 1=anchorValue := by
  apply le_antisymm
  · simpa using H_global_support 1 (by norm_num)
  · have hh := fixedZ_le_H anchorZ 1 anchor_mem
    have hv := fixedZ_at_capacity anchorZ anchor_mem
    rw [capacity_at_anchor,anchor_branch_value] at hv
    rwa [hv] at hh

/-- Only a witness lower bound at the midpoint is needed for rounding. -/
theorem midpointValue_le_H : midpointValue ≤ H (3/2) := by
  have hz : midpointZ∈Set.Icc (16/25:ℝ) 1 :=
    ⟨selected_angles_mem.1.le.trans selected_angles_mem.2.1.le,selected_angles_mem.2.2.le⟩
  have hh := fixedZ_le_H midpointZ (3/2) hz
  have hv := fixedZ_at_capacity midpointZ hz
  rw [capacity_at_midpoint,midpoint_branch_value] at hv
  rwa [hv] at hh

theorem literal_anchor_certificate :
    S anchorSlope=anchorValue-anchorSlope ∧ H 1=anchorValue ∧
    ∀ x : ℝ, 0 ≤ x → H x ≤ anchorValue+anchorSlope*(x-1) :=
  ⟨support_at_anchor,H_at_anchor,H_global_support⟩

theorem anchor_multiplier_margin :
    0<anchorSlope ∧ anchorSlope<(3/4:ℝ)-completionDelta := by
  exact ⟨anchorSlope_pos,by linarith [multiplier_margin]⟩

theorem literal_anchor_gain :
    (293/10000:ℝ)<C149DRE43AnchorRounding.anchorGain H (3/4) 2 1 anchorSlope := by
  unfold C149DRE43AnchorRounding.anchorGain
  rw [H_at_anchor]
  norm_num
  exact tangent_residual

theorem literal_rounding_gap :
    (7/10000:ℝ)<C149DRE43AnchorRounding.roundingGap H (3/4) 2 1 := by
  have hh := rounding_gap
  have hm := midpointValue_le_H
  dsimp [C149DRE43AnchorRounding.roundingGap]
  norm_num
  rw [H_at_anchor]
  linarith

theorem literal_tangent_on_anchor_midpoint (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    H x ≤ H 1+anchorSlope*(x-1) := by
  rw [H_at_anchor]
  exact H_global_support x (by linarith [hx.1])

end C149.DRE44.FixedAnchorSupport
