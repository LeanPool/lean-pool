/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RankFourAllocation

/-! Exact rational certificates for the manuscript's fixed-control rank-four
switch bracket and quantitative upward jump. Rational source angles eliminate
radicals algebraically; all numeric inequalities are checked by the kernel. -/

@[expose] public section


noncomputable section
namespace C149.RankFourNumericalCertificate
open C149.DRE46Scalar C149.QubitLateScalar C149.QubitLiteralHDerivatives
open C149.RankFourSwitch C149.RankFourAllocation

/-- Rational parametrization of the original source angle, not a second root. -/
def angle (t : ℝ) : ℝ := 16/(25*(1-t^2))
/-- Evaluate the late-branch capacity at the rationally parametrized angle `angle t`. -/
def capacity (t : ℝ) : ℝ := 8*(3+t)/(25*(1-t^2))
/-- Evaluate the late-branch output at `angle t` using the rational form of its radical. -/
def output (t : ℝ) : ℝ := 3*angle t/(3+angle t)+(3/8:ℝ)*angle t*(1+t)
/-- Evaluate the late-branch slope at `angle t` using the rational form of the mass derivative. -/
def slopeValue (t : ℝ) : ℝ :=
  (9/(3+angle t)^2+(3/4:ℝ)*(1+t)^2/(4*t))/(1+(1+t)^2/(4*t))

lemma angle_mem (t : ℝ) (ht : 0 < t) (ht6 : t < (3 / 5 : ℝ)) :
    angle t ∈ Set.Ioo d 1 := by
  have hden : 0<25*(1-t^2) := by nlinarith
  constructor
  · unfold angle
    apply (lt_div_iff₀ hden).2
    dsimp [d]
    nlinarith [sq_pos_of_pos ht]
  · unfold angle
    apply (div_lt_iff₀ hden).2
    nlinarith

lemma radical_angle (t : ℝ) (ht : 0 < t) (ht6 : t < (3 / 5 : ℝ)) :
    R (angle t)=angle t*t := by
  have hv := angle_mem t ht ht6
  have hR := R_sq (angle t) hv.1.le
  have hR0 : 0≤R (angle t) := Real.sqrt_nonneg _
  have hv0 : 0<angle t := by have := hv.1; dsimp [d] at *; linarith
  have hden : 25*(1-t^2)≠0 := ne_of_gt (by nlinarith : 0<25*(1-t^2))
  have he : angle t*(1-t^2)=d := by
    unfold angle
    dsimp [d]
    field_simp [show 1-t^2≠0 by nlinarith]
  have hs : (angle t*t)^2=angle t*(angle t-d) := by
    nlinarith [he]
  have hp : 0<angle t*t := mul_pos hv0 ht
  nlinarith

lemma capacity_angle (t : ℝ) (ht : 0 < t) (ht6 : t < (3 / 5 : ℝ)) :
    C (angle t)=capacity t := by
  change angle t+(angle t+R (angle t))/2=capacity t
  rw [radical_angle t ht ht6]
  unfold angle capacity
  ring

lemma output_angle (t : ℝ) (ht : 0 < t) (ht6 : t < (3 / 5 : ℝ)) :
    Y (angle t)=output t := by
  change 3/(3+angle t)*angle t+(3/4:ℝ)*((angle t+R (angle t))/2)=output t
  rw [radical_angle t ht ht6]
  unfold output
  ring

lemma literalH_capacity (t : ℝ) (ht : 0 < t) (ht6 : t < (3 / 5 : ℝ)) :
    literalH (capacity t)=output t := by
  have hv := angle_mem t ht ht6
  rw [←capacity_angle t ht ht6]
  exact (C149.QubitLatePhysical.H_at_capacity _ hv.1 hv.2.le).trans
    (output_angle t ht ht6)

lemma slope_angle (t : ℝ) (ht : 0 < t) (ht6 : t < (3 / 5 : ℝ)) :
    C149.DRE46Scalar.slope (angle t)=slopeValue t := by
  have hv := angle_mem t ht ht6
  have hv0 : 0<angle t := by have := hv.1; dsimp [d] at *; linarith
  have hden : 25*(1-t^2)≠0 := ne_of_gt (by nlinarith : 0<25*(1-t^2))
  have he : angle t*(1-t^2)=d := by unfold angle; dsimp [d]; field_simp [show 1-t^2≠0 by nlinarith]
  have hm : mp (angle t)=(1+t)^2/(4*t) := by
    unfold mp
    rw [radical_angle t ht ht6]
    field_simp [ne_of_gt hv0,ne_of_gt ht]
    dsimp [d] at he
    nlinarith [he]
  rw [C149.DRE46Scalar.slope,hm]
  dsimp [slopeValue,a]
  ring

lemma deriv_literalH_capacity (t : ℝ) (ht : 0 < t) (ht6 : t < (3 / 5 : ℝ)) :
    deriv literalH (capacity t)=slopeValue t := by
  have hv := angle_mem t ht ht6
  rw [←capacity_angle t ht ht6,
    C149.QubitLiteralHDerivatives.deriv_literalH_capacity _ hv.1 hv.2,
    slope_angle t ht ht6]

lemma literalH_monotone : MonotoneOn literalH (Set.Ioo (24/25:ℝ) (9/5)) := by
  apply (strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_).monotoneOn
  · intro x hx
    exact (differentiableAt_literalH_interior _ hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    obtain ⟨v,hv,hCv⟩ := exists_interior_angle x hx
    rw [←hCv,C149.QubitLiteralHDerivatives.deriv_literalH_capacity _ hv.1 hv.2]
    exact (interior_slope_signs v hv.1).1

/-- Exact source decimal lower endpoint. -/
def lower : ℝ := 1.5078395258455228083149281136527265
/-- Exact source decimal upper endpoint. -/
def upper : ℝ := 1.5078395258455228083149283618069103

private def loX : ℝ := 101184649081967528151034049129/200000000000000000000000000000
private def loY : ℝ := 486980940038861624416890609/3906250000000000000000000000
private def hiX : ℝ := 252961622704918820377585172841/500000000000000000000000000000
private def hiY : ℝ := 124667120649948575850724848237/1000000000000000000000000000000

lemma delta_lower_neg : delta lower<0 := by
  have hlx := literalH_capacity loX (by norm_num [loX]) (by norm_num [loX])
  have hly := literalH_capacity loY (by norm_num [loY]) (by norm_num [loY])
  have hx := literalH_monotone
    (a:=capacity loX) (b:=lower)
    (by norm_num [capacity,loX]) (by norm_num [lower])
    (by norm_num [capacity,loX,lower])
  have hy := literalH_monotone
    (a:=2*lower-2) (b:=capacity loY)
    (by norm_num [lower]) (by norm_num [capacity,loY])
    (by norm_num [capacity,loY,lower])
  rw [hlx] at hx
  rw [hly] at hy
  have hnum : (3/4:ℝ)+(1/2:ℝ)*output loY-output loX<0 := by
    norm_num [output,angle,loY,loX]
  unfold delta asymmetric
  linarith

lemma delta_upper_pos : 0<delta upper := by
  have hhx := literalH_capacity hiX (by norm_num [hiX]) (by norm_num [hiX])
  have hhy := literalH_capacity hiY (by norm_num [hiY]) (by norm_num [hiY])
  have hx := literalH_monotone
    (a:=upper) (b:=capacity hiX)
    (by norm_num [upper]) (by norm_num [capacity,hiX])
    (by norm_num [capacity,hiX,upper])
  have hy := literalH_monotone
    (a:=capacity hiY) (b:=2*upper-2)
    (by norm_num [capacity,hiY]) (by norm_num [upper])
    (by norm_num [capacity,hiY,upper])
  rw [hhx] at hx
  rw [hhy] at hy
  have hnum : 0<(3/4:ℝ)+(1/2:ℝ)*output hiY-output hiX := by
    norm_num [output,angle,hiY,hiX]
  unfold delta asymmetric
  linarith

/-- The unique zero of the original allocation difference lies strictly inside
both of the exact printed decimal endpoints. -/
theorem switchInput_source_bracket : lower<switchInput ∧ switchInput<upper := by
  constructor
  · by_contra hn
    have hx : switchInput≤lower := le_of_not_gt hn
    have h := delta_strictMono.monotoneOn
      ⟨switchInput_spec.1.1.le,switchInput_spec.1.2⟩
      (show lower∈Set.Ico (3/2:ℝ) (9/5) by norm_num [lower]) hx
    rw [switchInput_spec.2] at h
    linarith [delta_lower_neg]
  · by_contra hn
    have hx : upper ≤ switchInput := le_of_not_gt hn
    have h := delta_strictMono.monotoneOn
      (show upper∈Set.Ico (3/2:ℝ) (9/5) by norm_num [upper])
      ⟨switchInput_spec.1.1.le,switchInput_spec.1.2⟩ hx
    rw [switchInput_spec.2] at h
    linarith [delta_upper_pos]

/-- A rational slope comparison at two genuine source capacity points bounds
both actual candidate derivatives at the certified switch. -/
theorem derivative_jump_gt :
    (47/1000:ℝ) < deriv asymmetric switchInput-deriv literalH switchInput := by
  let tx : ℝ := 1011/2000
  let ty : ℝ := 63/500
  have htx := deriv_literalH_capacity tx (by norm_num [tx]) (by norm_num [tx])
  have hty := deriv_literalH_capacity ty (by norm_num [ty]) (by norm_num [ty])
  have hanti := strictConcaveOn_literalH_curved.strictAntiOn_deriv
    differentiableAt_literalH_interior
  have hxc : switchInput ∈ Set.Ioo (24/25:ℝ) (9/5) :=
    ⟨by linarith [switchInput_spec.1.1],switchInput_spec.1.2⟩
  have hyc : 2*switchInput-2 ∈ Set.Ioo (24/25:ℝ) (9/5) := by
    constructor <;> linarith [switchInput_spec.1.1,switchInput_spec.1.2]
  have hxlt : capacity tx < switchInput := by
    have h := switchInput_source_bracket.1
    have hc : capacity tx < lower := by norm_num [capacity,tx,lower]
    linarith
  have hylt : 2*switchInput-2 < capacity ty := by
    have h := switchInput_source_bracket.2
    have hc : 2*upper-2 < capacity ty := by norm_num [capacity,ty,upper]
    linarith
  have hx := hanti (show capacity tx∈Set.Ioo (24/25:ℝ) (9/5) by
      norm_num [capacity,tx]) hxc hxlt
  have hy := hanti hyc (show capacity ty∈Set.Ioo (24/25:ℝ) (9/5) by
      norm_num [capacity,ty]) hylt
  rw [htx] at hx
  rw [hty] at hy
  have hnum : (47/1000:ℝ)<slopeValue ty-slopeValue tx := by
    norm_num [slopeValue,angle,tx,ty]
  rw [(hasDerivAt_asymmetric _ switchInput_spec.1).deriv]
  linarith

/-- The manuscript's quantitative jump concerns the actual piecewise leading
rank-four allocation, with its ordinary left and right derivatives. -/
theorem rankFour_derivative_jump_gt :
    (47/1000:ℝ) <
      derivWithin rankFourValue (Set.Ici switchInput) switchInput-
      derivWithin rankFourValue (Set.Iic switchInput) switchInput := by
  rw [hasDerivWithinAt_rankFour_right.derivWithin (uniqueDiffWithinAt_Ici _),
    hasDerivWithinAt_rankFour_left.derivWithin (uniqueDiffWithinAt_Iic _)]
  exact derivative_jump_gt

/-- The two exact quantitative claims printed in Appendix C. The function
and switch are the same ones used by the accepted physical profile theorem. -/
theorem source_rankFour_quantitative_certificate :
    (1.5078395258455228083149281136527265:ℝ) < switchInput ∧
    switchInput < (1.5078395258455228083149283618069103:ℝ) ∧
    (47/1000:ℝ) <
      derivWithin rankFourValue (Set.Ici switchInput) switchInput-
      derivWithin rankFourValue (Set.Iic switchInput) switchInput := by
  exact ⟨switchInput_source_bracket.1,switchInput_source_bracket.2,
    rankFour_derivative_jump_gt⟩

end C149.RankFourNumericalCertificate
