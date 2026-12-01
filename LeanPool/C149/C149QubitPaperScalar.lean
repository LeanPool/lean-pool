/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46CapacityRange
public import LeanPool.C149.C149FixedAnchorSupport

/-! Paper-facing scalar interface at p=4/5, q=1/5, c=1/2, alpha=1,
beta=2. The positive-part support is defined independently of the accepted
low-multiplier helper. All literal-H conclusions below concern scalar
functions, without a physical witness or a uniqueness assumption. -/

@[expose] public section


noncomputable section
namespace C149.QubitPaperScalar
open C149.DRE46Scalar
open C149.DRE44.QubitFaithfulExactLower
open C149.DRE44.QubitPhysicalProfileLower

/-- Fixed-control specialization of manuscript (Phi), including its positive part. -/
def paperAngleObjective (lam z : ℝ) : ℝ :=
  B z*z-lam*z+max (a-lam) 0*mcap z

/-- Take the maximum of zero, the fixed-control product support, and the angle support supremum. -/
def paperPhi (lam : ℝ) : ℝ :=
  max 0 (max (2*max (a-lam) 0)
    (sSup (paperAngleObjective lam '' Set.Icc d 1)))

theorem paperAngleObjective_eq_S (lam z : ℝ) (hla : lam ≤ a) :
    paperAngleObjective lam z=S lam z := by
  rw [paperAngleObjective,max_eq_left (sub_nonneg.mpr hla)]
  unfold S
  ring

/-- The accepted Phi is exactly the paper support on its consumed multiplier domain. -/
theorem paperPhi_eq_Phi (lam : ℝ) (_hl0 : 0 ≤ lam) (hla : lam ≤ a) :
    paperPhi lam=Phi lam := by
  have hf : paperAngleObjective lam=S lam := by
    funext z
    exact paperAngleObjective_eq_S lam z hla
  unfold paperPhi Phi angleMax angleValues
  rw [hf,max_eq_left (sub_nonneg.mpr hla)]

theorem continuousOn_paperAngleObjective (lam : ℝ) :
    ContinuousOn (paperAngleObjective lam) (Set.Icc d 1) := by
  have hB : ContinuousOn B (Set.Icc d 1) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
    intro z hz
    have : 0 < (3:ℝ)+z := by have := hz.1; dsimp [d] at *; linarith
    exact ne_of_gt this
  have hm : ContinuousOn mcap (Set.Icc d 1) := by
    exact (continuousOn_id.add
      (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).sqrt).div_const 2
  unfold paperAngleObjective
  exact ((hB.mul continuousOn_id).sub
    (continuousOn_const.mul continuousOn_id)).add (continuousOn_const.mul hm)

/-- Exact adversarial control: the old low-multiplier helper is zero at 4/5. -/
theorem Phi_four_fifths : Phi (4/5)=0 := by
  have hangle : angleMax (4/5) ≤ 0 := by
    apply angleMax_le
    intro z hz
    have hz0 : 0 ≤ z := by have := hz.1; dsimp [d] at *; linarith
    have hden : 0 < (3:ℝ)+z := by linarith
    have hB : B z ≤ (33/40:ℝ) := by
      unfold B
      apply (div_le_iff₀ hden).2
      have := hz.1
      dsimp [d] at *
      linarith
    have hm : z/2 ≤ mcap z := by
      unfold mcap
      linarith [Real.sqrt_nonneg (z*(z-d))]
    have h1 := mul_le_mul_of_nonneg_right hB hz0
    have h2 := mul_le_mul_of_nonpos_left hm (show a-(4/5:ℝ) ≤ 0 by norm_num [a])
    unfold S
    norm_num [a] at h2 ⊢
    nlinarith only [h1,h2]
  apply le_antisymm
  · unfold Phi
    apply max_le le_rfl (max_le (by norm_num [a]) hangle)
  · exact Phi_nonneg _

/-- The same admissible compact angle gives a strictly positive paper support. -/
theorem paperPhi_four_fifths_lower : (176/11375:ℝ) ≤ paperPhi (4/5) := by
  have hb : BddAbove (paperAngleObjective (4/5) '' Set.Icc d 1) :=
    isCompact_Icc.bddAbove_image (continuousOn_paperAngleObjective (4/5))
  have h := le_csSup hb (show paperAngleObjective (4/5) d ∈
      paperAngleObjective (4/5) '' Set.Icc d 1 from
    ⟨d,⟨le_rfl,by norm_num [d]⟩,rfl⟩)
  have he : paperAngleObjective (4/5) d=(176/11375:ℝ) := by
    norm_num [paperAngleObjective,B,a,d]
  rw [he] at h
  exact h.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem positive_part_control : Phi (4/5)=0 ∧
    (176/11375:ℝ) ≤ paperPhi (4/5) ∧ Phi (4/5)<paperPhi (4/5) := by
  refine ⟨Phi_four_fifths,paperPhi_four_fifths_lower,?_⟩
  rw [Phi_four_fifths]
  linarith [paperPhi_four_fifths_lower]

theorem mcap_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ mcap z := by
  unfold mcap
  positivity

theorem fixedZValue_eq (z x : ℝ) (hz : d ≤ z) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x =
      B z*min x z+a*min (max (x-z) 0) (mcap z) := by
  have hd : 3+z≠0 := by dsimp [d] at hz; linarith
  have hb : C149.DRE43LocalPhysicalObjective.bValue (1/2) z=B z := by
    dsimp [C149.DRE43LocalPhysicalObjective.bValue,B]
    field_simp [hd]
    ring
  have hm : C149.OnePlaneScalar.mPlus (4/5) (1/5) z=mcap z := by
    norm_num [C149.OnePlaneScalar.mPlus,mcap,d]
  unfold fixedZValue
  rw [hb,hm]
  norm_num [a]

/-- Both clipped pieces together use at most the requested nonnegative input. -/
theorem pieces_le_input (x z : ℝ) (_hx : 0 ≤ x) (hz : 0 ≤ z) :
    min x z+min (max (x-z) 0) (mcap z) ≤ x := by
  by_cases h : x ≤ z
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),
      min_eq_left (mcap_nonneg z hz)]
    linarith
  · have hzx : z ≤ x := le_of_not_ge h
    rw [min_eq_right hzx,max_eq_left (sub_nonneg.mpr hzx)]
    linarith only [min_le_left (x-z) (mcap z)]

/-- The fixed-angle support retains its own intercept through every clipping kink. -/
theorem fixedZ_angle_support (lam z x : ℝ) (hl0 : 0 ≤ lam) (hla : lam ≤ a)
    (hz : z ∈ Set.Icc d 1) (hx : 0 ≤ x) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x ≤ lam*x+S lam z := by
  have hA : 0 ≤ a-lam := sub_nonneg.mpr hla
  have hB : 0 ≤ B z-lam := sub_nonneg.mpr (hla.trans (a_le_B z hz))
  have hsum := pieces_le_input x z hx (by have := hz.1; dsimp [d] at *; linarith)
  have hu := mul_le_mul_of_nonneg_left (min_le_right x z) hB
  have hw := mul_le_mul_of_nonneg_left
    (min_le_right (max (x-z) 0) (mcap z)) hA
  have hx' := mul_le_mul_of_nonneg_left hsum hl0
  rw [fixedZValue_eq z x hz.1]
  unfold S
  nlinarith only [hu,hw,hx']

/-- The support holds through all clipping kinks and the saturated tail. -/
theorem fixedZ_global_support (lam z x : ℝ) (hl0 : 0 ≤ lam) (hla : lam ≤ a)
    (hz : z ∈ Set.Icc d 1) (hx : 0 ≤ x) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x ≤ lam*x+Phi lam := by
  exact (fixedZ_angle_support lam z x hl0 hla hz hx).trans
    (add_le_add le_rfl (S_le_Phi lam z hz))

theorem product_global_support (lam x : ℝ) (hl0 : 0 ≤ lam) (hla : lam ≤ a) :
    a*min x 2 ≤ lam*x+Phi lam := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_right x (2:ℝ))
    (sub_nonneg.mpr hla)
  have h2 := mul_le_mul_of_nonneg_left (min_le_left x (2:ℝ)) hl0
  have h3 := two_h_le_Phi lam
  nlinarith only [h1,h2,h3]

/-- Literal native H, with the accepted compact angleMaximum, has this support. -/
theorem H_global_support (lam x : ℝ) (hl0 : 0 ≤ lam) (hla : lam ≤ a)
    (hx : 0 ≤ x) :
    C149.DRE44.FixedAnchorSupport.H x ≤ lam*x+Phi lam := by
  unfold C149.DRE44.FixedAnchorSupport.H
  apply max_le (product_global_support lam x hl0 hla)
  obtain ⟨z,hz,he⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 x
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hz
  rw [←he]
  exact fixedZ_global_support lam z x hl0 hla hz hx

theorem H_global_paper_support (lam x : ℝ) (hl0 : 0 ≤ lam) (hla : lam ≤ a)
    (hx : 0 ≤ x) :
    C149.DRE44.FixedAnchorSupport.H x ≤ lam*x+paperPhi lam := by
  rw [paperPhi_eq_Phi lam hl0 hla]
  exact H_global_support lam x hl0 hla hx

theorem fixedZ_at_capacity (z : ℝ) (hz : z ∈ Set.Icc d 1) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z (C z)=B z*z+a*mcap z := by
  have hz0 : 0 ≤ z := by have := hz.1; dsimp [d] at *; linarith
  have hm := mcap_nonneg z hz0
  rw [fixedZValue_eq z (C z) hz.1]
  unfold C
  rw [min_eq_right (by linarith : z ≤ z+mcap z)]
  have hh : z+mcap z-z=mcap z := by ring
  rw [hh,max_eq_left hm,min_self]

theorem fixedZ_le_H (z x : ℝ) (hz : z ∈ Set.Icc d 1) (hx : 0 ≤ x) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z x ≤
      C149.DRE44.FixedAnchorSupport.H x := by
  have hb : BddAbove ((fun z => fixedZValue (4/5) (1/5) (1/2) 1 2 z x) ''
      Set.Icc (4*(4/5:ℝ)*(1/5)) 1) := by
    refine ⟨a*x+Phi a,?_⟩
    rintro y ⟨v,hv,rfl⟩
    norm_num at hv
    exact fixedZ_global_support a v x (by norm_num [a]) le_rfl hv hx
  have hz' : z∈Set.Icc (4*(4/5:ℝ)*(1/5)) 1 := by norm_num; exact hz
  have hh := le_csSup hb (show fixedZValue (4/5) (1/5) (1/2) 1 2 z x ∈
      ((fun v => fixedZValue (4/5) (1/5) (1/2) 1 2 v x) ''
        Set.Icc (4*(4/5:ℝ)*(1/5)) 1) from ⟨z,hz',rfl⟩)
  exact hh.trans (le_max_right _ _)

/-- The curved scalar join uses the SQ theorem only at its valid interior. -/
theorem H_at_capacity_interior (v : ℝ) (hv : d < v) (hv1 : v ≤ z1) :
    C149.DRE44.FixedAnchorSupport.H (C v)=B v*v+a*mcap v := by
  have hvI : v ∈ Set.Icc d 1 := ⟨hv.le,by linarith [z1_bounds.2]⟩
  have hv0 : 0 ≤ v := by dsimp [d] at hv; linarith
  have hC : 0 ≤ C v := add_nonneg hv0 (mcap_nonneg v hv0)
  have hs := slope_signs v hv hv1
  have hp := (Phi_slope_value v hv hv1).1
  apply le_antisymm
  · have hh := H_global_support (slope v) (C v) hs.2.2.1.le hs.2.2.2.le hC
    rw [hp] at hh
    have he : slope v*C v+S (slope v) v=B v*v+a*mcap v := by
      unfold S C
      ring
    rwa [he] at hh
  · have hh := fixedZ_le_H v (C v) hvI hC
    rwa [fixedZ_at_capacity v hvI] at hh

/-- Endpoint d is joined with Phi_endpoint, never by evaluating interior SQ there. -/
theorem H_at_capacity_d :
    C149.DRE44.FixedAnchorSupport.H (C d)=B d*d+a*mcap d := by
  have hdI : d ∈ Set.Icc d 1 := ⟨le_rfl,by norm_num [d]⟩
  have hC : 0 ≤ C d := by rw [C_at_d]; norm_num
  apply le_antisymm
  · have hh := H_global_support a (C d) (by norm_num [a]) le_rfl hC
    rw [Phi_endpoint,C_at_d] at hh
    rw [C_at_d]
    norm_num [B,mcap,a,d,mu] at hh ⊢
    exact hh
  · have hh := fixedZ_le_H d (C d) hdI hC
    rwa [fixedZ_at_capacity d hdI] at hh

/-- Closed literal-H curve. No uniqueness of the capacity parameter is required. -/
theorem H_at_capacity (v : ℝ) (hv : v ∈ Set.Icc d z1) :
    C149.DRE44.FixedAnchorSupport.H (C v)=B v*v+a*mcap v := by
  rcases eq_or_lt_of_le hv.1 with h|h
  · simpa only [←h] using H_at_capacity_d
  · exact H_at_capacity_interior v h hv.2

end C149.QubitPaperScalar
