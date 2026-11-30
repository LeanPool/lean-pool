/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitLiteralHDerivatives
public import LeanPool.C149.C149RepeatedAllocationComplete

/-! Fixed-control rank-four allocation switch for the literal compact H.
The exact endpoint sign uses a simple rational angle witness; no decimal root
bracket or numerical derivative certificate is used. This module concerns the
leading scalar allocation, and asserts no finite-noise maximizing phase. -/

@[expose] public section


noncomputable section
namespace C149.RankFourSwitch
open C149.QubitLiteralHDerivatives C149.DRE46Scalar C149.QubitLateScalar
open C149.DRE44.FixedAnchorSupport

/-- The source asymmetric N=2 candidate. -/
def asymmetric (x : ℝ) : ℝ := (3/4:ℝ)+(1/2:ℝ)*literalH (2*x-2)

/-- Asymmetric gain over the same-input allocation. -/
def delta (x : ℝ) : ℝ := asymmetric x-literalH x

theorem hasDerivAt_asymmetric (x : ℝ)
    (hx : x ∈ Set.Ioo (3 / 2 : ℝ) (9 / 5)) :
    HasDerivAt asymmetric (deriv literalH (2*x-2)) x := by
  have hy : 2*x-2 ∈ Set.Ioo (24/25:ℝ) (9/5) := by
    constructor <;> linarith [hx.1,hx.2]
  have hh := (differentiableAt_literalH_interior _ hy).hasDerivAt
  have h := hh.comp x (((hasDerivAt_id x).const_mul 2).sub_const 2)
  have ht := h.const_mul (1/2:ℝ)
  have hc := ht.const_add (3/4:ℝ)
  change HasDerivAt (fun z : ℝ => (3/4:ℝ)+(1/2:ℝ)*literalH (2*z-2)) _ x
  simp only [Function.comp_def,id_eq] at hc
  convert hc using 1; ring

theorem hasDerivAt_delta (x : ℝ)
    (hx : x ∈ Set.Ioo (3 / 2 : ℝ) (9 / 5)) :
    HasDerivAt delta (deriv literalH (2*x-2)-deriv literalH x) x := by
  have hx' : x ∈ Set.Ioo (24/25:ℝ) (9/5) :=
    ⟨by linarith [hx.1],hx.2⟩
  exact (hasDerivAt_asymmetric x hx).sub
    (differentiableAt_literalH_interior x hx').hasDerivAt

theorem delta_deriv_pos (x : ℝ)
    (hx : x ∈ Set.Ioo (3 / 2 : ℝ) (9 / 5)) : 0 < deriv delta x := by
  rw [(hasDerivAt_delta x hx).deriv]
  have hd := strictConcaveOn_literalH_curved.strictAntiOn_deriv
    differentiableAt_literalH_interior
  have hy : 2*x-2 ∈ Set.Ioo (24/25:ℝ) (9/5) := by
    constructor <;> linarith [hx.1,hx.2]
  have hx' : x ∈ Set.Ioo (24/25:ℝ) (9/5) :=
    ⟨by linarith [hx.1],hx.2⟩
  exact sub_pos.mpr (hd hy hx' (by linarith [hx.2]))

/-- Continuity is needed only below the terminal corner, where both input
arguments lie strictly in the true differentiable branch. -/
theorem continuousOn_delta : ContinuousOn delta (Set.Ico (3/2:ℝ) (9/5)) := by
  intro x hx
  have hx' : x ∈ Set.Ioo (24/25:ℝ) (9/5) :=
    ⟨by linarith [hx.1],hx.2⟩
  have hy : 2*x-2 ∈ Set.Ioo (24/25:ℝ) (9/5) := by
    constructor <;> linarith [hx.1,hx.2]
  have hh := (differentiableAt_literalH_interior _ hy).continuousAt.comp
    (x:=x) (((continuousAt_const.mul continuousAt_id).sub continuousAt_const))
  exact ((continuousAt_const.add (continuousAt_const.mul hh)).sub
    (differentiableAt_literalH_interior _ hx').continuousAt).continuousWithinAt

/-- Strict growth of the actual candidate difference on the entire switch
interval, including its left endpoint. -/
theorem delta_strictMono : StrictMonoOn delta (Set.Ico (3/2:ℝ) (9/5)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _) continuousOn_delta
  intro x hx
  rw [interior_Ico] at hx
  exact delta_deriv_pos x hx

theorem delta_at_midpoint_neg : delta (3/2) < 0 := by
  have h := literal_rounding_gap
  change (7/10000:ℝ)<C149DRE43AnchorRounding.roundingGap literalH (3/4) 2 1 at h
  norm_num [C149DRE43AnchorRounding.roundingGap] at h
  norm_num [delta,asymmetric]
  linarith

/-- Rational source angle with exact rational capacity and output. -/
theorem rational_right_capacity : C (144/161)=(1272/805:ℝ) := by
  norm_num [C,mcap,d]

theorem rational_right_output : Y (144/161)=(8802/7315:ℝ) := by
  norm_num [Y,B,mcap,d,a]

theorem H_at_rational_right : literalH (1272/805)=(8802/7315:ℝ) := by
  have h := C149.QubitLatePhysical.H_at_capacity (144/161)
    (by norm_num [d]) (by norm_num)
  rwa [rational_right_capacity,rational_right_output] at h

/-- The positive endpoint sign is established by one explicit allowed angle
at the asymmetric active input, rather than floating-point evaluation. -/
theorem delta_at_rational_right_pos : 0 < delta (1272/805) := by
  have h := C149.QubitPaperScalar.fixedZ_le_H (18/25) (934/805)
    (by norm_num [d]) (by norm_num)
  rw [C149.QubitPaperScalar.fixedZValue_eq _ _ (by norm_num [d])] at h
  norm_num [B,a,mcap,d] at h
  norm_num [delta,asymmetric,H_at_rational_right]
  linarith

theorem existsUnique_switch :
    ∃! x : ℝ, x ∈ Set.Ioo (3/2:ℝ) (9/5) ∧ delta x=0 := by
  have hcont : ContinuousOn delta (Set.Icc (3/2:ℝ) (1272/805)) :=
    continuousOn_delta.mono (by intro x hx; exact ⟨hx.1,by linarith [hx.2]⟩)
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc (by norm_num : (3/2:ℝ)≤1272/805)
    hcont (show (0:ℝ)∈Set.Icc (delta (3/2)) (delta (1272/805)) from
      ⟨delta_at_midpoint_neg.le,delta_at_rational_right_pos.le⟩)
  have hxl : (3/2:ℝ)<x := by
    by_contra hn
    have he : x=3/2 := le_antisymm (le_of_not_gt hn) hx.1
    rw [he] at hzero
    linarith [delta_at_midpoint_neg]
  have hxu : x<(9/5:ℝ) := by linarith [hx.2]
  refine ⟨x,⟨⟨hxl,hxu⟩,hzero⟩,?_⟩
  intro y hy
  exact delta_strictMono.injOn ⟨hy.1.1.le,hy.1.2⟩ ⟨hxl.le,hxu⟩
    (hy.2.trans hzero.symm)

/-- The unique exact switch input. -/
def switchInput : ℝ := Classical.choose existsUnique_switch

theorem switchInput_spec :
    switchInput ∈ Set.Ioo (3/2:ℝ) (9/5) ∧ delta switchInput=0 :=
  (Classical.choose_spec existsUnique_switch).1

theorem switchInput_unique (x : ℝ)
    (hx : x ∈ Set.Ioo (3 / 2 : ℝ) (9 / 5)) (hzero : delta x = 0) : x=switchInput :=
  (Classical.choose_spec existsUnique_switch).2 x ⟨hx,hzero⟩

/-- The crossing has a strictly positive first-derivative difference. Hence
switching between these two smooth leading candidates gives an upward jump. -/
theorem derivative_jump_pos :
    0 < deriv asymmetric switchInput-deriv literalH switchInput := by
  rw [(hasDerivAt_asymmetric _ switchInput_spec.1).deriv]
  have h := delta_deriv_pos _ switchInput_spec.1
  rwa [(hasDerivAt_delta _ switchInput_spec.1).deriv] at h

end C149.RankFourSwitch
