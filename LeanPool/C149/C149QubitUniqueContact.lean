/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitParametricDerivatives

/-!
Exact scalar tangent contact for the certified controls p=4/5, c=1/2,
alpha=1, beta=2. The residual is the source tangent-through-product-point
identity, with no derivative or existence hypothesis in its definition.
This scalar contact does not assert a general least concave majorant theorem.
-/

@[expose] public section


noncomputable section
namespace C149.QubitUniqueContact
open C149.DRE46Scalar C149.QubitLateScalar

/-- The tangent at source angle v passes through (2,3/2) exactly when J v=0. -/
def J (v : ℝ) : ℝ := Y v+(2-C v)*C149.DRE46Scalar.slope v-3/2

theorem d_lt_z1 : d<z1 := by
  have := z1_bounds.1
  dsimp [d]
  linarith

theorem z1_lt_one : z1<(1:ℝ) := by linarith [z1_bounds.2]

theorem Y_at_anchor : Y z1=C149DRE43AnchorScalar.anchorValue := by
  have he : Y z1=a*C z1+(B z1-a)*z1 := by unfold Y C; ring
  rw [he,C_at_anchor]
  rw [←C149DRE43AnchorScalar.anchor_branch_value]
  change a*1+(B z1-a)*z1 =
    3*1/4+(3*z1/(3+z1)-3*z1/4)
  unfold B a
  ring

theorem J_at_anchor_pos : 0<J z1 := by
  rw [J,Y_at_anchor,C_at_anchor,slope_z1_eq_anchorSlope]
  have := C149DRE43AnchorScalar.tangent_residual
  linarith

theorem J_at_one_neg : J 1<0 := by
  rw [J,Y_at_one,C_at_one,slope_at_one]
  norm_num

theorem capacity_bounds (v : ℝ) (hv : v ∈ Set.Icc z1 1) :
    (1:ℝ)≤C v ∧ C v≤9/5 := by
  have hvd : d≤v := le_trans d_lt_z1.le hv.1
  constructor
  · rw [←C_at_anchor]
    exact C_strictMono.monotoneOn d_lt_z1.le hvd hv.1
  · rw [←C_at_one]
    exact C_strictMono.monotoneOn hvd (by norm_num [d]) hv.2

theorem capacity_lt_two (v : ℝ) (hv : v ∈ Set.Icc z1 1) : C v<2 := by
  have := (capacity_bounds v hv).2
  linarith

/-- The accepted square-gap identity is strict away from its tangent angle. -/
theorem S_slope_strict_max (u v : ℝ) (hu : d < u)
    (hv : v ∈ Set.Icc d 1) (hne : v ≠ u) :
    S (C149.DRE46Scalar.slope u) v<S (C149.DRE46Scalar.slope u) u := by
  have he := C149.QubitLateScalar.source_SQ u v hu hv
  have hRu := R_pos u hu
  have hLv := tangent_pos u v hu hv.1
  have hRv : 0≤R v := Real.sqrt_nonneg _
  have hu0 : 0<u := by dsimp [d] at hu; linarith
  have hv0 : 0<v := by have := hv.1; dsimp [d] at *; linarith
  have hs := (interior_slope_signs u hu).2.1
  have hsq : 0<(v-u)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hfirst : 0<(9:ℝ)/((3+u)^2*(3+v)) := by positivity
  have hsecond : 0≤(a-C149.DRE46Scalar.slope u)*d^2/
      (8*(R u)^2*(tangent u v+R v)) := by positivity
  have hprod := mul_pos hsq (lt_of_lt_of_le hfirst (le_add_of_nonneg_right hsecond))
  linarith

/-- Strict decrease follows directly from the actual global tangent gaps.
The derivative formula below provides an additional local analytic certificate. -/
theorem J_strictAnti : StrictAntiOn J (Set.Icc z1 1) := by
  intro u hu v hv huv
  have hud : d<u := lt_of_lt_of_le d_lt_z1 hu.1
  have hvd : d≤v := le_trans d_lt_z1.le hv.1
  have hgap := S_slope_strict_max u v hud ⟨hvd,hv.2⟩ (ne_of_gt huv)
  have hs := slope_antitone u v hud huv.le hv.2
  have hcap : 0≤2-C v := by linarith [capacity_lt_two v hv]
  have hp := mul_nonneg hcap (sub_nonneg.mpr hs)
  have he : J u-J v =
      (S (C149.DRE46Scalar.slope u) u-S (C149.DRE46Scalar.slope u) v)+
      (2-C v)*(C149.DRE46Scalar.slope u-C149.DRE46Scalar.slope v) := by
    simp only [J,S_eq_output_sub_capacity]
    ring
  linarith

theorem continuousOn_J : ContinuousOn J (Set.Icc z1 1) := by
  intro v hv
  have hvd : d<v := lt_of_lt_of_le d_lt_z1 hv.1
  have hY := (C149.QubitParametricDerivatives.hasDerivAt_Y v hvd).continuousAt
  have hs := (C149.QubitParametricDerivatives.hasDerivAt_slope v hvd).continuousAt
  have h2 : ContinuousAt (fun z : ℝ => 2-C z) v :=
    continuousAt_const.sub continuous_C.continuousAt
  exact ((hY.add (h2.mul hs)).sub continuousAt_const).continuousWithinAt

/-- Actual derivative of the tangent residual; the Y' and C' terms cancel. -/
theorem hasDerivAt_J (v : ℝ) (hv : d < v) :
    HasDerivAt J ((2-C v)*deriv C149.DRE46Scalar.slope v) v := by
  have hC := C149.QubitParametricDerivatives.hasDerivAt_C v hv
  have hY := C149.QubitParametricDerivatives.hasDerivAt_Y v hv
  have hs := (C149.QubitParametricDerivatives.hasDerivAt_slope v hv).differentiableAt.hasDerivAt
  have h := (hY.add (((hasDerivAt_const v (2:ℝ)).sub hC).mul hs)).sub_const (3/2)
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply]
    ring

theorem J_deriv_neg (v : ℝ) (hv : v ∈ Set.Icc z1 1) : deriv J v<0 := by
  rw [(hasDerivAt_J v (lt_of_lt_of_le d_lt_z1 hv.1)).deriv]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (capacity_lt_two v hv))
    (C149.QubitParametricDerivatives.slope_deriv_neg v (lt_of_lt_of_le d_lt_z1 hv.1))

/-- The local derivative certificate independently recovers strict decrease. -/
theorem J_strictAnti_from_deriv : StrictAntiOn J (Set.Icc z1 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuousOn_J
  intro v hv
  rw [interior_Icc] at hv
  exact J_deriv_neg v ⟨hv.1.le,hv.2.le⟩

/-- The source L has the actual derivative obtained from Y-a*C. -/
theorem hasDerivAt_sourceL (v : ℝ) (hv : d < v) :
    HasDerivAt C149DRE43AnchorScalar.fixedL
      ((C149.DRE46Scalar.slope v-a)*(1+C149.DRE46Scalar.mp v)) v := by
  have hC := C149.QubitParametricDerivatives.hasDerivAt_C v hv
  have hY := C149.QubitParametricDerivatives.hasDerivAt_Y v hv
  have h := hY.sub (hC.const_mul a)
  convert h using 1
  · funext z
    change C149DRE43AnchorScalar.fixedL z=Y z-a*C z
    unfold C149DRE43AnchorScalar.fixedL Y C B a
    ring
  · ring

/-- J is the normalized source contact residual in Section 5 and Appendix B. -/
theorem source_contact_residual (v : ℝ) (hv : d < v) :
    deriv C v*C149DRE43AnchorScalar.fixedL v+
      (2-C v)*deriv C149DRE43AnchorScalar.fixedL v = deriv C v*J v := by
  rw [(hasDerivAt_sourceL v hv).deriv,C149.QubitParametricDerivatives.deriv_C v hv]
  have hL : C149DRE43AnchorScalar.fixedL v=Y v-a*C v := by
    unfold C149DRE43AnchorScalar.fixedL Y C B a
    ring
  rw [hL]
  unfold J a
  ring

/-- The tangent-through-product equation has exactly one regular late angle. -/
theorem existsUnique_contact : ∃! v : ℝ, v∈Set.Ioo z1 1 ∧ J v=0 := by
  have hz := z1_lt_one
  have hzero : (0:ℝ)∈Set.Icc (J 1) (J z1) :=
    ⟨J_at_one_neg.le,J_at_anchor_pos.le⟩
  obtain ⟨v,hv,hJ⟩ := intermediate_value_Icc' hz.le continuousOn_J hzero
  have hvopen : v∈Set.Ioo z1 1 := by
    constructor
    · rcases hv.1.eq_or_lt with h | h
      · rw [←h] at hJ
        linarith [J_at_anchor_pos]
      · exact h
    · rcases hv.2.eq_or_lt with h | h
      · rw [h] at hJ
        linarith [J_at_one_neg]
      · exact h
  refine ⟨v,⟨hvopen,hJ⟩,?_⟩
  intro w hw
  exact J_strictAnti.injOn ⟨hw.1.1.le,hw.1.2.le⟩ hv (hw.2.trans hJ.symm)

/-- The contact is chosen only after kernel-checked existence and uniqueness. -/
def vdagger : ℝ := Classical.choose existsUnique_contact.exists

theorem vdagger_mem : vdagger∈Set.Ioo z1 1 :=
  (Classical.choose_spec existsUnique_contact.exists).1

theorem J_vdagger : J vdagger=0 :=
  (Classical.choose_spec existsUnique_contact.exists).2

theorem contact_unique (v : ℝ) (hv : v ∈ Set.Ioo z1 1) (hJ : J v = 0) :
    v=vdagger := by
  exact J_strictAnti.injOn ⟨hv.1.le,hv.2.le⟩
    ⟨vdagger_mem.1.le,vdagger_mem.2.le⟩ (hJ.trans J_vdagger.symm)

/-- Input and slope at the unique source angle. -/
def xidagger : ℝ := C vdagger
/-- The slope of the qubit boundary at the unique contact point `vdagger`. -/
def lambdadagger : ℝ := C149.DRE46Scalar.slope vdagger

theorem xidagger_bounds : (1:ℝ)<xidagger ∧ xidagger<9/5 := by
  have hvd : d≤vdagger := le_trans d_lt_z1.le vdagger_mem.1.le
  constructor
  · rw [xidagger,←C_at_anchor]
    exact C_strictMono d_lt_z1.le hvd vdagger_mem.1
  · rw [xidagger,←C_at_one]
    exact C_strictMono hvd (by norm_num [d]) vdagger_mem.2

theorem lambdadagger_bounds : (0:ℝ)<lambdadagger ∧ lambdadagger<3/4 := by
  have hs := interior_slope_signs vdagger
    (lt_of_lt_of_le d_lt_z1 vdagger_mem.1.le)
  exact ⟨hs.1,by simpa [lambdadagger,a] using hs.2.2⟩

theorem contact_tangent_identity :
    Y vdagger+(2-xidagger)*lambdadagger=(3/2:ℝ) := by
  have h := J_vdagger
  dsimp [J] at h
  dsimp [xidagger,lambdadagger]
  linarith

/-- At a zero of the residual the exact angle support and product support agree. -/
theorem angle_product_agree_of_J_eq_zero (v : ℝ)
    (hv : v ∈ Set.Icc z1 1) (hJ : J v = 0) :
    angleMax (C149.DRE46Scalar.slope v)=2*(a-C149.DRE46Scalar.slope v) := by
  have hvd : d<v := lt_of_lt_of_le d_lt_z1 hv.1
  rw [angleMax_slope_value v hvd hv.2,S_eq_output_sub_capacity]
  dsimp [J] at hJ
  dsimp [a]
  nlinarith

/-- This is the total scalar support Phi, including the product and zero branches. -/
theorem Phi_of_J_eq_zero (v : ℝ) (hv : v ∈ Set.Icc z1 1) (hJ : J v = 0) :
    Phi (C149.DRE46Scalar.slope v)=2*(a-C149.DRE46Scalar.slope v) := by
  have he := angle_product_agree_of_J_eq_zero v hv hJ
  have hsign := (interior_slope_signs v (lt_of_lt_of_le d_lt_z1 hv.1)).2.1
  unfold Phi
  rw [he,max_self,max_eq_right]
  positivity

theorem J_pos_before_contact (v : ℝ) (hv : v ∈ Set.Icc z1 1)
    (hbefore : v < vdagger) : 0<J v := by
  have h := J_strictAnti hv ⟨vdagger_mem.1.le,vdagger_mem.2.le⟩ hbefore
  simpa [J_vdagger] using h

theorem J_neg_after_contact (v : ℝ) (hv : v ∈ Set.Icc z1 1)
    (hafter : vdagger < v) : J v<0 := by
  have h := J_strictAnti ⟨vdagger_mem.1.le,vdagger_mem.2.le⟩ hv hafter
  simpa [J_vdagger] using h

theorem source_contact_equation :
    deriv C vdagger*C149DRE43AnchorScalar.fixedL vdagger+
      (2-xidagger)*deriv C149DRE43AnchorScalar.fixedL vdagger=0 := by
  change deriv C vdagger*C149DRE43AnchorScalar.fixedL vdagger+
    (2-C vdagger)*deriv C149DRE43AnchorScalar.fixedL vdagger=0
  rw [source_contact_residual vdagger (lt_of_lt_of_le d_lt_z1 vdagger_mem.1.le),J_vdagger]
  ring

theorem source_contact_slope_formula :
    lambdadagger=a+deriv C149DRE43AnchorScalar.fixedL vdagger/deriv C vdagger := by
  have hvd := lt_of_lt_of_le d_lt_z1 vdagger_mem.1.le
  rw [(hasDerivAt_sourceL vdagger hvd).deriv,
    C149.QubitParametricDerivatives.deriv_C vdagger hvd]
  have hd := (C149.QubitParametricDerivatives.capacityDerivative_pos vdagger hvd).ne'
  dsimp [lambdadagger]
  field_simp [hd]
  ring

theorem angleMax_contact : angleMax lambdadagger=2*(a-lambdadagger) :=
  angle_product_agree_of_J_eq_zero vdagger
    ⟨vdagger_mem.1.le,vdagger_mem.2.le⟩ J_vdagger

theorem Phi_contact : Phi lambdadagger=(3/2:ℝ)-2*lambdadagger := by
  have h := Phi_of_J_eq_zero vdagger ⟨vdagger_mem.1.le,vdagger_mem.2.le⟩ J_vdagger
  dsimp [lambdadagger,a] at *
  linarith

theorem supportMax_contact :
    C149.ScalarSupportMax.supportMax (4/5) (1/5) (1/2) 1 2 lambdadagger
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)=
      Phi lambdadagger := by
  rw [fixed_supportMax_eq_angleMax,angleMax_contact,Phi_contact]
  norm_num [a]
  ring

/-- The common global scalar support closes at the chosen contact input. -/
theorem affine_support_contact : lambdadagger*xidagger+Phi lambdadagger=Y vdagger := by
  rw [Phi_contact]
  have h := contact_tangent_identity
  nlinarith

end C149.QubitUniqueContact
