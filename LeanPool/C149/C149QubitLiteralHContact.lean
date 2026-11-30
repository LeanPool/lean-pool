/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitLiteralHDerivatives
public import LeanPool.C149.C149QubitUniqueContact

/-! The unique source-angle contact is an actual differentiable tangent
contact of the literal compact support H at the fixed controls. This does not
assert the wider condition-number envelope or general helper-spectrum theorem. -/

@[expose] public section


noncomputable section
namespace C149.QubitLiteralHContact
open C149.DRE46Scalar C149.QubitLateScalar
open C149.QubitLiteralHDerivatives C149.QubitUniqueContact
open C149.QubitParametricDerivatives

/-- The chosen scalar contact lies strictly inside the regular angle interval. -/
theorem contact_angle_interior : vdagger ∈ Set.Ioo d 1 :=
  ⟨lt_trans d_lt_z1 vdagger_mem.1,vdagger_mem.2⟩

theorem literalH_at_contact : literalH xidagger = Y vdagger := by
  exact C149.QubitLatePhysical.H_at_capacity vdagger contact_angle_interior.1
    contact_angle_interior.2.le

/-- No regularity of H is assumed: the derivative is derived by the local
capacity inverse proved in the preceding module. -/
theorem hasDerivAt_literalH_contact : HasDerivAt literalH lambdadagger xidagger :=
  hasDerivAt_literalH_capacity vdagger contact_angle_interior.1 contact_angle_interior.2

theorem deriv_literalH_contact : deriv literalH xidagger = lambdadagger :=
  hasDerivAt_literalH_contact.deriv

theorem hasDerivAt_deriv_literalH_contact :
    HasDerivAt (deriv literalH)
      (slopeDerivative vdagger/(1+mp vdagger)) xidagger :=
  hasDerivAt_deriv_literalH_capacity vdagger contact_angle_interior.1
    contact_angle_interior.2

theorem deriv2_literalH_contact_neg : deriv (deriv literalH) xidagger < 0 :=
  deriv2_literalH_capacity_neg vdagger contact_angle_interior.1 contact_angle_interior.2

/-- The genuine tangent to H at the contact goes through the product point. -/
theorem literalH_contact_tangent :
    literalH xidagger+(2-xidagger)*deriv literalH xidagger=(3/2:ℝ) := by
  rw [literalH_at_contact,deriv_literalH_contact]
  exact contact_tangent_identity

theorem literalH_contact_chord_slope :
    deriv literalH xidagger=((3/2:ℝ)-literalH xidagger)/(2-xidagger) := by
  have hd : 0 < 2-xidagger := by linarith [xidagger_bounds.2]
  apply (eq_div_iff (ne_of_gt hd)).2
  nlinarith [literalH_contact_tangent]

/-- The tangent residual is strictly decreasing on the whole final curved
angle branch, including the earlier part below the historical input-one anchor. -/
theorem J_strictAnti_curved : StrictAntiOn J (Set.Ioo d 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo d 1)
  · intro v hv
    exact (hasDerivAt_J v hv.1).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioo] at hv
    rw [(hasDerivAt_J v hv.1).deriv]
    have hC : C v < C 1 := C_strictMono hv.1.le (by norm_num [d]) hv.2
    rw [C_at_one] at hC
    exact mul_neg_of_pos_of_neg (by linarith) (slope_deriv_neg v hv.1)

/-- Uniqueness on the entire open curved input branch is transferred from the
strict source residual, with the parameter obtained internally by IVT. -/
theorem literalH_contact_unique (c : ℝ)
    (hc : c ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5))
    (ht : literalH c + (2 - c) * deriv literalH c = (3 / 2 : ℝ)) : c=xidagger := by
  obtain ⟨v,hv,hCv⟩ := exists_interior_angle c hc
  have hHv : literalH (C v) = Y v :=
    C149.QubitLatePhysical.H_at_capacity v hv.1 hv.2.le
  rw [←hCv,hHv,deriv_literalH_capacity v hv.1 hv.2] at ht
  have hJ : J v=0 := by unfold J; linarith
  have he : v=vdagger := J_strictAnti_curved.injOn hv contact_angle_interior
    (hJ.trans J_vdagger.symm)
  calc
    c=C v := hCv.symm
    _=xidagger := congrArg C he

/-- There is exactly one actual tangent-through-product-point contact on the
whole open curved input branch; its tangent uses the ordinary derivative of H. -/
theorem existsUnique_literalH_contact :
    ∃! c : ℝ, c ∈ Set.Ioo (24/25:ℝ) (9/5) ∧
      literalH c+(2-c)*deriv literalH c=(3/2:ℝ) := by
  have hx : xidagger ∈ Set.Ioo (24/25:ℝ) (9/5) :=
    ⟨by linarith [xidagger_bounds.1],xidagger_bounds.2⟩
  refine ⟨xidagger,⟨hx,literalH_contact_tangent⟩,?_⟩
  intro c hc
  exact literalH_contact_unique c hc.1 hc.2

/-- The same contact tangent globally supports the literal qubit H on every
nonnegative input. This is a support claim, not a least-majorant theorem. -/
theorem literalH_global_contact_tangent (c : ℝ) (hc : 0 ≤ c) :
    literalH c ≤ literalH xidagger+deriv literalH xidagger*(c-xidagger) := by
  have hla : lambdadagger ≤ a := by
    dsimp [a]
    exact lambdadagger_bounds.2.le
  have hs := C149.QubitPaperScalar.H_global_support lambdadagger c
    lambdadagger_bounds.1.le hla hc
  rw [Phi_contact] at hs
  rw [deriv_literalH_contact,literalH_at_contact]
  have ht := contact_tangent_identity
  nlinarith

end C149.QubitLiteralHContact
