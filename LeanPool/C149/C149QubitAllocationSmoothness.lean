/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitContinuousAllocationContact
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smoothness of the actual literal support and allocation relaxation.
The local inverse is the existing genuine capacity inverse. -/

@[expose] public section


noncomputable section
namespace C149.QubitAllocationSmoothness
open C149.DRE46Scalar C149.QubitLateScalar C149.QubitParametricDerivatives
open C149.QubitLiteralHDerivatives C149.QubitLiteralHContact
open C149.QubitContinuousAllocationContact
open Filter
open scoped Topology

theorem contDiffAt_R (n : WithTop ℕ∞) (v : ℝ) (hv : d < v) :
    ContDiffAt ℝ n R v := by
  have hv0 : 0 < v := by dsimp [d] at hv; linarith
  have hp : v*(v-d) ≠ 0 := ne_of_gt (mul_pos hv0 (sub_pos.mpr hv))
  exact (contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)).sqrt hp

theorem contDiffAt_mcap (n : WithTop ℕ∞) (v : ℝ) (hv : d < v) :
    ContDiffAt ℝ n mcap v := by
  exact (contDiffAt_id.add (contDiffAt_R n v hv)).div_const 2

theorem contDiffAt_C (n : WithTop ℕ∞) (v : ℝ) (hv : d < v) :
    ContDiffAt ℝ n C v := by
  exact contDiffAt_id.add (contDiffAt_mcap n v hv)

theorem contDiffAt_Y (n : WithTop ℕ∞) (v : ℝ) (hv : d < v) :
    ContDiffAt ℝ n Y v := by
  have hv0 : 0 < v := by dsimp [d] at hv; linarith
  have hb : ContDiffAt ℝ n B v :=
    contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (by positivity)
  exact (hb.mul contDiffAt_id).add (contDiffAt_const.mul (contDiffAt_mcap n v hv))

theorem contDiffAt_capacityLocalInverse (n : WithTop ℕ∞) (v : ℝ) (hv : d < v) :
    ContDiffAt ℝ n (capacityLocalInverse v hv) (C v) := by
  let hs := (hasStrictDerivAt_C v hv).hasStrictFDerivAt_equiv
    (ne_of_gt (capacityDerivative_pos v hv))
  let e := hs.toOpenPartialHomeomorph C
  have hat : e.symm (C v) = v := capacityLocalInverse_at v hv
  change ContDiffAt ℝ n e.symm (C v)
  apply e.contDiffAt_symm_deriv (ne_of_gt (capacityDerivative_pos v hv))
    hs.image_mem_toOpenPartialHomeomorph_target
  · change HasDerivAt C (1+mp v) (e.symm (C v))
    rw [hat]
    exact hasDerivAt_C v hv
  · change ContDiffAt ℝ n C (e.symm (C v))
    rw [hat]
    exact contDiffAt_C n v hv

theorem contDiffAt_literalH_capacity (n : WithTop ℕ∞) (v : ℝ)
    (hv : d < v) (hv1 : v < 1) : ContDiffAt ℝ n literalH (C v) := by
  have hy : ContDiffAt ℝ n Y (capacityLocalInverse v hv (C v)) := by
    rw [capacityLocalInverse_at v hv]
    exact contDiffAt_Y n v hv
  exact (hy.comp (C v) (contDiffAt_capacityLocalInverse n v hv)).congr_of_eventuallyEq
    (literalH_eventuallyEq_inverse v hv hv1)

theorem contDiffAt_literalH_interior (n : WithTop ℕ∞) (c : ℝ)
    (hc : c ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) : ContDiffAt ℝ n literalH c := by
  obtain ⟨v,hv,hCv⟩ := exists_interior_angle c hc
  simpa only [hCv] using contDiffAt_literalH_capacity n v hv.1 hv.2

theorem contDiffAt_activeInput (n : WithTop ℕ∞) (xi u : ℝ) (hu : u ≠ 0) :
    ContDiffAt ℝ n (activeInput xi) u := by
  exact contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hu)

theorem contDiffAt_allocationValue (n : WithTop ℕ∞) (xi u : ℝ) (hu : u ≠ 0)
    (hy : activeInput xi u ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) :
    ContDiffAt ℝ n (allocationValue xi) u := by
  exact contDiffAt_const.add (contDiffAt_id.mul
    (((contDiffAt_literalH_interior n _ hy).comp u
      (contDiffAt_activeInput n xi u hu)).sub contDiffAt_const))

theorem contDiffAt_allocationValue_theta (n : WithTop ℕ∞) (xi : ℝ)
    (hxi : C149.QubitUniqueContact.xidagger < xi) (hxi2 : xi < 2) :
    ContDiffAt ℝ n (allocationValue xi) (theta xi) := by
  apply contDiffAt_allocationValue n xi (theta xi)
    (ne_of_gt (theta_mem xi hxi hxi2).1)
  rw [activeInput_theta xi hxi2]
  exact ⟨by linarith [C149.QubitUniqueContact.xidagger_bounds.1],
    C149.QubitUniqueContact.xidagger_bounds.2⟩

end C149.QubitAllocationSmoothness
