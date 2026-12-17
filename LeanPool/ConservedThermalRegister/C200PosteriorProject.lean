/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PosteriorLedger

/-! # Posterior on the true predecessor after projecting all the native signed reports -/

@[expose] public section

namespace C200.Physical
open U3 Finset
noncomputable section
private theorem push_row {Z H : Type*} [Fintype Z] [AddCommGroup Z]
    [AddCommGroup H] (p : Z → ℝ) (P : Z →+ H) (a : Z) :
    pushLaw (readLaw p a) P = readLaw (pushLaw p P) (P a) := by
  classical
  funext y; rw [← project_signed_report]
  unfold pushLaw
  rw [← (Equiv.subLeft a).sum_comp (fun z => if P z = y then readLaw p a z else 0)]
  simp only [Equiv.subLeft_apply, readLaw, sub_sub_cancel]
private theorem push_scaled {X Y : Type*} [Fintype X] (c : ℝ) (f : X → ℝ)
    (P : X → Y) (b : Y) : pushLaw (fun x => c * f x) P b = c * pushLaw f P b := by
  classical simp only [pushLaw, mul_sum, mul_ite, mul_zero]
private theorem push_plus {X Y : Type*} [Fintype X] (f g : X → ℝ) (P : X → Y)
    (b : Y) : pushLaw (fun x => f x + g x) P b = pushLaw f P b + pushLaw g P b := by
  classical
  unfold pushLaw; rw [← sum_add_distrib]
  apply sum_congr rfl; intro x _; split <;> simp_all
private theorem coarse_origin (d K : ℕ) (p : G (d + 1) → ℝ) (a : G d) (y : Fin K → G d) :
    pushLaw
        (fun z =>
          latentJoint p (dyadicPair d (a, false)) z +
            latentJoint p (dyadicPair d (a, true)) z)
        (fun z : Fin K → G (d + 1) => nativeDrop d ∘ z) y =
      latentJoint (pushLaw p (nativeDrop d)) a y :=
  by
  rw [push_plus]
  have atom (b : Bool) :
    pushLaw (fun z => latentJoint p (dyadicPair d (a, b)) z)
        (fun z : Fin K → G (d + 1) => nativeDrop d ∘ z) y =
      haarMass (d + 1) * like (pushLaw p (nativeDrop d)) a y :=
    by
    let g := dyadicPair d (a, b)
    change pushLaw (fun z => haarMass (d + 1) * likelihood (readLaw p g) z) _ _ = _
    rw [push_scaled, push_iid, push_row, show nativeDrop d g = a from dyadicPair_drop ..]; rfl
  rw [atom, atom]
  have e : haarMass (d + 1) + haarMass (d + 1) = haarMass d := by
    simp [haarMass, pow_succ]
    ring
  rw [← add_mul, e]; rfl
/-- The coarse origin's conditional entropy after all full-resolution observations is at most
that after projecting those same observations, where the joint law is exactly the native one.
-/
theorem predecessor_bound (d K : ℕ) (p : G (d + 1) → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ y : Fin K → G (d + 1),
        rowH
          (fun a : G d =>
            latentJoint p (dyadicPair d (a, false)) y +
              latentJoint p (dyadicPair d (a, true)) y)) ≤
      originGiven (pushLaw p (nativeDrop d)) K :=
  by
  let f := fun (y : Fin K → G (d + 1)) (a : G d) =>
    latentJoint p (dyadicPair d (a, false)) y + latentJoint p (dyadicPair d (a, true)) y
  have nn (a : G (d + 1)) (y : Fin K → G (d + 1)) : 0 ≤ latentJoint p a y := by
    unfold latentJoint haarMass like;
    exact mul_nonneg (by positivity) (prod_nonneg (fun _ _ => hp _))
  have e :=
    rowH_coarsen f (fun y a => add_nonneg (nn _ y) (nn _ y)) (fun z => nativeDrop d ∘ z)
  rw [joint_row]
  apply e.trans_eq; apply sum_congr rfl; intro y _; congr 1; funext a; exact coarse_origin ..
end
end C200.Physical
