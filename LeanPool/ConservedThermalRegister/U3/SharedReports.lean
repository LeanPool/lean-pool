/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.FiniteEntropy

/-! # U3 Shared Reports -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d : ℕ}
/-- The involution that subtracts a report from a fixed origin to recover its noise coordinate. -/
def antiShift (θ : G d) : G d ≃ G d where
  toFun x := θ - x
  invFun x := θ - x
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _

/-- Product mass of a report block conditional on the fixed origin `θ`. -/
def like (p : G d → ℝ) (θ : G d) {k : ℕ} (y : Fin k → G d) : ℝ :=
  ∏ i, p (θ - y i)
/-- Joint mass of the uniformly drawn origin and the reports generated at that origin. -/
def latentJoint (p : G d → ℝ) (θ : G d) {k : ℕ} (y : Fin k → G d) : ℝ :=
  haarMass d * like p θ y
/-- Report-block mass obtained by summing out the one shared latent origin. -/
def reports (p : G d → ℝ) {k : ℕ} (y : Fin k → G d) : ℝ :=
  ∑ θ, latentJoint p θ y

theorem like_cons (p : G d → ℝ) (θ a : G d) {k : ℕ} (y : Fin k → G d) :
    like p θ (Fin.cons a y) = p (θ - a) * like p θ y := by
  simp [like, Fin.prod_univ_succ]

theorem shift_sum (p : G d → ℝ) (θ : G d) : (∑ x, p (θ - x)) = ∑ x, p x :=
  Equiv.sum_comp (antiShift θ) p

theorem like_normalized (p : G d → ℝ) (hn : ∑ z, p z = 1) (θ : G d) (k : ℕ) :
    (∑ y : Fin k → G d, like p θ y) = 1 := by
  classical
  rw [show (∑ y : Fin k → G d, like p θ y) = ∏ _ : Fin k, ∑ z, p (θ - z) from
    (Fintype.prod_sum (fun (_ : Fin k) z => p (θ - z))).symm, shift_sum, hn, prod_const_one]

theorem reports_normalized (p : G d → ℝ) (hn : ∑ z, p z = 1) (k : ℕ) :
    (∑ y : Fin k → G d, reports p y) = 1 := by
  simp only [reports, latentJoint]; rw [sum_comm]; simp only [← mul_sum, like_normalized p hn,
    mul_one]
  exact haar_normalized d

theorem reports_nonnegative (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) {k : ℕ} (y : Fin k → G d) :
    0 ≤ reports p y :=
  sum_nonneg fun _ _ => mul_nonneg (by unfold haarMass; positivity) (prod_nonneg fun _ _ => hp _)

theorem prefix_marginal (p : G d → ℝ) (hn : ∑ z, p z = 1) {k : ℕ} (y : Fin k → G d) :
    (∑ a, reports p (Fin.cons a y)) = reports p y := by
  unfold reports latentJoint
  simp_rw [like_cons]; rw [sum_comm]
  apply sum_congr rfl
  intro θ _
  simp only [← mul_sum, ← sum_mul, shift_sum, hn, one_mul]

/-- Physical input G=g is fair; the one write-noise z is reused by every read. -/
def writtenMass (p : G d → ℝ) {k : ℕ} (g : G d) (y : Fin k → G d) : ℝ :=
  haarMass d * ∑ z, p z * like p (g + z) y

theorem written_joint_exchangeable (p : G d → ℝ) {k : ℕ} (g : G d) (y : Fin k → G d) :
    writtenMass p g y = reports p (Fin.cons g y) := by
  unfold writtenMass reports latentJoint
  rw [← Equiv.sum_comp (Equiv.addLeft g) (fun θ => haarMass d * like p θ (Fin.cons g y))]
  simp [like_cons, mul_sum]

theorem written_marginal (p : G d → ℝ) (hn : ∑ z, p z = 1) (k : ℕ) (g : G d) :
    (∑ y : Fin k → G d, writtenMass p g y) = haarMass d := by
  unfold writtenMass
  rw [← mul_sum, sum_comm]
  simp only [← mul_sum, like_normalized p hn, mul_one, hn]

theorem reports_relabel (p : G d → ℝ) {k : ℕ} (e : Equiv.Perm (Fin k)) (y : Fin k → G d) :
    reports p (y ∘ e) = reports p y := by
  unfold reports latentJoint like; apply sum_congr rfl; intro θ _
  rw [show (∏ i, p (θ - (y ∘ e) i)) = ∏ i, p (θ - y i) from Equiv.prod_comp e (fun i => p (θ - y
    i))]

end
end U3
