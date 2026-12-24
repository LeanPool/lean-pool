/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite positive kernels

An autocorrelation pulled back by a homomorphism preserves positivity of
a translation - invariant quadratic form. No Fourier expansion is needed.
-/

@[expose] public section

noncomputable section
namespace Twist.Lower

variable {P X : Type*} [AddCommGroup P] [Fintype P] [AddCommGroup X] [Fintype X]

/-- Nonnegative quadratic form associated with a translation kernel. -/
def PosKernel (f : P → ℝ) : Prop :=
  ∀ a : P → ℝ, 0 ≤ ∑ x, ∑ y, f (x - y) * a x * a y

/-- Correlation of a function with its translate, with counting measure. -/
def corr (u : X → ℝ) (a : X) : ℝ := ∑ z, u (z + a) * u z

theorem corr_neg (u : X → ℝ) (a : X) : corr u (-a) = corr u a := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.addRight (-a)) _ _ ?_
  intro z
  change u (z + -a) * u z = u (z + -a + a) * u (z + -a)
  rw [add_assoc, neg_add_cancel, add_zero, mul_comm]

theorem posKernel_one : PosKernel (fun _ : P => (1 : ℝ)) := by
  intro a
  simp only [one_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_self_nonneg _

theorem PosKernel.add {f g : P → ℝ} (hf : PosKernel f) (hg : PosKernel g) :
    PosKernel (fun x => f x + g x) := by
  intro a
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hf a) (hg a)

theorem PosKernel.scale {f : P → ℝ} (hf : PosKernel f) {c : ℝ} (hc : 0 ≤ c) :
    PosKernel (fun x => c * f x) := by
  intro a
  simpa only [Finset.mul_sum, mul_assoc] using mul_nonneg hc (hf a)

/-- Multiplication by a pulled-back correlation preserves kernel positivity. -/
theorem PosKernel.mul_corr {f : P → ℝ} (hf : PosKernel f)
    (φ : P →+ X) (u : X → ℝ) : PosKernel (fun p => f p * corr u (φ p)) := by
  intro a
  have he (x y : P) :
      f (x - y) * corr u (φ (x - y)) * a x * a y =
        ∑ z, f (x - y) * (a x * u (z + φ x)) * (a y * u (z + φ y)) := by
    unfold corr
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    symm
    refine Fintype.sum_equiv (Equiv.addRight (φ y)) _ _ ?_
    intro z
    simp only [Equiv.coe_addRight, map_sub, add_assoc, add_sub_cancel]
    ring
  simp_rw [he]
  conv_rhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun z _ => hf (fun x => a x * u (z + φ x))

theorem PosKernel.sum_nonneg {f : P → ℝ} (hf : PosKernel f) : 0 ≤ ∑ p, f p := by
  have he (x : P) : (∑ y, f (x - y)) = ∑ y, f y :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
  have h := hf (fun _ => 1)
  simp only [mul_one, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast (Fintype.card_pos (α := P)))

end Twist.Lower
