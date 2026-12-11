/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The two-time spring kernel

The rate derivative of the two-mode coefficient in C173 Eq. (38).
The proof starts from the printed kernel, before identification with the
actual likelihood jet or construction of the Gaussian bridge probes.
-/

@[expose] public section

noncomputable section

namespace C173.SpringProfile

/-- The contribution of one dark rate to the printed two-time kernel. -/
def darkMode (α r x : ℝ) : ℝ :=
  ((x + α) / x) ^ 2 * Real.exp (-2 * x * r)

/-- Derivative in the dark rate. The first term is strictly negative and the
second term is nonpositive for a nonnegative time separation. -/
theorem darkMode_derivative (α r x : ℝ) (hx : 0 < x) :
    HasDerivAt (darkMode α r)
      ((-(2 * α * ((x + α) / x) / x ^ 2) - 2 * r * ((x + α) / x) ^ 2) *
        Real.exp (-2 * x * r)) x := by
  have hratio : HasDerivAt (fun y : ℝ ↦ (y + α) / y) (-α / x ^ 2) x := by
    convert ((hasDerivAt_id x).add_const α).div (hasDerivAt_id x) hx.ne' using 1
    · rfl
    · simp only [id_eq, one_mul, mul_one, sub_add_cancel_left]
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * y * r))
      (Real.exp (-2 * x * r) * (-2 * r)) x := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul (-2)).mul_const r).exp
  have h := (hratio.fun_pow 2).mul hexp
  change HasDerivAt (darkMode α r) _ x at h
  convert h using 1
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The rate derivative is strictly negative, including zero time separation. -/
theorem darkMode_deriv_neg {α r x : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hx : 0 < x) :
    deriv (darkMode α r) x < 0 := by
  rw [(darkMode_derivative α r x hx).deriv]
  apply mul_neg_of_neg_of_pos _ (Real.exp_pos _)
  exact sub_lt_zero.mpr ((neg_lt_zero.mpr (by positivity)).trans_le (by positivity))

/-- Exact Eq. (38) kernel for the 16-site example, with multiplicities 6 and 9. -/
def twoTimeKernel (α r k : ℝ) : ℝ :=
  6 * darkMode α r (α + 4 * k) + 9 * darkMode α r (α + 8 * k)

/-- The physical spring derivative of Eq. (38) is strictly negative at every lag. -/
theorem twoTimeKernel_deriv_neg {α r k : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (hk : 0 ≤ k) : deriv (twoTimeKernel α r) k < 0 := by
  have hx4 : 0 < α + 4 * k := by positivity
  have hx8 : 0 < α + 8 * k := by positivity
  have h4 : HasDerivAt (fun j : ℝ ↦ α + 4 * j) 4 k := by
    simpa using ((hasDerivAt_id k).const_mul (4 : ℝ)).const_add α
  have h8 : HasDerivAt (fun j : ℝ ↦ α + 8 * j) 8 k := by
    simpa using ((hasDerivAt_id k).const_mul (8 : ℝ)).const_add α
  have hD4 : HasDerivAt (darkMode α r) (deriv (darkMode α r) (α + 4 * k))
      (α + 4 * k) := by
    simpa only [(darkMode_derivative α r _ hx4).deriv] using darkMode_derivative α r _ hx4
  have hD8 : HasDerivAt (darkMode α r) (deriv (darkMode α r) (α + 8 * k))
      (α + 8 * k) := by
    simpa only [(darkMode_derivative α r _ hx8).deriv] using darkMode_derivative α r _ hx8
  have hD := (((hD4.comp k h4).const_mul 6).add ((hD8.comp k h8).const_mul 9)).deriv
  change deriv (twoTimeKernel α r) k =
    6 * (deriv (darkMode α r) (α + 4 * k) * 4) +
      9 * (deriv (darkMode α r) (α + 8 * k) * 8) at hD
  rw [hD]
  exact add_neg (mul_neg_of_pos_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (darkMode_deriv_neg hα hr hx4) (by norm_num)))
    (mul_neg_of_pos_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (darkMode_deriv_neg hα hr hx8) (by norm_num)))

/-- The integral on the right of (E6) is strictly negative whenever the
two squared bumps have product supported on a set of positive measure. -/
theorem two_bump_pairing_neg (ν : MeasureTheory.Measure (ℝ × ℝ))
    {α k : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (b₁ b₂ : ℝ → ℝ)
    (hsupp : 0 < ν (Function.support (fun z : ℝ × ℝ ↦ b₁ z.1 ^ 2 * b₂ z.2 ^ 2)))
    (hint : MeasureTheory.Integrable (fun z : ℝ × ℝ ↦
      b₁ z.1 ^ 2 * b₂ z.2 ^ 2 * deriv (twoTimeKernel α |z.1 - z.2|) k) ν) :
    (18 / (16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
      b₁ z.1 ^ 2 * b₂ z.2 ^ 2 * deriv (twoTimeKernel α |z.1 - z.2|) k ∂ν) < 0 := by
  let w (z : ℝ × ℝ) := b₁ z.1 ^ 2 * b₂ z.2 ^ 2
  let d (z : ℝ × ℝ) := deriv (twoTimeKernel α |z.1 - z.2|) k
  have hd (z) : d z < 0 := twoTimeKernel_deriv_neg hα (abs_nonneg _) hk
  have hnn (z) : 0 ≤ -(w z * d z) := by
    rw [neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by dsimp only [w]; positivity) (hd z).le
  have he : Function.support (fun z ↦ -(w z * d z)) = Function.support w := by
    ext z
    simp [(hd z).ne, Function.mem_support]
  have hp : 0 < ∫ z, -(w z * d z) ∂ν :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hnn hint.neg).2 (he.symm ▸ hsupp)
  rw [MeasureTheory.integral_neg] at hp
  exact mul_neg_of_pos_of_neg (by norm_num) (neg_pos.mp hp)

end C173.SpringProfile
