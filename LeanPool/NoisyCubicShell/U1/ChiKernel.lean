/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.Walsh
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Chi Kernel -/

@[expose] public section
namespace U1.Chi
open Finset
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
noncomputable section
/-- Mass of a fair output word, not the physical marginal. -/
def fair (I : Type*) [Fintype I] : ℝ :=
  ∏ _i : I, (1 / 2 : ℝ)
omit [DecidableEq I] in
theorem fair_pos : 0 < fair I :=
  prod_pos fun _ _ => by norm_num

/-- Actual product of conditional Bernoulli detector probabilities. -/
def kernel (d : ℝ) (a : I → ℝ) (y : I → Bool) : ℝ :=
  ∏ i, bsc (d * a i) (y i)
theorem kernel_sum (d : ℝ) (a : I → ℝ) : (∑ y, kernel d a y) = 1 := by
  classical
  unfold kernel
  rw [← Fintype.prod_sum (fun i b => bsc (d * a i) b)]
  simp only [detector_sum, prod_const_one]
theorem fair_sum : (∑ _y : I → Bool, fair I) = 1 :=
  by
  convert kernel_sum (0 : ℝ) (fun _ : I => (0 : ℝ)) using 1
  simp [kernel, bsc, fair]

omit [DecidableEq I] in
theorem kernel_nonneg (d : ℝ) (hd : |d| ≤ 1) (a : I → ℝ) (ha : ∀ i, a i ^ 2 = 1)
    (y : I → Bool) : 0 ≤ kernel d a y :=
  by
  apply prod_nonneg; intro i _
  have aa := ha i
  have v : a i = 1 ∨ a i = -1 :=
    by
    have : (a i - 1) * (a i + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with z | z <;> [left; right] <;> linarith
  obtain ⟨dlo, dhi⟩ := abs_le.mp hd
  rcases v with h | h <;> cases z : y i <;> simp [bsc, sign, h] <;> linarith

/-- A heat sign cancels between two copies, not between different sites. -/
theorem coordinate_overlap (d a a' : ℝ) (h : Bool) :
    (∑ y : Bool, bsc (d * (sign h * a)) y * bsc (d * (sign h * a')) y / (1 / 2 : ℝ)) =
      1 + d ^ 2 * (a * a') :=
  by cases h <;> simp [bsc, sign] <;> ring

theorem two_copy_kernel (d : ℝ) (h : I → Bool) (a a' : I → ℝ) :
    (∑ y,
        kernel d (fun i => sign (h i) * a i) y * kernel d (fun i => sign (h i) * a' i) y /
          fair I) =
      ∏ i, (1 + d ^ 2 * (a i * a' i)) :=
  by
  classical
  unfold kernel fair
  simp_rw [← prod_mul_distrib, ← prod_div_distrib]
  rw [←
    Fintype.prod_sum
      (fun i b =>
        bsc (d * (sign (h i) * a i)) b * bsc (d * (sign (h i) * a' i)) b / (1 / 2 : ℝ))]
  simp_rw [coordinate_overlap]

/-- Signed mass: Haar ground is sampled afresh independently of the fixed heat pattern. -/
def amp (d : ℝ) (L : I → AddChar G ℝ) (h : I → Bool) (f : G → ℝ) (y : I → Bool) : ℝ :=
  (∑ g, f g * kernel d (fun i => sign (h i) * L i g) y) / Fintype.card G

/-- The sum of squared coordinate masses, each divided by the same reference value `q`. -/
def energy {Y : Type*} [Fintype Y] (q : ℝ) (p : Y → ℝ) :=
  ∑ y, p y ^ 2 / q

theorem rotate_sum {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (F : A → B → C → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ c, ∑ a, F a b c := by
  rw [sum_comm]
  apply sum_congr rfl; intro _ _; rw [sum_comm]

theorem energy_two_copy (d : ℝ) (L : I → AddChar G ℝ) (h : I → Bool) (f : G → ℝ) :
    energy (fair I) (amp d L h f) =
      (∑ g, ∑ k, (f g * f k) * ∏ i, (1 + d ^ 2 * (L i g * L i k))) /
        (Fintype.card G : ℝ) ^ 2 :=
  by
  classical
  let K (g : G) (y : I → Bool) := kernel d (fun i => sign (h i) * L i g) y
  have step (y : I → Bool) :
    (amp d L h f y) ^ 2 / fair I =
      (∑ g, ∑ k, (f g * f k) * (K g y * K k y / fair I)) / (Fintype.card G : ℝ) ^ 2 :=
    by
    unfold amp
    simp only [div_pow, sq (∑ g, _), sum_mul, mul_sum]
    simp [K, div_eq_mul_inv, mul_sum, mul_assoc, mul_left_comm, mul_comm]
  unfold energy
  simp_rw [step]
  simp only [div_eq_mul_inv] at *
  rw [← sum_mul, rotate_sum]
  congr 1
  apply sum_congr rfl; intro g _
  apply sum_congr rfl; intro k _
  rw [← mul_sum]
  congr 1
  simpa only [div_eq_mul_inv] using two_copy_kernel d h (fun i => L i g) (fun i => L i k)
end
end U1.Chi
