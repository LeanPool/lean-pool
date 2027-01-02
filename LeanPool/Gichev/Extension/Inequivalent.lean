/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Parameters
public import LeanPool.Gichev.Extension.QuarticKernel

/-!
# Distinguishing quadratic cones using trace invariants
-/

@[expose] public section

noncomputable section
namespace Conic.Five
open Niven (Q)
open MvPolynomial
open ForgetDB.Harmonics.Angular.Cartesian (lap_chain)

/-- An invariant alternative to sorting eigenvalues. The Laplacian and the
    iterated Laplacian of the square scale with weights one and two. -/
theorem traceQ (a b c : ℝ) : lap (Q a b c) = C (2 * (a + b + c)) := by
  simp only [lap, Q, pow_two, map_add, map_mul, map_ofNat, Derivation.leibniz,
    pderiv_C, pderiv_X_self, h01, h02, h10, h12, h20, h21, smul_eq_mul,
    mul_zero, add_zero, zero_add, mul_one]
  ring

theorem lap_scale (t : ℝ) (p : Form) : lap (C t * p) = C t * lap p := by
  simp only [lap, pderiv_C_mul, mul_add]

theorem trace2 (a b : ℝ) : lap (lap (Q a b 1 ^ 2)) =
    C (8 * (a + b + 1) ^ 2 + 16 * (a ^ 2 + b ^ 2 + 1)) := by
  rw [pow_two]
  have h : Q a b 1 = six a b 1 0 0 0 := by simp [six]
  conv => lhs; arg 1; arg 1; arg 2; rw [h]
  rw [lap_six]
  simp only [six, mul_zero, map_zero, zero_mul, add_zero]
  rw [← e2, lap_scale, traceQ, ←map_mul]
  congr 1
  ring

theorem lap_turn {e : Frame} (he : Orthonormal ℝ e) (p : Form) :
    lap (rotate e p) = rotate e (lap p) := by
  have hh := lap_chain he p
  simp only [ForgetDB.Harmonics.Angular.Cartesian.lap, Fin.sum_univ_three] at hh
  exact hh

theorem fixed (e : Frame) (t : ℝ) : rotate e (C t) = C t := by
  rw [rotate, aeval_C, algebraMap_eq]

theorem distinct {e : Frame} (he : Orthonormal ℝ e) (t : ℝ) :
    rotate e (Q (A₀ plus) (B₀ plus) 1) ≠ C t * Q (A₀ minus) (B₀ minus) 1 := by
  intro eq
  have h := congrArg lap eq
  rw [lap_turn he, traceQ, fixed, lap_scale, traceQ, ←map_mul] at h
  have h' := congrArg (fun p => lap (lap (p ^ 2))) eq
  rw [← map_pow, lap_turn he, lap_turn he, trace2, fixed, mul_pow,
    ←map_pow, lap_scale, lap_scale, trace2,
    ← map_mul] at h'
  have l := congrArg (eval (0 : Vec)) h
  have r := congrArg (eval (0 : Vec)) h'
  rw [eval_C, eval_C] at l r
  have A (s) : A₀ s + B₀ s = s := by unfold A₀ B₀; ring
  have B (s) (hs : s = plus ∨ s = minus) : A₀ s ^ 2 + B₀ s ^ 2 + 1 = 16 * s + 34 := by
    have hh := (ordered hs).1.2
    rw [A] at hh
    have he := signs_s.mpr hs
    rw [←A s] at he
    linear_combination he - 2 * hh + 2 * (A s)
  rw [A, A] at l
  rw [A, A, B plus (Or.inl rfl), B minus (Or.inr rfl)] at r
  have hp := signs_s.mpr (Or.inl (rfl : plus = plus))
  have hm := signs_s.mpr (Or.inr (rfl : minus = minus))
  have u : plus + 2 = t ^ 2 * (minus + 2) := by
    have hh := congrArg (fun x : ℝ => x ^ 2) l
    linear_combination (hh - 4 * hp + 4 * t ^ 2 * hm) / 16
  have v : t ^ 2 = 1 := by
    linear_combination -(r - 8 * hp + 8 * t ^ 2 * hm - 288 * u) / 32
  rw [v, one_mul] at u
  unfold plus minus at u
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
end Conic.Five
end
