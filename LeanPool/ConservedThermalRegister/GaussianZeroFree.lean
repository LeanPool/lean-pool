/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.GaussianPairs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! # Exact off-half nonvanishing at every temperature via Gaussian Poisson duality -/

@[expose] public section

namespace C200.Entropy.Pulse
open Real Complex
noncomputable section

/-- The unique real unit-circle phase at which a pair of equal leading sites cancels,
modulo the genuine integer period. -/
def HalfGate (u : ℝ) : Prop :=
  ∃ j : ℤ, u = (j : ℝ) + 1 / 2

private theorem half_neg_iff (u : ℝ) : HalfGate (-u) ↔ HalfGate u := by
  constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨-j - 1, ?_⟩ <;> push_cast <;> linarith

private theorem half_sub_int_iff (u : ℝ) (m : ℤ) : HalfGate (u - m) ↔ HalfGate u :=
  by
  constructor
  · rintro ⟨j, hj⟩; refine ⟨j + m, ?_⟩; push_cast; linarith
  · rintro ⟨j, hj⟩; refine ⟨j - m, ?_⟩; push_cast; linarith

private theorem half_of_circle (t : ℝ) (ht : circlePhase t = -1) : HalfGate t :=
  by
  rw [← circle_half] at ht
  obtain ⟨j, ej⟩ := Complex.exp_eq_exp_iff_exists_int.mp ht
  have eq := congrArg Complex.im ej
  simp only [ofReal_mul, ofReal_ofNat, mul_im, mul_re, re_ofNat, ofReal_re, im_ofNat,
    ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, I_im, mul_one, I_re, one_div,
    ofReal_inv, add_im, inv_re, normSq_ofNat, div_self_mul_self', inv_im, neg_zero,
    zero_div, intCast_re, intCast_im, sub_self] at eq
  refine ⟨j, ?_⟩
  apply eq_of_sub_eq_zero
  have p : 2 * Real.pi * (t - ((j : ℝ) + 1 / 2)) = 0 := by
    linarith only [eq]
  exact (mul_eq_zero.mp p).resolve_left (by positivity)

private theorem head_nonzero {a u : ℝ} (pa : 0 < a) (t : ℝ)
    (good : ¬HalfGate u ∨ ¬HalfGate t) : 1 + tilt a u t ≠ 0 :=
  by
  intro bad
  have ht : tilt a u t = -1 := by linear_combination bad
  have h := congrArg norm ht
  simp only [tilt, norm_mul, circle_unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_neg, norm_one] at h
  have hh : -a * (1 - 2 * u) = 0 := by rw [← Real.log_exp (-a * (1 - 2 * u)), h, Real.log_one]
  have eq : u = 1 / 2 := by rcases mul_eq_zero.mp hh with H | H <;> linarith
  have hg : HalfGate u := ⟨0, by simp [eq]⟩
  have ht' : circlePhase t = -1 := by simpa [tilt, eq] using ht
  exact good.elim (fun f => f hg) (fun f => f (half_of_circle t ht'))

/-- Reflection preserves the entire unnormalized series exactly, not only its magnitude. -/
theorem gSum_reflect (a u t : ℝ) : gSum a (-u) (-t) = gSum a u t :=
  by
  unfold gSum
  rw [← (Equiv.neg ℤ).tsum_eq (gTerm a (-u) (-t))]
  apply tsum_congr; intro k
  simp [gTerm, gWeight, sub_eq_add_neg, show (-(k : ℝ) + u) ^ 2 = ((k : ℝ) - u) ^ 2 by ring]

/-- Translating a gate by an integer changes the one-site characteristic only by a unit phase.
-/
theorem gSum_shift (a u t : ℝ) (j : ℤ) :
    gSum a (u + j) t = circlePhase (t * j) * gSum a u t :=
  by
  unfold gSum
  rw [← (Equiv.addRight j).tsum_eq (gTerm a (u + j) t), ← tsum_mul_left]
  apply tsum_congr; intro k
  simp only [Equiv.coe_addRight, Int.cast_add, gTerm, gWeight, add_sub_add_right_eq_sub,
    mul_add, circle_add];
  ring

/-- Uniform cold-side zero classification, restored to the uncentered original gate. -/
theorem cold_zero_free {a : ℝ} (pa : 3 ≤ a) (u t : ℝ) (good : ¬HalfGate u ∨ ¬HalfGate t) :
    gSum a u t ≠ 0 := by
  let v := u - round u
  have hv : |v| ≤ 1 / 2 := abs_sub_round u
  have good' : ¬HalfGate v ∨ ¬HalfGate t := by simpa only [v, half_sub_int_iff] using good
  have main : gSum a v t ≠ 0 := by
    by_cases h : 0 ≤ v
    · exact cold_pairs_nozero pa h (abs_le.mp hv).2 t (head_nonzero (by linarith) t good')
    · rw [← gSum_reflect]
      apply cold_pairs_nozero pa (by linarith) (by linarith [(abs_le.mp hv).1])
      apply head_nonzero (by linarith)
      simpa only [half_neg_iff] using good'
  have eq : v + (round u : ℝ) = u := sub_add_cancel _ _
  rw [← eq, gSum_shift]; exact mul_ne_zero (Complex.exp_ne_zero _) main

/-- Exponent form for applying the stock Gaussian Poisson summation theorem. -/
theorem gTerm_exp (a u t : ℝ) (k : ℤ) :
    gTerm a u t k =
      Complex.exp
        (-(a : ℂ) * ((k : ℂ) - (u : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (k : ℂ)) :=
  by
  unfold gTerm gWeight circlePhase
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Exact Poisson duality: the offset and Fourier phase exchange roles and the width
inverts. The prefactor is never zero at positive temperature. -/
theorem gSum_duality {a : ℝ} (pa : 0 < a) (u t : ℝ) :
    gSum a u t =
      (1 / ((a : ℂ) / Real.pi) ^ (1 / 2 : ℂ)) * circlePhase (u * t) *
        gSum (Real.pi ^ 2 / a) t (-u) :=
  by
  let P : ℂ := Real.pi
  let A : ℂ := (a : ℂ) / P
  let b : ℂ := A * u + Complex.I * t
  have pP : P ≠ 0 := by dsimp [P]; exact_mod_cast Real.pi_ne_zero
  have pA : (a : ℂ) ≠ 0 := by exact_mod_cast pa.ne'
  have Ar : 0 < A.re := by
    change 0 < ((a : ℂ) / (Real.pi : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]; exact div_pos pa Real.pi_pos
  let E : ℂ := Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2)
  have lhs (k : ℤ) :
    gTerm a u t k = E * Complex.exp (-P * A * (k : ℂ) ^ 2 + 2 * P * b * (k : ℂ)) :=
    by
    rw [gTerm_exp]; unfold E; rw [← Complex.exp_add]; congr 1
    dsimp [A, b]; field_simp; dsimp [P]; ring
  have rhs (k : ℤ) :
    E * Complex.exp (-P / A * ((k : ℂ) + Complex.I * b) ^ 2) =
      circlePhase (u * t) * gTerm (Real.pi ^ 2 / a) t (-u) k :=
    by
    rw [gTerm_exp]; unfold E circlePhase
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    push_cast; dsimp [b, A, P]
    field_simp
    ring_nf; simp [Complex.I_sq]
  unfold gSum; simp_rw [lhs]
  rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic Ar b]
  change E * ((1 / A ^ (1 / 2 : ℂ)) * _) = (1 / A ^ (1 / 2 : ℂ)) * circlePhase (u * t) * _
  rw [mul_left_comm]
  change
    (1 / A ^ (1 / 2 : ℂ)) *
        (E * (∑' k : ℤ, Complex.exp (-P / A * ((k : ℂ) + Complex.I * b) ^ 2))) =
      _
  have tr :
    E * (∑' k : ℤ, Complex.exp (-P / A * ((k : ℂ) + Complex.I * b) ^ 2)) =
      circlePhase (u * t) * (∑' k : ℤ, gTerm (Real.pi ^ 2 / a) t (-u) k) :=
    by rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr rhs
  rw [tr, mul_assoc]

/-- Exact one-site nonvanishing criterion in the direction required here: no zero
is possible unless both gate and Fourier phase are half integral, at any temperature. -/
theorem gSum_ne_zero {a : ℝ} (pa : 0 < a) (u t : ℝ) (good : ¬HalfGate u ∨ ¬HalfGate t) :
    gSum a u t ≠ 0 := by
  by_cases large : 3 ≤ a
  · exact cold_zero_free large u t good
  · have dual : 3 ≤ Real.pi ^ 2 / a := by
      apply (le_div_iff₀ pa).mpr
      nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
    have ok : ¬HalfGate t ∨ ¬HalfGate (-u) := by simpa only [half_neg_iff, or_comm] using good
    rw [gSum_duality pa]
    apply
      mul_ne_zero (mul_ne_zero (one_div_ne_zero ?_) (Complex.exp_ne_zero _))
        (cold_zero_free dual t (-u) ok)
    exact
      Complex.cpow_ne_zero_iff.mpr
        (Or.inl (div_ne_zero (by exact_mod_cast pa.ne') (by exact_mod_cast Real.pi_ne_zero)))

/-- Normalizing the discrete Gaussian changes this series only by the reciprocal partition. -/
theorem gaussian_mean_eq (a u t : ℝ) :
    infiniteMean (gLaw a u) t = ((∑' k : ℤ, gWeight a u k : ℝ) : ℂ)⁻¹ * gSum a u t :=
  by
  unfold infiniteMean gSum; rw [← tsum_mul_left]; apply tsum_congr; intro k
  unfold gLaw gTerm; push_cast; ring

/-- The C200 frozen positive entropy-rate deficit for every off-half physical shifted
discrete Gaussian, with arbitrary positive inverse width (equivalently temperature). -/
theorem off_half_gaussian_strict_rate {a : ℝ} (pa : 0 < a) (u : ℝ) (gate : ¬HalfGate u) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∃ K : ℕ,
          ∀ d : ℕ, K ≤ d → Code.H (registerLaw d (gLaw a u)) ≤ (d : ℝ) * (Real.log 2 - δ) :=
  by
  apply gaussian_rate_of_nonvanishing pa u
  intro t _
  rw [gaussian_mean_eq]
  exact
    mul_ne_zero (inv_ne_zero (by exact_mod_cast (gaussian_partition_pos pa u).ne'))
      (gSum_ne_zero pa u t (Or.inl gate))
end
end C200.Entropy.Pulse
