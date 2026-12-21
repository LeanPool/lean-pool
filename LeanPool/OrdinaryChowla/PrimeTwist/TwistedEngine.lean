/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia, Vlado Vojdanovski
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified to handle arbitrary real frequencies and the displaced simple pole.
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Regular
public import LeanPool.OrdinaryChowla.PrimeTwist.Pole

/-!
# Effective uniform bounds for twisted partial sums

Separate the translated pole on the initial line, shift the regular part
and bound the unsmoothed partial sum by exact unit differencing.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist
open ErdosGRH

variable {a : ℕ → ℂ} {E : ℂ → ℂ} {ρ : ℂ} {M : ℝ}

theorem psi1_twist_diff_eq (hI : BridgeInput a E ρ M) (u : ℝ) {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    (psi1 (twist a u) (x + h) - psi1 (twist a u) x) / h =
      ρ * (kernel x h ((u : ℂ) * I + 1) - 1 / ((u : ℂ) * I + 1)) -
        (1 / (2 * Real.pi)) • ∫ t : ℝ, logDeriv E (2 + t * I - u * I) * kernel x h (2 + t * I) := by
  have hx0 : 0 < x := by linarith
  rw [psi1_diff_eq_integral (coeff_twist hI.coeff_le u) hx0 hh]
  have hLS : ∀ t : ℝ, LSeries (twist a u) (2 + t * I) =
      ρ / ((2 : ℂ) + t * I - u * I - 1) - logDeriv E (2 + t * I - u * I) := by
    intro t
    rw [LSeries_twist]
    exact (hI.hasSum (2 + t * I - u * I) (by simp)).LSeries_eq
  have hpt : ∀ t : ℝ, LSeries (twist a u) (2 + t * I) * kernel x h (2 + t * I) =
      ρ * (kernel x h (2 + t * I) / ((2 : ℂ) + t * I - u * I - 1)) -
        logDeriv E (2 + t * I - u * I) * kernel x h (2 + t * I) := by
    intro t
    rw [hLS t]
    ring
  -- integrability of the two pieces
  have hint2 : Integrable (fun t : ℝ ↦ logDeriv E (2 + t * I - u * I) * kernel x h
    (2 + t * I)) := by
    have h := (translated_regular hI.regular u).integrable_line hx0 hh (σ := 2) (by norm_num) le_rfl
    simpa using h
  have hint1 : Integrable (fun t : ℝ ↦ ρ * (kernel x h (2 + t * I) / ((2 : ℂ) + t * I - u * I -
    1))) := by
    refine Integrable.const_mul ?_ ρ
    have hcont : Continuous (fun t : ℝ ↦ kernel x h (2 + t * I) / ((2 : ℂ) + t * I - u * I -
      1)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hc : ContinuousAt (fun t : ℝ ↦ (2 : ℂ) + t * I) t := by fun_prop
      have hk := (differentiableAt_kernel hx0 hh (s := 2 + t * I) (by simp)).continuousAt
      refine (hk.comp_of_eq hc rfl).div (by fun_prop) ?_
      exact ne_zero_of_re_pos (by simp)
    refine ((integrable_inv_one_add_sq).const_mul (2 * (x + h) ^ (3 : ℝ) / h)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
    have hre : ((2 : ℂ) + t * I).re = 2 := by simp
    have hK := norm_kernel_le' hx0 hh (s := 2 + t * I) (by rw [hre]; norm_num)
    rw [hre] at hK
    have hs1 : 1 ≤ ‖(2 : ℂ) + t * I - u * I - 1‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      norm_num
    have hnorm : 1 + t ^ 2 ≤ ‖(2 : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; nlinarith [sq_nonneg t]
    rw [norm_div]
    have hk0 := norm_nonneg (kernel x h (2 + t * I))
    calc ‖kernel x h (2 + t * I)‖ / ‖(2 : ℂ) + t * I - u * I - 1‖ ≤ ‖kernel x h (2 + t * I)‖ :=
          div_le_self hk0 hs1
      _ ≤ 2 * (x + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 : ℂ) + t * I‖ ^ 2) := hK
      _ ≤ 2 * (x + h) ^ (3 : ℝ) / (h * (1 + t ^ 2)) := by
          rw [show (2 : ℝ) + 1 = 3 by norm_num]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hnorm hh.le
      _ = 2 * (x + h) ^ (3 : ℝ) / h * (1 + t ^ 2)⁻¹ := by
          field_simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hint1 hint2,
    integral_const_mul, smul_sub, ← mul_smul_comm, shifted_main_term_kernel (z := (u : ℂ) * I)
      (by simp) hx hh]

/-- A uniform twisted estimate, with the pole term evaluated explicitly. -/
theorem twistedEngine (hI : BridgeInput a E ρ M) (u : ℝ) {x h δ : ℝ}
    (hx : 1 ≤ x) (hh : 0 < h) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ‖(psi1 (twist a u) (x + h) - psi1 (twist a u) x) / h -
      ρ * (kernel x h ((u : ℂ) * I + 1) - 1 / ((u : ℂ) * I + 1))‖ ≤
      2880 / δ ^ 2 * (x + h) ^ (1 / 2 + δ) *
        Real.log (M * (1 + |u|) * ((x + h) / h + 5)) * Real.log ((x + h) / h + 5) := by
  have hx0 : 0 < x := by linarith
  have hG := translated_regular hI.regular u
  rw [psi1_twist_diff_eq hI u hx hh, hG.integral_shift hx0 hh (σ := 1 / 2 + δ)
    (by linarith) (by linarith), sub_sub_cancel_left, norm_neg, norm_smul]
  have hpi : ‖(1 / (2 * Real.pi) : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  exact (mul_le_of_le_one_left (norm_nonneg _) hpi).trans
    (hG.norm_integral_line_le hx0 hh hδ hδ2)

/-- Exact unit differencing gives a sharp cutoff for arbitrary twisted coefficients. -/
theorem norm_twisted_sum (hI : BridgeInput a E ρ M) (u : ℝ) {x : ℕ} {δ : ℝ}
    (hx : 1 ≤ x) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Icc 1 x, twist a u n‖ ≤
      ‖ρ‖ * (2 * (x + 1 + 1) / (1 + |u|)) +
      2880 / δ ^ 2 * ((x : ℝ) + 1) ^ (1 / 2 + δ) *
        Real.log (M * (1 + |u|) * ((x : ℝ) + 1 + 5)) * Real.log ((x : ℝ) + 1 + 5) := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hest := twistedEngine hI u hx' one_pos hδ hδ2
  rw [psi1_diff_one, ofReal_one, div_one, div_one] at hest
  have hpol := norm_pole_term (zero_lt_one.trans_le hx') one_pos u
  rw [add_comm]
  refine (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (add_le_add hest ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hpol (norm_nonneg _)

end Chowla.PrimeTwist
