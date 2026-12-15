/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
import LeanPool.FPPFluctuations.Lattice.ScTight.Representative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Penalty bounds at the rounded test endpoint and uniform Lipschitz constants
for the two modes (pl:1094–1100). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem upper_tight_sqrt_abs_le (lam s : ℝ) : |s| ≤ Real.sqrt (lam ^ 2 + s ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem upper_tight_sqrt_le {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) :
    Real.sqrt (lam ^ 2 + s ^ 2) ≤ lam + |s| := by
  rw [Real.sqrt_le_iff]
  exact ⟨add_nonneg hlam (abs_nonneg s), by nlinarith only [sq_abs s, mul_nonneg hlam (abs_nonneg
    s)]⟩

theorem upper_tight_symm_coercive {M lam : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    M * |s| ≤ scPenSym M lam s :=
  mul_le_mul_of_nonneg_left (upper_tight_sqrt_abs_le lam s) hM

theorem upper_tight_symm_test {M lam s : ℝ} (hM : 0 ≤ M) (hlam : 0 ≤ lam) :
    scPenSym M lam 0 + scPenSym M lam s ≤ 2 * M * lam + M * |s| := by
  unfold scPenSym
  have h₀ : Real.sqrt (lam ^ 2 + (0 : ℝ) ^ 2) = lam := by
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq hlam]
  rw [h₀]
  linarith only [mul_le_mul_of_nonneg_left (upper_tight_sqrt_le hlam s) hM]

private theorem upper_tight_sqrt_lip {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) :
    |Real.sqrt (lam ^ 2 + s ^ 2) - Real.sqrt (lam ^ 2 + t ^ 2)| ≤ |s - t| := by
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => Real.sqrt (lam ^ 2 + u ^ 2))
      (x / Real.sqrt (lam ^ 2 + x ^ 2)) x := by
    have hpos := add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg x)
    have h := HasDerivAt.sqrt (((hasDerivAt_id x).pow 2).const_add (lam ^ 2)) hpos.ne'
    convert h using 1
    · funext x
      simp only [Pi.pow_apply, id_eq]
    · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      field_simp [(Real.sqrt_pos.2 hpos).ne']
  simpa only [one_mul] using sc_tight_penalty_lipschitz (K := 1)
    (fun x => (hd x).differentiableAt) (fun x => by
      rw [(hd x).deriv, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (div_le_one₀ (Real.sqrt_pos.2
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg x)))).mpr
          (upper_tight_sqrt_abs_le lam x)) s t

theorem upper_tight_symm_lip {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam) (s t : ℝ) :
    |scPenSym M lam s - scPenSym M lam t| ≤ M * |s - t| := by
  unfold scPenSym
  rw [← mul_sub, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (upper_tight_sqrt_lip hlam s t) hM

theorem upper_tight_asymm_test {m δ lam p r C s : ℝ}
    (hmδ : 0 ≤ m - δ) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hr : 0 ≤ r) (hC : r * (m + |p|) ≤ C) (h₁ : r * (2 * (m - δ)) ≤ C) :
    scPenAsym m δ lam p r 1 0 + scPenAsym m δ lam p r (-1) s ≤ C * lam + C * |s| := by
  unfold scPenAsym
  simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq hlam,
    one_mul, neg_one_mul]
  have h₂ := mul_le_mul_of_nonneg_left (upper_tight_sqrt_le hlam s) hmδ
  have hp := le_abs_self (p * s)
  rw [abs_mul] at hp
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hr, mul_le_mul_of_nonneg_left hp hr,
    mul_le_mul_of_nonneg_right h₁ hlam, mul_le_mul_of_nonneg_right hC (abs_nonneg s),
    mul_nonneg (hr) (mul_nonneg hδ (abs_nonneg s))]

theorem upper_tight_asymm_lip {m δ lam p r C : ℝ}
    (hmδ : 0 ≤ m - δ) (hδ : 0 ≤ δ) (hlam : 0 < lam)
    (hr : 0 ≤ r) (hC : r * (m + |p|) ≤ C) {e : ℝ} (he : |e| = 1) (s t : ℝ) :
    |scPenAsym m δ lam p r e s - scPenAsym m δ lam p r e t| ≤ C * |s - t| := by
  unfold scPenAsym
  rw [← mul_sub, abs_mul, abs_of_nonneg hr]
  have hh : (m - δ) * Real.sqrt (lam ^ 2 + s ^ 2) - e * p * s -
      ((m - δ) * Real.sqrt (lam ^ 2 + t ^ 2) - e * p * t) =
      (m - δ) * (Real.sqrt (lam ^ 2 + s ^ 2) - Real.sqrt (lam ^ 2 + t ^ 2)) - e * p * (s - t) :=
        by ring
  rw [hh]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hr).trans ?_
  rw [abs_mul (m - δ), abs_of_nonneg hmδ, abs_mul (e * p), abs_mul e p, he, one_mul]
  have h := mul_le_mul_of_nonneg_left (upper_tight_sqrt_lip hlam s t) hmδ
  nlinarith only [mul_le_mul_of_nonneg_left h hr,
    mul_le_mul_of_nonneg_right hC (abs_nonneg (s - t)), mul_nonneg hr (mul_nonneg hδ (abs_nonneg (s
      - t)))]

end FPPCurvature
