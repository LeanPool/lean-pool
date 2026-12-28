/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.GroundStateTaylor

/-! # Weighted bounds on the exact v40.5 force remainders -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex
noncomputable section

/-- The two structural remainder constants depend only on the profile
    envelope. They are uniform in mesh and in the lattice site. -/
theorem native_force_tails_of_weight (e V M w : ℝ) (A K P : ℂ)
    (he : |e| ≤ 1) (hM : 0 ≤ M) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (hV : |V| ≤ M * w) (hA : ‖A‖ ≤ M * w ^ 3) (hK : ‖K‖ ≤ M * w ^ 3)
    (hP : ‖P‖ ≤ M * w ^ 3) :
    ‖psiTail e V A K P‖ ≤ (M ^ 2 / 19 + (19 + M) * M / 361 + 2 * M ^ 3) * w ^ 3 ∧
    ‖chiTail e V A K P‖ ≤
      (M ^ 3 + 20 * M ^ 2 / 361 + 3 * ((38 + M) * M) ^ 5 * (19 + M) / 19 ^ 8) * w ^ 3 := by
  let W := w ^ 3
  change ‖psiTail e V A K P‖ ≤ _ * W ∧ ‖chiTail e V A K P‖ ≤ _ * W
  have hW : 0 ≤ W := pow_nonneg hw _
  have hW₁ : W ≤ 1 := pow_le_one₀ hw hw₁
  have hV' : |V| ≤ M := hV.trans (by simpa using mul_le_mul_of_nonneg_left hw₁ hM)
  have hA' : ‖A‖ ≤ M := hA.trans (by simpa using mul_le_mul_of_nonneg_left hW₁ hM)
  have heV : |e * V| ≤ M * w := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by simpa using hV)
  have hrV : |19 + e * V| ≤ 19 + M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19)]
    exact add_le_add_right (heV.trans (by simpa using mul_le_mul_of_nonneg_left hw₁ hM)) _
  have hmV : |38 * V + e * V ^ 2| ≤ (38 + M) * M * w := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul e, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 38)]
    have h₂ : |V| ^ 2 ≤ M * (M * w) := by
      rw [pow_two]
      exact mul_le_mul hV' hV (abs_nonneg _) hM
    have h₃ : |e| * |V| ^ 2 ≤ M * (M * w) :=
      (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (by simpa using h₂)
    have h₄ := mul_le_mul_of_nonneg_left hV (by norm_num : (0 : ℝ) ≤ 38)
    nlinarith only [h₃, h₄]
  have hNormSq : normSq A ≤ M ^ 2 * W := by
    rw [Complex.normSq_eq_norm_sq, pow_two]
    calc
      _ ≤ M * (M * W) := mul_le_mul hA' hA (norm_nonneg _) hM
      _ = M ^ 2 * W := by ring
  have hNormSq' : normSq A ≤ M ^ 2 := hNormSq.trans (by
    simpa using mul_le_mul_of_nonneg_left hW₁ (sq_nonneg M))
  have hVSq : |V ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hV' _
  have hP₁ : ‖(V : ℂ) * K / 19‖ ≤ (M ^ 2 / 19) * W := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul hV' hK (norm_nonneg K) hM
    calc
      _ ≤ M * (M * W) / 19 := by
        simpa using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 19)
      _ = _ := by ring
  have hP₂ : ‖((19 + e * V : ℝ) : ℂ) * P / 361‖ ≤ ((19 + M) * M / 361) * W := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul hrV hP (norm_nonneg P) (by positivity : 0 ≤ 19 + M)
    calc
      _ ≤ (19 + M) * (M * W) / 361 := by
        simpa using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 361)
      _ = _ := by ring
  have hP₃ : ‖((V ^ 2 + normSq A : ℝ) : ℂ) * A‖ ≤ 2 * M ^ 3 * W := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg V)
      (Complex.normSq_nonneg A))]
    have hVV : V ^ 2 + normSq A ≤ 2 * M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)] at hVSq
      linarith only [hVSq, hNormSq']
    calc
      _ ≤ (2 * M ^ 2) * (M * W) := mul_le_mul hVV hA (norm_nonneg A) (by positivity)
      _ = _ := by ring
  have hC₁ : ‖ - ((normSq A * V : ℝ) : ℂ)‖ ≤ M ^ 3 * W := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Complex.normSq_nonneg _)]
    calc
      _ ≤ (M ^ 2 * W) * M := mul_le_mul hNormSq hV' (abs_nonneg V) (by positivity)
      _ = _ := by ring
  have hMix : ‖19 * K + (e : ℂ) * P‖ ≤ (20 * M) * W := by
    have hk : ‖19 * K‖ ≤ 19 * (M * W) := by
      simpa using mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 19)
    have hp : ‖(e : ℂ) * P‖ ≤ M * W := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul] using
        mul_le_mul he hP (norm_nonneg P) (by norm_num : (0 : ℝ) ≤ 1)
    exact (norm_add_le _ _).trans (by nlinarith only [hk, hp])
  have hC₂ : ‖star A * (19 * K + (e : ℂ) * P) / 361‖ ≤ (20 * M ^ 2 / 361) * W := by
    rw [norm_div, norm_mul, norm_star]
    have h := mul_le_mul hA' hMix (norm_nonneg _) hM
    calc
      _ ≤ M * ((20 * M) * W) / 361 := by
        simpa using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 361)
      _ = _ := by ring
  have hC₃ :
      ‖((3 * e ^ 2 * (38 * V + e * V ^ 2) ^ 5 * (19 + e * V) / 19 ^ 8 : ℝ) : ℂ)‖ ≤
        (3 * ((38 + M) * M) ^ 5 * (19 + M) / 19 ^ 8) * W := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul,
      abs_pow, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 ^ 8)]
    have he₂ : |e| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) he
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hmV 5
    rw [mul_pow] at hpow
    have hw₅ : w ^ 5 ≤ W := by
      change w ^ 5 ≤ w ^ 3
      rw [show (5 : ℕ) = 3 + 2 by decide, pow_add]
      exact mul_le_of_le_one_right hW (pow_le_one₀ hw hw₁)
    have hpow' := hpow.trans (mul_le_mul_of_nonneg_left hw₅
      (pow_nonneg (show 0 ≤ (38 + M) * M by positivity) 5))
    have hProd := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left he₂ (by norm_num : (0 : ℝ) ≤ 3))
        hpow' (pow_nonneg (abs_nonneg _) 5) (by norm_num))
      hrV (abs_nonneg _) (by positivity)
    calc
      _ ≤ 3 * 1 * (((38 + M) * M) ^ 5 * W) * (19 + M) / 19 ^ 8 :=
        div_le_div_of_nonneg_right hProd (by norm_num)
      _ = _ := by ring
  constructor
  · unfold psiTail
    apply (norm_sub_le _ _).trans
    have h := norm_add_le ((V : ℂ) * K / 19) (((19 + e * V : ℝ) : ℂ) * P / 361)
    nlinarith only [h, hP₁, hP₂, hP₃]
  · unfold chiTail
    apply (norm_sub_le _ _).trans
    have h := norm_add_le (-((normSq A * V : ℝ) : ℂ)) (star A * (19 * K + (e : ℂ) * P) / 361)
    nlinarith only [h, hC₁, hC₂, hC₃]

end
end C19SchrodingerPoisson
