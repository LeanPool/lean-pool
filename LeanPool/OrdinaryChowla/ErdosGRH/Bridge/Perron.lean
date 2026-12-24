/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.PerronKernel
public import Mathlib.Analysis.Complex.HalfPlane

/-!
# Perron's formula for `ψ₁`, on the line `re s = 2`

`ψ₁(y) = (1/2π) ∫ L(a, 2+it) y^{3+it} / ((2+it)(3+it)) dt`: sum `perron_kernel_scaled` over `n`
against `a n`, and swap sum and integral (absolutely convergent since `‖a n‖ ≤ Λ n`).
The work is done on a general line `re s = σ > 1` and specialised to `σ = 2`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosGRH

theorem summable_norm_coeff_div {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ σ) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hnorm : Summable (fun n ↦ ‖LSeries.term (fun n ↦ (Λ n : ℂ)) σ n‖) :=
    summable_norm_iff.2 hsum
  refine hnorm.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn
    simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  · simp only [ofReal_re]
    gcongr
    calc ‖a n‖ ≤ Λ n := ha n
      _ = ‖(Λ n : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem coeff_zero_eq_zero {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) : a 0 = 0 := by
  have h := ha 0
  simp only [ArithmeticFunction.map_zero] at h
  exact norm_le_zero_iff.1 h

/-- `‖L(a, σ + it)‖ ≤ ∑ ‖a n‖ / n^σ`. -/
theorem norm_LSeries_le_tsum {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries a (σ + t * I)‖ ≤ ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ σ := by
  have hsum := summable_norm_coeff_div ha hσ
  have hterm : ∀ n : ℕ, ‖LSeries.term a (σ + t * I) n‖ ≤ ‖a n‖ / (n : ℝ) ^ σ := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · positivity
    · simp
  exact tsum_of_norm_bounded hsum.hasSum hterm

/-- The abscissa of absolute convergence of `a` is at most `1`... we only need `< σ`. -/
theorem abscissa_lt {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {σ : ℝ} (hσ : 1 < σ) :
    LSeries.abscissaOfAbsConv a < σ := by
  set σ' : ℝ := (1 + σ) / 2 with hσ'
  have h1 : 1 < σ' := by rw [hσ']; linarith
  have h2 : σ' < σ := by rw [hσ']; linarith
  have hs : LSeriesSummable a σ' := by
    have hsum := summable_norm_coeff_div ha h1
    unfold LSeriesSummable
    refine Summable.of_norm_bounded hsum (fun n ↦ ?_)
    rw [LSeries.norm_term_eq]
    split_ifs
    · positivity
    · simp
  calc LSeries.abscissaOfAbsConv a ≤ ((σ' : ℂ).re : EReal) := hs.abscissaOfAbsConv_le
    _ < σ := by simpa using h2

theorem continuous_LSeries_line {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {σ : ℝ} (hσ : 1 < σ) :
    Continuous (fun t : ℝ ↦ LSeries a (σ + t * I)) := by
  have hab := abscissa_lt ha hσ
  rw [continuous_iff_continuousAt]
  intro t
  have hmem : (σ + t * I : ℂ) ∈ {s : ℂ | LSeries.abscissaOfAbsConv a < s.re} := by
    simpa using hab
  have hd := (LSeries_differentiableOn a).differentiableAt
    ((isOpen_re_gt_EReal _).mem_nhds hmem)
  have hc : ContinuousAt (fun t : ℝ ↦ (σ : ℂ) + t * I) t := by fun_prop
  exact hd.continuousAt.comp_of_eq hc rfl

theorem continuous_cpow_line {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  exact ((by fun_prop : Continuous fun t : ℝ ↦ (σ : ℂ) + t * I + 1).const_cpow
    (Or.inl hy0)).div (by fun_prop) (fun t ↦ mul_add_one_ne_zero hσ)

theorem norm_cpow_line {y σ : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖(y : ℂ) ^ ((σ : ℂ) + t * I + 1)‖ = y ^ (σ + 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

/-- The integrand of the Perron formula on `re s = σ > 1` is integrable. -/
theorem integrable_LSeries_mul {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {y σ : ℝ} (hy : 0 < y)
    (hσ : 1 < σ) :
    Integrable (fun t : ℝ ↦ LSeries a (σ + t * I) *
      ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))) := by
  have hσ0 : 0 < σ := by linarith
  set S : ℝ := ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ σ with hS
  refine ((integrable_inv_norm_mul hσ0).const_mul (S * y ^ (σ + 1))).mono' ?_ ?_
  · exact ((continuous_LSeries_line ha hσ).mul (continuous_cpow_line hy hσ0)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ↦ ?_)
    rw [norm_mul, norm_div, norm_cpow_line hy]
    have h1 := norm_LSeries_le_tsum ha hσ t
    have hpos : 0 < ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ :=
      norm_pos_iff.2 (mul_add_one_ne_zero hσ0)
    calc ‖LSeries a (σ + t * I)‖ * (y ^ (σ + 1) / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖)
        ≤ S * (y ^ (σ + 1) / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by gcongr
      _ = S * y ^ (σ + 1) * (1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by ring

/-- Perron's formula on a general line `re s = σ > 1`. -/
theorem psi1_eq_integral_of_one_lt {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {y σ : ℝ} (hy : 0 < y)
    (hσ : 1 < σ) :
    psi1 a y = (1 / (2 * Real.pi)) • ∫ t : ℝ, LSeries a (σ + t * I) *
      ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hσ0 : 0 < σ := by linarith
  have ha0 := coeff_zero_eq_zero ha
  set K : ℝ → ℂ := fun t ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
    (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) with hK
  set F : ℕ → ℝ → ℂ := fun n t ↦ a n * (n : ℂ) ^ (-((σ : ℂ) + t * I)) * K t with hF
  have hLS : ∀ t : ℝ, LSeries a (σ + t * I) * K t = ∑' n, F n t := by
    intro t
    rw [LSeries, ← tsum_mul_right]
    congr 1
    ext n
    rw [LSeries.term_def₀ ha0]
  set g : ℝ → ℝ := fun t ↦ 1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ with hg
  have hgint : Integrable g := integrable_inv_norm_mul hσ0
  have hFnorm : ∀ n t, ‖F n t‖ = ‖a n‖ / (n : ℝ) ^ σ * (y ^ (σ + 1) * g t) := by
    intro n t
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, ha0]
    · simp only [F, K, g]
      rw [norm_mul, norm_mul, norm_div, norm_cpow_line hy,
        Complex.norm_natCast_cpow_of_pos hn]
      simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
      field_simp
  have hFcont : ∀ n, Continuous (F n) := by
    intro n
    have h1 : Continuous fun t : ℝ ↦ (n : ℂ) ^ (-((σ : ℂ) + t * I)) := by
      refine (by fun_prop : Continuous fun t : ℝ ↦ -((σ : ℂ) + t * I)).const_cpow (Or.inr ?_)
      intro t h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (continuous_const.mul h1).mul (continuous_cpow_line hy hσ0)
  have hFint : ∀ n, Integrable (F n) := by
    intro n
    refine (hgint.const_mul (‖a n‖ / (n : ℝ) ^ σ * y ^ (σ + 1))).mono'
      (hFcont n).aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
    rw [hFnorm]
    ring_nf
    exact le_rfl
  have hsum : Summable fun n ↦ ∫ t, ‖F n t‖ := by
    have : (fun n ↦ ∫ t, ‖F n t‖) = fun n ↦ ‖a n‖ / (n : ℝ) ^ σ * (y ^ (σ + 1) * ∫ t, g t) := by
      ext n
      simp_rw [hFnorm n]
      rw [integral_const_mul, integral_const_mul]
    rw [this]
    exact (summable_norm_coeff_div ha hσ).mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hFint hsum
  have hterm : ∀ n, ∫ t, F n t = ((2 * Real.pi : ℝ) : ℂ) * (a n * ((max (y - n) 0 : ℝ) : ℂ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, ha0]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hG := perron_kernel_scaled hy hn' hσ0
      have h1 : ∫ t, F n t = a n * ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) *
          ((n : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) /
            (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) := by
        rw [← integral_const_mul]
        congr 1
        ext t
        simp only [F, K, ofReal_natCast]
        ring
      have h2 : ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * ((n : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) /
            (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
          ((2 * Real.pi : ℝ) : ℂ) * ((max (y - n) 0 : ℝ) : ℂ) := by
        rw [← hG, Complex.real_smul, ← mul_assoc, ← ofReal_mul]
        have hpi : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by
          field_simp
        rw [hpi, ofReal_one, one_mul]
      rw [h1, h2]
      ring
  have hfinite : ∑' n, a n * ((max (y - n) 0 : ℝ) : ℂ) = psi1 a y := by
    rw [psi1, tsum_eq_sum (s := Finset.Icc 1 ⌊y⌋₊)]
    · refine Finset.sum_congr rfl (fun n hn ↦ ?_)
      rw [Finset.mem_Icc] at hn
      have hle : (n : ℝ) ≤ y := (Nat.le_floor_iff hy.le).1 hn.2
      rw [max_eq_left (by linarith)]
      push_cast
      ring
    · intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [ha0]
      · have hlt : ⌊y⌋₊ < n := by
          by_contra hcon
          exact hn (Finset.mem_Icc.2 ⟨hpos, not_lt.1 hcon⟩)
        have hyn : y < n := (Nat.floor_lt hy.le).1 hlt
        rw [max_eq_right (by linarith)]
        simp
  calc psi1 a y = ∑' n, a n * ((max (y - n) 0 : ℝ) : ℂ) := hfinite.symm
    _ = (1 / (2 * Real.pi)) • ∑' n, ∫ t, F n t := by
        simp_rw [hterm]
        rw [tsum_mul_left, Complex.real_smul, ← mul_assoc, ← ofReal_mul]
        have hpi : 1 / (2 * Real.pi) * (2 * Real.pi) = 1 := by field_simp
        rw [hpi, ofReal_one, one_mul]
    _ = (1 / (2 * Real.pi)) • ∫ t : ℝ, LSeries a (σ + t * I) * K t := by
        rw [hswap]
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall (fun t ↦ (hLS t).symm))

theorem psi1_eq_integral {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {y : ℝ} (hy : 0 < y) :
    psi1 a y = (1 / (2 * Real.pi)) • ∫ t : ℝ, LSeries a (2 + t * I) *
      ((y : ℂ) ^ ((2 : ℂ) + t * I + 1) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) := by
  have h := psi1_eq_integral_of_one_lt ha hy (σ := 2) one_lt_two
  simpa using h

/-- The averaged sum `(ψ₁(x+h) - ψ₁(x))/h` as one integral against the difference kernel. -/
theorem psi1_diff_eq_integral {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {x h : ℝ} (hx : 0 < x)
    (hh : 0 < h) :
    (psi1 a (x + h) - psi1 a x) / h =
      (1 / (2 * Real.pi)) • ∫ t : ℝ, LSeries a (2 + t * I) * kernel x h (2 + t * I) := by
  have hxh : 0 < x + h := by linarith
  have hint : ∀ {y : ℝ}, 0 < y → Integrable (fun t : ℝ ↦ LSeries a (2 + t * I) *
      ((y : ℂ) ^ ((2 : ℂ) + t * I + 1) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
    intro y hy
    have h := integrable_LSeries_mul ha hy (σ := 2) one_lt_two
    simpa using h
  rw [psi1_eq_integral ha hxh, psi1_eq_integral ha hx, ← smul_sub,
    ← integral_sub (hint hxh) (hint hx)]
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  rw [Complex.real_smul, Complex.real_smul, mul_div_assoc, ← integral_div]
  congr 2
  ext t
  rw [kernel]
  have hs0 : (2 : ℂ) + t * I ≠ 0 := ne_zero_of_re_pos (by simp)
  have hs1 : (2 : ℂ) + t * I + 1 ≠ 0 := ne_zero_of_re_pos (by simp; norm_num)
  field_simp

end ErdosGRH
