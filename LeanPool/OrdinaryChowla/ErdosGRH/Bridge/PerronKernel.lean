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

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Defs
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Algebra.Order.Star.Real

/-!
# The Perron kernel for the once-integrated sum, by Mellin inversion

`∫₀^∞ (1 - u)₊ u^{s-1} du = 1/s - 1/(s+1) = 1/(s(s+1))` for `re s > 0`, and Mathlib's Mellin
inversion gives `(1 - u)₊ = (1/2π) ∫ u^{-(σ+it)} / ((σ+it)(σ+it+1)) dt` for `u > 0`, `σ > 0`.
Absolutely convergent: no truncation, no oscillatory error.
-/

@[expose] public noncomputable section

open Complex MeasureTheory

namespace ErdosGRH

/-- `(1 - u)₊`, complex-valued. -/
def oneSubPos (u : ℝ) : ℂ := ((max (1 - u) 0 : ℝ) : ℂ)

/-- `‖s (s + 1)‖ ≥ ‖s‖² = σ² + t²` on `re s = σ > 0`. -/
theorem sq_add_sq_le_norm_mul {σ t : ℝ} (hσ : 0 < σ) :
    σ ^ 2 + t ^ 2 ≤ ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ := by
  rw [norm_mul]
  have h1 : ‖(σ : ℂ) + t * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h2 : ‖(σ : ℂ) + t * I‖ ≤ ‖(σ : ℂ) + t * I + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  calc σ ^ 2 + t ^ 2 = ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I‖ := by rw [← sq, h1]
    _ ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ := by gcongr

theorem mul_add_one_ne_zero {σ t : ℝ} (hσ : 0 < σ) :
    ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1) ≠ 0 := by
  apply mul_ne_zero
  · exact ne_zero_of_re_pos (by simpa using hσ)
  · exact ne_zero_of_re_pos (by simp; linarith)

/-- On `Ioi 0`, `oneSubPos` is `1_{(0,1]} - 1_{(0,1]} · u`. -/
theorem hasMellin_oneSubPos {s : ℂ} (hs : 0 < s.re) :
    HasMellin oneSubPos s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h3 := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h3
  have heq : ∀ t ∈ Set.Ioi (0 : ℝ),
      Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℂ)) t -
        Set.indicator (Set.Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ)) t = oneSubPos t := by
    intro t ht
    simp only [oneSubPos]
    by_cases h : t ≤ 1
    · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, h⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Complex.cpow_one,
        max_eq_left (by linarith)]
      push_cast
      ring
    · have hmem : t ∉ Set.Ioc (0 : ℝ) 1 := fun hm ↦ h hm.2
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem,
        max_eq_right (by linarith)]
      simp
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent
    refine h3.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only
    rw [heq t ht]
  · rw [← hval, ← h3.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    simp only
    rw [heq t ht]

/-- `t ↦ 1/‖(σ+it)(σ+it+1)‖` is integrable for `σ > 0` (used by every Fubini step). -/
theorem integrable_inv_norm_mul {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ ↦ 1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by
  set m : ℝ := min (σ ^ 2) 1 with hm
  have hm0 : 0 < m := lt_min (by positivity) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmσ : m ≤ σ ^ 2 := min_le_left _ _
  have hcont : Continuous (fun t : ℝ ↦ ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by
    fun_prop
  have hpos : ∀ t : ℝ, 0 < ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ := fun t ↦
    norm_pos_iff.2 (mul_add_one_ne_zero hσ)
  refine (integrable_inv_one_add_sq.const_mul (1 / m)).mono' ?_ ?_
  · exact (continuous_const.div hcont (fun t ↦ (hpos t).ne')).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by have := hpos t; positivity)]
    have h1 := sq_add_sq_le_norm_mul (t := t) hσ
    have h2 : m * (1 + t ^ 2) ≤ σ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
    calc 1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ ≤ 1 / (m * (1 + t ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) (h2.trans h1)
      _ = 1 / m * (1 + t ^ 2)⁻¹ := by field_simp

/-- Perron kernel by Mellin inversion. -/
theorem perron_kernel {u σ : ℝ} (hu : 0 < u) (hσ : 0 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (u : ℂ) ^ (-((σ : ℂ) + t * I)) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) = oneSubPos u := by
  have hre : ∀ t : ℝ, 0 < ((σ : ℂ) + t * I).re := fun t ↦ by simpa using hσ
  have hM : ∀ t : ℝ, mellin oneSubPos ((σ : ℂ) + t * I) =
      1 / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) :=
    fun t ↦ (hasMellin_oneSubPos (hre t)).2
  have hconv : MellinConvergent oneSubPos (σ : ℂ) :=
    (hasMellin_oneSubPos (by simpa using hσ)).1
  have hvert : Complex.VerticalIntegrable (mellin oneSubPos) σ := by
    unfold Complex.VerticalIntegrable
    have hfun : (fun y : ℝ ↦ mellin oneSubPos ((σ : ℂ) + y * I)) =
        fun y : ℝ ↦ 1 / (((σ : ℂ) + (y : ℂ) * I) * ((σ : ℂ) + (y : ℂ) * I + 1)) := funext hM
    rw [hfun]
    refine (integrable_inv_norm_mul hσ).mono' ?_ ?_
    · exact (continuous_const.div (by fun_prop)
        (fun y ↦ mul_add_one_ne_zero hσ)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun y ↦ ?_)
      rw [norm_div, norm_one]
  have hcont : ContinuousAt oneSubPos u :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).max continuous_const)).continuousAt
  have hinv := mellinInv_mellin_eq σ oneSubPos hu hconv hvert hcont
  rw [← hinv, mellinInv]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t ↦ ?_))
  simp only [smul_eq_mul]
  rw [hM t, mul_one_div]

/-- `(y - v)₊ = (1/2π) ∫ y^{s+1} v^{-s} / (s(s+1)) dt`, `s = σ + it`: `perron_kernel` at `u = v/y`.
-/
theorem perron_kernel_scaled {y v σ : ℝ} (hy : 0 < y) (hv : 0 < v) (hσ : 0 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (v : ℂ) ^
      (-((σ : ℂ) + t * I)) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) = ((max (y - v) 0 : ℝ) : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hpt : ∀ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (v : ℂ) ^ (-((σ : ℂ) + t * I)) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      (y : ℂ) * (((v / y : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
    intro t
    have hv' : (v : ℂ) = ((v / y : ℝ) : ℂ) * (y : ℂ) := by
      push_cast
      field_simp
    rw [hv', Complex.ofReal_mul_cpow (div_nonneg hv.le hy.le) (y : ℂ) (-((σ : ℂ) + t * I))]
    have hAC : (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (y : ℂ) ^ (-((σ : ℂ) + t * I)) = y := by
      rw [← Complex.cpow_add _ _ hy0]
      have : (σ : ℂ) + t * I + 1 + -((σ : ℂ) + t * I) = 1 := by ring
      rw [this, Complex.cpow_one]
    calc (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (((v / y : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) *
          (y : ℂ) ^ (-((σ : ℂ) + t * I))) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))
        = ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (y : ℂ) ^ (-((σ : ℂ) + t * I))) *
            ((v / y : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) /
              (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) := by ring
      _ = _ := by rw [hAC]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    ← mul_smul_comm, perron_kernel (div_pos hv hy) hσ, oneSubPos, ← ofReal_mul]
  congr 1
  rw [mul_max_of_nonneg _ _ hy.le, mul_zero]
  congr 1
  field_simp

end ErdosGRH
