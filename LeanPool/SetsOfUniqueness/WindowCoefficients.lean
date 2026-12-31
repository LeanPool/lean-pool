/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.WindowParts

/-!
# The function `Φ`, and its action by cells (PROOF.md, 5.7, 5.8)

For a window function `f` the product `Φ = f Θ_I` is in the Wiener algebra, and its coefficients are
integrals over the line (`exists_Phi`). So every coefficient of `Φ • S` is a sum over the cells of
such integrals (`by_cells`). They are estimated in `Uniq/WindowParts.lean`.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- (5.7) `Φ = f Θ_I`, for a window function `f`, as an element of the Wiener algebra, with its
coefficients `Φ̂(n) = (2π)⁻¹ ∫ f(x) Θ_I(x) exp (-i n x) dx`. -/
theorem exists_Phi : ∀ (Θ : Wiener) (y₀ d : ℝ) (f : ℝ → ℂ) (Bf : ℝ), 0 < d → d ≤ 2 →
    IsWindow f (y₀ - d / 2) (3 * d / 2) Bf → ∃ Φ : Wiener,
      (∀ x ∈ Ico (y₀ - d / 2) (y₀ - d / 2 + 2 * Real.pi), ev Φ (x : 𝕋) = f x * ThI Θ y₀ d x) ∧
      ∀ n : ℤ, coeff Φ n = ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ x : ℝ, f x * ThI Θ y₀ d x * Complex.exp (-(n * x * Complex.I)) := by
  intro Θ y₀ d f Bf hd hd2 hf
  obtain ⟨C, hC, hE⟩ := exists_wiener_of_isWindow
  have hBf := hf.height_nonneg
  have hpi := Real.pi_gt_three
  choose g ng eg _hg using fun l : ℤ => hE f (y₀ - d / 2) (3 * d / 2) Bf (2 * Real.pi * l / d)
    (by positivity) (by linarith) hf
  let u : ℤ → ℂ := fun l => Complex.exp ((-(2 * Real.pi * l / d * y₀) : ℝ) * Complex.I)
  have hu : ∀ l, ‖u l‖ = 1 := fun l => Complex.norm_exp_ofReal_mul_I _
  obtain ⟨Φ, -, eΦ, -⟩ := exists_wiener_sum (fun l : ℤ => (coeff Θ l * u l) • g l)
    (fun l => ‖coeff Θ l‖ * (C * Bf)) ((summable_norm_coeff Θ).mul_right _) fun l => by
      rw [wnorm_smul, norm_mul, hu, mul_one]
      exact mul_le_mul_of_nonneg_left (ng l) (norm_nonneg _)
  have val : ∀ x ∈ Ico (y₀ - d / 2) (y₀ - d / 2 + 2 * Real.pi),
      ev Φ (x : 𝕋) = f x * ThI Θ y₀ d x := by
    intro x hx
    have h1 := eΦ (x : 𝕋)
    have h2 := (hasSum_ev Θ ((2 * Real.pi * (x - y₀) / d : ℝ) : 𝕋)).mul_left (f x)
    refine h1.unique ?_
    have e0 : f x * ThI Θ y₀ d x = f x * ev Θ ((2 * Real.pi * (x - y₀) / d : ℝ) : 𝕋) := rfl
    rw [e0]
    convert h2 using 1
    funext l
    simp only [u]
    rw [ev_smul, eg l x hx, fourier_coe_two_pi]
    have : Complex.exp ((-(2 * Real.pi * l / d * y₀) : ℝ) * Complex.I) *
        Complex.exp (((2 * Real.pi * l / d : ℝ) : ℂ) * x * Complex.I) =
        Complex.exp ((l : ℂ) * ((2 * Real.pi * (x - y₀) / d : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (coeff Θ l * f x) * this
  refine ⟨Φ, val, fun n => ?_⟩
  have e1 : coeff Φ n = AddCircle.fourierCoeff (fun x : 𝕋 => ev Φ x) n := rfl
  rw [e1, AddCircle.fourierCoeff_eq_intervalIntegral _ n (y₀ - d / 2), one_div, Complex.real_smul]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (y₀ - d / 2) (y₀ - d / 2 + 2 * Real.pi)),
    intervalIntegral.integral_of_le (by linarith)]
  · rw [← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [smul_eq_mul]
    rw [val x hx, fourier_coe_two_pi]
    push_cast
    rw [show -(n : ℂ) * x * Complex.I = -(n * x * Complex.I) by ring]; ring
  · intro x hx
    have h0 : f x = 0 := by
      by_cases h : x = y₀ - d / 2
      · rw [h]; exact eq_zero_left hf.contDiff.continuous hf.eq_zero
      · refine hf.eq_zero x fun hx' => hx ⟨lt_of_le_of_ne hx'.1 (Ne.symm h), by linarith [hx'.2]⟩
    rw [h0]; ring

/-- (5.8) The coefficient `(Φ • S)(n)` summed over the cells: if
`Φ̂(n) = (2π)⁻¹ ∫ A₀(x) exp (-i n x) dx` for all `n`, it is the sum over `j` of the same integrals
with the additional factor `W_j(x)`, the part of the series `S` in the cell `j`. -/
theorem by_cells (Φ : Wiener) (S : PF) (A₀ : ℝ → ℂ) (a' ℓ' : ℝ) (hc : Continuous A₀)
    (h0 : ∀ x ∉ Icc a' (a' + ℓ'), A₀ x = 0)
    (hΦ : ∀ n : ℤ, coeff Φ n = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ x : ℝ, A₀ x * Complex.exp (-(n * x * Complex.I)))
    (d : ℝ) (p q : ℤ → ℤ) (h1 : ∀ j n, cell d n = j ↔ p j ≤ n ∧ n ≤ q j) (n : ℤ) :
    HasSum (fun j : ℤ => (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ x : ℝ, A₀ x * Complex.exp (-(n * x * Complex.I)) *
      ∑ k ∈ Finset.Icc (p j) (q j), S k * AddCircle.fourier k (x : 𝕋)) ((Φ • S : PF) n) := by
  have h2 := hasSum_smul_apply Φ S n
  have h3 : HasSum (fun k : ℤ => coeff Φ (n - k) * S k) ((Φ • S : PF) n) := by
    have := (Equiv.subLeft n).hasSum_iff.mpr h2
    convert this using 1
    funext k; simp [Function.comp]
  have h4 := h3.tsum_fiberwise (cell d)
  convert h4 using 1
  funext j
  have e1 : cell d ⁻¹' {j} = ((Finset.Icc (p j) (q j) : Finset ℤ) : Set ℤ) := by
    ext k; simp [h1]
  rw [e1, Finset.tsum_subtype' (Finset.Icc (p j) (q j)) (fun k => coeff Φ (n - k) * S k)]
  have e2 : ∀ x : ℝ, A₀ x * Complex.exp (-(n * x * Complex.I)) *
      ∑ k ∈ Finset.Icc (p j) (q j), S k * AddCircle.fourier k (x : 𝕋) =
      ∑ k ∈ Finset.Icc (p j) (q j),
        (A₀ x * Complex.exp (-(((n - k : ℤ) : ℂ) * x * Complex.I))) * S k := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fourier_coe_two_pi]
    have : Complex.exp (-(((n - k : ℤ) : ℂ) * x * Complex.I)) =
        Complex.exp (-(n * x * Complex.I)) * Complex.exp (k * x * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  simp only [e2]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, hΦ]; ring
  · intro k _
    refine Integrable.mul_const ?_ _
    exact integrable_of_support (a := a') (ℓ := ℓ') (by fun_prop)
      fun x hx => by rw [h0 x hx, zero_mul]

end Uniq
