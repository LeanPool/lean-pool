/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GaussianDerivativeConvolution
public import LeanPool.C187.C187KatoLift
public import Mathlib.MeasureTheory.Group.Prod

/-! # Planar Gaussian difference -/

@[expose] public section

open MeasureTheory

namespace C187.PassB

noncomputable section

private theorem iteratedDeriv_density_neg (n : ℕ) (s z : ℝ) :
    iteratedDeriv n (Mehler.density s) (-z) =
      (-1 : ℝ)^n * iteratedDeriv n (Mehler.density s) z := by
  let f := Mehler.density s
  have he : f ∘ (fun u : ℝ => (-1 : ℝ) * u) = f := by
    funext u
    simp only [Function.comp_apply, neg_one_mul, f, Mehler.density, neg_sq]
  have h := congrFun
    (iteratedDeriv_comp_const_mul ((smooth_density s).of_le (m := n) le_top)
      (-1 : ℝ)) z
  change iteratedDeriv n (f ∘ (fun u => (-1 : ℝ) * u)) z =
    (-1 : ℝ)^n * iteratedDeriv n f ((-1 : ℝ) * z) at h
  rw [he, neg_one_mul] at h
  have hsign : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1 : ℝ)^n * (-1 : ℝ)^n) * iteratedDeriv n f (-z) := by rw [hsign, one_mul]
    _ = _ := by rw [mul_assoc, ← h]

theorem integral_shifted_density_derivatives (n m : ℕ) {s : ℝ} (hs : 0 < s)
    (a b p : ℝ) :
    (∫ z, iteratedDeriv n (Mehler.density (s/2)) (p+z-a) *
      iteratedDeriv m (Mehler.density (s/2)) (z-b)) =
      (-1 : ℝ)^n * iteratedDeriv (n+m) (Mehler.density s) (a-b-p) := by
  let D (j : ℕ) := iteratedDeriv j (Mehler.density (s/2))
  let F (z : ℝ) := D n (p+z-a) * D m (z-b)
  have h (z : ℝ) : F (z+b) = (-1 : ℝ)^n * (D n (a-b-p-z) * D m z) := by
    unfold F
    rw [show p+(z+b)-a = -(a-b-p-z) by ring, add_sub_cancel_right]
    unfold D
    rw [iteratedDeriv_density_neg, mul_assoc]
  change (∫ z, F z) = _
  rw [← integral_add_right_eq_self F b]
  simp_rw [h, integral_const_mul, D, integral_density_derivatives_convolution n m hs]

/-- At fixed time, the product of two independent planar contractions
separates into the two one-dimensional Gaussian convolutions. -/
theorem integral_planarGaussianDifference (n m : ℕ) {sx sy : ℝ} (hx : 0 < sx) (hy : 0 < sy)
    (ax bx ay₀ ay₁ by₀ by₁ : ℝ) (p : KatoPlane) :
    let J (k : ℕ) (r : ℝ) := iteratedDeriv k (Mehler.density (sx/2)) r
    let g := Mehler.density (sy/2)
    let L (c d : ℝ) := Mehler.density sy (c-d-p.2)
    (∫ z : KatoPlane,
      (J n (p.1+z.1-ax) * (g (p.2+z.2-ay₁)-g (p.2+z.2-ay₀))) *
      (J m (z.1-bx) * (g (z.2-by₁)-g (z.2-by₀)))) =
      ((-1 : ℝ)^n * iteratedDeriv (n+m) (Mehler.density sx) (ax-bx-p.1)) *
      ((L ay₁ by₁ - L ay₀ by₁) - (L ay₁ by₀ - L ay₀ by₀)) := by
  intro J g L
  let A (x : ℝ) := J n (p.1+x-ax) * J m (x-bx)
  let B (y : ℝ) := (g (p.2+y-ay₁)-g (p.2+y-ay₀)) * (g (y-by₁)-g (y-by₀))
  have hSep (z : KatoPlane) :
      (J n (p.1+z.1-ax) * (g (p.2+z.2-ay₁)-g (p.2+z.2-ay₀))) *
      (J m (z.1-bx) * (g (z.2-by₁)-g (z.2-by₀))) = A z.1 * B z.2 := by
    unfold A B
    ring
  simp_rw [hSep]
  rw [Measure.volume_eq_prod, integral_prod_mul A B]
  have hA := integral_shifted_density_derivatives n m hx ax bx p.1
  change (∫ x, A x) = _ at hA
  rw [hA]
  congr 1
  let T (c d y : ℝ) := g (p.2+y-c) * g (y-d)
  have hT (c d : ℝ) : Integrable (T c d) := by
    obtain ⟨C, hC, hbound⟩ := exists_bound_iteratedDeriv_density 0 (half_pos hy)
    have hD := integrable_iteratedDeriv_density 0 (half_pos hy)
    rw [iteratedDeriv_zero] at hD hbound
    have hShift : Integrable (fun y => g (y-d)) := by
      let F (y : ℝ) := g (y-d)
      have hb := (measurePreserving_add_right (volume : Measure ℝ)
          (-d)).integrable_comp_of_integrable hD
      simpa only [Function.comp_def, sub_eq_add_neg] using hb
    have hg : Continuous g := (smooth_density _).continuous
    apply (hShift.abs.const_mul C).mono'
      (((hg.comp ((continuous_const.add continuous_id).sub continuous_const)).mul
        (hg.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    exact ae_of_all _ fun y => by
      change ‖g (p.2+y-c) * g (y-d)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound _) (abs_nonneg _)
  have hTvalue (c d : ℝ) : (∫ y, T c d y) = L c d := by
    simpa only [T, g, L, iteratedDeriv_zero, zero_add, pow_zero, one_mul] using
      integral_shifted_density_derivatives 0 0 hy c d p.2
  have hB (y : ℝ) : B y = (T ay₁ by₁ y - T ay₀ by₁ y) - (T ay₁ by₀ y - T ay₀ by₀ y) := by
    unfold B T
    ring
  simp_rw [hB]
  have hsub := integral_sub ((hT ay₁ by₁).sub (hT ay₀ by₁)) ((hT ay₁ by₀).sub (hT ay₀ by₀))
  simp only [Pi.sub_apply] at hsub
  rw [hsub, integral_sub (hT ay₁ by₁) (hT ay₀ by₁), integral_sub (hT ay₁ by₀) (hT ay₀ by₀)]
  simp only [hTvalue]

end

end C187.PassB
