/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryDiagonalNormalization
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryKernelWronskian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds

/-! # DV airy integrated diagonal -/

@[expose] public section

namespace PathLaws
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

private theorem airy_deriv (x : ℝ) :
    HasDerivAt physicalAiryProfile (deriv physicalAiryProfile x) x := by
  have h := (hasDerivAt_airyContour_physical x).2.2
  change HasDerivAt physicalAiryProfile _ x at h
  rw [h.deriv]
  exact h

private theorem primitive_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (2 * t *
      (deriv physicalAiryProfile t ^ 2 - t * physicalAiryProfile t ^ 2) +
      physicalAiryProfile t * deriv physicalAiryProfile t) / 3)
      (physicalAirySpectralKernel 0 x x) x := by
  -- Differentiate the energy and use the Airy equation to cancel its terms.
  have hA := airy_deriv x
  have hD : HasDerivAt (deriv physicalAiryProfile) (x * physicalAiryProfile x) x :=
    (hasDerivAt_deriv_airyContour_physical x).2.2.2
  rw [(physical_airy_kernel_diagonal x).2]
  convert (((((hasDerivAt_id x).const_mul 2).mul
    ((hD.pow 2).sub ((hasDerivAt_id x).mul (hA.pow 2)))).add
    (hA.mul hD)).div_const 3) using 1
  · ext t; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]; ring

private theorem airy_decay (f : ℝ → ℝ) (C : ℝ)
    (hf : ∀ x, |f x| ≤ C * Real.exp (-x)) : Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards with x
    simpa only [Real.norm_eq_abs] using hf x
  · simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

private theorem weighted_decay :
    Tendsto (fun x => x * physicalAiryProfile x) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := physicalAiryProfile_exp_bound.2.2
  refine squeeze_zero_norm' (a := fun x : ℝ => C * x * Real.exp (-x)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left (h x) hx
  · have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C
    convert ht using 1
    · ext x; simp only [pow_one]; ring
    · simp only [mul_zero]

private theorem primitive_decay : Tendsto (fun t : ℝ => (2 * t *
    (deriv physicalAiryProfile t ^ 2 - t * physicalAiryProfile t ^ 2) +
    physicalAiryProfile t * deriv physicalAiryProfile t) / 3) atTop (𝓝 0) := by
  -- Exponential decay absorbs one factor of t in each quadratic term.
  obtain ⟨C, _, hC⟩ := physicalAiryProfile_exp_bound.2.2
  obtain ⟨D, _, hD⟩ := physicalAiryProfile_deriv_exp_bound.2.2
  have hA := airy_decay _ C hC
  have hB := airy_decay _ D hD
  have hW := weighted_decay
  have hWD : Tendsto (fun x => x * deriv physicalAiryProfile x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => D * x * Real.exp (-x)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left (hD x) hx
    · have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul D
      convert ht using 1
      · ext x; simp only [pow_one]; ring
      · simp only [mul_zero]
  have h := (((hWD.mul hB).const_mul 2).sub ((hW.pow 2).const_mul 2)).add (hA.mul hB)
  convert h.div_const 3 using 1
  · ext x; ring
  · norm_num

/-- The Airy ODE gives an exact primitive for the kernel diagonal. This is a
kernel derivation for the count moments of Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem physical_airy_integral_diagonal_eq (a : ℝ) :
    IntegrableOn (fun x => physicalAirySpectralKernel 0 x x) (Ici (-a)) ∧
    (∫ x in Ici (-a), physicalAirySpectralKernel 0 x x) =
      (2 * a * physicalAirySpectralKernel 0 (-a) (-a) -
        physicalAiryProfile (-a) * deriv physicalAiryProfile (-a)) / 3 := by
  -- The spectral integral is nonnegative, so the improper FTC also gives integrability.
  have hn (x : ℝ) : 0 ≤ physicalAirySpectralKernel 0 x x := by
    simp only [physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
      Real.exp_zero, one_mul, ← pow_two]
    exact integral_nonneg fun _ => sq_nonneg _
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a := -a)
    (fun x _ => primitive_deriv x) (fun x _ => hn x) primitive_decay
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := -a)
    (fun x _ => primitive_deriv x) hi primitive_decay
  rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hi
  rw [integral_Ici_eq_integral_Ioi]
  refine ⟨hi, ?_⟩
  rw [he, (physical_airy_kernel_diagonal (-a)).2]
  ring

private theorem negative_product_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      |physicalAiryProfile (-a) * deriv physicalAiryProfile (-a)| ≤ C := by
  -- The opposite quarter powers in the two Airy bounds cancel.
  obtain ⟨C, hC, hbound⟩ := physicalAiryProfile_negative_argument_bounds
  refine ⟨C ^ 2 + 1, by positivity, ?_⟩
  intro a ha
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hh := hbound a ha
  rw [abs_mul]
  calc
    |physicalAiryProfile (-a)| * |deriv physicalAiryProfile (-a)| ≤
        (C * a ^ (-(1 / 4) : ℝ)) * (C * a ^ (1 / 4 : ℝ)) :=
      mul_le_mul hh.1 hh.2 (abs_nonneg _) (by positivity)
    _ = C ^ 2 := by
      rw [show (C * a ^ (-(1 / 4) : ℝ)) * (C * a ^ (1 / 4 : ℝ)) =
        C ^ 2 * (a ^ (-(1 / 4) : ℝ) * a ^ (1 / 4 : ℝ)) by ring,
        ← Real.rpow_add hp]
      norm_num
    _ ≤ C ^ 2 + 1 := by linarith

private theorem count_scale (a : ℝ) (ha : 0 ≤ a) :
    (a / (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      2 * a * Real.sqrt a / (3 * Real.pi) := by
  by_cases hz : a = 0
  · subst a; simp
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  have hp : 0 < 3 * Real.pi / 2 := by positivity
  rw [Real.div_rpow ha (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le]
  norm_num
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
    Real.rpow_add_one hap.ne']
  rw [← Real.sqrt_eq_rpow]
  field_simp

/-- The integrated diagonal has bounded error at the count scale. Dauvergne–Virág
§5, Lemmas 5.1–5.2 give count-moment estimates; this kernel calculation is a
separate derivation using `physical_airy_diagonal_neg_error`. -/
theorem physical_airy_integral_diagonal_error :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ,
      IntegrableOn (fun x => physicalAirySpectralKernel 0 x x) (Ici (-a)) ∧
      |(∫ x in Ici (-a), physicalAirySpectralKernel 0 x x) -
        (max a 0 / (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)| ≤ C := by
  obtain ⟨B, hB, hdiag⟩ := physical_airy_diagonal_neg_error
  obtain ⟨D, hD, hprod⟩ := negative_product_bound
  let J := ∫ x in Ici (-1 : ℝ), physicalAirySpectralKernel 0 x x
  have hn (x : ℝ) : 0 ≤ physicalAirySpectralKernel 0 x x := by
    simp only [physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
      Real.exp_zero, one_mul, ← pow_two]
    exact integral_nonneg fun _ => sq_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun x => hn x
  refine ⟨2 * B + D + J + 2, by positivity, fun a => ⟨(physical_airy_integral_diagonal_eq a).1, ?_⟩⟩
  by_cases ha : 1 ≤ a
  · -- Multiplication by a cancels the inverse-a diagonal error.
    have hap : 0 < a := zero_lt_one.trans_le ha
    have hd := hdiag a ha
    have hb := hprod a ha
    have hmul : |a * (physicalAirySpectralKernel 0 (-a) (-a) - Real.sqrt a / Real.pi)| ≤ B := by
      rw [abs_mul, abs_of_pos hap]
      calc
        a * |physicalAirySpectralKernel 0 (-a) (-a) - Real.sqrt a / Real.pi| ≤ a * (B / a) :=
          mul_le_mul_of_nonneg_left hd hap.le
        _ = B := by field_simp
    rw [(physical_airy_integral_diagonal_eq a).2, max_eq_left hap.le, count_scale a hap.le]
    have he : (2 * a * physicalAirySpectralKernel 0 (-a) (-a) -
        physicalAiryProfile (-a) * deriv physicalAiryProfile (-a)) / 3 -
        2 * a * Real.sqrt a / (3 * Real.pi) =
        (2 * (a * (physicalAirySpectralKernel 0 (-a) (-a) - Real.sqrt a / Real.pi)) -
          physicalAiryProfile (-a) * deriv physicalAiryProfile (-a)) / 3 := by ring
    rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hh := abs_sub (2 * (a * (physicalAirySpectralKernel 0 (-a) (-a) - Real.sqrt a / Real.pi)))
      (physicalAiryProfile (-a) * deriv physicalAiryProfile (-a))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    have hx : 0 ≤ |a * (physicalAirySpectralKernel 0 (-a) (-a) - Real.sqrt a / Real.pi)|
      := abs_nonneg _
    have hy : 0 ≤ |physicalAiryProfile (-a) * deriv physicalAiryProfile (-a)| := abs_nonneg _
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    nlinarith
  · -- For all remaining a, positivity bounds the trace by its value at 1.
    have ha1 : a ≤ 1 := le_of_not_ge ha
    have hsubset : Ici (-a) ⊆ Ici (-1 : ℝ) := Ici_subset_Ici.mpr (by linarith)
    have hj := setIntegral_mono_set (physical_airy_integral_diagonal_eq 1).1
      (ae_of_all _ hn) hsubset.eventuallySubset
    have hi : 0 ≤ ∫ x in Ici (-a), physicalAirySpectralKernel 0 x x :=
      integral_nonneg fun x => hn x
    have hs : 0 ≤ max a 0 := le_max_right _ _
    have hs1 : max a 0 ≤ 1 := max_le ha1 (by norm_num)
    rw [count_scale (max a 0) hs]
    have hsqrt : Real.sqrt (max a 0) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hs1
    have hscale : 0 ≤ 2 * max a 0 * Real.sqrt (max a 0) / (3 * Real.pi) := by positivity
    have hscale1 : 2 * max a 0 * Real.sqrt (max a 0) / (3 * Real.pi) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 3 * Real.pi)).2
      nlinarith [Real.pi_gt_three, Real.sqrt_nonneg (max a 0), mul_nonneg hs (Real.sqrt_nonneg (max
        a 0)), mul_nonneg hs (sub_nonneg.mpr hsqrt)]
    apply abs_le.mpr
    constructor <;> dsimp [J] at * <;> linarith


end
end PathLaws
