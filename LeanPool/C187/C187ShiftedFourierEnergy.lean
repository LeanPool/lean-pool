/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WeakFourier

/-! Plancherel for the physical kinetic energy on the real weak-derivative domain. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace C187

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι
local notation "L²ℂ" => Lp (α := X) ℂ 2

theorem norm_complexifyL2 {f : X → ℝ} (hf : MemLp f 2 volume) :
    ‖complexifyL2 hf‖ = ‖hf.toLp f‖ := by
  unfold complexifyL2
  rw [Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (hf.ofReal (K := ℂ)).aestronglyMeasurable hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ Complex.norm_real (f x))

private theorem integral_norm_sq_eq_lp_norm_sq (u : L²ℂ) :
    (∫ ξ, ‖u ξ‖ ^ 2) = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  simp_rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Plancherel identifies the shifted Fourier energy with the mass and one half of the
squared L² norm of the actual coordinate weak derivatives. The square-root symbol applied
to the Fourier transform is an L² function. -/
theorem HasWeakPartials.shifted_fourier_energy {f : X → ℝ} {D : ι → X → ℝ}
    (hD : HasWeakPartials f D) (hf : MemLp f 2 volume) (hDL2 : ∀ i, MemLp (D i) 2 volume)
    {rate : ℝ} (hrate : 0 ≤ rate) :
    MemLp (fun ξ ↦ (Real.sqrt (rate + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℂ) *
      (𝓕 (complexifyL2 hf)) ξ) 2 volume ∧
    (∫⁻ ξ, ENNReal.ofReal (rate + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
      ‖(𝓕 (complexifyL2 hf)) ξ‖ₑ ^ 2) =
      ENNReal.ofReal (rate * ‖hf.toLp f‖ ^ 2 + (1 / 2) * ∑ i, ‖(hDL2 i).toLp (D i)‖ ^ 2) := by
  let u : L²ℂ := 𝓕 (complexifyL2 hf)
  let v (i : ι) : L²ℂ := 𝓕 (complexifyL2 (hDL2 i))
  let k (ξ : X) : ℝ := rate + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  have hk (ξ : X) : 0 ≤ k ξ := by dsimp [k]; positivity
  let g (ξ : X) : ℂ := (Real.sqrt (k ξ) : ℂ) * u ξ
  change MemLp g 2 volume ∧ (∫⁻ ξ, ENNReal.ofReal (k ξ) * ‖u ξ‖ₑ ^ 2) = _
  have hPoint (ξ : X) : ‖g ξ‖ ^ 2 = k ξ * ‖u ξ‖ ^ 2 := by
    dsimp only [g]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hk ξ)]
  have hDpoint : ∀ᵐ ξ ∂volume, ∀ i, v i ξ = (2 * Real.pi * Complex.I) *
      (inner ℝ ξ (EuclideanSpace.basisFun ι ℝ i) : ℂ) * u ξ :=
    Filter.eventually_all.mpr (fun i ↦ hD.fourier_complexifyL2 hf hDL2 i)
  have hDecomp : (fun ξ ↦ ‖g ξ‖ ^ 2) =ᵐ[volume]
      (fun ξ ↦ rate * ‖u ξ‖ ^ 2 + (1 / 2) * ∑ i, ‖v i ξ‖ ^ 2) := by
    filter_upwards [hDpoint] with ξ hξ
    have hNorm : (∑ i, ‖v i ξ‖ ^ 2) = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖u ξ‖ ^ 2 := calc
      _ = ∑ i, 4 * Real.pi ^ 2 * (inner ℝ ξ (EuclideanSpace.basisFun ι ℝ i)) ^ 2 *
            ‖u ξ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hξ i]
        simp only [norm_mul, mul_pow, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        norm_num
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, (EuclideanSpace.basisFun ι ℝ).sum_sq_inner_left]
    rw [hPoint, hNorm]
    unfold k
    ring
  have hUInt : Integrable (fun ξ ↦ ‖u ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hVInt (i : ι) : Integrable (fun ξ ↦ ‖v i ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v i))).mp (Lp.memLp (v i))
  have hSumInt : Integrable (fun ξ ↦ ∑ i, ‖v i ξ‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hVInt i)
  have hgInt : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) volume :=
    ((hUInt.const_mul rate).add (hSumInt.const_mul (1 / 2))).congr hDecomp.symm
  have hgMeas : AEStronglyMeasurable g volume := by
    have hgc : Continuous (fun ξ ↦ ((Real.sqrt (k ξ) : ℝ) : ℂ)) := by
      unfold k
      fun_prop
    exact hgc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  refine ⟨(memLp_two_iff_integrable_sq_norm hgMeas).mpr hgInt, ?_⟩
  calc
    _ = ∫⁻ ξ, ENNReal.ofReal (‖g ξ‖ ^ 2) := by
      apply lintegral_congr
      intro ξ
      rw [hPoint, ENNReal.ofReal_mul (hk ξ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∫ ξ, ‖g ξ‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hgInt (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    _ = ENNReal.ofReal (rate * ‖hf.toLp f‖ ^ 2 +
          (1 / 2) * ∑ i, ‖(hDL2 i).toLp (D i)‖ ^ 2) := by
      rw [integral_congr_ae hDecomp, integral_add (hUInt.const_mul rate)
        (hSumInt.const_mul (1 / 2)), integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ (fun i _ ↦ hVInt i)]
      simp only [integral_norm_sq_eq_lp_norm_sq, u, v, Lp.norm_fourier_eq, norm_complexifyL2]

end C187

end
