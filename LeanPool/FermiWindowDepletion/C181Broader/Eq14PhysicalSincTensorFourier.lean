/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalPlaneApertureEnergy
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14SincFixedPaddingFourier
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ScaledPhysicalSincTail
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Eq14 Physical Sinc Tensor Fourier -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped FourierTransform InnerProductSpace Pointwise

namespace C181Broader

/-- The literal physical cycle padding cube in Euclidean coordinates. -/
@[expose] def eq14CyclePaddingCube (d : ℕ) (b : ℝ) : Set (PhysicalSpace d) :=
  (WithLp.ofLp : PhysicalSpace d → Fin d → ℝ) ⁻¹'
    univ.pi (fun _ => Icc (-b) b)

/-- Ordered coordinate product, seated on the original Euclidean Haar
chart, not a replacement product aperture. -/
@[expose] def eq14PhysicalCycleTensor {d : ℕ} (f : Fin d → ℝ → ℂ)
    (p : PhysicalSpace d) : ℂ := ∏ i, f i (p.ofLp i)

private theorem eq14_physical_cycle_tensor_inverse {d : ℕ} (f : Fin d → ℝ → ℂ)
    (x : PhysicalSpace d) :
    (𝓕⁻ (eq14PhysicalCycleTensor f) : PhysicalSpace d → ℂ) x =
      ∏ i, (𝓕⁻ (f i) : ℝ → ℂ) (x.ofLp i) := by
  let h (i : Fin d) (s : ℝ) :=
    Complex.exp (↑(2 * Real.pi * inner ℝ s (x.ofLp i)) * Complex.I) * f i s
  rw [Real.fourierInv_eq']
  calc
    _ = ∫ p : PhysicalSpace d, ∏ i, h i (p.ofLp i) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro p
      change Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I) *
        (∏ i, f i (p.ofLp i)) = ∏ i, h i (p.ofLp i)
      have hPhase : Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I) =
          ∏ i, Complex.exp (↑(2 * Real.pi * inner ℝ (p.ofLp i) (x.ofLp i)) * Complex.I) := by
        rw [PiLp.inner_apply, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      rw [hPhase, ← Finset.prod_mul_distrib]
    _ = ∫ p : Fin d → ℝ, ∏ i, h i (p i) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp' (fun p
        : Fin d → ℝ => ∏ i, h i (p i))
    _ = ∏ i, ∫ s : ℝ, h i s := integral_fintype_prod_volume_eq_prod h
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Real.fourierInv_eq']
      rfl

/-- Actual product inverse Fourier readback with the full coordinate
bandwidth and L¹ coefficient on the literal Euclidean cycle measure. -/
theorem eq14_physical_cycle_tensor_support {d : ℕ} (f : Fin d → ℝ → ℂ) (b : ℝ)
    (hf : ∀ i, Integrable (f i)) (hs : ∀ i, Function.support (f i) ⊆ Icc (-b) b) :
    Integrable (eq14PhysicalCycleTensor f) ∧
      Function.support (eq14PhysicalCycleTensor f) ⊆ eq14CyclePaddingCube d b ∧
      ∀ x : PhysicalSpace d, (𝓕⁻ (eq14PhysicalCycleTensor f) : PhysicalSpace d → ℂ) x =
        ∏ i, (𝓕⁻ (f i) : ℝ → ℂ) (x.ofLp i) := by
  have hI : Integrable (fun p : Fin d → ℝ => ∏ i, f i (p i)) volume :=
    Integrable.fintype_prod hf
  refine ⟨(PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_of_integrable hI, ?_,
    eq14_physical_cycle_tensor_inverse f⟩
  intro p hp i _
  apply hs i
  have hp' : (∏ j, f j (p.ofLp j)) ≠ 0 := hp
  exact (Finset.prod_ne_zero_iff.mp hp') i (Finset.mem_univ i)

/-- The normalized one-coordinate window retains exactly the fixed padding
bandwidth. The mass factor modifies only the Fourier coefficient, not its
support or physical point. -/
theorem eq14_normalized_sinc_one_dim_cycle_producer {b : ℝ} (hb : 0 < b) (R : ℝ) :
    ∃ f : ℝ → ℂ, Integrable f ∧ Function.support f ⊆ Icc (-b) b ∧
      ∀ x, (𝓕⁻ f : ℝ → ℂ) x =
        (eq14ScaledSincWeight (eq14SincPhysicalScale b R) ⌊R⌋₊ x : ℂ) := by
  let n : ℕ := ⌊R⌋₊
  let c := eq14SincPhysicalScale b R / ∫ y, eq14SincWindowPower n y
  obtain ⟨f, hI, hSupp, hInv⟩ := eq14_fixed_padding_sinc_even_power hb n
  let g := fun t : ℝ => (c : ℂ) * f t
  refine ⟨g, hI.const_mul _, ?_, ?_⟩
  · intro t ht
    apply hSupp
    intro h
    apply ht
    change (c : ℂ) * f t = 0
    rw [h, mul_zero]
  · intro x
    rw [Real.fourierInv_eq']
    have hInner (t : ℝ) :
        Complex.exp (↑(2 * Real.pi * inner ℝ t x) * Complex.I) • g t =
          (c : ℂ) * (Complex.exp (↑(2 * Real.pi * inner ℝ t x) * Complex.I) • f t) := by
      change _ * ((c : ℂ) * f t) = (c : ℂ) * (_ * f t)
      exact mul_left_comm _ _ _
    simp only [hInner, integral_const_mul, ← Real.fourierInv_eq']
    rw [hInv]
    change (c : ℂ) * ((Real.sinc (eq14SincPhysicalScale b R * x) : ℝ) : ℂ)^(2 * n + 2) =
      ((c * (Real.sinc (eq14SincPhysicalScale b R * x))^(2 * n + 2) : ℝ) : ℂ)
    push_cast
    rfl

end C181Broader
