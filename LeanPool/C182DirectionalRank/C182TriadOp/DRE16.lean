/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182TriadOp.Products
public import LeanPool.C182DirectionalRank.C182TriadOp.HilbertSchmidt
public import LeanPool.C182DirectionalRank.C182TriadOp.SpectralPair
public import LeanPool.C182DirectionalRank.U22V.SpinApertureDuality
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # DRE16 -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function
open scoped InnerProductSpace ComplexConjugate InnerProduct
namespace C182TriadOp

open U22V

/-- Literal DRE16 Fourier-spin synthesis, with the true analyzer rays,
the physical factor sqrt((R/(2π))^d), and the plus-phase Fourier sign. -/
def taggedKernel {d : ℕ} (S : Finset (Fin 3)) (R θ : ℝ) :
    Kernel (ProbePoint d S) (ApertureSite d) where
  amp := spinApertureAmplitude R θ
  continuous := by
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    have labels : Continuous (fun v : ProbePoint d S × ApertureSite d =>
        (v.1.1.val, v.2.1)) := by fun_prop
    have htag := (continuous_of_discreteTopology
      (f := fun ij : Fin 3 × Fin 3 => unitPhaseTag z ij.1 ij.2)).comp labels
    change Continuous (fun v : ProbePoint d S × ApertureSite d =>
      (Real.sqrt ((R / (2 * Real.pi)) ^ d) : ℂ) * unitPhaseTag z v.1.1.val v.2.1 *
      Complex.exp (((R * ⟪v.2.2,v.1.2⟫_ℝ : ℝ) : ℂ) * Complex.I))
    exact (continuous_const.mul htag).mul (by fun_prop)
  cap := Real.sqrt ((R / (2 * Real.pi)) ^ d)
  cap_nonneg := Real.sqrt_nonneg _
  norm_le p y := by
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    have hu : ‖unitPhaseTag z p.1.val y.1‖ ≤ 1 :=
      (PiLp.norm_apply_le _ _).trans_eq (norm_unitPhaseTag (Complex.norm_exp_ofReal_mul_I θ) _)
    unfold spinApertureAmplitude
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hu

theorem finite_spinApertureMeasure {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : volume A ≠ ⊤) : IsFiniteMeasure (spinApertureMeasure A) := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA
  exact inferInstanceAs (IsFiniteMeasure ((Measure.count : Measure (Fin 3)).prod
    (volume.restrict A)))

/-- This is X on the selected, measure-restricted continuum Hilbert spaces,
not a matrix of point samples. The pocket weights and detector integration
are those of the frozen original experiment. -/
def taggedFourierX {d : ℕ} (S : Finset (Fin 3)) (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R θ : ℝ) : H2 (probeMeasure S Ω) →L[ℂ] H2 (spinApertureMeasure A) :=
  let := finite_probeMeasure_of_bounded S Ω hΩ
  let := finite_spinApertureMeasure hA
  (taggedKernel S R θ).operator (probeMeasure S Ω) (spinApertureMeasure A)

theorem taggedFourierX_rep {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R θ : ℝ) (f : H2 (probeMeasure S Ω)) :
    ⇑(taggedFourierX S Ω A hΩ hA R θ f) =ᵐ[spinApertureMeasure A]
      fun y => ∫ p, spinApertureAmplitude R θ p y * f p ∂probeMeasure S Ω := by
  let := finite_probeMeasure_of_bounded S Ω hΩ
  let := finite_spinApertureMeasure hA
  exact (taggedKernel S R θ).operator_rep f

/-- On the original local-tag probes the actual X†X kernel has exactly
the original Gram spin entry and the reflected-band Fourier kernel.
No independent band matrix or desired Fredholm determinant is a premise. -/
theorem original_probe_gram {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R : ℝ) (hR : 0 ≤ R) (θ : ℝ)
    (f : H2 (probeMeasure S Ω)) :
    let X := taggedFourierX S Ω A hΩ hA R θ
    ⇑(X.adjoint (X f)) =ᵐ[probeMeasure S Ω] fun p =>
      ∫ q, (phaseGram (Complex.exp ((θ:ℂ)*Complex.I)) p.1.val q.1.val *
        apertureBandKernel A R p.2 q.2) * f q ∂probeMeasure S Ω := by
  let := finite_probeMeasure_of_bounded S Ω hΩ
  let := finite_spinApertureMeasure hA
  let K : Kernel (ProbePoint d S) (ApertureSite d) := taggedKernel S R θ
  have agree (p q : ProbePoint d S) :
      K.modeKernel (spinApertureMeasure A) p q =
        phaseGram (Complex.exp ((θ:ℂ)*Complex.I)) p.1.val q.1.val *
          apertureBandKernel A R p.2 q.2 := spinAmplitude_modeGram A R hR θ p q
  have h := K.mode_product (μ := probeMeasure S Ω) (ν := spinApertureMeasure A) f
  simp only [agree] at h
  simpa only [taggedFourierX,K] using h

/-- On the all-spin aperture, XX† is exactly the checked same-phase
dual observation Gram, on all selected subsets including the triple. -/
theorem original_aperture_gram {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R θ : ℝ) (g : H2 (spinApertureMeasure A)) :
    let X := taggedFourierX S Ω A hΩ hA R θ
    ⇑(X (X.adjoint g)) =ᵐ[spinApertureMeasure A] fun y =>
      ∫ z, observationGram (probeMeasure S Ω) (spinApertureAmplitude R θ) y z * g z
        ∂spinApertureMeasure A := by
  let := finite_probeMeasure_of_bounded S Ω hΩ
  let := finite_spinApertureMeasure hA
  exact (taggedKernel S R θ).observation_product g

/-- Hilbert–Schmidt squared-energy summability for the exact continuum
operator, with no finite-probe discretization. -/
theorem original_HS_summable {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R θ : ℝ) {I : Type*}
    (v : I → H2 (probeMeasure S Ω)) (hv : Orthonormal ℂ v) :
    Summable fun i => ‖taggedFourierX S Ω A hΩ hA R θ (v i)‖ ^ 2 := by
  let := finite_probeMeasure_of_bounded S Ω hΩ
  let := finite_spinApertureMeasure hA
  exact (taggedKernel S R θ).summable_HS_energy v hv

/-- The two *actual* physical operators carry the same nonzero
eigenvalue geometric multiplicities, without using the void formula. -/
def originalNonzeroEigenEquiv {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R θ : ℝ) {c : ℂ} (hc : c ≠ 0) :
    let X := taggedFourierX S Ω A hΩ hA R θ
    modeSpace X c ≃ₗ[ℂ] observationSpace X c :=
  nonzeroFiberEquiv _ hc

end C182TriadOp
