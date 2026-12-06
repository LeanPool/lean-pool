/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173MixedTaylor
public import LeanPool.C173.C173WeightedGaussian
public import LeanPool.C173.C173WeightedTaylor
public import LeanPool.C173.C173StepMoments
import Mathlib.Tactic.Ring

/-! Assemble the centered Brownian Taylor terms and the three short-time errors. -/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial Set Filter
open scoped NNReal Topology

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The first derivative of a polynomial in the increment direction. -/
noncomputable def linearTaylor (p : MvPolynomial ι ℝ) (x d : ι → ℝ) : ℝ :=
  ∑ i, eval x (pderiv i p) * d i

/-- The polynomial Langevin generator with drift vector `B`. -/
noncomputable def diffusionPolynomial (T : ℝ) (B : ι → MvPolynomial ι ℝ)
    (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  (∑ i, B i * pderiv i p) + C T * (∑ i, pderiv i (pderiv i p))

/-- The coefficient sum controlling the derivative of a polynomial in supremum norm. -/
noncomputable def linearTaylorWeight (p : MvPolynomial ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, |eval x (pderiv i p)|

/-- The weighted linear freezing error is controlled by its second moment. -/
theorem weighted_linearTaylor_le {μ : Measure Ω} {A : Ω → ℝ} {X D : Ω → ι → ℝ}
    (p : MvPolynomial ι ℝ)
    (hA : MemLp (fun w ↦ |A w| * linearTaylorWeight p (X w)) 2 μ)
    (hD : MemLp D 2 μ) :
    |∫ w, A w * linearTaylor p (X w) (D w) ∂μ| ≤
      (∫ w, (|A w| * linearTaylorWeight p (X w)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ w, ‖D w‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  let F (w : Ω) := |A w| * linearTaylorWeight p (X w)
  let G (w : Ω) := ‖D w‖
  have hG : MemLp G 2 μ := hD.norm
  have hF0 : ∀ w, 0 ≤ F w := fun w ↦ mul_nonneg (abs_nonneg (A w))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hG0 : ∀ w, 0 ≤ G w := fun w ↦ norm_nonneg _
  have hI : Integrable (fun w ↦ F w * G w) μ :=
    memLp_one_iff_integrable.mp (hA.fun_mul hG)
  have hL (w : Ω) : |linearTaylor p (X w) (D w)| ≤ linearTaylorWeight p (X w) * G w := by
    unfold linearTaylor linearTaylorWeight
    calc
      _ ≤ ∑ i, |eval (X w) (pderiv i p) * D w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [G, Real.norm_eq_abs] using norm_le_pi_norm (D w) i) (abs_nonneg _)
  have hp (w : Ω) : ‖A w * linearTaylor p (X w) (D w)‖ ≤ F w * G w := by
    rw [Real.norm_eq_abs, abs_mul, show F w * G w = |A w| * (linearTaylorWeight p (X w) * G w)
      from mul_assoc _ _ _]
    exact mul_le_mul_of_nonneg_left (hL w) (abs_nonneg _)
  calc
    _ ≤ ∫ w, ‖A w * linearTaylor p (X w) (D w)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, F w * G w ∂μ := integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hI (Eventually.of_forall hp)
    _ ≤ _ := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall hF0) (Eventually.of_forall hG0)
      (by simpa only [ENNReal.ofReal_ofNat] using hA)
      (by simpa only [ENNReal.ofReal_ofNat] using hG)

private theorem linearTaylor_add (p : MvPolynomial ι ℝ) (x d e : ι → ℝ) :
    linearTaylor p x (d + e) = linearTaylor p x d + linearTaylor p x e := by
  simp only [linearTaylor, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem linearTaylor_freeze (p : MvPolynomial ι ℝ) (x r : ι → ℝ)
    (B : ι → MvPolynomial ι ℝ) (s : ℝ) :
    linearTaylor p x r =
      s * eval x (∑ i, B i * pderiv i p) +
        linearTaylor p x (r - s • fun i ↦ eval x (B i)) := by
  simp only [linearTaylor, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The expected one-step increment equals the literal generator contribution
plus the weighted drift-freezing, mixed-quadratic, and cubic Taylor errors. -/
theorem weighted_diffusion_step {μ : Measure Ω} {T s : ℝ} {v : ℝ≥0} (hv : (v : ℝ) = 2 * T * s)
    {A : Ω → ℝ} {X D Z R : Ω → ι → ℝ} (p : MvPolynomial ι ℝ)
    (B : ι → MvPolynomial ι ℝ) (hStep : ∀ᵐ w ∂μ, D w = Z w + R w)
    (hPast : IndepFun (fun w ↦ (A w, X w)) Z μ)
    (hLaw : ∀ i, HasLaw (fun w ↦ Z w i) (gaussianReal 0 v) μ)
    (hCoordinates : iIndepFun (fun i w ↦ Z w i) μ)
    (hCoefficient : ∀ q : MvPolynomial ι ℝ, Integrable (fun w ↦ A w * eval (X w) q) μ)
    (hZ : ∀ i, Integrable (fun w ↦ Z w i) μ)
    (hZZ : ∀ i j, Integrable (fun w ↦ Z w i * Z w j) μ)
    (hLin : Integrable (fun w ↦ A w * linearTaylor p (X w) (Z w)) μ)
    (hQuad : Integrable (fun w ↦ A w * quadraticTaylor p (X w) (Z w)) μ)
    (hFreeze : Integrable (fun w ↦ A w * linearTaylor p (X w)
      (R w - s • fun i ↦ eval (X w) (B i))) μ)
    (hMixed : Integrable (fun w ↦ A w *
      (quadraticTaylor p (X w) (D w) - quadraticTaylor p (X w) (Z w))) μ)
    (hTail : Integrable (fun w ↦ A w * quadraticRemainder p (X w) (D w)) μ) :
    (∫ w, A w * (eval (X w + D w) p - eval (X w) p) ∂μ) =
      s * (∫ w, A w * eval (X w) (diffusionPolynomial T B p) ∂μ) +
        (∫ w, A w * linearTaylor p (X w) (R w - s • fun i ↦ eval (X w) (B i)) ∂μ) +
        (∫ w, A w * (quadraticTaylor p (X w) (D w) - quadraticTaylor p (X w) (Z w)) ∂μ) +
        (∫ w, A w * quadraticRemainder p (X w) (D w) ∂μ) := by
  let drift (w : Ω) := A w * eval (X w) (∑ i, B i * pderiv i p)
  let laplace (w : Ω) := A w * eval (X w) (∑ i, pderiv i (pderiv i p))
  let lin (w : Ω) := A w * linearTaylor p (X w) (Z w)
  let quad (w : Ω) := A w * quadraticTaylor p (X w) (Z w)
  let freeze (w : Ω) := A w * linearTaylor p (X w) (R w - s • fun i ↦ eval (X w) (B i))
  let mixed (w : Ω) := A w * (quadraticTaylor p (X w) (D w) - quadraticTaylor p (X w) (Z w))
  let tail (w : Ω) := A w * quadraticRemainder p (X w) (D w)
  have hDrift : Integrable drift μ := hCoefficient _
  have hLaplace : Integrable laplace μ := hCoefficient _
  obtain ⟨hLinZero, hQuadNoise⟩ := C173WeightedGaussian.weighted_polynomial_noise
    hPast hLaw hCoordinates hCoefficient hZ hZZ p
  have hLin0 : (∫ w, lin w ∂μ) = 0 := hLinZero
  have hQuad0 : (∫ w, quad w ∂μ) = (s * T) * ∫ w, laplace w ∂μ := by
    calc
      _ = (1 / 2 : ℝ) * ∫ w, A w * ∑ i, ∑ j,
          eval (X w) (pderiv i (pderiv j p)) * (Z w i * Z w j) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        apply Eventually.of_forall
        intro w
        simp only [quad, quadraticTaylor, mul_left_comm (A w), mul_assoc]
      _ = _ := by
        rw [hQuadNoise, hv]
        simp only [laplace, map_sum]
        ring
  have hGenerator : (∫ w, A w * eval (X w) (diffusionPolynomial T B p) ∂μ) =
      (∫ w, drift w ∂μ) + T * ∫ w, laplace w ∂μ := by
    rw [← integral_const_mul, ← integral_add hDrift (hLaplace.const_mul T)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    simp only [diffusionPolynomial, map_add, map_mul, eval_C, drift, laplace]
    ring
  have hExpansion : (fun w ↦ A w * (eval (X w + D w) p - eval (X w) p)) =ᵐ[μ]
      (fun w ↦ (((lin w + quad w) + s * drift w) + freeze w) + mixed w + tail w) := by
    filter_upwards [hStep] with w hw
    have hd : linearTaylor p (X w) (D w) =
        linearTaylor p (X w) (Z w) + linearTaylor p (X w) (R w) := by
      rw [hw, linearTaylor_add]
    change A w * (eval (X w + D w) p - eval (X w) p) =
      A w * linearTaylor p (X w) (Z w) + A w * quadraticTaylor p (X w) (Z w) +
        s * (A w * eval (X w) (∑ i, B i * pderiv i p)) +
        A w * linearTaylor p (X w) (R w - s • fun i ↦ eval (X w) (B i)) +
        A w * (quadraticTaylor p (X w) (D w) - quadraticTaylor p (X w) (Z w)) +
        A w * ((eval (X w + D w) p - eval (X w) p) -
          linearTaylor p (X w) (D w) - quadraticTaylor p (X w) (D w))
    rw [hd, linearTaylor_freeze p (X w) (R w) B s]
    ring
  rw [integral_congr_ae hExpansion, hGenerator]
  have hl : Integrable lin μ := hLin
  have hq : Integrable quad μ := hQuad
  have hf : Integrable freeze μ := hFreeze
  have hm : Integrable mixed μ := hMixed
  have ht : Integrable tail μ := hTail
  have h17 := (hl.add hq).add (hDrift.const_mul s)
  have hadd1 := integral_add ((h17.add hf).add hm) ht
  have hadd2 := integral_add (h17.add hf) hm
  have hadd3 := integral_add h17 hf
  have hadd4 := integral_add (hl.add hq) (hDrift.const_mul s)
  have hadd5 := integral_add hl hq
  simp only [Pi.add_apply] at hadd1 hadd2 hadd3 hadd4 hadd5
  change (∫ w, lin w + quad w + s * drift w + freeze w + mixed w + tail w ∂μ) =
    s * ((∫ w, drift w ∂μ) + T * (∫ w, laplace w ∂μ)) +
      (∫ w, freeze w ∂μ) + (∫ w, mixed w ∂μ) + (∫ w, tail w ∂μ)
  rw [hadd1, hadd2, hadd3, hadd4, hadd5, integral_const_mul, hLin0, hQuad0]
  ring

/-- Estimates of order `s√s` for the three weighted errors yield the right derivative. -/
theorem rightDerivative_of_weighted_step {f e₁ e₂ e₃ : ℝ → ℝ} {d C₁ C₂ C₃ : ℝ}
    (he : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, f s - f 0 = s * d + e₁ s + e₂ s + e₃ s)
    (h₁ : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, |e₁ s| ≤ C₁ * Real.sqrt s * ‖s‖)
    (h₂ : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, |e₂ s| ≤ C₂ * Real.sqrt s * ‖s‖)
    (h₃ : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, |e₃ s| ≤ C₃ * Real.sqrt s * ‖s‖) :
    HasDerivWithinAt f d (Ici 0) 0 := by
  apply hasRightDeriv_of_sqrt_error (C := C₁ + C₂ + C₃)
  filter_upwards [he, h₁, h₂, h₃] with s hs hs₁ hs₂ hs₃
  rw [Real.norm_eq_abs, hs]
  have heq : s * d + e₁ s + e₂ s + e₃ s - s * d = e₁ s + e₂ s + e₃ s := by ring
  rw [heq]
  calc
    _ ≤ (|e₁ s| + |e₂ s|) + |e₃ s| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add hs₁ hs₂) hs₃).trans_eq (by ring)

end C173
