/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EhrhardGaussian.Provider.EhrhardTypeCharacterization
public import LeanPool.EhrhardGaussian.Results.EhrhardInequality
public import LeanPool.EhrhardGaussian.Results.GaussianConvexity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ehrhard_inequality :
    ∀ {n : ℕ} (γ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
      [ProbabilityTheory.IsGaussian γ] (A B : Set (EuclideanSpace ℝ (Fin n))),
      Convex ℝ A →
        Convex ℝ B →
          ∀ (t : ℝ),
            0 ≤ t →
              t ≤ 1 →
                ∀ (a b : ℝ),
                  (↑(ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) : ℝ → ℝ) a ≤
                      ENNReal.toReal ((γ : Set (EuclideanSpace ℝ (Fin n)) → ENNReal) A) →
                    (↑(ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) : ℝ → ℝ) b ≤
                        ENNReal.toReal ((γ : Set (EuclideanSpace ℝ (Fin n)) → ENNReal) B) →
                      (↑(ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) : ℝ → ℝ)
                          ((1 - t) * a + t * b) ≤
                        ENNReal.toReal
                          ((γ : Set (EuclideanSpace ℝ (Fin n)) → ENNReal)
                            (HAdd.hAdd (self := @instHAdd _ Set.add)
                              (HSMul.hSMul (self := @instHSMul _ _ Set.smulSet) (1 - t) A)
                              (HSMul.hSMul (self := @instHSMul _ _ Set.smulSet) t B))) :=
  _root_.EhrhardGaussian.ehrhard_inequality

public theorem problem_gaussian_convexity :
    ∀ {n : ℕ} (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
      [ProbabilityTheory.IsGaussian μ] (F : EuclideanSpace ℝ (Fin n) → ℝ),
      ConvexOn ℝ Set.univ F →
        (∀ (q : ℝ), 0 < q → MeasureTheory.Integrable (ε := ℝ) (fun x ↦ Real.exp (q * F x)) μ) →
          ConvexOn ℝ Set.univ (EhrhardGaussian.logMGFRatio μ F) :=
  _root_.EhrhardGaussian.gaussian_convexity

public theorem problem_ehrhardType_representation :
    ∀ (ν : MeasureTheory.Measure ℝ),
      EhrhardGaussian.IsEhrhardType ν ↔
        ∃ h,
          Monotone h ∧
            ConvexOn ℝ Set.univ h ∧
              ν = MeasureTheory.Measure.map h (ProbabilityTheory.gaussianReal 0 1) :=
  _root_.EhrhardGaussian.Provider.ehrhardType_representation

public theorem problem_ehrhardType_weakClosure :
    ∀ (ν : ℕ → MeasureTheory.ProbabilityMeasure ℝ) (ν' : MeasureTheory.ProbabilityMeasure ℝ),
      Filter.Tendsto ν Filter.atTop (nhds ν') →
        (∀ (k : ℕ), EhrhardGaussian.IsEhrhardType (↑(ν k) : MeasureTheory.Measure ℝ)) →
          EhrhardGaussian.IsEhrhardType (↑ν' : MeasureTheory.Measure ℝ) :=
  _root_.EhrhardGaussian.Provider.ehrhardType_weakClosure

public theorem problem_ehrhardType_momentBounds :
    ∀ (ν : MeasureTheory.Measure ℝ),
      EhrhardGaussian.IsEhrhardType ν →
        MeasureTheory.Integrable (ε := ℝ) (fun x ↦ Real.exp x) ν →
          ∫ (x : ℝ), Real.exp x ∂ν = 1 →
            MeasureTheory.Integrable (ε := ℝ) (fun x ↦ x ^ 2) ν ∧
              ProbabilityTheory.variance id ν ≤ -2 * ∫ (x : ℝ), x ∂ν ∧
                (∀ (p : ℝ),
                    0 ≤ p →
                      Real.log (∫ (x : ℝ), Real.exp (-p * x) ∂ν) ≤
                        -p * ∫ (x : ℝ), x ∂ν + p ^ 2 / 2 * ProbabilityTheory.variance id ν) ∧
                  (MeasureTheory.Integrable (ε := ℝ) (fun x ↦ Real.exp (2 * x)) ν →
                    -∫ (x : ℝ), x ∂ν ≤ Real.log (∫ (x : ℝ), Real.exp (2 * x) ∂ν) / 2 ∧
                      ∀ (p : ℝ),
                        0 ≤ p →
                          ∫ (x : ℝ), Real.exp (-p * x) ∂ν ≤
                            HPow.hPow (α := ℝ) (∫ (x : ℝ), Real.exp (2 * x) ∂ν) (p * (p + 1)
                              / 2)) :=
  _root_.EhrhardGaussian.Provider.ehrhardType_momentBounds
