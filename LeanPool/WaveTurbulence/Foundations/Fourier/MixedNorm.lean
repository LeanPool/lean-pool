/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.CompletePartialOrder
public import LeanPool.WaveTurbulence.Foundations.Fourier.TimeFourier
public import LeanPool.WaveTurbulence.Frozen.Defs.Mom

/-!
# Weighted Fourier norms with momentum derivatives

These norms formalize Deng and Hani's equations (3.11), (3.13), and (3.14)
in [§3.3.1](https://arxiv.org/html/2311.10082v2#S3.SS3.SSS1).
The supremum over derivative words of length at most `Λ₁` implements the
maximum over coordinate multiindices. On `C^{Λ₁}` inputs the order of
coordinate differentiation does not matter. Momentum suprema are pointwise.
All norms are extended nonnegative reals.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace WaveTurbulence.Fourier

/-- The Euclidean Japanese bracket in momentum space. -/
@[expose] noncomputable def momentumBracket {d : ℕ} (k : Mom d) : ℝ :=
  Real.sqrt (1 + ‖k‖ ^ 2)

/-- A coordinate word applied to the iterated Fréchet derivative. -/
@[expose] noncomputable def momentumDerivative {d n : ℕ}
    (ρ : Fin n → Fin d) (f : Mom d → ℂ) (k : Mom d) : ℂ :=
  iteratedFDeriv ℝ n f k (fun i => EuclideanSpace.single (ρ i) 1)

/-- The empty derivative word evaluates the function itself. -/
@[simp] theorem momentumDerivative_zero {d : ℕ} (ρ : Fin 0 → Fin d) (f : Mom d → ℂ) :
    momentumDerivative ρ f = f := by
  funext k
  simp [momentumDerivative]

/-- The weighted pointwise supremum of a momentum function. -/
@[expose] noncomputable def momentumSupNorm {d : ℕ} (Λ : ℕ)
    (f : Mom d → ℂ) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal (momentumBracket k ^ Λ) * ‖f k‖ₑ

/-- The weighted spatial norm of equation (3.13). At order zero it is a
pointwise weighted supremum. At positive order `Λ₁`, the norm is infinite
unless the input is of class `C^{Λ₁}`. -/
@[expose] noncomputable def spatialNorm {d : ℕ} (Λ₁ Λ₂ : ℕ)
    (f : Mom d → ℂ) : ℝ≥0∞ := by
  classical
  exact if Λ₁ = 0 ∨ ContDiff ℝ Λ₁ f then
    ⨆ (n : ℕ) (_ : n ≤ Λ₁) (ρ : Fin n → Fin d),
      momentumSupNorm Λ₂ (momentumDerivative ρ f)
  else ⊤

/-- The time Fourier transform with momentum held fixed. -/
@[expose] noncomputable def mixedTimeFourier {r d : ℕ}
    (F : (Fin r → ℝ) → Mom d → ℂ) (ξ : Fin r → ℝ) (k : Mom d) : ℂ :=
  timeFourier (fun t => F t k) ξ

/-- The admissibility conditions for the mixed norm in equation (3.11).
Time slices are integrable at every momentum. At positive order `Λ₁`, the
time Fourier transform must be of class `C^{Λ₁}` in momentum at almost every
frequency. At order zero, time-slice integrability is the only condition. -/
@[expose] def MixedFourierAdmissible {r d : ℕ} (Λ₁ : ℕ)
    (F : (Fin r → ℝ) → Mom d → ℂ) : Prop :=
  (∀ k, Integrable (fun t => F t k)) ∧
    (Λ₁ = 0 ∨ ∀ᵐ ξ, ContDiff ℝ Λ₁ (mixedTimeFourier F ξ))

/-- TARGET `(normX)`, L581: the momentum supremum is inside the frequency
integral, and the derivative supremum is outside it. -/
@[expose] noncomputable def mixedFourierNorm {r d : ℕ} (θ : ℝ) (Λ₁ Λ₂ : ℕ)
    (F : (Fin r → ℝ) → Mom d → ℂ) : ℝ≥0∞ := by
  classical
  exact if MixedFourierAdmissible Λ₁ F then
    ⨆ (n : ℕ) (_ : n ≤ Λ₁) (ρ : Fin n → Fin d),
      ∫⁻ ξ, timeWeight θ ξ *
        momentumSupNorm Λ₂ (momentumDerivative ρ (mixedTimeFourier F ξ))
  else ⊤

/-- TARGET `(locnorm)`, allowing any set `K` of momentum arguments. In
particular `K` can be a lattice or a lattice coset. -/
@[expose] noncomputable def mixedRestrictionNorm {r d : ℕ} (θ : ℝ) (Λ₁ Λ₂ : ℕ)
    (B : Set (Fin r → ℝ)) (K : Set (Mom d)) (F : B → K → ℂ) : ℝ≥0∞ :=
  ⨅ (G : (Fin r → ℝ) → Mom d → ℂ)
    (_ : ∀ (t : B) (k : K), G t k = F t k), mixedFourierNorm θ Λ₁ Λ₂ G

/-- At order zero, admissibility requires only integrability of every time slice. -/
@[simp] theorem mixedFourierAdmissible_zero_iff {r d : ℕ}
    (F : (Fin r → ℝ) → Mom d → ℂ) :
    MixedFourierAdmissible 0 F ↔ ∀ k, Integrable (fun t => F t k) := by
  simp [MixedFourierAdmissible]

/-- The order-zero spatial norm is a weighted supremum, without a continuity guard. -/
@[simp] theorem spatialNorm_zero_order {d : ℕ} (Λ : ℕ) (f : Mom d → ℂ) :
    spatialNorm 0 Λ f = momentumSupNorm Λ f := by
  simp [spatialNorm]

/-- The order-zero mixed norm has the supremum over momentum inside the time-frequency integral. -/
theorem mixedFourierNorm_zero_order {r d : ℕ} (θ : ℝ) (Λ : ℕ)
    (F : (Fin r → ℝ) → Mom d → ℂ) (hF : ∀ k, Integrable (fun t => F t k)) :
    mixedFourierNorm θ 0 Λ F =
      ∫⁻ ξ, timeWeight θ ξ * momentumSupNorm Λ (mixedTimeFourier F ξ) := by
  simp [mixedFourierNorm, mixedFourierAdmissible_zero_iff, hF]

theorem mixedFourierNorm_of_not_admissible {r d : ℕ} {θ : ℝ} {Λ₁ Λ₂ : ℕ}
    {F : (Fin r → ℝ) → Mom d → ℂ} (hF : ¬ MixedFourierAdmissible Λ₁ F) :
    mixedFourierNorm θ Λ₁ Λ₂ F = ⊤ := by
  simp [mixedFourierNorm, hF]

theorem mixedRestrictionNorm_le_extension {r d : ℕ} {θ : ℝ} {Λ₁ Λ₂ : ℕ}
    {B : Set (Fin r → ℝ)} {K : Set (Mom d)} {F : B → K → ℂ}
    (G : (Fin r → ℝ) → Mom d → ℂ)
    (hG : ∀ (t : B) (k : K), G t k = F t k) :
    mixedRestrictionNorm θ Λ₁ Λ₂ B K F ≤ mixedFourierNorm θ Λ₁ Λ₂ G :=
  iInf_le_of_le G (iInf_le_of_le hG le_rfl)

end WaveTurbulence.Fourier
