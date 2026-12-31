/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierExactSeriesTransfer
public import Mathlib.Analysis.Fourier.AddCircle

/-! # Fourier coefficients on the circle -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierCircleCoefficients
open MeasureTheory FourierMeasureTransfer FourierHitCover FourierExactSeriesTransfer
open scoped Real

local notation "T" => (2 * Real.pi)
local instance : Fact (0<T) := ⟨by positivity⟩

/-- A pointwise integer power of a nowhere-zero continuous complex function. -/
def continuousIntPower {X : Type*} [TopologicalSpace X]
    (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) (n : ℤ) : C(X, ℂ) :=
  ⟨fun x => f x ^ n, f.continuous.zpow₀ n (fun x => Or.inl (hf x))⟩

/-- A continuous function with constant norm one has no zeros. -/
theorem nonzero_of_unimodular {X : Type*} [TopologicalSpace X]
    (f : C(X, ℂ)) (hu : ∀ x, ‖f x‖ = 1) (x : X) : f x ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [hu]
  exact one_ne_zero

/-- Fourier characters in the literal 2π-circle convention. -/
theorem fourier_circle_char (k : ℤ) (x : ℝ) :
    AddCircle.fourier k (x : AddCircle T)=χ x (k:ℝ) := by
  rw [AddCircle.fourier_coe_apply]
  unfold χ
  push_cast
  congr 1
  have hp : (Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Exact Fourier-series identity for the genuine Haar coefficients of a
continuous circle function, rather than an assumed coefficient family. -/
theorem circle_series_identity (f : C(AddCircle T, ℂ))
    (hs : Summable (fun k => ‖AddCircle.fourierCoeff f k‖)) (x : ℝ) :
    f (x : AddCircle T)=∑' k,AddCircle.fourierCoeff f k*χ x (k:ℝ) := by
  have hh := (AddCircle.hasSum_fourier_series_apply_of_summable
    (f:=f) hs.of_norm (x : AddCircle T)).tsum_eq.symm
  simpa only [smul_eq_mul,fourier_circle_char] using hh

theorem phaseExp_nsmul (p : ℝ) (n : ℕ) :
    phaseExp ((n:ℝ)*p)=(phaseExp p)^n := by
  unfold phaseExp
  push_cast
  rw [mul_assoc,Complex.exp_natCast_mul]

/-- Literal every-positive-power statement in terms of Mathlib's Haar
Fourier coefficients. The only substantive hypothesis still external to
this module is the real-line estimate. -/
theorem circle_every_power_conditional (C : ℝ) (hC : 1 ≤ C)
    (real_line : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ) (M : ℝ)
      (p : ℝ → ℝ), 1 ≤ M → ν Set.univ ≤ ENNReal.ofReal M →
      Measurable θ → (∀ x, ‖θ x‖ ≤ 1) → UniformContinuous p →
      (∀ x, phaseExp (p x) = maskedFourier ν θ (fun _ => 1) x) →
      (∀ t, Real.log (2 + phaseDefect p t) ≤ C * M ^ 8 * (Real.log (2 * M)) ^ 2))
    (f : C(AddCircle T, ℂ)) (p : ℝ → ℝ) (hp : UniformContinuous p)
    (hlift : ∀ x, phaseExp (p x) = f (x : AddCircle T))
    (hna : ¬∃ a b : ℝ,∀ x,p x=a*x+b) :
    ∃ d>0,∀ n : ℕ, Summable (fun k=>‖AddCircle.fourierCoeff (f^n) k‖) →
      Real.exp 1≤Real.log (2+(n:ℝ)*d) →
      Real.log (2+(n:ℝ)*d)/(4*C*(Real.log (Real.log (2+(n:ℝ)*d)))^2) ≤
        (∑' k,‖AddCircle.fourierCoeff (f^n) k‖)^8 := by
  obtain ⟨d,hd,h⟩ := every_power_conditional C hC real_line p hp hna
  refine ⟨d,hd,?_⟩
  intro n hs hl
  apply h n _ hs _ hl
  intro x
  rw [phaseExp_nsmul,hlift,←pow_apply]
  exact circle_series_identity (f^n) hs x

end FourierCircleCoefficients

end
end FourierBank
