/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumJordanMixtureDraft
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
The finite-dimensional restricted inverse interface in C126 DRE2, section 2.
The only matrix size assumption is Fintype, including the empty index type.
The real submodule may be zero. All estimates use the accepted singular-value
trace norm C126TraceNormCore.traceNorm.

The hypothesis is the actual pointwise trace-norm estimate for A - id on the
chosen Hermitian real submodule. The inverse is derived; it is not a premise.
This module does not identify A with a physical mean map, prove a seed-uniform
estimate, or assert positivity of a corrected density or exact physical output.
-/

@[expose] public section

noncomputable section

namespace C126RestrictedTraceNormInverse

open Matrix C126TraceNormCore C126QuantumJordanMixture

variable {ι : Type} [Fintype ι]

/-- The restricted trace-norm near-identity estimate, with subtraction in the
real submodule before coercion to the actual complex matrix. -/
def NearIdentity (V : Submodule ℝ (Matrix ι ι ℂ)) (A : V →ₗ[ℝ] V) (κ : ℝ) : Prop :=
  ∀ X : V, traceNorm (((A - (LinearMap.id : V →ₗ[ℝ] V)) X : V) : Matrix ι ι ℂ) ≤
    κ * traceNorm (X : Matrix ι ι ℂ)

/-- Reverse triangle inequality at the precise constant needed for the inverse
bound. No Hermiticity or norm equivalence is needed for this estimate. -/
theorem traceNorm_lower_bound
    (V : Submodule ℝ (Matrix ι ι ℂ)) (A : V →ₗ[ℝ] V) (κ : ℝ)
    (hnear : NearIdentity V A κ) (X : V) :
    (1 - κ) * traceNorm (X : Matrix ι ι ℂ) ≤
      traceNorm (A X : Matrix ι ι ℂ) := by
  let x : C126TypedCyclicDraft.Mat ι := (X : Matrix ι ι ℂ)
  let a : C126TypedCyclicDraft.Mat ι := (A X : Matrix ι ι ℂ)
  have hsmall : traceNorm (a - x) ≤ κ * traceNorm x := hnear X
  have hdecomp : x = a + -(a - x) := by
    abel
  have htriangle : traceNorm x ≤ traceNorm a + traceNorm (a - x) := by
    calc
      traceNorm x = traceNorm (a + -(a - x)) := congrArg traceNorm hdecomp
      _ ≤ traceNorm a + traceNorm (-(a - x)) := traceNorm_add_le a (-(a - x))
      _ = traceNorm a + traceNorm (a - x) := by rw [traceNorm_neg]
  change (1 - κ) * traceNorm x ≤ traceNorm a
  nlinarith

/-- Hermitian trace-norm nondegeneracy and κ < 1 force injectivity. -/
theorem injective_of_nearIdentity
    (V : Submodule ℝ (Matrix ι ι ℂ))
    (hV : ∀ X : V, (X : Matrix ι ι ℂ).IsHermitian)
    (A : V →ₗ[ℝ] V) (κ : ℝ) (hκ : κ < 1)
    (hnear : NearIdentity V A κ) : Function.Injective A := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X hAX
  have hbound := traceNorm_lower_bound V A κ hnear X
  have hnorm : traceNorm (X : Matrix ι ι ℂ) = 0 := by
    rw [hAX] at hbound
    change (1 - κ) * traceNorm (X : Matrix ι ι ℂ) ≤
      traceNorm (0 : C126TypedCyclicDraft.Mat ι) at hbound
    rw [traceNorm_zero] at hbound
    have hn := traceNorm_nonneg (X : Matrix ι ι ℂ)
    nlinarith
  apply Subtype.ext
  exact (traceNorm_eq_zero_iff_of_isHermitian (hV X)).mp hnorm

/-- An endomorphism of this finite-dimensional real submodule is surjective.
This includes the zero submodule and the zero-dimensional matrix space. -/
theorem bijective_of_nearIdentity
    (V : Submodule ℝ (Matrix ι ι ℂ))
    (hV : ∀ X : V, (X : Matrix ι ι ℂ).IsHermitian)
    (A : V →ₗ[ℝ] V) (κ : ℝ) (hκ : κ < 1)
    (hnear : NearIdentity V A κ) : Function.Bijective A := by
  have hinj := injective_of_nearIdentity V hV A κ hκ hnear
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Every actual restricted preimage has the stated trace-norm bound. -/
theorem preimage_traceNorm_bound
    (V : Submodule ℝ (Matrix ι ι ℂ)) (A : V →ₗ[ℝ] V) (κ : ℝ)
    (hκ : κ < 1) (hnear : NearIdentity V A κ) (R Y : V)
    (hAY : A Y = -R) :
    traceNorm (Y : Matrix ι ι ℂ) ≤ traceNorm (R : Matrix ι ι ℂ) / (1 - κ) := by
  have hden : 0 < 1 - κ := sub_pos.mpr hκ
  apply (le_div_iff₀ hden).mpr
  have hbound := traceNorm_lower_bound V A κ hnear Y
  have heq : traceNorm (A Y : Matrix ι ι ℂ) = traceNorm (R : Matrix ι ι ℂ) := by
    calc
      traceNorm (A Y : Matrix ι ι ℂ) = traceNorm ((-R : V) : Matrix ι ι ℂ) :=
        congrArg (fun Z : V => traceNorm (Z : Matrix ι ι ℂ)) hAY
      _ = traceNorm (R : Matrix ι ι ℂ) := traceNorm_neg (R : Matrix ι ι ℂ)
  rw [heq] at hbound
  nlinarith

/-- The DRE2 correction is constructed by finite-dimensional surjectivity.
Uniqueness holds for the equation itself, as well as the equation plus bound.
All scalar and linear-map structures here are real. -/
theorem existsUnique_correction
    (V : Submodule ℝ (Matrix ι ι ℂ))
    (hV : ∀ X : V, (X : Matrix ι ι ℂ).IsHermitian)
    (A : V →ₗ[ℝ] V) (κ : ℝ) (_hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hnear : NearIdentity V A κ) (R : V) :
    ∃! Y : V, A Y = -R ∧
      traceNorm (Y : Matrix ι ι ℂ) ≤ traceNorm (R : Matrix ι ι ℂ) / (1 - κ) := by
  obtain ⟨hinj, hsurj⟩ := bijective_of_nearIdentity V hV A κ hκ1 hnear
  obtain ⟨Y, hY⟩ := hsurj (-R)
  refine ⟨Y, ⟨hY, preimage_traceNorm_bound V A κ hκ1 hnear R Y hY⟩, ?_⟩
  intro Z hZ
  exact hinj (hZ.1.trans hY.symm)

/-- Equation-only uniqueness together with the DRE2 half-trace-distance bound.
No norm of an inverse on a nonzero space is assumed or defined. -/
theorem correction_with_half_traceNorm_bound
    (V : Submodule ℝ (Matrix ι ι ℂ))
    (hV : ∀ X : V, (X : Matrix ι ι ℂ).IsHermitian)
    (A : V →ₗ[ℝ] V) (κ : ℝ) (_hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hnear : NearIdentity V A κ) (R : V) :
    ∃ Y : V, A Y = -R ∧
      traceNorm (Y : Matrix ι ι ℂ) / 2 ≤
        (traceNorm (R : Matrix ι ι ℂ) / 2) / (1 - κ) ∧
      ∀ Z : V, A Z = -R → Z = Y := by
  obtain ⟨hinj, hsurj⟩ := bijective_of_nearIdentity V hV A κ hκ1 hnear
  obtain ⟨Y, hY⟩ := hsurj (-R)
  refine ⟨Y, hY, ?_, fun Z hZ => hinj (hZ.trans hY.symm)⟩
  have hb := preimage_traceNorm_bound V A κ hκ1 hnear R Y hY
  calc
    traceNorm (Y : Matrix ι ι ℂ) / 2 ≤
        (traceNorm (R : Matrix ι ι ℂ) / (1 - κ)) / 2 := by linarith
    _ = (traceNorm (R : Matrix ι ι ℂ) / 2) / (1 - κ) := by ring

end C126RestrictedTraceNormInverse
