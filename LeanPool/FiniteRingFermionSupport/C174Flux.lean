/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174CARSupport
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Occupation response for finite matrices. The normal-mode CAR and the
weighted modular relations suffice, so the proof does not choose a Fock
ordering or assume preservation of occupation statistics by the jump. -/
@[expose] public section

noncomputable section

namespace C174Flux

open Matrix C174CARSupport

variable {n : Type*} [Fintype n]

/-- Square complex matrices indexed by the chosen finite basis. -/
abbrev M (n : Type*) := Matrix n n ℂ

/-- The adjoint dissipator acting on the test observable. -/
def adjDissipator (V Q : M n) : M n :=
  Vᴴ * Q * V - (1 / 2 : ℂ) • (Vᴴ * V * Q + Q * (Vᴴ * V))

/-- The commutator contribution from a global Hamiltonian. -/
def coherent (K ρ : M n) : M n := (-Complex.I) • (K * ρ - ρ * K)

/-- The Schrödinger-picture term of a single Lindblad jump. -/
def dissipator (V ρ : M n) : M n :=
  V * ρ * Vᴴ - (1 / 2 : ℂ) • (Vᴴ * V * ρ + ρ * (Vᴴ * V))

theorem dissipator_duality (V ρ Q : M n) :
    trace (Q * dissipator V ρ) = trace (ρ * adjDissipator V Q) := by
  have h1 : trace (Q * (V * ρ * Vᴴ)) = trace (ρ * (Vᴴ * Q * V)) := by
    simpa only [Matrix.mul_assoc] using trace_mul_comm (Q * V) (ρ * Vᴴ)
  have h2 : trace (Q * (Vᴴ * V * ρ)) = trace (ρ * (Q * (Vᴴ * V))) := by
    simpa only [Matrix.mul_assoc] using trace_mul_cycle' Q (Vᴴ * V) ρ
  have h3 : trace (Q * (ρ * (Vᴴ * V))) = trace (ρ * (Vᴴ * V * Q)) :=
    (trace_mul_cycle' ρ (Vᴴ * V) Q).symm
  simp only [dissipator, adjDissipator, Matrix.mul_sub, Matrix.mul_smul,
    trace_sub, trace_smul, Matrix.mul_add, trace_add, h1, h2, h3]
  ring

/-- A witness commuting with the target eliminates any coherent term. -/
theorem coherent_expectation_zero (Q ρ K : M n) (h : Q * ρ = ρ * Q) :
    trace (Q * coherent K ρ) = 0 := by
  have hc : trace (Q * (K * ρ)) = trace (Q * (ρ * K)) := by
    calc
      trace (Q * (K * ρ)) = trace (ρ * (Q * K)) := trace_mul_cycle' Q K ρ
      _ = trace ((ρ * Q) * K) := by rw [Matrix.mul_assoc]
      _ = trace ((Q * ρ) * K) := by rw [h]
      _ = trace (Q * (ρ * K)) := by rw [Matrix.mul_assoc]
  simp [coherent, Matrix.mul_sub, trace_sub, hc]

/-- Expectation of an observable against the fixed target density. -/
def expected (ρ X : M n) : ℂ := trace (ρ * X)

theorem expected_add (ρ X Y : M n) :
    expected ρ (X + Y) = expected ρ X + expected ρ Y := by
  simp only [expected, Matrix.mul_add, trace_add]

theorem expected_sub (ρ X Y : M n) :
    expected ρ (X - Y) = expected ρ X - expected ρ Y := by
  simp only [expected, Matrix.mul_sub, trace_sub]

theorem expected_smul (ρ X : M n) (z : ℂ) :
    expected ρ (z • X) = z * expected ρ X := by
  simp only [expected, Matrix.mul_smul, trace_smul, smul_eq_mul]

/-- The expectation of the adjoint product of an operator with itself. -/
def weightedSquare (ρ X : M n) : ℂ := expected ρ (Xᴴ * X)

/-- The expected adjoint-dissipator response of a test observable. -/
def response (ρ Q V : M n) : ℂ :=
  expected ρ (Vᴴ * (Q * V)) - expected ρ (Q * (Vᴴ * V))

theorem response_eq_trace (ρ Q V : M n) (hρ : Q * ρ = ρ * Q) :
    trace (Q * dissipator V ρ) = response ρ Q V := by
  have hcycle (X : M n) : expected ρ (X * Q) = expected ρ (Q * X) := by
    unfold expected
    calc
      trace (ρ * (X * Q)) = trace (Q * (ρ * X)) := trace_mul_cycle' ρ X Q
      _ = trace ((Q * ρ) * X) := by rw [Matrix.mul_assoc]
      _ = trace (ρ * (Q * X)) := by rw [hρ, Matrix.mul_assoc]
  have hcycleAssoc : expected ρ (Vᴴ * (V * Q)) = expected ρ (Q * (Vᴴ * V)) := by
    simpa only [Matrix.mul_assoc] using hcycle (Vᴴ * V)
  rw [dissipator_duality]
  change expected ρ (adjDissipator V Q) = response ρ Q V
  simp only [adjDissipator, response, Matrix.mul_assoc, expected_sub, expected_smul,
    expected_add, hcycleAssoc]
  ring

/-- Weighted trace cyclicity transfers a right multiplication to the left,
using one modular relation for the fixed density. -/
private theorem modular_shift (ρ a X : M n) (p q : ℂ)
    (h : p • (a * ρ) = q • (ρ * a)) :
    p * expected ρ (X * a) = q * expected ρ (a * X) := by
  unfold expected
  calc
    p * trace (ρ * (X * a)) = p * trace (a * (ρ * X)) :=
      congrArg (fun z => p * z) (trace_mul_cycle' ρ X a)
    _ = trace ((p • (a * ρ)) * X) := by
      simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    _ = q * trace (ρ * (a * X)) := by
      simp only [h, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]

/-- The one-mode fixed-target flux holds with either the commutator or
the anticommutator, for every matrix jump. -/
theorem occupation_flux [DecidableEq n] (ρ a V : M n) (f : ℂ) (odd : Bool)
    (hCAR : a * aᴴ + aᴴ * a = 1)
    (hmodA : (1 - f) • (a * ρ) = f • (ρ * a))
    (hmodC : f • (aᴴ * ρ) = (1 - f) • (ρ * aᴴ))
    (hρ : (aᴴ * a) * ρ = ρ * (aᴴ * a)) :
    trace ((aᴴ * a) * dissipator V ρ) =
      (1 - f) * weightedSquare ρ (gradedDerivative odd a V) -
      f * weightedSquare ρ (gradedDerivative odd aᴴ V) := by
  have hcomp (X : M n) : a * (aᴴ * X) = X - aᴴ * (a * X) := by
    have ha : a * aᴴ = 1 - aᴴ * a := eq_sub_of_add_eq hCAR
    calc
      a * (aᴴ * X) = (a * aᴴ) * X := (Matrix.mul_assoc _ _ _).symm
      _ = X - aᴴ * (a * X) := by rw [ha, Matrix.sub_mul, one_mul, Matrix.mul_assoc]
  have h1 : (1 - f) * expected ρ (aᴴ * (Vᴴ * (V * a))) =
      f * (expected ρ (Vᴴ * V) - expected ρ (aᴴ * (a * (Vᴴ * V)))) := by
    simpa only [Matrix.mul_assoc, hcomp, expected_sub] using
      modular_shift ρ a (aᴴ * (Vᴴ * V)) (1 - f) f hmodA
  have h2 : f * expected ρ (a * (Vᴴ * (V * aᴴ))) =
      (1 - f) * expected ρ (aᴴ * (a * (Vᴴ * V))) := by
    simpa only [Matrix.mul_assoc] using
      modular_shift ρ aᴴ (a * (Vᴴ * V)) f (1 - f) hmodC
  have h3 : (1 - f) * expected ρ (Vᴴ * (aᴴ * (V * a))) =
      f * expected ρ (a * (Vᴴ * (aᴴ * V))) := by
    simpa only [Matrix.mul_assoc] using
      modular_shift ρ a (Vᴴ * (aᴴ * V)) (1 - f) f hmodA
  have h4 : f * expected ρ (Vᴴ * (a * (V * aᴴ))) =
      (1 - f) * expected ρ (aᴴ * (Vᴴ * (a * V))) := by
    simpa only [Matrix.mul_assoc] using
      modular_shift ρ aᴴ (Vᴴ * (a * V)) f (1 - f) hmodC
  rw [response_eq_trace ρ (aᴴ * a) V hρ]
  cases odd <;>
    simp only [gradedDerivative, Bool.false_eq_true, ↓reduceIte, weightedSquare,
      response, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, hcomp, expected_add, expected_sub]
  · linear_combination -h1 + h2 + h3 - h4
  · linear_combination -h1 + h2 - h3 + h4

private theorem parityConj_fixed [DecidableEq n] (P X : M n) (hP : P * P = 1)
    (hX : P * X = X * P) : parityConj P X = X := by
  unfold parityConj
  rw [hX, Matrix.mul_assoc, hP, mul_one]

private theorem expected_parityConj [DecidableEq n] (ρ P X : M n) (hP : P * P = 1)
    (hρ : P * ρ = ρ * P) : expected ρ (parityConj P X) = expected ρ X := by
  unfold expected parityConj
  calc
    trace (ρ * (P * X * P)) = trace ((ρ * (P * X)) * P) := by
      simp only [Matrix.mul_assoc]
    _ = trace (P * (ρ * (P * X))) := trace_mul_comm _ _
    _ = trace ((P * ρ) * (P * X)) := by rw [Matrix.mul_assoc]
    _ = trace (ρ * ((P * P) * X)) := by simp only [hρ, Matrix.mul_assoc]
    _ = trace (ρ * X) := by rw [hP, one_mul]

private theorem response_parityConj [DecidableEq n] (ρ Q P V : M n) (hP : P * P = 1)
    (hstar : Pᴴ = P) (hρ : P * ρ = ρ * P) (hQ : P * Q = Q * P) :
    response ρ Q (parityConj P V) = response ρ Q V := by
  have hp (X Y : M n) := parityConj_mul P X Y hP
  have hpc : parityConj P Vᴴ = (parityConj P V)ᴴ := parityConj_star P V hstar
  have hq := parityConj_fixed P Q hP hQ
  have hfirst : parityConj P (Vᴴ * (Q * V)) =
      (parityConj P V)ᴴ * (Q * parityConj P V) := by
    simp only [hp, hpc, hq]
  have hsecond : parityConj P (Q * (Vᴴ * V)) =
      Q * ((parityConj P V)ᴴ * parityConj P V) := by
    simp only [hp, hpc, hq]
  unfold response
  rw [← hfirst, ← hsecond, expected_parityConj ρ P _ hP hρ,
    expected_parityConj ρ P _ hP hρ]

private theorem response_add_sub (ρ Q E O : M n) :
    response ρ Q (E + O) + response ρ Q (E - O) =
      2 * (response ρ Q E + response ρ Q O) := by
  simp only [response, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul,
    Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, expected_add, expected_sub]
  ring

/-- Mixed-parity jumps contribute the sum of their two homogeneous responses. -/
theorem mixed_response [DecidableEq n] (ρ Q P V : M n) (hP : P * P = 1)
    (hstar : Pᴴ = P) (hρ : P * ρ = ρ * P) (hQ : P * Q = Q * P) :
    response ρ Q V = response ρ Q (evenPart P V) + response ρ Q (oddPart P V) := by
  have hdiff : evenPart P V - oddPart P V = parityConj P V := by
    unfold evenPart oddPart
    module
  have h := response_add_sub ρ Q (evenPart P V) (oddPart P V)
  rw [evenPart_add_oddPart, hdiff, response_parityConj ρ Q P V hP hstar hρ hQ] at h
  linear_combination (1 / 2 : ℂ) * h

/-- The physical contribution of one arbitrary jump uses even commutators
and odd anticommutators in the same fixed target density. -/
theorem mixed_occupation_flux [DecidableEq n] (ρ a P V : M n) (f : ℂ)
    (hCAR : a * aᴴ + aᴴ * a = 1)
    (hmodA : (1 - f) • (a * ρ) = f • (ρ * a))
    (hmodC : f • (aᴴ * ρ) = (1 - f) • (ρ * aᴴ))
    (hρ : (aᴴ * a) * ρ = ρ * (aᴴ * a))
    (hP : P * P = 1) (hstar : Pᴴ = P)
    (hρP : P * ρ = ρ * P) (hQP : P * (aᴴ * a) = (aᴴ * a) * P) :
    trace ((aᴴ * a) * dissipator V ρ) =
      (1 - f) * (weightedSquare ρ (gradedDerivative false a (evenPart P V)) +
        weightedSquare ρ (gradedDerivative true a (oddPart P V))) -
      f * (weightedSquare ρ (gradedDerivative false aᴴ (evenPart P V)) +
        weightedSquare ρ (gradedDerivative true aᴴ (oddPart P V))) := by
  rw [response_eq_trace ρ _ V hρ, mixed_response ρ _ P V hP hstar hρP hQP,
    ← response_eq_trace ρ _ (evenPart P V) hρ, ← response_eq_trace ρ _ (oddPart P V) hρ,
    occupation_flux ρ a (evenPart P V) f false hCAR hmodA hmodC hρ,
    occupation_flux ρ a (oddPart P V) f true hCAR hmodA hmodC hρ]
  ring

open scoped BigOperators

/-- Occupation drift of a finite Lindblad generator, with unrestricted global
Hamiltonian and arbitrary jumps split into their two parity components. -/
theorem lindblad_occupation_flux [DecidableEq n] {ι : Type*} [Fintype ι] (ρ a P K : M n)
    (V : ι → M n) (f : ℂ)
    (hCAR : a * aᴴ + aᴴ * a = 1)
    (hmodA : (1 - f) • (a * ρ) = f • (ρ * a))
    (hmodC : f • (aᴴ * ρ) = (1 - f) • (ρ * aᴴ))
    (hρ : (aᴴ * a) * ρ = ρ * (aᴴ * a))
    (hP : P * P = 1) (hstar : Pᴴ = P)
    (hρP : P * ρ = ρ * P) (hQP : P * (aᴴ * a) = (aᴴ * a) * P) :
    trace ((aᴴ * a) * (coherent K ρ + ∑ j, dissipator (V j) ρ)) =
      ∑ j, ((1 - f) * (weightedSquare ρ (gradedDerivative false a (evenPart P (V j))) +
        weightedSquare ρ (gradedDerivative true a (oddPart P (V j)))) -
        f * (weightedSquare ρ (gradedDerivative false aᴴ (evenPart P (V j))) +
        weightedSquare ρ (gradedDerivative true aᴴ (oddPart P (V j))))) := by
  simp only [Matrix.mul_add, trace_add, coherent_expectation_zero _ ρ K hρ,
    zero_add, Finset.mul_sum, trace_sum, mixed_occupation_flux ρ a P _ f hCAR hmodA hmodC
      hρ hP hstar hρP hQP]

end C174Flux

end

end
