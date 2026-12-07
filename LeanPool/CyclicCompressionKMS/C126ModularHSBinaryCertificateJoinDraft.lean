/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ModularHSCertificatesProbe
public import Mathlib.Tactic.NoncommRing

/-!
C126 / 017a: right-acting algebra joined to the adopted faithful binary
certificates. The focused private compile and ordinary axiom audit passed.
`mixVstar` is only the explicitly defined algebraic map below. Its identification
with the Hilbert--Schmidt adjoint is a separate theorem, absent here.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix C126ModularHSCertificatesDraft

namespace C126ModularHSBinaryCertificateJoinDraft

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Right-acting map: the inverse mean root and block root are both to the
right of `T`. -/
def mixV (w : Fin 2 → ℝ) (F : Matrix N N ℂ)
    (Pi : Fin 2 → Matrix N N ℂ) (T : Matrix N N ℂ) :
    Fin 2 → Matrix N N ℂ :=
  fun i => (w i : ℂ) • (T * F * Pi i)

/-- Algebraic candidate for the HS adjoint; no adjoint assertion is made. -/
def mixVstar (w : Fin 2 → ℝ) (F : Matrix N N ℂ)
    (Pi : Fin 2 → Matrix N N ℂ) (U : Fin 2 → Matrix N N ℂ) :
    Matrix N N ℂ :=
  ∑ i, (w i : ℂ) • (U i * Pi i * F)

/-- Literal blockwise right modular action. The `Si i` is kept on the left
and `(Ri i)⁻¹` on the right for arbitrary noncommuting inputs. -/
def blockModular (Si Ri : Fin 2 → Matrix N N ℂ)
    (U : Fin 2 → Matrix N N ℂ) : Fin 2 → Matrix N N ℂ :=
  fun i => Si i * U i * (Ri i)⁻¹

/-- Pure algebra under the six exact certificates. This is the previously
reviewed orientation; the next theorem supplies every certificate from the
canonical strict-PD result. -/
private theorem binary_right_algebra
    (w : Fin 2 → ℝ) (R S F P : Matrix N N ℂ)
    (Ri Si Pi : Fin 2 → Matrix N N ℂ)
    (hR : (∑ i, ((w i : ℂ) * (w i : ℂ)) • (Pi i * Pi i)) = R)
    (hS : (∑ i, ((w i : ℂ) * (w i : ℂ)) • Si i) = S)
    (hPi : ∀ i, Pi i * (Ri i)⁻¹ * Pi i = 1)
    (hFRF : F * R * F = 1)
    (hPF : P * F = 1)
    (hF2 : F * F = R⁻¹) :
    (∀ T : Matrix N N ℂ, mixVstar w F Pi (mixV w F Pi T) = T) ∧
    (mixV w F Pi P = fun i => (w i : ℂ) • Pi i) ∧
    (∀ T : Matrix N N ℂ,
      mixVstar w F Pi (blockModular Si Ri (mixV w F Pi T)) =
        S * T * R⁻¹) := by
  classical
  constructor
  · intro T
    have hterm (i : Fin 2) :
        (w i : ℂ) • (((w i : ℂ) • (T * F * Pi i)) * Pi i * F) =
          T * F * (((w i : ℂ) * (w i : ℂ)) • (Pi i * Pi i)) * F := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      noncomm_ring
    calc
      mixVstar w F Pi (mixV w F Pi T) =
          T * F * (∑ i, ((w i : ℂ) * (w i : ℂ)) • (Pi i * Pi i)) * F := by
            simp only [mixVstar, mixV, Fin.sum_univ_two]
            rw [hterm 0, hterm 1]
            simp only [Matrix.mul_add, Matrix.add_mul]
      _ = T * F * R * F := by rw [hR]
      _ = T := by
        calc
          T * F * R * F = T * (F * R * F) := by noncomm_ring
          _ = T := by rw [hFRF, mul_one]
  constructor
  · funext i
    simp only [mixV, hPF, one_mul]
  · intro T
    have hcore (i : Fin 2) :
        Si i * (T * F * Pi i) * (Ri i)⁻¹ * Pi i * F =
          Si i * T * (F * F) := by
      calc
        _ = Si i * T * F * (Pi i * (Ri i)⁻¹ * Pi i) * F := by noncomm_ring
        _ = Si i * T * (F * F) := by rw [hPi i]; noncomm_ring
    have hterm (i : Fin 2) :
        (w i : ℂ) • ((Si i * ((w i : ℂ) • (T * F * Pi i)) * (Ri i)⁻¹) *
          Pi i * F) =
          ((w i : ℂ) * (w i : ℂ)) • (Si i * T * (F * F)) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      exact hcore i
    calc
      mixVstar w F Pi (blockModular Si Ri (mixV w F Pi T)) =
          (∑ i, ((w i : ℂ) * (w i : ℂ)) • Si i) * T * (F * F) := by
            simp only [mixVstar, mixV, blockModular, Fin.sum_univ_two]
            rw [hterm 0, hterm 1]
            simp only [Matrix.add_mul, Matrix.smul_mul]
      _ = S * T * R⁻¹ := by rw [hS, hF2]

/-- Actual faithful binary specialization. No positivity or commutation of
`Si` and no normalization of `q` is required for these algebraic equations. -/
theorem faithful_binary_right_algebra
    (q : Fin 2 → ℝ) (Ri Si : Fin 2 → Matrix N N ℂ)
    (hq : ∀ i, 0 < q i) (hRi : ∀ i, (Ri i).PosDef) :
    (∀ T : Matrix N N ℂ,
      mixVstar (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri)
        (mixV (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri) T) = T) ∧
    (mixV (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri)
        (rootMean q Ri) =
      fun i => ((rootWeight q i : ℝ) : ℂ) • rootBlock Ri i) ∧
    (∀ T : Matrix N N ℂ,
      mixVstar (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri)
        (blockModular Si Ri
          (mixV (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri) T)) =
        weighted q Si * T * (weighted q Ri)⁻¹) := by
  rcases faithful_binary_certificates q Ri Si hq hRi with
    ⟨hR, hS, hPi, hFRF, hPF, hF2⟩
  exact binary_right_algebra (rootWeight q) (weighted q Ri) (weighted q Si)
    (inverseRootMean q Ri) (rootMean q Ri) Ri Si (rootBlock Ri)
    hR hS hPi hFRF hPF hF2

end C126ModularHSBinaryCertificateJoinDraft
