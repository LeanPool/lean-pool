/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE32ScalarAnchor
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
The two-dimensional matrix form of the tracial scalar entropy bound.
-/

@[expose] public section

noncomputable section
open Matrix Unitary
open scoped MatrixOrder ComplexOrder

namespace C149.DRE32ScalarAnchor
open C003B.QuantumEntropy C003B.PositiveTrace C003B.UmegakiHessian
open C003B.PureBinaryCQ

lemma traceEntropy_spectralState {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (e : n → ℝ) :
    traceEntropy (spectralState U e) = ∑ i, e i * Real.log (e i) := by
  unfold traceEntropy
  rw [matrixLog_spectralState]
  unfold spectralState
  rw [← map_mul, rTr_unitary_conjugate]
  simp only [realDiagonal, diagonal_mul_diagonal, rTr, trace_diagonal,
    Complex.re_sum, Function.comp_apply, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The same literal channel eigenvalues on the full closed probability and
overlap domain. No faithful-state logarithm limit is used at p=0 or p=1. -/
lemma omega_eigenvalues_closed (c p : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (_hp : 0 ≤ p) (_hp1 : p ≤ 1) (i : Fin 2) :
    (omega_isHermitian c p).eigenvalues i = (1-radius c p)/2 ∨
    (omega_isHermitian c p).eigenvalues i = (1+radius c p)/2 := by
  let hA := omega_isHermitian c p
  let e := hA.eigenvalues
  have hspec : omega c p = spectralState hA.eigenvectorUnitary e := hA.spectral_theorem
  have ht := congrArg Complex.re (omega_trace c p)
  rw [hspec, trace_spectralState] at ht
  simp only [Complex.ofReal_re, Complex.one_re, Fin.sum_univ_two] at ht
  have hd := congrArg Complex.re hA.det_eq_prod_eigenvalues
  rw [omega_det c p (by nlinarith)] at hd
  simp only [Fin.prod_univ_two] at hd
  change (1-c^2)*p*(1-p) = ((e 0:ℂ)*(e 1:ℂ)).re at hd
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hd
  have hr : (radius c p)^2 = 1-4*(1-c^2)*p*(1-p) := by
    apply Real.sq_sqrt
    rw [show 1-4*(1-c^2)*p*(1-p) = c^2+(1-c^2)*(2*p-1)^2 by ring]
    have ha : 0 ≤ 1-c^2 := by nlinarith
    positivity
  change e 0 + e 1 = 1 at ht
  have hte : e 1 = 1-e 0 := by linarith
  rw [hte] at hd
  have he : (e i-(1-radius c p)/2)*(e i-(1+radius c p)/2) = 0 := by
    fin_cases i
    · change (e 0-(1-radius c p)/2)*(e 0-(1+radius c p)/2) = 0
      nlinarith
    · change (e 1-(1-radius c p)/2)*(e 1-(1+radius c p)/2) = 0
      rw [hte]
      nlinarith
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- The scalar entropy in the tracial anchor is the actual CFC-log entropy
of the accepted literal pure-output channel, including singular endpoints. -/
theorem outputPotential_eq_neg_binEntropy (c p : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    outputPotential c p = - Real.binEntropy ((1-radius c p)/2) := by
  let hA := omega_isHermitian c p
  let U := hA.eigenvectorUnitary
  let e := hA.eigenvalues
  have hs : omega c p = spectralState U e := hA.spectral_theorem
  have ht := congrArg Complex.re (omega_trace c p)
  rw [hs, trace_spectralState] at ht
  simp only [Complex.ofReal_re, Complex.one_re, Fin.sum_univ_two] at ht
  have hE : outputPotential c p = e 0 * Real.log (e 0) + e 1 * Real.log (e 1) := by
    rw [outputPotential, hs, traceEntropy_spectralState, Fin.sum_univ_two]
  rw [hE]
  rcases omega_eigenvalues_closed c p hc hc1 hp hp1 0 with h | h
  · have h₀ : e 0 = (1-radius c p)/2 := h
    have h₁ : e 1 = (1+radius c p)/2 := by linarith
    rw [h₀, h₁]
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]
    rw [show 1-(1-radius c p)/2 = (1+radius c p)/2 by ring]
    ring
  · have h₀ : e 0 = (1+radius c p)/2 := h
    have h₁ : e 1 = (1-radius c p)/2 := by linarith
    rw [h₀, h₁]
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]
    rw [show 1-(1-radius c p)/2 = (1+radius c p)/2 by ring]
    ring

/-- Closed-domain scalar version of DRE32's tracial anchor, expressed using
the literal matrix-log entropy and no assumed output entropy formula. -/
theorem literal_output_entropy_lower (c p : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (1-c^2) * Real.binEntropy p ≤ -outputPotential c p := by
  rw [outputPotential_eq_neg_binEntropy c p hc hc1 hp hp1, neg_neg]
  exact binary_output_entropy_lower c p hc hc1 hp hp1


end C149.DRE32ScalarAnchor
