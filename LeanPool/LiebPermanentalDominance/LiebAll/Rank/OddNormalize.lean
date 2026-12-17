/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.Spectator

/-! # Normalizing the one-cell comparison by the hook products -/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

private theorem realCancellation {p X B f₀ f₁ f₂ d₁ d₂ A P C q V E U : ℝ}
    (hp : 0 < p) (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hA : 0 < A) (hP : 0 < P) (hC : 0 < C) (hq : 0 < q)
    (hx : X * (f₀ / f₁) = d₁ * P) (hb : B * (f₀ / f₂) = d₂ * P)
    (h : p * p * (A*V*E / (d₂*C)) ≤ q * (p * (f₂/f₁) * (A*U / (d₁*q)))) :
    (p * X * V / (B*C)) * E ≤ U := by
  rw [(eq_div_iff (by positivity : f₀ / f₁ ≠ 0)).mpr hx,
      (eq_div_iff (by positivity : f₀ / f₂ ≠ 0)).mpr hb]
  field_simp at h ⊢
  linarith only [h]

theorem oddCancellation {p X B f₀ f₁ f₂ d₁ d₂ A P C q V E U : ℝ} {mX mB : ℂ}
    (hp : 0 < p) (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hA : 0 < A) (hP : 0 < P) (hC : 0 < C) (hq : 0 < q)
    (hx : (X : ℂ) * (f₀ / (f₁ : ℂ)) = d₁ * (P : ℂ))
    (hb : (B : ℂ) * (f₀ / (f₂ : ℂ)) = d₂ * (P : ℂ))
    (h : star (p : ℂ) * p * mB ≤ q * ((p : ℂ) * (f₂ / (f₁ : ℂ)) * mX))
    (hX : (d₁ : ℂ) * q * mX ≤ A * (U : ℂ))
    (hB : (d₂ : ℂ) * C * mB = A * (V : ℂ) * E) :
    (p * X * V / (B*C)) * E ≤ U := by
  apply realCancellation hp hf₀ hf₁ hf₂ hd₁ hd₂ hA hP hC hq
  · exact_mod_cast hx
  · exact_mod_cast hb
  have hx' : mX ≤ ((A*U/(d₁*q) : ℝ) : ℂ) := by
    have hz : (0 : ℂ) ≤ (((d₁*q)⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
    have h' := mul_le_mul_of_nonneg_left hX hz
    push_cast at h' ⊢
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (show d₁*q ≠ 0 by positivity)),
      one_mul, mul_comm, ← div_eq_mul_inv] at h'
    exact h'
  have hb' : mB = ((A*V*E/(d₂*C) : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff (by exact_mod_cast (show d₂*C ≠ 0 by positivity)), mul_comm]
    exact hB
  have hn : (0 : ℂ) ≤ (q : ℂ) := Complex.zero_le_real.mpr hq.le
  have hn' : (0 : ℂ) ≤ (p : ℂ) * (f₂ / (f₁ : ℂ)) := by
    exact_mod_cast (Complex.zero_le_real.mpr (by positivity : 0 ≤ p * (f₂/f₁)))
  rw [hb', Complex.star_def, Complex.conj_ofReal] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx' hn') hn)
  apply Complex.real_le_real.mp
  push_cast at h' ⊢
  exact h'

end Lieb.Durfee
