/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Defs
public import Mathlib.Tactic.Lemma

/-!
# Definitions for Part B

The objects in Dobner's proof of Newman's conjecture: `Ξ`, `γξ`, `Lξ`, `Jξ`, `γt`, and `Ft`.
-/

@[expose] public section

open Complex

noncomputable section

namespace DBN

/-! ## The objects -/

/-- `Ξ_κ(s) = ξ_{−κ}(s)`, normalized so that `Ξ_κ((1+iz)/2) = 8 H_{−κ}(z)`. -/
def Ξ (κ : ℝ) (s : ℂ) : ℂ := 8 * H (-κ) (-I * (2 * s - 1))

/-- The gamma factor of ξ. -/
def γξ (s : ℂ) : ℂ := s * (s - 1) / 2 * Gammaℝ s

/-- The logarithmic derivative of the gamma factor. -/
def Lξ (s : ℂ) : ℂ := logDeriv γξ s

/-- Dobner's change of variables (with the exact logarithmic derivative). -/
def Jξ (κ : ℝ) (s : ℂ) : ℂ := s + ((κ / 2 : ℝ) : ℂ) * Lξ s

/-- The factor `γ_t`. -/
def γt (κ : ℝ) (s : ℂ) : ℂ := γξ s * cexp ((s - Jξ κ s) ^ 2 / (κ : ℂ))

/-- The deformed Dirichlet series `F_κ(s) = Σ_{n≥1} e^{−(κ/4) log² n} n^{−s}`. -/
def Ft (κ : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((Real.exp (-(κ / 4) * Real.log ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) * ((n : ℂ) + 1) ^ (-s)

lemma Ξ_eq_zero_iff (κ : ℝ) (ρ : ℂ) : Ξ κ ρ = 0 ↔ H (-κ) (-I * (2 * ρ - 1)) = 0 := by
  unfold Ξ
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · intro h
    rw [h, mul_zero]

lemma im_neg_I_mul (ρ : ℂ) : (-I * (2 * ρ - 1)).im = 1 - 2 * ρ.re := by
  simp [Complex.mul_im]

end DBN
