/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.Scales

/-!
# The failure bound of one step in real numbers

The number of grid cells is `O(e^ℓ)` with `e^{-ℓ} = t - s` (`gridN_add_two_le`), so the explicit
bound of `exists_step_coupling` is at most `(t - s) + 3 k² q`, where `q` bounds the branching
failure (`step_bound_le`).
-/

public section

open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

/-- The number of grid cells is at most of order `r⁻¹ = e^ℓ`. -/
theorem gridN_add_two_le {k : ℕ} {ℓ c A θ : ℝ} {y : Fin k → ℝ} (hs : ScaleOK ℓ c A θ y)
    (hc : c ^ 3 = Real.exp (-ℓ)) : (gridN ℓ c : ℝ) + 2 ≤ 4 * Real.exp ℓ := by
  have h0 := hs.hℓ0
  have hℓ := hs.hℓ
  have hc0 := hs.hc
  have hE : Real.exp ℓ = 1 / c ^ 3 := by rw [hc, Real.exp_neg, one_div, inv_inv]
  have h1 : 2 * (ℓ ^ 2 + 1) / gridG ℓ c ≤ Real.exp ℓ := by
    rw [hE, div_le_div_iff₀ hs.hg (pow_pos hc0 3)]
    unfold gridG
    have h2 : 16 * (ℓ ^ 2 + 1) ≤ ℓ ^ 10 := by
      have h3 : ℓ ^ 4 ≤ ℓ ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h4 : 90000 ≤ ℓ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ℓ)]
    have h5 : c ^ 3 ≤ c ^ 2 := pow_le_pow_of_le_one hc0.le hs.hc1 (by norm_num)
    have h6 : 16 * (ℓ ^ 2 + 1) * c ^ 3 ≤ ℓ ^ 10 * c ^ 2 :=
      mul_le_mul h2 h5 (by positivity) (by positivity)
    linarith
  have h2 : (gridN ℓ c : ℝ) < 2 * (ℓ ^ 2 + 1) / gridG ℓ c + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) hs.hg.le)
  have h3 : 1 ≤ Real.exp ℓ := Real.one_le_exp h0.le
  linarith

/-- The explicit failure bound of one step, in real numbers. -/
theorem step_bound_le {k : ℕ} {ℓ c A θ C₀ δ₀ q : ℝ} {y : Fin k → ℝ} (hs : ScaleOK ℓ c A θ y)
    (hc : c ^ 3 = Real.exp (-ℓ)) (hC₀ : 0 < C₀) (hq : 0 ≤ q) {p₀ : ℝ≥0∞}
    (hp : p₀ ≤ ENNReal.ofReal (C₀ * Real.exp (-δ₀ * ℓ ^ ((3 : ℝ) / 2))))
    (hlarge : (k + 1) * (48 + 20 * C₀) * Real.exp ℓ *
      (Real.exp (-ℓ ^ 2) + Real.exp (-δ₀ * ℓ ^ ((3 : ℝ) / 2))) ≤ Real.exp (-ℓ)) :
    3 * (k * ((gridN ℓ c + 1) * ENNReal.ofReal (4 * Real.exp (-ℓ ^ 2)) + p₀) +
        k * (k * ENNReal.ofReal q)) + 2 * ((k + 1) * ((gridN ℓ c + 2) * p₀)) ≤
      ENNReal.ofReal (Real.exp (-ℓ) + 3 * k ^ 2 * q) := by
  have hN := gridN_add_two_le hs hc
  set N := gridN ℓ c
  set E₁ := Real.exp (-ℓ ^ 2)
  set E₂ := Real.exp (-δ₀ * ℓ ^ ((3 : ℝ) / 2))
  have hE₁ : 0 < E₁ := Real.exp_pos _
  have hE₂ : 0 < E₂ := Real.exp_pos _
  have hE : 1 ≤ Real.exp ℓ := Real.one_le_exp hs.hℓ0.le
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ENNReal.ofReal (3 * (k * ((N + 1) * u + v) + k * (k * q)) + 2 * ((k + 1) * ((N + 2) * v))) =
        3 * (k * ((N + 1) * ENNReal.ofReal u + ENNReal.ofReal v) + k * (k * ENNReal.ofReal q)) +
          2 * ((k + 1) * ((N + 2) * ENNReal.ofReal v)) := by
    intro u v hu hv
    have hn : ∀ n : ℕ, ENNReal.ofReal (n : ℝ) = n := ENNReal.ofReal_natCast
    have h1 : ENNReal.ofReal ((N : ℝ) + 1) = N + 1 := by exact_mod_cast hn (N + 1)
    have h2 : ENNReal.ofReal ((N : ℝ) + 2) = N + 2 := by exact_mod_cast hn (N + 2)
    have h3 : ENNReal.ofReal ((k : ℝ) + 1) = k + 1 := by exact_mod_cast hn (k + 1)
    have h4 : ENNReal.ofReal 3 = 3 := by exact_mod_cast hn 3
    have h5 : ENNReal.ofReal 2 = 2 := by exact_mod_cast hn 2
    have hN1 : (0 : ℝ) ≤ N + 1 := by linarith
    have hN2 : (0 : ℝ) ≤ N + 2 := by linarith
    have hk1 : (0 : ℝ) ≤ k + 1 := by linarith
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 3) (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hk, ENNReal.ofReal_add (by positivity) hv, ENNReal.ofReal_mul hN1,
      ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hk, ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_mul hk1, ENNReal.ofReal_mul hN2, hn, h1, h2, h3, h4, h5]
  refine (by gcongr : _ ≤ _).trans
    ((e (4 * E₁) (C₀ * E₂) (by positivity) (by positivity)).symm.le.trans
      (ENNReal.ofReal_le_ofReal ?_))
  refine le_trans ?_ (add_le_add hlarge le_rfl)
  have a1 : (N + 1) * (4 * E₁) ≤ 4 * Real.exp ℓ * (4 * E₁) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have a2 : C₀ * E₂ ≤ 4 * Real.exp ℓ * (C₀ * E₂) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have a3 : (N + 2) * (C₀ * E₂) ≤ 4 * Real.exp ℓ * (C₀ * E₂) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have b1 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hk
  have b2 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ k + 1)
  have c1 : 0 ≤ Real.exp ℓ * E₁ := by positivity
  have c2 : 0 ≤ Real.exp ℓ * (C₀ * E₂) := by positivity
  have c3 : 0 ≤ k * (Real.exp ℓ * (C₀ * E₂)) := by positivity
  have c4 : 0 ≤ (k + 1) * (C₀ * (Real.exp ℓ * E₁)) := by positivity
  have c5 : 0 ≤ (k + 1) * (Real.exp ℓ * E₂) := by positivity
  nlinarith

end KPZIdentification.DZ.Coupling

end
