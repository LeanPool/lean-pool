/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.CurvaturePower.Extremals

/-!
# The least value

For `m < -1` the least value of the integral, among all the graphs over `[a, b]` with the slopes
`p₀` and `p₁` at the ends, is `(b - a)^(m+1) |slopeMap m p₁ - slopeMap m p₀|^(-m)`, and it is
attained: by a straight line if `p₀ = p₁`, by a curve of Euler otherwise.
-/

@[expose] public section

namespace CurvaturePower

open Real MeasureTheory Set

variable {a b : ℝ}

/-- The endpoint formula for `∫ rᵐ ds` over length `l` with slopes `p₀`, `p₁`.
It is a lower bound for all graphs when `m < -1`. -/
noncomputable def leastEnergy (m l p₀ p₁ : ℝ) : ℝ :=
  l ^ (m + 1) * |slopeMap m p₁ - slopeMap m p₀| ^ (-m)

/-- The straight line. -/
def Curve.line (a b y₀ p₀ : ℝ) : Curve a b where
  y x := y₀ + p₀ * (x - a)
  p _ := p₀
  q _ := 0
  dy x _ := by
    simpa using ((((hasDerivAt_id' x).sub_const a).const_mul p₀).const_add y₀).hasDerivWithinAt
  dp x _ := hasDerivWithinAt_const x _ p₀
  cq := continuousOn_const

/-- On a straight line the integral is nought for negative `m`. -/
theorem Curve.energy_line {m : ℝ} (hm : m < 0) (y₀ p₀ : ℝ) : energy m (line a b y₀ p₀) = 0 := by
  simp [energy, density, line, zero_rpow (neg_ne_zero.2 hm.ne)]

/-- The constant of Euler's curve, by the length and the end tangents. -/
theorem IsExtremal.mul_slopeMap_sub (hab : a ≤ b) {m A : ℝ} {γ : Curve a b}
    (h : IsExtremal m A γ) : A * (slopeMap m (γ.p b) - slopeMap m (γ.p a)) = b - a := by
  rw [← γ.integral_slopeRate hab, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
      rw [uIcc_of_le hab] at hx
      exact isExtremal_iff.1 h x hx]
  simp

/-- The value of the integral on Euler's curve, by the length and the end tangents. -/
theorem IsExtremal.energy_eq_leastEnergy (hab : a < b) {m A : ℝ} (hm : m ≠ 0) {γ : Curve a b}
    (h : IsExtremal m A γ) : energy m γ = leastEnergy m (b - a) (γ.p a) (γ.p b) := by
  have hl : 0 < b - a := sub_pos.2 hab
  have hA := abs_pos.2 (h.ne_zero hab.le)
  have e : |slopeMap m (γ.p b) - slopeMap m (γ.p a)| = (b - a) * |A|⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hA.ne', mul_comm, ← abs_mul, h.mul_slopeMap_sub hab.le,
      abs_of_pos hl]
  rw [h.energy_eq hab.le hm, leastEnergy, e, mul_rpow hl.le (inv_nonneg.2 hA.le),
    inv_rpow hA.le, rpow_neg hA.le, inv_inv, ← mul_assoc, ← rpow_add hl,
    show m + 1 + -m = 1 by ring, rpow_one, mul_comm]

/-- For negative `m`, the endpoint formula is attained with any slopes at the ends. -/
theorem exists_energy_eq_leastEnergy (hab : a < b) {m : ℝ} (hm : m < 0) (y₀ p₀ p₁ : ℝ) :
    ∃ γ : Curve a b, γ.y a = y₀ ∧ γ.p a = p₀ ∧ γ.p b = p₁ ∧
      energy m γ = leastEnergy m (b - a) p₀ p₁ := by
  rcases eq_or_ne p₀ p₁ with rfl | hp
  · refine ⟨.line a b y₀ p₀, by simp [Curve.line], rfl, rfl, ?_⟩
    rw [Curve.energy_line hm, leastEnergy, sub_self, abs_zero, zero_rpow (neg_ne_zero.2 hm.ne),
      mul_zero]
  · obtain ⟨γ, A, h, h1, h2, h3⟩ := exists_isExtremal hab m y₀ hp
    refine ⟨γ, h1, h2, h3, ?_⟩
    rw [h.energy_eq_leastEnergy hab hm.ne, h2, h3]

/-- For `m < -1` no graph with the same slopes at the ends has a smaller integral. -/
theorem leastEnergy_le_energy (hab : a < b) {m : ℝ} (hm : m < -1) (γ : Curve a b) :
    leastEnergy m (b - a) (γ.p a) (γ.p b) ≤ energy m γ := by
  have hm0 : m < 0 := by linarith
  rcases eq_or_ne (γ.p a) (γ.p b) with hp | hp
  · rw [leastEnergy, hp, sub_self, abs_zero, zero_rpow (neg_ne_zero.2 hm0.ne), mul_zero]
    exact intervalIntegral.integral_nonneg hab.le fun x _ ↦ density_nonneg _ _ _
  · obtain ⟨γ₀, A, h, -, h2, h3⟩ := exists_isExtremal hab m 0 hp
    rw [← h2, ← h3, ← h.energy_eq_leastEnergy hab hm0.ne]
    exact (h.minimum hab hm ⟨h2.symm, h3.symm⟩).1

end CurvaturePower
