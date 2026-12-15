/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess

/-!
# The rescaling inequality

Source: Part V, Section 9.5. The same physical walk charged at the larger scale `D n` has tilt
`λ_{Dn} ≥ λ_n`, so
`Q_{Dn}(γ) = Q_n(γ) - (λ_{Dn} - λ_n) h(Δ)` with `Δ` the microscopic displacement of the portion: the
identity below, pathwise, and
`λ_n ≤ λ_{Dn}`. In the proof of Proposition 9.1 (`blockRoad`) the expected displacement of a new
period is `D n d₀` with
`h(d₀) = μ(d₀) > 0`, hence `E Q_{Dn} ≤ E Q_n = (D/b) β E V_0` (the displayed inequality Part V,
Section 9.5).
Generic rescaling identity.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- The scale dependence of the tilted forward excess: `λ_n ≤ λ_{D n}` and `Q_{Dn} = Q_n - (λ_{Dn} -
λ_n) h(Δ)` (Part V, Section 9.5).
-/
theorem forwardExcess_rescale (h : Plane →L[ℝ] ℝ) (n D : ℕ+) (ω : Config) (p : ParametrizedWalk) (a
  b : ℝ) :
    tilt n ≤ tilt (D * n) ∧
      forwardExcess h (D * n) ω p a b =
        forwardExcess h n ω p a b - (tilt (D * n) - tilt n) * h (walkPoint p b - walkPoint p a) :=
          by
  constructor
  · have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hD : (1 : ℝ) ≤ D := by exact_mod_cast (one_le : (1 : ℕ+) ≤ D)
    have hscale : (n : ℝ) ≤ (D * n : ℕ+) := by
      simpa only [PNat.mul_coe, Nat.cast_mul] using
        (le_mul_of_one_le_left hn.le hD)
    unfold tilt
    apply sub_le_sub_left
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hscale 2) (by norm_num)
  · unfold forwardExcess
    ring

end AhlbergHoffman.Strict.Improvement
