/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Goemans–Williamson constant

* `Real.goemansWilliamson`: the Goemans–Williamson constant
  `α_GW = min_{0 < θ ≤ π} (2/π) θ/(1 - cos θ)`, about `0.87856`, attained near `θ ≈ 2.331`.
* `Real.goemansWilliamson_mul_le_arccos`: `arccos t / π ≥ α_GW (1 - t)/2` for `-1 ≤ t ≤ 1`, at
  `θ = arccos t`, by the definition.
* `Real.le_goemansWilliamson`: `α_GW ≥ 0.878`, from `arccos t / π ≥ 0.878 (1 - t)/2`.

## Proof sketch of `0.878`

* For `0 ≤ t`, Jordan's inequality `2/π · arcsin t ≤ t` gives `arccos t / π ≥ (1 - t)/2`.
* For `t ≤ 0`, write `arccos t = π - u` with `u = arccos (-t) ∈ [0, π/2]` and `cos u = -t`. The
  half-angle formula and `sin x ≥ x - x³/6` give `cos u ≤ 1 - u²/2 + u⁴/24`, and with `π > 3.1415`
  the claim reduces to a quartic polynomial inequality on `[0, 2]`, whose minimum (about `0.0009`,
  near `u ≈ 0.8155`) is certified by `nlinarith` around that point.
-/

@[expose] public section

namespace Real

/-- `cos u ≤ 1 - u²/2 + u⁴/24` for `0 ≤ u ≤ 2`, from `cos u = 1 - 2 sin² (u/2)` and
`sin x ≥ x - x³/6`. -/
private lemma cos_le_taylor_four {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 2) :
    cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have hs := sin_ge_sub_cube (x := u / 2) (by linarith)
  have hc : cos u = cos (u / 2) ^ 2 - sin (u / 2) ^ 2 := by
    rw [← cos_two_mul', show 2 * (u / 2) = u by ring]
  have hsc := sin_sq_add_cos_sq (u / 2)
  have hv : 0 ≤ u / 2 - (u / 2) ^ 3 / 6 := by
    nlinarith [mul_nonneg h0 (by nlinarith : (0 : ℝ) ≤ 24 - u ^ 2)]
  nlinarith [mul_le_mul hs hs hv (hv.trans hs), pow_nonneg h0 6]

/-- The polynomial inequality behind `α_GW ≥ 0.878` for `t ≤ 0`, with `3.1415` for `π`; its
minimum on `[0, 2]` is about `0.0009`, near `u ≈ 0.8155`. -/
private lemma goemans_williamson_poly {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 2) :
    u ≤ 31415 / 10000 * (1 - 439 / 1000 * (2 - u ^ 2 / 2 + u ^ 4 / 24)) := by
  have h2 := sub_nonneg.2 h1
  nlinarith [mul_nonneg (mul_nonneg h0 h2) (sq_nonneg (u - 8155 / 10000)),
    mul_nonneg h0 (sq_nonneg (u - 8155 / 10000)), mul_nonneg h2 (sq_nonneg (u - 8155 / 10000))]

/-- `arccos t / π ≥ 0.878 (1 - t) / 2` for `-1 ≤ t ≤ 1`. -/
private theorem mul_one_sub_le_arccos_div_pi {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) :
    878 / 1000 * ((1 - t) / 2) ≤ arccos t / π := by
  rw [le_div_iff₀ pi_pos]
  rcases le_total 0 t with h0 | h0
  · have hs := mul_le_sin (arcsin_nonneg.2 h0) (arcsin_le_pi_div_two t)
    rw [sin_arcsin ht ht', div_mul_eq_mul_div, div_le_iff₀ pi_pos] at hs
    rw [arccos_eq_pi_div_two_sub_arcsin]
    nlinarith [pi_pos]
  · set u := arccos (-t) with hu
    have hu0 : 0 ≤ u := arccos_nonneg _
    have hu2 : u ≤ 2 := by linarith [arccos_le_pi_div_two.2 (neg_nonneg.2 h0), pi_le_four]
    have ht : t = -cos u := by rw [cos_arccos (by linarith) (by linarith), neg_neg]
    have hP := goemans_williamson_poly hu0 hu2
    have hP0 : 0 ≤ 1 - 439 / 1000 * (2 - u ^ 2 / 2 + u ^ 4 / 24) := by linarith
    rw [show arccos t = π - u by rw [hu, arccos_neg, sub_sub_cancel], ht]
    linarith [mul_le_mul_of_nonneg_left (cos_le_taylor_four hu0 hu2) pi_pos.le,
      mul_le_mul_of_nonneg_right pi_gt_d4.le hP0]

/-- **The Goemans–Williamson constant** `α_GW = min_{0 < θ ≤ π} (2/π) θ/(1 - cos θ) ≈ 0.87856`. -/
noncomputable def goemansWilliamson : ℝ := ⨅ θ : Set.Ioc 0 π, 2 / π * ((θ : ℝ) / (1 - cos θ))

private lemma bddBelow_goemansWilliamson :
    BddBelow (Set.range fun θ : Set.Ioc 0 π ↦ 2 / π * ((θ : ℝ) / (1 - cos θ))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact mul_nonneg (div_nonneg zero_le_two pi_pos.le)
    (div_nonneg θ.property.1.le (sub_nonneg.2 (cos_le_one _)))

/-- **The Goemans–Williamson inequality** `arccos t / π ≥ α_GW (1 - t)/2` for `-1 ≤ t ≤ 1`. -/
theorem goemansWilliamson_mul_le_arccos {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) :
    goemansWilliamson * ((1 - t) / 2) ≤ arccos t / π := by
  rcases ht'.lt_or_eq with h | rfl
  · have hθ0 : 0 < arccos t := arccos_pos.2 h
    have hle := ciInf_le bddBelow_goemansWilliamson
      (⟨arccos t, hθ0, arccos_le_pi t⟩ : Set.Ioc 0 π)
    simp only [cos_arccos ht ht'] at hle
    have h1 : 0 < 1 - t := by linarith
    calc goemansWilliamson * ((1 - t) / 2)
        ≤ 2 / π * (arccos t / (1 - t)) * ((1 - t) / 2) :=
          mul_le_mul_of_nonneg_right hle (by linarith)
      _ = arccos t / π := by field_simp
  · simp [arccos_one]

/-- `α_GW ≥ 0.878`. -/
theorem le_goemansWilliamson : 878 / 1000 ≤ goemansWilliamson := by
  have : Nonempty (Set.Ioc 0 π) := ⟨⟨π, pi_pos, le_rfl⟩⟩
  refine le_ciInf fun ⟨θ, h0, hπ⟩ ↦ ?_
  have hc : cos θ < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ h0
  have h := mul_one_sub_le_arccos_div_pi (neg_one_le_cos θ) (cos_le_one θ)
  rw [arccos_cos h0.le hπ] at h
  have h1 : 0 < 1 - cos θ := by linarith
  rw [show 2 / π * (θ / (1 - cos θ)) = θ / π / ((1 - cos θ) / 2) by field_simp,
    le_div_iff₀ (by linarith)]
  exact h

end Real
