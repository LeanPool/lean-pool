/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GroundBranchTaylor

/-! Passing the resolvent eigenvalue expansion to the physical energy. -/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace C187

/-- Inverting a nonzero real branch preserves the quadratic remainder. -/
theorem HasQuadraticExpansion.inv_scalar {l : ℝ → ℝ} {l₀ l₁ : ℝ}
    (h : HasQuadraticExpansion l l₀ l₁) (h₀ : 0 < l₀) :
    HasQuadraticExpansion (fun g ↦ (l g)⁻¹) l₀⁻¹ (-(l₁ / l₀ ^ 2)) := by
  have h' : (fun g ↦ l g - l₀ - g • l₁) =O[𝓝 0] (fun g ↦ g ^ 2) := h
  obtain ⟨C, hC⟩ := h'.bound
  let M := |C| + |l₁|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsmall : ∀ᶠ g : ℝ in 𝓝 0, |g| < min 1 (l₀ / (2 * (M + 1))) := by
    have hRadius : 0 < min 1 (l₀ / (2 * (M + 1))) := by positivity
    exact Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hRadius) (by
      intro g hg
      change |g| < min 1 (l₀ / (2 * (M + 1)))
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hg)
  have h₀sq : 0 < l₀ ^ 2 := sq_pos_of_pos h₀
  unfold HasQuadraticExpansion
  refine IsBigO.of_bound (|C| / l₀ ^ 2 + 2 * M ^ 2 / l₀ ^ 3) ?_
  filter_upwards [hC, hsmall] with g hg hsmall'
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (sq_nonneg g)] at hg ⊢
  have hgC : |l g - l₀ - g * l₁| ≤ |C| * g ^ 2 :=
    hg.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
  have hdisp : |l g - l₀| ≤ M * |g| := by
    have hunit : |g| ≤ 1 := ((lt_min_iff.mp hsmall').1).le
    calc
      _ = |(l g - l₀ - g * l₁) + g * l₁| := by
        congr 1
        ring
      _ ≤ |l g - l₀ - g * l₁| + |g * l₁| := abs_add_le ..
      _ ≤ |C| * g ^ 2 + |g| * |l₁| := by
        rw [abs_mul]
        linarith only [hgC]
      _ ≤ M * |g| := by
        rw [← sq_abs g, pow_two, ← mul_assoc, mul_comm (|g|) (|l₁|), ← add_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg g)
        dsimp [M]
        linarith only [mul_le_of_le_one_right (abs_nonneg C) hunit]
  have hlower : l₀ / 2 ≤ l g := by
    have hg' := (lt_div_iff₀ (show 0 < 2 * (M + 1) by positivity)).mp
      (lt_min_iff.mp hsmall').2
    have hhalf : M * |g| < l₀ / 2 := by
      nlinarith only [hg', abs_nonneg g]
    have hgap := (abs_le.mp (hdisp.trans hhalf.le)).1
    linarith
  have hl : 0 < l g := (half_pos h₀).trans_le hlower
  have he :
      (l g)⁻¹ - l₀⁻¹ - g * -(l₁ / l₀ ^ 2) =
        -(l g - l₀ - g * l₁) / l₀ ^ 2 + (l g - l₀) ^ 2 / (l g * l₀ ^ 2) := by
    field_simp [hl.ne', h₀.ne']
    ring
  rw [he]
  have hsq : (l g - l₀) ^ 2 ≤ (M * |g|) ^ 2 := by
    rw [← sq_abs (l g - l₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdisp 2
  calc
    _ ≤ |-(l g - l₀ - g * l₁) / l₀ ^ 2| + |(l g - l₀) ^ 2 / (l g * l₀ ^ 2)| :=
      abs_add_le ..
    _ ≤ |C| / l₀ ^ 2 * g ^ 2 + (2 * M ^ 2 / l₀ ^ 3) * g ^ 2 := by
      rw [abs_div, abs_neg, abs_of_nonneg h₀sq.le,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos hl h₀sq).le)]
      apply add_le_add
      · rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hgC h₀sq.le
      · have hd : l₀ / 2 * l₀ ^ 2 ≤ l g * l₀ ^ 2 :=
          mul_le_mul_of_nonneg_right hlower h₀sq.le
        calc
          _ ≤ (M * |g|) ^ 2 / (l g * l₀ ^ 2) :=
            div_le_div_of_nonneg_right hsq (mul_pos hl h₀sq).le
          _ ≤ (M * |g|) ^ 2 / (l₀ / 2 * l₀ ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (half_pos h₀) h₀sq) hd
          _ = _ := by rw [mul_pow, sq_abs]; ring
    _ = _ := by ring

end C187
