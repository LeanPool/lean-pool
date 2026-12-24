/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Theta
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Zeta

/-! # Supplying the prime number theorem input from the zeta estimate -/

@[expose] public section
noncomputable section
open Filter ErdosGRH

namespace Chowla.Ladder

theorem theta_of_zeta (hζ : ZetaNonvanishingRightOfHalf) : Theta := by
  obtain ⟨C, hC⟩ := chebyshev_psi_of_zeta hζ
  have ho := isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  have hp : 0 < 2 + |C| := by positivity
  have hs := ho.def (show 0 < (2 + |C|)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1, hs]
    with x hx hl h
  have hx' : 0 < x := by linarith
  have hl' : 0 < Real.log x := by linarith
  change ‖Real.log x ^ (6 : ℝ)‖ ≤ _ * ‖x ^ ((1 : ℝ) / 2)‖ at h
  rw [← Real.sqrt_eq_rpow, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  have h₁ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
  have h₂ : Real.log x ≤ Real.log x ^ 4 := le_self_pow₀ hl (by decide)
  have h₃ : |Chebyshev.theta x - x| ≤ (2+|C|) * Real.sqrt x * Real.log x ^ 4 := by
    calc
      _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
      _ ≤ 2 * Real.sqrt x * Real.log x ^ 4 + |C| * Real.sqrt x * Real.log x ^ 4 := by
        rw [abs_sub_comm (Chebyshev.theta x)]
        exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
          ((hC x (by linarith)).trans (by gcongr; exact le_abs_self _))
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2+|C|) * Real.sqrt x * Real.log x ^ 4 * Real.log x ^ 2 :=
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
    _ = (2+|C|) * Real.sqrt x * Real.log x ^ 6 := by ring
    _ ≤ (2+|C|) * Real.sqrt x * ((2+|C|)⁻¹ * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = x := by
      field_simp
      exact Real.sq_sqrt hx'.le

theorem theta_of_grh (h : GRH.DirichletLNonvanishingRightOfHalf) : Theta :=
  theta_of_zeta (zetaNonvanishing_of_GRH h)

end Chowla.Ladder
