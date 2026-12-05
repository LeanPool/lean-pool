/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.RegAsymp.FrequencyProductMoment
public import LeanPool.WaveTurbulence.Frozen.Defs.Mom

/-! # Paying root derivatives and the NT modulation loss with fixed leaf moments -/

public section
namespace WaveTurbulence.RegAsymp

/-- J root derivatives and the one NT frequency moment use order J+1 at
each individual leaf, independently of the number of leaves. -/
theorem root_frequency_moment_mul_le_product {ι : Type} [Fintype ι] {d : ℕ}
    (v : ι → Mom d) (J : ℕ) :
    (1+‖∑ i, v i‖)^J*(1+∑ i, ‖v i‖) ≤ ∏ i, (1+‖v i‖)^(J+1) := by
  have hn : ‖∑ i, v i‖ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
  have ha : 1+‖∑ i, v i‖ ≤ 1+∑ i, ‖v i‖ := by linarith only [hn]
  have hp := one_add_sum_le_prod_one_add Finset.univ (fun i => ‖v i‖)
    (fun i _ => norm_nonneg (v i))
  have hsum : 0 ≤ 1 + ∑ i, ‖v i‖ :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hnorm : 0 ≤ 1 + ‖∑ i, v i‖ := add_nonneg zero_le_one (norm_nonneg _)
  calc
    _ ≤ (1+∑ i, ‖v i‖)^J*(1+∑ i, ‖v i‖) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnorm ha J) hsum
    _ = (1+∑ i, ‖v i‖)^(J+1) := (pow_succ _ _).symm
    _ ≤ (∏ i, (1+‖v i‖))^(J+1) := pow_le_pow_left₀ hsum hp _
    _ = _ := by rw [Finset.prod_pow]

end WaveTurbulence.RegAsymp
