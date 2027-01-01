/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Superoscillation.Intensity

/-! C19 superoscillation: CostBounds estimates. -/

@[expose] public section

open Complex

namespace Superoscillation
noncomputable section


/-- The prepared binomial coefficients have a closed-form magnitude.
Their alternating complex signs are retained in the packet itself. -/
theorem coefficient_norm (N : ℕ) (i : Fin (N + 1)) :
    ‖coefficient N i‖ =
      (3 / 2 : ℝ) ^ i.val * (1 / 2 : ℝ) ^ (N - i.val) *
        (N.choose i.val : ℝ) := by
  unfold coefficient
  simp only [norm_mul, norm_pow]
  norm_num

/-- The total absolute spectral weight is exactly `2^N`. This is distinct
from the conserved squared intensity and exposes the destructive
interference needed for the locally amplified phase. -/
theorem coefficient_norm_sum (N : ℕ) :
    (∑ i : Fin (N + 1), ‖coefficient N i‖) = (2 : ℝ)^N := by
  simp_rw [coefficient_norm]
  have hbin := add_pow (3 / 2 : ℝ) (1 / 2 : ℝ) N
  rw [← Fin.sum_univ_eq_sum_range] at hbin
  calc
    (∑ i : Fin (N + 1),
      (3 / 2 : ℝ) ^ i.val * (1 / 2 : ℝ) ^ (N - i.val) *
        (N.choose i.val : ℝ)) =
      ((3 / 2 : ℝ) + 1 / 2)^N := hbin.symm
    _ = (2 : ℝ)^N := by norm_num

/-- The conserved spectral intensity is no larger than the square of the
absolute spectral weight. In particular its exponential growth is bracketed
between the existing lower bound and this exact binomial upper scale. -/
theorem power_upper (N : ℕ) : power N ≤ (4 : ℝ)^N := by
  let S := ∑ i : Fin (N + 1), ‖coefficient N i‖
  have hnonneg (i : Fin (N + 1)) : 0 ≤ ‖coefficient N i‖ := norm_nonneg _
  have hsingle (i : Fin (N + 1)) : ‖coefficient N i‖ ≤ S :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hterm (i : Fin (N + 1)) :
      ‖coefficient N i‖^2 ≤ ‖coefficient N i‖ * S := by
    nlinarith [hsingle i, hnonneg i]
  calc
    power N = ∑ i : Fin (N + 1), ‖coefficient N i‖^2 := rfl
    _ ≤ ∑ i : Fin (N + 1), ‖coefficient N i‖ * S :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = S^2 := by rw [← Finset.sum_mul]; ring
    _ = ((2 : ℝ)^N)^2 := by
      change (∑ i : Fin (N + 1), ‖coefficient N i‖)^2 = ((2 : ℝ)^N)^2
      rw [coefficient_norm_sum]
    _ = (4 : ℝ)^N := by rw [← pow_mul, mul_comm N 2, pow_mul]; norm_num

/-- The native mean intensity of either transverse channel is bounded
on both sides by explicit exponentials of the preparation order. -/
theorem power_exponential_sandwich (N : ℕ) :
    (3 / 2 : ℝ) ^ (2*N) ≤ power N ∧ power N ≤ (4 : ℝ)^N :=
  ⟨power_lower N, power_upper N⟩

end
end Superoscillation
