/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Superoscillation.GeneralProfile

/-! C19 superoscillation: GeneralCost estimates. -/

@[expose] public section

open Complex

namespace Superoscillation
noncomputable section

/-- Mean squared spectral weight of the generalized native band packet. -/
def generalPower (a : ℝ) (N : ℕ) : ℝ :=
  ∑ i : Fin (N + 1), ‖generalCoefficient a N i‖^2

/-- For an apparent frequency at or beyond the band edge, the two
prepared binomial magnitudes have nonnegative real bases. -/
theorem general_coefficient_norm {a : ℝ} (ha : 1 ≤ a)
    (N : ℕ) (i : Fin (N + 1)) :
    ‖generalCoefficient a N i‖ =
      ((1 + a) / 2)^i.val * ((a - 1) / 2)^(N - i.val) *
        (N.choose i.val : ℝ) := by
  have hp : 0 ≤ (1 + a) / 2 := by linarith
  have hq : (1 - a) / 2 ≤ 0 := by linarith
  have hpn : ‖((((1 + a) / 2 : ℝ) : ℂ))‖ = (1 + a) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  have hqn : ‖((((1 - a) / 2 : ℝ) : ℂ))‖ = (a - 1) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hq]
    ring
  have hchoose : ‖(N.choose i.val : ℂ)‖ = (N.choose i.val : ℝ) := by simp
  unfold generalCoefficient
  simp only [norm_mul, norm_pow, hpn, hqn, hchoose]

/-- The sum of absolute generalized spectral weights is exactly `a^N`.
The local amplitude at the origin is one, so this records cancellation
among the native legal harmonics. -/
theorem general_coefficient_norm_sum {a : ℝ} (ha : 1 ≤ a) (N : ℕ) :
    (∑ i : Fin (N + 1), ‖generalCoefficient a N i‖) = a^N := by
  simp_rw [general_coefficient_norm ha]
  have hbin := add_pow ((1 + a) / 2) ((a - 1) / 2) N
  rw [← Fin.sum_univ_eq_sum_range] at hbin
  calc
    (∑ i : Fin (N + 1),
      ((1 + a) / 2)^i.val * ((a - 1) / 2)^(N - i.val) *
        (N.choose i.val : ℝ)) =
      ((1 + a) / 2 + (a - 1) / 2)^N := hbin.symm
    _ = a^N := by congr 1; ring

/-- The largest prepared coefficient alone forces an exponential lower
bound on total mean intensity. This controls the price of the generalized
apparent frequency without using a measured detector output. -/
theorem general_power_lower {a : ℝ} (ha : 1 ≤ a) (N : ℕ) :
    ((1 + a) / 2)^(2*N) ≤ generalPower a N := by
  unfold generalPower
  let i : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have htop : ‖generalCoefficient a N i‖^2 =
      ((1 + a) / 2)^(2*N) := by
    rw [general_coefficient_norm ha]
    simp only [i, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, mul_one, ← pow_mul, Nat.mul_comm N 2]
  rw [← htop]
  exact Finset.single_le_sum
    (fun b _ => sq_nonneg ‖generalCoefficient a N b‖) (Finset.mem_univ i)

/-- The exact binomial absolute-weight sum gives an upper bound on the
same conserved native intensity. -/
theorem general_power_upper {a : ℝ} (ha : 1 ≤ a) (N : ℕ) :
    generalPower a N ≤ a^(2*N) := by
  let S := ∑ i : Fin (N + 1), ‖generalCoefficient a N i‖
  have hnonneg (i : Fin (N + 1)) :
      0 ≤ ‖generalCoefficient a N i‖ := norm_nonneg _
  have hsingle (i : Fin (N + 1)) :
      ‖generalCoefficient a N i‖ ≤ S :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hterm (i : Fin (N + 1)) :
      ‖generalCoefficient a N i‖^2 ≤
        ‖generalCoefficient a N i‖ * S := by
    nlinarith [hsingle i, hnonneg i]
  calc
    generalPower a N =
      ∑ i : Fin (N + 1), ‖generalCoefficient a N i‖^2 := rfl
    _ ≤ ∑ i : Fin (N + 1), ‖generalCoefficient a N i‖ * S :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = S^2 := by rw [← Finset.sum_mul]; ring
    _ = (a^N)^2 := by
      change (∑ i : Fin (N + 1), ‖generalCoefficient a N i‖)^2 = (a^N)^2
      rw [general_coefficient_norm_sum ha]
    _ = a^(2*N) := by rw [← pow_mul, Nat.mul_comm]

/-- Both sides of the preparation cost are explicit exponentials of order. -/
theorem general_power_sandwich {a : ℝ} (ha : 1 ≤ a) (N : ℕ) :
    ((1 + a) / 2)^(2*N) ≤ generalPower a N ∧
      generalPower a N ≤ a^(2*N) :=
  ⟨general_power_lower ha N, general_power_upper ha N⟩

/-- The generalized result specializes to the published twice-band-edge
preparation exactly, including its spectral intensity. -/
theorem general_power_two (N : ℕ) : generalPower 2 N = power N := by
  unfold generalPower power
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold generalCoefficient coefficient
  norm_num

end
end Superoscillation
