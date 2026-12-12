/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Sqrt

/-!
# Gieseking’s constant and the mod-three character

Gieseking’s constant is a nonzero multiple of the absolutely convergent
mod-three character series evaluated at two.
-/

@[expose] public section

namespace SerieDoTres

/-- A regra do 3. -/
def chi3 (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- A série do caráter quadrático módulo 3 no ponto 2. -/
noncomputable def L3 : ℝ := ∑' n : ℕ, chi3 n / (n : ℝ) ^ 2

/-- A constante de Gieseking. -/
noncomputable def G : ℝ := 3 * √3 / 4 * L3

lemma abs_chi3 (n : ℕ) : |chi3 n| ≤ 1 := by
  unfold chi3; split_ifs <;> simp

/-- Dividing a bounded real sequence by the square of the index gives a summable series. -/
theorem summable_div_nat_sq_of_abs_le {f : ℕ → ℝ} (bound : ℝ)
    (hf : ∀ n, |f n| ≤ bound) : Summable (fun n : ℕ ↦ f n / (n : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left bound) ?_
  intro n
  have nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg nonneg, div_eq_mul_inv, one_div]
  exact mul_le_mul_of_nonneg_right (hf n) (inv_nonneg.mpr nonneg)

/-- A série converge (pelos termos, que não passam de 1/n²). -/
theorem L3_converge : Summable fun n : ℕ => chi3 n / (n : ℝ) ^ 2 :=
  summable_div_nat_sq_of_abs_le 1 abs_chi3

end SerieDoTres
