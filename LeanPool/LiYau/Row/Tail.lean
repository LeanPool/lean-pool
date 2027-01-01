/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.RevSD

/-! # Summability of the short-time annulus bounds with exponential weights -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section

theorem summable_linear_gaussian {a : ℝ} (p : 0 < a) (b c : ℝ) :
    Summable (fun n : ℕ => exp (b*n+c-((n:ℝ)-1)^2/a)) := by
  let M := c+b+1+a*(b+1)^2/4
  apply Summable.of_nonneg_of_le (fun n => (exp_pos _).le) _
    (summable_exp_neg_nat.mul_left (exp M))
  intro n
  rw [← exp_add]
  apply exp_le_exp.mpr
  rw [sub_le_comm,le_div_iff₀ p]
  unfold M
  nlinarith [sq_nonneg ((n:ℝ)-1-a*(b+1)/2)]

/-- The mass bound for one dyadic annulus, including its doubling volume factor. -/
def rowTail (c C : ℝ) (n : ℕ) := c^(n+2) * tailb c C n

theorem rowTail_sum {c : ℝ} (hc : 1 ≤ c) (C : ℝ) : Summable (rowTail c C) := by
  let w := 1+logb 2 c
  have p : 0 < 4*w := by
    unfold w
    have := logb_nonneg (b := 2) (by norm_num) hc
    positivity
  have j := ((summable_linear_gaussian p (log c) (2*log c)).mul_left C).add
    ((summable_linear_gaussian (by norm_num : (0:ℝ)<8) (3*log c) (4*log c)).mul_left (√(c^3)))
  apply j.congr
  intro n
  have e : c^(n+2) = exp (((n:ℝ)+2)*log c) := by
    rw [← show ((n+2:ℕ):ℝ) = (n:ℝ)+2 by push_cast;ring,exp_natCast_mul,exp_log (by linarith : 0 <
        c)]
  unfold rowTail tailb
  rw [e,mul_add (exp _),mul_left_comm (exp _) C (exp _),← exp_add,
    mul_left_comm (exp _) (√(c^3)) (exp _),← exp_add]
  unfold w
  congr 3 <;> ring

theorem rowTail_small {c C : ℝ} (hc : 1 ≤ c) (hC : 0 ≤ C) :
    ∃ n : ℕ, 2 ≤ n ∧ (∑' j : ℕ, ENNReal.ofReal (rowTail c C (j+n))) ≤ ENNReal.ofReal (1/4) := by
  obtain ⟨n,i,b⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((tendsto_sum_nat_add (rowTail c C)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))).exists
  refine ⟨n,i,?_⟩
  have j := (summable_nat_add_iff n).mpr (rowTail_sum hc C)
  unfold rowTail
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg
    (pow_nonneg (by linarith : 0 ≤ c) _) (tailb_nonneg hC _)) j]
  exact ENNReal.ofReal_le_ofReal (le_of_lt b)

end
end LiYau
