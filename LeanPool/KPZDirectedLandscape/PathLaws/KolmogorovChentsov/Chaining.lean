/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# KC-02: chain telescoping and dyadic scales

Interface of helper item KC-02.
-/

@[expose] public section

namespace PathLaws

open scoped ENNReal

/-- H11: telescoping along a chain that is eventually stationary at `u`. -/
theorem edist_le_tsum_of_chain {ι E : Type*} [PseudoEMetricSpace E] (f : ι → E)
    (c : ℕ → ι → ι) (u : ι) (W : ℕ → ℝ≥0∞)
    (hW : ∀ n, edist (f (c (n + 1) u)) (f (c n u)) ≤ W n)
    (hstat : ∃ N, ∀ n ≥ N, c n u = u) (m : ℕ) :
    edist (f u) (f (c m u)) ≤ ∑' k, W (m + k) := by
  obtain ⟨N, hN⟩ := hstat
  have hbound := edist_le_Ico_sum_edist (fun n => f (c n u)) (le_max_right N m)
  rw [hN (max N m) (le_max_left N m), edist_comm] at hbound
  refine hbound.trans ?_
  calc
    (∑ i ∈ Finset.Ico m (max N m), edist (f (c i u)) (f (c (i + 1) u)))
        ≤ ∑ i ∈ Finset.Ico m (max N m), W i := by
          apply Finset.sum_le_sum
          intro i hi
          rw [edist_comm]
          exact hW i
    _ = ∑ k ∈ Finset.range (max N m - m), W (m + k) := by
      rw [Finset.sum_Ico_eq_sum_range]
    _ ≤ ∑' k, W (m + k) := sum_le_tsum _

/-- H12: the dyadic scale of a positive real below `R`. -/
theorem exists_scale_of_pos_of_le {x R : ℝ} (hx : 0 < x) (hxR : x ≤ R) :
    ∃ n : ℕ, R / 2 ^ (n + 1) < x ∧ x ≤ R / 2 ^ n := by
  have hR : 0 < R := hx.trans_le hxR
  have hex : ∃ n : ℕ, R / 2 ^ (n + 1) < x := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx hR) (show (1 / 2 : ℝ) < 1 by norm_num)
    rw [div_pow, one_pow, lt_div_iff₀ hR] at hn
    refine ⟨n, lt_of_le_of_lt (b := R / 2 ^ n) ?_ ?_⟩
    · apply div_le_div_of_nonneg_left hR.le (pow_pos (by norm_num) n)
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
    · simpa only [div_eq_mul_inv, one_mul, mul_comm] using hn
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero => simpa only [h, pow_zero, div_one] using hxR
  | succ n =>
    have hn := Nat.find_min hex (show n < Nat.find hex by omega)
    exact le_of_not_gt hn

end PathLaws

end
