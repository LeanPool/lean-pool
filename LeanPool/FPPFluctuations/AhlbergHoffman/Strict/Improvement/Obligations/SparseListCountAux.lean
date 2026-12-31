/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparseListCountAuxBasic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Helpers for `sparse_list_count`: the analytic bound

From `2 ^ (2ℓ) * (R + 2ℓ).choose (2ℓ)` (`SparseListCount.count_le`) to `(9 (R + 1) / ℓ) ^ (2ℓ)`
for `1 ≤ ℓ ≤ R + 1`, using `n.choose k ≤ (e n / k) ^ k` (from `n.choose k ≤ n ^ k / k!` and
`k ^ k / k! ≤ e ^ k`), `e < 3` and `R + 2ℓ ≤ 3 (R + 1)`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.SparseListCount

/-- `n.choose k ≤ (e n / k) ^ k` for `k ≥ 1`. -/
theorem choose_le_exp_pow (n k : ℕ) (hk : 0 < k) :
    ((n.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have h1 : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ hk'.le k
  have h3 : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k.factorial := by
    rwa [div_le_iff₀ hf] at h2
  rw [div_pow, mul_pow]
  refine h1.trans ?_
  rw [div_le_div_iff₀ hf (pow_pos hk' k)]
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
  calc (n : ℝ) ^ k * (k : ℝ) ^ k ≤ (n : ℝ) ^ k * (Real.exp 1 ^ k * k.factorial) :=
        mul_le_mul_of_nonneg_left h3 hn
    _ = Real.exp 1 ^ k * (n : ℝ) ^ k * k.factorial := by ring

/-- The count of `sparse_list_count` with the explicit constant `9`. -/
theorem bound (R ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ R + 1) :
    {l : List (ℤ × ℤ) | l.length = ℓ ∧
      (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
        (R : ℤ)}.Finite ∧
    (({l : List (ℤ × ℤ) | l.length = ℓ ∧
      (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
        (R : ℤ)}.ncard : ℕ) : ℝ) ≤ (9 * ((R : ℝ) + 1) / (ℓ : ℝ)) ^ (2 * ℓ) := by
  obtain ⟨hfin, hcard⟩ := count_le R ℓ
  refine ⟨hfin, ?_⟩
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast h1
  have hℓR : (ℓ : ℝ) ≤ R + 1 := by exact_mod_cast h2
  have hcast : (({l : List (ℤ × ℤ) | l.length = ℓ ∧
      (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
        (R : ℤ)}.ncard : ℕ) : ℝ) ≤ 2 ^ (2 * ℓ) * (((R + 2 * ℓ).choose (2 * ℓ) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hch := choose_le_exp_pow (R + 2 * ℓ) (2 * ℓ) (by omega)
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  refine hcast.trans ?_
  calc (2 : ℝ) ^ (2 * ℓ) * (((R + 2 * ℓ).choose (2 * ℓ) : ℕ) : ℝ)
      ≤ 2 ^ (2 * ℓ) * (Real.exp 1 * ((R + 2 * ℓ : ℕ) : ℝ) / ((2 * ℓ : ℕ) : ℝ)) ^ (2 * ℓ) :=
        mul_le_mul_of_nonneg_left hch (by positivity)
    _ = (Real.exp 1 * ((R : ℝ) + 2 * ℓ) / ℓ) ^ (2 * ℓ) := by
        rw [← mul_pow]
        congr 1
        push_cast
        field_simp
    _ ≤ (9 * ((R : ℝ) + 1) / (ℓ : ℝ)) ^ (2 * ℓ) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        refine div_le_div_of_nonneg_right ?_ hℓ.le
        have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        nlinarith

end AhlbergHoffman.Strict.Improvement.SparseListCount
