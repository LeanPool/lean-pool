/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Monomials

/-! The opening comparison with one additional input slope. -/

@[expose] public section

noncomputable section
open Finset
namespace Slopes.Projections

private lemma two_height {d : ℕ} {x : ℚ} (h : Represents [2] d d x) :
    ∃ a : ℤ, (a : ℚ) = x ∧ |a| ≤ (2 : ℤ) ^ d * (2 ^ (d + 1) - 1) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨∑ i ∈ range (d + 1), (2 : ℤ) ^ i * c [i], ?_, ?_⟩
  · rw [expand]
    simp [evaluate, indices, monoValue]
  · have bound (j : ℕ) (hj : j ≤ d + 1) :
        |∑ i ∈ range j, (2 : ℤ) ^ i * c [i]| ≤ (2 : ℤ) ^ d * (2 ^ j - 1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h' := hc [j] (mem_indices.mpr (by simp; omega))
        rw [sum_range_succ]
        refine (abs_add_le _ _).trans (add_le_add (d :=
          (2 : ℤ) ^ j * 2 ^ d) (ih (by omega)) ?_ |>.trans ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℤ) ^ j)]
          exact mul_le_mul_of_nonneg_left h' (by positivity)
        · rw [pow_succ]
          exact le_of_eq (by ring)
    exact bound _ le_rfl

private lemma over_one {r x : ℚ} {d : ℕ} (hx : Eval [r] d d x) :
    QuotientAt [r] x d := by
  have b := Total.eval_integer [r] d d (a := 1) (by
    rw [abs_one]; exact one_le_pow₀ (by decide : (1 : ℤ) ≤ 2))
  refine ⟨x, 1, eval_iff.mp hx, eval_iff.mp ?_, one_ne_zero, by simp⟩
  simpa using b

theorem relative_example (m : ℕ) (hm : 0 < m) :
    let s := (2 : ℚ) ^ (2 * m)
    2 < s - 1 ∧ LeastComplexity [2] s m ∧ LeastComplexity [s - 1] s 1 := by
  dsimp only
  refine ⟨?_, ⟨⟨hm, over_one ?_⟩, ?_⟩, ⟨⟨by decide, over_one ?_⟩, fun _ h ↦ h.1⟩⟩
  · have h := pow_le_pow_right₀ (by decide : (1 : ℚ) ≤ 2) (show 2 ≤ 2 * m by omega)
    norm_num at h
    linarith
  · rw [Eval]
    refine ⟨m + 1, fun i ↦ if i = m then (2 : ℚ) ^ m else 0, le_rfl, ?_, ?_⟩
    · intro i _
      rw [Eval]
      dsimp only
      split
      · exact ⟨2 ^ m, by rw [abs_of_nonneg (by positivity)], by simp⟩
      · exact ⟨0, by simp, by simp⟩
    · simp [mul_ite, two_mul, pow_add]
  · rintro d ⟨_, x, y, hx, hy, ny, e⟩
    obtain ⟨a, rfl, ha⟩ := two_height hx
    obtain ⟨b, rfl, _⟩ := two_height hy
    have h : (2 : ℤ) ^ (2 * m) * b = a := by exact_mod_cast (eq_div_iff ny).mp e
    have hb : (1 : ℤ) ≤ |b| := by
      have : b ≠ 0 := by exact_mod_cast ny
      have pos := abs_pos.mpr this
      omega
    by_contra! lt
    have a₁ : (2 : ℤ) ^ (2 * m) ≤ |a| := by
      rw [← h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℤ) ^ (2 * m))]
      exact le_mul_of_one_le_right (by positivity) hb
    have a₂ : (2 : ℤ) ^ d * (2 ^ (d + 1) - 1) < 2 ^ (d + (d + 1)) := by
      rw [pow_add (2 : ℤ) d (d + 1)]
      exact mul_lt_mul_of_pos_left (sub_lt_self _ (by decide : (0 : ℤ) < 1)) (by positivity)
    exact (not_lt_of_ge (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2)
      (show d + (d + 1) ≤ 2 * m by omega))) (lt_of_le_of_lt (a₁.trans ha) a₂)
  · rw [Eval]
    refine ⟨2, fun _ ↦ 1, le_rfl, fun i _ ↦ ?_, ?_⟩
    · rw [Eval]
      exact ⟨1, by norm_num, by simp⟩
    · simp [sum_range_succ]

end Slopes.Projections
