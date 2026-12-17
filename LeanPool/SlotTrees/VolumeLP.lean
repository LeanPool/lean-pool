/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Bins

/-! # The volume lower bound and its equality case for either packing LP -/

@[expose] public section

namespace SlotTree.Bins
open Finset
noncomputable section
variable {I B : Type} [Fintype I] [Fintype B] {C : ℕ} {w : I → ℕ}
    {M : Model} {p : B → I → ℕ} {x : B → ℝ}

/-- The total volume is the weighted sum of the pattern loads. -/
theorem sum_loads (w : I → ℕ) (demand : ∀ i, ∑ b, x b * (p b i : ℝ) = 1) :
    (∑ b, x b * (↑(∑ i, p b i * w i : ℕ) : ℝ)) = ↑(∑ i, w i : ℕ) := by
  simp only [Nat.cast_sum, Nat.cast_mul, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, demand i, one_mul]

/-- No cardinality condition on patterns or restriction on the sizes. -/
theorem volume_bound {z : ℝ} (hz : z ∈ Costs M C w) :
    (↑(∑ i, w i : ℕ) : ℝ) ≤ z * C := by
  obtain ⟨B, hB, p, x, h, hx, demand, rfl⟩ := hz
  rw [← sum_loads w demand, sum_mul]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (h b).1) (hx b)

/-- A legal exact-demand solution has cost equal to the volume iff
every column of positive weight is full. Zero-weight columns do not matter. -/
theorem full_iff_volume (pos : 0 < C) (h : ∀ b, Allowed M C w (p b))
    (hx : ∀ b, 0 ≤ x b) (demand : ∀ i, ∑ b, x b * (p b i : ℝ) = 1) :
    (∀ b, 0 < x b → (∑ i, p b i * w i) = C) ↔
      (∑ b, x b) = ↑(∑ i, w i : ℕ) / (C : ℝ) := by
  rw [eq_div_iff (show (C : ℝ) ≠ 0 by exact_mod_cast pos.ne'), ← sum_loads w demand,
    sum_mul, eq_comm]
  have le (b : B) (_ : b ∈ univ) :
      x b * (↑(∑ i, p b i * w i : ℕ) : ℝ) ≤ x b * C :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (h b).1) (hx b)
  rw [sum_eq_sum_iff_of_le le]
  constructor
  · intro full b _
    rcases (hx b).eq_or_lt with e|e
    · simp [← e]
    · rw [full b e]
  · intro eq b hb
    exact_mod_cast mul_left_cancel₀ hb.ne' (eq b (mem_univ _))

theorem full_optimal (pos : 0 < C) (h : ∀ b, Allowed M C w (p b))
    (hx : ∀ b, 0 ≤ x b) (demand : ∀ i, ∑ b, x b * (p b i : ℝ) = 1)
    (full : ∀ b, 0 < x b → (∑ i, p b i * w i) = C) :
    IsLeast (Costs M C w) (↑(∑ i, w i : ℕ) / (C : ℝ)) := by
  refine ⟨⟨B, inferInstance, p, x, h, hx, demand, (full_iff_volume pos h hx demand).mp full⟩, ?_⟩
  intro z hz
  exact (div_le_iff₀ (by exact_mod_cast pos : (0 : ℝ) < C)).mpr (volume_bound hz)

end
end SlotTree.Bins
