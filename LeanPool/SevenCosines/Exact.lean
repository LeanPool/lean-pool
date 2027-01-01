/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Special

/-! # Exact cardinality on the exceptional lines -/

@[expose] public section

namespace Sept
noncomputable section
theorem special_pairs_exact {a b : ℝ} (hab : a * b ≠ 0) (h : Special a b) :
    (pairs a b).encard = 26 := by
  obtain ⟨x, hx, hxy, h0, h1⟩ := witnesses (left_ne_zero_of_mul hab) (right_ne_zero_of_mul hab) h
  have H : (⋃ i : Fin 7, block a b (x i)) ⊆ pairs a b := by
    rw [pair_union]
    exact Set.iUnion_subset fun i ↦ Set.subset_iUnion₂_of_subset (x i) (hxy i) (Set.Subset.refl _)
  have D : Pairwise (fun i j ↦ Disjoint (block a b (x i)) (block a b (x j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    have e : 2 * (x i : ℂ) = 2 * (x j : ℂ) := hp.1.2.symm.trans hq.1.2
    exact hij (hx (Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e)))
  have hs : Set.range x = solutions a b := by
    have hc : (Set.range x).encard = 7 := by
      rw [← Set.image_univ, hx.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
      norm_num
    apply (Set.finite_range x).eq_of_subset_of_encard_le
    · exact Set.range_subset_iff.mpr hxy
    · rw [hc, special_exact hab h]
  have hp : pairs a b = ⋃ i, block a b (x i) := by
    apply Set.Subset.antisymm _ H
    rw [pair_union, ← hs]
    apply Set.iUnion₂_subset
    rintro t ⟨i, rfl⟩
    exact Set.subset_iUnion (fun i ↦ block a b (x i)) i
  rw [hp]
  rw [Set.encard_iUnion_of_finite (s := fun i ↦ block a b (x i)) D,
      finsum_eq_sum_of_fintype]
  have F (i : Fin 7) : (block a b (x i)).encard = if i = 0 then 2 else 4 := by
    rw [block, Set.encard_prod, fiber_card (hxy i).1, fiber_card (hxy i).2]
    by_cases hi : i = 0
    · subst i
      rcases h0 with h0|h0 <;> simp [h0.1, h0.2]
    · norm_num [hi, (h1 i hi).1, (h1 i hi).2]
  simp_rw [F]
  norm_num [Fin.sum_univ_succ]

theorem pair_bound {a b : ℝ} (hab : a * b ≠ 0) : (pairs a b).encard ≤ 36 := by
  apply (pairs_upper hab).trans
  calc
    _ ≤ 4 * (9 : ℕ∞) := by gcongr; exact realNine hab
    _ = 36 := by norm_num

end
end Sept
