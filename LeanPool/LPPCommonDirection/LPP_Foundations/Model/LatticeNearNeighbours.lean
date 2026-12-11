/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Int.Interval

/-! Exact l1 radius-two neighbors of a signed lattice site. -/

public section

namespace LPPDifferentiability

private def radiusTwoOffsets : Finset Lattice :=
  let coordinates := Finset.Icc (-2 : ℤ) 2
  (coordinates.product coordinates).filter
    fun d => d ≠ (0, 0) ∧ |d.1| + |d.2| ≤ 2

private theorem mem_radius_two_offsets (d : Lattice) :
    d ∈ radiusTwoOffsets ↔ d ≠ (0, 0) ∧
      |(d.1 : ℝ)| + |(d.2 : ℝ)| ≤ 2 := by
  have distanceCast : (↑(|d.1| + |d.2|) : ℝ) = |(d.1 : ℝ)| + |(d.2 : ℝ)| := by
    rw [Int.cast_add, Int.cast_abs, Int.cast_abs]
  have distanceBound : |d.1| + |d.2| ≤ 2 ↔ |(d.1 : ℝ)| + |(d.2 : ℝ)| ≤ 2 := by
    rw [← distanceCast, ← Int.cast_ofNat (R := ℝ) (n := 2), Int.cast_le]
  unfold radiusTwoOffsets
  dsimp only
  rw [Finset.mem_filter, ← distanceBound]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have firstBound : |d.1| ≤ 2 :=
    (le_add_of_nonneg_right (abs_nonneg d.2)).trans h.2
  have secondBound : |d.2| ≤ 2 :=
    (le_add_of_nonneg_left (abs_nonneg d.1)).trans h.2
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (abs_le.mp firstBound), Finset.mem_Icc.mpr (abs_le.mp secondBound)⟩

private theorem card_radius_two_offsets : radiusTwoOffsets.card = 12 := by
  -- Kernel reduction counts the points in the five-by-five box after filtering.
  decide

/-- Every signed lattice site has exactly twelve other sites at real l1-distance at most two. -/
theorem exists_lattice_l1_neighbors_card_eq_twelve (u : Lattice) :
    ∃ N : Finset Lattice,
      (∀ v : Lattice, v ∈ N ↔ v ≠ u ∧
        |(v.1 : ℝ) - (u.1 : ℝ)| + |(v.2 : ℝ) - (u.2 : ℝ)| ≤ 2) ∧
      N.card = 12 := by
  classical
  let N := radiusTwoOffsets.image (fun d : Lattice => u + d)
  have translate_injective : Function.Injective (fun d : Lattice => u + d) := by
    intro a b hab
    exact add_left_cancel hab
  refine ⟨N, ?_, ?_⟩
  · intro v
    change v ∈ radiusTwoOffsets.image (fun d : Lattice => u + d) ↔ _
    constructor
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨d, hd, hEq⟩
      subst v
      rcases (mem_radius_two_offsets d).mp hd with ⟨hdne, hdist⟩
      refine ⟨?_, ?_⟩
      · intro hu
        apply hdne
        apply add_left_cancel
        calc
          u + d = u := hu
          _ = u + (0, 0) := by simp
      · simpa using hdist
    · rintro ⟨hvne, hdist⟩
      have hdiff_ne : v - u ≠ (0, 0) := by
        intro hzero
        apply hvne
        calc
          v = (v - u) + u := by simp
          _ = (0, 0) + u := by rw [hzero]
          _ = u := by simp
      have hdiff_dist :
          |((v - u).1 : ℝ)| + |((v - u).2 : ℝ)| ≤ 2 := by
        simpa using hdist
      have hdiff_mem : v - u ∈ radiusTwoOffsets :=
        (mem_radius_two_offsets (v - u)).mpr ⟨hdiff_ne, hdiff_dist⟩
      apply Finset.mem_image.mpr
      refine ⟨v - u, hdiff_mem, ?_⟩
      calc
        u + (v - u) = (v - u) + u := add_comm _ _
        _ = v := sub_add_cancel _ _
  · change (radiusTwoOffsets.image (fun d : Lattice => u + d)).card = 12
    rw [Finset.card_image_of_injective _ translate_injective, card_radius_two_offsets]

end LPPDifferentiability

end
