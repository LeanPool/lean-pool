/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.ArrayCount
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.LowerSupport2

/-! Lift a weighted sum over terminal rows to a sum on interlacing arrays.
The fiber at a terminal row is bounded by the rectangle whose width is
the sum of the terminal offsets. -/

@[expose] public section

open Set
open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The nonnegative offsets of the terminal coordinates from the floor. -/
def arrayTailTopOffsets {N : ℕ} (L : ℤ) (A : ParticleArray N) (j : Fin N) : ℕ :=
  (arrayTop A j - L).toNat

open Classical in
theorem arrayTail_top_eq_floor_add_offset {N : ℕ} (L : ℤ) (A : ParticleArray N)
    (j : Fin N) (hj : L ≤ arrayTop A j) :
    arrayTop A j = L + (arrayTailTopOffsets L A j : ℤ) := by
  unfold arrayTailTopOffsets
  omega

open Classical in
private noncomputable def arrayTailOffsetRectangle {N : ℕ} (L : ℤ) (m : Fin N → ℕ) :
    Finset (ParticleArray N) :=
  rectangleArrays N L (L + (↑(∑ j, m j : ℕ) : ℤ))

open Classical in
private theorem arrayTail_mem_offset_rectangle {N : ℕ} {L : ℤ} {A : ParticleArray N}
    (hA : arrayInterlaces A) (hf : ∀ j, L ≤ arrayTop A j) :
    A ∈ arrayTailOffsetRectangle L (arrayTailTopOffsets L A) := by
  apply array_mem_rectangle_of_top_bounds hA
  intro j
  refine ⟨hf j, ?_⟩
  have hn : arrayTailTopOffsets L A j ≤ ∑ i, arrayTailTopOffsets L A i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hz : (arrayTailTopOffsets L A j : ℤ) ≤ (↑(∑ i, arrayTailTopOffsets L A i : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hn
  calc
    arrayTop A j = L + (arrayTailTopOffsets L A j : ℤ) :=
      arrayTail_top_eq_floor_add_offset L A j (hf j)
    _ ≤ _ := add_le_add_right hz L

open Classical in
private theorem summable_arrayTail_offset_rectangles {N : ℕ} (L : ℤ) (f : (Fin N → ℕ) → ℝ)
    (hf : ∀ m, 0 ≤ f m)
    (hs : Summable (fun m : Fin N → ℕ =>
      (1 + (↑(∑ j, m j : ℕ) : ℝ)) ^ (∑ n : Fin N, (n.val + 1)) * f m)) :
    Summable (fun p : (Σ m : Fin N → ℕ, {B // B ∈ arrayTailOffsetRectangle L m}) => f p.1) := by
  apply (summable_sigma_of_nonneg (fun p => hf p.1)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_coe, arrayTailOffsetRectangle, card_rectangleArrays_add_nat, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, add_comm] using hs

open Classical in
private def arrayTailInterlacingFloor {N : ℕ} (L : ℤ) : Set (ParticleArray N) :=
  {A | arrayInterlaces A ∧ ∀ j, L ≤ arrayTop A j}

open Classical in
private def arrayTailOffsetEmbedding {N : ℕ} (L : ℤ) :
    arrayTailInterlacingFloor (N := N) L ↪
      (Σ m : Fin N → ℕ, {B // B ∈ arrayTailOffsetRectangle L m}) where
  toFun A :=
    ⟨arrayTailTopOffsets L A.val, ⟨A.val, arrayTail_mem_offset_rectangle A.prop.1 A.prop.2⟩⟩
  inj' := by
    intro A B h
    exact Subtype.ext (congrArg
      (fun p : (Σ m, {B // B ∈ arrayTailOffsetRectangle L m}) => p.2.val) h)

open Classical in
/-- The restricted triangle series is summable if the series over terminal
offsets absorbs the polynomial count of all intermediate coordinates. -/
theorem summable_arrayTail_of_top_offsets {N : ℕ} (L : ℤ) (f : (Fin N → ℕ) → ℝ)
    (hf : ∀ m, 0 ≤ f m)
    (hs : Summable (fun m : Fin N → ℕ =>
      (1 + (↑(∑ j, m j : ℕ) : ℝ)) ^ (∑ n : Fin N, (n.val + 1)) * f m)) :
    Summable (fun A : ParticleArray N =>
      if arrayInterlaces A ∧ (∀ j, L ≤ arrayTop A j) then f (arrayTailTopOffsets L A) else 0) := by
  let w (A : ParticleArray N) := f (arrayTailTopOffsets L A)
  have ht := summable_arrayTail_offset_rectangles L f hf hs
  have hr : Summable (fun A : arrayTailInterlacingFloor (N := N) L => w A.val) :=
    ht.comp_injective (arrayTailOffsetEmbedding L).injective
  have hi := (summable_subtype_iff_indicator (s := arrayTailInterlacingFloor (N := N) L)
    (f := w)).mp hr
  apply hi.congr
  intro A
  by_cases hA : arrayInterlaces A ∧ ∀ j, L ≤ arrayTop A j
  · rw [Set.indicator_of_mem (show A ∈ arrayTailInterlacingFloor L from hA), ite_eq_left hA]
  · rw [Set.indicator_of_notMem (show A ∉ arrayTailInterlacingFloor L from hA), ite_eq_right hA]

end KPZDirectedLandscape.TASEP
