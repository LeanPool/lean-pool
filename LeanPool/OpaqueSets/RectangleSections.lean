/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.ConvexSurface
public import LeanPool.OpaqueSets.PrismCost
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex

/-! Rectifiability of finite-length plane sections of unions of rectangular faces. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory
open scoped ENNReal

theorem rectifiable_empty_set (k d : ℕ) : Rectifiable k (∅ : Set (Space d)) := by
  refine ⟨MeasurableSet.empty.nullMeasurableSet, fun _ => ∅, fun _ _ => 0,?_, by simp⟩
  intro n
  exact ⟨0, fun _ h => False.elim h⟩

/-- Countable unions preserve rectifiability with the completed Hausdorff measure. -/
theorem Rectifiable.iUnion {k d : ℕ} {ι : Type*} [Countable ι]
    {F : ι → Set (Space d)} (hF : ∀ i, Rectifiable k (F i)) : Rectifiable k (⋃ i, F i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let := h
    simpa using rectifiable_empty_set k d
  | inr h =>
    let := h
    obtain ⟨g, hg⟩ := exists_surjective_nat (ι × ℕ)
    choose D f hL hnull using (fun i => (hF i).2)
    refine ⟨NullMeasurableSet.iUnion (fun i => (hF i).1),
      fun n => D (g n).1 (g n).2, fun n => f (g n).1 (g n).2,
      fun n => hL (g n).1 (g n).2,?_⟩
    apply measure_mono_null _ (measure_iUnion_null hnull)
    rintro x ⟨hx, hnot⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨i, hi,?_⟩
    intro hcov
    obtain ⟨n, hn⟩ := mem_iUnion.mp hcov
    obtain ⟨j, hj⟩ := hg (i, n)
    exact hnot (mem_iUnion.mpr ⟨j, by simpa [hj] using hn⟩)

/-- A planar set of finite normalized 1-dimensional measure has empty interior. -/
theorem interior_empty_of_finite_length {S : Set (Space 2)} (hfin : hmeasure 1 S ≠ ∞) :
    interior S = ∅ := by
  have hzero := (Measure.euclideanHausdorffMeasure_zero_or_top
    (show (1 : ℕ) < 2 by decide) S).resolve_right hfin
  have hvol : volume S = 0 := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    exact hzero
  by_contra h
  have hpos := isOpen_interior.measure_pos (volume : Measure (Space 2))
    (nonempty_iff_ne_empty.mpr h)
  exact (hpos.trans_le (measure_mono interior_subset)).ne' hvol

theorem coordinateRectangle_convex {k : ℕ} (w : Fin k → ℝ) : Convex ℝ (coordinateRectangle w) := by
  intro x hx y hy a b ha hb hab i
  change |a * x i + b * y i| ≤ w i
  calc
    _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * w i + b * w i := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = w i := by rw [← add_mul, hab, one_mul]

/-- A finite-length plane slice of a compact convex set is its own frontier. -/
theorem rectifiable_plane_section_of_compact_convex {d : ℕ} {S : Set (Space d)}
    (hS : IsCompact S) (hc : Convex ℝ S) (e : Space 2 →ᵃⁱ[ℝ] Space d)
    (hfin : hmeasure 1 (e ⁻¹' S) ≠ ∞) : Rectifiable 1 (e ⁻¹' S) := by
  rcases (e ⁻¹' S).eq_empty_or_nonempty with he | hn
  · rw [he]
    exact rectifiable_empty_set 1 2
  have hcomp := e.isometry.isClosedEmbedding.isCompact_preimage hS
  have hf : frontier (e ⁻¹' S) = e ⁻¹' S := by
    rw [frontier, hcomp.isClosed.closure_eq, interior_empty_of_finite_length hfin, sdiff_empty]
  rw [← hf]
  exact (compact_convex_frontier_measure (m := 0) hcomp hn (hc.affine_preimage e.toAffineMap)).1

/-- Finite slice length is the sole a.e. input needed for rectifiability of sliced
rectangular barriers. The pointwise conclusion works for any affine isometric chart. -/
theorem rectifiable_rectangle_plane_section {k d : ℕ} {ι : Type*} [Countable ι]
    (F : ι → Set (Space d))
    (hf : ∀ i, ∃ (f : Space k → Space d) (w : Fin k → ℝ),
      Isometry f ∧ F i = f '' coordinateRectangle w)
    (e : Space 2 →ᵃⁱ[ℝ] Space d) (hfin : hmeasure 1 (e ⁻¹' (⋃ i, F i)) ≠ ∞) :
    Rectifiable 1 (e ⁻¹' (⋃ i, F i)) := by
  rw [preimage_iUnion]
  apply Rectifiable.iUnion
  intro i
  obtain ⟨f, w, hi, hF⟩ := hf i
  have hbound := measure_mono (μ := hmeasure 1)
    (preimage_mono (f := e) (subset_iUnion F i))
  have hlen := (lt_of_le_of_lt hbound hfin.lt_top).ne
  rw [hF] at hlen ⊢
  exact rectifiable_plane_section_of_compact_convex ((coordinateRectangle_compact w).image
    hi.continuous)
    ((coordinateRectangle_convex w).affine_image hi.affineIsometryOfStrictConvexSpace.toAffineMap)
      e hlen

theorem ae_rectifiable_rectangle_plane_sections {k d : ℕ} {ι Y : Type*} [Countable ι]
    [MeasurableSpace Y] {μ : Measure Y} (F : ι → Set (Space d))
    (hf : ∀ i, ∃ (f : Space k → Space d) (w : Fin k → ℝ),
      Isometry f ∧ F i = f '' coordinateRectangle w)
    (e : Y → Space 2 →ᵃⁱ[ℝ] Space d) (hfin : ∀ᵐ y ∂μ, hmeasure 1 (e y ⁻¹' (⋃ i, F i)) ≠ ∞) :
    ∀ᵐ y ∂μ, Rectifiable 1 (e y ⁻¹' (⋃ i, F i)) := by
  filter_upwards [hfin] with y hy
  exact rectifiable_rectangle_plane_section F hf (e y) hy

end OpaqueSets
