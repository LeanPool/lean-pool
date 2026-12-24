/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import LeanPool.KalaiD5.Geometry.FaceProd

/-!
# Face counts of a segment and of the 3-cube

The faces of a segment `Icc a b` with `a < b` are classified as `∅`, `{a}`, `{b}`, `Icc a b`
(`isFaceOf_Icc_iff`), giving `faceCount_Icc`. The cube `[-1, 1]³` is the iterated product of three
segments; it is a full-dimensional, centrally symmetric polytope with `27 = 3³` nonempty faces
(`faceCount_cube3`, from `faceCount_prod`).
-/

@[expose] public section

open Set

namespace KalaiD5

/-- A closed interval is a polytope: the convex hull of its endpoints (empty if `b < a`). -/
theorem polytopeSet_Icc (a b : ℝ) : PolytopeSet (Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · exact ⟨{a, b}, by rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc hab]⟩
  · exact ⟨∅, by simp [Icc_eq_empty_of_lt hab]⟩

section Segment

variable {a b : ℝ}

/-- A face of `Icc a b` meeting the open interval `Ioo a b` contains both endpoints. -/
private theorem IsFaceOf.endpoints_mem {F : Set ℝ} (hF : IsFaceOf F (Icc a b)) (hab : a < b)
    {x : ℝ} (hxF : x ∈ F) (hax : a < x) (hxb : x < b) : a ∈ F ∧ b ∈ F := by
  have hx : x ∈ openSegment ℝ a b := by rw [openSegment_eq_Ioo hab]; exact ⟨hax, hxb⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  exact ⟨hF.isExtreme.left_mem_of_mem_openSegment ha hb hxF hx,
    hF.isExtreme.right_mem_of_mem_openSegment ha hb hxF hx⟩

/-- A nonempty face of a segment `Icc a b` (`a < b`) is `{a}`, `{b}` or `Icc a b`. -/
private theorem IsFaceOf.Icc_cases {F : Set ℝ} (hF : IsFaceOf F (Icc a b)) (hab : a < b)
    (hne : F.Nonempty) : F = {a} ∨ F = {b} ∨ F = Icc a b := by
  have hsub : F ⊆ Icc a b := hF.isExtreme.subset
  by_cases ha : a ∈ F <;> by_cases hb : b ∈ F
  · exact .inr (.inr (Subset.antisymm hsub (by
      simpa [segment_eq_Icc hab.le] using hF.convex.segment_subset ha hb)))
  · refine .inl (Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 ha))
    rcases (hsub hx).1.eq_or_lt with rfl | hax
    · rfl
    rcases (hsub hx).2.eq_or_lt with rfl | hxb
    · exact absurd hx hb
    · exact absurd (hF.endpoints_mem hab hx hax hxb).2 hb
  · refine .inr (.inl (Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 hb)))
    rcases (hsub hx).2.eq_or_lt with rfl | hxb
    · rfl
    rcases (hsub hx).1.eq_or_lt with rfl | hax
    · exact absurd hx ha
    · exact absurd (hF.endpoints_mem hab hx hax hxb).1 ha
  · obtain ⟨x, hx⟩ := hne
    rcases (hsub hx).1.eq_or_lt with rfl | hax
    · exact absurd hx ha
    rcases (hsub hx).2.eq_or_lt with rfl | hxb
    · exact absurd hx hb
    · exact absurd (hF.endpoints_mem hab hx hax hxb).1 ha

/-- The nonempty faces of a segment `Icc a b` (`a < b`) are exactly `{a}`, `{b}` and `Icc a b`. -/
theorem isFaceOf_Icc_iff (hab : a < b) {F : Set ℝ} (hne : F.Nonempty) :
    IsFaceOf F (Icc a b) ↔ F = {a} ∨ F = {b} ∨ F = Icc a b := by
  refine ⟨fun hF ↦ hF.Icc_cases hab hne, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨convex_singleton a, isExtreme_singleton.2 (by simp [hab.le])⟩
  · exact ⟨convex_singleton b, isExtreme_singleton.2 (by simp [hab.le])⟩
  · exact .self (convex_Icc a b)

/-- A segment has three nonempty faces: its two endpoints and itself. -/
theorem faceCount_Icc (hab : a < b) : faceCount (Icc a b) = 3 := by
  let f : {F : Face (Icc a b) // (F : Set ℝ).Nonempty} → Set ℝ := fun F ↦ F.val
  have hf : Function.Injective f := fun F G h ↦ Subtype.ext (SetLike.coe_injective h)
  have hrange : range f = {{a}, {b}, Icc a b} := by
    ext S
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨F, rfl⟩
      exact F.val.isFaceOf.Icc_cases hab F.property
    · intro hS
      have hne : S.Nonempty := by rcases hS with rfl | rfl | rfl <;> simp [hab.le]
      exact ⟨⟨⟨S, (isFaceOf_Icc_iff hab hne).2 hS⟩, hne⟩, rfl⟩
  have hne_ab : ({a} : Set ℝ) ≠ {b} := by simpa using hab.ne
  have hne_aI : ({a} : Set ℝ) ≠ Icc a b := fun h ↦ by
    have : b ∈ ({a} : Set ℝ) := h ▸ ⟨hab.le, le_rfl⟩
    exact hab.ne' this
  have hne_bI : ({b} : Set ℝ) ≠ Icc a b := fun h ↦ by
    have : a ∈ ({b} : Set ℝ) := h ▸ ⟨le_rfl, hab.le⟩
    exact hab.ne this
  rw [faceCount, Nat.card_congr (Equiv.ofInjective f hf), hrange, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem (by simp [hne_ab, hne_aI]), Set.ncard_pair hne_bI]

end Segment

/-- The cube `[-1, 1]³ ⊆ ℝ³`, as an iterated product of three segments. -/
def cube3 : Set (ℝ × ℝ × ℝ) := Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)

/-- The 3-cube is a polytope. -/
theorem polytopeSet_cube3 : PolytopeSet cube3 :=
  (polytopeSet_Icc _ _).prod ((polytopeSet_Icc _ _).prod (polytopeSet_Icc _ _))

/-- The 3-cube is full-dimensional. -/
theorem fullDim_cube3 : FullDim cube3 := by
  refine (polytopeSet_cube3.convex.interior_nonempty_iff_affineSpan_eq_top).1 ⟨0, ?_⟩
  simp only [cube3, interior_prod_eq, interior_Icc]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- The 3-cube is centrally symmetric about the origin. -/
theorem centralAt_cube3 : CentralAt 0 cube3 := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  simp only [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, add_zero, zero_sub,
    cube3, mem_prod, mem_Icc, Prod.neg_mk] at hx hy hz ⊢
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

/-- The 3-cube has `27` nonempty faces. -/
theorem faceCount_cube3 : faceCount cube3 = 27 := by
  have h : faceCount (Icc (-1 : ℝ) 1) = 3 := faceCount_Icc (by norm_num)
  rw [cube3, faceCount_prod, faceCount_prod, h]

end KalaiD5
