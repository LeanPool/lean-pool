/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Geometry.FaceProd

/-!
# Free sums multiply face numbers

The free sum of `A ⊆ V` and `B ⊆ W` is written inline as
`convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) : Set (V × W)`, as in `StdHanner.freeSum`; no definition is
added. Its polar is the product of the polars (`polar_freeSum`, transported along
`Module.dualProdDualEquivDual`). Together with `faceCount_polar_eq` (polarity), the invariance of
the face count under affine equivalences and `faceCount_prod`, this gives
`s(A ⊕ B) = s(A) s(B)` (`faceCount_freeSum`), which needs only that `0` is a core point of `A` and
of `B`. The form for centred centrally symmetric polytopes is
`faceCount_freeSum_of_centralAt`.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {A : Set V} {B : Set W}

/-- The polar of a free sum is the product of the polars, up to the canonical linear equivalence
`Dual V × Dual W ≃ₗ Dual (V × W)`. -/
theorem polar_freeSum :
    polar (convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))) =
      Module.dualProdDualEquivDual ℝ V W '' (polar A ×ˢ polar B) := by
  rw [polar_convexHull]
  ext ℓ
  constructor
  · intro h
    refine ⟨(ℓ.comp (LinearMap.inl ℝ V W), ℓ.comp (LinearMap.inr ℝ V W)),
      ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, ?_⟩
    · simpa using h (a, 0) (Or.inl ⟨ha, rfl⟩)
    · simpa using h (0, b) (Or.inr ⟨rfl, hb⟩)
    · ext <;> simp
  · rintro ⟨⟨f, g⟩, ⟨hf, hg⟩, rfl⟩ ⟨a, b⟩ hab
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [mem_singleton_iff] at hb
      subst hb
      simpa using hf a ha
    · simp only [mem_singleton_iff] at ha
      subst ha
      simpa using hg b hb

/-- A free sum of polytopes is a polytope. -/
theorem PolytopeSet.freeSum (hA : PolytopeSet A) (hB : PolytopeSet B) :
    PolytopeSet (convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))) := by
  classical
  obtain ⟨S, rfl⟩ := hA
  obtain ⟨T, rfl⟩ := hB
  set U : Finset (V × W) := S.image (fun a ↦ (a, (0 : W))) ∪ T.image (fun b ↦ ((0 : V), b)) with hU
  refine ⟨U, ?_⟩
  have hl : (LinearMap.inl ℝ V W) '' convexHull ℝ (S : Set V) ⊆ convexHull ℝ (U : Set (V × W)) := by
    rw [LinearMap.image_convexHull]
    refine convexHull_mono fun p hp ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hp
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
  have hr : (LinearMap.inr ℝ V W) '' convexHull ℝ (T : Set W) ⊆ convexHull ℝ (U : Set (V × W)) := by
    rw [LinearMap.image_convexHull]
    refine convexHull_mono fun p hp ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hp
    exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro ⟨a, b⟩ (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · dsimp only at ha hb
      rw [mem_singleton_iff] at hb
      subst hb
      exact hl ⟨a, ha, rfl⟩
    · dsimp only at ha hb
      rw [mem_singleton_iff] at ha
      subst ha
      exact hr ⟨b, hb, rfl⟩
  · refine convexHull_mono ?_
    intro p hp
    have hp' : p ∈ U := hp
    rw [hU, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp'
    rcases hp' with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact Or.inl ⟨subset_convexHull ℝ _ hs, rfl⟩
    · exact Or.inr ⟨rfl, subset_convexHull ℝ _ hs⟩

/-- `0` is a core point of a free sum if it is a core point of both summands. -/
theorem core_freeSum (hA : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ A)
    (hB : ∀ y : W, ∃ t : ℝ, 0 < t ∧ t • y ∈ B) :
    ∀ z : V × W, ∃ t : ℝ, 0 < t ∧ t • z ∈ convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) := by
  rintro ⟨x, y⟩
  obtain ⟨s, hs, hx⟩ := hA x
  obtain ⟨r, hr, hy⟩ := hB y
  have hsr : 0 < s + r := add_pos hs hr
  refine ⟨s * r / (s + r), by positivity, ?_⟩
  have h1 : (s • x, (0 : W)) ∈ convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) :=
    subset_convexHull ℝ _ (Or.inl ⟨hx, rfl⟩)
  have h2 : ((0 : V), r • y) ∈ convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) :=
    subset_convexHull ℝ _ (Or.inr ⟨rfl, hy⟩)
  have key := (convex_convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))) h1 h2
    (a := r / (s + r)) (b := s / (s + r)) (by positivity) (by positivity)
    (by field_simp; ring)
  convert key using 1
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, smul_zero, add_zero, smul_smul]
    congr 1
    field_simp
  · simp only [Prod.smul_snd, Prod.snd_add, smul_zero, zero_add, smul_smul]
    congr 1
    field_simp

/-- A set with `0` as a core point is full-dimensional. -/
theorem fullDim_of_core {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    (h : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) : FullDim X := by
  rw [FullDim, eq_top_iff]
  intro z _
  obtain ⟨t, ht, hz⟩ := h z
  obtain ⟨u, hu, h0⟩ := h 0
  have h0X : (0 : E) ∈ X := by simpa using h0
  have := AffineMap.lineMap_mem (k := ℝ) t⁻¹ (subset_affineSpan ℝ X h0X) (subset_affineSpan ℝ X hz)
  convert this using 1
  simp [AffineMap.lineMap_apply, ht.ne']

/-- The free sum of two sets with core point `0` is full-dimensional. -/
theorem fullDim_freeSum (hA : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ A)
    (hB : ∀ y : W, ∃ t : ℝ, 0 < t ∧ t • y ∈ B) :
    FullDim (convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))) :=
  fullDim_of_core (core_freeSum hA hB)

/-- A free sum of sets centrally symmetric about `0` is centrally symmetric about `0`. -/
theorem CentralAt.freeSum (hA : CentralAt 0 A) (hB : CentralAt 0 B) :
    CentralAt 0 (convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))) := by
  intro z hz
  have hz' : -z ∈ convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) := by
    have h : ((-LinearMap.id : V × W →ₗ[ℝ] V × W)) '' convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) ⊆
        convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) := by
      rw [LinearMap.image_convexHull]
      refine convexHull_mono ?_
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩ | ⟨ha, hb⟩, rfl⟩
      · dsimp only at ha hb
        rw [mem_singleton_iff] at hb
        subst hb
        exact Or.inl ⟨hA.neg_mem ha, by simp⟩
      · dsimp only at ha hb
        rw [mem_singleton_iff] at ha
        subst ha
        exact Or.inr ⟨by simp, hB.neg_mem hb⟩
    simpa using h ⟨z, hz, rfl⟩
  convert hz' using 1
  simp [Equiv.pointReflection_apply]

/-- The face count of a free sum is the product of the face counts, when `0` is a core point of both
summands (via polarity): `s(A ⊕ B) = s(A) s(B)`. -/
theorem faceCount_freeSum [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hA : PolytopeSet A) (hB : PolytopeSet B)
    (hA0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ A) (hB0 : ∀ y : W, ∃ t : ℝ, 0 < t ∧ t • y ∈ B) :
    faceCount (convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))) = faceCount A * faceCount B := by
  rw [← faceCount_polar_eq (hA.freeSum hB) (core_freeSum hA0 hB0), polar_freeSum]
  rw [show (Module.dualProdDualEquivDual ℝ V W) '' (polar A ×ˢ polar B) =
      (Module.dualProdDualEquivDual ℝ V W).toAffineEquiv '' (polar A ×ˢ polar B) from rfl,
    faceCount_image_affineEquiv, faceCount_prod, faceCount_polar_eq hA hA0,
    faceCount_polar_eq hB hB0]

/-- The form for centred polytopes: for full-dimensional polytopes centred at `0`,
`s(A ⊕ B) = s(A) s(B)`. The proof is `faceCount_freeSum` with `CentralAt.core_zero`. -/
theorem faceCount_freeSum_of_centralAt [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hA : PolytopeSet A) (hfA : FullDim A) (hcA : CentralAt 0 A)
    (hB : PolytopeSet B) (hfB : FullDim B) (hcB : CentralAt 0 B) :
    faceCount (convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))) = faceCount A * faceCount B :=
  faceCount_freeSum hA hB (hcA.core_zero hA hfA) (hcB.core_zero hB hfB)

end KalaiD5
