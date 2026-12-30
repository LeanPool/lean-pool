/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Geometry.FaceStructure

/-!
# Removing a vertex of a polytope

Let `X` be a polytope in a real vector space `E` (no topology, no finite dimension), `V = V(X)` its
vertex set, `x` a point and `X' = conv (V \ {x})`. Clauses (a)–(d) hold for polytopes of any
dimension; only (e) uses `dim X = 3`.
* (a) `PolytopeSet.extremePoints_convexHull_diff_singleton`: `V(X') = V \ {x}`.
* (b) `IsFaceOf.convexHull_diff_singleton`: every face of `X` not containing `x` is a face of `X'`.
* (c) `IsFaceOf.convexHull_extremePoints_diff_singleton`: for a `2`-face `C ∋ x` of `X` with at
  least four vertices, `C' = conv (V(C) \ {x})` is a face of `X'` with the same vector span as `C`
  and `V(C') = V(C) \ {x}`. The listing clause is `oriented_listing_succAbove`: deleting an entry
  from a positive listing as in `PolytopeSet.exists_oriented_listing` gives a positive listing of
  the remaining points.
* (d) `PolytopeSet.injOn_removeVertex`: `C ↦ C'` (for `C ∋ x`) and `C ↦ C` (for `C ∌ x`) is
  injective on `2`-faces.
* (e) `PolytopeSet.removeVertex_of_finrank_le_two`: if `dim X = 3` and `dim X' ≤ 2`, then `X'` is a
  `2`-face of `X` and every `2`-face of `X` through `x` is a triangle. The face part is the general
  `PolytopeSet.isFaceOf_convexHull_diff_singleton_of_notMem_affineSpan`.

In (a) and (b) the hypothesis that `x` is a vertex is not used (it is kept in (a) for convenience).

The common core is `IsFaceOf.inter_convexHull_diff_singleton`: for every face `C` of `X`,
`C ∩ X' = conv (V(C) \ {x})`, and this set is a face of `X'`. This avoids a support functional
by using the extreme-subset definition of a face.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {x : E}

/-- The convex hull of a finite set is a polytope. -/
theorem polytopeSet_convexHull_of_finite {S : Set E} (hS : S.Finite) :
    PolytopeSet (convexHull ℝ S) :=
  ⟨hS.toFinset, by rw [hS.coe_toFinset]⟩

namespace PolytopeSet

/-- `X' = conv (V(X) \ {x})` is a polytope. -/
theorem polytopeSet_convexHull_diff_singleton (hX : PolytopeSet X) (x : E) :
    PolytopeSet (convexHull ℝ (Set.extremePoints ℝ X \ {x})) :=
  polytopeSet_convexHull_of_finite (hX.extremePoints_finite.sdiff)

/-- `X' = conv (V(X) \ {x})` is contained in `X`. -/
theorem convexHull_diff_singleton_subset (hX : PolytopeSet X) (x : E) :
    convexHull ℝ (Set.extremePoints ℝ X \ {x}) ⊆ X :=
  convexHull_min (sdiff_subset.trans extremePoints_subset) hX.convex

/-- (a) for an arbitrary point `x`. -/
private theorem extremePoints_convexHull_diff_singleton_aux (hX : PolytopeSet X) (x : E) :
    Set.extremePoints ℝ (convexHull ℝ (Set.extremePoints ℝ X \ {x})) =
      Set.extremePoints ℝ X \ {x} := by
  refine Subset.antisymm extremePoints_convexHull_subset fun v hv ↦ ?_
  exact inter_extremePoints_subset_extremePoints_of_subset
    (hX.convexHull_diff_singleton_subset x) ⟨subset_convexHull ℝ _ hv, hv.1⟩

/-- Removing a vertex: the vertices of
`X' = conv (V(X) \ {x})` are `V(X) \ {x}`. The vertices of `X` in `X' ⊆ X` stay extreme, and the
extreme points of a convex hull lie in the generating set. The proof does not use that `x` is a
vertex. -/
theorem extremePoints_convexHull_diff_singleton (hX : PolytopeSet X)
    (_hx : x ∈ Set.extremePoints ℝ X) :
    Set.extremePoints ℝ (convexHull ℝ (Set.extremePoints ℝ X \ {x})) =
      Set.extremePoints ℝ X \ {x} :=
  extremePoints_convexHull_diff_singleton_aux hX x

end PolytopeSet

namespace IsFaceOf

/-- If `C` is a face of `X` and `X' ⊆ X` is convex, then `C ∩ X'` is a face of `X'`. -/
theorem inter_of_subset {C X' : Set E} (hC : IsFaceOf C X) (hX' : Convex ℝ X') (hsub : X' ⊆ X) :
    IsFaceOf (C ∩ X') X' :=
  ⟨hC.convex.inter hX', ⟨inter_subset_right, fun _ hy _ hz _ hp hpyz ↦
    ⟨hC.isExtreme.left_mem_of_mem_openSegment (hsub hy) (hsub hz) hp.1 hpyz, hy⟩⟩⟩

/-- The core of clauses (b), (c): for a face `C` of a polytope `X`, the intersection of
`C` with `X' = conv (V(X) \ {x})` is `conv (V(C) \ {x})`, and it is a face of `X'`. -/
theorem inter_convexHull_diff_singleton (hX : PolytopeSet X) {C : Set E} (hC : IsFaceOf C X) :
    C ∩ convexHull ℝ (Set.extremePoints ℝ X \ {x}) =
        convexHull ℝ (Set.extremePoints ℝ C \ {x}) ∧
      IsFaceOf (convexHull ℝ (Set.extremePoints ℝ C \ {x}))
        (convexHull ℝ (Set.extremePoints ℝ X \ {x})) := by
  set X' := convexHull ℝ (Set.extremePoints ℝ X \ {x})
  have hface : IsFaceOf (C ∩ X') X' :=
    hC.inter_of_subset (convex_convexHull ℝ _) (hX.convexHull_diff_singleton_subset x)
  have heq : C ∩ X' = convexHull ℝ (Set.extremePoints ℝ C \ {x}) := by
    rw [← hface.convexHull_inter_extremePoints (hX.polytopeSet_convexHull_diff_singleton x),
      PolytopeSet.extremePoints_convexHull_diff_singleton_aux hX x, hC.extremePoints_eq]
    congr 1
    ext v
    exact ⟨fun ⟨⟨hvC, _⟩, hvV, hvx⟩ ↦ ⟨⟨hvC, hvV⟩, hvx⟩,
      fun ⟨⟨hvC, hvV⟩, hvx⟩ ↦ ⟨⟨hvC, subset_convexHull ℝ _ ⟨hvV, hvx⟩⟩, hvV, hvx⟩⟩
  exact ⟨heq, heq ▸ hface⟩

/-- Removing a vertex: a face `F` of a polytope `X` not
containing `x` is a face of `X' = conv (V(X) \ {x})`. Here `F = conv V(F) ⊆ X'`, and `F` is extreme
in `X`, hence in `X' ⊆ X`. -/
theorem convexHull_diff_singleton (hX : PolytopeSet X) {F : Set E} (hF : IsFaceOf F X)
    (hxF : x ∉ F) : IsFaceOf F (convexHull ℝ (Set.extremePoints ℝ X \ {x})) := by
  have h := (hF.inter_convexHull_diff_singleton hX (x := x)).2
  rwa [sdiff_singleton_eq_self fun h ↦ hxF (extremePoints_subset h),
    (hF.polytopeSet hX).convexHull_extremePoints] at h

end IsFaceOf

/-! ### Spans of subsets of a polygon -/

/-- A subset `S` of a polytope `C` with `dim C = 2` that contains three vertices of `C` has the same
vector span as `C`: three distinct vertices are not collinear. -/
private theorem vectorSpan_eq_of_three_le {C S T : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (hSC : S ⊆ C) (hTS : T ⊆ S)
    (hTV : T ⊆ Set.extremePoints ℝ C) (h3 : 3 ≤ T.ncard) : vectorSpan ℝ S = vectorSpan ℝ C := by
  have := hC.finiteDimensional_vectorSpan
  have hle : vectorSpan ℝ S ≤ vectorSpan ℝ C := vectorSpan_mono ℝ hSC
  have : FiniteDimensional ℝ (vectorSpan ℝ S) := Submodule.finiteDimensional_of_le hle
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (hC.extremePoints_finite.subset hTV)).1 h3
  have hncol : ¬ Collinear ℝ S := fun h ↦
    not_collinear_of_mem_extremePoints (hTV ha) (hTV hb) (hTV hc) hab hac hbc
      (h.subset (insert_subset (hTS ha) (insert_subset (hTS hb) (singleton_subset_iff.2 (hTS hc)))))
  rw [collinear_iff_finrank_le_one, not_le] at hncol
  exact Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)

/-- A nonempty subset `S ⊆ C` with the same vector span as `C` has the same affine span. -/
private theorem affineSpan_eq_of_vectorSpan_eq {C S : Set E} (hSC : S ⊆ C) (hne : S.Nonempty)
    (h : vectorSpan ℝ S = vectorSpan ℝ C) : affineSpan ℝ S = affineSpan ℝ C :=
  AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (by rw [direction_affineSpan, direction_affineSpan, h]) ((affineSpan_nonempty ℝ).2 hne)
    (affineSpan_mono ℝ hSC)

/-- A set whose vector span has positive dimension is nonempty. -/
private theorem nonempty_of_finrank_vectorSpan_ne_zero {S : Set E}
    (h : Module.finrank ℝ (vectorSpan ℝ S) ≠ 0) : S.Nonempty := by
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  rw [vectorSpan_empty, finrank_bot] at h
  exact h rfl

/-! ### (c): a `2`-face through the removed vertex -/

namespace IsFaceOf

/-- Removing a vertex: for a vertex `x` of a polytope `X` and a
face `C ∋ x` of `X` with `dim C = 2` and at least four vertices, `C' = conv (V(C) \ {x})` is a face
of `X' = conv (V(X) \ {x})`, it has the vector span of `C` (so `dim C' = 2`), and
`V(C') = V(C) \ {x}`. The face property is `C' = C ∩ X'`; the span is that of `C` because `C'`
contains three vertices of `C`, which are not collinear. The listing clause is
`oriented_listing_succAbove`. -/
theorem convexHull_extremePoints_diff_singleton (hX : PolytopeSet X)
    (hx : x ∈ Set.extremePoints ℝ X) {C : Set E} (hC : IsFaceOf C X)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (hxC : x ∈ C)
    (h4 : 4 ≤ (Set.extremePoints ℝ C).ncard) :
    IsFaceOf (convexHull ℝ (Set.extremePoints ℝ C \ {x}))
        (convexHull ℝ (Set.extremePoints ℝ X \ {x})) ∧
      vectorSpan ℝ (convexHull ℝ (Set.extremePoints ℝ C \ {x})) = vectorSpan ℝ C ∧
      Set.extremePoints ℝ (convexHull ℝ (Set.extremePoints ℝ C \ {x})) =
        Set.extremePoints ℝ C \ {x} := by
  have hCp := hC.polytopeSet hX
  have hxV : x ∈ Set.extremePoints ℝ C := hC.extremePoints_eq ▸ ⟨hxC, hx⟩
  refine ⟨(hC.inter_convexHull_diff_singleton hX).2,
    vectorSpan_eq_of_three_le hCp h2 (hCp.convexHull_diff_singleton_subset x)
      (subset_convexHull ℝ _) sdiff_subset ?_,
    PolytopeSet.extremePoints_convexHull_diff_singleton_aux hCp x⟩
  rw [Set.ncard_sdiff_singleton_of_mem hxV]
  omega

end IsFaceOf

/-- The listing clause (c): deleting the entry `k` from an injective listing
`y` of `n + 4` points with `A(y j - y i, y l - y i) > 0` for all `i < j < l` (as in
`PolytopeSet.exists_oriented_listing`, clause (b) of the orientation lemma) gives an injective
listing
`y ∘ k.succAbove` of the remaining points with the same positivity property. -/
theorem oriented_listing_succAbove (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {n : ℕ} {y : Fin (n + 4) → E}
    (hinj : Function.Injective y)
    (hpos : ∀ i j l, i < j → j < l → 0 < A (y j - y i) (y l - y i)) (k : Fin (n + 4)) :
    (∀ i j l : Fin (n + 3), i < j → j < l →
      0 < A (y (k.succAbove j) - y (k.succAbove i)) (y (k.succAbove l) - y (k.succAbove i))) ∧
      Function.Injective (y ∘ k.succAbove) ∧
      Set.range (y ∘ k.succAbove) = Set.range y \ {y k} := by
  refine ⟨fun i j l hij hjl ↦ hpos _ _ _ (Fin.strictMono_succAbove k hij)
    (Fin.strictMono_succAbove k hjl), hinj.comp (Fin.succAbove_right_injective), ?_⟩
  rw [Set.range_comp, Fin.range_succAbove, ← Set.image_univ, ← Set.image_singleton,
    ← Set.image_sdiff hinj, Set.compl_eq_univ_sdiff]

/-! ### (d): distinct `2`-faces stay distinct -/

namespace PolytopeSet

open scoped Classical in
/-- Removing a vertex: the map sending a `2`-face `C ∌ x` of
`X` to `C` and a `2`-face `C ∋ x` with at least four vertices to `conv (V(C) \ {x})` is injective.
The image of `C` is a nonempty subset of `C` spanning the affine plane of `C`, and `C` is cut out of
`X` by its affine span. -/
theorem injOn_removeVertex (hX : PolytopeSet X) (hx : x ∈ Set.extremePoints ℝ X) :
    Set.InjOn (fun C : Set E ↦ if x ∈ C then convexHull ℝ (Set.extremePoints ℝ C \ {x}) else C)
      {C | IsFaceOf C X ∧ Module.finrank ℝ (vectorSpan ℝ C) = 2 ∧
        (x ∈ C → 4 ≤ (Set.extremePoints ℝ C).ncard)} := by
  set f : Set E → Set E :=
    fun C ↦ if x ∈ C then convexHull ℝ (Set.extremePoints ℝ C \ {x}) else C with hf
  -- The image of `C` spans the affine plane of `C`.
  have haff : ∀ C, IsFaceOf C X → Module.finrank ℝ (vectorSpan ℝ C) = 2 →
      (x ∈ C → 4 ≤ (Set.extremePoints ℝ C).ncard) → affineSpan ℝ (f C) = affineSpan ℝ C := by
    intro C hC h2 h4
    have key : f C ⊆ C ∧ vectorSpan ℝ (f C) = vectorSpan ℝ C := by
      by_cases hxC : x ∈ C
      · simp only [hf, hxC, ↓reduceIte]
        exact ⟨(hC.polytopeSet hX).convexHull_diff_singleton_subset x,
          (hC.convexHull_extremePoints_diff_singleton hX hx h2 hxC (h4 hxC)).2.1⟩
      · simp [hf, hxC]
    exact affineSpan_eq_of_vectorSpan_eq key.1
      (nonempty_of_finrank_vectorSpan_ne_zero (by rw [key.2, h2]; norm_num)) key.2
  rintro C₁ ⟨hC₁, h₁, h₁'⟩ C₂ ⟨hC₂, h₂, h₂'⟩ heq
  calc C₁ = X ∩ (affineSpan ℝ C₁ : Set E) := hC₁.eq_inter_affineSpan hX
    _ = X ∩ (affineSpan ℝ (f C₁) : Set E) := by rw [haff C₁ hC₁ h₁ h₁']
    _ = X ∩ (affineSpan ℝ (f C₂) : Set E) := by rw [show f C₁ = f C₂ from heq]
    _ = X ∩ (affineSpan ℝ C₂ : Set E) := by rw [haff C₂ hC₂ h₂ h₂']
    _ = C₂ := (hC₂.eq_inter_affineSpan hX).symm

/-! ### (e): the case `dim X' ≤ 2` -/

/-- The vector span of a polytope is that of its vertex set. -/
private theorem vectorSpan_eq_vectorSpan_extremePoints (hX : PolytopeSet X) :
    vectorSpan ℝ X = vectorSpan ℝ (Set.extremePoints ℝ X) := by
  conv_lhs => rw [← hX.convexHull_extremePoints]
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

/-- If a vertex `x` of a polytope `X` is not in the affine span of the other vertices, then
`X' = conv (V(X) \ {x})` is a face of `X`, exposed by a linear functional `ψ` that is constant on
`aff (V(X) \ {x})` and smaller at `x`. -/
theorem isFaceOf_convexHull_diff_singleton_of_notMem_affineSpan (hX : PolytopeSet X)
    (hx : x ∈ Set.extremePoints ℝ X)
    (hxA : x ∉ affineSpan ℝ (Set.extremePoints ℝ X \ {x})) :
    IsFaceOf (convexHull ℝ (Set.extremePoints ℝ X \ {x})) X := by
  set V := Set.extremePoints ℝ X with hV_def
  rcases (V \ {x}).eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
  · rw [h0, convexHull_empty]
    exact IsFaceOf.empty
  -- A functional `f` vanishing on the direction of `aff (V \ {x})` with `f (x - v₀) ≠ 0`.
  have hnot : x - v₀ ∉ vectorSpan ℝ (V \ {x}) := by
    rw [← direction_affineSpan]
    intro h
    exact hxA ((AffineSubspace.vsub_right_mem_direction_iff_mem
      (subset_affineSpan ℝ _ hv₀) x).1 h)
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hf0 : ∀ w ∈ vectorSpan ℝ (V \ {x}), f w = 0 := fun w hw ↦ by
    simpa [hmap] using Submodule.mem_map_of_mem (f := f) hw
  set ψ : Module.Dual ℝ E := (-f (x - v₀)) • f with hψ
  have hψx : ψ x < ψ v₀ := by
    have : 0 < f (x - v₀) * f (x - v₀) := mul_self_pos.2 hf
    have h : ψ (x - v₀) < 0 := by
      simp only [hψ, LinearMap.smul_apply, smul_eq_mul]
      linarith
    rw [map_sub] at h
    linarith
  have hψV : ∀ v ∈ V \ {x}, ψ v = ψ v₀ := fun v hv ↦ by
    have h := hf0 _ (vsub_mem_vectorSpan ℝ hv hv₀)
    rw [vsub_eq_sub, map_sub, sub_eq_zero] at h
    simp only [hψ, LinearMap.smul_apply, h]
  have hle : ∀ y ∈ X, ψ y ≤ ψ v₀ := by
    intro y hy
    rw [← hX.convexHull_extremePoints] at hy
    refine convexHull_min (t := {w | ψ w ≤ ψ v₀}) (fun v hv ↦ ?_)
      (convex_halfSpace_le ψ.isLinear (ψ v₀)) hy
    by_cases hvx : v = x
    · exact hvx ▸ hψx.le
    · exact (hψV v ⟨hv, hvx⟩).le
  have hv₀X : v₀ ∈ X := extremePoints_subset hv₀.1
  have heq : convexHull ℝ (V \ {x}) = {y ∈ X | ∀ z ∈ X, ψ z ≤ ψ y} := by
    rw [hX.argmax_eq_convexHull]
    congr 1
    ext v
    refine ⟨fun hv ↦ ⟨hv.1, fun z hz ↦ (hψV v hv).symm ▸ hle z hz⟩, fun ⟨hv, hmax⟩ ↦ ⟨hv, ?_⟩⟩
    rintro rfl
    exact (hmax v₀ hv₀X).not_gt hψx
  rw [heq]
  exact isFaceOf_argmax hX.convex ψ

/-- Removing a vertex: if `dim X = 3` and
`dim X' ≤ 2` for `X' = conv (V(X) \ {x})`, then `X'` is a face of `X` of dimension `2`, and every
`2`-face of `X` through `x` has exactly three vertices. Since `V(X)` affinely spans the
`3`-dimensional `aff X`, `x ∉ aff X'`; a `2`-face `C ∋ x` with four vertices would satisfy
`aff C = aff C' ⊆ aff X'` by (c), so `x ∈ aff X'`. -/
theorem removeVertex_of_finrank_le_two (hX : PolytopeSet X) (hx : x ∈ Set.extremePoints ℝ X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3)
    (hle : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.extremePoints ℝ X \ {x}))) ≤ 2) :
    IsFaceOf (convexHull ℝ (Set.extremePoints ℝ X \ {x})) X ∧
      Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.extremePoints ℝ X \ {x}))) = 2 ∧
      ∀ C, IsFaceOf C X → Module.finrank ℝ (vectorSpan ℝ C) = 2 → x ∈ C →
        (Set.extremePoints ℝ C).ncard = 3 := by
  have hX' := hX.polytopeSet_convexHull_diff_singleton x
  rw [vectorSpan_eq_vectorSpan_extremePoints hX',
    extremePoints_convexHull_diff_singleton_aux hX x] at hle ⊢
  rw [vectorSpan_eq_vectorSpan_extremePoints hX] at h3
  set V := Set.extremePoints ℝ X with hV_def
  have hinsert : insert x (V \ {x}) = V := by
    rw [insert_sdiff_singleton, insert_eq_of_mem hx]
  -- `x` is not in the affine span of the other vertices, and `dim X' = 2`.
  have hxA : x ∉ affineSpan ℝ (V \ {x}) := by
    intro h
    have := congrArg AffineSubspace.direction (affineSpan_insert_eq_affineSpan ℝ h)
    rw [direction_affineSpan, direction_affineSpan, hinsert] at this
    rw [this] at h3
    omega
  have h2 : Module.finrank ℝ (vectorSpan ℝ (V \ {x})) = 2 := by
    have := finrank_vectorSpan_insert_le_set ℝ (V \ {x}) x
    rw [hinsert, h3] at this
    omega
  refine ⟨isFaceOf_convexHull_diff_singleton_of_notMem_affineSpan hX hx hxA, h2, ?_⟩
  intro C hC hC2 hxC
  have hCp := hC.polytopeSet hX
  have hge := hCp.finrank_vectorSpan_add_one_le_ncard ⟨x, hxC⟩
  by_contra hne
  -- With four vertices, `aff C = aff C' ⊆ aff X'`, which would contain `x`.
  have h4 : 4 ≤ (Set.extremePoints ℝ C).ncard := by omega
  have hspan := (hC.convexHull_extremePoints_diff_singleton hX hx hC2 hxC h4).2.1
  have hsub := hCp.convexHull_diff_singleton_subset x
  have haff := affineSpan_eq_of_vectorSpan_eq hsub
    (nonempty_of_finrank_vectorSpan_ne_zero (by rw [hspan, hC2]; norm_num)) hspan
  refine hxA ?_
  have hxC' : x ∈ affineSpan ℝ (convexHull ℝ (Set.extremePoints ℝ C \ {x})) :=
    haff ▸ subset_affineSpan ℝ C hxC
  rw [affineSpan_convexHull] at hxC'
  have hsubV : Set.extremePoints ℝ C \ {x} ⊆ V \ {x} := by
    rw [hC.extremePoints_eq]
    exact fun v hv ↦ ⟨hv.1.2, hv.2⟩
  exact affineSpan_mono ℝ hsubV hxC'

end PolytopeSet

end KalaiD5
