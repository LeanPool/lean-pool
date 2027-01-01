/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CombIncidence
public import LeanPool.KalaiD5.Geometry.FacetFunctionals
public import LeanPool.KalaiD5.Geometry.SimplexFaces

/-!
# Stacking on a simplex facet

`IsStacking X Y G w`: `X = conv (Y ∪ {w})` is obtained from the polytope `Y` by stacking the point
`w ∈ aff Y` on the simplex facet `G` of `Y`; `w` is strictly beyond `G` and strictly beneath every
other facet, both stated with exposing functionals. Write `d = finrank ℝ (vectorSpan ℝ Y)`.
* `IsStacking.polytopeSet_self`, `IsStacking.affineSpan_eq`, `IsStacking.finrank_vectorSpan_eq`,
  `IsStacking.notMem`: `X` is a polytope with `aff X = aff Y`, and `w ∉ Y`.
* `IsStacking.extremePoints_eq` (`V(X) = V(Y) ∪ {w}` for `d ≥ 2`), `IsStacking.ncard_extremePoints`,
  `IsStacking.ncard_extremePoints_ne` (`X` does not have `dim X + 1` vertices) and
  `IsStacking.ncard_extremePoints_facet` (`f_0(G) = d`).
* Which faces of `Y` remain faces of `X`: `IsStacking.isFaceOf_of_rank_eq` (facets
  `H ≠ G` of `Y` are faces of `X`), `IsStacking.isFaceOf_of_ne` (faces `K ≠ G, Y` of `Y` are faces
  of `X`), `IsStacking.not_isFaceOf_facet` and `IsStacking.not_isFaceOf_self` (`G` and `Y` are not).

The ambient space is an arbitrary real vector space; no finite-dimensionality is assumed. For a
functional `φ` with `φ w` below the maximum of `φ` on `Y`, the `φ`-maximal points of `X` are those
of `Y` (`argmax_convexHull_insert_eq`); if `φ w` is above `φ` on `Y`, the only one is `w`
(`argmax_convexHull_insert_eq_singleton`). Both follow from `X` being the union of the segments
`[w, y]`, `y ∈ Y` (`exists_mem_segment`). These three lemmas are public, for use in
`KalaiD5/Geometry/Stacking/Faces.lean`. The non-face statements use
`PolytopeSet.exists_pos_sub_eq_mul_sub_of_facet` at `w ∈ aff Y`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `X` is obtained from `Y` by stacking `w` on the simplex facet `G` of `Y`: `Y` is a polytope, `G`
is a facet of `Y` (a face of rank `dim Y`) that is the closed interior of an affine simplex,
`w ∈ aff Y`, `X = conv (Y ∪ {w})`, `w` is beyond `G` (some functional exposing `G` is larger at `w`
than on `Y`) and beneath every other facet `H` (every functional exposing `H` is smaller at `w` than
somewhere on `Y`). -/
structure IsStacking (X Y G : Set E) (w : E) : Prop where
  /-- The polytope stacked on. -/
  polytopeSet : PolytopeSet Y
  /-- `G` is a facet of `Y`. -/
  isFacet : ∃ K : Face Y, (K : Set E) = G ∧ K.rank = finrank ℝ (vectorSpan ℝ Y)
  /-- `G` is a geometric simplex. -/
  isSimplex : ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), G = s.closedInterior
  /-- The stacked point lies in the affine span of `Y`. -/
  mem_affineSpan : w ∈ affineSpan ℝ Y
  /-- `X` is the convex hull of `Y` and the stacked point. -/
  eq_convexHull : X = convexHull ℝ (insert w Y)
  /-- `w` is beyond `G`: a functional exposing `G` in `Y` is larger at `w` than on `Y`. -/
  beyond : ∃ φ : Module.Dual ℝ E, G = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y} ∧ ∀ y ∈ Y, φ y < φ w
  /-- `w` is beneath every other facet: every functional exposing a facet `H ≠ G` of `Y` is
  smaller at `w` than at some point of `Y`. -/
  beneath : ∀ H : Face Y, H.rank = finrank ℝ (vectorSpan ℝ Y) → (H : Set E) ≠ G →
    ∀ φ : Module.Dual ℝ E, (H : Set E) = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y} → ∃ y ∈ Y, φ w < φ y

/-! ### Maximal points of `conv (Y ∪ {w})` -/

section ConvexHullInsert

variable {Y : Set E} {w : E}

/-- A point of `conv (Y ∪ {w})`, for convex nonempty `Y`, lies on a segment `[w, y]` with
`y ∈ Y`. -/
theorem exists_mem_segment (hY : Convex ℝ Y) (hne : Y.Nonempty) {x : E}
    (hx : x ∈ convexHull ℝ (insert w Y)) :
    ∃ y ∈ Y, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • w + b • y = x := by
  rw [convexHull_insert hne, hY.convexHull_eq] at hx
  obtain ⟨w', hw', y, hy, hxs⟩ := mem_convexJoin.1 hx
  rw [mem_singleton_iff] at hw'
  subst hw'
  obtain ⟨a, b, ha, hb, hab, hxe⟩ := hxs
  exact ⟨y, hy, a, b, ha, hb, hab, hxe⟩

/-- If `φ w` is below the maximum `φ y₀` of `φ` on the convex set `Y`, then the `φ`-maximal points
of `conv (Y ∪ {w})` are the `φ`-maximal points of `Y` (step (1) of the proof that faces
of `Y` stay faces of `X`). -/
theorem argmax_convexHull_insert_eq (hY : Convex ℝ Y) {φ : Module.Dual ℝ E} {y₀ : E}
    (hy₀ : y₀ ∈ Y) (hmax : ∀ y ∈ Y, φ y ≤ φ y₀) (hw : φ w < φ y₀) :
    {x ∈ convexHull ℝ (insert w Y) | ∀ x' ∈ convexHull ℝ (insert w Y), φ x' ≤ φ x} =
      {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y} := by
  have hle : ∀ x ∈ convexHull ℝ (insert w Y), φ x ≤ φ y₀ := fun x hx ↦
    convexHull_min (t := {z | φ z ≤ φ y₀}) (insert_subset hw.le hmax)
      (convex_halfSpace_le φ.isLinear _) hx
  ext x
  constructor
  · rintro ⟨hx, hxm⟩
    have hx₀ : φ y₀ ≤ φ x := hxm y₀ (subset_convexHull ℝ _ (mem_insert_of_mem w hy₀))
    obtain ⟨y, hy, a, b, ha, hb, hab, rfl⟩ := exists_mem_segment hY ⟨y₀, hy₀⟩ hx
    have hval : φ (a • w + b • y) = a * φ w + b * φ y := by simp
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_smul, one_smul, zero_add] at hxm ⊢
      exact ⟨hy, fun y' hy' ↦ hxm y' (subset_convexHull ℝ _ (mem_insert_of_mem w hy'))⟩
    · have e : a * φ y₀ + b * φ y₀ = φ y₀ := by rw [← add_mul, hab, one_mul]
      linarith [mul_lt_mul_of_pos_left hw ha', mul_le_mul_of_nonneg_left (hmax y hy) hb]
  · rintro ⟨hx, hxm⟩
    exact ⟨subset_convexHull ℝ _ (mem_insert_of_mem w hx),
      fun x' hx' ↦ (hle x' hx').trans (hxm y₀ hy₀)⟩

/-- If `φ w` is larger than `φ` on the convex set `Y`, then `w` is the only `φ`-maximal point of
`conv (Y ∪ {w})` (step (3) of the same proof). -/
theorem argmax_convexHull_insert_eq_singleton (hY : Convex ℝ Y) {φ : Module.Dual ℝ E}
    (hlt : ∀ y ∈ Y, φ y < φ w) :
    {x ∈ convexHull ℝ (insert w Y) | ∀ x' ∈ convexHull ℝ (insert w Y), φ x' ≤ φ x} = {w} := by
  have hle : ∀ x ∈ convexHull ℝ (insert w Y), φ x ≤ φ w := fun x hx ↦
    convexHull_min (t := {z | φ z ≤ φ w}) (insert_subset (le_refl (φ w)) fun y hy ↦ (hlt y hy).le)
      (convex_halfSpace_le φ.isLinear _) hx
  ext x
  constructor
  · rintro ⟨hx, hxm⟩
    have hw : φ w ≤ φ x := hxm w (subset_convexHull ℝ _ (mem_insert w Y))
    rcases Y.eq_empty_or_nonempty with rfl | hne
    · rwa [insert_empty_eq, convexHull_singleton] at hx
    obtain ⟨y, hy, a, b, ha, hb, hab, rfl⟩ := exists_mem_segment hY hne hx
    have hval : φ (a • w + b • y) = a * φ w + b * φ y := by simp
    rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · have e : a * φ w + b * φ w = φ w := by rw [← add_mul, hab, one_mul]
      linarith [mul_lt_mul_of_pos_left (hlt y hy) hb']
  · rintro rfl
    exact ⟨subset_convexHull ℝ _ (mem_insert _ Y), hle⟩

end ConvexHullInsert

namespace IsStacking

variable {X Y G : Set E} {w : E}

/-! ### Elementary consequences -/

/-- The polytope `Y` lies in the stacked polytope `X`. -/
theorem subset (h : IsStacking X Y G w) : Y ⊆ X :=
  h.eq_convexHull ▸ (subset_insert w Y).trans (subset_convexHull ℝ _)

/-- The facet `G` lies in `Y`. -/
theorem facet_subset (h : IsStacking X Y G w) : G ⊆ Y := by
  obtain ⟨K, hK, -⟩ := h.isFacet
  exact hK ▸ K.isFaceOf.isExtreme.subset

/-- The facet `G`, a simplex, is nonempty. -/
theorem nonempty_facet (h : IsStacking X Y G w) : G.Nonempty := by
  obtain ⟨m, s, hs⟩ := h.isSimplex
  refine ⟨s.points 0, ?_⟩
  rw [hs, ← Affine.Simplex.convexHull_eq_closedInterior]
  exact subset_convexHull ℝ _ (mem_range_self 0)

/-- The stacked point is not in `Y`: it is beyond `G`. -/
theorem notMem (h : IsStacking X Y G w) : w ∉ Y := fun hw ↦ by
  obtain ⟨φ, -, hlt⟩ := h.beyond
  exact lt_irrefl _ (hlt w hw)

/-- A stacking is a polytope: `X = conv (S ∪ {w})` for a
finite `S` with `Y = conv S`. -/
theorem polytopeSet_self (h : IsStacking X Y G w) : PolytopeSet X := by
  classical
  obtain ⟨S, hS⟩ := h.polytopeSet
  refine ⟨insert w S, ?_⟩
  rw [h.eq_convexHull, Finset.coe_insert, hS, insert_eq, insert_eq,
    convexHull_convexHull_union_right]

/-- A stacking has the affine span of the polytope stacked on, since `w ∈ aff Y`. -/
theorem affineSpan_eq (h : IsStacking X Y G w) : affineSpan ℝ X = affineSpan ℝ Y := by
  rw [h.eq_convexHull, affineSpan_convexHull, affineSpan_insert_eq_affineSpan ℝ h.mem_affineSpan]

/-- A stacking has the dimension of the polytope stacked on. -/
theorem finrank_vectorSpan_eq (h : IsStacking X Y G w) :
    finrank ℝ (vectorSpan ℝ X) = finrank ℝ (vectorSpan ℝ Y) := by
  rw [← direction_affineSpan, h.affineSpan_eq, direction_affineSpan]

/-! ### Faces of `Y` that survive (steps (1) and (2)) -/

/-- Facets other than `G` survive (step (1) of the proof): a facet
`H ≠ G` of `Y` is a face of `X`. If `φ` exposes `H` in `Y`, then `φ w < max_Y φ` because `w` is
beneath `H`, so `φ` exposes `H` in `X` as well. -/
theorem isFaceOf_of_rank_eq (h : IsStacking X Y G w) (H : Face Y)
    (hH : H.rank = finrank ℝ (vectorSpan ℝ Y)) (hHG : (H : Set E) ≠ G) :
    IsFaceOf (H : Set E) X := by
  rcases (H : Set E).eq_empty_or_nonempty with hHe | hne
  · rw [hHe]
    exact IsFaceOf.empty
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ E, (H : Set E) = {y ∈ Y | ∀ y' ∈ Y, φ y' ≤ φ y} :=
    H.isFaceOf.exists_eq_argmax h.polytopeSet hne
  obtain ⟨y₁, hy₁, hlt⟩ := h.beneath H hH hHG φ hφ
  obtain ⟨y₀, hy₀⟩ := hne
  rw [hφ] at hy₀
  have key := argmax_convexHull_insert_eq h.polytopeSet.convex hy₀.1 hy₀.2
    (hlt.trans_le (hy₀.2 y₁ hy₁))
  rw [h.eq_convexHull, hφ, ← key]
  exact isFaceOf_argmax (convex_convexHull ℝ _) φ

/-- Faces of `Y` other than `G` and `Y` survive (step (2) of the proof):
such a face `K` lies in a facet `H ≠ G` of `Y`, since it is the intersection of the facets
containing it (`IsFaceOf.eq_sInter_facets`); `H` is a face of `X`, and so is its face `K`. -/
theorem isFaceOf_of_ne (h : IsStacking X Y G w) (K : Face Y) (hKG : (K : Set E) ≠ G)
    (hKY : (K : Set E) ≠ Y) : IsFaceOf (K : Set E) X := by
  obtain ⟨H, hH, hHG, hKH⟩ : ∃ H : Face Y, H.rank = finrank ℝ (vectorSpan ℝ Y) ∧
      (H : Set E) ≠ G ∧ (K : Set E) ⊆ H := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ F : Face Y, F.rank = finrank ℝ (vectorSpan ℝ Y) → (K : Set E) ⊆ F →
        (F : Set E) = G := fun F hF hKF ↦ by
      by_contra hFG
      exact hcon F hF hFG hKF
    obtain ⟨F₀, hKF₀, hF₀⟩ := Face.exists_le_rank_eq_finrank h.polytopeSet K hKY
    apply hKG
    rw [IsFaceOf.eq_sInter_facets h.polytopeSet K hKY]
    refine Subset.antisymm ?_ fun x hx ↦ mem_iInter₂.2 fun F hF ↦ (hall F hF.1 hF.2).symm ▸ hx
    rw [← hall F₀ hF₀ hKF₀]
    exact biInter_subset_of_mem (show F₀ ∈ {F : Face Y | _} from ⟨hF₀, hKF₀⟩)
  exact (K.isFaceOf.of_subset H.isFaceOf hKH).trans (h.isFaceOf_of_rank_eq H hH hHG)

/-! ### Vertices (step (3)) -/

/-- The stacked point is a vertex of `X` (step (3) of the proof): the
functional of the beyond condition attains its maximum on `X` only at `w`. -/
theorem mem_extremePoints (h : IsStacking X Y G w) : w ∈ extremePoints ℝ X := by
  obtain ⟨φ, -, hlt⟩ := h.beyond
  have hF := isFaceOf_argmax (convex_convexHull ℝ (insert w Y)) φ
  rw [argmax_convexHull_insert_eq_singleton h.polytopeSet.convex hlt, ← h.eq_convexHull] at hF
  exact isExtreme_singleton.1 hF.isExtreme

/-- For `d ≥ 2`, a vertex of `Y` lies in a facet of `Y` other than `G`: it lies in at least `d`
facets (`PolytopeSet.finrank_le_natCard_facets_mem`). -/
private theorem exists_facet_ne_mem (h : IsStacking X Y G w)
    (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) {v : E} (hv : v ∈ extremePoints ℝ Y) :
    ∃ H : Face Y, H.rank = finrank ℝ (vectorSpan ℝ Y) ∧ (H : Set E) ≠ G ∧ v ∈ (H : Set E) := by
  have := h.polytopeSet.finite_face
  have hc := h.polytopeSet.finrank_le_natCard_facets_mem hv
  by_contra hcon
  push Not at hcon
  have hsub : Subsingleton
      {H : Face Y // H.rank = finrank ℝ (vectorSpan ℝ Y) ∧ v ∈ (H : Set E)} := by
    have hG : ∀ H : {H : Face Y // H.rank = finrank ℝ (vectorSpan ℝ Y) ∧ v ∈ (H : Set E)},
        ((H : Face Y) : Set E) = G := fun H ↦ by
      by_contra hne
      exact hcon H H.property.1 hne H.property.2
    exact ⟨fun H₁ H₂ ↦ Subtype.ext (SetLike.coe_injective ((hG H₁).trans (hG H₂).symm))⟩
  have := Finite.card_le_one_iff_subsingleton.2 hsub
  omega

/-- The vertices of a stacking: `V(X) = V(Y) ∪ {w}` for
`d = dim Y ≥ 2`. A vertex `v` of `Y` lies in a facet `H ≠ G`, which is a face of `X` by step (1),
so `v` is a vertex of `X`. For `d = 1` the vertex `G` of the segment `Y` is not a vertex of `X`. -/
theorem extremePoints_eq (h : IsStacking X Y G w) (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) :
    extremePoints ℝ X = insert w (extremePoints ℝ Y) := by
  refine Subset.antisymm (fun v hv ↦ ?_) (insert_subset h.mem_extremePoints fun v hv ↦ ?_)
  · have hv' : v ∈ insert w Y := by
      rw [h.eq_convexHull] at hv
      exact extremePoints_convexHull_subset hv
    rcases hv' with rfl | hvY
    · exact mem_insert v _
    · exact mem_insert_of_mem w
        (inter_extremePoints_subset_extremePoints_of_subset h.subset ⟨hvY, hv⟩)
  · obtain ⟨H, hH, hHG, hvH⟩ := h.exists_facet_ne_mem hd hv
    have h1 : v ∈ extremePoints ℝ (H : Set E) := by
      rw [show extremePoints ℝ (H : Set E) = _ from H.isFaceOf.extremePoints_eq]
      exact ⟨hvH, hv⟩
    rw [(h.isFaceOf_of_rank_eq H hH hHG).extremePoints_eq] at h1
    exact h1.2

/-- A stacking has one more vertex than the polytope stacked on, for `d ≥ 2`. -/
theorem ncard_extremePoints (h : IsStacking X Y G w) (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) :
    (extremePoints ℝ X).ncard = (extremePoints ℝ Y).ncard + 1 := by
  have hnot : w ∉ extremePoints ℝ Y := fun hw ↦ h.notMem (extremePoints_subset hw)
  rw [h.extremePoints_eq hd, ncard_insert_of_notMem hnot h.polytopeSet.extremePoints_finite]

/-- A stacking is not a simplex: for `d ≥ 2` it has
`f_0(Y) + 1 ≥ d + 2` vertices (`PolytopeSet.finrank_vectorSpan_add_one_le_ncard`). -/
theorem ncard_extremePoints_ne (h : IsStacking X Y G w) (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) :
    (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1 := by
  have h1 := h.polytopeSet.finrank_vectorSpan_add_one_le_ncard
    (h.nonempty_facet.mono h.facet_subset)
  rw [h.ncard_extremePoints hd, h.finrank_vectorSpan_eq]
  omega

/-- The simplex facet `G` has `d` vertices: `G = |s|` for an
affine `m`-simplex `s`, its rank is `m + 1 = d`, and its vertices are among the `m + 1` points of
`s`, while a polytope of dimension `m` has at least `m + 1` vertices. -/
theorem ncard_extremePoints_facet (h : IsStacking X Y G w) :
    (extremePoints ℝ G).ncard = finrank ℝ (vectorSpan ℝ Y) := by
  obtain ⟨K, hK, hrk⟩ := h.isFacet
  obtain ⟨m, s, hs⟩ := h.isSimplex
  have hG : G = convexHull ℝ (range s.points) := by
    rw [hs, Affine.Simplex.convexHull_eq_closedInterior]
  have hspan : finrank ℝ (vectorSpan ℝ G) = m := by
    rw [hG, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    exact s.independent.finrank_vectorSpan (by simp)
  have hrank : K.rank = m + 1 := by
    rw [K.rank_eq_finrank_vectorSpan_add_one (hK ▸ h.nonempty_facet), hK, hspan]
  have hub : (extremePoints ℝ G).ncard ≤ m + 1 := by
    calc (extremePoints ℝ G).ncard ≤ (range s.points).ncard :=
          ncard_le_ncard (hG ▸ extremePoints_convexHull_subset) (finite_range _)
      _ = m + 1 := by rw [ncard_range_of_injective s.independent.injective]; simp
  have hGP : PolytopeSet G := hs ▸ polytopeSet_closedInterior s
  have hlb := hGP.finrank_vectorSpan_add_one_le_ncard h.nonempty_facet
  omega

/-! ### `G` and `Y` are not faces of `X` (step (4)) -/

/-- The facet stacked on is not a face of the stacking (step (4) of the proof). If `ψ` exposed `G`
in `X`, it would also expose `G` in `Y`, so by `PolytopeSet.exists_pos_sub_eq_mul_sub_of_facet`
`ψ w - ψ g` would be a positive multiple of `φ w - φ g > 0` for the functional `φ` of the beyond
condition and `g ∈ G`; but `ψ w ≤ ψ g`. -/
theorem not_isFaceOf_facet (h : IsStacking X Y G w) : ¬ IsFaceOf G X := by
  intro hGX
  obtain ⟨φ, hφ, hlt⟩ := h.beyond
  obtain ⟨K, hK, hrk⟩ := h.isFacet
  obtain ⟨g, hg⟩ := h.nonempty_facet
  obtain ⟨ψ, hψ⟩ := hGX.exists_eq_argmax h.polytopeSet_self ⟨g, hg⟩
  have hgψ : g ∈ X ∧ ∀ x' ∈ X, ψ x' ≤ ψ g := by
    rw [hψ] at hg
    exact hg
  have hψY : (K : Set E) = {y ∈ Y | ∀ y' ∈ Y, ψ y' ≤ ψ y} := by
    rw [hK]
    ext y
    constructor
    · intro hy
      have hy' := hy
      rw [hψ] at hy'
      exact ⟨h.facet_subset hy, fun y' hy'' ↦ hy'.2 y' (h.subset hy'')⟩
    · rintro ⟨hy, hymax⟩
      rw [hψ]
      exact ⟨h.subset hy, fun x' hx' ↦ (hgψ.2 x' hx').trans (hymax g (h.facet_subset hg))⟩
  obtain ⟨t, ht, hrel⟩ :=
    h.polytopeSet.exists_pos_sub_eq_mul_sub_of_facet K hrk (hK.trans hφ) hψY
  have e := hrel g (hK ▸ hg) w h.mem_affineSpan
  have h1 : 0 < φ w - φ g := sub_pos.2 (hlt g (h.facet_subset hg))
  have h2 : ψ w ≤ ψ g := hgψ.2 w (h.eq_convexHull ▸ subset_convexHull ℝ _ (mem_insert w Y))
  nlinarith [mul_pos ht h1]

/-- The polytope stacked on is not a face of the stacking (step (4) of the proof): otherwise its
face `G` would be one. -/
theorem not_isFaceOf_self (h : IsStacking X Y G w) : ¬ IsFaceOf Y X := fun hYX ↦ by
  obtain ⟨K, hK, -⟩ := h.isFacet
  exact h.not_isFaceOf_facet (hK ▸ K.isFaceOf.trans hYX)

end IsStacking

end KalaiD5
