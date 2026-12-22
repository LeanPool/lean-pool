/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceStructure
public import LeanPool.KalaiD5.Geometry.VertexFigure

/-!
# Vertex figures II: faces through a vertex and faces of the vertex figure

Setting of `KalaiD5.Geometry.VertexFigure`: `X` is a polytope in a real vector space, `v` a vertex
of `X`, and `g w < δ < g v` for every other vertex `w`. Write `Π = {x | g x = δ}` and
`q_w = lineMap v w t_w` with `t_w = (g v - δ) / (g v - g w) ∈ (0, 1)`, the point where the segment
`[v, w]` crosses `Π`. The vertex figure is `X ∩ Π`. For faces `K ∋ v` of `X`:
* `PolytopeSet.eq_convexHull_insert_of_inter_hyperplane` (c), the inverse formula:
  `K = conv ({v} ∪ {w | q_w ∈ K ∩ Π})`. For another vertex `w`, the interior point `q_w` of
  `[v, w]` lies in `K` iff `w` does, so these are exactly the vertices of `K`;
* `PolytopeSet.inter_hyperplane_subset_iff` (c): `K₁ ∩ Π ⊆ K₂ ∩ Π ↔ K₁ ⊆ K₂`. Hence `K ↦ K ∩ Π` is
  injective, and it and its inverse preserve inclusion;
* `PolytopeSet.exists_isFaceOf_inter_hyperplane_eq` (c): every face `K'` of `X ∩ Π` is some
  `K ∩ Π`. For `K' = ∅` take `K = {v}`. Otherwise `K'` is where some `ψ` is maximal on `X ∩ Π`
  (`IsFaceOf.exists_eq_argmax`), and `K` is where `ψ + κ g` is maximal on `X`, with `κ` chosen so
  that `v` and `K'` give the same value;
* `Face.rank_inter_hyperplane_add_one` (d): `rk (K ∩ Π) + 1 = rk K`, since
  `aff K = aff ({v} ∪ (K ∩ Π))` and `v ∉ Π`. With `K = X` this is `rk (X / v) + 1 = rk X`.

That `K ∩ Π` is a face of `X ∩ Π` is `IsFaceOf.inter_convex`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {v : E} {g : Module.Dual ℝ E}
  {δ : ℝ}

namespace PolytopeSet

/-- For a face `K ∋ v` of `X` and a point `w ∈ X` with `g w < δ`, the crossing point `q_w` lies in
`K ∩ Π` iff `w ∈ K`. -/
private theorem lineMap_cut_mem_iff {K : Set E} (hK : IsFaceOf K X) (hvK : v ∈ K)
    (hδ : δ < g v) {w : E} (hw : w ∈ X) (hgw : g w < δ) :
    AffineMap.lineMap v w ((g v - δ) / (g v - g w)) ∈ K ∩ {x | g x = δ} ↔ w ∈ K := by
  obtain ⟨h0, h1⟩ := cut_param_mem hδ hgw
  rw [mem_inter_iff, hK.lineMap_mem_iff hvK hw h0 h1]
  exact and_iff_left (apply_lineMap_cut g δ (hgw.trans hδ).ne)

/-- The vertices of a face `K ∋ v` of `X` are `v` and the other vertices `w` of `X` with
`q_w ∈ K ∩ Π`. -/
private theorem insert_eq_inter_extremePoints (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) {K : Set E} (hK : IsFaceOf K X)
    (hvK : v ∈ K) :
    insert v {w | w ∈ Set.extremePoints ℝ X ∧ w ≠ v ∧
      AffineMap.lineMap v w ((g v - δ) / (g v - g w)) ∈ K ∩ {x | g x = δ}} =
      K ∩ Set.extremePoints ℝ X := by
  ext w
  by_cases hwv : w = v
  · subst hwv
    exact iff_of_true (mem_insert w _) ⟨hvK, hv⟩
  have hiff := fun hw ↦ lineMap_cut_mem_iff hK hvK hδ (extremePoints_subset hw) (hW w hw hwv)
  refine ⟨fun h ↦ ?_, fun ⟨hwK, hw⟩ ↦ mem_insert_of_mem v ⟨hw, hwv, (hiff hw).2 hwK⟩⟩
  obtain ⟨hw, -, hq⟩ := (mem_insert_iff.1 h).resolve_left hwv
  exact ⟨(hiff hw).1 hq, hw⟩

/-- The inverse formula: a face `K` of `X` containing `v` is the
convex hull of `v` and the other vertices `w` whose crossing points
`q_w = lineMap v w ((g v - δ) / (g v - g w))` lie in `K ∩ {g = δ}`. -/
theorem eq_convexHull_insert_of_inter_hyperplane (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) {K : Set E} (hK : IsFaceOf K X)
    (hvK : v ∈ K) :
    K = convexHull ℝ (insert v {w | w ∈ Set.extremePoints ℝ X ∧ w ≠ v ∧
      AffineMap.lineMap v w ((g v - δ) / (g v - g w)) ∈ K ∩ {x | g x = δ}}) := by
  rw [insert_eq_inter_extremePoints hv hδ hW hK hvK, hK.convexHull_inter_extremePoints hX]

/-- For faces `K₁, K₂` of `X` containing `v`,
`K₁ ∩ {g = δ} ⊆ K₂ ∩ {g = δ}` iff `K₁ ⊆ K₂`. In particular `K ↦ K ∩ {g = δ}` is injective on the
faces containing `v`, and it and its inverse preserve inclusion. -/
theorem inter_hyperplane_subset_iff (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X)
    (hδ : δ < g v) (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) {K₁ K₂ : Set E}
    (h₁ : IsFaceOf K₁ X) (h₂ : IsFaceOf K₂ X) (hv₁ : v ∈ K₁) (hv₂ : v ∈ K₂) :
    K₁ ∩ {x | g x = δ} ⊆ K₂ ∩ {x | g x = δ} ↔ K₁ ⊆ K₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ inter_subset_inter_left _ h⟩
  refine (hX.eq_convexHull_insert_of_inter_hyperplane hv hδ hW h₁ hv₁).trans_subset
    ((convexHull_mono (insert_subset_insert ?_)).trans_eq
      (hX.eq_convexHull_insert_of_inter_hyperplane hv hδ hW h₂ hv₂).symm)
  rintro w ⟨hw, hwv, hq⟩
  exact ⟨hw, hwv, h hq⟩

/-- Surjectivity: every face `K'` of the vertex figure
`X ∩ {g = δ}` is `K ∩ {g = δ}` for some face `K` of `X` containing `v`. -/
theorem exists_isFaceOf_inter_hyperplane_eq (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) {K' : Set E}
    (hK' : IsFaceOf K' (X ∩ {x | g x = δ})) :
    ∃ K, IsFaceOf K X ∧ v ∈ K ∧ K ∩ {x | g x = δ} = K' := by
  rcases K'.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨{v}, ⟨convex_singleton v, isExtreme_singleton.2 hv⟩, mem_singleton v, ?_⟩
    refine eq_empty_iff_forall_notMem.2 fun x ⟨hxv, hx⟩ ↦ hδ.ne ?_
    rw [mem_singleton_iff.1 hxv] at hx
    exact hx.symm
  obtain ⟨ψ, rfl⟩ := hK'.exists_eq_argmax (hX.polytopeSet_inter_hyperplane hv hδ hW) ⟨x₀, hx₀⟩
  -- `φ = ψ + κ g` takes the value `ψ x₀ + κ δ` both at `v` and on `K'`.
  set κ := (ψ x₀ - ψ v) / (g v - δ)
  have hκ : κ * (g v - δ) = ψ x₀ - ψ v := div_mul_cancel₀ _ (sub_ne_zero.2 hδ.ne')
  set φ : Module.Dual ℝ E := ψ + κ • g
  have hφ : ∀ y, φ y = ψ y + κ * g y := fun y ↦ rfl
  have hφv : φ v = ψ x₀ + κ * δ := by
    rw [hφ]
    linarith
  -- `φ ≤ φ v` on the vertices of `X`, hence on `X`: on the segment `[v, w]` the value of `φ` at
  -- the crossing point `q_w ∈ X ∩ Π` is at most `ψ x₀ + κ δ`.
  have hle : ∀ y ∈ X, φ y ≤ φ v := by
    intro y hy
    rw [← hX.convexHull_extremePoints] at hy
    refine convexHull_min (fun w hw ↦ ?_) (convex_halfSpace_le φ.isLinear (φ v)) hy
    by_cases hwv : w = v
    · rw [hwv]
      exact le_refl (φ v)
    have hgw := hW w hw hwv
    obtain ⟨h0, h1⟩ := cut_param_mem hδ hgw
    set t := (g v - δ) / (g v - g w)
    have hq : AffineMap.lineMap v w t ∈ X ∩ {x | g x = δ} :=
      ⟨hX.convex.lineMap_mem (extremePoints_subset hv) (extremePoints_subset hw) ⟨h0.le, h1.le⟩,
        apply_lineMap_cut g δ (hgw.trans hδ).ne⟩
    have hψq := hx₀.2 _ hq
    have hφq : φ (AffineMap.lineMap v w t) = φ v + t * (φ w - φ v) := by
      rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
      ring
    rw [hφ, hq.2] at hφq
    change φ w ≤ φ v
    nlinarith
  refine ⟨{x ∈ X | ∀ y ∈ X, φ y ≤ φ x}, isFaceOf_argmax hX.convex φ,
    ⟨extremePoints_subset hv, hle⟩, ?_⟩
  ext x
  refine ⟨fun ⟨⟨hxX, hxmax⟩, hxδ⟩ ↦ ⟨⟨hxX, hxδ⟩, fun y hy ↦ ?_⟩,
    fun ⟨⟨hxX, hxδ⟩, hxmax⟩ ↦ ⟨⟨hxX, fun y hy ↦ ?_⟩, hxδ⟩⟩
  · have := hxmax y hy.1
    rw [hφ, hφ, hy.2, show g x = δ from hxδ] at this
    linarith
  · have hψx : ψ x = ψ x₀ := le_antisymm (hx₀.2 x ⟨hxX, hxδ⟩) (hxmax x₀ hx₀.1)
    have hφx : φ x = φ v := by rw [hφ, hφv, hψx, show g x = δ from hxδ]
    exact hφx ▸ hle y hy

end PolytopeSet

namespace Face

/-- For a face `K` of `X` containing `v`, the face
`K' = K ∩ {g = δ}` of the vertex figure has `rk K' + 1 = rk K`. With `K = X` this gives
`rk (X ∩ {g = δ}) + 1 = rk X`. -/
theorem rank_inter_hyperplane_add_one (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X)
    (hδ : δ < g v) (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) (K : Face X)
    (K' : Face (X ∩ {x | g x = δ})) (hvK : v ∈ (K : Set E))
    (hK' : (K' : Set E) = (K : Set E) ∩ {x | g x = δ}) : K'.rank + 1 = K.rank := by
  have hKeq :=
    hX.eq_convexHull_insert_of_inter_hyperplane hv hδ hW (K := (K : Set E)) K.isFaceOf hvK
  rw [← hK'] at hKeq
  rcases (K' : Set E).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · -- No crossing point lies in `K`, so `K = {v}`.
    have hKv : (K : Set E) = {v} := by
      rw [hKeq, he]
      simp only [mem_empty_iff_false, and_false, ofPred_false, insert_empty_eq,
        convexHull_singleton]
    rw [(rank_eq_zero_iff K').2 he, rank_eq_finrank_vectorSpan_add_one K
      (hKv ▸ singleton_nonempty v), hKv, vectorSpan_singleton, finrank_bot]
  have hK'K : (K' : Set E) ⊆ K := hK'.subset.trans inter_subset_left
  have hpK : p ∈ (K : Set E) := hK'K hp
  have hpδ : g p = δ := (hK'.subset hp).2
  rw [rank_eq_finrank_vectorSpan_add_one K' ⟨p, hp⟩, rank_eq_finrank_vectorSpan_add_one K ⟨p, hpK⟩]
  -- `aff K = aff ({v} ∪ K')`: each vertex `w ≠ v` of `K` lies on the line through `v` and `q_w`.
  have haff : affineSpan ℝ (K : Set E) = affineSpan ℝ (insert v (K' : Set E)) := by
    refine le_antisymm (affineSpan_le.2 ?_) (affineSpan_mono ℝ (insert_subset hvK hK'K))
    rw [hKeq]
    refine convexHull_min (insert_subset (subset_affineSpan ℝ _ (mem_insert v _)) ?_)
      (affineSpan ℝ _).convex
    rintro w ⟨hw, hwv, hq⟩
    obtain ⟨h0, -⟩ := PolytopeSet.cut_param_mem hδ (hW w hw hwv)
    set t := (g v - δ) / (g v - g w)
    have hw' : w = AffineMap.lineMap v (AffineMap.lineMap v w t) t⁻¹ := by
      rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ h0.ne', AffineMap.lineMap_apply_one]
    rw [hw']
    exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ (mem_insert v _))
      (subset_affineSpan ℝ _ (mem_insert_of_mem v hq))
  have hle : Module.finrank ℝ (vectorSpan ℝ (K : Set E)) ≤
      Module.finrank ℝ (vectorSpan ℝ (K' : Set E)) + 1 := by
    rw [← direction_affineSpan, haff, ← affineSpan_insert_affineSpan, direction_affineSpan,
      ← direction_affineSpan ℝ (K' : Set E)]
    exact finrank_vectorSpan_insert_le _ v
  -- `g` is constant on `K'` but not at `v`, so `v - p ∉ vectorSpan K'`.
  have hlt : Module.finrank ℝ (vectorSpan ℝ (K' : Set E)) <
      Module.finrank ℝ (vectorSpan ℝ (K : Set E)) := by
    have := (K.isFaceOf.polytopeSet hX).finiteDimensional_vectorSpan
    refine Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (vectorSpan_mono ℝ hK'K) fun h ↦ hδ.ne' ?_)
    have hker : vectorSpan ℝ (K' : Set E) ≤ LinearMap.ker g := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change g (a - b) = 0
      rw [map_sub, (hK'.subset ha).2,
        (hK'.subset hb).2, sub_self]
    have hmem := hker (h ▸ vsub_mem_vectorSpan ℝ hvK hpK)
    rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, hpδ, sub_eq_zero] at hmem
  omega

end Face

end KalaiD5
