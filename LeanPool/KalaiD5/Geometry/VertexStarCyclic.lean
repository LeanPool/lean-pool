/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.Geometry.VertexStar

/-!
# The cyclic star of a vertex of a three-polytope

Setting: `X` is a polytope with three-dimensional vector span in a real vector space `E` (no
finite-dimension assumption), `x` a vertex of `X`, and `g w < δ < g x` for every other vertex `w`.
Write `Π = {z | g z = δ}`, `Q = X ∩ Π` for the vertex figure, and
`q_y = lineMap x y ((g x - δ) / (g x - g y))` for the point where `[x, y]` crosses `Π`.

* `PolytopeSet.exists_cyclic_vertexStar`: the neighbours of `x` can be listed cyclically as
  `w₀, …, w_{k+2}` and the 2-faces (faces of rank `3`) through `x` as `C₀, …, C_{k+2}`, without
  repetition, so that `C_i ∩ Π` is the edge `[q_{w_i}, q_{w_{i+1}}]` of `Q`, the neighbours of `x`
  in `C_i` are exactly `w_i` and `w_{i+1}`, and the points `q_{w_i}` are listed positively for an
  alternating form `A`.

Proof. `Q` is a polygon (`Face.rank_inter_hyperplane_add_one` for the top face). Its vertices are
the points `q_w` for the edges `[x, w]` (`PolytopeSet.extremePoints_inter_hyperplane`), listed
positively by `PolytopeSet.exists_oriented_listing`. Its edges are the consecutive pairs
(`PolytopeSet.isEdge_iff_of_oriented_listing`). They are the sections of the 2-faces through `x`
(`PolytopeSet.exists_isFaceOf_inter_hyperplane_eq`, `PolytopeSet.inter_hyperplane_subset_iff`, and
the rank shift). For a face `K ∋ x` and a vertex `y ≠ x`, `y ∈ K` iff `q_y ∈ K`
(`IsFaceOf.lineMap_mem_iff`). A vertex of `Q` on an edge of `Q` is one of its endpoints.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Indices modulo `n + 3` -/

private lemma fin_val_add_one (n : ℕ) (i : Fin (n + 3)) :
    (i + 1).val = if i.val = n + 2 then 0 else i.val + 1 := by
  rw [Fin.val_add_one]
  simp [Fin.ext_iff]

private lemma fin_add_one_add_one_ne {n : ℕ} (i : Fin (n + 3)) : i + 1 + 1 ≠ i := by
  intro h
  have := congrArg Fin.val h
  have h₁ := fin_val_add_one n i
  have h₂ := fin_val_add_one n (i + 1)
  have := i.isLt
  split_ifs at h₁ h₂ <;> omega

/-! ### An alternating form on a plane -/

/-- A set with two-dimensional vector span carries an alternating form that is nonzero on its
vector span: extend the two coordinate functionals `φ₁, φ₂` of a basis of the plane to `E` and take
`φ₁ ⊗ φ₂ - φ₂ ⊗ φ₁`. This repeats the private lemma of `KalaiD5.Geometry.PolygonEdges` used by
`PolytopeSet.exists_polygon_labelling`. -/
private lemma exists_alt_ne_zero {C : Set E} (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) :
    ∃ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) ∧
      ∃ u ∈ vectorSpan ℝ C, ∃ w ∈ vectorSpan ℝ C, A u w ≠ 0 := by
  have : Module.Finite ℝ (vectorSpan ℝ C) := Module.finite_of_finrank_eq_succ h2
  let b := Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ C) h2
  obtain ⟨φ₁, hφ₁⟩ := LinearMap.exists_extend (b.coord 0)
  obtain ⟨φ₂, hφ₂⟩ := LinearMap.exists_extend (b.coord 1)
  let A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v ↦ φ₁ u * φ₂ v - φ₂ u * φ₁ v)
    (fun u u' v ↦ by simp only [map_add]; ring)
    (fun c u v ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun u v v' ↦ by simp only [map_add]; ring)
    (fun c u v ↦ by simp only [map_smul, smul_eq_mul]; ring)
  have hb : ∀ (φ : E →ₗ[ℝ] ℝ) (i j : Fin 2), φ ∘ₗ (vectorSpan ℝ C).subtype = b.coord i →
      φ (b j : E) = if j = i then 1 else 0 := fun φ i j h ↦ by
    have := LinearMap.congr_fun h (b j)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply] at this
    simp only [this, eq_comm]
  refine ⟨A, fun u ↦ by simp [A]; ring, b 0, (b 0).property, b 1, (b 1).property, ?_⟩
  have h₁₀ := hb φ₁ 0 0 hφ₁
  have h₁₁ := hb φ₁ 0 1 hφ₁
  have h₂₀ := hb φ₂ 1 0 hφ₂
  have h₂₁ := hb φ₂ 1 1 hφ₂
  simp only [A, LinearMap.mk₂_apply, h₁₀, h₁₁, h₂₀, h₂₁]
  simp

/-! ### Crossing points of the edges at `x` -/

namespace PolytopeSet

variable {X : Set E} {x : E} {g : Module.Dual ℝ E} {δ : ℝ}

/-- For a face `K ∋ x` of `X` and a vertex `y ≠ x` of `X`, the crossing point `q_y` lies in `K` iff
`y` does, because `q_y` lies in the open segment `(x, y)`. -/
private theorem lineMap_cut_mem_face_iff (hδ : δ < g x)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ x → g w < δ) {K : Set E} (hK : IsFaceOf K X)
    (hxK : x ∈ K) {y : E} (hy : y ∈ Set.extremePoints ℝ X) (hyx : y ≠ x) :
    AffineMap.lineMap x y ((g x - δ) / (g x - g y)) ∈ K ↔ y ∈ K := by
  obtain ⟨h0, h1⟩ := cut_param_mem hδ (hW y hy hyx)
  exact hK.lineMap_mem_iff hxK (extremePoints_subset hy) h0 h1

/-- Distinct edges `[x, y]`, `[x, y']` of `X` have distinct crossing points: if `q_y = q_{y'}`, then
`q_y` lies in the edge `[x, y']`, hence so does the vertex `y`, which is therefore an endpoint. -/
private theorem eq_of_lineMap_cut_eq (hδ : δ < g x)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ x → g w < δ) {y y' : E} (hy : IsEdge X x y)
    (hy' : IsEdge X x y')
    (h : AffineMap.lineMap x y ((g x - δ) / (g x - g y)) =
      AffineMap.lineMap x y' ((g x - δ) / (g x - g y'))) : y = y' := by
  obtain ⟨hxy, -⟩ := isEdge_iff_isFaceOf_segment.1 hy
  obtain ⟨hxy', hK⟩ := isEdge_iff_isFaceOf_segment.1 hy'
  have hxK : x ∈ segment ℝ x y' := left_mem_segment ℝ x y'
  have hyv := hy.mem_extremePoints_right
  have hyK : y ∈ segment ℝ x y' := by
    rw [← lineMap_cut_mem_face_iff hδ hW hK hxK hyv (Ne.symm hxy), h,
      lineMap_cut_mem_face_iff hδ hW hK hxK hy'.mem_extremePoints_right (Ne.symm hxy')]
    exact right_mem_segment ℝ x y'
  have : y ∈ Set.extremePoints ℝ (segment ℝ x y') := hK.extremePoints_eq ▸ ⟨hyK, hyv⟩
  rw [extremePoints_segment] at this
  rcases this with h' | h'
  exacts [absurd h' (Ne.symm hxy), h']

/-- Let `K ∋ x` be a face of `X` whose section `K ∩ Π` is the segment `[q_a, q_b]` for edges
`[x, a]`, `[x, b]` of `X`. Then an edge `[x, y]` of `X` lies in `K` iff `y = a` or `y = b`: the
vertex `q_y` of the vertex figure on the face `[q_a, q_b]` is one of its endpoints. -/
private theorem isEdge_mem_iff_of_inter_hyperplane_eq (hX : PolytopeSet X)
    (hx : x ∈ Set.extremePoints ℝ X) (hδ : δ < g x)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ x → g w < δ) {K : Set E} (hK : IsFaceOf K X)
    (hxK : x ∈ K) {a b : E} (ha : IsEdge X x a) (hb : IsEdge X x b)
    (hKab : K ∩ {z | g z = δ} = segment ℝ (AffineMap.lineMap x a ((g x - δ) / (g x - g a)))
      (AffineMap.lineMap x b ((g x - δ) / (g x - g b))))
    {y : E} (hy : IsEdge X x y) : y ∈ K ↔ y = a ∨ y = b := by
  have hcut : ∀ {u : E}, IsEdge X x u →
      (AffineMap.lineMap x u ((g x - δ) / (g x - g u)) ∈ K ∩ {z | g z = δ} ↔ u ∈ K) := by
    intro u hu
    have hxu := (isEdge_iff_isFaceOf_segment.1 hu).1
    have hu' := hu.mem_extremePoints_right
    rw [mem_inter_iff, lineMap_cut_mem_face_iff hδ hW hK hxK hu' (Ne.symm hxu)]
    exact and_iff_left (apply_lineMap_cut g δ ((hW u hu' (Ne.symm hxu)).trans hδ).ne)
  rw [← hcut hy]
  constructor
  · intro hqy
    have hqV : AffineMap.lineMap x y ((g x - δ) / (g x - g y)) ∈
        Set.extremePoints ℝ (X ∩ {z | g z = δ}) := by
      rw [hX.extremePoints_inter_hyperplane hx hδ hW]
      exact ⟨y, hy, rfl⟩
    have hface : IsFaceOf (K ∩ {z | g z = δ}) (X ∩ {z | g z = δ}) :=
      hK.inter_convex (convex_hyperplane g.isLinear δ)
    have : AffineMap.lineMap x y ((g x - δ) / (g x - g y)) ∈
        Set.extremePoints ℝ (K ∩ {z | g z = δ}) := hface.extremePoints_eq ▸ ⟨hqy, hqV⟩
    rw [hKab, extremePoints_segment] at this
    rcases this with h | h
    exacts [Or.inl (eq_of_lineMap_cut_eq hδ hW hy ha h),
      Or.inr (eq_of_lineMap_cut_eq hδ hW hy hb h)]
  · rintro (rfl | rfl)
    · exact hKab ▸ left_mem_segment ℝ _ _
    · exact hKab ▸ right_mem_segment ℝ _ _

/-- The vertex figure of a vertex of a polytope with three-dimensional vector span is a nonempty
polygon: `rk (X ∩ Π) + 1 = rk X = 4`. -/
private theorem finrank_vectorSpan_inter_hyperplane (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (hx : x ∈ Set.extremePoints ℝ X)
    (hδ : δ < g x) (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ x → g w < δ) :
    (X ∩ {z | g z = δ}).Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ (X ∩ {z | g z = δ})) = 2 := by
  have hQ := hX.polytopeSet_inter_hyperplane hx hδ hW
  let T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let T' : Face (X ∩ {z | g z = δ}) := ⟨_, IsFaceOf.self hQ.convex⟩
  have hrank := Face.rank_inter_hyperplane_add_one hX hx hδ hW T T' hx.1 rfl
  rw [Face.rank_eq_finrank_vectorSpan_add_one T ⟨x, hx.1⟩] at hrank
  change T'.rank + 1 = Module.finrank ℝ (vectorSpan ℝ X) + 1 at hrank
  have hne : (X ∩ {z | g z = δ}).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    rw [(Face.rank_eq_zero_iff T').2 h] at hrank
    omega
  refine ⟨hne, ?_⟩
  rw [Face.rank_eq_finrank_vectorSpan_add_one T' hne] at hrank
  change Module.finrank ℝ (vectorSpan ℝ (X ∩ {z | g z = δ})) + 1 + 1 = _ at hrank
  omega

end PolytopeSet

/-! ### The cyclic star -/

/-- **The cyclic star of a vertex**. Let `X` be a polytope with three-dimensional vector span, `x`
a vertex of `X`, and `g w < δ < g x` for every other vertex `w` of `X`; write
`q_y = lineMap x y ((g x - δ) / (g x - g y))`. There are `k`, a list `w₀, …, w_{k+2}` of points,
a list `C₀, …, C_{k+2}` of faces of `X`, and an alternating form `A`, such that, with indices
modulo `k + 3`:
* both lists are without repetition;
* the `w_i` are exactly the other endpoints of the edges of `X` at `x`;
* the `C_i` are exactly the faces of rank `3` (the 2-faces) of `X` containing `x`;
* an edge `[x, y]` lies in `C_i` iff `y = w_i` or `y = w_{i+1}`;
* `C_i ∩ {g = δ}` is the segment `[q_{w_i}, q_{w_{i+1}}]`;
* `A (q_{w_j} - q_{w_i}) (q_{w_l} - q_{w_i}) > 0` for `i < j < l`.

The cyclic order is that of the vertex figure `X ∩ {g = δ}`, a polygon, listed positively by
`PolytopeSet.exists_oriented_listing`; no plane graph or rotation system is used. -/
theorem PolytopeSet.exists_cyclic_vertexStar {X : Set E} (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) {x : E} (hx : x ∈ Set.extremePoints ℝ X)
    {g : Module.Dual ℝ E} {δ : ℝ} (hδ : δ < g x)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ x → g w < δ) :
    ∃ (k : ℕ) (w : Fin (k + 3) → E) (C : Fin (k + 3) → Face X) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ),
      (∀ u, A u u = 0) ∧ Function.Injective w ∧ Function.Injective C ∧
      (∀ y, IsEdge X x y ↔ y ∈ Set.range w) ∧
      (∀ D : Face X, D.rank = 3 → x ∈ (D : Set E) → D ∈ Set.range C) ∧
      (∀ i, (C i).rank = 3 ∧ x ∈ (C i : Set E)) ∧
      (∀ i y, IsEdge X x y → (y ∈ (C i : Set E) ↔ y = w i ∨ y = w (i + 1))) ∧
      (∀ i, (C i : Set E) ∩ {z | g z = δ} =
        segment ℝ (AffineMap.lineMap x (w i) ((g x - δ) / (g x - g (w i))))
          (AffineMap.lineMap x (w (i + 1)) ((g x - δ) / (g x - g (w (i + 1)))))) ∧
      (∀ i j l : Fin (k + 3), i < j → j < l →
        0 < A (AffineMap.lineMap x (w j) ((g x - δ) / (g x - g (w j))) -
            AffineMap.lineMap x (w i) ((g x - δ) / (g x - g (w i))))
          (AffineMap.lineMap x (w l) ((g x - δ) / (g x - g (w l))) -
            AffineMap.lineMap x (w i) ((g x - δ) / (g x - g (w i))))) := by
  -- (1) The vertex figure `Q = X ∩ Π` is a polygon whose vertices are the crossing points.
  have hQ := hX.polytopeSet_inter_hyperplane hx hδ hW
  obtain ⟨hQne, h2⟩ := finrank_vectorSpan_inter_hyperplane hX h3 hx hδ hW
  have hVQ := hX.extremePoints_inter_hyperplane hx hδ hW
  -- (2) List the vertices of `Q` positively, and name the edges `[x, w_i]` they come from.
  obtain ⟨A, hAalt, hA⟩ := exists_alt_ne_zero h2
  obtain ⟨p₀, hp₀⟩ := hQ.extremePoints_nonempty hQne
  obtain ⟨n, p, hpinj, hprange, -, hpos⟩ := hQ.exists_oriented_listing h2 A hAalt hA hp₀
  have hpV : ∀ i, p i ∈ (fun w => AffineMap.lineMap x w ((g x - δ) / (g x - g w))) ''
      {w | IsEdge X x w} := fun i ↦ hVQ ▸ hprange ▸ mem_range_self i
  choose w hwedge hwq using hpV
  have hwq' : ∀ i, AffineMap.lineMap x (w i) ((g x - δ) / (g x - g (w i))) = p i := hwq
  have hwinj : Function.Injective w := fun i j h ↦ hpinj (by rw [← hwq', ← hwq', h])
  -- The edges of `Q` are the consecutive pairs; each is the section of a face `K_i ∋ x` of `X`.
  have hQedge : ∀ i, (p i ≠ p (i + 1)) ∧ IsFaceOf (segment ℝ (p i) (p (i + 1))) _ := fun i ↦
    isEdge_iff_isFaceOf_segment.1
      ((hQ.isEdge_iff_of_oriented_listing h2 A hAalt hpinj hprange hpos).2
        ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
  choose K hK hxK hKeq using fun i ↦
    hX.exists_isFaceOf_inter_hyperplane_eq hx hδ hW (hQedge i).2
  have hKeq' : ∀ i, K i ∩ {z | g z = δ} =
      segment ℝ (AffineMap.lineMap x (w i) ((g x - δ) / (g x - g (w i))))
        (AffineMap.lineMap x (w (i + 1)) ((g x - δ) / (g x - g (w (i + 1))))) := fun i ↦ by
    rw [hwq', hwq', hKeq i]
  have hmem : ∀ i y, IsEdge X x y → (y ∈ K i ↔ y = w i ∨ y = w (i + 1)) := fun i _ hy ↦
    isEdge_mem_iff_of_inter_hyperplane_eq hX hx hδ hW (hK i) (hxK i) (hwedge i) (hwedge (i + 1))
      (hKeq' i) hy
  refine ⟨n, w, fun i ↦ ⟨K i, hK i⟩, A, hAalt, hwinj, ?_, ?_, ?_, fun i ↦ ⟨?_, hxK i⟩, hmem,
    hKeq', ?_⟩
  · -- The faces `C_i` are distinct: `C_i` contains `w_i` and `w_{i+1}` and no other neighbour.
    intro i j hij
    have hKij : K i = K j := congrArg (fun D : Face X ↦ (D : Set E)) hij
    have h₁ := (hmem j (w i) (hwedge i)).1 (hKij ▸ (hmem i (w i) (hwedge i)).2 (Or.inl rfl))
    have h₂ := (hmem j (w (i + 1)) (hwedge (i + 1))).1
      (hKij ▸ (hmem i (w (i + 1)) (hwedge (i + 1))).2 (Or.inr rfl))
    rcases h₁ with h₁ | h₁
    · exact hwinj h₁
    rcases h₂ with h₂ | h₂
    · exact absurd (by rw [← hwinj h₁, hwinj h₂]) (fin_add_one_add_one_ne j)
    · exact add_right_cancel (hwinj h₂)
  · -- The neighbours of `x` are the `w_i`: their crossing points are the vertices of `Q`.
    intro y
    refine ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hwedge i⟩
    have hqy : AffineMap.lineMap x y ((g x - δ) / (g x - g y)) ∈ Set.range p := by
      rw [hprange, hVQ]
      exact ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hqy
    exact ⟨i, eq_of_lineMap_cut_eq hδ hW (hwedge i) hy ((hwq' i).trans hi)⟩
  · -- Every 2-face `D ∋ x` is some `C_i`: its section is an edge of `Q`.
    intro D hD hxD
    have hface : IsFaceOf ((D : Set E) ∩ {z | g z = δ}) (X ∩ {z | g z = δ}) :=
      D.isFaceOf.inter_convex (convex_hyperplane g.isLinear δ)
    let D' : Face (X ∩ {z | g z = δ}) := ⟨_, hface⟩
    have hrank := Face.rank_inter_hyperplane_add_one hX hx hδ hW D D' hxD rfl
    obtain ⟨a, -, b, -, -, hDab⟩ := (Face.rank_eq_two_iff hQ D').1 (by omega)
    obtain ⟨i, hi⟩ := (hQ.isEdge_iff_of_oriented_listing h2 A hAalt hpinj hprange hpos).1
      ⟨D', by omega, hDab⟩
    have hDi : (D : Set E) ∩ {z | g z = δ} = K i ∩ {z | g z = δ} := by
      change (D' : Set E) = _
      rw [hDab, hKeq i]
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, segment_symm ℝ _ _]
    refine ⟨i, SetLike.coe_injective (Subset.antisymm ?_ ?_)⟩
    · exact (hX.inter_hyperplane_subset_iff hx hδ hW (hK i) D.isFaceOf (hxK i) hxD).1 hDi.ge
    · exact (hX.inter_hyperplane_subset_iff hx hδ hW D.isFaceOf (hK i) hxD (hxK i)).1 hDi.le
  · -- `rk C_i = rk (C_i ∩ Π) + 1 = 2 + 1`.
    let G : Face (X ∩ {z | g z = δ}) := ⟨_, (hQedge i).2⟩
    have hG : G.rank = 2 := (G.rank_eq_two_iff_of_coe_eq_segment rfl).2 (hQedge i).1
    have := Face.rank_inter_hyperplane_add_one hX hx hδ hW ⟨K i, hK i⟩ G (hxK i) (hKeq i).symm
    change (⟨K i, hK i⟩ : Face X).rank = 3
    omega
  · -- Positivity of the listing of the crossing points.
    intro i j l hij hjl
    rw [hwq', hwq', hwq']
    exact hpos i j l hij hjl

end KalaiD5
