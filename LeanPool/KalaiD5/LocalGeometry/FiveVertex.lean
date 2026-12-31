/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Counting.FlagTransport
public import LeanPool.KalaiD5.Geometry.CombModelCounts
public import LeanPool.KalaiD5.Geometry.DPlusTwo
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.Geometry.FreeSum
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect

/-!
# Five-vertex three-polytopes

`PolytopeSet.five_vertex_types`: a three-polytope `Y` with five vertices either has five facets and
is combinatorially equivalent to the square pyramid `pyr¹ (Δ_1 × Δ_1)`, or has six facets and is
combinatorially equivalent to the triangular bipyramid `bipyrModel`; in the second case any three
distinct vertices of degree `4` are pairwise adjacent and lie in no common proper face.

Route.
* `f_2 ∈ {5, 6}` by `five_vertex_counts`.
* `f_2 = 5`: `exists_combEquiv_pyrModel_of_natCard_facets` gives `pyr^h (Δ_p × Δ_q)` with
  `p + q + h = 3`, and the vertex count `(p + 1) (q + 1) + h = 5` forces `(1, 1, 1)`.
* `f_2 = 6`: a full-dimensional copy `Z` of `Y` with core point `0`
  (`exists_injective_fullDim_preimage`, `exists_core`, `core_image_sub`) has a polar with five
  facets and six vertices, of type `Δ_2 × Δ_1` (`combEquiv_polar_prism`). With `polarFaceEquiv`
  this gives an order isomorphism `Θ : Face Y ≃o (Face (Δ_2 × Δ_1))ᵒᵈ` with complementary ranks
  (`exists_orderIso_prism_dual`). The model `bipyrModel` has core point `0` and its polar is a
  product of the polars of the triangle and of `[-1, 1]` (`polar_freeSum`, `core_freeSum`), of
  types `Δ_2` and `Δ_1`, so `Face bipyrModel` is also anti-isomorphic to
  `Face (Δ_2 × Δ_1)` (`exists_orderIso_bipyrModel`, `combEquiv_polar_iff`).
* The equator. A vertex of degree `4` is adjacent to the four other vertices
  (`natCard_edges_mem_add_one_eq_iff`), which gives the edges. Under `Θ` the vertices go to the
  facets of the prism. The two triangles `Δ_2 × {e_j}` share no vertex, so the vertices sent to them
  are not adjacent; hence a vertex of degree `4` goes to a square `Δ_{\{i, k\}} × Δ_1`
  (`exists_square`). Three distinct such vertices go to the three squares, which have no common
  vertex, so a face through all three is sent to `∅` and is `Y`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-! ### The models -/

/-- The standard simplex model is a polytope. -/
private theorem polytopeSet_simplexModel'' (n : ℕ) : PolytopeSet (simplexModel n) := by
  obtain ⟨s, hs⟩ := simplexModel_eq_closedInterior n
  rw [hs]
  exact polytopeSet_closedInterior s

/-- The prism `Δ_2 × Δ_1` is a polytope. -/
private theorem polytopeSet_prism : PolytopeSet (simplexModel 2 ×ˢ simplexModel 1) :=
  (polytopeSet_simplexModel'' 2).prod (polytopeSet_simplexModel'' 1)

/-- The model `pyr^h (Δ_p × Δ_q)` is a polytope. -/
private theorem polytopeSet_pyrModel_prod'' (p q h : ℕ) :
    PolytopeSet (pyrModel h (simplexModel p ×ˢ simplexModel q)) :=
  polytopeSet_pyrModel ((polytopeSet_simplexModel'' p).prod (polytopeSet_simplexModel'' q)) h

/-- A nonempty face of the prism `Δ_2 × Δ_1` contains a vertex `(e_i, e_l)`. -/
private theorem exists_vertex_mem_prism (H : Face (simplexModel 2 ×ˢ simplexModel 1))
    (hH : (H : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))).Nonempty) :
    ∃ (i : Fin 3) (l : Fin 2), ((Pi.single i 1 : Fin 3 → ℝ), (Pi.single l 1 : Fin 2 → ℝ)) ∈
      (H : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))) := by
  have hHp : PolytopeSet (H : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))) :=
    H.isFaceOf.polytopeSet polytopeSet_prism
  obtain ⟨x, hx⟩ : (extremePoints ℝ (H : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ)))).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    rw [← hHp.convexHull_extremePoints, h, convexHull_empty] at hH
    exact not_nonempty_empty hH
  have hext : extremePoints ℝ (H : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))) =
      (H : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))) ∩ extremePoints ℝ (simplexModel 2 ×ˢ simplexModel 1) :=
    H.isFaceOf.extremePoints_eq
  rw [hext] at hx
  have hx' := hx.2
  rw [extremePoints_simplexModel_prod] at hx'
  obtain ⟨⟨i, l⟩, rfl⟩ := hx'
  exact ⟨i, l, hx.1⟩

/-- The polar of a polytope with core point `0` and `d + 1` vertices in a `d`-dimensional space is
a `d`-simplex: it has `d + 1` facets. -/
private theorem combEquiv_polar_simplexModel {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {X : Set F} {d : ℕ} (hX : PolytopeSet X)
    (h0 : ∀ x : F, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (hd : finrank ℝ F = d)
    (hv : (extremePoints ℝ X).ncard = d + 1) : CombEquiv (polar X) (simplexModel d) := by
  have hQ := hX.polytopeSet_polar h0
  refine (hQ.combEquiv_simplexModel_of_natCard_facets ⟨0, zero_mem_polar X⟩ ?_ ?_).1
  · rw [vectorSpan_eq_top_of_core hX.core_polar, finrank_top, Subspace.dual_finrank_eq, hd]
  · rw [natCard_rank_polar hX h0 (j := 1) (by omega), hX.natCard_rank_eq_one, hv]

/-! ### The triangular bipyramid -/

/-- The centred triangle is a polytope. -/
private theorem polytopeSet_triangleModel : PolytopeSet triangleModel := by
  classical
  exact ⟨{![1, 0], ![0, 1], ![-1, -1]}, by simp [triangleModel]⟩

/-- `0` is a core point of the centred triangle: `t x` is the convex combination of the vertices
with weights `t (3 s + 2 x₀ - x₁) / 3`, `t (3 s + 2 x₁ - x₀) / 3` and `t (3 s - x₀ - x₁) / 3`,
where `s = |x₀| + |x₁| + 1` and `t = 1 / (3 s)`. -/
private theorem core_triangleModel :
    ∀ x : Fin 2 → ℝ, ∃ t : ℝ, 0 < t ∧ t • x ∈ triangleModel := by
  intro x
  set s : ℝ := |x 0| + |x 1| + 1 with hs
  have hs0 : 0 < s := by positivity
  set t : ℝ := 1 / (3 * s) with ht
  have ht0 : 0 < t := by positivity
  have hts : t * (3 * s) = 1 := by rw [ht]; field_simp
  refine ⟨t, ht0, ?_⟩
  set p : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, -1]] with hp
  set w : Fin 3 → ℝ := ![t * (3 * s + 2 * x 0 - x 1) / 3, t * (3 * s + 2 * x 1 - x 0) / 3,
    t * (3 * s - x 0 - x 1) / 3] with hw
  have h0 := neg_abs_le (x 0)
  have h1 := neg_abs_le (x 1)
  have h0' := le_abs_self (x 0)
  have h1' := le_abs_self (x 1)
  have hcomb : t • x = ∑ i, w i • p i := by
    ext j
    fin_cases j <;> simp [hw, hp, Fin.sum_univ_three] <;> ring
  rw [hcomb]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ?_) ?_ (fun i _ ↦ subset_convexHull ℝ _ ?_)
  · fin_cases i <;>
      simp only [hw, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact div_nonneg (mul_nonneg ht0.le (by linarith)) (by norm_num)
  · simp only [hw, Fin.sum_univ_three]
    simp
    linear_combination hts
  · fin_cases i <;> simp [hp]

/-- `[-1, 1]` is a polytope. -/
private theorem polytopeSet_Icc : PolytopeSet (Icc (-1 : ℝ) 1) := by
  classical
  refine ⟨{-1, 1}, ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc (by norm_num)]

/-- `0` is a core point of `[-1, 1]`. -/
private theorem core_Icc : ∀ y : ℝ, ∃ t : ℝ, 0 < t ∧ t • y ∈ Icc (-1 : ℝ) 1 := by
  intro y
  have hy : 0 < |y| + 1 := by positivity
  refine ⟨1 / (|y| + 1), by positivity, ?_⟩
  rw [smul_eq_mul, mem_Icc, ← abs_le, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div,
    one_mul, div_le_one hy]
  linarith

/-- The centred triangle has three vertices. -/
private theorem ncard_extremePoints_triangleModel : (extremePoints ℝ triangleModel).ncard = 3 := by
  refine le_antisymm ?_ ?_
  · calc (extremePoints ℝ triangleModel).ncard
        ≤ ({![1, 0], ![0, 1], ![-1, -1]} : Set (Fin 2 → ℝ)).ncard :=
          ncard_le_ncard extremePoints_convexHull_subset (toFinite _)
      _ ≤ 3 := by
          refine (ncard_insert_le _ _).trans ?_
          rw [show (3 : ℕ) = 2 + 1 from rfl, add_le_add_iff_right]
          exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])
  · have h := polytopeSet_triangleModel.finrank_vectorSpan_add_one_le_ncard
      ⟨0, zero_mem_of_core core_triangleModel⟩
    rwa [vectorSpan_eq_top_of_core core_triangleModel, finrank_top, finrank_fin_fun] at h

/-- `[-1, 1]` has two vertices. -/
private theorem ncard_extremePoints_Icc : (extremePoints ℝ (Icc (-1 : ℝ) 1)).ncard = 2 := by
  rw [← segment_eq_Icc (by norm_num), extremePoints_segment, ncard_pair (by norm_num)]

/-- The face poset of the triangular bipyramid is anti-isomorphic to that of the prism
`Δ_2 × Δ_1`: its polar is the product of the polars of the triangle and of `[-1, 1]`. -/
theorem exists_orderIso_bipyrModel :
    Nonempty (Face bipyrModel ≃o (Face (simplexModel 2 ×ˢ simplexModel 1))ᵒᵈ) := by
  have hZ : PolytopeSet bipyrModel := polytopeSet_triangleModel.freeSum polytopeSet_Icc
  refine (combEquiv_polar_iff hZ (core_freeSum core_triangleModel core_Icc)).1 ?_
  rw [bipyrModel, polar_freeSum]
  set L := Module.dualProdDualEquivDual ℝ (Fin 2 → ℝ) ℝ
  refine (combEquiv_image_of_injective L.toLinearMap.toAffineMap L.injective _).symm.trans ?_
  exact (combEquiv_polar_simplexModel polytopeSet_triangleModel core_triangleModel
    (finrank_fin_fun ℝ) ncard_extremePoints_triangleModel).prod
    (combEquiv_polar_simplexModel polytopeSet_Icc core_Icc (finrank_self ℝ) ncard_extremePoints_Icc)

/-! ### Six facets: the dual prism -/

/-- A three-polytope with core point `0`, five vertices and six facets has a polar of type
`Δ_2 × Δ_1`: the polar has five facets and six vertices. -/
private theorem combEquiv_polar_prism {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {X : Set F} (hX : PolytopeSet X)
    (h0 : ∀ x : F, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (h3 : finrank ℝ F = 3)
    (h5 : (extremePoints ℝ X).ncard = 5) (h6 : Nat.card {G : Face X // G.rank = 3} = 6) :
    CombEquiv (polar X) (simplexModel 2 ×ˢ simplexModel 1) := by
  have hQ := hX.polytopeSet_polar h0
  have hQd : finrank ℝ (vectorSpan ℝ (polar X)) = 3 := by
    rw [vectorSpan_eq_top_of_core hX.core_polar, finrank_top, Subspace.dual_finrank_eq, h3]
  have hf : Nat.card {H : Face (polar X) // H.rank = 3} = 3 + 2 := by
    rw [natCard_rank_polar hX h0 (j := 1) (by omega), hX.natCard_rank_eq_one, h5]
  have hv : (extremePoints ℝ (polar X)).ncard = 6 := by
    rw [← hQ.natCard_rank_eq_one, natCard_rank_polar hX h0 (j := 3) (by omega), h6]
  obtain ⟨p, q, h, hp, hq, hs, hc⟩ := hQ.exists_combEquiv_pyrModel_of_natCard_facets hQd hf
  have hn : (p + 1) * (q + 1) + h = 6 := by
    rw [← ncard_extremePoints_pyrModel_simplexModel_prod, ← hv, ← hQ.natCard_rank_eq_one,
      ← (polytopeSet_pyrModel_prod'' p q h).natCard_rank_eq_one]
    exact (hc.natCard_rank_eq hQ (polytopeSet_pyrModel_prod'' p q h) 1).symm
  have hp2 : p ≤ 2 := by omega
  have hq2 : q ≤ 2 := by omega
  have hpq : h = 0 ∧ ((p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2)) := by
    interval_cases p <;> interval_cases q <;> omega
  obtain ⟨rfl, hpq⟩ := hpq
  have hc' := hc.trans (combEquiv_pyrModel_zero
    ((polytopeSet_simplexModel'' p).prod (polytopeSet_simplexModel'' q)))
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hc'
  · exact hc'.trans (combEquiv_prod_comm _ _)

/-- A three-polytope with five vertices and six facets has a face poset anti-isomorphic to that
of the prism `Δ_2 × Δ_1`, with complementary ranks. -/
private theorem exists_orderIso_prism_dual {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h5 : (extremePoints ℝ Y).ncard = 5)
    (h6 : Nat.card {G : Face Y // G.rank = 3} = 6) :
    ∃ Θ : Face Y ≃o (Face (simplexModel 2 ×ˢ simplexModel 1))ᵒᵈ,
      ∀ G, G.rank + (OrderDual.ofDual (Θ G)).rank = 4 := by
  have hne : Y.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by
    rw [h, vectorSpan_empty, finrank_bot] at h3
    omega
  obtain ⟨T, hT, himage, hY', hfull⟩ := hY.exists_injective_fullDim_preimage hne
  have := hY.finiteDimensional_vectorSpan
  obtain ⟨c, -, hc⟩ := hY'.exists_core hfull
  -- translate the core point `c` to `0`
  set e₀ : vectorSpan ℝ Y ≃ᵃ[ℝ] vectorSpan ℝ Y := (AffineEquiv.vaddConst ℝ c).symm
  have hZ : PolytopeSet (e₀ '' (T ⁻¹' Y)) := hY'.image e₀.toAffineMap
  have h0 : ∀ x, ∃ t : ℝ, 0 < t ∧ t • x ∈ e₀ '' (T ⁻¹' Y) := core_image_sub hc
  have hYZ : CombEquiv Y (e₀ '' (T ⁻¹' Y)) := by
    have h1 := combEquiv_image_of_injective T hT (T ⁻¹' Y)
    rw [himage] at h1
    exact h1.symm.trans (combEquiv_image_of_injective e₀.toAffineMap e₀.injective _)
  have h5' : (extremePoints ℝ (e₀ '' (T ⁻¹' Y))).ncard = 5 := by
    rw [← hZ.natCard_rank_eq_one, ← hYZ.natCard_rank_eq hY hZ, hY.natCard_rank_eq_one, h5]
  have h6' : Nat.card {G : Face (e₀ '' (T ⁻¹' Y)) // G.rank = 3} = 6 := by
    rw [← hYZ.natCard_rank_eq hY hZ, h6]
  obtain ⟨e'⟩ := combEquiv_polar_prism hZ h0 h3 h5' h6'
  obtain ⟨e⟩ := hYZ
  refine ⟨(e.trans (polarFaceEquiv hZ h0)).trans e'.dual, fun G ↦ ?_⟩
  have h1 := rank_add_rank_polarFaceEquiv hZ h0 (e G)
  rw [Face.rank_orderIso_apply hY hZ e G, h3] at h1
  have h2 := Face.rank_orderIso_apply (hZ.polytopeSet_polar h0) polytopeSet_prism e'
    (OrderDual.ofDual (polarFaceEquiv hZ h0 (e G)))
  rw [← h2] at h1
  exact h1

/-! ### The equator -/

/-- Under an anti-isomorphism `Θ` with the prism, with complementary ranks, a vertex adjacent to
every other vertex goes to a square facet `Δ_{\{i, k\}} × Δ_1`. The two triangles `Δ_2 × {e_j}`
share no vertex, so the vertices sent to them are not adjacent. -/
private theorem exists_square {Y : Set E} (hY : PolytopeSet Y)
    (Θ : Face Y ≃o (Face (simplexModel 2 ×ˢ simplexModel 1))ᵒᵈ)
    (hΘ : ∀ G, G.rank + (OrderDual.ofDual (Θ G)).rank = 4)
    (ef : Fin 3 ⊕ Fin 2 ≃ {G : Face (simplexModel 2 ×ˢ simplexModel 1) // G.rank = 2 + 1})
    (hef : ∀ (i : Fin 3) (j : Fin 2) (k : Fin 3 ⊕ Fin 2),
      ((Pi.single i 1 : Fin 3 → ℝ), (Pi.single j 1 : Fin 2 → ℝ)) ∉ ((ef k).val : Set _) ↔
        k = Sum.inl i ∨ k = Sum.inr j)
    {v : E} (hv : v ∈ extremePoints ℝ Y)
    (hadj : ∀ w ∈ extremePoints ℝ Y, w ≠ v → IsEdge Y v w) :
    ∃ i : Fin 3, OrderDual.ofDual (Θ (Face.ofExtremePoint hv)) = (ef (Sum.inl i)).val := by
  have hr1 : (Face.ofExtremePoint hv).rank = 1 := Face.rank_ofExtremePoint hv
  have hr : (OrderDual.ofDual (Θ (Face.ofExtremePoint hv))).rank = 2 + 1 := by
    have := hΘ (Face.ofExtremePoint hv)
    omega
  obtain ⟨k, hk⟩ := ef.surjective ⟨_, hr⟩
  rcases k with i | j
  · exact ⟨i, congrArg Subtype.val hk.symm⟩
  exfalso
  -- the other triangle `Δ_2 × {e_j'}`
  obtain ⟨j', hj'⟩ : ∃ j' : Fin 2, j' ≠ j := ⟨j + 1, by fin_cases j <;> decide⟩
  set W := Θ.symm (OrderDual.toDual (ef (Sum.inr j')).val)
  have hW1 : W.rank = 1 := by
    have := hΘ W
    rw [OrderIso.apply_symm_apply, OrderDual.ofDual_toDual, (ef (Sum.inr j')).property] at this
    omega
  obtain ⟨w, hw, hWw⟩ := (Face.rank_eq_one_iff hY W).1 hW1
  have hwv : w ≠ v := by
    rintro rfl
    have hWv : W = Face.ofExtremePoint hv := SetLike.coe_injective hWw
    have h := congrArg (fun G ↦ OrderDual.ofDual (Θ G)) hWv
    simp only [W, OrderIso.apply_symm_apply, OrderDual.ofDual_toDual] at h
    exact hj' (Sum.inr_injective (ef.injective
      (Subtype.ext (h.trans (congrArg Subtype.val hk).symm))))
  obtain ⟨K, hK2, hKs⟩ := hadj w hw hwv
  set K' : Face (simplexModel 2 ×ˢ simplexModel 1) := OrderDual.ofDual (Θ K)
  have hvK : Face.ofExtremePoint hv ≤ K := by
    rw [Face.ofExtremePoint_le_iff, hKs]
    exact left_mem_segment ℝ v w
  have hWK : W ≤ K := show (W : Set E) ⊆ K by
    rw [hWw, hKs, singleton_subset_iff]
    exact right_mem_segment ℝ v w
  have h1 : (K' : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))) ⊆ (ef (Sum.inr j)).val := by
    rw [congrArg Subtype.val hk]
    exact Θ.monotone hvK
  have h2 : (K' : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))) ⊆ (ef (Sum.inr j')).val := by
    have := Θ.monotone hWK
    simp only [W, OrderIso.apply_symm_apply] at this
    exact this
  have hne : (K' : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    have : K.rank + K'.rank = 4 := hΘ K
    omega
  obtain ⟨i, l, hil⟩ := exists_vertex_mem_prism _ hne
  have hl : l ≠ j := fun h ↦ (hef i l (Sum.inr j)).2 (Or.inr (by rw [h])) (h1 hil)
  have hl' : l ≠ j' := fun h ↦ (hef i l (Sum.inr j')).2 (Or.inr (by rw [h])) (h2 hil)
  fin_cases j <;> fin_cases j' <;> fin_cases l <;> simp_all

/-- The equator of a three-polytope with five vertices and the dual face poset of the prism: three
distinct vertices of degree `4` are pairwise adjacent and lie in no common proper face. -/
private theorem equator {Y : Set E} (hY : PolytopeSet Y) (h3 : finrank ℝ (vectorSpan ℝ Y) = 3)
    (h5 : (extremePoints ℝ Y).ncard = 5)
    (Θ : Face Y ≃o (Face (simplexModel 2 ×ˢ simplexModel 1))ᵒᵈ)
    (hΘ : ∀ G, G.rank + (OrderDual.ofDual (Θ G)).rank = 4)
    {a b c : E} (ha : a ∈ extremePoints ℝ Y) (hb : b ∈ extremePoints ℝ Y)
    (hc : c ∈ extremePoints ℝ Y)
    (hda : Nat.card {G : Face Y // G.rank = 2 ∧ a ∈ (G : Set E)} = 4)
    (hdb : Nat.card {G : Face Y // G.rank = 2 ∧ b ∈ (G : Set E)} = 4)
    (hdc : Nat.card {G : Face Y // G.rank = 2 ∧ c ∈ (G : Set E)} = 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsEdge Y a b ∧ ∀ G : Face Y, a ∈ (G : Set E) → b ∈ (G : Set E) → c ∈ (G : Set E) →
      (G : Set E) = Y := by
  -- a vertex of degree `4` is adjacent to the four other vertices
  have hadj : ∀ {v : E} (hv : v ∈ extremePoints ℝ Y),
      Nat.card {G : Face Y // G.rank = 2 ∧ v ∈ (G : Set E)} = 4 →
        ∀ w ∈ extremePoints ℝ Y, w ≠ v → IsEdge Y v w := fun hv hd ↦
    (hY.natCard_edges_mem_add_one_eq_iff hv).1 (by rw [hd, h5])
  refine ⟨hadj ha hda b hb hab.symm, fun G haG hbG hcG ↦ ?_⟩
  obtain ⟨ef, hef⟩ := exists_facetEquiv_simplexModel_prod (p := 2) (q := 1) (by norm_num) le_rfl
  obtain ⟨ia, hia⟩ := exists_square hY Θ hΘ ef hef ha (hadj ha hda)
  obtain ⟨ib, hib⟩ := exists_square hY Θ hΘ ef hef hb (hadj hb hdb)
  obtain ⟨ic, hic⟩ := exists_square hY Θ hΘ ef hef hc (hadj hc hdc)
  -- distinct vertices go to distinct squares
  have hinj : ∀ {v w : E} (hv : v ∈ extremePoints ℝ Y) (hw : w ∈ extremePoints ℝ Y) {i : Fin 3},
      OrderDual.ofDual (Θ (Face.ofExtremePoint hv)) = (ef (Sum.inl i)).val →
      OrderDual.ofDual (Θ (Face.ofExtremePoint hw)) = (ef (Sum.inl i)).val → v = w := by
    intro v w hv hw i h1 h2
    have h := Θ.injective (OrderDual.ofDual.injective (h1.trans h2.symm))
    exact singleton_eq_singleton_iff.1 (congrArg (fun G : Face Y ↦ (G : Set E)) h)
  have hab' : ia ≠ ib := fun h ↦ hab (hinj ha hb hia (h ▸ hib))
  have hac' : ia ≠ ic := fun h ↦ hac (hinj ha hc hia (h ▸ hic))
  have hbc' : ib ≠ ic := fun h ↦ hbc (hinj hb hc hib (h ▸ hic))
  -- the face `G` goes to a face `G'` inside the three squares
  set G' : Face (simplexModel 2 ×ˢ simplexModel 1) := OrderDual.ofDual (Θ G)
  have hsub : ∀ {v : E} (hv : v ∈ extremePoints ℝ Y) {i : Fin 3}, v ∈ (G : Set E) →
      OrderDual.ofDual (Θ (Face.ofExtremePoint hv)) = (ef (Sum.inl i)).val →
      (G' : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))) ⊆ (ef (Sum.inl i)).val := by
    intro v hv i hvG h
    rw [← h]
    exact Θ.monotone ((Face.ofExtremePoint_le_iff hv G).2 hvG)
  have hempty : (G' : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))) = ∅ := by
    by_contra hne
    obtain ⟨i, l, hil⟩ := exists_vertex_mem_prism _ (ne_empty_iff_nonempty.1 hne)
    have hmiss : ∀ i' : Fin 3, i' = i →
        (G' : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))) ⊆ (ef (Sum.inl i')).val → False :=
      fun i' hi' hs ↦ (hef i l (Sum.inl i')).2 (Or.inl (by rw [hi'])) (hs hil)
    have : i = ia ∨ i = ib ∨ i = ic := by omega
    rcases this with rfl | rfl | rfl
    · exact hmiss _ rfl (hsub ha haG hia)
    · exact hmiss _ rfl (hsub hb hbG hib)
    · exact hmiss _ rfl (hsub hc hcG hic)
  -- so `G` has rank `4`, the rank of `Y`
  have hG4 : G.rank = 4 := by
    have := hΘ G
    rw [(Face.rank_eq_zero_iff _).2 hempty] at this
    omega
  set top : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
  have htop : top.rank = 4 := by
    have hne : (Y : Set E).Nonempty := ⟨a, ha.1⟩
    rw [Face.rank_eq_finrank_vectorSpan_add_one top hne]
    change finrank ℝ (vectorSpan ℝ Y) + 1 = 4
    rw [h3]
  refine Subset.antisymm G.isFaceOf.isExtreme.subset ?_
  by_contra hGY
  have hlt : G < top := lt_of_le_of_ne G.isFaceOf.isExtreme.subset fun h ↦
    hGY (congrArg (fun F : Face Y ↦ (F : Set E)) h).ge
  have := Face.rank_strictMono hY hlt
  omega

/-! ### The corollary -/

/-- **The five vertex corollary**: a three-polytope `Y` with five vertices either has five facets
and is
combinatorially equivalent to the square pyramid `pyr¹ (Δ_1 × Δ_1)` (type QP), or has six facets
and is combinatorially equivalent to the triangular bipyramid `bipyrModel` (type Z). In the second
case any three distinct vertices of degree `4` are pairwise adjacent (stated for `a, b`; the other
pairs follow by permuting) and lie in no common proper face: they form a nonfacial triangle. The
degree of `w` is the number of faces of rank `2` through `w`, and facets are the faces of rank
`3`. -/
theorem five_vertex_types {Y : Set E} (hY : PolytopeSet Y) (h3 : finrank ℝ (vectorSpan ℝ Y) = 3)
    (h5 : (extremePoints ℝ Y).ncard = 5) :
    (Nat.card {G : Face Y // G.rank = 3} = 5 ∧
        CombEquiv Y (pyrModel 1 (simplexModel 1 ×ˢ simplexModel 1))) ∨
      (Nat.card {G : Face Y // G.rank = 3} = 6 ∧ CombEquiv Y bipyrModel ∧
        ∀ a ∈ extremePoints ℝ Y, ∀ b ∈ extremePoints ℝ Y, ∀ c ∈ extremePoints ℝ Y,
          Nat.card {G : Face Y // G.rank = 2 ∧ a ∈ (G : Set E)} = 4 →
          Nat.card {G : Face Y // G.rank = 2 ∧ b ∈ (G : Set E)} = 4 →
          Nat.card {G : Face Y // G.rank = 2 ∧ c ∈ (G : Set E)} = 4 →
          a ≠ b → a ≠ c → b ≠ c →
          IsEdge Y a b ∧ ∀ G : Face Y, a ∈ (G : Set E) → b ∈ (G : Set E) → c ∈ (G : Set E) →
            (G : Set E) = Y) := by
  obtain ⟨hf, -, -⟩ := hY.five_vertex_counts h3 h5
  rcases hf with ⟨-, h5f⟩ | ⟨-, h6f⟩
  · -- five facets: `pyr^h (Δ_p × Δ_q)` with five vertices is `(1, 1, 1)`
    left
    refine ⟨h5f, ?_⟩
    obtain ⟨p, q, h, hp, hq, hs, hc⟩ :=
      hY.exists_combEquiv_pyrModel_of_natCard_facets h3 (by rw [h5f])
    have hn : (p + 1) * (q + 1) + h = 5 := by
      rw [← ncard_extremePoints_pyrModel_simplexModel_prod, ← h5, ← hY.natCard_rank_eq_one,
        ← (polytopeSet_pyrModel_prod'' p q h).natCard_rank_eq_one]
      exact (hc.natCard_rank_eq hY (polytopeSet_pyrModel_prod'' p q h) 1).symm
    have hp2 : p ≤ 2 := by omega
    have hq2 : q ≤ 2 := by omega
    have hpqh : p = 1 ∧ q = 1 ∧ h = 1 := by
      interval_cases p <;> interval_cases q <;> omega
    obtain ⟨rfl, rfl, rfl⟩ := hpqh
    exact hc
  · -- six facets: the type of the triangular bipyramid, and its equator
    right
    obtain ⟨Θ, hΘ⟩ := exists_orderIso_prism_dual hY h3 h5 h6f
    obtain ⟨ΘZ⟩ := exists_orderIso_bipyrModel
    exact ⟨h6f, ⟨Θ.trans ΘZ.symm⟩, fun a ha b hb c hc hda hdb hdc hab hac hbc ↦
      equator hY h3 h5 Θ hΘ ha hb hc hda hdb hdc hab hac hbc⟩

end PolytopeSet

end KalaiD5
