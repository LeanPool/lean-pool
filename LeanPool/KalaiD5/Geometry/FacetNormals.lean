/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.VertexFigureFaces

/-!
# Facet normals at an edge

A facet of a polytope `Z` is a face of rank `Module.finrank ℝ (vectorSpan ℝ Z)`, as in
`KalaiD5.Geometry.Facet`. Everything is relative to `W_Z = vectorSpan ℝ Z`; no topology and no
finite dimension are needed for (1) and (2).

* `PolytopeSet.eq_zero_of_forall_facet` (vertex case): at a vertex `y` of a polytope `Q`, the
  directions of the facets through `y` meet `W_Q` only in `0`.
* `PolytopeSet.mem_span_sub_of_forall_facet` (edge case): at an edge `[v, w]` of `R`, the directions
  of the facets through `v` and `w` meet `W_R` inside `ℝ (w - v)`.
* `PolytopeSet.exists_three_facets_linearIndependent`: if `W_R = E` has dimension `d ≥ 4`, three
  facets through an edge have linearly independent normals.

Both (1) and (2) pass to the vertex figure `X ∩ Π`, `Π = {g = δ}`
(`KalaiD5.Geometry.VertexFigure`, `KalaiD5.Geometry.VertexFigureFaces`). Its facets are the sets
`K ∩ Π` for the facets `K ∋ v` of `X` (`exists_facet_inter_hyperplane_eq`), and
`W_K ∩ ker g ⊆ W_{K ∩ Π}` (`vectorSpan_inf_ker_le`), by the rank formula
`rk (K ∩ Π) + 1 = rk K`.

(1) is proved by strong induction on `dim Q`, with the cutting hyperplane `Π` at `y`. Let `k ∈ W_Q`
lie in the direction of every facet through `y`. If `g k = 0`, then `k ∈ W_{Q ∩ Π}` lies in the
direction of every facet of `Q ∩ Π`, and the induction hypothesis at any vertex of `Q ∩ Π` gives
`k = 0`. If `g k ≠ 0`, the line `y + ℝ k` meets `Π` in a point `p` lying in `aff (Q ∩ Π)` and in
`aff F'` for every facet `F'` of `Q ∩ Π`. The induction hypothesis at a vertex `y'` of `Q ∩ Π`,
applied to `p - y'`, gives `y' = p`. So `Q ∩ Π = {p}`; then the empty face is a facet of `Q ∩ Π`,
and `p ∈ aff ∅` is impossible. So the step showing that no direction or point is common to all
facets is not needed separately: the induction hypothesis supplies it for the vertex figure.

(2) passes to the vertex figure at `v`, where the edge becomes the vertex `q_w`, splits
`k = α (w - v) + k'` with `g k' = 0`, and applies (1) to `k'`. (3) chooses a normal `ν_F` with
`ker ν_F = W_F` for each facet `F` through the edge; by (2) the common kernel of the `ν_F` has
dimension at most `1`, so they span a subspace of `E*` of dimension at least `d - 1 ≥ 3`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

section VertexFigure

variable {X : Set E} {v : E} {g : Module.Dual ℝ E} {δ : ℝ}

/-- A face `K ∋ v` of `X` missing the cutting hyperplane is `{v}`. -/
private theorem eq_singleton_of_inter_hyperplane_eq_empty (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) {K : Set E} (hK : IsFaceOf K X)
    (hvK : v ∈ K) (he : K ∩ {x | g x = δ} = ∅) : K = {v} := by
  rw [hX.eq_convexHull_insert_of_inter_hyperplane hv hδ hW hK hvK, he]
  simp only [mem_empty_iff_false, and_false, ofPred_false, insert_empty_eq, convexHull_singleton]

/-- For a face `K ∋ v` of `X`, the directions of `K` killed by the cutting functional `g` are
directions of the face `K ∩ {g = δ}` of the vertex figure: `W_K ∩ ker g ⊆ W_{K ∩ Π}`. -/
theorem vectorSpan_inf_ker_le (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X)
    (hδ : δ < g v) (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) {K : Set E}
    (hK : IsFaceOf K X) (hvK : v ∈ K) :
    vectorSpan ℝ K ⊓ LinearMap.ker g ≤ vectorSpan ℝ (K ∩ {x | g x = δ}) := by
  rcases (K ∩ {x | g x = δ}).eq_empty_or_nonempty with he | ⟨p, hpK, hp⟩
  · rw [eq_singleton_of_inter_hyperplane_eq_empty hX hv hδ hW hK hvK he, vectorSpan_singleton,
      bot_inf_eq]
    exact bot_le
  have : FiniteDimensional ℝ (vectorSpan ℝ K) := (hK.polytopeSet hX).finiteDimensional_vectorSpan
  have hne : (K ∩ {x | g x = δ}).Nonempty := ⟨p, hpK, hp⟩
  have hrank : finrank ℝ (vectorSpan ℝ (K ∩ {x | g x = δ})) + 1 = finrank ℝ (vectorSpan ℝ K) := by
    have h := Face.rank_inter_hyperplane_add_one hX hv hδ hW ⟨K, hK⟩
      ⟨K ∩ {x | g x = δ}, hK.inter_convex (convex_hyperplane g.isLinear δ)⟩ hvK rfl
    rwa [Face.rank_eq_finrank_vectorSpan_add_one _ hne,
      Face.rank_eq_finrank_vectorSpan_add_one _ (show K.Nonempty from ⟨v, hvK⟩),
      Nat.add_right_cancel_iff] at h
  -- `W_{K ∩ Π} ⊆ W_K ∩ ker g ⊊ W_K`, and `dim W_{K ∩ Π} + 1 = dim W_K`.
  have hle : vectorSpan ℝ (K ∩ {x | g x = δ}) ≤ vectorSpan ℝ K ⊓ LinearMap.ker g := by
    refine le_inf (vectorSpan_mono ℝ inter_subset_left) ?_
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change g (a - b) = 0
    rw [map_sub, ha.2, hb.2, sub_self]
  have hlt : vectorSpan ℝ K ⊓ LinearMap.ker g < vectorSpan ℝ K := by
    refine lt_of_le_of_ne inf_le_left fun h ↦ hδ.ne' ?_
    have hmem : v -ᵥ p ∈ vectorSpan ℝ K ⊓ LinearMap.ker g := by
      rw [h]
      exact vsub_mem_vectorSpan ℝ hvK hpK
    rw [Submodule.mem_inf, LinearMap.mem_ker, vsub_eq_sub, map_sub, show g p = δ from hp,
      sub_eq_zero] at hmem
    exact hmem.2
  have := Submodule.finrank_lt_finrank_of_lt hlt
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge

/-- The vertex figure `X ∩ {g = δ}`, if nonempty, has dimension one less than `X`. -/
private theorem finrank_vectorSpan_inter_hyperplane_add_one (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) (hne : (X ∩ {x | g x = δ}).Nonempty) :
    finrank ℝ (vectorSpan ℝ (X ∩ {x | g x = δ})) + 1 = finrank ℝ (vectorSpan ℝ X) := by
  have h := Face.rank_inter_hyperplane_add_one hX hv hδ hW ⟨X, IsFaceOf.self hX.convex⟩
    ⟨X ∩ {x | g x = δ}, IsFaceOf.self (hX.polytopeSet_inter_hyperplane hv hδ hW).convex⟩
    (extremePoints_subset hv) rfl
  rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne,
    Face.rank_eq_finrank_vectorSpan_add_one _ ⟨v, extremePoints_subset hv⟩] at h
  exact Nat.add_right_cancel h

/-- Every facet `F'` of a nonempty vertex figure `X ∩ {g = δ}` is `K ∩ {g = δ}` for a facet `K`
of `X` through `v`. -/
theorem exists_facet_inter_hyperplane_eq (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X)
    (hδ : δ < g v) (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ)
    (hne : (X ∩ {x | g x = δ}).Nonempty) (F' : Face (X ∩ {x | g x = δ}))
    (hF' : F'.rank = finrank ℝ (vectorSpan ℝ (X ∩ {x | g x = δ}))) :
    ∃ K : Face X, K.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∈ (K : Set E) ∧
      (K : Set E) ∩ {x | g x = δ} = F' := by
  obtain ⟨K, hK, hvK, hKF'⟩ := hX.exists_isFaceOf_inter_hyperplane_eq hv hδ hW F'.isFaceOf
  have h := Face.rank_inter_hyperplane_add_one hX hv hδ hW ⟨K, hK⟩ F' hvK hKF'.symm
  have hdim := finrank_vectorSpan_inter_hyperplane_add_one hX hv hδ hW hne
  exact ⟨⟨K, hK⟩, by omega, hvK, hKF'⟩

end VertexFigure

/-- Vertex case: at a vertex `y` of a polytope `Q`, a direction
`k ∈ W_Q` lying in the direction of every facet of `Q` through `y` is zero. A facet is a face of
rank `dim Q = Module.finrank ℝ (vectorSpan ℝ Q)`. -/
theorem eq_zero_of_forall_facet {Q : Set E} (hQ : PolytopeSet Q) {y : E}
    (hy : y ∈ Set.extremePoints ℝ Q) {k : E} (hk : k ∈ vectorSpan ℝ Q)
    (hF : ∀ F : Face Q, F.rank = Module.finrank ℝ (vectorSpan ℝ Q) → y ∈ (F : Set E) →
      k ∈ vectorSpan ℝ (F : Set E)) : k = 0 := by
  induction hn : finrank ℝ (vectorSpan ℝ Q) using Nat.strong_induction_on generalizing Q y k with
  | _ n ih =>
  obtain ⟨g, δ, hδ, hW⟩ := hQ.exists_cutting_functional hy
  by_cases hQy : Q = {y}
  · subst hQy
    rwa [vectorSpan_singleton, Submodule.mem_bot] at hk
  have hyQ : y ∈ Q := extremePoints_subset hy
  have hne := (hQ.inter_hyperplane_nonempty_iff hy hδ hW).2 hQy
  have hQ' := hQ.polytopeSet_inter_hyperplane hy hδ hW
  have hlt : finrank ℝ (vectorSpan ℝ (Q ∩ {x | g x = δ})) < n := by
    have := finrank_vectorSpan_inter_hyperplane_add_one hQ hy hδ hW hne
    omega
  have hfac := exists_facet_inter_hyperplane_eq hQ hy hδ hW hne
  by_cases hgk : g k = 0
  · -- `k` lies in the direction of every facet of the vertex figure; use any vertex of it.
    obtain ⟨y', hy'⟩ := hQ'.extremePoints_nonempty hne
    refine ih _ hlt hQ' hy'
      (vectorSpan_inf_ker_le hQ hy hδ hW (IsFaceOf.self hQ.convex) hyQ ⟨hk, hgk⟩)
      (fun F' hF' _ ↦ ?_) rfl
    obtain ⟨K, hK, hyK, hKF'⟩ := hfac F' hF'
    rw [← hKF']
    exact vectorSpan_inf_ker_le hQ hy hδ hW K.isFaceOf hyK ⟨hF K hK hyK, hgk⟩
  exfalso
  -- The line `y + ℝ k` meets the cutting hyperplane in `p`.
  set p : E := ((δ - g y) / g k) • k +ᵥ y with hp_def
  have hgp : g p = δ := by
    rw [hp_def, vadd_eq_add, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hgk]
    ring
  -- `p ∈ aff (K ∩ Π)` for every face `K ∋ y` of `Q` with `k ∈ W_K`.
  have hpaff : ∀ K : Set E, IsFaceOf K Q → y ∈ K → k ∈ vectorSpan ℝ K →
      p ∈ affineSpan ℝ (K ∩ {x | g x = δ}) := by
    intro K hK hyK hkK
    rcases (K ∩ {x | g x = δ}).eq_empty_or_nonempty with he | ⟨q, hqK, hq⟩
    · rw [eq_singleton_of_inter_hyperplane_eq_empty hQ hy hδ hW hK hyK he, vectorSpan_singleton,
        Submodule.mem_bot] at hkK
      exact absurd (hkK ▸ map_zero g) hgk
    have hpK : p ∈ affineSpan ℝ K :=
      AffineSubspace.vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact Submodule.smul_mem _ _ hkK)
        (subset_affineSpan ℝ K hyK)
    have hpq : p -ᵥ q ∈ vectorSpan ℝ (K ∩ {x | g x = δ}) := by
      refine vectorSpan_inf_ker_le hQ hy hδ hW hK hyK ⟨?_, ?_⟩
      · rw [← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction hpK (subset_affineSpan ℝ K hqK)
      · change g (p - q) = 0
        rw [map_sub, hgp, show g q = δ from hq, sub_self]
    have hq' : q ∈ affineSpan ℝ (K ∩ {x | g x = δ}) := subset_affineSpan ℝ _ ⟨hqK, hq⟩
    have hpq' : p -ᵥ q ∈ (affineSpan ℝ (K ∩ {x | g x = δ})).direction := by
      rwa [direction_affineSpan]
    have := AffineSubspace.vadd_mem_of_mem_direction hpq' hq'
    rwa [vsub_vadd] at this
  have hpQ' := hpaff Q (IsFaceOf.self hQ.convex) hyQ hk
  -- By the induction hypothesis at a vertex `y'` of `Q ∩ Π`, applied to `p - y'`, every vertex of
  -- `Q ∩ Π` is `p`.
  have hvert : ∀ y' ∈ Set.extremePoints ℝ (Q ∩ {x | g x = δ}), y' = p := by
    intro y' hy'
    have hy'Q' := extremePoints_subset hy'
    refine (vsub_eq_zero_iff_eq.1 (ih _ hlt hQ' hy' ?_ (fun F' hF' hyF' ↦ ?_) rfl)).symm
    · rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hpQ' (subset_affineSpan ℝ _ hy'Q')
    obtain ⟨K, hK, hyK, hKF'⟩ := hfac F' hF'
    have hpF' := hpaff K K.isFaceOf hyK (hF K hK hyK)
    rw [hKF'] at hpF'
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hpF' (subset_affineSpan ℝ _ hyF')
  -- So `Q ∩ Π = {p}` has dimension `0`, the empty face is a facet, and `p ∈ aff ∅`.
  have hsub : Q ∩ {x | g x = δ} ⊆ {p} := by
    have h : Set.extremePoints ℝ (Q ∩ {x | g x = δ}) ⊆ {p} := fun y' hy' ↦ hvert y' hy'
    have := convexHull_min h (convex_singleton (𝕜 := ℝ) p)
    rwa [hQ'.convexHull_extremePoints] at this
  have hdim0 : finrank ℝ (vectorSpan ℝ (Q ∩ {x | g x = δ})) = 0 := by
    rw [le_bot_iff.1 ((vectorSpan_mono ℝ hsub).trans (vectorSpan_singleton ℝ p).le), finrank_bot]
  set B : Face (Q ∩ {x | g x = δ}) := ⟨∅, IsFaceOf.empty⟩
  obtain ⟨K, hK, hyK, hKB⟩ := hfac B (by rw [hdim0, Face.rank_eq_zero_iff]; rfl)
  have := hpaff K K.isFaceOf hyK (hF K hK hyK)
  rw [hKB, show ((B : Set E)) = ∅ from rfl, AffineSubspace.span_empty] at this
  exact AffineSubspace.notMem_bot ℝ E p this

/-- Edge case: at an edge `[v, w]` of a polytope `R`, a direction
`k ∈ W_R` lying in the direction of every facet of `R` through `v` and `w` is a multiple of
`w - v`. A facet is a face of rank `dim R = Module.finrank ℝ (vectorSpan ℝ R)`. -/
theorem mem_span_sub_of_forall_facet {R : Set E} (hR : PolytopeSet R) {v w : E}
    (hvw : IsEdge R v w) {k : E} (hk : k ∈ vectorSpan ℝ R)
    (hF : ∀ F : Face R, F.rank = Module.finrank ℝ (vectorSpan ℝ R) → v ∈ (F : Set E) →
      w ∈ (F : Set E) → k ∈ vectorSpan ℝ (F : Set E)) : k ∈ Submodule.span ℝ {w - v} := by
  obtain ⟨hne, hseg⟩ := isEdge_iff_isFaceOf_segment.1 hvw
  have hext := hseg.extremePoints_eq
  rw [extremePoints_segment] at hext
  have hv : v ∈ Set.extremePoints ℝ R := (hext.subset (mem_insert v {w})).2
  have hw : w ∈ Set.extremePoints ℝ R := (hext.subset (mem_insert_of_mem v (mem_singleton w))).2
  have hvR := extremePoints_subset hv
  have hwR := extremePoints_subset hw
  -- The vertex figure at `v`; the edge becomes the vertex `q = q_w`.
  obtain ⟨g, δ, hδ, hW⟩ := hR.exists_cutting_functional hv
  have hgw := hW w hw (Ne.symm hne)
  obtain ⟨h0, h1⟩ := cut_param_mem hδ hgw
  set t := (g v - δ) / (g v - g w)
  set q := AffineMap.lineMap v w t
  have hR' := hR.polytopeSet_inter_hyperplane hv hδ hW
  have hqS : q ∈ segment ℝ v w ∩ {x | g x = δ} :=
    ⟨segment_eq_image_lineMap ℝ v w ▸ mem_image_of_mem _ ⟨h0.le, h1.le⟩,
      apply_lineMap_cut g δ (hgw.trans hδ).ne⟩
  have hq : q ∈ Set.extremePoints ℝ (R ∩ {x | g x = δ}) := by
    set S : Face (R ∩ {x | g x = δ}) :=
      ⟨segment ℝ v w ∩ {x | g x = δ}, hseg.inter_convex (convex_hyperplane g.isLinear δ)⟩
    have hrank := Face.rank_inter_hyperplane_add_one hR hv hδ hW ⟨segment ℝ v w, hseg⟩ S
      (left_mem_segment ℝ v w) rfl
    rw [(Face.rank_eq_two_iff_of_coe_eq_segment ⟨segment ℝ v w, hseg⟩ rfl).2 hne] at hrank
    obtain ⟨x, hx, hSx⟩ := (Face.rank_eq_one_iff hR' S).1 (by omega)
    have hqx : q ∈ (S : Set E) := hqS
    rw [hSx, mem_singleton_iff] at hqx
    exact hqx ▸ hx
  have hne' : (R ∩ {x | g x = δ}).Nonempty := ⟨q, hR.convex.lineMap_mem hvR hwR ⟨h0.le, h1.le⟩,
    hqS.2⟩
  -- Split `k = α (w - v) + k'` with `g k' = 0`.
  have hgwv : g (w - v) ≠ 0 := by
    rw [map_sub]
    linarith
  set α := g k / g (w - v)
  set k' := k - α • (w - v) with hk'_def
  have hgk' : g k' = 0 := by
    rw [hk'_def, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hgwv, sub_self]
  have hk' : k' ∈ vectorSpan ℝ (R ∩ {x | g x = δ}) :=
    vectorSpan_inf_ker_le hR hv hδ hW (IsFaceOf.self hR.convex) hvR
      ⟨sub_mem hk (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hwR hvR)), hgk'⟩
  -- Every facet `F'` of `R ∩ Π` through `q` is `K ∩ Π` for a facet `K ⊇ [v, w]` of `R`.
  have hk'0 := eq_zero_of_forall_facet hR' hq hk' fun F' hF' hqF' ↦ by
    obtain ⟨K, hK, hvK, hKF'⟩ := exists_facet_inter_hyperplane_eq hR hv hδ hW hne' F' hF'
    have hwK : w ∈ (K : Set E) :=
      (K.isFaceOf.lineMap_mem_iff hvK hwR h0 h1).1 (hKF' ▸ hqF' : q ∈ (K : Set E) ∩ _).1
    rw [← hKF']
    exact vectorSpan_inf_ker_le hR hv hδ hW K.isFaceOf hvK
      ⟨sub_mem (hF K hK hvK hwK) (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hwK hvK)), hgk'⟩
  rw [hk'_def, sub_eq_zero] at hk'0
  rw [hk'0]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- In a finite-dimensional space, a subspace of codimension `1` is the kernel of a linear
functional. -/
private theorem exists_eq_ker_of_finrank_add_one [FiniteDimensional ℝ E] {W : Submodule ℝ E}
    (hW : finrank ℝ W + 1 = finrank ℝ E) : ∃ ν : Module.Dual ℝ E, W = LinearMap.ker ν := by
  obtain ⟨ν, hν0, hle⟩ := W.exists_le_ker_of_lt_top <| lt_top_iff_ne_top.2 fun h ↦ by
    rw [h, finrank_top] at hW
    omega
  have := Module.Dual.finrank_ker_add_one_of_ne_zero hν0
  exact ⟨ν, Submodule.eq_of_le_of_finrank_le hle (by omega)⟩

/-- If `R` spans `E` affinely and `dim E ≥ 4`, then for
every edge `[v, w]` of `R` there are three facets `F j ⊇ [v, w]` (faces of rank `dim E`) with
linearly independent normals `ν j`, `W_{F j} = ker (ν j)`. This is the input of
`trivialMotion_eq_zero_of_three_hyperplanes`. -/
theorem exists_three_facets_linearIndependent [FiniteDimensional ℝ E] {R : Set E}
    (hR : PolytopeSet R) (htop : vectorSpan ℝ R = ⊤) (hd : 4 ≤ Module.finrank ℝ E) {v w : E}
    (hvw : IsEdge R v w) :
    ∃ (F : Fin 3 → Face R) (ν : Fin 3 → Module.Dual ℝ E), LinearIndependent ℝ ν ∧
      ∀ j, (F j).rank = Module.finrank ℝ E ∧ v ∈ (F j : Set E) ∧ w ∈ (F j : Set E) ∧
        vectorSpan ℝ (F j : Set E) = LinearMap.ker (ν j) := by
  have hfin : finrank ℝ (vectorSpan ℝ R) = finrank ℝ E := by rw [htop, finrank_top]
  have := hR.finite_face
  -- A normal `ν F` for each facet `F` through the edge.
  have hν : ∀ F : {F : Face R // F.rank = finrank ℝ E ∧ v ∈ (F : Set E) ∧ w ∈ (F : Set E)},
      ∃ ν : Module.Dual ℝ E, vectorSpan ℝ (F.val : Set E) = LinearMap.ker ν := fun F ↦
    exists_eq_ker_of_finrank_add_one <| by
      rw [← Face.rank_eq_finrank_vectorSpan_add_one _ ⟨v, F.property.2.1⟩]
      exact F.property.1
  choose ν hν using hν
  -- By the edge case, the common kernel of the normals lies in `ℝ (w - v)`.
  have hco : (Submodule.span ℝ (Set.range ν)).dualCoannihilator ≤ Submodule.span ℝ {w - v} := by
    intro k hk
    rw [Submodule.mem_dualCoannihilator] at hk
    refine mem_span_sub_of_forall_facet hR hvw (htop ▸ Submodule.mem_top) fun F hF hvF hwF ↦ ?_
    rw [hν ⟨F, hF.trans hfin, hvF, hwF⟩, LinearMap.mem_ker]
    exact hk _ (Submodule.subset_span ⟨_, rfl⟩)
  have hspan : 3 ≤ finrank ℝ (Submodule.span ℝ (Set.range ν)) := by
    have h₁ := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (Set.range ν))
    have h₂ := Submodule.finrank_mono hco
    have h₃ : finrank ℝ (Submodule.span ℝ {w - v}) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({w - v} : Set E)
    omega
  -- Three linearly independent normals among them.
  obtain ⟨κ, a, ha, hspan', hli⟩ := exists_linearIndependent' ℝ ν
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card κ := by
    rw [Fintype.card_fin, ← finrank_span_eq_card hli, hspan']
    exact hspan
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun j ↦ (a (e j)).val, fun j ↦ ν (a (e j)), hli.comp e e.injective, fun j ↦ ?_⟩
  obtain ⟨hr, hvF, hwF⟩ := (a (e j)).property
  exact ⟨hr, hvF, hwF, hν _⟩

end PolytopeSet

end KalaiD5
