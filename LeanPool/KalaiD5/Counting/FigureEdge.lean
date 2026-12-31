/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Counting.VertexDegree

/-!
# Edges in vertex figures

Write `t_vw = Nat.card {H : Face X // H.rank = 3 ∧ segment ℝ v w ⊆ H}` for an edge `[v, w]` of a
polytope `X` and `deg x = Nat.card {G : Face X // G.rank = 2 ∧ x ∈ G}`.
* `natCard_rank_ge_orderIso_Icc`: clause (a), for any rank-lowering order isomorphism
  `Ψ : [F, G] ≃o Face Y`, the faces of rank `k` of `Y` above `Ψ H` correspond to the faces of
  rank `k + rk F` of `X` between `H` and `G`.
* `PolytopeSet.natCard_twoFaces_supset_edge_add_one_le`: (b) `t_vw + 1 ≤ deg v`.
* `PolytopeSet.finrank_le_natCard_twoFaces_supset_edge_add_one`: (c) `dim X ≤ t_vw + 1`.
* `PolytopeSet.natCard_twoFaces_supset_edge_add_one_eq`: (d) if `deg w = dim X`, then
  `t_vw + 1 = dim X`.

(b) and (c) use the vertex figure `Y` of `v` (`PolytopeSet.exists_orderIso_Icc` for the faces `{v}`
and `X`): the vertices of `Y` are the edges at `v`, and the degree of the vertex of `[v, w]` is
`t_vw`, so they are `natCard_edges_mem_add_one_le` and `finrank_le_natCard_edges_mem` in `Y`.
(d) is (b) at `w` together with (c). No subtraction in `ℕ` is used.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- **Interval transfer**: if `Ψ : [F, G] ≃o Face Y` lowers ranks by
`rk F`, the faces of rank `k` of `Y` above `Ψ H` correspond to the faces of `X` of rank
`k + rk F` between `H` and `G`. -/
theorem natCard_rank_ge_orderIso_Icc {X : Set E} {Y : Set E'} {F G : Face X}
    (Ψ : Set.Icc F G ≃o Face Y) (hΨ : ∀ H : Set.Icc F G, (Ψ H).rank + F.rank = (H : Face X).rank)
    (H : Set.Icc F G) (k : ℕ) :
    Nat.card {K : Face Y // K.rank = k ∧ Ψ H ≤ K} =
      Nat.card {K : Face X // K.rank = k + F.rank ∧ (H : Face X) ≤ K ∧ K ≤ G} := by
  refine Nat.card_congr
    { toFun := fun K ↦ ⟨(Ψ.symm K.val : Face X), ?_, ?_, (Ψ.symm K.val).property.2⟩
      invFun := fun K ↦ ⟨Ψ ⟨K.val, H.property.1.trans K.property.2.1, K.property.2.2⟩, ?_, ?_⟩
      left_inv := fun K ↦ ?_
      right_inv := fun K ↦ ?_ }
  · have := hΨ (Ψ.symm K.val)
    rw [Ψ.apply_symm_apply] at this
    omega
  · simpa using Ψ.symm.monotone K.property.2
  · have h1 := hΨ ⟨K.val, H.property.1.trans K.property.2.1, K.property.2.2⟩
    have h2 := K.property.1
    change (Ψ ⟨K.val, _⟩).rank + F.rank = K.val.rank at h1
    omega
  · exact Ψ.monotone K.property.2.1
  · exact Subtype.ext (Ψ.apply_symm_apply K.val)
  · exact Subtype.ext (by simp)

namespace PolytopeSet

variable {X : Set E} {v w : E}

/-- The vertex figure of an edge `[v, w]` of `X`: a polytope `Y` of dimension `dim X - 1` whose
vertex count is `deg v`, with a vertex `y` of degree `t_vw`. -/
private theorem exists_figure_edge (hX : PolytopeSet X) (hvw : IsEdge X v w) :
    ∃ Y : Set E, PolytopeSet Y ∧ Module.finrank ℝ (vectorSpan ℝ Y) + 1 =
        Module.finrank ℝ (vectorSpan ℝ X) ∧
      (extremePoints ℝ Y).ncard = Nat.card {G : Face X // G.rank = 2 ∧ v ∈ (G : Set E)} ∧
      ∃ y ∈ extremePoints ℝ Y, Nat.card {K : Face Y // K.rank = 2 ∧ y ∈ (K : Set E)} =
        Nat.card {H : Face X // H.rank = 3 ∧ segment ℝ v w ⊆ (H : Set E)} := by
  have hv : v ∈ extremePoints ℝ X := hvw.symm.mem_extremePoints_right
  have hvX : v ∈ X := extremePoints_subset hv
  obtain ⟨hne, hseg⟩ := isEdge_iff_isFaceOf_segment.1 hvw
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let vf : Face X := ⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩
  let e : Face X := ⟨segment ℝ v w, hseg⟩
  have hvf : vf ≤ top := singleton_subset_iff.2 hvX
  have hve : vf ≤ e := singleton_subset_iff.2 (left_mem_segment ℝ v w)
  have het : e ≤ top := hseg.isExtreme.subset
  have hvfrk : vf.rank = 1 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one vf ⟨v, rfl⟩
    change vf.rank = finrank ℝ (vectorSpan ℝ ({v} : Set E)) + 1 at this
    rw [vectorSpan_singleton, finrank_bot] at this
    exact this
  have hert : e.rank = 2 := (Face.rank_eq_two_iff_of_coe_eq_segment e rfl).2 hne
  have htop : top.rank = finrank ℝ (vectorSpan ℝ X) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one top ⟨v, hvX⟩
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hvf
  have hrke := hΨ ⟨e, hve, het⟩
  have hrkt := hΨ ⟨top, hvf, le_rfl⟩
  change (Ψ ⟨e, hve, het⟩).rank + vf.rank = e.rank at hrke
  change (Ψ ⟨top, hvf, le_rfl⟩).rank + vf.rank = top.rank at hrkt
  set Ytop : Face Y := Ψ ⟨top, hvf, le_rfl⟩
  have hYe : (Ψ ⟨e, hve, het⟩).rank = 1 := by omega
  have hYtopY : (Ytop : Set E) = Y := by
    refine subset_antisymm Ytop.isFaceOf.isExtreme.subset ?_
    let topY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
    have : Ψ.symm topY ≤ ⟨top, hvf, le_rfl⟩ := (Ψ.symm topY).property.2
    have h2 : topY ≤ Ytop := by
      simpa using Ψ.monotone this
    exact h2
  have hYne : (Ytop : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    have h4 : Ψ ⟨e, hve, het⟩ ≤ Ytop :=
      Ψ.monotone (show (⟨e, hve, het⟩ : Set.Icc vf top) ≤ ⟨top, hvf, le_rfl⟩ from het)
    have h3 := (Face.rank_strictMono hY).monotone h4
    omega
  have hvs := Face.rank_eq_finrank_vectorSpan_add_one Ytop hYne
  rw [hYtopY] at hvs
  refine ⟨Y, hY, by omega, ?_, ?_⟩
  · rw [← hY.natCard_rank_eq_one]
    let e₁ : {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} ≃
        {H : Set.Icc vf top // H.val.rank = 2} :=
      { toFun := fun K ↦ ⟨⟨K.val, singleton_subset_iff.2 K.property.2,
          K.val.isFaceOf.isExtreme.subset⟩, K.property.1⟩
        invFun := fun H ↦ ⟨H.val.val, H.property, H.val.property.1 rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine (Nat.card_congr (e₁.trans (Equiv.subtypeEquiv Ψ.toEquiv fun H ↦ ?_))).symm
    have := hΨ H
    change (Ψ H).rank + vf.rank = H.val.rank at this
    change H.val.rank = 2 ↔ (Ψ H).rank = 1
    omega
  · obtain ⟨y, hy, hyS⟩ := (Face.rank_eq_one_iff hY _).1 hYe
    refine ⟨y, hy, ?_⟩
    have h := natCard_rank_ge_orderIso_Icc Ψ hΨ ⟨e, hve, het⟩ 2
    rw [hvfrk] at h
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun K ↦ ?_))
      (h.trans (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun K ↦ ?_)))
    · change K.rank = 2 ∧ y ∈ (K : Set E) ↔ K.rank = 2 ∧ (Ψ ⟨e, hve, het⟩ : Set E) ⊆ K
      rw [hyS, singleton_subset_iff]
    · change K.rank = 2 + 1 ∧ (e : Set E) ⊆ K ∧ (K : Set E) ⊆ X ↔
        K.rank = 3 ∧ segment ℝ v w ⊆ (K : Set E)
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, K.isFaceOf.isExtreme.subset⟩⟩

/-- An edge `[v, w]` lies in at most `deg v - 1` faces of rank `3`. -/
theorem natCard_twoFaces_supset_edge_add_one_le (hX : PolytopeSet X) (hvw : IsEdge X v w) :
    Nat.card {H : Face X // H.rank = 3 ∧ segment ℝ v w ⊆ (H : Set E)} + 1 ≤
      Nat.card {G : Face X // G.rank = 2 ∧ v ∈ (G : Set E)} := by
  obtain ⟨Y, hY, -, hcard, y, hy, hdeg⟩ := hX.exists_figure_edge hvw
  rw [← hdeg, ← hcard]
  exact hY.natCard_edges_mem_add_one_le hy

/-- An edge `[v, w]` of a `d`-polytope lies in at least `d - 1` faces
of rank `3`, stated without subtraction. -/
theorem finrank_le_natCard_twoFaces_supset_edge_add_one (hX : PolytopeSet X)
    (hvw : IsEdge X v w) :
    Module.finrank ℝ (vectorSpan ℝ X) ≤
      Nat.card {H : Face X // H.rank = 3 ∧ segment ℝ v w ⊆ (H : Set E)} + 1 := by
  obtain ⟨Y, hY, hdim, -, y, hy, hdeg⟩ := hX.exists_figure_edge hvw
  have := hY.finrank_le_natCard_edges_mem hy
  omega

/-- If the far endpoint `w` of an edge has degree `d = dim X`, the
edge lies in exactly `d - 1` faces of rank `3`. -/
theorem natCard_twoFaces_supset_edge_add_one_eq (hX : PolytopeSet X) (hvw : IsEdge X v w)
    (hw : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      Module.finrank ℝ (vectorSpan ℝ X)) :
    Nat.card {H : Face X // H.rank = 3 ∧ segment ℝ v w ⊆ (H : Set E)} + 1 =
      Module.finrank ℝ (vectorSpan ℝ X) := by
  have h1 := hX.natCard_twoFaces_supset_edge_add_one_le hvw.symm
  have h2 := hX.finrank_le_natCard_twoFaces_supset_edge_add_one hvw
  rw [segment_symm] at h1
  omega

end PolytopeSet

end KalaiD5
