/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FigureEdge
public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect

/-!
# Tetrahedral incidence parity: facets with at most five vertices

All counts are counts of actual faces; nothing is assumed about face numbers. `V(S)` is
`extremePoints ℝ S`.
* Three-polytopes `Y` with five vertices (the kinds Z and S of a facet of a four-polytope):
  `ncard_extremePoints_twoFace_eq_three_of_nine` (Z: all `2`-faces are triangles),
  `exists_unique_square_of_eight` and `natCard_edges_mem_eq_three_iff_mem_square` (S: a unique
  square, the base; the vertices of degree `3` are those of the base).
* Four-polytopes `X`, a vertex `w`: the double counts `finsum_natCard_edges_mem_facets` (P1, through
  the vertex figure at `w`) and `finsum_natCard_squares_mem_facets` (P2).
* `even_natCard_tetrahedra_add_apices` (a): under (cap), the number of tetrahedral facets at `w`
  plus the number of bipyramidal facets with apex `w` is even. It sums the per-facet identity
  `deg_G w + q_G(w) + [G is T] + [G is Z with apex w] = 4` over the facets at `w`.
* `even_natCard_tetrahedra_add_apices_of_mem`: the same parity under the cap at `w` only; both
  parities
  share one private core, since `facet_identity` is applied only to the facets through `w`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace PolytopeSet

/-! ### Counting on finite types -/

/-- Splitting the elements satisfying `p` according to `q`. -/
private theorem natCard_add_natCard_not {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {a // p a ∧ q a} + Nat.card {a // p a ∧ ¬q a} = Nat.card {a // p a} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter p) q
  simpa [Finset.filter_filter] using this

/-- The number of elements satisfying `p` is the sum of the indicators. -/
private theorem natCard_subtype_eq_sum {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : Nat.card {a // p a} = ∑ a, if p a then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- Double counting of a relation `r` between two finite types: both sides count the pairs
`(a, b)` with `r a b`. -/
private theorem finsum_natCard_comm {α β : Type*} [Finite α] [Finite β] (r : α → β → Prop) :
    ∑ᶠ a, Nat.card {b // r a b} = ∑ᶠ b, Nat.card {a // r a b} := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Nat.card_sigma, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨p.2.val, p.1, p.2.property⟩
      invFun := fun p ↦ ⟨p.2.val, p.1, p.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- If the values of `f` sum to `3 |α| + k`, the excesses `f a - 3` sum to `k`. -/
private theorem finsum_sub_three_eq {α : Type*} [Finite α] (f : α → ℕ)
    {k : ℕ} (hs : ∑ᶠ a, f a = 3 * Nat.card α + k) : ∑ᶠ a, ((f a : ℤ) - 3) = k := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype] at hs ⊢
  rw [Finset.sum_sub_distrib]
  have : ((∑ a, f a : ℕ) : ℤ) = 3 * Fintype.card α + k := by
    rw [hs, Nat.card_eq_fintype_card]; push_cast; ring
  push_cast at this
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-! ### Three-polytopes with five vertices -/

section FiveVertices

variable {Y : Set E}

/-- **Kind Z**): in a three-polytope with five
vertices and nine edges, every `2`-face (a face of rank `3`) is a triangle. The vertex counts of
the `2`-faces add up to `2 f_1 = 18` (`finsum_ncard_extremePoints_twoFaces`), there are `f_2 = 6`
of them (`five_vertex_counts`), and each has at least three vertices. -/
theorem ncard_extremePoints_twoFace_eq_three_of_nine (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h5 : (V Y).ncard = 5)
    (h9 : Nat.card {K : Face Y // K.rank = 2} = 9) {C : Face Y} (hC : C.rank = 3) :
    (V (C : Set E)).ncard = 3 := by
  have := hY.finite_face
  have := Fintype.ofFinite {C : Face Y // C.rank = 3}
  have hf2 : Nat.card {G : Face Y // G.rank = 3} = 6 := by
    rcases (five_vertex_counts hY h3 h5).1 with ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
  have hge := fun D : {C : Face Y // C.rank = 3} ↦
    hY.three_le_ncard_extremePoints_twoFace D.val D.property
  have h0 := finsum_sub_three_eq (fun D : {C : Face Y // C.rank = 3} ↦ (V (D.val : Set E)).ncard)
    (k := 0) ((hY.finsum_ncard_extremePoints_twoFaces h3).trans (by omega))
  rw [finsum_eq_sum_of_fintype, Nat.cast_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun D _ ↦ by have := hge D; omega] at h0
  have := h0 ⟨C, hC⟩ (Finset.mem_univ _)
  simp only at this
  omega

/-- **Kind S**): a three-polytope with five
vertices and eight edges has exactly one `2`-face with four vertices, its base; the five `2`-faces
have `2 f_1 = 16 = 3 · 5 + 1` vertices in total. -/
theorem exists_unique_square_of_eight (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h5 : (V Y).ncard = 5)
    (h8 : Nat.card {K : Face Y // K.rank = 2} = 8) :
    ∃! B : Face Y, B.rank = 3 ∧ (V (B : Set E)).ncard = 4 := by
  have := hY.finite_face
  have := Fintype.ofFinite {C : Face Y // C.rank = 3}
  have hf2 : Nat.card {G : Face Y // G.rank = 3} = 5 := by
    rcases (five_vertex_counts hY h3 h5).1 with ⟨-, h2⟩ | ⟨h1, -⟩ <;> omega
  have hge := fun D : {C : Face Y // C.rank = 3} ↦
    hY.three_le_ncard_extremePoints_twoFace D.val D.property
  classical
  have h1 := finsum_sub_three_eq (fun D : {C : Face Y // C.rank = 3} ↦ (V (D.val : Set E)).ncard)
    (k := 1) ((hY.finsum_ncard_extremePoints_twoFaces h3).trans (by omega))
  rw [finsum_eq_sum_of_fintype] at h1
  have hnn : ∀ D ∈ (Finset.univ : Finset {C : Face Y // C.rank = 3}),
      0 ≤ ((V (D.val : Set E)).ncard : ℤ) - 3 := fun D _ ↦ by have := hge D; omega
  obtain ⟨D, -, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun D : {C : Face Y // C.rank = 3} ↦ ((V (D.val : Set E)).ncard : ℤ) - 3)
    (by rw [h1]; norm_num)
  have hle := Finset.single_le_sum hnn (Finset.mem_univ D)
  have hD4 : (V (D.val : Set E)).ncard = 4 := by
    have := hge D
    rw [h1] at hle
    omega
  refine ⟨D.val, ⟨D.property, hD4⟩, fun B hB ↦ ?_⟩
  by_contra hne
  have hD' : (⟨B, hB.1⟩ : {C : Face Y // C.rank = 3}) ≠ D := fun h ↦ hne (congrArg Subtype.val h)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {D, ⟨B, hB.1⟩})
    fun D _ _ ↦ hnn D (Finset.mem_univ D)
  rw [Finset.sum_pair hD'.symm, h1] at h2
  have hB4 : (V ((⟨B, hB.1⟩ : {C : Face Y // C.rank = 3}).val : Set E)).ncard = 4 := hB.2
  omega

/-- **Kind S**): in a three-polytope with five
vertices and eight edges, with base `B`, a vertex has degree `3` iff it lies in `B`. The unique
vertex `a` outside `B` lies in the four edges not contained in `B` (the edges of the polygon `B`
are four; an edge with both ends in `B` lies in `B`), so it has degree `4`, and it is the only
vertex of degree `4` since `2 f_1 - 15 = 1` vertices have degree `4`. -/
theorem natCard_edges_mem_eq_three_iff_mem_square (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h5 : (V Y).ncard = 5)
    (h8 : Nat.card {K : Face Y // K.rank = 2} = 8) {B : Face Y} (hB : B.rank = 3)
    (hB4 : (V (B : Set E)).ncard = 4) {w : E} (hw : w ∈ V Y) :
    Nat.card {K : Face Y // K.rank = 2 ∧ w ∈ (K : Set E)} = 3 ↔ w ∈ (B : Set E) := by
  classical
  have := hY.finite_face
  obtain ⟨-, hdeg, hcnt⟩ := five_vertex_counts hY h3 h5
  have hBpoly : PolytopeSet (B : Set E) := B.isFaceOf.polytopeSet hY
  have hVB : V (B : Set E) = (B : Set E) ∩ V Y := B.isFaceOf.extremePoints_eq
  -- the vertex `a` outside the base
  obtain ⟨a, ha⟩ : ∃ a, V Y \ V (B : Set E) = {a} := by
    rw [← Set.ncard_eq_one, Set.ncard_sdiff (hVB ▸ inter_subset_right)
      hBpoly.extremePoints_finite, h5, hB4]
  have haY : a ∈ V Y := (ha ▸ Set.mem_singleton a : a ∈ V Y \ V (B : Set E)).1
  have hmem : ∀ x ∈ V Y, x ∈ (B : Set E) ↔ x ≠ a := fun x hx ↦ by
    have h2 := Set.ext_iff.1 ha x
    simp only [mem_sdiff, mem_singleton_iff, hx, true_and] at h2
    rw [Ne, ← h2, not_not, hVB]
    exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  -- the four edges of the polygon `B`; every other edge contains `a`
  have hin : Nat.card {K : Face Y // K.rank = 2 ∧ (K : Set E) ⊆ B} = 4 := by
    have hB2 : finrank ℝ (vectorSpan ℝ (B : Set E)) = 2 := by
      have := Face.rank_eq_finrank_vectorSpan_add_one B
        (ne_empty_iff_nonempty.1 fun h0 ↦ by simp [(Face.rank_eq_zero_iff B).2 h0] at hB)
      omega
    rw [← hB4, ← hBpoly.natCard_polygon_edges hB2, Face.natCard_rank_eq B 2]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ and_comm)
  have hout : Nat.card {K : Face Y // K.rank = 2 ∧ ¬(K : Set E) ⊆ B} ≤
      Nat.card {K : Face Y // K.rank = 2 ∧ a ∈ (K : Set E)} := by
    refine Nat.card_le_card_of_injective
      (fun K ↦ ⟨K.val, K.property.1,
          ?_⟩) fun K L h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    by_contra haK
    obtain ⟨v, hv, u, hu, -, hK⟩ := (Face.rank_eq_two_iff hY K.val).1 K.property.1
    refine K.property.2 ?_
    have hvK : v ∈ (K.val : Set E) := hK ▸ left_mem_segment ℝ v u
    have huK : u ∈ (K.val : Set E) := hK ▸ right_mem_segment ℝ v u
    rw [hK]
    exact B.isFaceOf.convex.segment_subset ((hmem v hv).2 fun h ↦ haK (h ▸ hvK))
      ((hmem u hu).2 fun h ↦ haK (h ▸ huK))
  have hsplit := natCard_add_natCard_not (α := Face Y) (fun K ↦ K.rank = 2)
    (fun K ↦ (K : Set E) ⊆ B)
  have hdega : Nat.card {K : Face Y // K.rank = 2 ∧ a ∈ (K : Set E)} = 4 := by
    have := hdeg a haY; omega
  -- `a` is the only vertex of degree `4`
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 (by omega : {w | w ∈ V Y ∧
      Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4}.ncard = 1)
  have hca : ∀ x ∈ V Y, Nat.card {K : Face Y // K.rank = 2 ∧ x ∈ (K : Set E)} = 4 → x = a :=
    fun x hx hx4 ↦ by
      have h1 : x ∈ {w | w ∈ V Y ∧ Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4} :=
        ⟨hx, hx4⟩
      have h2 : a ∈ {w | w ∈ V Y ∧ Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4} :=
        ⟨haY, hdega⟩
      rw [hc] at h1 h2
      exact h1.trans h2.symm
  rw [hmem w hw]
  refine ⟨fun h hwa ↦ ?_, fun hwa ↦ ?_⟩
  · subst hwa; omega
  · rcases hdeg w hw with h | h
    · exact h
    · exact absurd (hca w hw h) hwa

end FiveVertices

/-- The faces of rank `n` of a face `F` of `X` satisfying a condition on the underlying set are
the faces of `X` of rank `n` contained in `F` satisfying it (`Face.natCard_rank_eq` with a
condition on the carrier). -/
private theorem natCard_face_pred {X : Set E} (F : Face X) (n : ℕ) (p : Set E → Prop) :
    Nat.card {K : Face (F : Set E) // K.rank = n ∧ p K} =
      Nat.card {K : Face X // (K : Set E) ⊆ F ∧ K.rank = n ∧ p K} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun K ↦ ⟨F.ofFace K.val, K.val.isFaceOf.isExtreme.subset, by simpa using K.property⟩) ⟨?_, ?_⟩)
  · exact fun K L h ↦ Subtype.ext (Face.ofFace_injective F (congrArg Subtype.val h))
  · rintro ⟨K, hK, hn⟩
    obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq F K hK
    exact ⟨⟨K', by simpa [← hK'] using hn⟩, Subtype.ext hK'⟩

section FourPolytopes

variable {X : Set E} {w : E}

/-- **(P2)**: in a four-polytope `X`, summing over the
facets `G ∋ w` the number of squares of `G` through `w` counts each square of `X` through `w`
twice, because a face of rank `3` lies in exactly two facets (`natCard_facets_ge_ridge`). -/
theorem finsum_natCard_squares_mem_facets (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ V X) :
    ∑ᶠ G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)},
        Nat.card {C : Face (G : Set E) //
          C.rank = 3 ∧ w ∈ (C : Set E) ∧ (V (C : Set E)).ncard = 4} =
      2 * Nat.card {C : Face X // C.rank = 3 ∧ w ∈ (C : Set E) ∧ (V (C : Set E)).ncard = 4} := by
  have _ := hw -- the vertex hypothesis is not needed: only `w ∈ C` is used
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3 ∧ w ∈ (C : Set E) ∧ (V (C : Set E)).ncard = 4}
  let r : {C : Face X // C.rank = 3 ∧ w ∈ (C : Set E) ∧ (V (C : Set E)).ncard = 4} →
      {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} → Prop := fun C G ↦ C.val ≤ G.val
  have h1 : ∀ G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)},
      Nat.card {C : Face (G.val : Set E) // C.rank = 3 ∧ w ∈ (C : Set E) ∧
        (V (C : Set E)).ncard = 4} = Nat.card {C // r C G} := fun G ↦ by
    rw [natCard_face_pred G.val 3 (fun S ↦ w ∈ S ∧ (V S).ncard = 4)]
    exact Nat.card_congr
      { toFun := fun C ↦ ⟨⟨C.val, C.property.2⟩, C.property.1⟩
        invFun := fun C ↦ ⟨C.val.val, C.property, C.val.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h2 : ∀ C : {C : Face X // C.rank = 3 ∧ w ∈ (C : Set E) ∧ (V (C : Set E)).ncard = 4},
      Nat.card {G // r C G} = 2 := fun C ↦ by
    refine Eq.trans (Nat.card_congr ?_) (natCard_facets_ge_ridge hX (k :=
        2) (by omega) C.val C.property.1)
    exact
      { toFun := fun G ↦ ⟨G.val.val, G.property, G.val.property.1⟩
        invFun := fun G ↦ ⟨⟨G.val, G.property.2, G.property.1 C.property.2.1⟩, G.property.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [finsum_congr h1, ← finsum_natCard_comm r, finsum_congr h2, finsum_eq_sum_of_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-- The faces of rank `k + rk F` of `X` between `F` and `H` are the faces of rank `k` of `Y` below
`Ψ H` (the companion of `natCard_rank_ge_orderIso_Icc`, which counts the faces above `Ψ H`). -/
private theorem natCard_rank_le_orderIso_Icc {Y : Set E} {F G : Face X}
    (Ψ : Set.Icc F G ≃o Face Y) (hΨ : ∀ H : Set.Icc F G, (Ψ H).rank + F.rank = (H : Face X).rank)
    (H : Set.Icc F G) (k : ℕ) :
    Nat.card {K : Face Y // K.rank = k ∧ K ≤ Ψ H} =
      Nat.card {K : Face X // K.rank = k + F.rank ∧ F ≤ K ∧ K ≤ H} := by
  refine Nat.card_congr
    { toFun := fun K ↦ ⟨(Ψ.symm K.val : Face X), ?_, (Ψ.symm K.val).property.1, ?_⟩
      invFun := fun K ↦ ⟨Ψ ⟨K.val, K.property.2.1, K.property.2.2.trans H.property.2⟩, ?_, ?_⟩
      left_inv := fun K ↦ ?_
      right_inv := fun K ↦ ?_ }
  · have := hΨ (Ψ.symm K.val)
    rw [Ψ.apply_symm_apply] at this
    have := K.property.1
    omega
  · simpa using Ψ.symm.monotone K.property.2
  · have h1 := hΨ ⟨K.val, K.property.2.1, K.property.2.2.trans H.property.2⟩
    have h2 := K.property.1
    change (Ψ ⟨K.val, _⟩).rank + F.rank = K.val.rank at h1
    omega
  · exact Ψ.monotone K.property.2.2
  · exact Subtype.ext (Ψ.apply_symm_apply K.val)
  · exact Subtype.ext (by simp)

/-- `X` as a face of itself. -/
private def topFace (hX : PolytopeSet X) : Face X := ⟨X, IsFaceOf.self hX.convex⟩

/-- **The vertex figure**: for a vertex `w` of a
four-polytope `X` there is a three-polytope `Y` and an order isomorphism from the faces of `X`
containing `w` onto the faces of `Y`, lowering ranks by one. -/
private theorem exists_vertexFigure (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hw : w ∈ V X) :
    ∃ Y : Set E, PolytopeSet Y ∧ finrank ℝ (vectorSpan ℝ Y) = 3 ∧
      ∃ Ψ : Set.Icc (Face.ofExtremePoint hw) (topFace hX) ≃o Face Y,
        ∀ H : Set.Icc (Face.ofExtremePoint hw) (topFace hX),
          (Ψ H).rank + 1 = (H : Face X).rank := by
  have hvf : Face.ofExtremePoint hw ≤ topFace hX := (Face.ofExtremePoint_le_iff hw _).2 hw.1
  have hvfrk : (Face.ofExtremePoint hw).rank = 1 := Face.rank_ofExtremePoint hw
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hvf
  have hrk : ∀ H : Set.Icc (Face.ofExtremePoint hw) (topFace hX),
      (Ψ H).rank + 1 = (H : Face X).rank :=
    fun H ↦ by rw [← hvfrk]; exact hΨ H
  refine ⟨Y, hY, ?_, Ψ, hrk⟩
  -- the top of `Y` is the image of `X`, a face of rank `dim X`
  let topY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
  have htopY : Ψ ⟨topFace hX, hvf, le_rfl⟩ = topY := by
    refine le_antisymm (Ψ ⟨topFace hX, hvf, le_rfl⟩).isFaceOf.isExtreme.subset ?_
    have : Ψ.symm topY ≤ ⟨topFace hX, hvf, le_rfl⟩ := (Ψ.symm topY).property.2
    simpa using Ψ.monotone this
  have h1 := hrk ⟨topFace hX, hvf, le_rfl⟩
  rw [htopY] at h1
  have h2 : (topFace hX).rank = finrank ℝ (vectorSpan ℝ X) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one (topFace hX) ⟨w, hw.1⟩
  change topY.rank + 1 = (topFace hX).rank at h1
  have hYne : (topY : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    have := (Face.rank_eq_zero_iff topY).2 h0
    omega
  have h3 : topY.rank = finrank ℝ (vectorSpan ℝ Y) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one topY hYne
  omega

/-- **(P1)**: in a four-polytope `X`, summing over the
facets `G ∋ w` the number of edges of `G` at `w` counts each `2`-face of `X` through `w` twice.
Through the vertex figure `Y` at `w`, the facets at `w` are the `2`-faces of the three-polytope `Y`,
the edges of `G` at `w` are the vertices of the polygon `G ∩ Π` (a face of `Y`), and the `2`-faces
at `w` are the edges of `Y`; the claim is `finsum_ncard_extremePoints_twoFaces` for `Y`. -/
theorem finsum_natCard_edges_mem_facets (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ V X) :
    ∑ᶠ G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)},
        Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} =
      2 * Nat.card {K : Face X // K.rank = 3 ∧ w ∈ (K : Set E)} := by
  obtain ⟨Y, hY, h3, Ψ, hrk⟩ := exists_vertexFigure hX h4 hw
  have hvfrk : (Face.ofExtremePoint hw).rank = 1 := Face.rank_ofExtremePoint hw
  -- the faces of rank `n + 1` of `X` through `w` are the faces of rank `n` of `Y`
  let e : ∀ n : ℕ, {K : Face X // K.rank = n + 1 ∧ w ∈ (K : Set E)} ≃
      {C : Face Y // C.rank = n} := fun n ↦
    ({ toFun := fun K ↦ ⟨⟨K.val, singleton_subset_iff.2 K.property.2,
        K.val.isFaceOf.isExtreme.subset⟩, K.property.1⟩
       invFun := fun H ↦ ⟨H.val.val, H.property, H.val.property.1 rfl⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } :
      {K : Face X // K.rank = n + 1 ∧ w ∈ (K : Set E)} ≃
        {H : Set.Icc (Face.ofExtremePoint hw) (topFace hX) // H.val.rank = n + 1}).trans
      (Equiv.subtypeEquiv Ψ.toEquiv fun H ↦ by
        have := hrk H
        change H.val.rank = n + 1 ↔ (Ψ H).rank = n
        omega)
  -- the edges of `G` at `w` are the vertices of the face `Ψ G` of `Y`
  have hdeg : ∀ G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)},
      Nat.card {K : Face (G.val : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} =
        (V ((e 3 ⟨G.val, G.property.1, G.property.2⟩ : Face Y) : Set E)).ncard := fun G ↦ by
    let H : Set.Icc (Face.ofExtremePoint hw) (topFace hX) :=
      ⟨G.val, singleton_subset_iff.2 G.property.2, G.val.isFaceOf.isExtreme.subset⟩
    calc Nat.card {K : Face (G.val : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)}
        = Nat.card {K : Face X // (K : Set E) ⊆ G.val ∧ K.rank = 2 ∧ w ∈ (K : Set E)} :=
          natCard_face_pred G.val 2 (fun S ↦ w ∈ S)
      _ = Nat.card {K : Face X //
            K.rank = 1 + (Face.ofExtremePoint hw).rank ∧ Face.ofExtremePoint hw ≤ K ∧
              K ≤ H.val} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ by
            rw [hvfrk]
            exact ⟨fun h ↦ ⟨h.2.1, singleton_subset_iff.2 h.2.2, h.1⟩,
              fun h ↦ ⟨h.2.2, h.1, singleton_subset_iff.1 h.2.1⟩⟩)
      _ = Nat.card {K : Face Y // K.rank = 1 ∧ K ≤ Ψ H} :=
          (natCard_rank_le_orderIso_Icc Ψ (fun H ↦ by have := hrk H; omega) H 1).symm
      _ = Nat.card {K : Face Y // (K : Set E) ⊆ Ψ H ∧ K.rank = 1} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ and_comm)
      _ = Nat.card {K : Face ((Ψ H : Face Y) : Set E) // K.rank = 1} :=
          (Face.natCard_rank_eq (Ψ H) 1).symm
      _ = (V ((Ψ H : Face Y) : Set E)).ncard :=
          ((Ψ H).isFaceOf.polytopeSet hY).natCard_rank_eq_one
  have := hX.finite_face
  calc ∑ᶠ G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)},
        Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)}
      = ∑ᶠ G : {G : Face X // G.rank = 3 + 1 ∧ w ∈ (G : Set E)},
          (V ((e 3 G : Face Y) : Set E)).ncard := finsum_congr hdeg
    _ = ∑ᶠ C : {C : Face Y // C.rank = 3}, (V (C : Set E)).ncard :=
        finsum_comp_equiv (e 3) (f := fun C : {C : Face Y // C.rank =
            3} ↦ (V (C.val : Set E)).ncard)
    _ = 2 * Nat.card {C : Face Y // C.rank = 2} := hY.finsum_ncard_extremePoints_twoFaces h3
    _ = 2 * Nat.card {K : Face X // K.rank = 3 ∧ w ∈ (K : Set E)} :=
        congrArg (2 * ·) (Nat.card_congr (e 2)).symm

end FourPolytopes

/-! ### The identity `(*)` for one facet and part (a) -/

/-- **The identity `(*)`**: for a vertex `w` of a
three-polytope `G` with at most five vertices,
`deg_G w + q_G(w) + [G is T] + [G is Z with apex w] = 4`, where `q_G(w)` counts the `2`-faces of
`G` through `w` with four vertices. The five cases are tetrahedron, square pyramid with `w` in
the base or the apex, and bipyramid with `w` an apex or not. -/
private theorem facet_identity {G : Set E} (hG : PolytopeSet G)
    (h3 : finrank ℝ (vectorSpan ℝ G) = 3) (hcap : (V G).ncard ≤ 5) {w : E} (hw : w ∈ V G) :
    Nat.card {K : Face G // K.rank = 2 ∧ w ∈ (K : Set E)} +
      Nat.card {C : Face G // C.rank = 3 ∧ w ∈ (C : Set E) ∧ (V (C : Set E)).ncard = 4} +
      (if (V G).ncard = 4 then 1 else 0) +
      (if (V G).ncard = 5 ∧ Nat.card {K : Face G // K.rank = 2} = 9 ∧
          Nat.card {K : Face G // K.rank = 2 ∧ w ∈ (K : Set E)} = 3 then 1 else 0) = 4 := by
  classical
  have hge := hG.finrank_vectorSpan_add_one_le_ncard ⟨w, extremePoints_subset hw⟩
  rw [h3] at hge
  have hnosq : (∀ C : Face G, C.rank = 3 → (V (C : Set E)).ncard = 3) →
      Nat.card {C : Face G // C.rank = 3 ∧ w ∈ (C : Set E) ∧ (V (C : Set E)).ncard = 4} = 0 :=
    fun h ↦ Nat.card_eq_zero.2 (Or.inl ⟨fun C ↦ by have := h C.val C.property.1; omega⟩)
  rcases (by omega : (V G).ncard = 4 ∨ (V G).ncard = 5) with h4 | h5
  · -- tetrahedron
    have hn : (V G).ncard = finrank ℝ (vectorSpan ℝ G) + 1 := by omega
    have hdeg := (hG.natCard_edges_mem_add_one_eq_iff hw).2 fun x hx hxw ↦
      hG.isEdge_of_ncard_extremePoints_eq hn hw hx hxw.symm
    rw [hnosq fun C _ ↦ (hG.ncard_extremePoints_face_eq_rank hn C).trans ‹_›]
    split_ifs <;> omega
  · obtain ⟨hcounts, hdegs, -⟩ := five_vertex_counts hG h3 h5
    have hd := hdegs w hw
    rcases hcounts with ⟨h8, -⟩ | ⟨h9, -⟩
    · -- square pyramid
      obtain ⟨B, ⟨hB, hB4⟩, huniq⟩ := hG.exists_unique_square_of_eight h3 h5 h8
      have hiff := hG.natCard_edges_mem_eq_three_iff_mem_square h3 h5 h8 hB hB4 hw
      by_cases hwB : w ∈ (B : Set E)
      · have hq : Nat.card {C : Face G // C.rank = 3 ∧ w ∈ (C : Set E) ∧
            (V (C : Set E)).ncard = 4} = 1 := by
          rw [Nat.card_eq_one_iff_unique]
          exact ⟨⟨fun C D ↦ Subtype.ext ((huniq C.val ⟨C.property.1, C.property.2.2⟩).trans
            (huniq D.val ⟨D.property.1, D.property.2.2⟩).symm)⟩, ⟨⟨B, hB, hwB, hB4⟩⟩⟩
        have := hiff.2 hwB
        rw [hq]
        split_ifs <;> omega
      · have hq : Nat.card {C : Face G // C.rank = 3 ∧ w ∈ (C : Set E) ∧
            (V (C : Set E)).ncard = 4} = 0 :=
          Nat.card_eq_zero.2 (Or.inl ⟨fun C ↦ hwB (huniq C.val ⟨C.property.1,
              C.property.2.2⟩ ▸ C.property.2.1)⟩)
        have := mt hiff.1 hwB
        rw [hq]
        split_ifs <;> omega
    · -- bipyramid
      rw [hnosq fun C hC ↦ hG.ncard_extremePoints_twoFace_eq_three_of_nine h3 h5 h9 hC]
      split_ifs <;> omega

variable {X : Set E} {w : E}

/-- Shared core of `even_natCard_tetrahedra_add_apices` and its local form: the cap is required
only for the facets through `w`, since `facet_identity` is applied only to those. -/
private theorem even_natCard_tetrahedra_add_apices_core (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hcap : ∀ G : Face X, G.rank = 4 → w ∈ (G : Set E) → (V (G : Set E)).ncard ≤ 5)
    (hw : w ∈ V X) :
    Even (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ w ∈ (G : Set E)} +
      Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)}
  have hP1 := hX.finsum_natCard_edges_mem_facets h4 hw
  have hP2 := hX.finsum_natCard_squares_mem_facets h4 hw
  rw [finsum_eq_sum_of_fintype] at hP1 hP2
  let pT : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} → Prop := fun G ↦ (V (G.val : Set
    E)).ncard = 4
  let pZ : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} → Prop := fun G ↦
    (V (G.val : Set E)).ncard = 5 ∧ Nat.card {K : Face (G.val : Set E) // K.rank = 2} = 9 ∧
      Nat.card {K : Face (G.val : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3
  have hid : ∀ G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)},
      Nat.card {K : Face (G.val : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} +
        Nat.card {C : Face (G.val : Set E) // C.rank = 3 ∧ w ∈ (C : Set E) ∧
          (V (C : Set E)).ncard = 4} + (if pT G then 1 else 0) + (if pZ G then 1 else 0) = 4 :=
    fun G ↦ by
    have h3 : finrank ℝ (vectorSpan ℝ (G.val : Set E)) = 3 := by
      have := Face.rank_eq_finrank_vectorSpan_add_one G.val ⟨w, G.property.2⟩
      omega
    have hV : V (G.val : Set E) = (G.val : Set E) ∩ V X := G.val.isFaceOf.extremePoints_eq
    exact facet_identity (G.val.isFaceOf.polytopeSet hX) h3 (hcap G.val G.property.1 G.property.2)
        (hV ▸ ⟨G.property.2, hw⟩)
  have hsum := Finset.sum_congr rfl fun G (_ : G ∈ Finset.univ) ↦ hid G
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Fintype.card_eq_nat_card] at hsum
  have hT := natCard_subtype_eq_sum pT
  have hZ := natCard_subtype_eq_sum pZ
  have eT : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ w ∈ (G : Set E)} =
      Nat.card {G // pT G} := Nat.card_congr
    { toFun := fun G ↦ ⟨⟨G.val, G.property.1, G.property.2.2⟩, G.property.2.1⟩
      invFun := fun G ↦ ⟨G.val.val, G.val.property.1, G.property, G.val.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eZ : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} =
      Nat.card {G // pZ G} := Nat.card_congr
    { toFun := fun G ↦ ⟨⟨G.val, G.property.1, G.property.2.2.2.1⟩, G.property.2.1, G.property.2.2.1,
        G.property.2.2.2.2⟩
      invFun := fun G ↦ ⟨G.val.val, G.val.property.1, G.property.1, G.property.2.1,
          G.val.property.2, G.property.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [eT, eZ, Nat.even_iff]
  omega

/-- **Tetrahedral incidence parity**: if every facet of a
four-polytope `X` has at most five vertices, then at every vertex `w` the number of tetrahedral
facets through `w` plus the number of bipyramidal facets with apex `w` (a facet with five
vertices, nine edges and `w` of degree `3`) is even. Summing `(*)` over the facets at `w` gives
`T(w) + Z^(w) = 4 φ(w) - 2 t(w) - 2 s(w)`, with (P1) and (P2). -/
theorem even_natCard_tetrahedra_add_apices (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5) (hw : w ∈ V X) :
    Even (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ w ∈ (G : Set E)} +
      Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}) :=
  even_natCard_tetrahedra_add_apices_core hX h4 (fun G hG _ ↦ hcap G hG) hw

/-- **Local triangle parity**: the parity of
`even_natCard_tetrahedra_add_apices` holds at a vertex `w` of a four-polytope `X` as soon as every
facet of `X` through `w` has at most five vertices (the cap is needed only at `w`). This is the
proof of `even_natCard_tetrahedra_add_apices` with the cap applied only to the facets through
`w`. -/
theorem even_natCard_tetrahedra_add_apices_of_mem {X : Set E} {w : E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hcap : ∀ G : Face X, G.rank = 4 → w ∈ (G : Set E) →
      (extremePoints ℝ (G : Set E)).ncard ≤ 5)
    (hw : w ∈ extremePoints ℝ X) :
    Even (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4 ∧
        w ∈ (G : Set E)} +
      Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}) :=
  even_natCard_tetrahedra_add_apices_core hX h4 hcap hw

end PolytopeSet

end KalaiD5
