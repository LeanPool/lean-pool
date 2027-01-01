/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.Counting.Flags
public import LeanPool.KalaiD5.Counting.LocalCharge
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Geometry.PolarDualFaces
public import LeanPool.KalaiD5.Geometry.PolarPolytope

/-!
# Dehn–Sommerville for simplicial five-polytopes; the polar of a simple polytope

* `PolytopeSet.faceCount_eq_of_isSimplicial_five`: for a simplicial five-polytope `P`,
  `s(P) = 12 f₁ - 30 f₀ + 63` in `ℤ`, with `f₀` the number of vertices and `f₁` the number of
  faces of rank `2`.
* `PolytopeSet.toricG2_eq_of_isSimplicial_five`: `g₂^tor(P) = f₁ - 5 f₀ + 15`.
* `PolytopeSet.isSimplicial_polar_of_two_mul_eq`: if `X` has core point `0` and `2 f₁ = d f₀`
  (every vertex lies in exactly `d` edges), then `X°` is simplicial.

Proof of the first two: every proper face of a simplicial `P` lies in a facet, which is a
polytope with `dim + 1` vertices, so it has rank-many vertices. This
gives `f₀₄ = 5 f₄`, `f₀₃ = 4 f₃`, `f₀₂ = 3 f₂`, `f₃₄ = 5 f₄ = 2 f₃`, and `Δ₂ = 0`; Euler's relation
and the ledger `f₀₃ = f₀₄ + f₀₂ - 2 f₁` then determine `f₂, f₃, f₄` from `f₀, f₁`. Proof of the
third: the facets of `X°` are the polar faces of the vertices `v` of `X`, with as many
vertices as there are facets of `X` through `v`; the vertex figure of `v` has `d` vertices in
dimension `d - 1`, hence `d` facets.

Throughout, faces of rank `k` have dimension `k - 1`, so `f_i` counts the faces of rank `i + 1`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-! ### Faces of a simplicial five-polytope are simplices -/

section FivePolytope

variable {P : Set E}

/-- A facet `F` of a simplicial five-polytope is a polytope with `dim F + 1 = 5` vertices. -/
private theorem ncard_extremePoints_facet (h5 : finrank ℝ (vectorSpan ℝ P) = 5)
    (hs : IsSimplicial P) {F : Face P} (hF : F.rank = 5) :
    (extremePoints ℝ (F : Set E)).ncard = finrank ℝ (vectorSpan ℝ (F : Set E)) + 1 ∧
      finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
  have hFne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have hrk := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  have := hs F (by rw [hF, h5])
  omega

/-- In a simplicial five-polytope, a facet has `C(5, 4) = 5` faces of rank `4`. -/
private theorem natCard_rank_four_facet (hP : PolytopeSet P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) (hs : IsSimplicial P) {F : Face P} (hF : F.rank = 5) :
    Nat.card {H : Face (F : Set E) // H.rank = 4} = 5 := by
  obtain ⟨hn, hd⟩ := ncard_extremePoints_facet h5 hs hF
  exact (natCard_rank_eq_choose (F.isFaceOf.polytopeSet hP) hn 4).trans
    (by
      change (finrank ℝ (vectorSpan ℝ (F : Set E)) + 1).choose 4 = 5
      rw [hd]
      rfl)

/-- Every face of rank at most `5` of a simplicial five-polytope has rank-many vertices: it lies in
a facet, which is a simplex. -/
private theorem ncard_extremePoints_face_of_rank_le (hP : PolytopeSet P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) (hs : IsSimplicial P) (G : Face P) (hG : G.rank ≤ 5) :
    (extremePoints ℝ (G : Set E)).ncard = G.rank := by
  have hPne : P.Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at h5
    exact absurd h5 (by norm_num)
  let top : Face P := ⟨P, IsFaceOf.self hP.convex⟩
  have htop : top.rank = 6 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one top hPne
    change top.rank = finrank ℝ (vectorSpan ℝ P) + 1 at this
    omega
  have hGP : (G : Set E) ≠ P := fun h ↦ by
    have := Face.rank_eq_of_coe_eq (K := G) (L := top) h
    omega
  obtain ⟨F, hGF, hF⟩ := Face.exists_le_rank_eq_finrank hP G hGP
  rw [h5] at hF
  obtain ⟨hn, -⟩ := ncard_extremePoints_facet h5 hs hF
  obtain ⟨G', hG'⟩ := Face.exists_ofFace_eq F G hGF
  have hGG : (G' : Set E) = G := congrArg (fun K : Face P ↦ (K : Set E)) hG'
  rw [← hGG]
  exact (ncard_extremePoints_face_eq_rank (F.isFaceOf.polytopeSet hP) hn G').trans
    (Face.rank_eq_of_coe_eq hGG.symm ▸ Face.rank_eq_of_coe_eq (K := G') (L := G') rfl)

/-- A constant summed over the faces of rank `n` of a polytope. -/
private theorem finsum_const_natCard (hP : PolytopeSet P) (n c : ℕ) :
    ∑ᶠ _F : {F : Face P // F.rank = n}, c = c * Nat.card {F : Face P // F.rank = n} := by
  have := hP.finite_face
  have := Fintype.ofFinite {F : Face P // F.rank = n}
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul, mul_comm]

/-- `f_{0,j} = (j + 1) f_j` for the flags (vertex, face of rank `k + 1 ≤ 5`) of a simplicial
five-polytope: each face of rank `k + 1` has `k + 1` vertices. -/
private theorem natCard_flag_one_eq (hP : PolytopeSet P) (h5 : finrank ℝ (vectorSpan ℝ P) = 5)
    (hs : IsSimplicial P) {k : ℕ} (hk : k + 1 ≤ 5) :
    Nat.card {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = k + 1 ∧ p.1 ≤ p.2} =
      (k + 1) * Nat.card {G : Face P // G.rank = k + 1} := by
  have h := natCard_flag_pair_eq_finsum hP 0 k
  rw [zero_add] at h
  rw [h, ← finsum_const_natCard hP]
  refine finsum_congr fun G ↦ ?_
  exact (natCard_rank_eq_one (G.val.isFaceOf.polytopeSet hP)).trans
    ((ncard_extremePoints_face_of_rank_le hP h5 hs G.val (G.property.trans_le hk)).trans
      G.property)

/-- `f_{34} = 5 f_4 = 2 f_3` for a simplicial five-polytope. -/
private theorem five_mul_natCard_rank_five (hP : PolytopeSet P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) (hs : IsSimplicial P) :
    5 * Nat.card {G : Face P // G.rank = 5} = 2 * Nat.card {R : Face P // R.rank = 4} := by
  have h1 := natCard_flag_pair_eq_finsum hP 3 4
  have h2 : Nat.card {p : Face P × Face P // p.1.rank = 3 + 1 ∧ p.2.rank = 3 + 2 ∧ p.1 ≤ p.2} =
      2 * Nat.card {R : Face P // R.rank = 3 + 1} := natCard_flag_ridge_facet hP (k := 3) (by omega)
  calc 5 * Nat.card {G : Face P // G.rank = 5}
      = ∑ᶠ _G : {G : Face P // G.rank = 5}, 5 := (finsum_const_natCard hP 5 5).symm
    _ = ∑ᶠ G : {G : Face P // G.rank = 4 + 1},
        Nat.card {H : Face (G : Set E) // H.rank = 3 + 1} :=
      finsum_congr fun G ↦ (natCard_rank_four_facet hP h5 hs G.property).symm
    _ = _ := h1.symm.trans h2

/-- The face numbers `f₂, f₃, f₄` of a simplicial five-polytope are determined by `f₀` and `f₁`:
`f₂ = 4 f₁ - 10 f₀ + 20`, `f₃ = 5 f₁ - 15 f₀ + 30`, `f₄ = 2 f₁ - 6 f₀ + 12`
(`f_i` counts the faces of rank `i + 1`). -/
private theorem natCard_rank_eq_of_isSimplicial_five (hP : PolytopeSet P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) (hs : IsSimplicial P) :
    (Nat.card {K : Face P // K.rank = 3} : ℤ) =
        4 * Nat.card {K : Face P // K.rank = 2} - 10 * (extremePoints ℝ P).ncard + 20 ∧
      (Nat.card {K : Face P // K.rank = 4} : ℤ) =
        5 * Nat.card {K : Face P // K.rank = 2} - 15 * (extremePoints ℝ P).ncard + 30 ∧
      (Nat.card {K : Face P // K.rank = 5} : ℤ) =
        2 * Nat.card {K : Face P // K.rank = 2} - 6 * (extremePoints ℝ P).ncard + 12 := by
  have hE := hP.euler_five h5
  have hf0 : (Nat.card {K : Face P // K.rank = 1} : ℤ) = (extremePoints ℝ P).ncard := by
    exact_mod_cast natCard_rank_eq_one hP
  have hL := natCard_flag_zero_three_eq hP h5
  have a3 : Nat.card {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 3 ∧ p.1 ≤ p.2} =
      3 * Nat.card {G : Face P // G.rank = 3} := natCard_flag_one_eq hP h5 hs (k := 2) (by norm_num)
  have a4 : Nat.card {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} =
      4 * Nat.card {G : Face P // G.rank = 4} := natCard_flag_one_eq hP h5 hs (k := 3) (by norm_num)
  have a5 : Nat.card {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} =
      5 * Nat.card {G : Face P // G.rank = 5} := natCard_flag_one_eq hP h5 hs (k := 4) (by norm_num)
  have b : (5 : ℤ) * Nat.card {G : Face P // G.rank = 5} =
      2 * Nat.card {R : Face P // R.rank = 4} := by
    exact_mod_cast five_mul_natCard_rank_five hP h5 hs
  rw [a3, a4, a5] at hL
  push_cast at hL
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Dehn–Sommerville for simplicial five-polytopes**: for a simplicial five-polytope `P`,
`s(P) = 12 f₁ - 30 f₀ + 63` in `ℤ`, where `f₀` is the number of vertices and `f₁` the number of
faces of rank `2`. -/
theorem faceCount_eq_of_isSimplicial_five (hP : PolytopeSet P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) (hs : IsSimplicial P) :
    (faceCount P : ℤ) = 12 * Nat.card {K : Face P // K.rank = 2} -
      30 * (extremePoints ℝ P).ncard + 63 := by
  obtain ⟨h3, -, h5'⟩ := natCard_rank_eq_of_isSimplicial_five hP h5 hs
  have hf0 : (Nat.card {K : Face P // K.rank = 1} : ℤ) = (extremePoints ℝ P).ncard := by
    exact_mod_cast natCard_rank_eq_one hP
  rw [hP.faceCount_eq_of_finrank_eq_five h5]
  linarith

/-- **Toric `g₂` of a simplicial five-polytope**:
`g₂^tor(P) = f₁ - 5 f₀ + 15` in `ℤ`. Every `2`-face is a triangle, so the term `Δ₂` vanishes. -/
theorem toricG2_eq_of_isSimplicial_five (hP : PolytopeSet P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) (hs : IsSimplicial P) :
    toricG2 P = Nat.card {K : Face P // K.rank = 2} - 5 * (extremePoints ℝ P).ncard + 15 := by
  have hΔ : ∑ᶠ C : {C : Face P // C.rank = 3},
      (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun C ↦ by
      have := C.property
      rw [ncard_extremePoints_face_of_rank_le hP h5 hs C.val (by omega), this]
      norm_num
  rw [toricG2, hΔ, h5]
  have : (5 + 1).choose 2 = 15 := by decide
  rw [this]
  push_cast
  ring

end FivePolytope

/-! ### The polar of a simple polytope is simplicial -/

section Polar

variable [FiniteDimensional ℝ E] {X : Set E}

omit [FiniteDimensional ℝ E] in
/-- A vertex `v` of a polytope `X` of dimension `n + 1`, lying in exactly `n + 1` edges, lies in
exactly `n + 1` facets: its vertex figure has `n + 1` vertices in dimension `n`, hence is a simplex.
-/
theorem natCard_facets_mem_eq (hX : PolytopeSet X) {n : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = n + 1) {v : E} (hv : v ∈ extremePoints ℝ X)
    (hdeg : Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} = n + 1) :
    Nat.card {K : Face X // K.rank = n + 1 ∧ v ∈ (K : Set E)} = n + 1 := by
  obtain ⟨Y, hY, hYd, hYc⟩ := hX.exists_vertexFigure_card hv hd
  have hnY : (extremePoints ℝ Y).ncard = finrank ℝ (vectorSpan ℝ Y) + 1 := by
    rw [← natCard_rank_eq_one hY, hYd]
    exact (hYc 1).symm.trans hdeg
  rw [hYc n, natCard_rank_eq_choose hY hnY, hYd]
  exact Nat.choose_succ_self_right n

/-- **The polar of a simple polytope is simplicial**: if `X` has core point `0` and `2 f₁ = d f₀`,
that is, every vertex lies in exactly `d` edges, then the polar `X°` is simplicial. The facets of
`X°` are the polar faces of the vertices `v` of `X`, and their vertices are the facets of `X`
through `v`. -/
theorem isSimplicial_polar_of_two_mul_eq (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    (hx : 2 * Nat.card {K : Face X // K.rank = 2} = finrank ℝ E * (extremePoints ℝ X).ncard) :
    IsSimplicial (polar X) := by
  have hspan : finrank ℝ (vectorSpan ℝ X) = finrank ℝ E := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top]
  have hdeg := (two_mul_natCard_eq_iff hX).1 (hspan ▸ hx)
  intro F hF
  rw [vectorSpan_eq_top_of_core (PolytopeSet.core_polar hX), finrank_top,
    Subspace.dual_finrank_eq] at hF
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hd | hd
  · have hF0 : (F : Set (Module.Dual ℝ E)) = ∅ := (Face.rank_eq_zero_iff F).1 (hF.trans hd)
    rw [hF0, hF.trans hd]
    simp
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E = n + 1 := ⟨finrank ℝ E - 1, by omega⟩
  obtain ⟨G, hG⟩ : ∃ G : Face X, OrderDual.ofDual (polarFaceEquiv hX h0 G) = F :=
    ⟨(polarFaceEquiv hX h0).symm (OrderDual.toDual F), by simp⟩
  have hrk := rank_add_rank_polarFaceEquiv hX h0 G
  rw [hG, hF] at hrk
  obtain ⟨v, hv, hGv⟩ := (Face.rank_eq_one_iff hX G).1 (by omega)
  have hFG : (F : Set (Module.Dual ℝ E)) = polarFace X G := by rw [← hG]; rfl
  have hcount : Nat.card {K : Face X // K.rank = n + 1 ∧ v ∈ (K : Set E)} =
      Nat.card {K : Face X // G ≤ K ∧ K.rank = finrank ℝ E} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ ?_)
    rw [hn, and_comm]
    refine and_congr_left fun _ ↦ ?_
    change v ∈ (K : Set E) ↔ (G : Set E) ⊆ K
    rw [hGv, singleton_subset_iff]
  rw [hFG, ncard_extremePoints_polarFace hX h0 G, ← hcount, hF, hn]
  exact natCard_facets_mem_eq hX (hspan.trans hn) hv
    ((hdeg v hv).trans (hspan.trans hn))

end Polar

end PolytopeSet

end KalaiD5
