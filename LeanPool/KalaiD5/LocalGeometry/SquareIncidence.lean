/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder
public import LeanPool.KalaiD5.Counting.DifferenceMoment
public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.Geometry.Pyramid

/-!
# Square incidence: three facts on a `3`-polytope and the one-non-QQ-square moment bound

* `natCard_rank_three_eq_of_twoFace_le_four` (b1): if every `2`-face of a `3`-polytope has at most
  four vertices, then `f₂ = 2 r - 4 - j` and `f₁ = 3 r - 6 - j`.
* `exists_isPyramid_of_pentagon`, `natCard_rank_three_eq_six_of_pentagon` (b2): a six-vertex
  `3`-polytope with a pentagon is a pyramid over it, with `f₂ = 6` and no square.
* `squareCount_le_three_of_ncard_eq_six` (b3).
* `natCard_rank_three_sub_ncard_eq_of_twoFace_le_four`,
  `squareCount_le_one_of_natCard_not_isQQSquare_eq_one`, `one_le_squareCount_of_le`: the facet
  facts promoted from `LocalGeometry/CostThree.lean`.
* `natCard_bipyramids_add_one_le_finsum_of_squareCount_sub_eq_one` (c): `η + 1 ≤ Δ`, and
  `finsum_eq_natCard_bipyramids_add_one_iff` (c), its equality case.

All counts are of geometric faces; a subtraction occurs only in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-! ### (b) Three facts on a `3`-polytope -/

/-- **(b1)**: if every `2`-face of a `3`-polytope `Y` has at most four vertices, then
`f₂(Y) = 2 f₀(Y) - 4 - j(Y)` and `f₁(Y) = 3 f₀(Y) - 6 - j(Y)`, where `j` is the number of
squares. -/
theorem natCard_rank_three_eq_of_twoFace_le_four {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3)
    (hcap : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4) :
    (Nat.card {C : Face Y // C.rank = 3} : ℤ) =
        2 * (extremePoints ℝ Y).ncard - 4 - squareCount Y ∧
      (Nat.card {C : Face Y // C.rank = 2} : ℤ) =
        3 * (extremePoints ℝ Y).ncard - 6 - squareCount Y := by
  have h1 := hY.twoFaceExcess_eq_of_finrank_eq_three h3
  have h2 := hY.twoFaceExcess_eq_squareCount_add_polygonExcess
  have h0 := PolytopeSet.polygonExcess_eq_zero hcap
  have he := hY.euler_three h3
  have hv : (Nat.card {C : Face Y // C.rank = 1} : ℤ) = (extremePoints ℝ Y).ncard := by
    exact_mod_cast hY.natCard_rank_eq_one
  constructor <;> linarith

/-- **(b3)**: a `3`-polytope with six vertices and no `2`-face with five or more
vertices has at most three squares. -/
theorem squareCount_le_three_of_ncard_eq_six {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h6 : (extremePoints ℝ Y).ncard = 6)
    (hcap : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4) :
    squareCount Y ≤ 3 := by
  have h1 := hY.twoFaceExcess_eq_of_finrank_eq_three h3
  have h2 := hY.twoFaceExcess_eq_squareCount_add_polygonExcess
  have h0 := PolytopeSet.polygonExcess_eq_zero hcap
  have hn := hY.ridgeMoment_nonneg_of_finrank_eq_three h3
  rw [h6] at h1 hn
  push_cast at h1 hn
  linarith

/-- **(b2), pyramid part**: a `3`-polytope `Y` with six vertices and a pentagonal
`2`-face `B` is the pyramid over `B` with an apex `x`, and every other `2`-face is a triangle
through `x`. -/
theorem exists_isPyramid_of_pentagon {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h6 : (extremePoints ℝ Y).ncard = 6)
    {B : Face Y} (hB : B.rank = 3) (h5 : (extremePoints ℝ (B : Set E)).ncard = 5) :
    ∃ x ∈ extremePoints ℝ Y, IsPyramid Y (B : Set E) x ∧
      ∀ C : Face Y, C.rank = 3 → C ≠ B →
        (extremePoints ℝ (C : Set E)).ncard = 3 ∧ x ∈ (C : Set E) := by
  have hfin := hY.extremePoints_finite
  have hVB : extremePoints ℝ (B : Set E) = (B : Set E) ∩ extremePoints ℝ Y :=
    B.isFaceOf.extremePoints_eq
  have hBr : B.rank = finrank ℝ (vectorSpan ℝ Y) := by rw [hB, h3]
  obtain ⟨x, hxV, hxB, R, hR⟩ :=
    hY.exists_isPyramid_of_ncard_add_one hBr (by rw [h5, h6])
  rw [← hR.eq_of_rank_eq_of_notMem B hBr hxB] at hR
  have hx : extremePoints ℝ Y \ (B : Set E) = {x} := by
    have hdiff : (extremePoints ℝ Y \ (B : Set E)).ncard = 1 := by
      have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ Y) (B : Set E) hfin
      rw [inter_comm, ← hVB] at this
      omega
    obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 hdiff
    have hxy : x ∈ extremePoints ℝ Y \ (B : Set E) := ⟨hxV, hxB⟩
    rw [hy, mem_singleton_iff] at hxy
    rw [hy, hxy]
  refine ⟨x, hxV, hR, fun C hC hCB ↦ ?_⟩
  have hYne : Y.Nonempty := ⟨x, hxV.1⟩
  have hCY : (C : Set E) ≠ Y := by
    intro h
    have := (Face.coe_eq_iff_rank_eq hY hYne C).1 h
    omega
  have hle := hY.ncard_extremePoints_le_three_of_diff_eq_singleton h3 hB hx C hCY hCB
  have hge := hY.three_le_ncard_extremePoints_twoFace C hC
  refine ⟨le_antisymm hle hge, ?_⟩
  by_contra hxC
  have hVC : extremePoints ℝ (C : Set E) ⊆ (B : Set E) := by
    intro y hy
    by_contra hyB
    have hy2 : y ∈ (C : Set E) ∩ extremePoints ℝ Y := C.isFaceOf.extremePoints_eq ▸ hy
    have : y ∈ extremePoints ℝ Y \ (B : Set E) := ⟨hy2.2, hyB⟩
    rw [hx, mem_singleton_iff] at this
    exact hxC (this ▸ hy2.1)
  have hCsub : (C : Set E) ⊆ B := by
    have hconv : convexHull ℝ (extremePoints ℝ (C : Set E)) = (C : Set E) :=
      (C.isFaceOf.polytopeSet hY).convexHull_extremePoints
    rw [← hconv]
    exact convexHull_min hVC B.isFaceOf.convex
  have := (Face.rank_strictMono hY) (lt_of_le_of_ne (show C ≤ B from hCsub) hCB)
  omega

/-- **(b2), counts**: a `3`-polytope `Y` with six vertices and a pentagonal `2`-face
has six `2`-faces and no square. -/
theorem natCard_rank_three_eq_six_of_pentagon {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h6 : (extremePoints ℝ Y).ncard = 6)
    {B : Face Y} (hB : B.rank = 3) (h5 : (extremePoints ℝ (B : Set E)).ncard = 5) :
    Nat.card {C : Face Y // C.rank = 3} = 6 ∧ squareCount Y = 0 := by
  obtain ⟨x, -, -, hC⟩ := hY.exists_isPyramid_of_pentagon h3 h6 hB h5
  have hsq : squareCount Y = 0 := by
    have : Nat.card {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} = 0 := by
      rw [Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨C, hC3, hC4⟩ ↦ ?_⟩
      by_cases hCB : C = B
      · rw [hCB] at hC4
        omega
      · have := (hC C hC3 hCB).1
        omega
    rw [squareCount, this]
    rfl
  have hΔ : twoFaceExcess Y = 2 := by
    rw [twoFaceExcess, finsum_eq_single _ ⟨B, hB⟩]
    · simp [h5]
    · intro C hCB
      have := (hC C.val C.property fun h ↦ hCB (Subtype.ext h)).1
      simp [this]
  have h1 := hY.twoFaceExcess_eq_of_finrank_eq_three h3
  rw [hΔ, h6] at h1
  refine ⟨?_, hsq⟩
  push_cast at h1
  omega

/-! ### Facet facts for a polytope with one non-QQ square -/

/-- Part (c): if every `2`-face of `Y` has at most four vertices, a facet `K`
of `Y` has `θ(K) = f₂(K) - f₀(K) = f₀(K) - 4 - j(K)`. -/
theorem natCard_rank_three_sub_ncard_eq_of_twoFace_le_four {Y : Set E} (hY : PolytopeSet Y)
    (hcap : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4)
    {K : Face Y} (hK : K.rank = 4) :
    (Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) - (extremePoints ℝ (K : Set E)).ncard =
      (extremePoints ℝ (K : Set E)).ncard - 4 - squareCount (K : Set E) := by
  have hKP : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hY
  have h1 := hKP.twoFaceExcess_eq_of_finrank_eq_three
    (K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK)
  have h2 := hKP.twoFaceExcess_eq_squareCount_add_polygonExcess
  rw [polygonExcess_eq_zero fun C hC ↦ hcap (K.ofFace C) hC] at h2
  linarith

/-- If exactly one square of `Y` is not QQ, a facet `K` of `Y` that is not a square pyramid
(five vertices and five `2`-faces) has at most one square: its squares are squares of `Y`, and a
QQ square lies only in square pyramids. -/
theorem squareCount_le_one_of_natCard_not_isQQSquare_eq_one {Y : Set E} (hY : PolytopeSet Y)
    (h1 : Nat.card {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ C.IsQQSquare} = 1) {K : Face Y} (hK : K.rank = 4)
    (hKs : ¬ ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
      Nat.card {G : Face (K : Set E) // G.rank = 3} = 5)) :
    squareCount (K : Set E) ≤ 1 := by
  have := hY.finite_face
  let f : {D : Face (K : Set E) // D.rank = 3 ∧ (extremePoints ℝ (D : Set E)).ncard = 4} →
      {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ ¬ C.IsQQSquare} :=
    fun D ↦ ⟨K.ofFace D.val, D.property.1, D.property.2,
      fun hq ↦ hKs (hq.2.2 K hK D.val.isFaceOf.isExtreme.subset)⟩
  have hf : Function.Injective f := fun D D' h ↦
    Subtype.ext (SetLike.coe_injective (congrArg (fun C ↦ ((Subtype.val C : Face Y) : Set E)) h))
  have := Nat.card_le_card_of_injective f hf
  rw [squareCount]
  omega

/-- A facet `K` of `Y` containing a square `B` of `Y` has a square. -/
theorem one_le_squareCount_of_le {Y : Set E} (hY : PolytopeSet Y) {B K : Face Y}
    (hB : B.rank = 3) (hB4 : (extremePoints ℝ (B : Set E)).ncard = 4) (hBK : B ≤ K) :
    1 ≤ squareCount (K : Set E) := by
  have := (K.isFaceOf.polytopeSet hY).finite_face
  have : Nonempty {D : Face (K : Set E) // D.rank = 3 ∧
      (extremePoints ℝ (D : Set E)).ncard = 4} :=
    ⟨⟨⟨B, B.isFaceOf.of_subset K.isFaceOf hBK⟩, hB, hB4⟩⟩
  have := Nat.card_pos (α := {D : Face (K : Set E) // D.rank = 3 ∧
    (extremePoints ℝ (D : Set E)).ncard = 4})
  rw [squareCount]
  omega

/-! ### (c) One non-QQ square -/

/-- The three kinds of facet of a polytope `Y` whose `2`-faces have at most four vertices and
which has exactly one square that is not QQ: a square pyramid, a facet with no
square (`f₂ = 2 f₀ - 4`, kind (ii.a)), or a `B`-facet with one square and at least six vertices
(`f₂ = 2 f₀ - 5`, kind (ii.b)). -/
private theorem facet_kinds {Y : Set E} (hY : PolytopeSet Y)
    (hcap : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4)
    (h1 : Nat.card {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ C.IsQQSquare} = 1) {K : Face Y} (hK : K.rank = 4) :
    ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {G : Face (K : Set E) // G.rank = 3} = 5) ∨
      (squareCount (K : Set E) = 0 ∧ 4 ≤ (extremePoints ℝ (K : Set E)).ncard ∧
        (Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) =
          2 * (extremePoints ℝ (K : Set E)).ncard - 4) ∨
      (squareCount (K : Set E) = 1 ∧ 6 ≤ (extremePoints ℝ (K : Set E)).ncard ∧
        (Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) =
          2 * (extremePoints ℝ (K : Set E)).ncard - 5) := by
  have hθ := natCard_rank_three_sub_ncard_eq_of_twoFace_le_four hY hcap hK
  have hm : 0 ≤ 2 * ((Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) - 4) -
      (((extremePoints ℝ (K : Set E)).ncard : ℤ) - 4) :=
    (K.isFaceOf.polytopeSet hY).ridgeMoment_nonneg_of_finrank_eq_three
      (K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK)
  have hj0 : 0 ≤ squareCount (K : Set E) := Int.natCast_nonneg _
  by_cases hs : (extremePoints ℝ (K : Set E)).ncard = 5 ∧
      Nat.card {G : Face (K : Set E) // G.rank = 3} = 5
  · exact Or.inl hs
  · have := squareCount_le_one_of_natCard_not_isQQSquare_eq_one hY h1 hK hs
    obtain h | h : squareCount (K : Set E) = 0 ∨ squareCount (K : Set E) = 1 := by omega
    · exact Or.inr (Or.inl ⟨h, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h, by omega, by omega⟩)

/-- `Δ = η + ∑_K w(K)`, where `w(K) = θ(K) - [K is a triangular bipyramid]`. -/
private theorem finsum_eq_natCard_bipyramids_add_sum {X : Set E}
    [Fintype {K : Face X // K.rank = 4}] :
    ∑ᶠ K : {K : Face X // K.rank = 4},
        ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) =
      (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) +
      ∑ K : {K : Face X // K.rank = 4},
        (((Nat.card {C : Face (K.val : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K.val : Set E)).ncard) -
          if (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
            Nat.card {C : Face (K.val : Set E) // C.rank = 3} = 6 then 1 else 0) := by
  have h : (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
      Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) =
      ∑ K : {K : Face X // K.rank = 4},
        if (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K.val : Set E) // C.rank = 3} = 6 then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun K : Face X ↦ K.rank = 4) fun K : Face X ↦ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6).symm, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [finsum_eq_sum_of_fintype, h]
  simp only [Finset.sum_sub_distrib]
  ring

/-- The weight `w(K) = θ(K) - [K is a triangular bipyramid]` is nonnegative at every facet. -/
private theorem weight_nonneg {Y : Set E} (hY : PolytopeSet Y)
    (hcap : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4)
    (h1 : Nat.card {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ C.IsQQSquare} = 1) {K : Face Y} (hK : K.rank = 4) :
    0 ≤ ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
        (extremePoints ℝ (K : Set E)).ncard) -
      if (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 then 1 else 0 := by
  rcases facet_kinds hY hcap h1 hK with h | h | h <;> split_ifs <;> omega

/-- A facet with a square that is not a square pyramid has weight at least `1`, and weight `1`
only with six vertices and seven `2`-faces; it has exactly one square. -/
private theorem one_le_weight {Y : Set E} (hY : PolytopeSet Y)
    (hcap : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4)
    (h1 : Nat.card {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ C.IsQQSquare} = 1) {K : Face Y} (hK : K.rank = 4) (hj : 1 ≤ squareCount (K : Set E))
    (hKs : ¬ ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
      Nat.card {G : Face (K : Set E) // G.rank = 3} = 5)) :
    squareCount (K : Set E) = 1 ∧
      1 ≤ ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
        (extremePoints ℝ (K : Set E)).ncard) -
      (if (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 then 1 else 0) ∧
      (((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
        (extremePoints ℝ (K : Set E)).ncard) -
      (if (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 then 1 else 0) = 1 →
        (extremePoints ℝ (K : Set E)).ncard = 6 ∧
          Nat.card {C : Face (K : Set E) // C.rank = 3} = 7) := by
  rcases facet_kinds hY hcap h1 hK with h | h | h
  · exact absurd h hKs
  · omega
  · refine ⟨h.1, ?_, ?_⟩ <;> split_ifs <;> omega

/-- A facet with weight `0` is a tetrahedron, a square pyramid or a triangular bipyramid. -/
private theorem kind_of_weight_eq_zero {Y : Set E} (hY : PolytopeSet Y)
    (hcap : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4)
    (h1 : Nat.card {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ C.IsQQSquare} = 1) {K : Face Y} (hK : K.rank = 4)
    (h : ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
        (extremePoints ℝ (K : Set E)).ncard) -
      (if (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 then 1 else 0) = 0) :
    (extremePoints ℝ (K : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 5) ∨
      ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6) := by
  rcases facet_kinds hY hcap h1 hK with h' | h' | h' <;> split_ifs at h <;> omega

/-- A tetrahedron, a square pyramid or a triangular bipyramid has weight `0`: a simplex has
`C(4, 3) = 4` facets. -/
private theorem weight_eq_zero_of_kind {Y : Set E} (hY : PolytopeSet Y) {K : Face Y}
    (hK : K.rank = 4)
    (h : (extremePoints ℝ (K : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 5) ∨
      ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6)) :
    ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
        (extremePoints ℝ (K : Set E)).ncard) -
      (if (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 then 1 else 0) = 0 := by
  have hKP : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hY
  have hd := K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK
  rcases h with h | h | h
  · have h4 := hKP.natCard_rank_eq_choose (k := 3) (by rw [hd, h])
    rw [hd] at h4
    have h4' : Nat.card {C : Face (K : Set E) // C.rank = 3} = 4 := by
      simpa using h4
    rw [h, h4']
    norm_num
  · rw [h.1, h.2]
    norm_num
  · rw [h.1, h.2]
    norm_num

/-- A polytope `Y` with exactly one non-QQ square has a facet containing a square that is not a
square pyramid: one of the two facets through the non-QQ square. -/
private theorem exists_facet_square_not_pyramid {Y : Set E} (hY : PolytopeSet Y)
    (h1 : Nat.card {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ C.IsQQSquare} = 1) :
    ∃ J : Face Y, J.rank = 4 ∧ 1 ≤ squareCount (J : Set E) ∧
      ¬ ((extremePoints ℝ (J : Set E)).ncard = 5 ∧
        Nat.card {G : Face (J : Set E) // G.rank = 3} = 5) := by
  obtain ⟨⟨B, hB3, hB4, hBq⟩⟩ := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card
    {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ ¬ C.IsQQSquare})).1
  obtain ⟨J, hJ, hBJ, hJs⟩ : ∃ J : Face Y, J.rank = 4 ∧ B ≤ J ∧
      ¬ ((extremePoints ℝ (J : Set E)).ncard = 5 ∧
        Nat.card {G : Face (J : Set E) // G.rank = 3} = 5) := by
    by_contra h
    refine hBq ⟨hB3, hB4, fun G hG hBG ↦ ?_⟩
    by_contra h'
    exact h ⟨G, hG, hBG, h'⟩
  exact ⟨J, hJ, one_le_squareCount_of_le hY hB3 hB4 hBJ, hJs⟩

/-- `t = 1` turns into the hypothesis `h1` of the facet lemmas. -/
private theorem natCard_not_isQQSquare_eq_one {X : Set E} (hX : PolytopeSet X)
    (ht : squareCount X - qqSquareCount X = 1) :
    Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ C.IsQQSquare} = 1 := by
  have := hX.squareCount_sub_qqSquareCount
  rw [ht] at this
  exact_mod_cast this.symm

/-- **(c), inequality**: let `X` be a `4`-polytope whose `2`-faces have at most four
vertices and which has exactly one square that is not QQ (`t = 1`). Then `η + 1 ≤ Δ`, where `η` is
the number of triangular bipyramid facets (five vertices and six `2`-faces) and
`Δ = ∑_K θ(K)`, `θ(K) = f₂(K) - f₀(K)`, over the facets `K`. -/
theorem natCard_bipyramids_add_one_le_finsum_of_squareCount_sub_eq_one {X : Set E}
    (hX : PolytopeSet X) (_h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hcap : ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4)
    (ht : squareCount X - qqSquareCount X = 1) :
    (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) + 1 ≤
      ∑ᶠ K : {K : Face X // K.rank = 4},
        ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 4}
  have h1 := natCard_not_isQQSquare_eq_one hX ht
  obtain ⟨J, hJ, hJ1, hJs⟩ := exists_facet_square_not_pyramid hX h1
  rw [finsum_eq_natCard_bipyramids_add_sum]
  have hle := Finset.single_le_sum (f := fun K : {K : Face X // K.rank = 4} ↦
      (((Nat.card {C : Face (K.val : Set E) // C.rank = 3} : ℤ) -
        (extremePoints ℝ (K.val : Set E)).ncard) -
        if (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K.val : Set E) // C.rank = 3} = 6 then 1 else 0))
    (fun K _ ↦ weight_nonneg hX hcap h1 K.property) (Finset.mem_univ ⟨J, hJ⟩)
  have := (one_le_weight hX hcap h1 hJ hJ1 hJs).2.1
  simp only at hle
  linarith

/-- **(c), equality case**: under the hypotheses of the inequality, `Δ = η + 1` if and
only if exactly one facet `J` has the face vector `(6, 11, 7)` (type J) and every other facet is a
tetrahedron (four vertices), a square pyramid (five vertices, five `2`-faces) or a triangular
bipyramid (five vertices, six `2`-faces). -/
theorem finsum_eq_natCard_bipyramids_add_one_iff {X : Set E}
    (hX : PolytopeSet X) (_h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hcap : ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4)
    (ht : squareCount X - qqSquareCount X = 1) :
    ∑ᶠ K : {K : Face X // K.rank = 4},
        ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) =
      (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) + 1 ↔
      ∃ J : Face X, J.rank = 4 ∧ (extremePoints ℝ (J : Set E)).ncard = 6 ∧
        Nat.card {C : Face (J : Set E) // C.rank = 2} = 11 ∧
        Nat.card {C : Face (J : Set E) // C.rank = 3} = 7 ∧
        ∀ K : Face X, K.rank = 4 → K ≠ J →
          (extremePoints ℝ (K : Set E)).ncard = 4 ∨
          ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
            Nat.card {C : Face (K : Set E) // C.rank = 3} = 5) ∨
          ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
            Nat.card {C : Face (K : Set E) // C.rank = 3} = 6) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 4}
  have h1 := natCard_not_isQQSquare_eq_one hX ht
  rw [finsum_eq_natCard_bipyramids_add_sum]
  constructor
  · intro h
    obtain ⟨J, hJ, hJ1, hJs⟩ := exists_facet_square_not_pyramid hX h1
    obtain ⟨hJj, hJw, hJw1⟩ := one_le_weight hX hcap h1 hJ hJ1 hJs
    have hsum := Finset.add_sum_erase Finset.univ (fun K : {K : Face X // K.rank = 4} ↦
      (((Nat.card {C : Face (K.val : Set E) // C.rank = 3} : ℤ) -
        (extremePoints ℝ (K.val : Set E)).ncard) -
        if (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K.val : Set E) // C.rank = 3} = 6 then 1 else 0))
      (Finset.mem_univ ⟨J, hJ⟩)
    simp only at hsum
    have hrest := Finset.sum_nonneg fun (K : {K : Face X // K.rank = 4})
      (_ : K ∈ Finset.univ.erase ⟨J, hJ⟩) ↦ weight_nonneg hX hcap h1 K.property
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun (K : {K : Face X // K.rank = 4})
      (_ : K ∈ Finset.univ.erase ⟨J, hJ⟩) ↦ weight_nonneg hX hcap h1 K.property).1
      (by linarith)
    obtain ⟨h6, h7⟩ := hJw1 (by linarith)
    have hJP : PolytopeSet (J : Set E) := J.isFaceOf.polytopeSet hX
    have h11 := (hJP.natCard_rank_three_eq_of_twoFace_le_four
      (J.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hJ)
      (fun C hC ↦ hcap (J.ofFace C) hC)).2
    refine ⟨J, hJ, h6, ?_, h7, fun K hK hKJ ↦ ?_⟩
    · rw [h6, hJj] at h11
      omega
    · exact kind_of_weight_eq_zero hX hcap h1 hK
        (hzero ⟨K, hK⟩ (Finset.mem_erase.2 ⟨fun h ↦ hKJ (congrArg Subtype.val h),
          Finset.mem_univ _⟩))
  · rintro ⟨J, hJ, h6, -, h7, hall⟩
    have hsum := Finset.add_sum_erase Finset.univ (fun K : {K : Face X // K.rank = 4} ↦
      (((Nat.card {C : Face (K.val : Set E) // C.rank = 3} : ℤ) -
        (extremePoints ℝ (K.val : Set E)).ncard) -
        if (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K.val : Set E) // C.rank = 3} = 6 then 1 else 0))
      (Finset.mem_univ ⟨J, hJ⟩)
    simp only at hsum
    rw [Finset.sum_eq_zero fun (K : {K : Face X // K.rank = 4})
      (hK : K ∈ Finset.univ.erase ⟨J, hJ⟩) ↦ weight_eq_zero_of_kind hX K.property
        (hall K.val K.property fun h ↦ (Finset.mem_erase.1 hK).1 (Subtype.ext h)), add_zero] at hsum
    rw [← hsum, h6, h7]
    norm_num

end PolytopeSet

end KalaiD5
