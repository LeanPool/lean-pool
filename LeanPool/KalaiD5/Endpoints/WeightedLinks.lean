/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FaceDoubleCount
public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Endpoints.TriangleSupport
public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder
public import LeanPool.KalaiD5.LocalGeometry.SquareWeightNeg

/-!
# Weighted links: the square double counts and `Σ_{X/±} ω ≤ 2V(X)` (Steps 1-4)

Part 1 (Step 1, no dimension hypothesis) and part 2 (Steps 2-4, for a five-dimensional polytope
centred at `0`) are in this file.

Write `Sq X` for the faces of rank `3` with four extreme points,
`{C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}` (spelled out below). For a
polytope `X` and `n : ℕ`, summing over the faces `F` of rank `n` of `X`:

* `PolytopeSet.finsum_squareCount_faces`: `∑ s(F) = ∑_{C ∈ Sq X} #{F : C ≤ F, rank F = n}`;
* `PolytopeSet.finsum_qqSquareCount_faces`: `∑ b_QQ(F) = ∑_{C ∈ Sq X} #{F : rank F = n, C is a QQ
  square of F}`.

Both are the double count `PolytopeSet.finsum_finsum_faces_le_eq` with `p` the square predicate,
after identifying the faces of `F` with the faces of `X` below `F` (`Face.faceEquivLE`).

Part 2 (namespace `KalaiD5.CentralAt`; `X` a full-dimensional polytope centred at `0` in a space of
dimension `5`). Write `φ(C) = #{H : C ≤ H, rank H = 5}` and `QQ(C) = #{H : rank H = 5, C a QQ square
of H}`; both are written out in the statements.

* `CentralAt.natCard_facets_sub_le_of_square` (Step 2, one square): if `f₀(X) = 16` and `C` is a
  square of `X`, then `φ(C) - 3 QQ(C) ≤ 4 (φ(C) - 3)`. Indeed `φ(C) ≥ 3`
  (`PolytopeSet.three_le_natCard_facets_ge_twoFace`), and if `φ(C) = 3` then `QQ(C) ≥ 1`
  (`CentralAt.exists_isQQSquare_of_natCard_facets_eq_three`);
* `CentralAt.finsum_squares_le_polygonDefect` (Step 3, no sixteen-vertex hypothesis): the squares
  contribute `φ(C) - 3` to `polygonDefect X`, and every other summand of the `finsum` over the faces
  of rank `3` is nonnegative;
* `CentralAt.finsum_pairLift_squareWeight_le` (Step 4): `Σ_{X/±} ω ≤ 2 V(X)`, from Steps 1-3 and the
  factor of two `CentralAt.finsum_eq_two_mul_finsum_pairLift` with `squareWeight_neg`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- A sum of `1` over a finite type is its cardinality, in `ℤ`. -/
private theorem finsum_one_eq_natCard (α : Type*) [Finite α] :
    ∑ᶠ _ : α, (1 : ℤ) = Nat.card α := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  simp

/-- A sum of the indicator of `P` over a finite type is the cardinality of `{a // P a}`, in `ℤ`. -/
private theorem finsum_ite_eq_natCard {α : Type*} [Finite α] (P : α → Prop) [DecidablePred P] :
    ∑ᶠ a : α, (if P a then (1 : ℤ) else 0) = Nat.card {a // P a} := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- The faces of a face `F` with a property `P`, as the faces of `X` below `F` satisfying the
corresponding property `p`. -/
private def subtypeFaceEquivLE (F : Face X) (P : Face (F : Set E) → Prop) (p : Face X → Prop)
    (hP : ∀ K : Face (F : Set E), P K ↔ p (F.ofFace K)) :
    {K : Face (F : Set E) // P K} ≃ {C : Face X // p C ∧ C ≤ F} where
  toFun K := ⟨F.ofFace K.val, (hP K.val).1 K.property, K.val.isFaceOf.isExtreme.subset⟩
  invFun C := ⟨F.faceEquivLE.symm ⟨C.val, C.property.2⟩, (hP _).2 C.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Square count by faces** (weighted links, Step 1): summing the number of squares of
the faces of rank `n` equals summing over the squares `C` of `X` the number of faces of rank `n`
above `C`. -/
theorem finsum_squareCount_faces (hX : PolytopeSet X) (n : ℕ) :
    ∑ᶠ F : {F : Face X // F.rank = n}, squareCount (F : Set E) =
      ∑ᶠ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
        (Nat.card {F : Face X // C.val ≤ F ∧ F.rank = n} : ℤ) := by
  have h1 := hX.finsum_finsum_faces_le_eq
    (fun C ↦ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4) (fun F ↦ F.rank = n)
    (fun _ _ ↦ (1 : ℤ))
  have := hX.finite_face
  calc _ = ∑ᶠ F : {F : Face X // F.rank = n},
        ∑ᶠ C : {C : Face X // (C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4) ∧ C ≤ F.val},
          (1 : ℤ) := finsum_congr fun F ↦ by
        rw [finsum_one_eq_natCard, squareCount]
        exact congrArg _ (Nat.card_congr (subtypeFaceEquivLE F.val _ _ fun _ ↦ Iff.rfl))
    _ = _ := h1
    _ = _ := finsum_congr fun C ↦ by rw [finsum_one_eq_natCard]

/-- **QQ square count by faces** (weighted links, Step 1): summing the number of QQ squares
of the faces of rank `n` equals summing over the squares `C` of `X` the number of faces of rank
`n` of which `C` is a QQ square. -/
theorem finsum_qqSquareCount_faces (hX : PolytopeSet X) (n : ℕ) :
    ∑ᶠ F : {F : Face X // F.rank = n}, qqSquareCount (F : Set E) =
      ∑ᶠ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
        (Nat.card {F : Face X // F.rank = n ∧
          ∃ C' : Face (F : Set E), (C' : Set E) = C.val ∧ C'.IsQQSquare} : ℤ) := by
  classical
  have h1 := hX.finsum_finsum_faces_le_eq
    (fun C ↦ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4) (fun F ↦ F.rank = n)
    (fun C F ↦ if ∃ C' : Face (F : Set E), (C' : Set E) = C ∧ C'.IsQQSquare then (1 : ℤ) else 0)
  have := hX.finite_face
  calc _ = ∑ᶠ F : {F : Face X // F.rank = n},
        ∑ᶠ C : {C : Face X // (C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4) ∧ C ≤ F.val},
          (if ∃ C' : Face (F.val : Set E), (C' : Set E) = C.val ∧
              C'.IsQQSquare then (1 : ℤ) else 0) :=
        finsum_congr fun F ↦ by
          rw [finsum_ite_eq_natCard, qqSquareCount]
          refine congrArg _ (Nat.card_congr
            { toFun := fun K ↦ ⟨⟨F.val.ofFace K.val, ⟨K.property.1, K.property.2.1⟩,
                K.val.isFaceOf.isExtreme.subset⟩, K.val, rfl, K.property⟩
              invFun := fun C ↦ ⟨C.property.choose, C.property.choose_spec.2⟩
              left_inv := fun K ↦ by
                refine Subtype.ext (SetLike.coe_injective ?_)
                exact (Classical.choose_spec (⟨K.val, rfl,
                    K.property⟩ : ∃ C' : Face (F.val : Set E),
                  (C' : Set E) = (F.val.ofFace K.val : Set E) ∧ C'.IsQQSquare)).1
              right_inv := fun C ↦
                Subtype.ext (Subtype.ext (SetLike.coe_injective C.property.choose_spec.1)) })
    _ = _ := h1
    _ = _ := finsum_congr fun C ↦ by
        rw [finsum_ite_eq_natCard]
        refine congrArg _ (Nat.card_congr
          { toFun := fun F ↦ ⟨F.val.val, F.val.property.2, F.property⟩
            invFun := fun F ↦ ⟨⟨F.val, ?_, F.property.1⟩, F.property.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl })
        obtain ⟨C', hC', -⟩ := F.property.2
        intro x hx
        have hx' : x ∈ (C' : Set E) := by rw [hC']; exact hx
        exact C'.isFaceOf.isExtreme.subset hx'

end PolytopeSet

namespace CentralAt

/-- A full-dimensional polytope in a five-dimensional space has dimension `5`. -/
private theorem finrank_vectorSpan_eq_five (hfull : FullDim X) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ X) = 5 := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]

/-- The core hypothesis of a full-dimensional polytope centred at `0`, in the form `0 + t • x`. -/
private theorem core_zero_add (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) :
    ∀ x : E, ∃ t : ℝ, 0 < t ∧ (0 : E) + t • x ∈ X := by
  simpa using hc.core_zero hX hfull

variable [FiniteDimensional ℝ E]

/-- **One square** (weighted links, Step 2): on the sixteen-vertex shore, every square `C` of
`X` (a face of rank `3` with four extreme points) satisfies `φ(C) - 3 QQ(C) ≤ 4 (φ(C) - 3)`, where
`φ(C)` is the number of facets above `C` and `QQ(C)` the number of facets of which `C` is a QQ
square. -/
theorem natCard_facets_sub_le_of_square (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
    {C : Face X} (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) :
    (Nat.card {H : Face X // C ≤ H ∧ H.rank = 5} : ℤ) -
        3 * (Nat.card {H : Face X // H.rank = 5 ∧
          ∃ C' : Face (H : Set E), (C' : Set E) = C ∧ C'.IsQQSquare} : ℤ) ≤
      4 * ((Nat.card {H : Face X // C ≤ H ∧ H.rank = 5} : ℤ) - 3) := by
  have h3 := hX.three_le_natCard_facets_ge_twoFace h5 (core_zero_add hX hfull hc) C hC
  have := hX.finite_face
  rcases h3.eq_or_lt with h | h
  · obtain ⟨H, hH, hex⟩ := hc.exists_isQQSquare_of_natCard_facets_eq_three hX hfull h5 hC h.symm
      h16 hC4
    have hpos : 0 < Nat.card {H : Face X // H.rank = 5 ∧
        ∃ C' : Face (H : Set E), (C' : Set E) = C ∧ C'.IsQQSquare} :=
      Nat.card_pos_iff.2 ⟨⟨⟨H, hH, hex⟩⟩, inferInstance⟩
    omega
  · omega

/-- **The squares in the polygon defect** (weighted links, Step 3): the sum of `φ(C) - 3`
over the squares `C` of `X` is at most the polygon defect `V(X)`, since every other summand
`(f₀(C) - 3)(φ(C) - 3)` is nonnegative. -/
theorem finsum_squares_le_polygonDefect (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) :
    ∑ᶠ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
        ((Nat.card {H : Face X // C.val ≤ H ∧ H.rank = 5} : ℤ) - 3) ≤ polygonDefect X := by
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  classical
  have h0 := core_zero_add hX hfull hc
  let f : {C : Face X // C.rank = 3} → ℤ := fun C ↦
    (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
      ((Nat.card {F : Face X // C.val ≤ F ∧ F.rank = 5} : ℤ) - 3)
  have hnn : ∀ C : {C : Face X // C.rank = 3},
      (extremePoints ℝ (C.val : Set E)).ncard ≠ 4 → 0 ≤ f C := fun C hC4 ↦ by
    have h1 := hX.three_le_ncard_extremePoints_twoFace C.val C.property
    have h2 := hX.three_le_natCard_facets_ge_twoFace h5 h0 C.val C.property
    refine mul_nonneg ?_ ?_ <;> omega
  let e : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} ↪
      {C : Face X // C.rank = 3} :=
    ⟨fun C ↦ ⟨C.val, C.property.1⟩, fun C D h ↦
      Subtype.ext (congrArg (fun x : {C : Face X // C.rank = 3} ↦ x.val) h)⟩
  rw [polygonDefect_eq_finsum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  calc _ = ∑ C, f (e C) := Finset.sum_congr rfl fun C _ ↦ by
        change _ = (((extremePoints ℝ (C.val : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face X // C.val ≤ F ∧ F.rank = 5} : ℤ) - 3)
        rw [C.property.2]
        norm_num
    _ = ∑ x ∈ Finset.univ.map e, f x := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ x, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun x _ hx ↦ hnn x fun h4 ↦ hx (Finset.mem_map.2 ⟨⟨x.val, x.property, h4⟩,
            Finset.mem_univ _, rfl⟩)

/-- **Weighted square links** (weighted links (a), Step 4): on the sixteen-vertex shore, the
sum of the square weights `ω = s - 3 b_QQ` over the antipodal facet pairs `X/±` is at most twice
the polygon defect, `Σ_{X/±} ω ≤ 2 V(X)`. -/
theorem finsum_pairLift_squareWeight_le (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift squareWeight squareWeight_neg π ≤ 2 * polygonDefect X := by
  have hd := finrank_vectorSpan_eq_five hfull h5
  have := hX.finite_face
  have hF := hc.finsum_eq_two_mul_finsum_pairLift hX (k := 5) (by norm_num) hd.ge squareWeight
    squareWeight_neg
  have hs := hX.finsum_squareCount_faces 5
  have hq := hX.finsum_qqSquareCount_faces 5
  have h2 := hc.finsum_squares_le_polygonDefect hX hfull h5
  have h1 : ∑ᶠ F : {F : Face X // F.rank = 5}, squareWeight (F : Set E) ≤
      4 * ∑ᶠ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
        ((Nat.card {H : Face X // C.val ≤ H ∧ H.rank = 5} : ℤ) - 3) := by
    calc _ = ∑ᶠ F : {F : Face X // F.rank = 5}, squareCount (F : Set E) -
          3 * ∑ᶠ F : {F : Face X // F.rank = 5}, qqSquareCount (F : Set E) := by
          rw [mul_finsum, ← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
          rfl
      _ = ∑ᶠ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
          ((Nat.card {H : Face X // C.val ≤ H ∧ H.rank = 5} : ℤ) -
            3 * (Nat.card {H : Face X // H.rank = 5 ∧
              ∃ C' : Face (H : Set E), (C' : Set E) = C.val ∧ C'.IsQQSquare} : ℤ)) := by
          rw [hs, hq, mul_finsum, ← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
      _ ≤ ∑ᶠ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
          4 * ((Nat.card {H : Face X // C.val ≤ H ∧ H.rank = 5} : ℤ) - 3) :=
          finsum_le_finsum (Set.toFinite _) (Set.toFinite _)
            fun C ↦ hc.natCard_facets_sub_le_of_square hX hfull h5 h16 C.property.1 C.property.2
      _ = _ := (mul_finsum _ _).symm
  linarith

end CentralAt

end KalaiD5
