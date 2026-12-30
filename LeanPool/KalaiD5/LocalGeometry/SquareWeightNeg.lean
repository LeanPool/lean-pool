/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder

/-!
# The square weight under negation, and its floor

* (a) `PolytopeSet.neg_two_mul_twoFaceExcess_le_squareWeight`: `-2 Δ₂ ≤ ω` for every polytope, from
  `Δ₂ = s + λ`, `λ ≥ 0` and `b_QQ ≤ s` (`SquareRemainder.lean`). No dimension hypothesis.
* (b) `squareCount_neg`, `qqSquareCount_neg`, `polygonExcess_neg`, `squareWeight_neg`,
  `squareRemainder_neg`, `squareCost_neg`: for every set `X`, the quantities of
  the square counts take the same value at `-X` as at `X`. They are stated like `vertexSurplus_neg`
  and `charge_neg`, so that `pairLift squareWeight squareWeight_neg` and
  `pairLift squareCost squareCost_neg` are defined.

The proof of (b) transports along the order isomorphism `K ↦ -K` of face lattices
(`Face.mapAffineEquiv` for the linear equivalence `x ↦ -x`), which preserves inclusion, rank and the
number of extreme points.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- **(a)**: `-2 Δ₂ ≤ ω`. Indeed `Δ₂ = s + λ`, `λ ≥ 0` and `b_QQ ≤ s`, so
`-2Δ₂ ≤ -2s ≤ s - 3 b_QQ`. No dimension hypothesis is needed. -/
theorem neg_two_mul_twoFaceExcess_le_squareWeight {X : Set E} (hX : PolytopeSet X) :
    -2 * twoFaceExcess X ≤ squareWeight X := by
  have h1 := hX.twoFaceExcess_eq_squareCount_add_polygonExcess
  have h2 := hX.polygonExcess_eq_zero_or_two_le
  have h3 := hX.qqSquareCount_le_squareCount
  rw [squareWeight]
  omega

end PolytopeSet

/-! ### The face bijection `K ↦ -K` -/

private noncomputable abbrev negAffine (E : Type*) [AddCommGroup E] [Module ℝ E] : E ≃ᵃ[ℝ] E :=
  (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toAffineEquiv

private theorem negAffine_image (G : Set E) : negAffine E '' G = -G := by
  ext x
  simp

/-- `K ↦ -K` is an inclusion- and rank-preserving bijection from the faces of `X` onto the faces
of `-X`. -/
private theorem exists_faceNegEquiv (X : Set E) :
    ∃ Φ : Face X ≃o Face (-X), ∀ F : Face X,
      ((Φ F : Face (-X)) : Set E) = -(F : Set E) ∧ (Φ F).rank = F.rank := by
  have key : ∀ H : Set E, negAffine E '' X = H →
      ∃ Φ : Face X ≃o Face H, ∀ F : Face X,
        ((Φ F : Face H) : Set E) = -(F : Set E) ∧ (Φ F).rank = F.rank := by
    rintro H rfl
    exact ⟨Face.mapAffineEquiv (negAffine E), fun F ↦
      ⟨by rw [Face.coe_mapAffineEquiv, negAffine_image], Face.rank_mapAffineEquiv _ F⟩⟩
  exact key _ (negAffine_image X)

/-- The faces of rank `k` of `-G` and of `G` are equinumerous (a form of `natCard_rank_neg` for a
set `S` known to equal `-G`). -/
private theorem natCard_rank_of_eq_neg {G S : Set E} (h : S = -G) (k : ℕ) :
    Nat.card {K : Face S // K.rank = k} = Nat.card {K : Face G // K.rank = k} := by
  subst h
  exact natCard_rank_neg G k

/-- Negation preserves the number of extreme points of a set. -/
private theorem ncard_extremePoints_neg' (S : Set E) :
    (extremePoints ℝ (-S)).ncard = (extremePoints ℝ S).ncard := by
  rw [extremePoints_neg, Set.ncard_neg]

/-- The number of extreme points of `Φ F` equals that of `F`. -/
private theorem ncard_extremePoints_eq {X : Set E} {Φ : Face X ≃o Face (-X)}
    (hΦ : ∀ F : Face X, ((Φ F : Face (-X)) : Set E) = -(F : Set E) ∧ (Φ F).rank = F.rank)
    (F : Face X) :
    (extremePoints ℝ ((Φ F : Face (-X)) : Set E)).ncard = (extremePoints ℝ (F : Set E)).ncard := by
  rw [(hΦ F).1, ncard_extremePoints_neg']

/-- Negation of a face of rank `3` preserves being a square. -/
private theorem squareIff {X : Set E} {Φ : Face X ≃o Face (-X)}
    (hΦ : ∀ F : Face X, ((Φ F : Face (-X)) : Set E) = -(F : Set E) ∧ (Φ F).rank = F.rank)
    (F : Face X) :
    ((Φ F).rank = 3 ∧ (extremePoints ℝ ((Φ F : Face (-X)) : Set E)).ncard = 4) ↔
      (F.rank = 3 ∧ (extremePoints ℝ (F : Set E)).ncard = 4) := by
  rw [(hΦ F).2, ncard_extremePoints_eq hΦ]

/-- Negation of a face preserves being a QQ square. -/
private theorem isQQSquare_iff {X : Set E} {Φ : Face X ≃o Face (-X)}
    (hΦ : ∀ F : Face X, ((Φ F : Face (-X)) : Set E) = -(F : Set E) ∧ (Φ F).rank = F.rank)
    (F : Face X) : (Φ F).IsQQSquare ↔ F.IsQQSquare := by
  unfold Face.IsQQSquare
  rw [(hΦ F).2, ncard_extremePoints_eq hΦ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h G hG hFG
    have := h (Φ G) (by rw [(hΦ G).2]; exact hG) (Φ.le_iff_le.2 hFG)
    rwa [ncard_extremePoints_eq hΦ, natCard_rank_of_eq_neg (hΦ G).1] at this
  · intro h G hG hFG
    obtain ⟨G', rfl⟩ := Φ.surjective G
    have := h G' (by rwa [← (hΦ G').2]) (Φ.le_iff_le.1 hFG)
    rwa [← ncard_extremePoints_eq hΦ, ← natCard_rank_of_eq_neg (hΦ G').1] at this

/-- **(b)**: negation preserves the number of squares. -/
theorem squareCount_neg (X : Set E) : squareCount (-X) = squareCount X := by
  obtain ⟨Φ, hΦ⟩ := exists_faceNegEquiv X
  rw [squareCount, squareCount]
  exact congrArg _ (Nat.card_congr (Φ.toEquiv.subtypeEquiv fun F ↦ (squareIff hΦ F).symm).symm)

/-- **(b)**: negation preserves the number of QQ squares. -/
theorem qqSquareCount_neg (X : Set E) : qqSquareCount (-X) = qqSquareCount X := by
  obtain ⟨Φ, hΦ⟩ := exists_faceNegEquiv X
  rw [qqSquareCount, qqSquareCount]
  exact congrArg _ (Nat.card_congr (Φ.toEquiv.subtypeEquiv fun F ↦ (isQQSquare_iff hΦ F).symm).symm)

/-- **(b)**: negation preserves the polygon excess. -/
theorem polygonExcess_neg (X : Set E) : polygonExcess (-X) = polygonExcess X := by
  obtain ⟨Φ, hΦ⟩ := exists_faceNegEquiv X
  let e : {C : Face X // C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard} ≃
      {C : Face (-X) // C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard} :=
    Φ.toEquiv.subtypeEquiv fun F ↦ by
      change _ ↔ (Φ F).rank = 3 ∧ 5 ≤ (extremePoints ℝ ((Φ F : Face (-X)) : Set E)).ncard
      rw [(hΦ F).2, ncard_extremePoints_eq hΦ]
  rw [polygonExcess, polygonExcess, ← finsum_comp_equiv e]
  refine finsum_congr fun C ↦ ?_
  change (((extremePoints ℝ ((Φ C.val : Face (-X)) : Set E)).ncard : ℕ) : ℤ) - 3 = _
  rw [ncard_extremePoints_eq hΦ]

/-- **(b)**: negation preserves the square weight. -/
theorem squareWeight_neg (X : Set E) : squareWeight (-X) = squareWeight X := by
  rw [squareWeight, squareWeight, squareCount_neg, qqSquareCount_neg]

/-- **(b)**: negation preserves the square remainder. -/
theorem squareRemainder_neg (X : Set E) : squareRemainder (-X) = squareRemainder X := by
  rw [squareRemainder, squareRemainder, polygonExcess_neg, squareCount_neg, qqSquareCount_neg]

/-- **(b)**: negation preserves the square cost. -/
theorem squareCost_neg (X : Set E) : squareCost (-X) = squareCost X := by
  rw [squareCost, squareCost, vertexSurplus_neg, charge_neg, toricG2_neg, squareWeight_neg]

end KalaiD5
