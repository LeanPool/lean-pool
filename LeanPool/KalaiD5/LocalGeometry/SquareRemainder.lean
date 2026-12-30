/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.LocalGeometry.TypeARidges

/-!
# Square counts and the square remainder

**The gap is for `ρ`, not `κ`.** One might assert that "the remainder is zero or at least three,
and cannot be one, two or five". That is true for the square remainder
`ρ = 2λ + 3t` (`squareRemainder`) and false for the square cost `κ = 3 - 5v + 4u + 2g + ω`
(`squareCost`): (e) gives `κ = -6` for the type `A = Δ₃ × Δ₁` .
No statement here claims a gap for `κ`; consumers pass from `ρ` to `κ` through (a).

`X` is a polytope with `hX : PolytopeSet X`, and, where written, of dimension `4`
(`h4 : finrank ℝ (vectorSpan ℝ X) = 4`). Its `2`-faces are its faces of rank `3`, its facets its
faces of rank `4`; `f₀ K` is the number of extreme points of a face `K`. A *square* is a `2`-face
with four vertices; it is *QQ* (`Face.IsQQSquare`) if every facet containing it has five vertices
and five `2`-faces (a square pyramid). With `v, u, g` the signature
(`vertexSurplus`, `charge`, `toricG2`) and `Δ₂ = twoFaceExcess X`:

* (a) `PolytopeSet.twoFaceExcess_eq_squareCount_add_polygonExcess`: `Δ₂ = s + λ`;
  `twoFaceExcess_eq_toricG2_add_of_finrank_eq_four`: `Δ₂ = g + 2v - u`; `squareWeight_eq`:
  `ω = -2Δ₂ + 2λ + 3t`; `squareCost_eq_of_finrank_eq_four`: `κ = 3 + 6u - 9v + ρ`.
* (b) `polygonExcess_eq_zero_or_two_le`, `qqSquareCount_le_squareCount`,
  `squareCount_sub_qqSquareCount` (`t` counts the squares that are not QQ).
* (c) `squareRemainder_nonneg`, `squareRemainder_ne` (`ρ ∉ {1, 2, 5}`).
* (d) `squareRemainder_eq_zero_iff`, `squareRemainder_eq_three_iff`.
* (e) `CombEquiv.squareCost_typeA`: for type `A`, `s = 6`, `b_QQ = λ = 0`, `ρ = 18`, `κ = -6`.

The `2`-faces are split by `f₀ = 3`, `f₀ = 4`, `f₀ ≥ 5`, using `f₀ ≥ 3`
(`PolytopeSet.three_le_ncard_extremePoints_twoFace`). All quantities are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Definitions -/

/-- **A QQ square**: a face `C` of rank `3` with four extreme points such
that every face `G` of rank `4` containing it has five extreme points and five faces of rank `3`
(a square pyramid). The intended reading needs `X` to be a polytope of dimension `4`, where `C` is
a square `2`-face and the `G` are the two facets through it. -/
def Face.IsQQSquare (C : Face X) : Prop :=
  C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
    ∀ G : Face X, G.rank = 4 → C ≤ G →
      (extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 3} = 5

/-- **The number of squares** `s(X)`, in `ℤ`: the faces of rank `3`
with four extreme points. The intended reading needs `X` to be a polytope of dimension `4`. -/
noncomputable def squareCount (X : Set E) : ℤ :=
  Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}

/-- **The number of QQ squares** `b_QQ(X)`, in `ℤ`. The intended reading
needs `X` to be a polytope of dimension `4`. -/
noncomputable def qqSquareCount (X : Set E) : ℤ :=
  Nat.card {C : Face X // C.IsQQSquare}

/-- **The polygon excess** `λ(X) = ∑_C (f₀(C) - 3)`, in `ℤ`, over the
faces `C` of rank `3` with at least five extreme points. The intended reading needs `X` to be a
polytope of dimension `4`, where the `C` are its `2`-faces with at least five vertices. -/
noncomputable def polygonExcess (X : Set E) : ℤ :=
  ∑ᶠ C : {C : Face X // C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard},
    (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3)

/-- **The square weight** `ω = s - 3 b_QQ`, in `ℤ`. The intended
reading needs `X` to be a polytope of dimension `4`. -/
noncomputable def squareWeight (X : Set E) : ℤ :=
  squareCount X - 3 * qqSquareCount X

/-- **The square remainder** `ρ = 2λ + 3t` with `t = s - b_QQ`, in `ℤ`.
The intended reading needs `X` to be a polytope of dimension `4`. The gap of
`squareRemainder_ne_one_two_five` is for this quantity. -/
noncomputable def squareRemainder (X : Set E) : ℤ :=
  2 * polygonExcess X + 3 * (squareCount X - qqSquareCount X)

/-- **The square cost** `κ = 3 - 5v + 4u + 2g + ω`, in `ℤ`. The
intended reading needs `X` to be a polytope of dimension `4`. It has no gap: see
`CombEquiv.squareCost_typeA`. -/
noncomputable def squareCost (X : Set E) : ℤ :=
  3 - 5 * vertexSurplus X + 4 * charge X + 2 * toricG2 X + squareWeight X

namespace PolytopeSet

/-! ### Counting helpers -/

/-- A `finsum` over a subtype of a finite type is a sum of `if`s over the whole type. -/
private theorem finsum_subtype_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (g : α → ℤ) :
    ∑ᶠ a : {a // p a}, g a = ∑ a, if p a then g a else 0 := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

/-- The cardinality of a subtype of a finite type is a sum of `if`s over the whole type. -/
private theorem natCard_subtype_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : (Nat.card {a // p a} : ℤ) = ∑ a, if p a then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- One `2`-face with at least five vertices forces `λ ≥ 2`. -/
private theorem two_le_polygonExcess (hX : PolytopeSet X) (C : Face X) (hC : C.rank = 3)
    (h5 : 5 ≤ (extremePoints ℝ (C : Set E)).ncard) : 2 ≤ polygonExcess X := by
  have := hX.finite_face
  have := Fintype.ofFinite
    {C : Face X // C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard}
  rw [polygonExcess, finsum_eq_sum_of_fintype]
  refine le_trans ?_ (Finset.single_le_sum (fun D _ ↦ ?_) (Finset.mem_univ ⟨C, hC, h5⟩))
  · change (2 : ℤ) ≤ ((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3
    omega
  · have := D.property.2; omega

/-- If every `2`-face has at most four vertices, then `λ = 0`. Used for the
ridge-moment bound. -/
theorem polygonExcess_eq_zero (h : ∀ C : Face X, C.rank = 3 →
    (extremePoints ℝ (C : Set E)).ncard ≤ 4) : polygonExcess X = 0 := by
  have : IsEmpty {C : Face X // C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard} :=
    ⟨fun C ↦ by have := h C.val C.property.1; have := C.property.2; omega⟩
  rw [polygonExcess, finsum_of_isEmpty]

/-- `λ = 0` exactly when every `2`-face has at most four vertices. -/
private theorem polygonExcess_eq_zero_iff (hX : PolytopeSet X) : polygonExcess X = 0 ↔
    ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4 := by
  refine ⟨fun h0 C hC ↦ ?_, polygonExcess_eq_zero⟩
  by_contra h5
  have := two_le_polygonExcess hX C hC (by omega)
  omega

/-! ### (a) The identities -/

/-- **(a), first identity**: `Δ₂ = s + λ`. The `2`-faces split into
triangles (summand `0`), squares (summand `1`) and those with at least five vertices. No
dimension hypothesis is needed. -/
theorem twoFaceExcess_eq_squareCount_add_polygonExcess (hX : PolytopeSet X) :
    twoFaceExcess X = squareCount X + polygonExcess X := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  rw [twoFaceExcess, squareCount, polygonExcess,
    finsum_subtype_eq_sum_ite (fun C : Face X ↦ C.rank = 3)
      (fun C ↦ ((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3),
    natCard_subtype_eq_sum_ite,
    finsum_subtype_eq_sum_ite
      (fun C : Face X ↦ C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard)
      (fun C ↦ ((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hC : C.rank = 3
  · have := hX.three_le_ncard_extremePoints_twoFace C hC
    simp only [hC, true_and]
    split_ifs <;> omega
  · simp [hC]

/-- **(a), second identity**: for a four-polytope, `Δ₂ = g + 2v - u`. -/
theorem twoFaceExcess_eq_toricG2_add_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    twoFaceExcess X = toricG2 X + 2 * vertexSurplus X - charge X := by
  have h1 := hX.twoFaceExcess_eq_of_finrank_eq_four h4
  have h2 := hX.toricG2_eq_of_finrank_eq_four h4
  linarith

/-- **(a), the square weight**: `ω = -2Δ₂ + 2λ + 3t`, with
`t = s - b_QQ`. -/
theorem squareWeight_eq (hX : PolytopeSet X) :
    squareWeight X = -2 * twoFaceExcess X + 2 * polygonExcess X +
      3 * (squareCount X - qqSquareCount X) := by
  rw [squareWeight, hX.twoFaceExcess_eq_squareCount_add_polygonExcess]
  ring

/-- **(a), the square cost**: for a four-polytope, `κ = 3 + 6u - 9v + ρ`.
This identity, not a gap, is how `κ` is related to `ρ`. -/
theorem squareCost_eq_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    squareCost X = 3 + 6 * charge X - 9 * vertexSurplus X + squareRemainder X := by
  have h1 := hX.twoFaceExcess_eq_toricG2_add_of_finrank_eq_four h4
  have h2 := hX.squareWeight_eq
  rw [squareCost, squareRemainder, h2]
  linarith

/-! ### (b) The parts of `ρ` -/

/-- **(b), first clause**: `λ = 0` or `λ ≥ 2`. -/
theorem polygonExcess_eq_zero_or_two_le (hX : PolytopeSet X) :
    polygonExcess X = 0 ∨ 2 ≤ polygonExcess X := by
  by_cases h : ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4
  · exact Or.inl (polygonExcess_eq_zero h)
  · obtain ⟨C, hC, h5⟩ : ∃ C : Face X, C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard :=
      by_contra fun h' ↦ h fun C hC ↦ by by_contra h5; exact h' ⟨C, hC, by omega⟩
    exact Or.inr (two_le_polygonExcess hX C hC h5)

/-- **(b), second clause**: `b_QQ ≤ s`; the QQ squares are squares. -/
theorem qqSquareCount_le_squareCount (hX : PolytopeSet X) :
    qqSquareCount X ≤ squareCount X := by
  have := hX.finite_face
  rw [qqSquareCount, squareCount, Nat.cast_le]
  exact Nat.card_le_card_of_injective (fun C ↦ ⟨C.val, C.property.1, C.property.2.1⟩)
    fun C D h ↦ by have := congrArg Subtype.val h; exact Subtype.ext this

/-- **(b), third clause**: `t = s - b_QQ` is the number of squares that
are not QQ. -/
theorem squareCount_sub_qqSquareCount (hX : PolytopeSet X) :
    squareCount X - qqSquareCount X = Nat.card {C : Face X // C.rank = 3 ∧
      (extremePoints ℝ (C : Set E)).ncard = 4 ∧ ¬ C.IsQQSquare} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  rw [squareCount, qqSquareCount, natCard_subtype_eq_sum_ite, natCard_subtype_eq_sum_ite,
    natCard_subtype_eq_sum_ite, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hq : C.IsQQSquare
  · simp [hq, hq.1, hq.2.1]
  · simp [hq]

/-! ### (c), (d) The gap for `ρ` and its equality cases -/

/-- The integer facts behind (c) and (d): `λ ∈ {0} ∪ [2, ∞)` and `t ≥ 0`. -/
private theorem squareRemainder_parts (hX : PolytopeSet X) :
    (polygonExcess X = 0 ∨ 2 ≤ polygonExcess X) ∧ 0 ≤ squareCount X - qqSquareCount X := by
  refine ⟨hX.polygonExcess_eq_zero_or_two_le, ?_⟩
  rw [hX.squareCount_sub_qqSquareCount]
  exact Int.natCast_nonneg _

/-- **(c)**: `ρ ≥ 0`. -/
theorem squareRemainder_nonneg (hX : PolytopeSet X) : 0 ≤ squareRemainder X := by
  have := hX.squareRemainder_parts
  rw [squareRemainder]
  omega

/-- **(c), the gap**: `ρ ∉ {1, 2, 5}`. This is a statement about the
square remainder `ρ`; it is false for the square cost `κ` (`CombEquiv.squareCost_typeA`). -/
theorem squareRemainder_ne (hX : PolytopeSet X) :
    squareRemainder X ≠ 1 ∧ squareRemainder X ≠ 2 ∧ squareRemainder X ≠ 5 := by
  have := hX.squareRemainder_parts
  rw [squareRemainder]
  omega

/-- `t = 0` exactly when every square is QQ. -/
private theorem squareCount_sub_qqSquareCount_eq_zero_iff (hX : PolytopeSet X) :
    squareCount X - qqSquareCount X = 0 ↔ ∀ C : Face X, C.rank = 3 →
      (extremePoints ℝ (C : Set E)).ncard = 4 → C.IsQQSquare := by
  have := hX.finite_face
  rw [hX.squareCount_sub_qqSquareCount, Int.natCast_eq_zero, Nat.card_eq_zero,
    or_iff_left (not_infinite_iff_finite.2 inferInstance)]
  simp only [isEmpty_subtype, not_and, not_not]

/-- **(d), first clause**: `ρ = 0` exactly when every `2`-face is a
triangle or a square and every square is QQ. -/
theorem squareRemainder_eq_zero_iff (hX : PolytopeSet X) :
    squareRemainder X = 0 ↔
      (∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4) ∧
        ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 → C.IsQQSquare := by
  have := hX.squareRemainder_parts
  rw [← hX.polygonExcess_eq_zero_iff, ← hX.squareCount_sub_qqSquareCount_eq_zero_iff,
    squareRemainder]
  omega

/-- **(d), second clause**: `ρ = 3` exactly when every `2`-face is a
triangle or a square and exactly one square is not QQ. -/
theorem squareRemainder_eq_three_iff (hX : PolytopeSet X) :
    squareRemainder X = 3 ↔
      (∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4) ∧
        Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
          ¬ C.IsQQSquare} = 1 := by
  have := hX.squareRemainder_parts
  have ht := hX.squareCount_sub_qqSquareCount
  rw [← hX.polygonExcess_eq_zero_iff, squareRemainder]
  omega

end PolytopeSet

/-! ### (e) The type `A`: the gap fails for `κ` -/

namespace CombEquiv

/-- **(e)**: a four-polytope of type `A = Δ₃ × Δ₁` has `s = 6`,
`b_QQ = 0`, `λ = 0`, `ρ = 18` and `κ = -6`. In particular `κ < 0`, so the gap (c) is false for
the square cost `κ`. Every facet through a square has six vertices, so
no square is QQ. -/
theorem squareCost_typeA (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hA : CombEquiv X (simplexModel 3 ×ˢ simplexModel 1)) :
    squareCount X = 6 ∧ qqSquareCount X = 0 ∧ polygonExcess X = 0 ∧ squareRemainder X = 18 ∧
      squareCost X = -6 := by
  obtain ⟨-, hf, ⟨-, hs⟩, -, -⟩ := CombEquiv.typeA_faces hX hA
  obtain ⟨-, -, hR, -⟩ := CombEquiv.typeA_ridges hX hA
  obtain ⟨hf0, hv, hu, -, -, hg⟩ := CombEquiv.signature_typeA hX h4 hA
  have hXne : X.Nonempty :=
    (Set.nonempty_of_ncard_ne_zero (by omega : (extremePoints ℝ X).ncard ≠ 0)).mono
      extremePoints_subset
  have htop : (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ hXne]
    exact congrArg (· + 1) h4
  have hsq : squareCount X = 6 := by rw [squareCount, hs]; rfl
  have hqq : qqSquareCount X = 0 := by
    have : IsEmpty {C : Face X // C.IsQQSquare} := ⟨fun ⟨C, hC3, hC4, hC⟩ ↦ by
      have h2 := Face.ncard_covers_eq_two_of_rank_add_two hX C (by rw [hC3, htop])
      obtain ⟨G, hCG, hG⟩ := Set.nonempty_of_ncard_ne_zero (by omega : _ ≠ 0) |>.mono
        (fun _ h ↦ h : {H : Face X | C < H ∧ H.rank = C.rank + 1} ⊆ _)
      rw [hC3] at hG
      have h5 := (hC G hG hCG.le).1
      have h6 := hR C G hC3 hC4 hCG.le hG
      omega⟩
    rw [qqSquareCount, Nat.card_of_isEmpty, Nat.cast_zero]
  have hlam : polygonExcess X = 0 :=
    PolytopeSet.polygonExcess_eq_zero fun C hC ↦ by rcases hf C hC with h | h <;> omega
  have hrho : squareRemainder X = 18 := by rw [squareRemainder, hsq, hqq, hlam]; rfl
  refine ⟨hsq, hqq, hlam, hrho, ?_⟩
  rw [squareCost, squareWeight, hv, hu, hg, hsq, hqq]
  rfl

end CombEquiv

end KalaiD5
