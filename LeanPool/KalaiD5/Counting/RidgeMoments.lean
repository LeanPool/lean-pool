/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Counting.VertexDegree

/-!
# Ridge moments of a four-polytope

For a ridge `R` of a polytope `X` of dimension `4` (a face of rank `4`) write `a_R = #V(R) - 4` and
`b_R = f[R, 3] - 4`, where `f[R, 3]` is the number of faces of rank `3` of the three-polytope `R`;
`ε_R = 2 b_R - a_R`. All counts are cast to `ℤ` before subtracting.

* Part 1, for a three-polytope `Y`: `PolytopeSet.ridgeMoment_eq_of_finrank_eq_three`
  (`2 b - a = 2 f_1 - 3 f_0`, from `euler_three`), `ridgeMoment_nonneg_of_finrank_eq_three`
  (`ε ≥ 0`, from `finrank_mul_ncard_le_two_mul_natCard`) and `twoFaceExcess_eq_of_finrank_eq_three`
  (`Δ₂(Y) = 2 a - b`, from `edges_add_finsum_excess_twoFaces` and `euler_three`).
* Part 2, for a four-polytope `X`, sums over the ridges `R`: `finsum_ncard_extremePoints_ridges`
  (`∑ a_R = 4 v - 4 e + u + z`), `finsum_natCard_rank_three_ridges` (`∑ b_R = 2 v - 2 e + 2 u`),
  `finsum_ridgeMoment_ridges` (`∑ ε_R = 3 u - z`), `flagDefect_le_three_mul_charge` (`z ≤ 3 u`) and
  `finsum_twoFaceExcess_ridges` (`∑ Δ₂(R) = 2 Δ₂(X)`).

The faces of a ridge `R` are the faces of `X` contained in `R`, with the same ranks
(`Face.natCard_rank_eq`), so `∑ #V(R) = f_{03}` and `∑ f[R, 3] = f_{23} = 2 f_2`
(`natCard_flag_pair_eq_finsum`, `natCard_flag_ridge_facet`). The bound `3 n_Pr(F) ≤ 2 Δ₂(F)` for
triangular-prism ridges names a combinatorial type and is not formalized here; it would follow from
`finsum_twoFaceExcess_ridges` together with `Δ₂(prism) = 3`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

namespace PolytopeSet

/-! ### Part 1: a three-polytope -/

/-- For a three-polytope `Y`, with `n = #V(Y)`, `f_1 = f[Y, 2]`
and `f_2 = f[Y, 3]`, `2 (f_2 - 4) - (n - 4) = 2 f_1 - 3 n`, in `ℤ`. This is `euler_three`
(`n - f_1 + f_2 = 2`). -/
theorem ridgeMoment_eq_of_finrank_eq_three {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) :
    2 * ((f[Y, 3] : ℤ) - 4) - (((extremePoints ℝ Y).ncard : ℤ) - 4) =
      2 * (f[Y, 2] : ℤ) - 3 * ((extremePoints ℝ Y).ncard : ℤ) := by
  have he := hY.euler_three h3
  have hv : (f[Y, 1] : ℤ) = (extremePoints ℝ Y).ncard := by
    exact_mod_cast hY.natCard_rank_eq_one
  linarith

/-- For a three-polytope `Y`,
`0 ≤ 2 (f_2 - 4) - (n - 4)`. By Part 1 (1) this is `3 n ≤ 2 f_1`, which is
`finrank_mul_ncard_le_two_mul_natCard`. -/
theorem ridgeMoment_nonneg_of_finrank_eq_three {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) :
    0 ≤ 2 * ((f[Y, 3] : ℤ) - 4) - (((extremePoints ℝ Y).ncard : ℤ) - 4) := by
  have h := hY.finrank_mul_ncard_le_two_mul_natCard
  rw [h3] at h
  have h' : 3 * ((extremePoints ℝ Y).ncard : ℤ) ≤ 2 * (f[Y, 2] : ℤ) := by exact_mod_cast h
  rw [hY.ridgeMoment_eq_of_finrank_eq_three h3]
  linarith

/-- For a three-polytope `Y`,
`Δ₂(Y) = 2 (n - 4) - (f_2 - 4)`. This is `edges_add_finsum_excess_twoFaces`
(`f_1 + Δ₂ = 3 n - 6`) together with `euler_three`. -/
theorem twoFaceExcess_eq_of_finrank_eq_three {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) :
    twoFaceExcess Y = 2 * (((extremePoints ℝ Y).ncard : ℤ) - 4) - ((f[Y, 3] : ℤ) - 4) := by
  have h := hY.edges_add_finsum_excess_twoFaces h3
  have he := hY.euler_three h3
  have hv : (f[Y, 1] : ℤ) = (extremePoints ℝ Y).ncard := by
    exact_mod_cast hY.natCard_rank_eq_one
  rw [twoFaceExcess]
  linarith

/-! ### Counting helpers -/

/-- The faces of rank `k` of a face `F` of `X`, as the faces of `X` of rank `k` below `F`. -/
private def rankEquivBelow (F : Face X) (k : ℕ) :
    {K : Face (F : Set E) // K.rank = k} ≃ {C : {C : Face X // C.rank = k} // C.val ≤ F} where
  toFun K := ⟨⟨F.ofFace K.val, K.property⟩, K.val.isFaceOf.isExtreme.subset⟩
  invFun C := ⟨⟨C.val.val, C.val.val.isFaceOf.of_subset F.isFaceOf C.property⟩, C.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The faces `F` of rank `n` of `X` above a face `C` are counted by a `Finset` filter. -/
private theorem natCard_above_eq_card_filter (n : ℕ) (C : Face X)
    [Fintype {F : Face X // F.rank = n}]
    [DecidablePred fun F : {F : Face X // F.rank = n} ↦ C ≤ F.val] :
    Nat.card {F : Face X // C ≤ F ∧ F.rank = n} =
      (Finset.univ.filter fun F : {F : Face X // F.rank = n} ↦ C ≤ F.val).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr
    { toFun := fun F ↦ ⟨F.val.val, F.property, F.val.property⟩
      invFun := fun F ↦ ⟨⟨F.val, F.property.2⟩, F.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).symm

/-- **Double counting** of the pairs `(C, F)` of a face `C` of rank `k` inside a face `F` of rank
`n`: summing a function `h` of the underlying set of `C` over the faces of the faces `F`, or over
the faces `C` weighted by the number of `F` above `C`. -/
private theorem finsum_finsum_faces_eq (hX : PolytopeSet X) (n k : ℕ) (h : Set E → ℤ) :
    ∑ᶠ F : {F : Face X // F.rank = n},
        ∑ᶠ C : {C : Face (F : Set E) // C.rank = k}, h (C : Set E) =
      ∑ᶠ C : {C : Face X // C.rank = k},
        h (C : Set E) * (Nat.card {F : Face X // C ≤ F ∧ F.rank = n} : ℤ) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {F : Face X // F.rank = n}
  have := Fintype.ofFinite {C : Face X // C.rank = k}
  have hin : ∀ F : {F : Face X // F.rank = n},
      ∑ᶠ C : {C : Face (F.val : Set E) // C.rank = k}, h (C : Set E) =
        ∑ C : {C : Face X // C.rank = k}, if C.val ≤ F.val then h (C : Set E) else 0 := by
    intro F
    rw [← finsum_comp_equiv (rankEquivBelow F.val k).symm, finsum_eq_sum_of_fintype,
      ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun C : {C : Face X // C.rank = k} ↦ C.val ≤
        F.val)
      (fun C ↦ by simp) fun C ↦ h (C : Set E)).symm
  simp_rw [hin]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, natCard_above_eq_card_filter n C.val,
    nsmul_eq_mul, mul_comm]

/-- `fl[X, i + 1, j + 1] = ∑_G f[G, i + 1]` over the faces `G` of rank `j + 1`, in `ℤ`
(`natCard_flag_pair_eq_finsum`). -/
private theorem cast_natCard_flag_eq_finsum (hX : PolytopeSet X) (i j : ℕ) :
    (Nat.card {p : Face X × Face X // p.1.rank = i + 1 ∧ p.2.rank = j + 1 ∧ p.1 ≤ p.2} : ℤ) =
      ∑ᶠ G : {G : Face X // G.rank = j + 1}, (f[((G : Face X) : Set E), i + 1] : ℤ) := by
  have := hX.finite_face
  rw [natCard_flag_pair_eq_finsum hX i j, Nat.cast_finsum]

/-- A constant summed over the faces of rank `n` of a polytope. -/
private theorem finsum_const_rank (hX : PolytopeSet X) (n : ℕ) (c : ℤ) :
    ∑ᶠ _F : {F : Face X // F.rank = n}, c = c * f[X, n] := by
  have := hX.finite_face
  have := Fintype.ofFinite {F : Face X // F.rank = n}
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_comm]

/-- The number of faces of rank `1` of a face `F` is its number of extreme points. -/
private theorem natCard_rank_one_face (hX : PolytopeSet X) (F : Face X) :
    (f[(F : Set E), 1] : ℤ) = (extremePoints ℝ (F : Set E)).ncard := by
  exact_mod_cast (F.isFaceOf.polytopeSet hX).natCard_rank_eq_one

/-! ### Part 2: a four-polytope -/

/-- `∑_R a_R = 4 v - 4 e + u + z` over the ridges `R` (faces
of rank `4`) of a four-polytope, with `a_R = #V(R) - 4`. The sum `∑_R #V(R)` is `f_{03}`
(`natCard_flag_pair_eq_finsum`). The dimension hypothesis is not used here; it is kept so that the
statement matches the other ridge sums. -/
theorem finsum_ncard_extremePoints_ridges (hX : PolytopeSet X)
    (_h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ R : {R : Face X // R.rank = 4}, (((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ) - 4) =
      4 * vertexSurplus X - 4 * facetSurplus X + charge X + flagDefect X := by
  have := hX.finite_face
  have h := cast_natCard_flag_eq_finsum hX 0 3
  rw [zero_add] at h
  rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), finsum_const_rank hX 4 4,
    vertexSurplus, facetSurplus, charge, flagDefect]
  have h' : ∑ᶠ R : {R : Face X // R.rank = 4}, ((extremePoints ℝ ((R : Face X) : Set
    E)).ncard : ℤ) =
      ∑ᶠ R : {R : Face X // R.rank = 4}, (f[((R : Face X) : Set E), 1] : ℤ) :=
    finsum_congr fun R ↦ (natCard_rank_one_face hX R.val).symm
  rw [h', ← h]
  ring

/-- `∑_R b_R = 2 v - 2 e + 2 u` over the ridges `R` of a
four-polytope, with `b_R = f[R, 3] - 4`. The sum `∑_R f[R, 3]` is `f_{23} = 2 f_2`
(`natCard_flag_pair_eq_finsum`, `natCard_flag_ridge_facet`), and `euler_four` rewrites `f_2`. -/
theorem finsum_natCard_rank_three_ridges (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ R : {R : Face X // R.rank = 4}, ((f[((R : Face X) : Set E), 3] : ℤ) - 4) =
      2 * vertexSurplus X - 2 * facetSurplus X + 2 * charge X := by
  have := hX.finite_face
  have h := cast_natCard_flag_eq_finsum hX 2 3
  have hridge : (Nat.card {p : Face X × Face X //
      p.1.rank = 3 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) = 2 * f[X, 3] := by
    exact_mod_cast natCard_flag_ridge_facet hX (k := 2) (by omega)
  have he := hX.euler_four h4
  have hv : (f[X, 1] : ℤ) = (extremePoints ℝ X).ncard := by
    exact_mod_cast hX.natCard_rank_eq_one
  rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), finsum_const_rank hX 4 4,
    vertexSurplus, facetSurplus, charge, ← h]
  linarith

/-- `∑_R ε_R = 3 u - z` over the ridges `R` of a
four-polytope, with `ε_R = 2 b_R - a_R`. It is `2 · (5) - (4)`. -/
theorem finsum_ridgeMoment_ridges (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ R : {R : Face X // R.rank = 4},
        (2 * ((f[((R : Face X) : Set E), 3] : ℤ) - 4) -
          (((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ) - 4)) =
      3 * charge X - flagDefect X := by
  have := hX.finite_face
  have h4a := hX.finsum_ncard_extremePoints_ridges h4
  have h5 := hX.finsum_natCard_rank_three_ridges h4
  rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), h4a, ← mul_finsum _ _, h5]
  ring

/-- `z ≤ 3 u` for a four-polytope. Each ridge `R` is a
three-polytope, so `ε_R ≥ 0` (Part 1 (2)), and `∑_R ε_R = 3 u - z` by (6). -/
theorem flagDefect_le_three_mul_charge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) : flagDefect X ≤ 3 * charge X := by
  have := hX.finite_face
  have h6 := hX.finsum_ridgeMoment_ridges h4
  have hnn : 0 ≤ ∑ᶠ R : {R : Face X // R.rank = 4},
      (2 * ((f[((R : Face X) : Set E), 3] : ℤ) - 4) -
        (((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ) - 4)) :=
    finsum_nonneg fun R ↦ (R.val.isFaceOf.polytopeSet hX).ridgeMoment_nonneg_of_finrank_eq_three
      (R.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) R.property)
  linarith

/-- `∑_R Δ₂(R) = 2 Δ₂(X)` over the ridges `R` of a
four-polytope. The pairs `(C, R)` of a face `C` of rank `3` inside a ridge `R` are counted in two
ways (`rankEquivBelow`), and every face of rank `3` lies in exactly two ridges
(`natCard_facets_ge_ridge`, the diamond property of face lattices). -/
theorem finsum_twoFaceExcess_ridges (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ R : {R : Face X // R.rank = 4}, twoFaceExcess ((R : Face X) : Set E) =
      2 * twoFaceExcess X := by
  have := hX.finite_face
  have h := finsum_finsum_faces_eq hX 4 3 fun S ↦ ((extremePoints ℝ S).ncard : ℤ) - 3
  simp only [twoFaceExcess] at h ⊢
  rw [h, mul_finsum]
  refine finsum_congr fun C ↦ ?_
  rw [natCard_facets_ge_ridge hX (k := 2) (by omega) C.val C.property]
  push_cast
  ring

end PolytopeSet

end KalaiD5
