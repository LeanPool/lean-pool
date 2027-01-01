/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.Counting.FlagTransport
public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Counting.Slack

/-!
# Actual-facet sums of the local signature, and negation invariance

Write `f[X, k]` for the number of faces of rank `k` of `X` and `fl[X, a, b]` for the number of
flags `G₁ ≤ G₂` of ranks `(a, b)`. For a polytope `P`, a *facet* is a face `F` of rank `5`, and each
facet is a polytope whose faces are the faces of `P` below `F`, with the same ranks (`Face.ofFace`,
`Face.natCard_rank_eq`). All sums are `∑ᶠ F : {F : Face P // F.rank = 5}` of a function of the
underlying set `((F : Face P) : Set E)`, in `ℤ`.

* (a) Under `PolytopeSet P` alone: `PolytopeSet.finsum_vertexSurplus_facets`
  (`∑ v_F = f_{04} - 5 m`) and `finsum_twoFaceExcess_facets` (`∑ Δ₂(F) = 3 Δ₂(P) + V`, with `V`
  in the `φ`-form of `finsum_polygonDefect_eq_flags`; no core point is needed).
  Under `PolytopeSet P` and `finrank ℝ (vectorSpan ℝ P) = 5`:
  `finsum_facetSurplus_facets` (`∑ e_F = 2 f_3 - 5 m`), `finsum_natCard_flag_zero_three_facets`
  (`∑ f_{03}(F) = 2 f_{03}`, each ridge lying in two facets), `finsum_flagDefect_facets`
  (`∑ z_F = 2 f_{03} - 2 f_{04} - f_{14}`) and `finsum_toricG2_facets`
  (`∑ g_F = 2 f_{03} - 3 f_{04} - 6 f_3 + 10 m`). The `u`-sum is the existing
  `natCard_flag_one_four_sub_eq_finsum`.
* (c) `vertexSurplus_neg`, `facetSurplus_neg`, `flagDefect_neg`, `twoFaceExcess_neg`: for every
  `X`, with no hypotheses, in the form of `charge_neg` and `toricG2_neg`.

Clauses (b) and (d) (polar sums, pair sums) are not part of this file.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P X : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

/-! ### Negation invariance -/

section Neg

/-- Negation as an injective affine map. -/
private noncomputable abbrev negMap : E →ᵃ[ℝ] E :=
  (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toAffineEquiv.toAffineMap

private theorem negMap_injective : Function.Injective (negMap (E := E)) :=
  (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).injective

private theorem negMap_image (X : Set E) : negMap '' X = -X := by
  ext x
  simp [negMap]

/-- The extreme points of `-X` are the number of extreme points of `X`. -/
private theorem ncard_extremePoints_neg (X : Set E) :
    (extremePoints ℝ (-X)).ncard = (extremePoints ℝ X).ncard := by
  rw [← negMap_image, extremePoints_image_of_injective negMap negMap_injective,
    ncard_image_of_injective _ negMap_injective]

/-- Negation preserves the dimension of the span. -/
private theorem finrank_vectorSpan_neg (X : Set E) :
    finrank ℝ (vectorSpan ℝ (-X)) = finrank ℝ (vectorSpan ℝ X) := by
  rw [← negMap_image, ← AffineMap.map_vectorSpan]
  exact (Submodule.equivMapOfInjective negMap.linear
    (negMap.linear_injective_iff.2 negMap_injective) _).finrank_eq.symm

/-- Negation preserves the vertex surplus. -/
theorem vertexSurplus_neg (X : Set E) : vertexSurplus (-X) = vertexSurplus X := by
  rw [vertexSurplus, vertexSurplus, ncard_extremePoints_neg]

/-- Negation preserves the facet surplus. -/
theorem facetSurplus_neg (X : Set E) : facetSurplus (-X) = facetSurplus X := by
  rw [facetSurplus, facetSurplus, natCard_rank_neg]

/-- Negation preserves the flag defect. -/
theorem flagDefect_neg (X : Set E) : flagDefect (-X) = flagDefect X := by
  rw [flagDefect, flagDefect, natCard_flag_pair_neg, ncard_extremePoints_neg, natCard_rank_neg]

/-- Negation preserves the two-face excess. By
`toricG2_eq_twoFaceExcess`, `Δ₂` is `g₂^tor - f_1 + d f_0 - C(d + 1, 2)`, and each term of this is
preserved by negation. -/
theorem twoFaceExcess_neg (X : Set E) : twoFaceExcess (-X) = twoFaceExcess X := by
  have h := toricG2_neg X
  rw [toricG2_eq_twoFaceExcess, toricG2_eq_twoFaceExcess, finrank_vectorSpan_neg,
    ncard_extremePoints_neg, natCard_rank_neg] at h
  linarith

end Neg

/-! ### Faces of a facet -/

namespace PolytopeSet

/-- The faces of a face `F` of `P` are the faces of `P` below `F`, via `Face.ofFace`. -/
private def faceEquivBelow (F : Face P) : Face (F : Set E) ≃ {K : Face P // K ≤ F} where
  toFun K := ⟨F.ofFace K, K.isFaceOf.isExtreme.subset⟩
  invFun K := ⟨K.val, K.val.isFaceOf.of_subset F.isFaceOf K.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coe_faceEquivBelow (F : Face P) (K : Face (F : Set E)) :
    (((faceEquivBelow F K).val : Face P) : Set E) = K :=
  rfl

/-- The faces of rank `k` of a face `F`, as the faces of `P` of rank `k` below `F`. -/
private def rankEquivBelow (F : Face P) (k : ℕ) :
    {K : Face (F : Set E) // K.rank = k} ≃ {C : {C : Face P // C.rank = k} // C.val ≤ F} where
  toFun K := ⟨⟨F.ofFace K.val, K.property⟩, K.val.isFaceOf.isExtreme.subset⟩
  invFun C := ⟨⟨C.val.val, C.val.val.isFaceOf.of_subset F.isFaceOf C.property⟩, C.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coe_rankEquivBelow (F : Face P) (k : ℕ) (K : {K : Face (F : Set E) // K.rank = k}) :
    (((rankEquivBelow F k K).val.val : Face P) : Set E) = K.val :=
  rfl

/-- The faces `F` of rank `n` of `P` above a face `C` are counted by a `Finset` filter. -/
private theorem natCard_above_eq_card_filter (n : ℕ) (C : Face P)
    [Fintype {F : Face P // F.rank = n}]
    [DecidablePred fun F : {F : Face P // F.rank = n} ↦ C ≤ F.val] :
    Nat.card {F : Face P // C ≤ F ∧ F.rank = n} =
      (Finset.univ.filter fun F : {F : Face P // F.rank = n} ↦ C ≤ F.val).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr
    { toFun := fun F ↦ ⟨F.val.val, F.property, F.val.property⟩
      invFun := fun F ↦ ⟨⟨F.val, F.property.2⟩, F.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).symm

/-- **Double counting** of the pairs `(C, F)` of a face `C` of rank `k` inside a face `F` of rank
`n`: summing a function `h` of the underlying set of `C` over the faces of the faces `F`, or over
the faces `C` weighted by the number of `F` above `C`. -/
private theorem finsum_finsum_faces_eq (hP : PolytopeSet P) (n k : ℕ) (h : Set E → ℤ) :
    ∑ᶠ F : {F : Face P // F.rank = n},
        ∑ᶠ C : {C : Face (F : Set E) // C.rank = k}, h (C : Set E) =
      ∑ᶠ C : {C : Face P // C.rank = k},
        h (C : Set E) * (Nat.card {F : Face P // C ≤ F ∧ F.rank = n} : ℤ) := by
  classical
  have := hP.finite_face
  have := Fintype.ofFinite {F : Face P // F.rank = n}
  have := Fintype.ofFinite {C : Face P // C.rank = k}
  have hin : ∀ F : {F : Face P // F.rank = n},
      ∑ᶠ C : {C : Face (F.val : Set E) // C.rank = k}, h (C : Set E) =
        ∑ C : {C : Face P // C.rank = k}, if C.val ≤ F.val then h (C : Set E) else 0 := by
    intro F
    rw [← finsum_comp_equiv (rankEquivBelow F.val k).symm, finsum_eq_sum_of_fintype,
      ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun C : {C : Face P // C.rank = k} ↦ C.val ≤
        F.val)
      (fun C ↦ by simp) fun C ↦ h (C : Set E)).symm
  simp_rw [hin]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, natCard_above_eq_card_filter n C.val,
    nsmul_eq_mul, mul_comm]

/-- The flags `G₁ ≤ G₂` of a face `F` of `P`, as the flags of `P` with `G₂ ≤ F`. -/
private def flagEquivBelow (F : Face P) (a b : ℕ) :
    {p : Face (F : Set E) × Face (F : Set E) // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} ≃
      {p : Face P × Face P // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2 ∧ p.2 ≤ F} where
  toFun p := ⟨(F.ofFace p.val.1, F.ofFace p.val.2), p.property.1, p.property.2.1, p.property.2.2,
    p.val.2.isFaceOf.isExtreme.subset⟩
  invFun p := ⟨(faceEquivBelow F |>.symm ⟨p.val.1, p.property.2.2.1.trans p.property.2.2.2⟩,
    (faceEquivBelow F).symm ⟨p.val.2,
        p.property.2.2.2⟩), p.property.1, p.property.2.1, p.property.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of flags of a face `F` of `P` is the number of flags of `P` that end below `F`. -/
private theorem natCard_flag_face_eq (F : Face P) (a b : ℕ) :
    Nat.card {p : Face (F : Set E) × Face (F : Set E) //
        p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} =
      Nat.card {p : Face P × Face P // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2 ∧ p.2 ≤ F} :=
  Nat.card_congr (flagEquivBelow F a b)

/-! ### Sums over the facets -/

/-- The cardinality of a finite type is the sum of the cardinalities of the fibres of a map. -/
private theorem natCard_eq_finsum_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) :
    Nat.card α = ∑ᶠ b : β, Nat.card {a // f a = b} := by
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

/-- A constant summed over the facets (faces of rank `n`) of a polytope. -/
private theorem finsum_const_rank (hP : PolytopeSet P) (n : ℕ) (c : ℤ) :
    ∑ᶠ _F : {F : Face P // F.rank = n}, c = c * f[P, n] := by
  have := hP.finite_face
  have := Fintype.ofFinite {F : Face P // F.rank = n}
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_comm]

/-- `fl[P, i + 1, j + 1] = ∑_G f[G, i + 1]` over the faces `G` of rank `j + 1`, in `ℤ`
(`natCard_flag_pair_eq_finsum`). -/
private theorem cast_natCard_flag_eq_finsum (hP : PolytopeSet P) (i j : ℕ) :
    (fl[P, i + 1, j + 1] : ℤ) =
      ∑ᶠ G : {G : Face P // G.rank = j + 1},
        (f[((G : Face P) : Set E), i + 1] : ℤ) := by
  have := hP.finite_face
  have := Fintype.ofFinite {G : Face P // G.rank = j + 1}
  rw [natCard_flag_pair_eq_finsum hP i j, Nat.cast_finsum]

/-- The number of faces of rank `1` of a facet `F` is its number of extreme points. -/
private theorem natCard_rank_one_facet (hP : PolytopeSet P) (F : Face P) :
    (f[(F : Set E), 1] : ℤ) = (extremePoints ℝ (F : Set E)).ncard := by
  exact_mod_cast (F.isFaceOf.polytopeSet hP).natCard_rank_eq_one

/-- `∑_F v_F = f_{04} - 5 m`, the sum of the vertex surpluses of the
facets `F` (faces of rank `5`) of a polytope `P`, with `f_{04}` the number of flags of ranks
`(1, 5)` and `m` the number of facets. -/
theorem finsum_vertexSurplus_facets (hP : PolytopeSet P) :
    ∑ᶠ F : {F : Face P // F.rank = 5}, vertexSurplus ((F : Face P) : Set E) =
      fl[P, 1, 5] - 5 * f[P, 5] := by
  have := hP.finite_face
  have h := cast_natCard_flag_eq_finsum hP 0 4
  rw [zero_add] at h
  rw [h, ← finsum_const_rank hP 5 5, ← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr fun F ↦ by rw [vertexSurplus, natCard_rank_one_facet hP]

/-- `∑_F Δ₂(F) = 3 Δ₂(P) + V`, with `V` in the `φ`-form of
`finsum_polygonDefect_eq_flags`: `V = ∑_C (f_0(C) - 3)(φ(C) - 3)`, where `φ(C)` is the number of
facets containing the `2`-face `C`. The pairs `(C, F)` of a `2`-face inside a facet are counted
in two ways (`faceEquivBelow`); no core point and no dimension hypothesis are needed. -/
theorem finsum_twoFaceExcess_facets (hP : PolytopeSet P) :
    ∑ᶠ F : {F : Face P // F.rank = 5}, twoFaceExcess ((F : Face P) : Set E) =
      3 * twoFaceExcess P +
        ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) := by
  have := hP.finite_face
  have := Fintype.ofFinite {C : Face P // C.rank = 3}
  have h := finsum_finsum_faces_eq hP 5 3 fun S ↦ ((extremePoints ℝ S).ncard : ℤ) - 3
  simp only [twoFaceExcess] at h ⊢
  rw [h, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun C _ ↦ by ring

/-- `∑_F e_F = 2 f_3 - 5 m` for a five-polytope: the sum of the
facet surpluses of the facets `F`. Each ridge (face of rank `4`) lies in two facets
(`natCard_flag_ridge_facet`), so the ridge–facet flags `f_{34}` number `2 f_3`. -/
theorem finsum_facetSurplus_facets (hP : PolytopeSet P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) :
    ∑ᶠ F : {F : Face P // F.rank = 5}, facetSurplus ((F : Face P) : Set E) =
      2 * f[P, 4] - 5 * f[P, 5] := by
  have := hP.finite_face
  have h : (fl[P, 4, 5] : ℤ) =
      ∑ᶠ F : {F : Face P // F.rank = 5}, (f[((F : Face P) : Set E), 4] : ℤ) :=
    cast_natCard_flag_eq_finsum hP 3 4
  have hridge : (fl[P, 4, 5] : ℤ) = 2 * f[P, 4] := by
    exact_mod_cast natCard_flag_ridge_facet hP (k := 3) (by omega)
  rw [hridge] at h
  rw [h, ← finsum_const_rank hP 5 5, ← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr fun F ↦ by rw [facetSurplus]

/-- The triples `(v, R, F)` of ranks `(1, 4, 5)`, grouped by the facet `F`: the fibre over `F` is
the set of pairs `(v, R)` with `v ≤ R ≤ F`. -/
private theorem natCard_flag_vertex_ridge_facet_eq_finsum (hP : PolytopeSet P) :
    Nat.card {t : Face P × Face P × Face P // t.1.rank = 1 ∧ t.2.1.rank = 4 ∧ t.2.2.rank = 5 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      ∑ᶠ F : {F : Face P // F.rank = 5},
        Nat.card {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2 ∧ p.2 ≤ F} := by
  have := hP.finite_face
  -- the counting map
  let f : {t : Face P × Face P × Face P // t.1.rank = 1 ∧ t.2.1.rank = 4 ∧ t.2.2.rank = 5 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} → {F : Face P // F.rank = 5} :=
    fun t ↦ ⟨t.val.2.2, t.property.2.2.1⟩
  rw [natCard_eq_finsum_fiber f]
  refine finsum_congr fun F ↦ Nat.card_congr ?_
  -- its fibre over `F`
  exact
    { toFun := fun t ↦ ⟨(t.val.val.1, t.val.val.2.1), t.val.property.1, t.val.property.2.1,
        t.val.property.2.2.2.1,
        t.val.property.2.2.2.2.trans_eq (congrArg Subtype.val t.property)⟩
      invFun := fun p ↦ ⟨⟨(p.val.1, p.val.2, F.val), p.property.1, p.property.2.1, F.property,
          p.property.2.2.1, p.property.2.2.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v, R, F'⟩, ht⟩, hF⟩ ↦ by subst hF; rfl
      right_inv := fun _ ↦ rfl }

/-- `∑_F f_{03}(F) = 2 f_{03}` for a five-polytope. The flags
`(v, R)` of a facet `F`, with `R` of rank `4`, are the flags `(v, R, F)` of `P`
(`natCard_flag_face_eq`), and each ridge lies in two facets
(`natCard_flag_vertex_ridge_facet`). -/
theorem finsum_natCard_flag_zero_three_facets (hP : PolytopeSet P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) :
    ∑ᶠ F : {F : Face P // F.rank = 5},
        (Nat.card {p : Face ((F : Face P) : Set E) × Face ((F : Face P) : Set E) //
          p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) = 2 * fl[P, 1, 4] := by
  have := hP.finite_face
  have h := natCard_flag_vertex_ridge_facet_eq_finsum hP
  have h2 : Nat.card {t : Face P × Face P × Face P // t.1.rank = 1 ∧ t.2.1.rank = 4 ∧
      t.2.2.rank = 5 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} = 2 * fl[P, 1, 4] :=
    natCard_flag_vertex_ridge_facet hP (k := 3) (by omega)
  rw [h] at h2
  have h3 := congrArg (Nat.cast (R := ℤ)) h2
  rw [Nat.cast_finsum] at h3
  push_cast at h3
  rw [← h3]
  exact finsum_congr fun F ↦ by rw [natCard_flag_face_eq]

/-- `∑_F z_F = 2 f_{03} - 2 f_{04} - f_{14}` for a five-polytope,
from `∑_F f_{03}(F) = 2 f_{03}`, `∑_F f_0(F) = f_{04}` and `∑_F f_1(F) = f_{14}`. -/
theorem finsum_flagDefect_facets (hP : PolytopeSet P) (h5 : finrank ℝ (vectorSpan ℝ P) = 5) :
    ∑ᶠ F : {F : Face P // F.rank = 5}, flagDefect ((F : Face P) : Set E) =
      2 * fl[P, 1, 4] - 2 * fl[P, 1, 5] - fl[P, 2, 5] := by
  have := hP.finite_face
  have := Fintype.ofFinite {F : Face P // F.rank = 5}
  have a4 := finsum_natCard_flag_zero_three_facets hP h5
  have h0 : (fl[P, 1, 5] : ℤ) =
      ∑ᶠ F : {F : Face P // F.rank = 5}, (f[((F : Face P) : Set E), 1] : ℤ) :=
    cast_natCard_flag_eq_finsum hP 0 4
  have h1 : (fl[P, 2, 5] : ℤ) =
      ∑ᶠ F : {F : Face P // F.rank = 5}, (f[((F : Face P) : Set E), 2] : ℤ) :=
    cast_natCard_flag_eq_finsum hP 1 4
  simp only [finsum_eq_sum_of_fintype] at a4 h0 h1 ⊢
  simp only [flagDefect, Finset.sum_sub_distrib, ← Finset.mul_sum, ← natCard_rank_one_facet hP]
  rw [a4, h0, h1]

/-- `∑_F g_F = 2 f_{03} - 3 f_{04} - 6 f_3 + 10 m` for a
five-polytope. Each facet `F` has dimension `4`, so
`toricG2_eq_flag_of_finrank_eq_four` gives `g_F = f_{03}(F) - 3 f_0(F) - 3 f_3(F) + 10`, and
`∑_F f_3(F) = f_{34} = 2 f_3` (`natCard_flag_ridge_facet`). Check on the `5`-cube:
`640 - 480 - 240 + 100 = 20`. -/
theorem finsum_toricG2_facets (hP : PolytopeSet P) (h5 : finrank ℝ (vectorSpan ℝ P) = 5) :
    ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) =
      2 * fl[P, 1, 4] - 3 * fl[P, 1, 5] - 6 * f[P, 4] + 10 * f[P, 5] := by
  have := hP.finite_face
  have := Fintype.ofFinite {F : Face P // F.rank = 5}
  have a4 := finsum_natCard_flag_zero_three_facets hP h5
  have h0 : (fl[P, 1, 5] : ℤ) =
      ∑ᶠ F : {F : Face P // F.rank = 5}, (f[((F : Face P) : Set E), 1] : ℤ) :=
    cast_natCard_flag_eq_finsum hP 0 4
  have h3 : (fl[P, 4, 5] : ℤ) =
      ∑ᶠ F : {F : Face P // F.rank = 5}, (f[((F : Face P) : Set E), 4] : ℤ) :=
    cast_natCard_flag_eq_finsum hP 3 4
  have hridge : (fl[P, 4, 5] : ℤ) = 2 * f[P, 4] := by
    exact_mod_cast natCard_flag_ridge_facet hP (k := 3) (by omega)
  have hc := finsum_const_rank hP 5 10
  have hg : ∀ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) =
      (Nat.card {p : Face ((F : Face P) : Set E) × Face ((F : Face P) : Set E) //
          p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) - 3 * (f[((F : Face P) : Set E), 1] : ℤ) -
        3 * (f[((F : Face P) : Set E), 4] : ℤ) + 10 := fun F ↦ by
    rw [natCard_rank_one_facet hP]
    exact (F.val.isFaceOf.polytopeSet hP).toricG2_eq_flag_of_finrank_eq_four
      (F.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) F.property)
  simp only [finsum_eq_sum_of_fintype] at a4 h0 h3 hc ⊢
  simp only [hg, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [a4, ← h0, ← h3, hc, hridge]
  ring

end PolytopeSet

end KalaiD5
