/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceInputs

/-!
# Faces of a face, and the double count of face pairs `C ≤ F`

* `Face.faceEquivLE F : Face (F : Set E) ≃ {K : Face X // K ≤ F}`: the faces of a face `F` of `X`
  are the faces of `X` below `F` (`Face.ofFace`, `IsFaceOf.of_subset`), with the simp lemmas
  `Face.coe_faceEquivLE` and `Face.rank_faceEquivLE`.
* `PolytopeSet.finsum_finsum_faces_le_eq`: the sum over the pairs `C ≤ F` of faces of a polytope
  `X`, with `p C` and `q F`, of a function `h C F` of both faces, taken over `F` first or over `C`
  first. The rank-indexed form is `p := (·.rank = k)`, `q := (·.rank = n)`.

The private copies `faceEquivBelow` of `Counting/FacetSums.lean` and `finsum_finsum_faces_eq` of
`Counting/FacetSums.lean` and `Counting/RidgeMoments.lean` are special cases; replacing them by
these public lemmas is left to a later consolidation.
-/

@[expose] public section

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace Face

/-- The faces of a face `F` of `X` are the faces of `X` below `F`, via `Face.ofFace` and
`IsFaceOf.of_subset`. -/
def faceEquivLE (F : Face X) : Face (F : Set E) ≃ {K : Face X // K ≤ F} where
  toFun K := ⟨F.ofFace K, K.isFaceOf.isExtreme.subset⟩
  invFun K := ⟨K.val, K.val.isFaceOf.of_subset F.isFaceOf K.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Face.faceEquivLE` keeps the underlying set. -/
@[simp]
theorem coe_faceEquivLE (F : Face X) (K : Face (F : Set E)) :
    (((F.faceEquivLE K : {K : Face X // K ≤ F}) : Face X) : Set E) = K :=
  rfl

/-- `Face.faceEquivLE` keeps the rank. -/
@[simp]
theorem rank_faceEquivLE (F : Face X) (K : Face (F : Set E)) :
    ((F.faceEquivLE K : {K : Face X // K ≤ F}) : Face X).rank = K.rank :=
  rfl

end Face

namespace PolytopeSet

/-- A sum over a subtype of faces as a sum over all faces of `X`, with an indicator. -/
private theorem finsum_subtype_face_eq_sum [Fintype (Face X)] (p : Face X → Prop)
    [DecidablePred p] (g : Face X → ℤ) :
    ∑ᶠ C : {C : Face X // p C}, g C.val = ∑ C : Face X, if p C then g C else 0 := by
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (fun C ↦ by simp) g).symm

/-- **Double counting** of the pairs `C ≤ F` of faces of a polytope `X` with `p C` and `q F`: a
function `h C F` of both faces summed over `F` first or over `C` first. -/
theorem finsum_finsum_faces_le_eq (hX : PolytopeSet X) (p q : Face X → Prop)
    (h : Face X → Face X → ℤ) :
    ∑ᶠ F : {F : Face X // q F}, ∑ᶠ C : {C : Face X // p C ∧ C ≤ F.val}, h C.val F.val =
      ∑ᶠ C : {C : Face X // p C}, ∑ᶠ F : {F : Face X // C.val ≤ F ∧ q F}, h C.val F.val := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hL : ∀ F : {F : Face X // q F}, ∑ᶠ C : {C : Face X // p C ∧ C ≤ F.val}, h C.val F.val =
      ∑ C : Face X, if p C ∧ C ≤ F.val then h C F.val else 0 := fun F ↦
    finsum_subtype_face_eq_sum (fun C ↦ p C ∧ C ≤ F.val) (fun C ↦ h C F.val)
  have hR : ∀ C : {C : Face X // p C}, ∑ᶠ F : {F : Face X // C.val ≤ F ∧ q F}, h C.val F.val =
      ∑ F : Face X, if C.val ≤ F ∧ q F then h C.val F else 0 := fun C ↦
    finsum_subtype_face_eq_sum (fun F ↦ C.val ≤ F ∧ q F) (fun F ↦ h C.val F)
  rw [finsum_congr hL, finsum_congr hR,
    finsum_subtype_face_eq_sum q (fun F ↦ ∑ C : Face X, if p C ∧ C ≤ F then h C F else 0),
    finsum_subtype_face_eq_sum p (fun C ↦ ∑ F : Face X, if C ≤ F ∧ q F then h C F else 0)]
  calc ∑ F : Face X, (if q F then ∑ C : Face X, if p C ∧ C ≤ F then h C F else 0 else 0)
      = ∑ F : Face X, ∑ C : Face X, if p C ∧ C ≤ F ∧ q F then h C F else 0 :=
        Finset.sum_congr rfl fun F _ ↦ by by_cases hq : q F <;> simp [hq]
    _ = ∑ C : Face X, ∑ F : Face X, if p C ∧ C ≤ F ∧ q F then h C F else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun C _ ↦ by by_cases hp : p C <;> simp [hp]

end PolytopeSet

end KalaiD5
