/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Examples.Cube
public import LeanPool.KalaiD5.Geometry.FreeSum
public import LeanPool.KalaiD5.Hanner.Standard
public import LeanPool.KalaiD5.Hanner.Structure

/-!
# Face count of Hanner polytopes

A `d`-dimensional Hanner polytope has `3^d` nonempty faces, by
`s(A × B) = s(A ⊕ B) = s(A) s(B)` and `s([-1, 1]) = 3`.

* `faceCount_image_of_injective`: an injective affine map preserves the face count, since every
  face of `φ '' P` is the image of its preimage;
* `faceCount_singleton`: a point has one nonempty face;
* `StdHanner.faceCount_eq`: a standard Hanner polytope in `Fin n → ℝ` has `3 ^ n` nonempty faces,
  by induction on `StdHanner` (`faceCount_Icc`, `faceCount_prod`, `faceCount_freeSum_of_centralAt`);
* `HannerIn.faceCount_eq`, `Hanner.faceCount_eq`: the same for the intrinsic form, through
  `HannerIn.exists_stdHanner`;
* `faceCount_eq_243_of_hanner`: in `E5`, if `P - c` is a Hanner polytope then `s(P) = 243`. This
  is the "if" direction of `kalai_d5_equality`, proved independently of it.

Everything except the last statement is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

section General

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- The face count is invariant under injective affine maps (no polytope hypothesis):
`s(φ '' P) = s(P)`. The nonempty faces correspond via `F ↦ φ '' F`, with inverse `G ↦ φ ⁻¹' G`,
since every face of `φ '' P` lies in the range of `φ`. -/
theorem faceCount_image_of_injective (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (P : Set E') :
    faceCount (φ '' P) = faceCount P := by
  have hpre (G : Face (φ '' P)) :
      IsFaceOf (φ ⁻¹' (G : Set E)) P ∧ φ '' (φ ⁻¹' (G : Set E)) = G :=
    IsFaceOf.preimage_of_injective φ hφ G.isFaceOf
  let e : {F : Face P // (F : Set E').Nonempty} ≃ {G : Face (φ '' P) // (G : Set E).Nonempty} :=
    { toFun := fun F => ⟨⟨φ '' F.val, (isFaceOf_image_iff_of_injective φ hφ).2 F.val.isFaceOf⟩,
        F.property.image φ⟩
      invFun := fun G => ⟨⟨φ ⁻¹' G.val, (hpre G.val).1⟩,
        Set.Nonempty.of_image (show (φ '' (φ ⁻¹' (G.val : Set E))).Nonempty by
          rw [(hpre G.val).2]; exact G.property)⟩
      left_inv := fun F => Subtype.ext <| SetLike.coe_injective <|
        hφ.preimage_image (F.val : Set E')
      right_inv := fun G => Subtype.ext <| SetLike.coe_injective (hpre G.val).2 }
  exact (Nat.card_congr e).symm

/-- A point has exactly one nonempty face, itself. -/
theorem faceCount_singleton (x : E) : faceCount ({x} : Set E) = 1 := by
  rw [faceCount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨⟨{x}, .self (convex_singleton x)⟩, singleton_nonempty x⟩, fun F => ?_⟩
  refine Subtype.ext <| SetLike.coe_injective ?_
  exact (subset_singleton_iff_eq.1 F.val.isFaceOf.isExtreme.subset).resolve_left F.property.ne_empty

/-- `faceCount_image_affineEquiv` for a linear equivalence. -/
private theorem faceCount_image_linearEquiv (e : E' ≃ₗ[ℝ] E) (P : Set E') :
    faceCount (e '' P) = faceCount P := by
  rw [← e.coe_toAffineEquiv, faceCount_image_affineEquiv]

end General

/-- **Face count of standard Hanner polytopes**: a standard Hanner polytope
in `Fin n → ℝ` has `3 ^ n` nonempty faces. -/
theorem StdHanner.faceCount_eq {n : ℕ} {H : Set (Fin n → ℝ)} (h : StdHanner n H) :
    faceCount H = 3 ^ n := by
  induction h with
  | point => simp [faceCount_singleton]
  | interval =>
    have hI : (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm '' Icc (-1 : ℝ) 1 =
        Icc (-1 : Fin 1 → ℝ) 1 :=
      (OrderIso.funUnique (Fin 1) ℝ).symm.image_Icc (-1) 1
    rw [← hI, faceCount_image_linearEquiv, faceCount_Icc (by norm_num), pow_one]
  | @prod n m A B _ _ ihA ihB =>
    rw [faceCount_image_linearEquiv, faceCount_prod, ihA, ihB, pow_add]
  | @freeSum n m A B hA hB ihA ihB =>
    rw [faceCount_image_linearEquiv]
    have hA' : Hanner A := hA.hannerIn
    have hB' : Hanner B := hB.hannerIn
    rw [faceCount_freeSum_of_centralAt hA'.polytopeSet hA'.fullDim hA'.centralAt
      hB'.polytopeSet hB'.fullDim hB'.centralAt, ihA, ihB, pow_add]

section Intrinsic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Face count of Hanner polytopes** (intrinsic form): a Hanner polytope
spanning `V` has `3 ^ dim V` nonempty faces. -/
theorem HannerIn.faceCount_eq {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    faceCount A = 3 ^ Module.finrank ℝ V := by
  obtain ⟨n, H, f, hH, hf, rfl, rfl⟩ := h.exists_stdHanner
  rw [show f '' H = f.toAffineMap '' H from rfl,
    faceCount_image_of_injective f.toAffineMap hf, hH.faceCount_eq,
    LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun]

/-- **Face count of Hanner polytopes**: a full-dimensional Hanner polytope in
`E` has `3 ^ dim E` nonempty faces. -/
theorem Hanner.faceCount_eq {P : Set E} (h : Hanner P) :
    faceCount P = 3 ^ Module.finrank ℝ E := by
  rw [HannerIn.faceCount_eq h, finrank_top]

end Intrinsic

/-- **Hanner polytopes have `243` faces in dimension five**: if the centred copy
`P - c` is a Hanner polytope in `E5`, then `s(P) = 3⁵ = 243`. This is the "if" direction of
`kalai_d5_equality`, proved independently of it. -/
theorem faceCount_eq_243_of_hanner (P : Set E5) (c : E5) (h : Hanner ((fun x => x - c) '' P)) :
    faceCount P = 243 := by
  have ht : AffineEquiv.constVAdd ℝ E5 (-c) '' P = -c +ᵥ P := by
    simp only [AffineEquiv.constVAdd_apply, Set.image_vadd]
  rw [image_sub_eq_neg_vadd] at h
  rw [← faceCount_image_affineEquiv (AffineEquiv.constVAdd ℝ E5 (-c)) P, ht, h.faceCount_eq,
    finrank_euclideanSpace_fin]
  norm_num

end KalaiD5
