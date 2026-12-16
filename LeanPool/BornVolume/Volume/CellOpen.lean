/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.CellMeasurePos

/-!
# Openness of the cells, and the free moment coordinates of a unit vector

* `replaceMap_image_isOpen`, `apexLin_image_isOpen`: when the determinant is nonzero, the
  images of the open simplex under the vertex-replacement map and the apex map are open.
* `ratioN_momentMap_castSucc`: for a unit `ψ`, the free coordinates of `ratioN (momentMap [ψ])`
  are `‖⟨eᵢ, ψ⟩‖²`.
* `one_sub_sum_ratioN_momentMap`: and one minus their sum is `‖⟨e_M, ψ⟩‖²`.
-/

@[expose] public section

open MeasureTheory Set Matrix Matrix.UnitaryGroup
open scoped ENNReal LinearAlgebra.Projectivization

namespace BornVolume

variable {M : ℕ}

/-! ### Openness of the cells -/

/-- The image of the open simplex under a `det ≠ 0` vertex-replacement map is open. -/
theorem replaceMap_image_isOpen (b : Fin M → ℝ) (i : Fin M)
    (h : LinearMap.det (replaceMap b i) ≠ 0) :
    IsOpen ((replaceMap b i) '' openSimplexFree) :=
  LinearMap.isOpenMap_of_finiteDimensional _
    (LinearMap.equivOfDetNeZero (replaceMap b i) h).surjective _ isOpen_openSimplexFree

/-- The image of the open simplex under the `det ≠ 0` affine apex map is open. -/
theorem apexLin_image_isOpen (b : Fin M → ℝ) (h : LinearMap.det (apexLin b) ≠ 0) :
    IsOpen ((fun x => apexLin b x + b) '' openSimplexFree) := by
  rw [show (fun x => apexLin b x + b) '' openSimplexFree
        = (fun y => y + b) '' (apexLin b '' openSimplexFree) from
      (Set.image_image (fun y : Fin M → ℝ => y + b) (⇑(apexLin b)) openSimplexFree).symm]
  exact (Homeomorph.addRight b).isOpenMap _
    (LinearMap.isOpenMap_of_finiteDimensional _
      (LinearMap.equivOfDetNeZero (apexLin b) h).surjective _ isOpen_openSimplexFree)

/-! ### Free moment coordinates of a unit vector -/

/-- The `k`-th free moment coordinate of `[ψ]` is `‖⟨e_k, ψ⟩‖²`. -/
theorem ratioN_momentMap_castSucc (ψ : EuclideanSpace ℂ (Fin (M + 1))) (hψ0 : ψ ≠ 0)
    (hψ : ‖ψ‖ = 1) (k : Fin M) :
    ratioN (fun j => momentMap (Projectivization.mk ℂ ψ hψ0) j) k
      = ‖inner ℂ (EuclideanSpace.single (Fin.castSucc k) (1 : ℂ)) ψ‖ ^ 2 := by
  simp only [ratioN]
  rw [show (∑ j, momentMap (Projectivization.mk ℂ ψ hψ0) j) = 1 from momentMap_sum_eq_one _,
    div_one, momentMap_mk_eq_inner_sq ψ hψ0 hψ (Fin.castSucc k)]

/-- One minus the sum of the free moment coordinates of `[ψ]` is `‖⟨e_M, ψ⟩‖²`, the last
coordinate. -/
theorem one_sub_sum_ratioN_momentMap (ψ : EuclideanSpace ℂ (Fin (M + 1))) (hψ0 : ψ ≠ 0)
    (hψ : ‖ψ‖ = 1) :
    (1 : ℝ) - ∑ k, ratioN (fun j => momentMap (Projectivization.mk ℂ ψ hψ0) j) k
      = ‖inner ℂ (EuclideanSpace.single (Fin.last M) (1 : ℂ)) ψ‖ ^ 2 := by
  have hsum1 : ∑ j, momentMap (Projectivization.mk ℂ ψ hψ0) j = 1 := momentMap_sum_eq_one _
  rw [Fin.sum_univ_castSucc] at hsum1
  have heq : ∑ k, ratioN (fun j => momentMap (Projectivization.mk ℂ ψ hψ0) j) k
      = ∑ k : Fin M, momentMap (Projectivization.mk ℂ ψ hψ0) (Fin.castSucc k) :=
    Finset.sum_congr rfl (fun k _ => by
      rw [ratioN_momentMap_castSucc ψ hψ0 hψ k, momentMap_mk_eq_inner_sq ψ hψ0 hψ (Fin.castSucc k)])
  rw [heq, momentMap_mk_eq_inner_sq ψ hψ0 hψ (Fin.last M)] at *
  linarith

end BornVolume
