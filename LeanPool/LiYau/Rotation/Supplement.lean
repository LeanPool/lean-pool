/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Derivation

/-! # Projecting onto a supplement along an ideal -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

theorem supplement (h : U ⊔ W = ⊤) :
    ∃ P : E →L[ℝ] U, (∀ v ∈ W, P v = 0) ∧ ∀ v, v - P v ∈ W := by
  let L := W.mkQ.comp U.subtype
  have b : Function.Surjective L := by
    intro w
    obtain ⟨v,rfl⟩ := W.mkQ_surjective w
    obtain ⟨x,i,y,j,rfl⟩ := Submodule.mem_sup.mp (show v ∈ U ⊔ W by rw [h];trivial)
    refine ⟨⟨x, i⟩, ?_⟩
    rw [map_add, show W.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero W).mpr j, add_zero]
    rfl
  obtain ⟨R,e⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr b)
  refine ⟨(R.comp W.mkQ).toContinuousLinearMap,fun v j => ?_,fun v => ?_⟩
  · change R (W.mkQ v) = 0
    rw [show W.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero W).mpr j,map_zero]
  exact (Submodule.Quotient.eq W).mp (DFunLike.congr_fun e (W.mkQ v)).symm

omit [FiniteDimensional ℝ E] in
theorem Split.centralizer (h : Split A S D) {T : E →L[ℝ] E} (c : Commute T A) :
    Commute T S := by
  have d : Commute T.toLinearMap A.toLinearMap := by
    change T.toLinearMap * A.toLinearMap = A.toLinearMap * T.toLinearMap
    ext x; exact DFunLike.congr_fun c.eq x
  have a := Algebra.commute_of_mem_adjoin_singleton_of_commute h.polynomial d
  change T * S = S * T
  ext x;exact DFunLike.congr_fun a.eq x

end Rotation
end
end LiYau
