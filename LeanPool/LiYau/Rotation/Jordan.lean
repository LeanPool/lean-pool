/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.AlgebraicTopology.SimplicialObject.Split
public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Semisimple
public import LeanPool.LiYau.Rotation.Algebra

/-! # A commuting semisimple and nilpotent splitting on a normed real space -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

/-- A commuting semisimple and nilpotent decomposition of a linear endomorphism. -/
structure Split (A S D : E →L[ℝ] E) : Prop where
  sum : A = S + D
  commute : Commute S D
  nil : IsNilpotent D
  semi : Module.End.IsSemisimple S.toLinearMap
  polynomial : S.toLinearMap ∈ Algebra.adjoin ℝ {A.toLinearMap}

theorem split (A : E →L[ℝ] E) : ∃ S D, Split A S D := by
  obtain ⟨d,k,s,l,n,b,e⟩ := Module.End.exists_isNilpotent_isSemisimple (f:=A.toLinearMap)
  refine ⟨(LinearMap.toContinuousLinearMap s),(LinearMap.toContinuousLinearMap d),?_,?_,?_,b,l⟩
  · ext v
    exact DFunLike.congr_fun (e.trans (add_comm _ _)) v
  · have c := Algebra.commute_of_mem_adjoin_singleton_of_commute k
      (Algebra.commute_of_mem_adjoin_self l).symm
    exact show (LinearMap.toContinuousLinearMap s) * (LinearMap.toContinuousLinearMap d) =
      (LinearMap.toContinuousLinearMap d) * (LinearMap.toContinuousLinearMap s) from by
        ext u
        exact DFunLike.congr_fun c.eq u
  obtain ⟨m,h⟩ := n
  have i (j : ℕ) (v : E) : ((LinearMap.toContinuousLinearMap d) ^ j) v = (d^j) v := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ,pow_succ]
      exact ih _
  exact ⟨m,by ext v;rw [i,h];rfl⟩

omit [FiniteDimensional ℝ E] in
theorem Split.stable (h : Split A S D) (p : Preserves A U) : Preserves S U ∧ Preserves D U := by
  have s := p.adjoin (D:=S) h.polynomial
  refine ⟨s,fun v j => ?_⟩
  rw [show D = A-S by rw [h.sum];abel]
  exact U.sub_mem (p v j) (s v j)

omit [FiniteDimensional ℝ E] in
theorem Split.compl (h : Split A S D) (p : Preserves S U) :
    ∃ V : Submodule ℝ E, Preserves S V ∧ IsCompl U V := by
  obtain ⟨V,b,c⟩ := Module.End.isSemisimple_iff.mp h.semi _ p.invt
  exact ⟨V,(Module.End.mem_invtSubmodule _).mp b,c⟩

end Rotation
end
end LiYau
