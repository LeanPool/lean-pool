/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Invariant subspaces for polynomials and exponentials of an operator -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

/-- The linear operator sends the given submodule into itself. -/
def Preserves (A : E →L[ℝ] E) (U : Submodule ℝ E) : Prop :=
  ∀ v ∈ U, A v ∈ U

section
omit [FiniteDimensional ℝ E]

theorem Preserves.adjoin (h : Preserves A U) (k : D.toLinearMap ∈ Algebra.adjoin ℝ
  {A.toLinearMap}) :
    Preserves D U := by
  suffices ∀ L ∈ Algebra.adjoin ℝ {A.toLinearMap}, ∀ v ∈ U, L v ∈ U from this _ k
  intro L l
  induction l using Algebra.adjoin_induction with
  | mem L a =>
    obtain rfl := Set.mem_singleton_iff.mp a
    exact h
  | algebraMap r => exact fun v i => U.smul_mem r i
  | add B C _ _ i j => exact fun v e => U.add_mem (i _ e) (j _ e)
  | mul B C _ _ i j => exact fun v e => i _ (j _ e)

theorem Preserves.polynomial (h : Preserves A U) (k : D ∈ Algebra.adjoin ℝ {A}) :
    Preserves D U := by
  induction k using Algebra.adjoin_induction with
  | mem L a =>
    obtain rfl := Set.mem_singleton_iff.mp a
    exact h
  | algebraMap r => exact fun v i => U.smul_mem r i
  | add B C _ _ i j => exact fun v e => U.add_mem (i _ e) (j _ e)
  | mul B C _ _ i j => exact fun v e => i _ (j _ e)

theorem Preserves.invt (h : Preserves A U) : U ∈ Module.End.invtSubmodule A.toLinearMap :=
  (Module.End.mem_invtSubmodule _).mpr h

end

theorem exp_mem (A : E →L[ℝ] E) (t : ℝ) :
    exp (t • A) ∈ Algebra.adjoin ℝ {A} := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  let : IsScalarTower ℚ ℝ (Op) := IsScalarTower.of_algebraMap_eq fun r => rfl
  exact NormedSpace.exp_mem (R:=ℝ) (s:=Algebra.adjoin ℝ {A})
    (Algebra.adjoin ℝ {A}).toSubmodule.isClosed_of_finiteDimensional
    ((Algebra.adjoin ℝ {A}).smul_mem (Algebra.self_mem_adjoin_singleton ℝ A) t)

theorem Preserves.flow (h : Preserves A U) (t : ℝ) : Preserves (exp (t • A)) U :=
  h.polynomial (exp_mem _ _)

end Rotation
end
end LiYau
