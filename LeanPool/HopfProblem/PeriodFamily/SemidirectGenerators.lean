/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.GroupTheory.SemidirectProduct
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.Pi1.ThreefoldOverlapMappingTorus2
public import LeanPool.HopfProblem.HomologyOfX.ThreefoldHomology2

/-!
# Generators of a semidirect product by a free group
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix NNReal Pointwise RealInnerProductSpace UpperHalfPlane

namespace Mathoverflow1973

public theorem PeriodFamily.freeSemidirect_subgroup_eq_top {N α : Type*} [Group N]
    (φ : FreeGroup α →* MulAut N) (S : Subgroup (N ⋊[φ] FreeGroup α))
    (hN : ∀ n, SemidirectProduct.inl n ∈ S)
    (hG : ∀ a, SemidirectProduct.inr (FreeGroup.of a) ∈ S) : S = ⊤ := by
  have hc :
    (⊤ : Subgroup (FreeGroup α)) ≤
      S.comap (SemidirectProduct.inr : FreeGroup α →* N ⋊[φ] FreeGroup α) := by
    rw [← FreeGroup.closure_range_of α]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, rfl⟩
    exact hG a
  apply top_unique
  intro x _
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact S.mul_mem (hN x.left) (hc (Subgroup.mem_top x.right))

end Mathoverflow1973
