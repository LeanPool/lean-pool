/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Tactic.NormNum.Parity
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.PeriodFamily.Core5
public import LeanPool.HopfProblem.Foundations.PeriodTorusTypeOneOne

/-!
# An identity for the two columns of a cover
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix NNReal Pointwise RealInnerProductSpace

namespace Mathoverflow1973

private theorem PeriodFamily.Boundary.EllipticCapKernelWang.cover_columns_formula {A : Type*}
    [AddCommGroup A] [Module ℤ A] (e : A ≃ₗ[ℤ] (Fin 2 → ℤ)) (u v a : A) (c d : ℤ)
    (hu : e u = ![1, 0]) (hv : e v = ![c, d]) : d • a = (d * e a 0 - c * e a 1) • u + e a 1 • v :=
  by
  apply e.injective
  rw [map_add, map_zsmul, map_zsmul, map_zsmul, hu, hv]
  ext i
  fin_cases i
  · change d * e a 0 = (d * e a 0 - c * e a 1) * 1 + e a 1 * c
    ring
  · change d * e a 1 = (d * e a 0 - c * e a 1) * 0 + e a 1 * d
    ring

public theorem PeriodFamily.Boundary.EllipticCapKernelWang.map_cover_columns {A B : Type*}
    [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B] (e : A ≃ₗ[ℤ] (Fin 2 → ℤ))
    (L : A →ₗ[ℤ] B) (u v a : A) (c d : ℤ) (hu : e u = ![1, 0]) (hv : e v = ![c, d]) :
    d • L a = (d * e a 0 - c * e a 1) • L u + e a 1 • L v := by
  simpa only [map_add, map_zsmul] using congrArg L (cover_columns_formula e u v a c d hu hv)

end Mathoverflow1973
