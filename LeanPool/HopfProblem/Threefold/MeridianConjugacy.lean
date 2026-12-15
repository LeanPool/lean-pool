/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.Elliptic.Core6

/-!
# Images of conjugate meridians in an abelian image
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix NNReal Pointwise RealInnerProductSpace UpperHalfPlane

namespace Mathoverflow1973

public theorem SpecialPeriods.EllipticAttachingMeridians.homotopic_conjugate_map_eq {X : Type*}
    [TopologicalSpace X] {b : X} {G : Type*} [Group G] {p q : Path b b} (K : Path b b)
    (h : p.Homotopic (K.trans (q.trans K.symm))) (φ : FundamentalGroup X b →* G)
    (hcomm : ∀ g h : G, Commute g h) :
    φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
  have hclass :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K))⁻¹ *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K) :=
    CategoryTheory.End.ext (Path.Homotopic.Quotient.eq.mpr h)
  rw [hclass, map_mul, map_mul, map_inv]
  exact (hcomm _ _).inv_mul_cancel

end Mathoverflow1973
