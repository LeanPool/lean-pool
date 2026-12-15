/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Regular
public import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# Pointwise function space $C_p(X, Y)$

For topological spaces `X` and `Y`, `PointwiseFunctionSpace X Y` is the space of continuous maps
`C(X, Y)` endowed with the topology of pointwise convergence, i.e., the subspace topology induced
from the product space `X → Y`.

This file defines the canonical operator type with its global `TopologicalSpace` instance and
records the basic separation transfer theorems inherited from `Y` through the embedding into
`X → Y` (`T₀`, `T₁`, `T₂`, regular, and completely regular).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Topology TopologicalSpace

universe u v

namespace TopologyByExample

/-- The space `C_p(X, Y)` of continuous functions from `X` to `Y` with the topology of pointwise
convergence. -/
structure PointwiseFunctionSpace (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] : Type (max u v) where
  /-- The underlying continuous map. -/
  toContinuousMap : C(X, Y)

namespace PointwiseFunctionSpace

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Coercion to a raw function `X → Y`. -/
def toFun (f : PointwiseFunctionSpace X Y) : X → Y := f.toContinuousMap

instance : TopologicalSpace (PointwiseFunctionSpace X Y) :=
  TopologicalSpace.induced PointwiseFunctionSpace.toFun Pi.topologicalSpace

/-- The evaluation map `C_p(X, Y) → (X → Y)` is a topological embedding. -/
theorem isEmbedding_toFun : IsEmbedding (PointwiseFunctionSpace.toFun (X := X) (Y := Y)) where
  eq_induced := rfl
  injective := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg PointwiseFunctionSpace.mk (DFunLike.ext' h)

/-- If `Y` is `T₀`, then `C_p(X, Y)` is `T₀`. -/
theorem t0Space (_ : T0Space Y) : T0Space (PointwiseFunctionSpace X Y) :=
  isEmbedding_toFun.t0Space

/-- If `Y` is `T₁`, then `C_p(X, Y)` is `T₁`. -/
theorem t1Space (_ : T1Space Y) : T1Space (PointwiseFunctionSpace X Y) :=
  isEmbedding_toFun.t1Space

/-- If `Y` is Hausdorff, then `C_p(X, Y)` is Hausdorff. -/
theorem t2Space (_ : T2Space Y) : T2Space (PointwiseFunctionSpace X Y) :=
  isEmbedding_toFun.t2Space

/-- If `Y` is regular, then `C_p(X, Y)` is regular. -/
theorem regularSpace (_ : RegularSpace Y) : RegularSpace (PointwiseFunctionSpace X Y) :=
  isEmbedding_toFun.isInducing.regularSpace

/-- If `Y` is completely regular, then `C_p(X, Y)` is completely regular. -/
theorem completelyRegularSpace (_ : CompletelyRegularSpace Y) :
    CompletelyRegularSpace (PointwiseFunctionSpace X Y) :=
  isEmbedding_toFun.isInducing.completelyRegularSpace

end PointwiseFunctionSpace

end TopologyByExample
