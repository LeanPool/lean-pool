/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Continuation: Local Splitting
-/

namespace ExoticFourSphere

namespace Yamabe.Continuation.RationalCohomology

/-- Local continuous sections throughout the base. -/
@[expose] public def HasLocalSections {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] (p
  : E → Y) : Prop :=
  ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : C(U,E), ∀ u : U, p (s u) = u.val

end Yamabe.Continuation.RationalCohomology

end ExoticFourSphere
