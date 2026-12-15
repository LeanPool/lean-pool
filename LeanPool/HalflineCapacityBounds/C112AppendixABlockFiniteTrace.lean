/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112AppendixABlockLift

/-! Finiteness of the positive trace from the three Hermite blocks. -/

@[expose] public section

open InnerProductSpace ContinuousLinearMap
open scoped ENNReal ComplexOrder

namespace C112

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {H E F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {ι β : Type*} [Fintype β] {η : β → Type*}

theorem finitePositiveTrace_of_lifted_hermite_blocks
    (b : HilbertBasis ι ℂ H) (D : H →L[ℂ] H) (hD : IsSelfAdjoint D)
    (e : β → E →L[ℂ] H) (o : β → F →L[ℂ] H)
    (he : ∀ s, ‖e s‖ ≤ 1) (ho : ∀ s, ‖o s‖ ≤ 1)
    (horth : ∀ s x y, ⟪e s x, o s y⟫ = 0)
    (hcover : (∑ s, ((e s).comp (e s).adjoint + (o s).comp (o s).adjoint)) = 1)
    (U R : β → F →L[ℂ] E) (hU : ∀ s, ‖U s‖ ≤ 1)
    (X : ∀ s, RankOneExpansion (η s) (R s))
    (hdecomp : D = (-(1 / 2 : ℂ)) • (1 + ∑ s, blockOffDiagonal (e s) (o s) (U s + R s))) :
    Hilbert.positiveParticleTrace b D⁺ ≠ ∞ := by
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (positiveTrace_of_lifted_hermite_blocks b D hD e o he ho horth hcover U R hU X hdecomp)


end C112
