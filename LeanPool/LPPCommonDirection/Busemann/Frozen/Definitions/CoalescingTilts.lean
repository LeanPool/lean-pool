/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.InvariantCocycleTilt

/-!
# Coalescing tilts

H consists of deterministic tilts of canonical coalescing generalized Busemann functions.
-/

@[expose] public section
open MeasureTheory LPPDifferentiability

namespace LPP.Busemann

/-- H consists of deterministic tilts of canonical coalescing generalized Busemann
functions. Membership is an existence condition; no cocycle witness is selected.
Strong Existence, accepted source, lines 576–580. -/
def coalescingTilts (μ : Measure ℝ) : Set (ℝ × ℝ) :=
  {h | ∃ B : Lattice → Lattice → Environment → ℝ,
    ∃ hB : IsGeneralizedBusemann (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω) B,
      HasCoalescingRightmostPaths (environmentLaw μ) B ∧
      ∀ᵐ ω ∂environmentLaw μ,
        invariantCocycleTilt (environmentLaw μ)
          (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω) B hB ω = h}

end LPP.Busemann
