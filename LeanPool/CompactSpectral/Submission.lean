/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CompactSpectral.Analysis.InnerProductSpace.RayleighCompact
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_hasEigenvector_iSup_or_iInf_of_isCompactOperator.{u_1, u_2} :
    ∀ {𝕜 : Type u_1} [RCLike 𝕜] {E : Type u_2} [NormedAddCommGroup E]
      [InnerProductSpace 𝕜 E] [CompleteSpace E] [Nontrivial E]
      (T : E →L[𝕜] E),
      IsSelfAdjoint T →
        IsCompactOperator (M₁ := E) (M₂ := E) (⇑T : E → E) →
          (∃ (x : E),
              Module.End.HasEigenvector (↑T : E →ₗ[𝕜] E)
                (↑(⨆ (x : { x : E // x ≠ 0 }), T.rayleighQuotient (↑x : E)) : 𝕜) x) ∨
            ∃ (x : E),
              Module.End.HasEigenvector (↑T : E →ₗ[𝕜] E)
                (↑(⨅ (x : { x : E // x ≠ 0 }), T.rayleighQuotient (↑x : E)) : 𝕜) x :=
  _root_.CompactSelfAdjoint.exists_hasEigenvector_iSup_or_iInf_of_isCompactOperator
