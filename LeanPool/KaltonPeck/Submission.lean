/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KaltonPeck.KaltonPeck
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_noHyperplaneComplexStructure.{u_1} :
    ∀ {Z₂ : Type u_1} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
      [CompleteSpace Z₂] (_hZ₂ : KaltonPeck.RealKaltonPeckPresentation Z₂)
      (H : Submodule ℝ Z₂),
      KaltonPeck.IsHyperplane H → ¬∃ (J : ↥H →L[ℝ] ↥H), KaltonPeck.IsComplexStructure J :=
  _root_.KaltonPeck.noHyperplaneComplexStructure
