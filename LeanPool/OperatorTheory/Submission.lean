/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OperatorTheory.CrouzeixPalenciaSolution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_crouzeix_palencia.{u} :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] (A : E →L[ℂ] E),
      PalomarCrouzeixPalencia.IsKPolynomialSpectralSet A (1 + √2)
        (closure (PalomarCrouzeixPalencia.numericalRange A)) :=
  _root_.PalomarCrouzeixPalencia.crouzeix_palencia
