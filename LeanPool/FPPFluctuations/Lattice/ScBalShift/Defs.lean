/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs

/-! The two offers and their common infimum from scales.tex, lines 478–482. -/

public section

namespace FPPLattice

open CurvatureVariance

/-- Strip offer including the kernel and penalties attached to the chosen endpoints. -/
@[expose] noncomputable def ScStripFrame.twoOffer (c : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ξ r : ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) (first : Bool) (i j : ℤ) : EReal :=
  let X := c.startHeight μ i - z 0
  let Y := c.endHeight μ N j - z 1
  c.stripKernel μ 0 N ω i j +
    (((if first then φ 0 (X + ξ) else φ 0 (X - ξ) + 2 * ξ * r) + φ 1 Y : ℝ) : EReal)

/-- Minimum of the penalized strip costs over the offer and endpoint heights. -/
@[expose] noncomputable def ScStripFrame.twoMin (c : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ξ r : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ⨅ b : Bool, ⨅ i : ℤ, ⨅ j : ℤ, c.twoOffer μ N φ ξ r ω z b i j

end FPPLattice
