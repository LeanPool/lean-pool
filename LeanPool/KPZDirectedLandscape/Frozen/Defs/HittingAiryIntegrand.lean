/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.GridBrownian
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryKernel
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.SideDistance

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The contribution to the Airy integrand of a specified first hit
(landscape.tex lines 695–703, equation (3.11) of the Acta edition of MQR). -/
noncomputable def hittingAiryIntegrand (h : FiniteWedge) (left : Bool)
    (r : Set.Ioi (0 : ℝ)) (x z v : ℝ) (i : h.sites) (w : h.sites → ℝ) : ℝ := by
  classical
  let time := fun i : h.sites => sideDistance left i
  let X := fun j => z + gridBrownian h.sites w j
  exact if 0 ≤ time i ∧ X i ≤ h.height i ∧
        (∀ j : h.sites, 0 ≤ time j → time j < time i → h.height j < X j)
    then airyKernel r (x - time i) (X i) v else 0

end KPZDirectedLandscape

end
