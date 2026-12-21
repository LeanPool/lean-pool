/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.ContinuousMap.Basic

/-! # Smooth feynman kac data -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- Smooth potential and terminal data with bounds for the Feynman–Kac regularity estimates. -/
structure SmoothFeynmanKacData (ι : Type*) [Fintype ι] where
  /-- The potential integrated along the Brownian path. -/
  potential : C(EuclideanSpace ℝ ι, ℝ)
  /-- The logarithm of the terminal factor in the Feynman–Kac weight. -/
  terminalLog : C(EuclideanSpace ℝ ι, ℝ)
  potential_smooth : ContDiff ℝ 2 potential
  terminalLog_smooth : ContDiff ℝ 2 terminalLog
  /-- The constant term in the linear growth bound for the terminal log weight. -/
  growthIntercept : ℝ≥0
  /-- The coefficient of the spatial norm in the terminal log growth bound. -/
  growthRate : ℝ≥0
  terminalLog_growth : ∀ x,
    |terminalLog x| ≤ growthIntercept + growthRate * ∑ i, |x i|
  /-- The common bound used for the potential and the specified spatial derivatives. -/
  derivativeBound : ℝ≥0
  potential_bound : ∀ x, |potential x| ≤ derivativeBound
  potential_fderiv_bound : ∀ x, ‖fderiv ℝ potential x‖ ≤ derivativeBound
  potential_second_bound : ∀ x,
    ‖fderiv ℝ (fderiv ℝ potential) x‖ ≤ derivativeBound
  terminalLog_fderiv_bound : ∀ x, ‖fderiv ℝ terminalLog x‖ ≤ derivativeBound
  terminalLog_second_bound : ∀ x,
    ‖fderiv ℝ (fderiv ℝ terminalLog) x‖ ≤ derivativeBound

end PathLaws

end
