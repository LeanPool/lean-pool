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

structure SmoothFeynmanKacData (ι : Type*) [Fintype ι] where
  potential : C(EuclideanSpace ℝ ι, ℝ)
  terminalLog : C(EuclideanSpace ℝ ι, ℝ)
  potential_smooth : ContDiff ℝ 2 potential
  terminalLog_smooth : ContDiff ℝ 2 terminalLog
  growthIntercept : ℝ≥0
  growthRate : ℝ≥0
  terminalLog_growth : ∀ x,
    |terminalLog x| ≤ growthIntercept + growthRate * ∑ i, |x i|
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
