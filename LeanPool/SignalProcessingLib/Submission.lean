/-
Copyright (c) 2027 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SignalProcessingLib
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ctFourierTransform_parseval :
    ∀ {x : SignalProcessingLib.CTSignal ℂ},
      Continuous x →
      MeasureTheory.Integrable x MeasureTheory.volume →
      MeasureTheory.Integrable (SignalProcessingLib.ctFourierTransform x) MeasureTheory.volume →
      ∫ (t : ℝ), ‖x t‖ ^ 2 =
        1 / (2 * Real.pi) * ∫ (ω : ℝ), ‖SignalProcessingLib.ctFourierTransform x ω‖ ^ 2 :=
  SignalProcessingLib.ctFourierTransform_parseval
