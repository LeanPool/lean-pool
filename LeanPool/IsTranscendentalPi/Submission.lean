/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.IsTranscendentalPi.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_IsTranscendentalPi :
    Transcendental ℚ (↑Real.pi : ℂ) :=
  _root_.IsTranscendentalPi

public theorem problem_IsTranscendentalPiReal :
    Transcendental ℚ Real.pi :=
  _root_.IsTranscendentalPiReal
