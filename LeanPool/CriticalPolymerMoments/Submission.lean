/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CriticalPolymerMoments
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_criticalPolymerMomentLimit :
    ∀ (ϑ : ℝ), Critical2DKPZ.SHF.Flow.PolymerMomentLimit ϑ :=
  _root_.Critical2DKPZ.SHF.Moments.criticalPolymerMomentLimit

public theorem problem_criticalPolymerMovingMomentLimit :
    ∀ (ϑ : ℝ), Critical2DKPZ.SHF.TimeContinuity.PolymerMovingMomentLimit ϑ :=
  _root_.Critical2DKPZ.SHF.Moments.criticalPolymerMovingMomentLimit

public theorem problem_criticalPolymerWordLimits :
    ∀ (ϑ : ℝ) {n : ℕ}, n ≤ 4 → Critical2DKPZ.SHF.Moments.WordLimits ϑ n :=
  _root_.Critical2DKPZ.SHF.Moments.criticalPolymerWordLimits
