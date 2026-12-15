/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HubbardMoments.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_secondMomentHubbardWeighted :
    HubbardMoments.Spec.SecondMomentHubbardWeighted :=
  _root_.HubbardMoments.secondMomentHubbardWeighted

public theorem problem_schriefferWolffHubbard :
    HubbardMoments.Spec.SchriefferWolffHubbard :=
  _root_.HubbardMoments.schriefferWolffHubbard

public theorem problem_doubledPeierlsPhase :
    HubbardMoments.Spec.DoubledPeierlsPhase :=
  _root_.HubbardMoments.doubledPeierlsPhase

public theorem problem_fourHopPermutations :
    HubbardMoments.Spec.FourHopPermutations :=
  _root_.HubbardMoments.fourHopPermutations
