/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BooleanIsoperimetry.ConwayGuyOrderBridge
public import LeanPool.BooleanIsoperimetry.Harper
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_harper_theorem :
    ∀ (n : ℕ) (A : Finset (BooleanIsoperimetry.Cube n)) (k : ℕ),
      A.card = k →
        (BooleanIsoperimetry.neighborhood 1 (BooleanIsoperimetry.simplicialInitSeg n k)).card ≤
          (BooleanIsoperimetry.neighborhood 1 A).card :=
  _root_.BooleanIsoperimetry.harper_theorem

public theorem problem_conwayGuyGapRigidity :
    ∀ {n : ℕ} (candidate : Fin n → ℝ),
      BooleanIsoperimetry.CoherentGap.SatisfiesNormalizedConsecutiveGaps
          (BooleanIsoperimetry.CoherentGap.conwayGuyArithmetic.tower.weights n) candidate →
        ∀ (coordinate : Fin n),
          (↑(BooleanIsoperimetry.CoherentGap.conwayGuyArithmetic.tower.weights n coordinate) :
              ℝ) ≤
            candidate coordinate :=
  _root_.BooleanIsoperimetry.conwayGuyGapRigidity
