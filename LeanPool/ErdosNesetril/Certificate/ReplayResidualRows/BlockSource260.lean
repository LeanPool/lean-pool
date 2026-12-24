/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.RunCollect
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block260

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.BlockSource260



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block260.terms

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5831580091649 -50 18014465156972546;3056\
    598255549 -50 18014465154875408;12199457226453 -52 18014465154875394;-5831580091649 -50 180144\
    63009488898;3056598255549 -50 18014463005295616;12199457226453 -52 18014463005294720"

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p) source =
    rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource260
end
