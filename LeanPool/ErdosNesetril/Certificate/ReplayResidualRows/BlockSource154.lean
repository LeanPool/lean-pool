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
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block154

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.BlockSource154



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block154.terms

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-655767989089 -49 18014465156972545;39081\
    3482601 -49 18014465154875400;804995471581 -50 18014465154875393;-655767989089 -49 18014463009\
    488897;390813482601 -49 18014463005295104;804995471581 -50 18014463005294656"

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p) source =
    rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource154
end
