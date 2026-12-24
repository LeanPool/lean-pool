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
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block145

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.BlockSource145



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block145.terms

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-6278586476057 -51 22518270944870408;-717\
    3747241357 -51 22518270944870401;6871521508585 -52 22518270942773312;21684087449195 -52 225182\
    70942773249;-6278586476057 -51 22518268797386760;-7173747241357 -51 22518268797386753;68715215\
    08585 -52 22518268795289664;21684087449195 -52 22518268795289601"

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p) source =
    rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource145
end
