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
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block122

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.BlockSource122



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block122.terms

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1316676212789 -51 22518270944870408;-282\
    3363694889 -50 22518270944870401;1874907163389 -52 22518270942773312;13703667647151 -52 225182\
    70942773249;-1316676212789 -51 22518268797386760;-2823363694889 -50 22518268797386753;18749071\
    63389 -52 22518268795289664;13703667647151 -52 22518268795289601"

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p) source =
    rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource122
end
