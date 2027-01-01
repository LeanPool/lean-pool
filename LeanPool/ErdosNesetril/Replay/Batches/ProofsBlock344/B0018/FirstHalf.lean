/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block344
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock344.B0018 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13280


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 123), ByShape.mark70, ByShape.mark123, ByShape.template150, [
      (EN.Certificate.SharedKeys.v32662,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
      (EN.Certificate.SharedKeys.v39221,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 70), (blockIndex 124), ByShape.mark70, ByShape.mark124, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 125), ByShape.mark70, ByShape.mark125, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32910,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 126), ByShape.mark70, ByShape.mark126, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 127), ByShape.mark70, ByShape.mark127, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 128), ByShape.mark70, ByShape.mark128, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 129), ByShape.mark70, ByShape.mark129, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 130), ByShape.mark70, ByShape.mark130, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 131), ByShape.mark70, ByShape.mark131, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 132), ByShape.mark70, ByShape.mark132, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 133), ByShape.mark70, ByShape.mark133, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 70), (blockIndex 134), ByShape.mark70, ByShape.mark134, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 70), (blockIndex 135), ByShape.mark70, ByShape.mark135, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 70), (blockIndex 136), ByShape.mark70, ByShape.mark136, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 70), (blockIndex 137), ByShape.mark70, ByShape.mark137, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 70), (blockIndex 138), ByShape.mark70, ByShape.mark138, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 139), ByShape.mark70, ByShape.mark139, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 70), (blockIndex 140), ByShape.mark70, ByShape.mark140, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 70), (blockIndex 141), ByShape.mark70, ByShape.mark141, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 142), ByShape.mark70, ByShape.mark142, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 143), ByShape.mark70, ByShape.mark143, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 144), ByShape.mark70, ByShape.mark144, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 145), ByShape.mark70, ByShape.mark145, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 146), ByShape.mark70, ByShape.mark146, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 147), ByShape.mark70, ByShape.mark147, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 148), ByShape.mark70, ByShape.mark148, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 149), ByShape.mark70, ByShape.mark149, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 150), ByShape.mark70, ByShape.mark150, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 151), ByShape.mark70, ByShape.mark151, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 70), (blockIndex 152), ByShape.mark70, ByShape.mark152, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 153), ByShape.mark70, ByShape.mark153, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 70), (blockIndex 154), ByShape.mark70, ByShape.mark154, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13280
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13312


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 155), ByShape.mark70, ByShape.mark155, ByShape.template155, [
      (EN.Certificate.SharedKeys.v28162,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
      (EN.Certificate.SharedKeys.v37115,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 70), (blockIndex 156), ByShape.mark70, ByShape.mark156, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 157), ByShape.mark70, ByShape.mark157, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 70), (blockIndex 158), ByShape.mark70, ByShape.mark158, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 159), ByShape.mark70, ByShape.mark159, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 70), (blockIndex 160), ByShape.mark70, ByShape.mark160, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 161), ByShape.mark70, ByShape.mark161, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 70), (blockIndex 162), ByShape.mark70, ByShape.mark162, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 163), ByShape.mark70, ByShape.mark163, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 70), (blockIndex 164), ByShape.mark70, ByShape.mark164, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 70), (blockIndex 165), ByShape.mark70, ByShape.mark165, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 70), (blockIndex 166), ByShape.mark70, ByShape.mark166, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 70), (blockIndex 167), ByShape.mark70, ByShape.mark167, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 70), (blockIndex 168), ByShape.mark70, ByShape.mark168, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 70), (blockIndex 169), ByShape.mark70, ByShape.mark169, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 70), (blockIndex 170), ByShape.mark70, ByShape.mark170, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 70), (blockIndex 171), ByShape.mark70, ByShape.mark171, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 70), (blockIndex 172), ByShape.mark70, ByShape.mark172, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 70), (blockIndex 173), ByShape.mark70, ByShape.mark173, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 174), ByShape.mark70, ByShape.mark174, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 175), ByShape.mark70, ByShape.mark175, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 176), ByShape.mark70, ByShape.mark176, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 177), ByShape.mark70, ByShape.mark177, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 178), ByShape.mark70, ByShape.mark178, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 179), ByShape.mark70, ByShape.mark179, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 180), ByShape.mark70, ByShape.mark180, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 181), ByShape.mark70, ByShape.mark181, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 182), ByShape.mark70, ByShape.mark182, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 183), ByShape.mark70, ByShape.mark183, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 184), ByShape.mark70, ByShape.mark184, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 185), ByShape.mark70, ByShape.mark185, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 186), ByShape.mark70, ByShape.mark186, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13312
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13344


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 187), ByShape.mark70, ByShape.mark187, ByShape.template158, [
      (EN.Certificate.SharedKeys.v32991,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
      (EN.Certificate.SharedKeys.v39655,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 188), ByShape.mark70, ByShape.mark188, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 189), ByShape.mark70, ByShape.mark189, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 190), ByShape.mark70, ByShape.mark190, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 70), (blockIndex 191), ByShape.mark70, ByShape.mark191, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 70), (blockIndex 192), ByShape.mark70, ByShape.mark192, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 70), (blockIndex 193), ByShape.mark70, ByShape.mark193, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 70), (blockIndex 194), ByShape.mark70, ByShape.mark194, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29404,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 70), (blockIndex 195), ByShape.mark70, ByShape.mark195, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 70), (blockIndex 196), ByShape.mark70, ByShape.mark196, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 70), (blockIndex 197), ByShape.mark70, ByShape.mark197, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 70), (blockIndex 198), ByShape.mark70, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 70), (blockIndex 199), ByShape.mark70, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 70), (blockIndex 200), ByShape.mark70, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 70), (blockIndex 201), ByShape.mark70, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 70), (blockIndex 202), ByShape.mark70, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 70), (blockIndex 203), ByShape.mark70, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 70), (blockIndex 204), ByShape.mark70, ByShape.mark204, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 70), (blockIndex 205), ByShape.mark70, ByShape.mark205, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 70), (blockIndex 206), ByShape.mark70, ByShape.mark206, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 70), (blockIndex 207), ByShape.mark70, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 70), (blockIndex 208), ByShape.mark70, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 70), (blockIndex 209), ByShape.mark70, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 70), (blockIndex 210), ByShape.mark70, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 70), (blockIndex 211), ByShape.mark70, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 70), (blockIndex 212), ByShape.mark70, ByShape.mark212, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 70), (blockIndex 213), ByShape.mark70, ByShape.mark213, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 70), (blockIndex 214), ByShape.mark70, ByShape.mark214, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 70), (blockIndex 215), ByShape.mark70, ByShape.mark215, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 70), (blockIndex 216), ByShape.mark70, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 70), (blockIndex 217), ByShape.mark70, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 70), (blockIndex 218), ByShape.mark70, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13344
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13376


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 219), ByShape.mark70, ByShape.mark219, ByShape.template165, [
      (EN.Certificate.SharedKeys.v34211,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
      (EN.Certificate.SharedKeys.v40204,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 70), (blockIndex 220), ByShape.mark70, ByShape.mark220, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 70), (blockIndex 221), ByShape.mark70, ByShape.mark221, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 70), (blockIndex 222), ByShape.mark70, ByShape.mark222, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 70), (blockIndex 223), ByShape.mark70, ByShape.mark223, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 70), (blockIndex 224), ByShape.mark70, ByShape.mark224, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 70), (blockIndex 225), ByShape.mark70, ByShape.mark225, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 70), (blockIndex 226), ByShape.mark70, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 70), (blockIndex 227), ByShape.mark70, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 70), (blockIndex 228), ByShape.mark70, ByShape.mark228, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 70), (blockIndex 229), ByShape.mark70, ByShape.mark229, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 70), (blockIndex 230), ByShape.mark70, ByShape.mark230, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 70), (blockIndex 231), ByShape.mark70, ByShape.mark231, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 70), (blockIndex 232), ByShape.mark70, ByShape.mark232, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 70), (blockIndex 233), ByShape.mark70, ByShape.mark233, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 70), (blockIndex 234), ByShape.mark70, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 235), ByShape.mark70, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 236), ByShape.mark70, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 237), ByShape.mark70, ByShape.mark237, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 238), ByShape.mark70, ByShape.mark238, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 239), ByShape.mark70, ByShape.mark239, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 240), ByShape.mark70, ByShape.mark240, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 241), ByShape.mark70, ByShape.mark241, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 242), ByShape.mark70, ByShape.mark242, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 243), ByShape.mark70, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 70), (blockIndex 244), ByShape.mark70, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 70), (blockIndex 245), ByShape.mark70, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 70), (blockIndex 246), ByShape.mark70, ByShape.mark246, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 70), (blockIndex 247), ByShape.mark70, ByShape.mark247, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 70), (blockIndex 248), ByShape.mark70, ByShape.mark248, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 70), (blockIndex 249), ByShape.mark70, ByShape.mark249, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 70), (blockIndex 250), ByShape.mark70, ByShape.mark250, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13376
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13408


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 251), ByShape.mark70, ByShape.mark251, ByShape.template168, [
      (EN.Certificate.SharedKeys.v41155,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
      (EN.Certificate.SharedKeys.v42361,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 70), (blockIndex 252), ByShape.mark70, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 70), (blockIndex 253), ByShape.mark70, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 70), (blockIndex 254), ByShape.mark70, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 70), (blockIndex 255), ByShape.mark70, ByShape.mark255, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 70), (blockIndex 256), ByShape.mark70, ByShape.mark256, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 70), (blockIndex 257), ByShape.mark70, ByShape.mark257, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 70), (blockIndex 258), ByShape.mark70, ByShape.mark258, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 70), (blockIndex 259), ByShape.mark70, ByShape.mark259, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 70), (blockIndex 260), ByShape.mark70, ByShape.mark260, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 70), (blockIndex 261), ByShape.mark70, ByShape.mark261, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 70), (blockIndex 262), ByShape.mark70, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 263), ByShape.mark70, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 264), ByShape.mark70, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 265), ByShape.mark70, ByShape.mark265, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 266), ByShape.mark70, ByShape.mark266, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 267), ByShape.mark70, ByShape.mark267, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 268), ByShape.mark70, ByShape.mark268, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 70), (blockIndex 269), ByShape.mark70, ByShape.mark269, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 70), (blockIndex 270), ByShape.mark70, ByShape.mark270, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 70), (blockIndex 271), ByShape.mark70, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 70), (blockIndex 272), ByShape.mark70, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 70), (blockIndex 273), ByShape.mark70, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 70), (blockIndex 274), ByShape.mark70, ByShape.mark274, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 70), (blockIndex 275), ByShape.mark70, ByShape.mark275, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 70), (blockIndex 276), ByShape.mark70, ByShape.mark276, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 70), (blockIndex 277), ByShape.mark70, ByShape.mark277, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 70), (blockIndex 278), ByShape.mark70, ByShape.mark278, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 70), (blockIndex 279), ByShape.mark70, ByShape.mark279, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 70), (blockIndex 280), ByShape.mark70, ByShape.mark280, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 70), (blockIndex 281), ByShape.mark70, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 282), ByShape.mark70, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13408
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1344


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 133), ByShape.mark7, ByShape.mark133, ByShape.template174, [
      (EN.Certificate.SharedKeys.v22916,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
      (EN.Certificate.SharedKeys.v29203,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 134), ByShape.mark7, ByShape.mark134, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 135), ByShape.mark7, ByShape.mark135, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), ByShape.mark7, ByShape.mark136, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 137), ByShape.mark7, ByShape.mark137, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 138), ByShape.mark7, ByShape.mark138, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 139), ByShape.mark7, ByShape.mark139, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 140), ByShape.mark7, ByShape.mark140, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 141), ByShape.mark7, ByShape.mark141, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), ByShape.mark7, ByShape.mark142, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 143), ByShape.mark7, ByShape.mark143, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 144), ByShape.mark7, ByShape.mark144, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), ByShape.mark7, ByShape.mark145, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), ByShape.mark7, ByShape.mark146, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 147), ByShape.mark7, ByShape.mark147, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 148), ByShape.mark7, ByShape.mark148, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), ByShape.mark7, ByShape.mark149, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 150), ByShape.mark7, ByShape.mark150, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 151), ByShape.mark7, ByShape.mark151, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 7), (blockIndex 152), ByShape.mark7, ByShape.mark152, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 153), ByShape.mark7, ByShape.mark153, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 7), (blockIndex 154), ByShape.mark7, ByShape.mark154, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 155), ByShape.mark7, ByShape.mark155, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 7), (blockIndex 156), ByShape.mark7, ByShape.mark156, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 157), ByShape.mark7, ByShape.mark157, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 7), (blockIndex 158), ByShape.mark7, ByShape.mark158, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 159), ByShape.mark7, ByShape.mark159, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 7), (blockIndex 160), ByShape.mark7, ByShape.mark160, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 161), ByShape.mark7, ByShape.mark161, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 7), (blockIndex 162), ByShape.mark7, ByShape.mark162, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 163), ByShape.mark7, ByShape.mark163, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 7), (blockIndex 164), ByShape.mark7, ByShape.mark164, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1344
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13440


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 283), ByShape.mark70, ByShape.mark283, ByShape.template172, [
      (EN.Certificate.SharedKeys.v41933,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
      (EN.Certificate.SharedKeys.v42638,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 284), ByShape.mark70, ByShape.mark284, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 285), ByShape.mark70, ByShape.mark285, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 286), ByShape.mark70, ByShape.mark286, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 287), ByShape.mark70, ByShape.mark287, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 288), ByShape.mark70, ByShape.mark288, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 289), ByShape.mark70, ByShape.mark289, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 290), ByShape.mark70, ByShape.mark290, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 70), (blockIndex 291), ByShape.mark70, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 292), ByShape.mark70, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 293), ByShape.mark70, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 294), ByShape.mark70, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 295), ByShape.mark70, ByShape.mark295, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 296), ByShape.mark70, ByShape.mark296, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 297), ByShape.mark70, ByShape.mark297, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 298), ByShape.mark70, ByShape.mark298, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 299), ByShape.mark70, ByShape.mark299, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 300), ByShape.mark70, ByShape.mark300, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 301), ByShape.mark70, ByShape.mark301, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 71), ByShape.mark71, ByShape.mark71, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 71), (blockIndex 72), ByShape.mark71, ByShape.mark72, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 71), (blockIndex 73), ByShape.mark71, ByShape.mark73, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 71), (blockIndex 74), ByShape.mark71, ByShape.mark74, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 71), (blockIndex 75), ByShape.mark71, ByShape.mark75, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 71), (blockIndex 76), ByShape.mark71, ByShape.mark76, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 71), (blockIndex 77), ByShape.mark71, ByShape.mark77, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 71), (blockIndex 78), ByShape.mark71, ByShape.mark78, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 79), ByShape.mark71, ByShape.mark79, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 71), (blockIndex 80), ByShape.mark71, ByShape.mark80, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 81), ByShape.mark71, ByShape.mark81, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 71), (blockIndex 82), ByShape.mark71, ByShape.mark82, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 83), ByShape.mark71, ByShape.mark83, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13440
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13472


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 84), ByShape.mark71, ByShape.mark84, ByShape.template145, [
      (EN.Certificate.SharedKeys.v10588,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 85), ByShape.mark71, ByShape.mark85, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 71), (blockIndex 86), ByShape.mark71, ByShape.mark86, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 87), ByShape.mark71, ByShape.mark87, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 71), (blockIndex 88), ByShape.mark71, ByShape.mark88, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 89), ByShape.mark71, ByShape.mark89, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 71), (blockIndex 90), ByShape.mark71, ByShape.mark90, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 71), (blockIndex 91), ByShape.mark71, ByShape.mark91, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 71), (blockIndex 92), ByShape.mark71, ByShape.mark92, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 71), (blockIndex 93), ByShape.mark71, ByShape.mark93, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 71), (blockIndex 94), ByShape.mark71, ByShape.mark94, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 71), (blockIndex 95), ByShape.mark71, ByShape.mark95, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 71), (blockIndex 96), ByShape.mark71, ByShape.mark96, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 71), (blockIndex 97), ByShape.mark71, ByShape.mark97, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 71), (blockIndex 98), ByShape.mark71, ByShape.mark98, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 71), (blockIndex 99), ByShape.mark71, ByShape.mark99, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 71), (blockIndex 100), ByShape.mark71, ByShape.mark100, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 71), (blockIndex 101), ByShape.mark71, ByShape.mark101, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 71), (blockIndex 102), ByShape.mark71, ByShape.mark102, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 71), (blockIndex 103), ByShape.mark71, ByShape.mark103, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 71), (blockIndex 104), ByShape.mark71, ByShape.mark104, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 71), (blockIndex 105), ByShape.mark71, ByShape.mark105, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 71), (blockIndex 106), ByShape.mark71, ByShape.mark106, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 71), (blockIndex 107), ByShape.mark71, ByShape.mark107, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 71), (blockIndex 108), ByShape.mark71, ByShape.mark108, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 71), (blockIndex 109), ByShape.mark71, ByShape.mark109, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 71), (blockIndex 110), ByShape.mark71, ByShape.mark110, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 71), (blockIndex 111), ByShape.mark71, ByShape.mark111, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 71), (blockIndex 112), ByShape.mark71, ByShape.mark112, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 71), (blockIndex 113), ByShape.mark71, ByShape.mark113, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 71), (blockIndex 114), ByShape.mark71, ByShape.mark114, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 71), (blockIndex 115), ByShape.mark71, ByShape.mark115, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13472
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13504


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 116), ByShape.mark71, ByShape.mark116, ByShape.template150, [
      (EN.Certificate.SharedKeys.v32645,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
      (EN.Certificate.SharedKeys.v39192,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 71), (blockIndex 117), ByShape.mark71, ByShape.mark117, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 71), (blockIndex 118), ByShape.mark71, ByShape.mark118, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 71), (blockIndex 119), ByShape.mark71, ByShape.mark119, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 71), (blockIndex 120), ByShape.mark71, ByShape.mark120, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 71), (blockIndex 121), ByShape.mark71, ByShape.mark121, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 71), (blockIndex 122), ByShape.mark71, ByShape.mark122, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 71), (blockIndex 123), ByShape.mark71, ByShape.mark123, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 71), (blockIndex 124), ByShape.mark71, ByShape.mark124, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32903,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 71), (blockIndex 125), ByShape.mark71, ByShape.mark125, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 71), (blockIndex 126), ByShape.mark71, ByShape.mark126, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 71), (blockIndex 127), ByShape.mark71, ByShape.mark127, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 71), (blockIndex 128), ByShape.mark71, ByShape.mark128, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 71), (blockIndex 129), ByShape.mark71, ByShape.mark129, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 71), (blockIndex 130), ByShape.mark71, ByShape.mark130, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 71), (blockIndex 131), ByShape.mark71, ByShape.mark131, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 71), (blockIndex 132), ByShape.mark71, ByShape.mark132, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 71), (blockIndex 133), ByShape.mark71, ByShape.mark133, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 71), (blockIndex 134), ByShape.mark71, ByShape.mark134, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 71), (blockIndex 135), ByShape.mark71, ByShape.mark135, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 71), (blockIndex 136), ByShape.mark71, ByShape.mark136, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 71), (blockIndex 137), ByShape.mark71, ByShape.mark137, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 71), (blockIndex 138), ByShape.mark71, ByShape.mark138, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 71), (blockIndex 139), ByShape.mark71, ByShape.mark139, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 71), (blockIndex 140), ByShape.mark71, ByShape.mark140, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 71), (blockIndex 141), ByShape.mark71, ByShape.mark141, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 71), (blockIndex 142), ByShape.mark71, ByShape.mark142, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 71), (blockIndex 143), ByShape.mark71, ByShape.mark143, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 71), (blockIndex 144), ByShape.mark71, ByShape.mark144, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 71), (blockIndex 145), ByShape.mark71, ByShape.mark145, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 71), (blockIndex 146), ByShape.mark71, ByShape.mark146, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 71), (blockIndex 147), ByShape.mark71, ByShape.mark147, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13504
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13536


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 148), ByShape.mark71, ByShape.mark148, ByShape.template153, [
      (EN.Certificate.SharedKeys.v34152,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
      (EN.Certificate.SharedKeys.v40146,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 71), (blockIndex 149), ByShape.mark71, ByShape.mark149, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 71), (blockIndex 150), ByShape.mark71, ByShape.mark150, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 71), (blockIndex 151), ByShape.mark71, ByShape.mark151, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 71), (blockIndex 152), ByShape.mark71, ByShape.mark152, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 153), ByShape.mark71, ByShape.mark153, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 71), (blockIndex 154), ByShape.mark71, ByShape.mark154, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 155), ByShape.mark71, ByShape.mark155, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 71), (blockIndex 156), ByShape.mark71, ByShape.mark156, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 157), ByShape.mark71, ByShape.mark157, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 71), (blockIndex 158), ByShape.mark71, ByShape.mark158, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 159), ByShape.mark71, ByShape.mark159, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 71), (blockIndex 160), ByShape.mark71, ByShape.mark160, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 161), ByShape.mark71, ByShape.mark161, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 71), (blockIndex 162), ByShape.mark71, ByShape.mark162, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 71), (blockIndex 163), ByShape.mark71, ByShape.mark163, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 71), (blockIndex 164), ByShape.mark71, ByShape.mark164, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 71), (blockIndex 165), ByShape.mark71, ByShape.mark165, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 71), (blockIndex 166), ByShape.mark71, ByShape.mark166, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 71), (blockIndex 167), ByShape.mark71, ByShape.mark167, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 71), (blockIndex 168), ByShape.mark71, ByShape.mark168, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 71), (blockIndex 169), ByShape.mark71, ByShape.mark169, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 71), (blockIndex 170), ByShape.mark71, ByShape.mark170, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 71), (blockIndex 171), ByShape.mark71, ByShape.mark171, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 71), (blockIndex 172), ByShape.mark71, ByShape.mark172, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 71), (blockIndex 173), ByShape.mark71, ByShape.mark173, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 71), (blockIndex 174), ByShape.mark71, ByShape.mark174, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 71), (blockIndex 175), ByShape.mark71, ByShape.mark175, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 71), (blockIndex 176), ByShape.mark71, ByShape.mark176, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 71), (blockIndex 177), ByShape.mark71, ByShape.mark177, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 71), (blockIndex 178), ByShape.mark71, ByShape.mark178, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 71), (blockIndex 179), ByShape.mark71, ByShape.mark179, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13536
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13568


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 180), ByShape.mark71, ByShape.mark180, ByShape.template157, [
      (EN.Certificate.SharedKeys.v32728,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
      (EN.Certificate.SharedKeys.v39299,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 71), (blockIndex 181), ByShape.mark71, ByShape.mark181, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 71), (blockIndex 182), ByShape.mark71, ByShape.mark182, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 71), (blockIndex 183), ByShape.mark71, ByShape.mark183, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 71), (blockIndex 184), ByShape.mark71, ByShape.mark184, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 71), (blockIndex 185), ByShape.mark71, ByShape.mark185, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 71), (blockIndex 186), ByShape.mark71, ByShape.mark186, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 71), (blockIndex 187), ByShape.mark71, ByShape.mark187, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 71), (blockIndex 188), ByShape.mark71, ByShape.mark188, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 71), (blockIndex 189), ByShape.mark71, ByShape.mark189, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 71), (blockIndex 190), ByShape.mark71, ByShape.mark190, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 71), (blockIndex 191), ByShape.mark71, ByShape.mark191, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 71), (blockIndex 192), ByShape.mark71, ByShape.mark192, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 71), (blockIndex 193), ByShape.mark71, ByShape.mark193, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 71), (blockIndex 194), ByShape.mark71, ByShape.mark194, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 71), (blockIndex 195), ByShape.mark71, ByShape.mark195, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 71), (blockIndex 196), ByShape.mark71, ByShape.mark196, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 71), (blockIndex 197), ByShape.mark71, ByShape.mark197, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 71), (blockIndex 198), ByShape.mark71, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 71), (blockIndex 199), ByShape.mark71, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 71), (blockIndex 200), ByShape.mark71, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 71), (blockIndex 201), ByShape.mark71, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 71), (blockIndex 202), ByShape.mark71, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 71), (blockIndex 203), ByShape.mark71, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 71), (blockIndex 204), ByShape.mark71, ByShape.mark204, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 71), (blockIndex 205), ByShape.mark71, ByShape.mark205, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 71), (blockIndex 206), ByShape.mark71, ByShape.mark206, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 71), (blockIndex 207), ByShape.mark71, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 71), (blockIndex 208), ByShape.mark71, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 71), (blockIndex 209), ByShape.mark71, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 71), (blockIndex 210), ByShape.mark71, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 71), (blockIndex 211), ByShape.mark71, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13568
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13600


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 212), ByShape.mark71, ByShape.mark212, ByShape.template164, [
      (EN.Certificate.SharedKeys.v33950,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
      (EN.Certificate.SharedKeys.v40035,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 71), (blockIndex 213), ByShape.mark71, ByShape.mark213, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 71), (blockIndex 214), ByShape.mark71, ByShape.mark214, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 71), (blockIndex 215), ByShape.mark71, ByShape.mark215, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 71), (blockIndex 216), ByShape.mark71, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 71), (blockIndex 217), ByShape.mark71, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 71), (blockIndex 218), ByShape.mark71, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 71), (blockIndex 219), ByShape.mark71, ByShape.mark219, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 71), (blockIndex 220), ByShape.mark71, ByShape.mark220, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 71), (blockIndex 221), ByShape.mark71, ByShape.mark221, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 71), (blockIndex 222), ByShape.mark71, ByShape.mark222, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 71), (blockIndex 223), ByShape.mark71, ByShape.mark223, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 71), (blockIndex 224), ByShape.mark71, ByShape.mark224, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 71), (blockIndex 225), ByShape.mark71, ByShape.mark225, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 71), (blockIndex 226), ByShape.mark71, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 71), (blockIndex 227), ByShape.mark71, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 71), (blockIndex 228), ByShape.mark71, ByShape.mark228, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 71), (blockIndex 229), ByShape.mark71, ByShape.mark229, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 71), (blockIndex 230), ByShape.mark71, ByShape.mark230, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 71), (blockIndex 231), ByShape.mark71, ByShape.mark231, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 71), (blockIndex 232), ByShape.mark71, ByShape.mark232, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 71), (blockIndex 233), ByShape.mark71, ByShape.mark233, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 71), (blockIndex 234), ByShape.mark71, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 235), ByShape.mark71, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 236), ByShape.mark71, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 237), ByShape.mark71, ByShape.mark237, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 238), ByShape.mark71, ByShape.mark238, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 239), ByShape.mark71, ByShape.mark239, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 240), ByShape.mark71, ByShape.mark240, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 241), ByShape.mark71, ByShape.mark241, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 242), ByShape.mark71, ByShape.mark242, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 243), ByShape.mark71, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13600
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13632


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 244), ByShape.mark71, ByShape.mark244, ByShape.template168, [
      (EN.Certificate.SharedKeys.v41151,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
      (EN.Certificate.SharedKeys.v42359,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 71), (blockIndex 245), ByShape.mark71, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 71), (blockIndex 246), ByShape.mark71, ByShape.mark246, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 71), (blockIndex 247), ByShape.mark71, ByShape.mark247, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 71), (blockIndex 248), ByShape.mark71, ByShape.mark248, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 71), (blockIndex 249), ByShape.mark71, ByShape.mark249, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 71), (blockIndex 250), ByShape.mark71, ByShape.mark250, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 71), (blockIndex 251), ByShape.mark71, ByShape.mark251, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 71), (blockIndex 252), ByShape.mark71, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 71), (blockIndex 253), ByShape.mark71, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 71), (blockIndex 254), ByShape.mark71, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 71), (blockIndex 255), ByShape.mark71, ByShape.mark255, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 71), (blockIndex 256), ByShape.mark71, ByShape.mark256, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 71), (blockIndex 257), ByShape.mark71, ByShape.mark257, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 71), (blockIndex 258), ByShape.mark71, ByShape.mark258, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 71), (blockIndex 259), ByShape.mark71, ByShape.mark259, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 71), (blockIndex 260), ByShape.mark71, ByShape.mark260, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 71), (blockIndex 261), ByShape.mark71, ByShape.mark261, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 71), (blockIndex 262), ByShape.mark71, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 71), (blockIndex 263), ByShape.mark71, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 71), (blockIndex 264), ByShape.mark71, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 71), (blockIndex 265), ByShape.mark71, ByShape.mark265, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 71), (blockIndex 266), ByShape.mark71, ByShape.mark266, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 71), (blockIndex 267), ByShape.mark71, ByShape.mark267, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 71), (blockIndex 268), ByShape.mark71, ByShape.mark268, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 71), (blockIndex 269), ByShape.mark71, ByShape.mark269, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 71), (blockIndex 270), ByShape.mark71, ByShape.mark270, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 71), (blockIndex 271), ByShape.mark71, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 71), (blockIndex 272), ByShape.mark71, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 71), (blockIndex 273), ByShape.mark71, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 71), (blockIndex 274), ByShape.mark71, ByShape.mark274, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 71), (blockIndex 275), ByShape.mark71, ByShape.mark275, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13632
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13664


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 276), ByShape.mark71, ByShape.mark276, ByShape.template171, [
      (EN.Certificate.SharedKeys.v41372,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
      (EN.Certificate.SharedKeys.v42543,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 71), (blockIndex 277), ByShape.mark71, ByShape.mark277, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 71), (blockIndex 278), ByShape.mark71, ByShape.mark278, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 71), (blockIndex 279), ByShape.mark71, ByShape.mark279, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 71), (blockIndex 280), ByShape.mark71, ByShape.mark280, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 71), (blockIndex 281), ByShape.mark71, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 282), ByShape.mark71, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 283), ByShape.mark71, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 284), ByShape.mark71, ByShape.mark284, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 285), ByShape.mark71, ByShape.mark285, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 286), ByShape.mark71, ByShape.mark286, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 287), ByShape.mark71, ByShape.mark287, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 288), ByShape.mark71, ByShape.mark288, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 289), ByShape.mark71, ByShape.mark289, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 290), ByShape.mark71, ByShape.mark290, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 71), (blockIndex 291), ByShape.mark71, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 292), ByShape.mark71, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 293), ByShape.mark71, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 294), ByShape.mark71, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 295), ByShape.mark71, ByShape.mark295, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 296), ByShape.mark71, ByShape.mark296, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 297), ByShape.mark71, ByShape.mark297, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 298), ByShape.mark71, ByShape.mark298, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 299), ByShape.mark71, ByShape.mark299, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 300), ByShape.mark71, ByShape.mark300, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 71), (blockIndex 301), ByShape.mark71, ByShape.mark301, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), ByShape.mark72, ByShape.mark72, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 72), (blockIndex 73), ByShape.mark72, ByShape.mark73, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 72), (blockIndex 74), ByShape.mark72, ByShape.mark74, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 72), (blockIndex 75), ByShape.mark72, ByShape.mark75, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 72), (blockIndex 76), ByShape.mark72, ByShape.mark76, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 72), (blockIndex 77), ByShape.mark72, ByShape.mark77, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13664
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13696


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 78), ByShape.mark72, ByShape.mark78, ByShape.template145, [
      (EN.Certificate.SharedKeys.v10420,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 79), ByShape.mark72, ByShape.mark79, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 72), (blockIndex 80), ByShape.mark72, ByShape.mark80, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 81), ByShape.mark72, ByShape.mark81, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 72), (blockIndex 82), ByShape.mark72, ByShape.mark82, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 83), ByShape.mark72, ByShape.mark83, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 72), (blockIndex 84), ByShape.mark72, ByShape.mark84, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 85), ByShape.mark72, ByShape.mark85, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 72), (blockIndex 86), ByShape.mark72, ByShape.mark86, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 87), ByShape.mark72, ByShape.mark87, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 72), (blockIndex 88), ByShape.mark72, ByShape.mark88, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 89), ByShape.mark72, ByShape.mark89, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 72), (blockIndex 90), ByShape.mark72, ByShape.mark90, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 72), (blockIndex 91), ByShape.mark72, ByShape.mark91, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 72), (blockIndex 92), ByShape.mark72, ByShape.mark92, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 72), (blockIndex 93), ByShape.mark72, ByShape.mark93, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 72), (blockIndex 94), ByShape.mark72, ByShape.mark94, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 72), (blockIndex 95), ByShape.mark72, ByShape.mark95, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 72), (blockIndex 96), ByShape.mark72, ByShape.mark96, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 72), (blockIndex 97), ByShape.mark72, ByShape.mark97, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 72), (blockIndex 98), ByShape.mark72, ByShape.mark98, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 72), (blockIndex 99), ByShape.mark72, ByShape.mark99, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 72), (blockIndex 100), ByShape.mark72, ByShape.mark100, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 72), (blockIndex 101), ByShape.mark72, ByShape.mark101, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 72), (blockIndex 102), ByShape.mark72, ByShape.mark102, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 72), (blockIndex 103), ByShape.mark72, ByShape.mark103, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 72), (blockIndex 104), ByShape.mark72, ByShape.mark104, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 72), (blockIndex 105), ByShape.mark72, ByShape.mark105, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 72), (blockIndex 106), ByShape.mark72, ByShape.mark106, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 72), (blockIndex 107), ByShape.mark72, ByShape.mark107, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 108), ByShape.mark72, ByShape.mark108, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 109), ByShape.mark72, ByShape.mark109, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13696
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13728


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 110), ByShape.mark72, ByShape.mark110, ByShape.template149, [
      (EN.Certificate.SharedKeys.v30043,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
      (EN.Certificate.SharedKeys.v37654,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 111), ByShape.mark72, ByShape.mark111, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 112), ByShape.mark72, ByShape.mark112, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 113), ByShape.mark72, ByShape.mark113, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 114), ByShape.mark72, ByShape.mark114, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 115), ByShape.mark72, ByShape.mark115, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 116), ByShape.mark72, ByShape.mark116, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 72), (blockIndex 117), ByShape.mark72, ByShape.mark117, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 72), (blockIndex 118), ByShape.mark72, ByShape.mark118, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 72), (blockIndex 119), ByShape.mark72, ByShape.mark119, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 72), (blockIndex 120), ByShape.mark72, ByShape.mark120, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 72), (blockIndex 121), ByShape.mark72, ByShape.mark121, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 72), (blockIndex 122), ByShape.mark72, ByShape.mark122, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 72), (blockIndex 123), ByShape.mark72, ByShape.mark123, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 72), (blockIndex 124), ByShape.mark72, ByShape.mark124, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32902,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 72), (blockIndex 125), ByShape.mark72, ByShape.mark125, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 72), (blockIndex 126), ByShape.mark72, ByShape.mark126, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 72), (blockIndex 127), ByShape.mark72, ByShape.mark127, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 72), (blockIndex 128), ByShape.mark72, ByShape.mark128, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 72), (blockIndex 129), ByShape.mark72, ByShape.mark129, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 72), (blockIndex 130), ByShape.mark72, ByShape.mark130, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 72), (blockIndex 131), ByShape.mark72, ByShape.mark131, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 72), (blockIndex 132), ByShape.mark72, ByShape.mark132, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 72), (blockIndex 133), ByShape.mark72, ByShape.mark133, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 72), (blockIndex 134), ByShape.mark72, ByShape.mark134, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 72), (blockIndex 135), ByShape.mark72, ByShape.mark135, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 72), (blockIndex 136), ByShape.mark72, ByShape.mark136, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 72), (blockIndex 137), ByShape.mark72, ByShape.mark137, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 72), (blockIndex 138), ByShape.mark72, ByShape.mark138, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 139), ByShape.mark72, ByShape.mark139, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 72), (blockIndex 140), ByShape.mark72, ByShape.mark140, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 72), (blockIndex 141), ByShape.mark72, ByShape.mark141, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13728
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1376


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 165), ByShape.mark7, ByShape.mark165, ByShape.template178, [
      (EN.Certificate.SharedKeys.v18307,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
      (EN.Certificate.SharedKeys.v27645,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 7), (blockIndex 166), ByShape.mark7, ByShape.mark166, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 7), (blockIndex 167), ByShape.mark7, ByShape.mark167, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 7), (blockIndex 168), ByShape.mark7, ByShape.mark168, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 7), (blockIndex 169), ByShape.mark7, ByShape.mark169, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 7), (blockIndex 170), ByShape.mark7, ByShape.mark170, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 7), (blockIndex 171), ByShape.mark7, ByShape.mark171, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 7), (blockIndex 172), ByShape.mark7, ByShape.mark172, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 7), (blockIndex 173), ByShape.mark7, ByShape.mark173, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 7), (blockIndex 174), ByShape.mark7, ByShape.mark174, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 7), (blockIndex 175), ByShape.mark7, ByShape.mark175, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 7), (blockIndex 176), ByShape.mark7, ByShape.mark176, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 7), (blockIndex 177), ByShape.mark7, ByShape.mark177, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 7), (blockIndex 178), ByShape.mark7, ByShape.mark178, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 7), (blockIndex 179), ByShape.mark7, ByShape.mark179, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 7), (blockIndex 180), ByShape.mark7, ByShape.mark180, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 7), (blockIndex 181), ByShape.mark7, ByShape.mark181, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 7), (blockIndex 182), ByShape.mark7, ByShape.mark182, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 7), (blockIndex 183), ByShape.mark7, ByShape.mark183, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 7), (blockIndex 184), ByShape.mark7, ByShape.mark184, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v28710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 7), (blockIndex 185), ByShape.mark7, ByShape.mark185, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 7), (blockIndex 186), ByShape.mark7, ByShape.mark186, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 7), (blockIndex 187), ByShape.mark7, ByShape.mark187, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v28724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 7), (blockIndex 188), ByShape.mark7, ByShape.mark188, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 7), (blockIndex 189), ByShape.mark7, ByShape.mark189, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 7), (blockIndex 190), ByShape.mark7, ByShape.mark190, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 7), (blockIndex 191), ByShape.mark7, ByShape.mark191, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 7), (blockIndex 192), ByShape.mark7, ByShape.mark192, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 7), (blockIndex 193), ByShape.mark7, ByShape.mark193, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 7), (blockIndex 194), ByShape.mark7, ByShape.mark194, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 7), (blockIndex 195), ByShape.mark7, ByShape.mark195, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 7), (blockIndex 196), ByShape.mark7, ByShape.mark196, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1376
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13760


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 142), ByShape.mark72, ByShape.mark142, ByShape.template153, [
      (EN.Certificate.SharedKeys.v34107,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
      (EN.Certificate.SharedKeys.v40097,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 143), ByShape.mark72, ByShape.mark143, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 144), ByShape.mark72, ByShape.mark144, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 145), ByShape.mark72, ByShape.mark145, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 146), ByShape.mark72, ByShape.mark146, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 147), ByShape.mark72, ByShape.mark147, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 148), ByShape.mark72, ByShape.mark148, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 149), ByShape.mark72, ByShape.mark149, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 150), ByShape.mark72, ByShape.mark150, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 151), ByShape.mark72, ByShape.mark151, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 152), ByShape.mark72, ByShape.mark152, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 153), ByShape.mark72, ByShape.mark153, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 72), (blockIndex 154), ByShape.mark72, ByShape.mark154, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 155), ByShape.mark72, ByShape.mark155, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 72), (blockIndex 156), ByShape.mark72, ByShape.mark156, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 157), ByShape.mark72, ByShape.mark157, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 72), (blockIndex 158), ByShape.mark72, ByShape.mark158, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 159), ByShape.mark72, ByShape.mark159, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 72), (blockIndex 160), ByShape.mark72, ByShape.mark160, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 161), ByShape.mark72, ByShape.mark161, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 72), (blockIndex 162), ByShape.mark72, ByShape.mark162, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 72), (blockIndex 163), ByShape.mark72, ByShape.mark163, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 72), (blockIndex 164), ByShape.mark72, ByShape.mark164, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 72), (blockIndex 165), ByShape.mark72, ByShape.mark165, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 72), (blockIndex 166), ByShape.mark72, ByShape.mark166, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 72), (blockIndex 167), ByShape.mark72, ByShape.mark167, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 72), (blockIndex 168), ByShape.mark72, ByShape.mark168, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 72), (blockIndex 169), ByShape.mark72, ByShape.mark169, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 72), (blockIndex 170), ByShape.mark72, ByShape.mark170, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37404,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 72), (blockIndex 171), ByShape.mark72, ByShape.mark171, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 72), (blockIndex 172), ByShape.mark72, ByShape.mark172, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 72), (blockIndex 173), ByShape.mark72, ByShape.mark173, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13760
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13792


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 174), ByShape.mark72, ByShape.mark174, ByShape.template157, [
      (EN.Certificate.SharedKeys.v32730,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
      (EN.Certificate.SharedKeys.v39281,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 72), (blockIndex 175), ByShape.mark72, ByShape.mark175, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 72), (blockIndex 176), ByShape.mark72, ByShape.mark176, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 72), (blockIndex 177), ByShape.mark72, ByShape.mark177, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 72), (blockIndex 178), ByShape.mark72, ByShape.mark178, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 72), (blockIndex 179), ByShape.mark72, ByShape.mark179, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 72), (blockIndex 180), ByShape.mark72, ByShape.mark180, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 72), (blockIndex 181), ByShape.mark72, ByShape.mark181, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 182), ByShape.mark72, ByShape.mark182, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 183), ByShape.mark72, ByShape.mark183, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 184), ByShape.mark72, ByShape.mark184, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 185), ByShape.mark72, ByShape.mark185, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 186), ByShape.mark72, ByShape.mark186, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 187), ByShape.mark72, ByShape.mark187, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 188), ByShape.mark72, ByShape.mark188, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 189), ByShape.mark72, ByShape.mark189, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 190), ByShape.mark72, ByShape.mark190, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 72), (blockIndex 191), ByShape.mark72, ByShape.mark191, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 72), (blockIndex 192), ByShape.mark72, ByShape.mark192, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 72), (blockIndex 193), ByShape.mark72, ByShape.mark193, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 72), (blockIndex 194), ByShape.mark72, ByShape.mark194, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 72), (blockIndex 195), ByShape.mark72, ByShape.mark195, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 72), (blockIndex 196), ByShape.mark72, ByShape.mark196, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 72), (blockIndex 197), ByShape.mark72, ByShape.mark197, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 72), (blockIndex 198), ByShape.mark72, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 72), (blockIndex 199), ByShape.mark72, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 72), (blockIndex 200), ByShape.mark72, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 72), (blockIndex 201), ByShape.mark72, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 72), (blockIndex 202), ByShape.mark72, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 72), (blockIndex 203), ByShape.mark72, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 72), (blockIndex 204), ByShape.mark72, ByShape.mark204, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 72), (blockIndex 205), ByShape.mark72, ByShape.mark205, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13792
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13824


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 206), ByShape.mark72, ByShape.mark206, ByShape.template163, [
      (EN.Certificate.SharedKeys.v30108,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v37716,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 72), (blockIndex 207), ByShape.mark72, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 72), (blockIndex 208), ByShape.mark72, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 72), (blockIndex 209), ByShape.mark72, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 72), (blockIndex 210), ByShape.mark72, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 72), (blockIndex 211), ByShape.mark72, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 72), (blockIndex 212), ByShape.mark72, ByShape.mark212, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 72), (blockIndex 213), ByShape.mark72, ByShape.mark213, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 72), (blockIndex 214), ByShape.mark72, ByShape.mark214, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 72), (blockIndex 215), ByShape.mark72, ByShape.mark215, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 72), (blockIndex 216), ByShape.mark72, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 72), (blockIndex 217), ByShape.mark72, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 72), (blockIndex 218), ByShape.mark72, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 72), (blockIndex 219), ByShape.mark72, ByShape.mark219, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 72), (blockIndex 220), ByShape.mark72, ByShape.mark220, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 72), (blockIndex 221), ByShape.mark72, ByShape.mark221, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 72), (blockIndex 222), ByShape.mark72, ByShape.mark222, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 72), (blockIndex 223), ByShape.mark72, ByShape.mark223, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 72), (blockIndex 224), ByShape.mark72, ByShape.mark224, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 72), (blockIndex 225), ByShape.mark72, ByShape.mark225, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 72), (blockIndex 226), ByShape.mark72, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 72), (blockIndex 227), ByShape.mark72, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 72), (blockIndex 228), ByShape.mark72, ByShape.mark228, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 72), (blockIndex 229), ByShape.mark72, ByShape.mark229, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 72), (blockIndex 230), ByShape.mark72, ByShape.mark230, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 72), (blockIndex 231), ByShape.mark72, ByShape.mark231, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 72), (blockIndex 232), ByShape.mark72, ByShape.mark232, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 72), (blockIndex 233), ByShape.mark72, ByShape.mark233, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 72), (blockIndex 234), ByShape.mark72, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 235), ByShape.mark72, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 236), ByShape.mark72, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 237), ByShape.mark72, ByShape.mark237, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13824
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13856


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 238), ByShape.mark72, ByShape.mark238, ByShape.template167, [
      (EN.Certificate.SharedKeys.v41035,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
      (EN.Certificate.SharedKeys.v42163,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 239), ByShape.mark72, ByShape.mark239, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 240), ByShape.mark72, ByShape.mark240, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 241), ByShape.mark72, ByShape.mark241, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 242), ByShape.mark72, ByShape.mark242, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 243), ByShape.mark72, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 72), (blockIndex 244), ByShape.mark72, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 72), (blockIndex 245), ByShape.mark72, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 72), (blockIndex 246), ByShape.mark72, ByShape.mark246, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 72), (blockIndex 247), ByShape.mark72, ByShape.mark247, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 72), (blockIndex 248), ByShape.mark72, ByShape.mark248, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 72), (blockIndex 249), ByShape.mark72, ByShape.mark249, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 72), (blockIndex 250), ByShape.mark72, ByShape.mark250, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 72), (blockIndex 251), ByShape.mark72, ByShape.mark251, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 72), (blockIndex 252), ByShape.mark72, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 253), ByShape.mark72, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 254), ByShape.mark72, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 255), ByShape.mark72, ByShape.mark255, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 256), ByShape.mark72, ByShape.mark256, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 257), ByShape.mark72, ByShape.mark257, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 258), ByShape.mark72, ByShape.mark258, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42404,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 72), (blockIndex 259), ByShape.mark72, ByShape.mark259, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 260), ByShape.mark72, ByShape.mark260, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 261), ByShape.mark72, ByShape.mark261, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 262), ByShape.mark72, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 72), (blockIndex 263), ByShape.mark72, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 72), (blockIndex 264), ByShape.mark72, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 72), (blockIndex 265), ByShape.mark72, ByShape.mark265, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 72), (blockIndex 266), ByShape.mark72, ByShape.mark266, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 72), (blockIndex 267), ByShape.mark72, ByShape.mark267, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 72), (blockIndex 268), ByShape.mark72, ByShape.mark268, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 72), (blockIndex 269), ByShape.mark72, ByShape.mark269, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13856
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13888


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 270), ByShape.mark72, ByShape.mark270, ByShape.template170, [
      (EN.Certificate.SharedKeys.v41226,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
      (EN.Certificate.SharedKeys.v42471,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 72), (blockIndex 271), ByShape.mark72, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 72), (blockIndex 272), ByShape.mark72, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 72), (blockIndex 273), ByShape.mark72, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 72), (blockIndex 274), ByShape.mark72, ByShape.mark274, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 72), (blockIndex 275), ByShape.mark72, ByShape.mark275, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 72), (blockIndex 276), ByShape.mark72, ByShape.mark276, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 72), (blockIndex 277), ByShape.mark72, ByShape.mark277, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 72), (blockIndex 278), ByShape.mark72, ByShape.mark278, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 72), (blockIndex 279), ByShape.mark72, ByShape.mark279, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 72), (blockIndex 280), ByShape.mark72, ByShape.mark280, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 72), (blockIndex 281), ByShape.mark72, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 282), ByShape.mark72, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 283), ByShape.mark72, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 284), ByShape.mark72, ByShape.mark284, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 285), ByShape.mark72, ByShape.mark285, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 286), ByShape.mark72, ByShape.mark286, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 287), ByShape.mark72, ByShape.mark287, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 288), ByShape.mark72, ByShape.mark288, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 289), ByShape.mark72, ByShape.mark289, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 290), ByShape.mark72, ByShape.mark290, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 72), (blockIndex 291), ByShape.mark72, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 292), ByShape.mark72, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 293), ByShape.mark72, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 294), ByShape.mark72, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 295), ByShape.mark72, ByShape.mark295, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 296), ByShape.mark72, ByShape.mark296, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42754,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 297), ByShape.mark72, ByShape.mark297, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 298), ByShape.mark72, ByShape.mark298, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42756,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 299), ByShape.mark72, ByShape.mark299, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 300), ByShape.mark72, ByShape.mark300, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 72), (blockIndex 301), ByShape.mark72, ByShape.mark301, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13888
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13920


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 73), ByShape.mark73, ByShape.mark73, ByShape.template144, [
      (EN.Certificate.SharedKeys.v21333,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
      (EN.Certificate.SharedKeys.v31966,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 73), (blockIndex 74), ByShape.mark73, ByShape.mark74, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 73), (blockIndex 75), ByShape.mark73, ByShape.mark75, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 73), (blockIndex 76), ByShape.mark73, ByShape.mark76, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 73), (blockIndex 77), ByShape.mark73, ByShape.mark77, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 73), (blockIndex 78), ByShape.mark73, ByShape.mark78, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 79), ByShape.mark73, ByShape.mark79, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 73), (blockIndex 80), ByShape.mark73, ByShape.mark80, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 81), ByShape.mark73, ByShape.mark81, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 73), (blockIndex 82), ByShape.mark73, ByShape.mark82, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 83), ByShape.mark73, ByShape.mark83, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 73), (blockIndex 84), ByShape.mark73, ByShape.mark84, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 85), ByShape.mark73, ByShape.mark85, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 73), (blockIndex 86), ByShape.mark73, ByShape.mark86, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 87), ByShape.mark73, ByShape.mark87, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 73), (blockIndex 88), ByShape.mark73, ByShape.mark88, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 89), ByShape.mark73, ByShape.mark89, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 73), (blockIndex 90), ByShape.mark73, ByShape.mark90, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 73), (blockIndex 91), ByShape.mark73, ByShape.mark91, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 73), (blockIndex 92), ByShape.mark73, ByShape.mark92, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 73), (blockIndex 93), ByShape.mark73, ByShape.mark93, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 73), (blockIndex 94), ByShape.mark73, ByShape.mark94, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 73), (blockIndex 95), ByShape.mark73, ByShape.mark95, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 73), (blockIndex 96), ByShape.mark73, ByShape.mark96, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 73), (blockIndex 97), ByShape.mark73, ByShape.mark97, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 73), (blockIndex 98), ByShape.mark73, ByShape.mark98, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 73), (blockIndex 99), ByShape.mark73, ByShape.mark99, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 73), (blockIndex 100), ByShape.mark73, ByShape.mark100, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 73), (blockIndex 101), ByShape.mark73, ByShape.mark101, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 73), (blockIndex 102), ByShape.mark73, ByShape.mark102, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 73), (blockIndex 103), ByShape.mark73, ByShape.mark103, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 73), (blockIndex 104), ByShape.mark73, ByShape.mark104, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13920
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13952


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 105), ByShape.mark73, ByShape.mark105, ByShape.template148, [
      (EN.Certificate.SharedKeys.v27983,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
      (EN.Certificate.SharedKeys.v35804,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 73), (blockIndex 106), ByShape.mark73, ByShape.mark106, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 73), (blockIndex 107), ByShape.mark73, ByShape.mark107, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 73), (blockIndex 108), ByShape.mark73, ByShape.mark108, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 73), (blockIndex 109), ByShape.mark73, ByShape.mark109, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 73), (blockIndex 110), ByShape.mark73, ByShape.mark110, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 73), (blockIndex 111), ByShape.mark73, ByShape.mark111, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 73), (blockIndex 112), ByShape.mark73, ByShape.mark112, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 73), (blockIndex 113), ByShape.mark73, ByShape.mark113, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 73), (blockIndex 114), ByShape.mark73, ByShape.mark114, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 73), (blockIndex 115), ByShape.mark73, ByShape.mark115, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 73), (blockIndex 116), ByShape.mark73, ByShape.mark116, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 73), (blockIndex 117), ByShape.mark73, ByShape.mark117, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 73), (blockIndex 118), ByShape.mark73, ByShape.mark118, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 73), (blockIndex 119), ByShape.mark73, ByShape.mark119, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 73), (blockIndex 120), ByShape.mark73, ByShape.mark120, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 73), (blockIndex 121), ByShape.mark73, ByShape.mark121, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 73), (blockIndex 122), ByShape.mark73, ByShape.mark122, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 73), (blockIndex 123), ByShape.mark73, ByShape.mark123, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 73), (blockIndex 124), ByShape.mark73, ByShape.mark124, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32904,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 73), (blockIndex 125), ByShape.mark73, ByShape.mark125, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 73), (blockIndex 126), ByShape.mark73, ByShape.mark126, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 73), (blockIndex 127), ByShape.mark73, ByShape.mark127, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 73), (blockIndex 128), ByShape.mark73, ByShape.mark128, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 73), (blockIndex 129), ByShape.mark73, ByShape.mark129, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 73), (blockIndex 130), ByShape.mark73, ByShape.mark130, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 73), (blockIndex 131), ByShape.mark73, ByShape.mark131, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 73), (blockIndex 132), ByShape.mark73, ByShape.mark132, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 73), (blockIndex 133), ByShape.mark73, ByShape.mark133, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 73), (blockIndex 134), ByShape.mark73, ByShape.mark134, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 73), (blockIndex 135), ByShape.mark73, ByShape.mark135, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 73), (blockIndex 136), ByShape.mark73, ByShape.mark136, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13952
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0021 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13984


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 137), ByShape.mark73, ByShape.mark137, ByShape.template152, [
      (EN.Certificate.SharedKeys.v33455,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
      (EN.Certificate.SharedKeys.v39980,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 73), (blockIndex 138), ByShape.mark73, ByShape.mark138, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 73), (blockIndex 139), ByShape.mark73, ByShape.mark139, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 73), (blockIndex 140), ByShape.mark73, ByShape.mark140, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 73), (blockIndex 141), ByShape.mark73, ByShape.mark141, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 73), (blockIndex 142), ByShape.mark73, ByShape.mark142, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 143), ByShape.mark73, ByShape.mark143, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 144), ByShape.mark73, ByShape.mark144, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 145), ByShape.mark73, ByShape.mark145, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 146), ByShape.mark73, ByShape.mark146, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 147), ByShape.mark73, ByShape.mark147, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 148), ByShape.mark73, ByShape.mark148, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 149), ByShape.mark73, ByShape.mark149, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 150), ByShape.mark73, ByShape.mark150, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 151), ByShape.mark73, ByShape.mark151, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 73), (blockIndex 152), ByShape.mark73, ByShape.mark152, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 153), ByShape.mark73, ByShape.mark153, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 73), (blockIndex 154), ByShape.mark73, ByShape.mark154, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 155), ByShape.mark73, ByShape.mark155, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 73), (blockIndex 156), ByShape.mark73, ByShape.mark156, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 157), ByShape.mark73, ByShape.mark157, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 73), (blockIndex 158), ByShape.mark73, ByShape.mark158, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 159), ByShape.mark73, ByShape.mark159, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 73), (blockIndex 160), ByShape.mark73, ByShape.mark160, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 161), ByShape.mark73, ByShape.mark161, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 73), (blockIndex 162), ByShape.mark73, ByShape.mark162, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 73), (blockIndex 163), ByShape.mark73, ByShape.mark163, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 73), (blockIndex 164), ByShape.mark73, ByShape.mark164, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 73), (blockIndex 165), ByShape.mark73, ByShape.mark165, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 73), (blockIndex 166), ByShape.mark73, ByShape.mark166, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 73), (blockIndex 167), ByShape.mark73, ByShape.mark167, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 73), (blockIndex 168), ByShape.mark73, ByShape.mark168, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13984
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14016


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 169), ByShape.mark73, ByShape.mark169, ByShape.template156, [
      (EN.Certificate.SharedKeys.v28820,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
      (EN.Certificate.SharedKeys.v37422,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 73), (blockIndex 170), ByShape.mark73, ByShape.mark170, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 73), (blockIndex 171), ByShape.mark73, ByShape.mark171, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 73), (blockIndex 172), ByShape.mark73, ByShape.mark172, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 73), (blockIndex 173), ByShape.mark73, ByShape.mark173, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 73), (blockIndex 174), ByShape.mark73, ByShape.mark174, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 73), (blockIndex 175), ByShape.mark73, ByShape.mark175, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 73), (blockIndex 176), ByShape.mark73, ByShape.mark176, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 73), (blockIndex 177), ByShape.mark73, ByShape.mark177, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 73), (blockIndex 178), ByShape.mark73, ByShape.mark178, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 73), (blockIndex 179), ByShape.mark73, ByShape.mark179, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 73), (blockIndex 180), ByShape.mark73, ByShape.mark180, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 73), (blockIndex 181), ByShape.mark73, ByShape.mark181, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 182), ByShape.mark73, ByShape.mark182, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 183), ByShape.mark73, ByShape.mark183, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 184), ByShape.mark73, ByShape.mark184, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 185), ByShape.mark73, ByShape.mark185, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 186), ByShape.mark73, ByShape.mark186, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 187), ByShape.mark73, ByShape.mark187, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 188), ByShape.mark73, ByShape.mark188, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 189), ByShape.mark73, ByShape.mark189, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 73), (blockIndex 190), ByShape.mark73, ByShape.mark190, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 73), (blockIndex 191), ByShape.mark73, ByShape.mark191, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 73), (blockIndex 192), ByShape.mark73, ByShape.mark192, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 73), (blockIndex 193), ByShape.mark73, ByShape.mark193, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 73), (blockIndex 194), ByShape.mark73, ByShape.mark194, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 73), (blockIndex 195), ByShape.mark73, ByShape.mark195, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 73), (blockIndex 196), ByShape.mark73, ByShape.mark196, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 73), (blockIndex 197), ByShape.mark73, ByShape.mark197, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 73), (blockIndex 198), ByShape.mark73, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 73), (blockIndex 199), ByShape.mark73, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 73), (blockIndex 200), ByShape.mark73, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14016
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14048


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 201), ByShape.mark73, ByShape.mark201, ByShape.template163, [
      (EN.Certificate.SharedKeys.v30093,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v37702,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 73), (blockIndex 202), ByShape.mark73, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 73), (blockIndex 203), ByShape.mark73, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 73), (blockIndex 204), ByShape.mark73, ByShape.mark204, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 73), (blockIndex 205), ByShape.mark73, ByShape.mark205, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 73), (blockIndex 206), ByShape.mark73, ByShape.mark206, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 73), (blockIndex 207), ByShape.mark73, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 73), (blockIndex 208), ByShape.mark73, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 73), (blockIndex 209), ByShape.mark73, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 73), (blockIndex 210), ByShape.mark73, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 73), (blockIndex 211), ByShape.mark73, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 73), (blockIndex 212), ByShape.mark73, ByShape.mark212, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 73), (blockIndex 213), ByShape.mark73, ByShape.mark213, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 73), (blockIndex 214), ByShape.mark73, ByShape.mark214, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 73), (blockIndex 215), ByShape.mark73, ByShape.mark215, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 73), (blockIndex 216), ByShape.mark73, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 73), (blockIndex 217), ByShape.mark73, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 73), (blockIndex 218), ByShape.mark73, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 73), (blockIndex 219), ByShape.mark73, ByShape.mark219, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 73), (blockIndex 220), ByShape.mark73, ByShape.mark220, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 73), (blockIndex 221), ByShape.mark73, ByShape.mark221, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 73), (blockIndex 222), ByShape.mark73, ByShape.mark222, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 73), (blockIndex 223), ByShape.mark73, ByShape.mark223, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 73), (blockIndex 224), ByShape.mark73, ByShape.mark224, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 73), (blockIndex 225), ByShape.mark73, ByShape.mark225, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 73), (blockIndex 226), ByShape.mark73, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 73), (blockIndex 227), ByShape.mark73, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 73), (blockIndex 228), ByShape.mark73, ByShape.mark228, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 73), (blockIndex 229), ByShape.mark73, ByShape.mark229, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 73), (blockIndex 230), ByShape.mark73, ByShape.mark230, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 73), (blockIndex 231), ByShape.mark73, ByShape.mark231, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 73), (blockIndex 232), ByShape.mark73, ByShape.mark232, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14048
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1408


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 197), ByShape.mark7, ByShape.mark197, ByShape.template181, [
      (EN.Certificate.SharedKeys.v19114,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
      (EN.Certificate.SharedKeys.v27939,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 7), (blockIndex 198), ByShape.mark7, ByShape.mark198, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 7), (blockIndex 199), ByShape.mark7, ByShape.mark199, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 7), (blockIndex 200), ByShape.mark7, ByShape.mark200, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 7), (blockIndex 201), ByShape.mark7, ByShape.mark201, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 7), (blockIndex 202), ByShape.mark7, ByShape.mark202, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 7), (blockIndex 203), ByShape.mark7, ByShape.mark203, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 7), (blockIndex 204), ByShape.mark7, ByShape.mark204, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 7), (blockIndex 205), ByShape.mark7, ByShape.mark205, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 7), (blockIndex 206), ByShape.mark7, ByShape.mark206, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 7), (blockIndex 207), ByShape.mark7, ByShape.mark207, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 7), (blockIndex 208), ByShape.mark7, ByShape.mark208, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 7), (blockIndex 209), ByShape.mark7, ByShape.mark209, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 7), (blockIndex 210), ByShape.mark7, ByShape.mark210, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 7), (blockIndex 211), ByShape.mark7, ByShape.mark211, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 7), (blockIndex 212), ByShape.mark7, ByShape.mark212, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 7), (blockIndex 213), ByShape.mark7, ByShape.mark213, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 7), (blockIndex 214), ByShape.mark7, ByShape.mark214, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 7), (blockIndex 215), ByShape.mark7, ByShape.mark215, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 7), (blockIndex 216), ByShape.mark7, ByShape.mark216, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 217), ByShape.mark7, ByShape.mark217, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 218), ByShape.mark7, ByShape.mark218, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 219), ByShape.mark7, ByShape.mark219, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 220), ByShape.mark7, ByShape.mark220, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 221), ByShape.mark7, ByShape.mark221, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 222), ByShape.mark7, ByShape.mark222, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 223), ByShape.mark7, ByShape.mark223, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 224), ByShape.mark7, ByShape.mark224, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 225), ByShape.mark7, ByShape.mark225, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 7), (blockIndex 226), ByShape.mark7, ByShape.mark226, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 227), ByShape.mark7, ByShape.mark227, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 228), ByShape.mark7, ByShape.mark228, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1408
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14080


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 233), ByShape.mark73, ByShape.mark233, ByShape.template166, [
      (EN.Certificate.SharedKeys.v39171,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
      (EN.Certificate.SharedKeys.v42127,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 73), (blockIndex 234), ByShape.mark73, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 235), ByShape.mark73, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 236), ByShape.mark73, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 237), ByShape.mark73, ByShape.mark237, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 238), ByShape.mark73, ByShape.mark238, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 239), ByShape.mark73, ByShape.mark239, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 240), ByShape.mark73, ByShape.mark240, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 241), ByShape.mark73, ByShape.mark241, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 242), ByShape.mark73, ByShape.mark242, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 243), ByShape.mark73, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 73), (blockIndex 244), ByShape.mark73, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 73), (blockIndex 245), ByShape.mark73, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 73), (blockIndex 246), ByShape.mark73, ByShape.mark246, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 73), (blockIndex 247), ByShape.mark73, ByShape.mark247, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 73), (blockIndex 248), ByShape.mark73, ByShape.mark248, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 73), (blockIndex 249), ByShape.mark73, ByShape.mark249, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 73), (blockIndex 250), ByShape.mark73, ByShape.mark250, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 73), (blockIndex 251), ByShape.mark73, ByShape.mark251, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 73), (blockIndex 252), ByShape.mark73, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 73), (blockIndex 253), ByShape.mark73, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 73), (blockIndex 254), ByShape.mark73, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 73), (blockIndex 255), ByShape.mark73, ByShape.mark255, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 73), (blockIndex 256), ByShape.mark73, ByShape.mark256, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 73), (blockIndex 257), ByShape.mark73, ByShape.mark257, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 73), (blockIndex 258), ByShape.mark73, ByShape.mark258, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 73), (blockIndex 259), ByShape.mark73, ByShape.mark259, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 73), (blockIndex 260), ByShape.mark73, ByShape.mark260, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 73), (blockIndex 261), ByShape.mark73, ByShape.mark261, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 73), (blockIndex 262), ByShape.mark73, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 73), (blockIndex 263), ByShape.mark73, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 73), (blockIndex 264), ByShape.mark73, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14080
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14112


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 265), ByShape.mark73, ByShape.mark265, ByShape.template170, [
      (EN.Certificate.SharedKeys.v41228,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
      (EN.Certificate.SharedKeys.v42494,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 73), (blockIndex 266), ByShape.mark73, ByShape.mark266, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 73), (blockIndex 267), ByShape.mark73, ByShape.mark267, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 73), (blockIndex 268), ByShape.mark73, ByShape.mark268, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 73), (blockIndex 269), ByShape.mark73, ByShape.mark269, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 73), (blockIndex 270), ByShape.mark73, ByShape.mark270, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 73), (blockIndex 271), ByShape.mark73, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 73), (blockIndex 272), ByShape.mark73, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 73), (blockIndex 273), ByShape.mark73, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 73), (blockIndex 274), ByShape.mark73, ByShape.mark274, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 73), (blockIndex 275), ByShape.mark73, ByShape.mark275, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 73), (blockIndex 276), ByShape.mark73, ByShape.mark276, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 73), (blockIndex 277), ByShape.mark73, ByShape.mark277, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 73), (blockIndex 278), ByShape.mark73, ByShape.mark278, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 73), (blockIndex 279), ByShape.mark73, ByShape.mark279, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 73), (blockIndex 280), ByShape.mark73, ByShape.mark280, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 73), (blockIndex 281), ByShape.mark73, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 282), ByShape.mark73, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 283), ByShape.mark73, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 284), ByShape.mark73, ByShape.mark284, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 285), ByShape.mark73, ByShape.mark285, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 286), ByShape.mark73, ByShape.mark286, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 287), ByShape.mark73, ByShape.mark287, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 288), ByShape.mark73, ByShape.mark288, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 289), ByShape.mark73, ByShape.mark289, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 290), ByShape.mark73, ByShape.mark290, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 291), ByShape.mark73, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 292), ByShape.mark73, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 293), ByShape.mark73, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 294), ByShape.mark73, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 295), ByShape.mark73, ByShape.mark295, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 296), ByShape.mark73, ByShape.mark296, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14112
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14144


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 297), ByShape.mark73, ByShape.mark297, ByShape.template173, [
      (EN.Certificate.SharedKeys.v42008,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
      (EN.Certificate.SharedKeys.v42689,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 298), ByShape.mark73, ByShape.mark298, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 299), ByShape.mark73, ByShape.mark299, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 300), ByShape.mark73, ByShape.mark300, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 301), ByShape.mark73, ByShape.mark301, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), ByShape.mark74, ByShape.mark74, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), ByShape.mark74, ByShape.mark75, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), ByShape.mark74, ByShape.mark76, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 74), (blockIndex 77), ByShape.mark74, ByShape.mark77, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 74), (blockIndex 78), ByShape.mark74, ByShape.mark78, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 79), ByShape.mark74, ByShape.mark79, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 74), (blockIndex 80), ByShape.mark74, ByShape.mark80, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 81), ByShape.mark74, ByShape.mark81, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 74), (blockIndex 82), ByShape.mark74, ByShape.mark82, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 83), ByShape.mark74, ByShape.mark83, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 74), (blockIndex 84), ByShape.mark74, ByShape.mark84, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 85), ByShape.mark74, ByShape.mark85, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 74), (blockIndex 86), ByShape.mark74, ByShape.mark86, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 87), ByShape.mark74, ByShape.mark87, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 74), (blockIndex 88), ByShape.mark74, ByShape.mark88, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 89), ByShape.mark74, ByShape.mark89, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 74), (blockIndex 90), ByShape.mark74, ByShape.mark90, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 74), (blockIndex 91), ByShape.mark74, ByShape.mark91, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 74), (blockIndex 92), ByShape.mark74, ByShape.mark92, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 74), (blockIndex 93), ByShape.mark74, ByShape.mark93, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 74), (blockIndex 94), ByShape.mark74, ByShape.mark94, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 74), (blockIndex 95), ByShape.mark74, ByShape.mark95, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 74), (blockIndex 96), ByShape.mark74, ByShape.mark96, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 74), (blockIndex 97), ByShape.mark74, ByShape.mark97, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 74), (blockIndex 98), ByShape.mark74, ByShape.mark98, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 74), (blockIndex 99), ByShape.mark74, ByShape.mark99, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 74), (blockIndex 100), ByShape.mark74, ByShape.mark100, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14144
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14176


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 101), ByShape.mark74, ByShape.mark101, ByShape.template148, [
      (EN.Certificate.SharedKeys.v28006,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
      (EN.Certificate.SharedKeys.v35797,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 74), (blockIndex 102), ByShape.mark74, ByShape.mark102, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 74), (blockIndex 103), ByShape.mark74, ByShape.mark103, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 74), (blockIndex 104), ByShape.mark74, ByShape.mark104, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 74), (blockIndex 105), ByShape.mark74, ByShape.mark105, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 74), (blockIndex 106), ByShape.mark74, ByShape.mark106, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 74), (blockIndex 107), ByShape.mark74, ByShape.mark107, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 74), (blockIndex 108), ByShape.mark74, ByShape.mark108, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 74), (blockIndex 109), ByShape.mark74, ByShape.mark109, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 74), (blockIndex 110), ByShape.mark74, ByShape.mark110, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 74), (blockIndex 111), ByShape.mark74, ByShape.mark111, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 74), (blockIndex 112), ByShape.mark74, ByShape.mark112, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 74), (blockIndex 113), ByShape.mark74, ByShape.mark113, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 74), (blockIndex 114), ByShape.mark74, ByShape.mark114, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 74), (blockIndex 115), ByShape.mark74, ByShape.mark115, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 74), (blockIndex 116), ByShape.mark74, ByShape.mark116, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 117), ByShape.mark74, ByShape.mark117, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 118), ByShape.mark74, ByShape.mark118, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 119), ByShape.mark74, ByShape.mark119, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 120), ByShape.mark74, ByShape.mark120, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 121), ByShape.mark74, ByShape.mark121, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 122), ByShape.mark74, ByShape.mark122, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 123), ByShape.mark74, ByShape.mark123, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 124), ByShape.mark74, ByShape.mark124, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32906,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 74), (blockIndex 125), ByShape.mark74, ByShape.mark125, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 74), (blockIndex 126), ByShape.mark74, ByShape.mark126, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 74), (blockIndex 127), ByShape.mark74, ByShape.mark127, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 74), (blockIndex 128), ByShape.mark74, ByShape.mark128, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 74), (blockIndex 129), ByShape.mark74, ByShape.mark129, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 74), (blockIndex 130), ByShape.mark74, ByShape.mark130, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 74), (blockIndex 131), ByShape.mark74, ByShape.mark131, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 74), (blockIndex 132), ByShape.mark74, ByShape.mark132, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14176
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14208


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 133), ByShape.mark74, ByShape.mark133, ByShape.template152, [
      (EN.Certificate.SharedKeys.v33444,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
      (EN.Certificate.SharedKeys.v39949,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 74), (blockIndex 134), ByShape.mark74, ByShape.mark134, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 74), (blockIndex 135), ByShape.mark74, ByShape.mark135, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 74), (blockIndex 136), ByShape.mark74, ByShape.mark136, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 74), (blockIndex 137), ByShape.mark74, ByShape.mark137, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 74), (blockIndex 138), ByShape.mark74, ByShape.mark138, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 139), ByShape.mark74, ByShape.mark139, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 74), (blockIndex 140), ByShape.mark74, ByShape.mark140, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 74), (blockIndex 141), ByShape.mark74, ByShape.mark141, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 142), ByShape.mark74, ByShape.mark142, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 143), ByShape.mark74, ByShape.mark143, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 144), ByShape.mark74, ByShape.mark144, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 145), ByShape.mark74, ByShape.mark145, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 146), ByShape.mark74, ByShape.mark146, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 147), ByShape.mark74, ByShape.mark147, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 148), ByShape.mark74, ByShape.mark148, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 149), ByShape.mark74, ByShape.mark149, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 150), ByShape.mark74, ByShape.mark150, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 151), ByShape.mark74, ByShape.mark151, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 74), (blockIndex 152), ByShape.mark74, ByShape.mark152, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 153), ByShape.mark74, ByShape.mark153, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 74), (blockIndex 154), ByShape.mark74, ByShape.mark154, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 155), ByShape.mark74, ByShape.mark155, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 74), (blockIndex 156), ByShape.mark74, ByShape.mark156, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 157), ByShape.mark74, ByShape.mark157, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 74), (blockIndex 158), ByShape.mark74, ByShape.mark158, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 159), ByShape.mark74, ByShape.mark159, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 74), (blockIndex 160), ByShape.mark74, ByShape.mark160, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 161), ByShape.mark74, ByShape.mark161, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 74), (blockIndex 162), ByShape.mark74, ByShape.mark162, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 163), ByShape.mark74, ByShape.mark163, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 74), (blockIndex 164), ByShape.mark74, ByShape.mark164, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14208
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14240


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 165), ByShape.mark74, ByShape.mark165, ByShape.template156, [
      (EN.Certificate.SharedKeys.v28793,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
      (EN.Certificate.SharedKeys.v37403,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 74), (blockIndex 166), ByShape.mark74, ByShape.mark166, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 74), (blockIndex 167), ByShape.mark74, ByShape.mark167, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 74), (blockIndex 168), ByShape.mark74, ByShape.mark168, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 74), (blockIndex 169), ByShape.mark74, ByShape.mark169, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 74), (blockIndex 170), ByShape.mark74, ByShape.mark170, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 74), (blockIndex 171), ByShape.mark74, ByShape.mark171, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 74), (blockIndex 172), ByShape.mark74, ByShape.mark172, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 74), (blockIndex 173), ByShape.mark74, ByShape.mark173, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 74), (blockIndex 174), ByShape.mark74, ByShape.mark174, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 74), (blockIndex 175), ByShape.mark74, ByShape.mark175, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 74), (blockIndex 176), ByShape.mark74, ByShape.mark176, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 74), (blockIndex 177), ByShape.mark74, ByShape.mark177, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 74), (blockIndex 178), ByShape.mark74, ByShape.mark178, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 74), (blockIndex 179), ByShape.mark74, ByShape.mark179, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 74), (blockIndex 180), ByShape.mark74, ByShape.mark180, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 74), (blockIndex 181), ByShape.mark74, ByShape.mark181, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 182), ByShape.mark74, ByShape.mark182, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 183), ByShape.mark74, ByShape.mark183, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 184), ByShape.mark74, ByShape.mark184, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 185), ByShape.mark74, ByShape.mark185, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 186), ByShape.mark74, ByShape.mark186, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 187), ByShape.mark74, ByShape.mark187, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 188), ByShape.mark74, ByShape.mark188, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 189), ByShape.mark74, ByShape.mark189, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 74), (blockIndex 190), ByShape.mark74, ByShape.mark190, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 74), (blockIndex 191), ByShape.mark74, ByShape.mark191, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29404,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 74), (blockIndex 192), ByShape.mark74, ByShape.mark192, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 74), (blockIndex 193), ByShape.mark74, ByShape.mark193, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 74), (blockIndex 194), ByShape.mark74, ByShape.mark194, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 74), (blockIndex 195), ByShape.mark74, ByShape.mark195, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 74), (blockIndex 196), ByShape.mark74, ByShape.mark196, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14240
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14272


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 197), ByShape.mark74, ByShape.mark197, ByShape.template159, [
      (EN.Certificate.SharedKeys.v29408,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v37643,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 74), (blockIndex 198), ByShape.mark74, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 74), (blockIndex 199), ByShape.mark74, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 74), (blockIndex 200), ByShape.mark74, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 74), (blockIndex 201), ByShape.mark74, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 74), (blockIndex 202), ByShape.mark74, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 74), (blockIndex 203), ByShape.mark74, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 74), (blockIndex 204), ByShape.mark74, ByShape.mark204, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 74), (blockIndex 205), ByShape.mark74, ByShape.mark205, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 74), (blockIndex 206), ByShape.mark74, ByShape.mark206, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 74), (blockIndex 207), ByShape.mark74, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 74), (blockIndex 208), ByShape.mark74, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 74), (blockIndex 209), ByShape.mark74, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 74), (blockIndex 210), ByShape.mark74, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 74), (blockIndex 211), ByShape.mark74, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 74), (blockIndex 212), ByShape.mark74, ByShape.mark212, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 74), (blockIndex 213), ByShape.mark74, ByShape.mark213, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 74), (blockIndex 214), ByShape.mark74, ByShape.mark214, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 74), (blockIndex 215), ByShape.mark74, ByShape.mark215, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 74), (blockIndex 216), ByShape.mark74, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 217), ByShape.mark74, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 218), ByShape.mark74, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 219), ByShape.mark74, ByShape.mark219, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 74), (blockIndex 220), ByShape.mark74, ByShape.mark220, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 221), ByShape.mark74, ByShape.mark221, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 222), ByShape.mark74, ByShape.mark222, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34277,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 223), ByShape.mark74, ByShape.mark223, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 224), ByShape.mark74, ByShape.mark224, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 74), (blockIndex 225), ByShape.mark74, ByShape.mark225, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 226), ByShape.mark74, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 74), (blockIndex 227), ByShape.mark74, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 74), (blockIndex 228), ByShape.mark74, ByShape.mark228, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14272
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14304


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 229), ByShape.mark74, ByShape.mark229, ByShape.template166, [
      (EN.Certificate.SharedKeys.v39158,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
      (EN.Certificate.SharedKeys.v42131,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 74), (blockIndex 230), ByShape.mark74, ByShape.mark230, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 74), (blockIndex 231), ByShape.mark74, ByShape.mark231, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 74), (blockIndex 232), ByShape.mark74, ByShape.mark232, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 74), (blockIndex 233), ByShape.mark74, ByShape.mark233, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 74), (blockIndex 234), ByShape.mark74, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 235), ByShape.mark74, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 236), ByShape.mark74, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 237), ByShape.mark74, ByShape.mark237, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 238), ByShape.mark74, ByShape.mark238, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 239), ByShape.mark74, ByShape.mark239, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 240), ByShape.mark74, ByShape.mark240, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 241), ByShape.mark74, ByShape.mark241, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 242), ByShape.mark74, ByShape.mark242, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 243), ByShape.mark74, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 74), (blockIndex 244), ByShape.mark74, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 74), (blockIndex 245), ByShape.mark74, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 74), (blockIndex 246), ByShape.mark74, ByShape.mark246, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 74), (blockIndex 247), ByShape.mark74, ByShape.mark247, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 74), (blockIndex 248), ByShape.mark74, ByShape.mark248, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 74), (blockIndex 249), ByShape.mark74, ByShape.mark249, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 74), (blockIndex 250), ByShape.mark74, ByShape.mark250, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 74), (blockIndex 251), ByShape.mark74, ByShape.mark251, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 74), (blockIndex 252), ByShape.mark74, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 253), ByShape.mark74, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 254), ByShape.mark74, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 255), ByShape.mark74, ByShape.mark255, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 256), ByShape.mark74, ByShape.mark256, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 257), ByShape.mark74, ByShape.mark257, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 258), ByShape.mark74, ByShape.mark258, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 74), (blockIndex 259), ByShape.mark74, ByShape.mark259, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 260), ByShape.mark74, ByShape.mark260, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14304
end
end
end
