/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0009.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12224


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 109), ByShape.mark79, ByShape.mark109, ByShape.template114, [
      (EN.Certificate.SharedKeys.v28847,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
      (EN.Certificate.SharedKeys.v37444,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 79), (blockIndex 110), ByShape.mark79, ByShape.mark110, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 79), (blockIndex 111), ByShape.mark79, ByShape.mark111, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 79), (blockIndex 112), ByShape.mark79, ByShape.mark112, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 79), (blockIndex 113), ByShape.mark79, ByShape.mark113, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 114), ByShape.mark79, ByShape.mark114, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 115), ByShape.mark79, ByShape.mark115, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 116), ByShape.mark79, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 117), ByShape.mark79, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 79), (blockIndex 118), ByShape.mark79, ByShape.mark118, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 79), (blockIndex 119), ByShape.mark79, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 79), (blockIndex 120), ByShape.mark79, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 121), ByShape.mark79, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 122), ByShape.mark79, ByShape.mark122, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 79), (blockIndex 123), ByShape.mark79, ByShape.mark123, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 79), (blockIndex 124), ByShape.mark79, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 79), (blockIndex 125), ByShape.mark79, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 79), (blockIndex 126), ByShape.mark79, ByShape.mark126, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 79), (blockIndex 127), ByShape.mark79, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 79), (blockIndex 128), ByShape.mark79, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 79), (blockIndex 129), ByShape.mark79, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 79), (blockIndex 130), ByShape.mark79, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 79), (blockIndex 131), ByShape.mark79, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 79), (blockIndex 132), ByShape.mark79, ByShape.mark132, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 79), (blockIndex 133), ByShape.mark79, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 79), (blockIndex 134), ByShape.mark79, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 79), (blockIndex 135), ByShape.mark79, ByShape.mark135, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 79), (blockIndex 136), ByShape.mark79, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 79), (blockIndex 137), ByShape.mark79, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 79), (blockIndex 138), ByShape.mark79, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 79), (blockIndex 139), ByShape.mark79, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 79), (blockIndex 140), ByShape.mark79, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12224
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12256


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 141), ByShape.mark79, ByShape.mark141, ByShape.template118, [
      (EN.Certificate.SharedKeys.v33016,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
      (EN.Certificate.SharedKeys.v39696,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 142), ByShape.mark79, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 143), ByShape.mark79, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 144), ByShape.mark79, ByShape.mark144, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 145), ByShape.mark79, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 146), ByShape.mark79, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 147), ByShape.mark79, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 148), ByShape.mark79, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 149), ByShape.mark79, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 150), ByShape.mark79, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 79), (blockIndex 151), ByShape.mark79, ByShape.mark151, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 152), ByShape.mark79, ByShape.mark152, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 153), ByShape.mark79, ByShape.mark153, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 154), ByShape.mark79, ByShape.mark154, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 155), ByShape.mark79, ByShape.mark155, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 156), ByShape.mark79, ByShape.mark156, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 157), ByShape.mark79, ByShape.mark157, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 158), ByShape.mark79, ByShape.mark158, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 159), ByShape.mark79, ByShape.mark159, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 160), ByShape.mark79, ByShape.mark160, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 79), (blockIndex 161), ByShape.mark79, ByShape.mark161, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 79), (blockIndex 162), ByShape.mark79, ByShape.mark162, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 79), (blockIndex 163), ByShape.mark79, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 79), (blockIndex 164), ByShape.mark79, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 79), (blockIndex 165), ByShape.mark79, ByShape.mark165, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 79), (blockIndex 166), ByShape.mark79, ByShape.mark166, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 79), (blockIndex 167), ByShape.mark79, ByShape.mark167, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 79), (blockIndex 168), ByShape.mark79, ByShape.mark168, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 79), (blockIndex 169), ByShape.mark79, ByShape.mark169, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 79), (blockIndex 170), ByShape.mark79, ByShape.mark170, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 79), (blockIndex 171), ByShape.mark79, ByShape.mark171, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 79), (blockIndex 172), ByShape.mark79, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12256
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12288


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 173), ByShape.mark79, ByShape.mark173, ByShape.template122, [
      (EN.Certificate.SharedKeys.v28211,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
      (EN.Certificate.SharedKeys.v37160,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 79), (blockIndex 174), ByShape.mark79, ByShape.mark174, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 175), ByShape.mark79, ByShape.mark175, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 79), (blockIndex 176), ByShape.mark79, ByShape.mark176, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 177), ByShape.mark79, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 79), (blockIndex 178), ByShape.mark79, ByShape.mark178, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 179), ByShape.mark79, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 79), (blockIndex 180), ByShape.mark79, ByShape.mark180, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 181), ByShape.mark79, ByShape.mark181, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 79), (blockIndex 182), ByShape.mark79, ByShape.mark182, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 183), ByShape.mark79, ByShape.mark183, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 79), (blockIndex 184), ByShape.mark79, ByShape.mark184, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 185), ByShape.mark79, ByShape.mark185, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 79), (blockIndex 186), ByShape.mark79, ByShape.mark186, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 79), (blockIndex 187), ByShape.mark79, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 188), ByShape.mark79, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 189), ByShape.mark79, ByShape.mark189, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 190), ByShape.mark79, ByShape.mark190, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 191), ByShape.mark79, ByShape.mark191, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 192), ByShape.mark79, ByShape.mark192, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 193), ByShape.mark79, ByShape.mark193, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 194), ByShape.mark79, ByShape.mark194, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 195), ByShape.mark79, ByShape.mark195, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 79), (blockIndex 196), ByShape.mark79, ByShape.mark196, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 79), (blockIndex 197), ByShape.mark79, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 79), (blockIndex 198), ByShape.mark79, ByShape.mark198, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 79), (blockIndex 199), ByShape.mark79, ByShape.mark199, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 79), (blockIndex 200), ByShape.mark79, ByShape.mark200, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 79), (blockIndex 201), ByShape.mark79, ByShape.mark201, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 79), (blockIndex 202), ByShape.mark79, ByShape.mark202, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 79), (blockIndex 203), ByShape.mark79, ByShape.mark203, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 79), (blockIndex 204), ByShape.mark79, ByShape.mark204, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12288
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12320


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 205), ByShape.mark79, ByShape.mark205, ByShape.template125, [
      (EN.Certificate.SharedKeys.v33027,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v39710,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 206), ByShape.mark79, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 207), ByShape.mark79, ByShape.mark207, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 208), ByShape.mark79, ByShape.mark208, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 209), ByShape.mark79, ByShape.mark209, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v39711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 210), ByShape.mark79, ByShape.mark210, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 211), ByShape.mark79, ByShape.mark211, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 212), ByShape.mark79, ByShape.mark212, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v39718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 213), ByShape.mark79, ByShape.mark213, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 214), ByShape.mark79, ByShape.mark214, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 79), (blockIndex 215), ByShape.mark79, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 79), (blockIndex 216), ByShape.mark79, ByShape.mark216, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 79), (blockIndex 217), ByShape.mark79, ByShape.mark217, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 79), (blockIndex 218), ByShape.mark79, ByShape.mark218, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 79), (blockIndex 219), ByShape.mark79, ByShape.mark219, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 79), (blockIndex 220), ByShape.mark79, ByShape.mark220, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 79), (blockIndex 221), ByShape.mark79, ByShape.mark221, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 79), (blockIndex 222), ByShape.mark79, ByShape.mark222, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 79), (blockIndex 223), ByShape.mark79, ByShape.mark223, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 79), (blockIndex 224), ByShape.mark79, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 225), ByShape.mark79, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 226), ByShape.mark79, ByShape.mark226, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 227), ByShape.mark79, ByShape.mark227, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 228), ByShape.mark79, ByShape.mark228, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 229), ByShape.mark79, ByShape.mark229, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 230), ByShape.mark79, ByShape.mark230, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 231), ByShape.mark79, ByShape.mark231, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 232), ByShape.mark79, ByShape.mark232, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 233), ByShape.mark79, ByShape.mark233, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 79), (blockIndex 234), ByShape.mark79, ByShape.mark234, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 79), (blockIndex 235), ByShape.mark79, ByShape.mark235, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 79), (blockIndex 236), ByShape.mark79, ByShape.mark236, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12320
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12352


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 237), ByShape.mark79, ByShape.mark237, ByShape.template128, [
      (EN.Certificate.SharedKeys.v33984,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
      (EN.Certificate.SharedKeys.v40111,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 79), (blockIndex 238), ByShape.mark79, ByShape.mark238, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 79), (blockIndex 239), ByShape.mark79, ByShape.mark239, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 79), (blockIndex 240), ByShape.mark79, ByShape.mark240, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 79), (blockIndex 241), ByShape.mark79, ByShape.mark241, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 79), (blockIndex 242), ByShape.mark79, ByShape.mark242, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 79), (blockIndex 243), ByShape.mark79, ByShape.mark243, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 79), (blockIndex 244), ByShape.mark79, ByShape.mark244, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 245), ByShape.mark79, ByShape.mark245, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 246), ByShape.mark79, ByShape.mark246, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 247), ByShape.mark79, ByShape.mark247, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 248), ByShape.mark79, ByShape.mark248, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 249), ByShape.mark79, ByShape.mark249, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 250), ByShape.mark79, ByShape.mark250, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 251), ByShape.mark79, ByShape.mark251, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 252), ByShape.mark79, ByShape.mark252, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 253), ByShape.mark79, ByShape.mark253, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 254), ByShape.mark79, ByShape.mark254, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 79), (blockIndex 255), ByShape.mark79, ByShape.mark255, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 79), (blockIndex 256), ByShape.mark79, ByShape.mark256, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 79), (blockIndex 257), ByShape.mark79, ByShape.mark257, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 79), (blockIndex 258), ByShape.mark79, ByShape.mark258, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 79), (blockIndex 259), ByShape.mark79, ByShape.mark259, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 79), (blockIndex 260), ByShape.mark79, ByShape.mark260, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 79), (blockIndex 261), ByShape.mark79, ByShape.mark261, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 79), (blockIndex 262), ByShape.mark79, ByShape.mark262, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 79), (blockIndex 263), ByShape.mark79, ByShape.mark263, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 79), (blockIndex 264), ByShape.mark79, ByShape.mark264, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 79), (blockIndex 265), ByShape.mark79, ByShape.mark265, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 79), (blockIndex 266), ByShape.mark79, ByShape.mark266, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 79), (blockIndex 267), ByShape.mark79, ByShape.mark267, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 79), (blockIndex 268), ByShape.mark79, ByShape.mark268, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12352
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12384


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 269), ByShape.mark79, ByShape.mark269, ByShape.template131, [
      (EN.Certificate.SharedKeys.v41076,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
      (EN.Certificate.SharedKeys.v42291,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 79), (blockIndex 270), ByShape.mark79, ByShape.mark270, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 79), (blockIndex 271), ByShape.mark79, ByShape.mark271, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 79), (blockIndex 272), ByShape.mark79, ByShape.mark272, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 79), (blockIndex 273), ByShape.mark79, ByShape.mark273, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 79), (blockIndex 274), ByShape.mark79, ByShape.mark274, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 275), ByShape.mark79, ByShape.mark275, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 276), ByShape.mark79, ByShape.mark276, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 277), ByShape.mark79, ByShape.mark277, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 278), ByShape.mark79, ByShape.mark278, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 279), ByShape.mark79, ByShape.mark279, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 280), ByShape.mark79, ByShape.mark280, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 281), ByShape.mark79, ByShape.mark281, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 282), ByShape.mark79, ByShape.mark282, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 283), ByShape.mark79, ByShape.mark283, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 79), (blockIndex 284), ByShape.mark79, ByShape.mark284, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 285), ByShape.mark79, ByShape.mark285, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 286), ByShape.mark79, ByShape.mark286, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 287), ByShape.mark79, ByShape.mark287, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 288), ByShape.mark79, ByShape.mark288, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 289), ByShape.mark79, ByShape.mark289, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 290), ByShape.mark79, ByShape.mark290, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 291), ByShape.mark79, ByShape.mark291, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 292), ByShape.mark79, ByShape.mark292, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 293), ByShape.mark79, ByShape.mark293, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 294), ByShape.mark79, ByShape.mark294, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 295), ByShape.mark79, ByShape.mark295, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 79), (blockIndex 296), ByShape.mark79, ByShape.mark296, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 79), (blockIndex 297), ByShape.mark79, ByShape.mark297, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 79), (blockIndex 298), ByShape.mark79, ByShape.mark298, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 79), (blockIndex 299), ByShape.mark79, ByShape.mark299, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 79), (blockIndex 300), ByShape.mark79, ByShape.mark300, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12384
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12416


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 301), ByShape.mark79, ByShape.mark301, ByShape.template134, [
      (EN.Certificate.SharedKeys.v41283,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
      (EN.Certificate.SharedKeys.v42584,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 79), (blockIndex 302), ByShape.mark79, ByShape.mark302, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 79), (blockIndex 303), ByShape.mark79, ByShape.mark303, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 79), (blockIndex 304), ByShape.mark79, ByShape.mark304, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 79), (blockIndex 305), ByShape.mark79, ByShape.mark305, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 306), ByShape.mark79, ByShape.mark306, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 307), ByShape.mark79, ByShape.mark307, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 308), ByShape.mark79, ByShape.mark308, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 309), ByShape.mark79, ByShape.mark309, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 310), ByShape.mark79, ByShape.mark310, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 311), ByShape.mark79, ByShape.mark311, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 312), ByShape.mark79, ByShape.mark312, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 313), ByShape.mark79, ByShape.mark313, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 314), ByShape.mark79, ByShape.mark314, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 315), ByShape.mark79, ByShape.mark315, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 79), (blockIndex 316), ByShape.mark79, ByShape.mark316, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 317), ByShape.mark79, ByShape.mark317, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 318), ByShape.mark79, ByShape.mark318, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 319), ByShape.mark79, ByShape.mark319, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 320), ByShape.mark79, ByShape.mark320, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 321), ByShape.mark79, ByShape.mark321, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 322), ByShape.mark79, ByShape.mark322, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 323), ByShape.mark79, ByShape.mark323, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 324), ByShape.mark79, ByShape.mark324, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 325), ByShape.mark79, ByShape.mark325, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 326), ByShape.mark79, ByShape.mark326, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 79), (blockIndex 327), ByShape.mark79, ByShape.mark327, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 328), ByShape.mark79, ByShape.mark328, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 329), ByShape.mark79, ByShape.mark329, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 330), ByShape.mark79, ByShape.mark330, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 331), ByShape.mark79, ByShape.mark331, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 332), ByShape.mark79, ByShape.mark332, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12416
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12448


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 333), ByShape.mark79, ByShape.mark333, ByShape.template137, [
      (EN.Certificate.SharedKeys.v42037,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
      (EN.Certificate.SharedKeys.v42844,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 334), ByShape.mark79, ByShape.mark334, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 335), ByShape.mark79, ByShape.mark335, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 336), ByShape.mark79, ByShape.mark336, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 337), ByShape.mark79, ByShape.mark337, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 79), (blockIndex 338), ByShape.mark79, ByShape.mark338, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 81), (blockIndex 81), ByShape.mark81, ByShape.mark81, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 81), (blockIndex 82), ByShape.mark81, ByShape.mark82, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 81), (blockIndex 83), ByShape.mark81, ByShape.mark83, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v32003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 84), ByShape.mark81, ByShape.mark84, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 81), (blockIndex 85), ByShape.mark81, ByShape.mark85, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 81), (blockIndex 86), ByShape.mark81, ByShape.mark86, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v32012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 87), ByShape.mark81, ByShape.mark87, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 81), (blockIndex 88), ByShape.mark81, ByShape.mark88, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v32014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 89), ByShape.mark81, ByShape.mark89, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 90), ByShape.mark81, ByShape.mark90, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 91), ByShape.mark81, ByShape.mark91, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 81), (blockIndex 92), ByShape.mark81, ByShape.mark92, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 93), ByShape.mark81, ByShape.mark93, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 94), ByShape.mark81, ByShape.mark94, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 95), ByShape.mark81, ByShape.mark95, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 81), (blockIndex 96), ByShape.mark81, ByShape.mark96, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 97), ByShape.mark81, ByShape.mark97, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 98), ByShape.mark81, ByShape.mark98, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 99), ByShape.mark81, ByShape.mark99, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 100), ByShape.mark81, ByShape.mark100, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 101), ByShape.mark81, ByShape.mark101, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 102), ByShape.mark81, ByShape.mark102, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 103), ByShape.mark81, ByShape.mark103, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 104), ByShape.mark81, ByShape.mark104, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 81), (blockIndex 105), ByShape.mark81, ByShape.mark105, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 81), (blockIndex 106), ByShape.mark81, ByShape.mark106, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12448
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1248


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 71), ByShape.mark7, ByShape.mark71, ByShape.template110, [
      (EN.Certificate.SharedKeys.v10225,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 7), (blockIndex 72), ByShape.mark7, ByShape.mark72, ByShape.template110, [
       (EN.Certificate.SharedKeys.v10232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 7), (blockIndex 73), ByShape.mark7, ByShape.mark73, ByShape.template110, [
       (EN.Certificate.SharedKeys.v10239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 7), (blockIndex 74), ByShape.mark7, ByShape.mark74, ByShape.template110, [
       (EN.Certificate.SharedKeys.v10224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 7), (blockIndex 75), ByShape.mark7, ByShape.mark75, ByShape.template110, [
       (EN.Certificate.SharedKeys.v10238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 76), ByShape.mark7, ByShape.mark76, ByShape.template110, [
       (EN.Certificate.SharedKeys.v10231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 77), ByShape.mark7, ByShape.mark77, ByShape.template110, [
       (EN.Certificate.SharedKeys.v10245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 78), ByShape.mark7, ByShape.mark78, ByShape.template110, [
       (EN.Certificate.SharedKeys.v10246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 7), (blockIndex 79), ByShape.mark7, ByShape.mark79, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 80), ByShape.mark7, ByShape.mark80, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 81), ByShape.mark7, ByShape.mark81, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 82), ByShape.mark7, ByShape.mark82, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 83), ByShape.mark7, ByShape.mark83, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 84), ByShape.mark7, ByShape.mark84, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 85), ByShape.mark7, ByShape.mark85, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 86), ByShape.mark7, ByShape.mark86, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 87), ByShape.mark7, ByShape.mark87, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 88), ByShape.mark7, ByShape.mark88, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 7), (blockIndex 89), ByShape.mark7, ByShape.mark89, ByShape.template139, [
       (EN.Certificate.SharedKeys.v02802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 90), ByShape.mark7, ByShape.mark90, ByShape.template140, [
       (EN.Certificate.SharedKeys.v08808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 91), ByShape.mark7, ByShape.mark91, ByShape.template139, [
       (EN.Certificate.SharedKeys.v02816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 7), (blockIndex 92), ByShape.mark7, ByShape.mark92, ByShape.template140, [
       (EN.Certificate.SharedKeys.v08815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 93), ByShape.mark7, ByShape.mark93, ByShape.template139, [
       (EN.Certificate.SharedKeys.v02836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 94), ByShape.mark7, ByShape.mark94, ByShape.template140, [
       (EN.Certificate.SharedKeys.v08682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 95), ByShape.mark7, ByShape.mark95, ByShape.template139, [
       (EN.Certificate.SharedKeys.v02857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 96), ByShape.mark7, ByShape.mark96, ByShape.template140, [
       (EN.Certificate.SharedKeys.v08822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 97), ByShape.mark7, ByShape.mark97, ByShape.template139, [
       (EN.Certificate.SharedKeys.v02878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 98), ByShape.mark7, ByShape.mark98, ByShape.template140, [
       (EN.Certificate.SharedKeys.v08829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 99), ByShape.mark7, ByShape.mark99, ByShape.template139, [
       (EN.Certificate.SharedKeys.v02899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 100), ByShape.mark7, ByShape.mark100, ByShape.template140, [
       (EN.Certificate.SharedKeys.v08836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 101), ByShape.mark7, ByShape.mark101, ByShape.template139, [
       (EN.Certificate.SharedKeys.v02920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 102), ByShape.mark7, ByShape.mark102, ByShape.template140, [
       (EN.Certificate.SharedKeys.v08731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1248
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12480


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 107), ByShape.mark81, ByShape.mark107, ByShape.template114, [
      (EN.Certificate.SharedKeys.v28857,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
      (EN.Certificate.SharedKeys.v37463,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 81), (blockIndex 108), ByShape.mark81, ByShape.mark108, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 81), (blockIndex 109), ByShape.mark81, ByShape.mark109, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 81), (blockIndex 110), ByShape.mark81, ByShape.mark110, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 81), (blockIndex 111), ByShape.mark81, ByShape.mark111, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 81), (blockIndex 112), ByShape.mark81, ByShape.mark112, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 81), (blockIndex 113), ByShape.mark81, ByShape.mark113, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 114), ByShape.mark81, ByShape.mark114, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 115), ByShape.mark81, ByShape.mark115, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 116), ByShape.mark81, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 117), ByShape.mark81, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 81), (blockIndex 118), ByShape.mark81, ByShape.mark118, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 119), ByShape.mark81, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 120), ByShape.mark81, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 121), ByShape.mark81, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 122), ByShape.mark81, ByShape.mark122, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 81), (blockIndex 123), ByShape.mark81, ByShape.mark123, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 81), (blockIndex 124), ByShape.mark81, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 81), (blockIndex 125), ByShape.mark81, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 81), (blockIndex 126), ByShape.mark81, ByShape.mark126, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 81), (blockIndex 127), ByShape.mark81, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 81), (blockIndex 128), ByShape.mark81, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 81), (blockIndex 129), ByShape.mark81, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 81), (blockIndex 130), ByShape.mark81, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 81), (blockIndex 131), ByShape.mark81, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 81), (blockIndex 132), ByShape.mark81, ByShape.mark132, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 81), (blockIndex 133), ByShape.mark81, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 81), (blockIndex 134), ByShape.mark81, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 81), (blockIndex 135), ByShape.mark81, ByShape.mark135, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 81), (blockIndex 136), ByShape.mark81, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 81), (blockIndex 137), ByShape.mark81, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 81), (blockIndex 138), ByShape.mark81, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12480
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12512


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 139), ByShape.mark81, ByShape.mark139, ByShape.template117, [
      (EN.Certificate.SharedKeys.v32804,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
      (EN.Certificate.SharedKeys.v39386,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 81), (blockIndex 140), ByShape.mark81, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 81), (blockIndex 141), ByShape.mark81, ByShape.mark141, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 142), ByShape.mark81, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 143), ByShape.mark81, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 144), ByShape.mark81, ByShape.mark144, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 145), ByShape.mark81, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 146), ByShape.mark81, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 147), ByShape.mark81, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 148), ByShape.mark81, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 149), ByShape.mark81, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 150), ByShape.mark81, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 151), ByShape.mark81, ByShape.mark151, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 152), ByShape.mark81, ByShape.mark152, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 153), ByShape.mark81, ByShape.mark153, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 154), ByShape.mark81, ByShape.mark154, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 155), ByShape.mark81, ByShape.mark155, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 156), ByShape.mark81, ByShape.mark156, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 157), ByShape.mark81, ByShape.mark157, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 158), ByShape.mark81, ByShape.mark158, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 159), ByShape.mark81, ByShape.mark159, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 160), ByShape.mark81, ByShape.mark160, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 81), (blockIndex 161), ByShape.mark81, ByShape.mark161, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 81), (blockIndex 162), ByShape.mark81, ByShape.mark162, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 81), (blockIndex 163), ByShape.mark81, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 81), (blockIndex 164), ByShape.mark81, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 81), (blockIndex 165), ByShape.mark81, ByShape.mark165, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 81), (blockIndex 166), ByShape.mark81, ByShape.mark166, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 81), (blockIndex 167), ByShape.mark81, ByShape.mark167, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 81), (blockIndex 168), ByShape.mark81, ByShape.mark168, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 81), (blockIndex 169), ByShape.mark81, ByShape.mark169, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 81), (blockIndex 170), ByShape.mark81, ByShape.mark170, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12512
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12544


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 171), ByShape.mark81, ByShape.mark171, ByShape.template120, [
      (EN.Certificate.SharedKeys.v34335,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
      (EN.Certificate.SharedKeys.v40306,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 81), (blockIndex 172), ByShape.mark81, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 173), ByShape.mark81, ByShape.mark173, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 81), (blockIndex 174), ByShape.mark81, ByShape.mark174, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 81), (blockIndex 175), ByShape.mark81, ByShape.mark175, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 81), (blockIndex 176), ByShape.mark81, ByShape.mark176, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 177), ByShape.mark81, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 81), (blockIndex 178), ByShape.mark81, ByShape.mark178, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 179), ByShape.mark81, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 81), (blockIndex 180), ByShape.mark81, ByShape.mark180, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 181), ByShape.mark81, ByShape.mark181, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 81), (blockIndex 182), ByShape.mark81, ByShape.mark182, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 183), ByShape.mark81, ByShape.mark183, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 81), (blockIndex 184), ByShape.mark81, ByShape.mark184, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 81), (blockIndex 185), ByShape.mark81, ByShape.mark185, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 81), (blockIndex 186), ByShape.mark81, ByShape.mark186, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 81), (blockIndex 187), ByShape.mark81, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 188), ByShape.mark81, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 189), ByShape.mark81, ByShape.mark189, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 190), ByShape.mark81, ByShape.mark190, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove936)]⟩,
     ⟨(blockIndex 81), (blockIndex 191), ByShape.mark81, ByShape.mark191, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 192), ByShape.mark81, ByShape.mark192, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 193), ByShape.mark81, ByShape.mark193, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 194), ByShape.mark81, ByShape.mark194, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 195), ByShape.mark81, ByShape.mark195, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37476,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 196), ByShape.mark81, ByShape.mark196, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 81), (blockIndex 197), ByShape.mark81, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 81), (blockIndex 198), ByShape.mark81, ByShape.mark198, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 81), (blockIndex 199), ByShape.mark81, ByShape.mark199, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 81), (blockIndex 200), ByShape.mark81, ByShape.mark200, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 81), (blockIndex 201), ByShape.mark81, ByShape.mark201, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 81), (blockIndex 202), ByShape.mark81, ByShape.mark202, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12544
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0015 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12576


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 203), ByShape.mark81, ByShape.mark203, ByShape.template124, [
      (EN.Certificate.SharedKeys.v32819,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
      (EN.Certificate.SharedKeys.v39394,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 81), (blockIndex 204), ByShape.mark81, ByShape.mark204, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 81), (blockIndex 205), ByShape.mark81, ByShape.mark205, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 206), ByShape.mark81, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 207), ByShape.mark81, ByShape.mark207, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 208), ByShape.mark81, ByShape.mark208, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 209), ByShape.mark81, ByShape.mark209, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v39726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 210), ByShape.mark81, ByShape.mark210, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 211), ByShape.mark81, ByShape.mark211, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 212), ByShape.mark81, ByShape.mark212, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v39760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 213), ByShape.mark81, ByShape.mark213, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 214), ByShape.mark81, ByShape.mark214, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 81), (blockIndex 215), ByShape.mark81, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 81), (blockIndex 216), ByShape.mark81, ByShape.mark216, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 81), (blockIndex 217), ByShape.mark81, ByShape.mark217, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 81), (blockIndex 218), ByShape.mark81, ByShape.mark218, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 81), (blockIndex 219), ByShape.mark81, ByShape.mark219, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 81), (blockIndex 220), ByShape.mark81, ByShape.mark220, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 81), (blockIndex 221), ByShape.mark81, ByShape.mark221, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 81), (blockIndex 222), ByShape.mark81, ByShape.mark222, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 81), (blockIndex 223), ByShape.mark81, ByShape.mark223, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 81), (blockIndex 224), ByShape.mark81, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 81), (blockIndex 225), ByShape.mark81, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 81), (blockIndex 226), ByShape.mark81, ByShape.mark226, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 81), (blockIndex 227), ByShape.mark81, ByShape.mark227, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 81), (blockIndex 228), ByShape.mark81, ByShape.mark228, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 229), ByShape.mark81, ByShape.mark229, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 81), (blockIndex 230), ByShape.mark81, ByShape.mark230, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 81), (blockIndex 231), ByShape.mark81, ByShape.mark231, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 81), (blockIndex 232), ByShape.mark81, ByShape.mark232, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 233), ByShape.mark81, ByShape.mark233, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 81), (blockIndex 234), ByShape.mark81, ByShape.mark234, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12576
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12608


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 235), ByShape.mark81, ByShape.mark235, ByShape.template128, [
      (EN.Certificate.SharedKeys.v33979,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
      (EN.Certificate.SharedKeys.v40099,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 236), ByShape.mark81, ByShape.mark236, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 237), ByShape.mark81, ByShape.mark237, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 238), ByShape.mark81, ByShape.mark238, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 239), ByShape.mark81, ByShape.mark239, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 240), ByShape.mark81, ByShape.mark240, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 241), ByShape.mark81, ByShape.mark241, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 242), ByShape.mark81, ByShape.mark242, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 243), ByShape.mark81, ByShape.mark243, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 244), ByShape.mark81, ByShape.mark244, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 81), (blockIndex 245), ByShape.mark81, ByShape.mark245, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 81), (blockIndex 246), ByShape.mark81, ByShape.mark246, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 81), (blockIndex 247), ByShape.mark81, ByShape.mark247, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 81), (blockIndex 248), ByShape.mark81, ByShape.mark248, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 81), (blockIndex 249), ByShape.mark81, ByShape.mark249, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 81), (blockIndex 250), ByShape.mark81, ByShape.mark250, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 81), (blockIndex 251), ByShape.mark81, ByShape.mark251, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 81), (blockIndex 252), ByShape.mark81, ByShape.mark252, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 81), (blockIndex 253), ByShape.mark81, ByShape.mark253, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 81), (blockIndex 254), ByShape.mark81, ByShape.mark254, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 81), (blockIndex 255), ByShape.mark81, ByShape.mark255, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 81), (blockIndex 256), ByShape.mark81, ByShape.mark256, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove481),
       (EN.Certificate.SharedKeys.v42227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1145)]⟩,
     ⟨(blockIndex 81), (blockIndex 257), ByShape.mark81, ByShape.mark257, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 81), (blockIndex 258), ByShape.mark81, ByShape.mark258, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 81), (blockIndex 259), ByShape.mark81, ByShape.mark259, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 81), (blockIndex 260), ByShape.mark81, ByShape.mark260, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 81), (blockIndex 261), ByShape.mark81, ByShape.mark261, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 81), (blockIndex 262), ByShape.mark81, ByShape.mark262, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 81), (blockIndex 263), ByShape.mark81, ByShape.mark263, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 81), (blockIndex 264), ByShape.mark81, ByShape.mark264, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 81), (blockIndex 265), ByShape.mark81, ByShape.mark265, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove485),
       (EN.Certificate.SharedKeys.v42287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1149)]⟩,
     ⟨(blockIndex 81), (blockIndex 266), ByShape.mark81, ByShape.mark266, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12608
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12640


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 267), ByShape.mark81, ByShape.mark267, ByShape.template131, [
      (EN.Certificate.SharedKeys.v41091,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
      (EN.Certificate.SharedKeys.v42304,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 81), (blockIndex 268), ByShape.mark81, ByShape.mark268, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 81), (blockIndex 269), ByShape.mark81, ByShape.mark269, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 81), (blockIndex 270), ByShape.mark81, ByShape.mark270, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 81), (blockIndex 271), ByShape.mark81, ByShape.mark271, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 81), (blockIndex 272), ByShape.mark81, ByShape.mark272, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 81), (blockIndex 273), ByShape.mark81, ByShape.mark273, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 81), (blockIndex 274), ByShape.mark81, ByShape.mark274, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 275), ByShape.mark81, ByShape.mark275, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 276), ByShape.mark81, ByShape.mark276, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 277), ByShape.mark81, ByShape.mark277, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 278), ByShape.mark81, ByShape.mark278, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 279), ByShape.mark81, ByShape.mark279, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 280), ByShape.mark81, ByShape.mark280, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 281), ByShape.mark81, ByShape.mark281, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 282), ByShape.mark81, ByShape.mark282, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 283), ByShape.mark81, ByShape.mark283, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 81), (blockIndex 284), ByShape.mark81, ByShape.mark284, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 285), ByShape.mark81, ByShape.mark285, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 286), ByShape.mark81, ByShape.mark286, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 287), ByShape.mark81, ByShape.mark287, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 288), ByShape.mark81, ByShape.mark288, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 289), ByShape.mark81, ByShape.mark289, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 290), ByShape.mark81, ByShape.mark290, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 291), ByShape.mark81, ByShape.mark291, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 292), ByShape.mark81, ByShape.mark292, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 293), ByShape.mark81, ByShape.mark293, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 294), ByShape.mark81, ByShape.mark294, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 81), (blockIndex 295), ByShape.mark81, ByShape.mark295, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 81), (blockIndex 296), ByShape.mark81, ByShape.mark296, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 81), (blockIndex 297), ByShape.mark81, ByShape.mark297, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 81), (blockIndex 298), ByShape.mark81, ByShape.mark298, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12640
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12672


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 299), ByShape.mark81, ByShape.mark299, ByShape.template134, [
      (EN.Certificate.SharedKeys.v41302,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
      (EN.Certificate.SharedKeys.v42615,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 81), (blockIndex 300), ByShape.mark81, ByShape.mark300, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 81), (blockIndex 301), ByShape.mark81, ByShape.mark301, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 81), (blockIndex 302), ByShape.mark81, ByShape.mark302, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 81), (blockIndex 303), ByShape.mark81, ByShape.mark303, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 81), (blockIndex 304), ByShape.mark81, ByShape.mark304, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 81), (blockIndex 305), ByShape.mark81, ByShape.mark305, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 306), ByShape.mark81, ByShape.mark306, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 307), ByShape.mark81, ByShape.mark307, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 308), ByShape.mark81, ByShape.mark308, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 309), ByShape.mark81, ByShape.mark309, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v42670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 310), ByShape.mark81, ByShape.mark310, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 311), ByShape.mark81, ByShape.mark311, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 312), ByShape.mark81, ByShape.mark312, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 313), ByShape.mark81, ByShape.mark313, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 314), ByShape.mark81, ByShape.mark314, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 315), ByShape.mark81, ByShape.mark315, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 81), (blockIndex 316), ByShape.mark81, ByShape.mark316, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 81), (blockIndex 317), ByShape.mark81, ByShape.mark317, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove518),
       (EN.Certificate.SharedKeys.v42789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1191)]⟩,
     ⟨(blockIndex 81), (blockIndex 318), ByShape.mark81, ByShape.mark318, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 81), (blockIndex 319), ByShape.mark81, ByShape.mark319, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 81), (blockIndex 320), ByShape.mark81, ByShape.mark320, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 81), (blockIndex 321), ByShape.mark81, ByShape.mark321, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 81), (blockIndex 322), ByShape.mark81, ByShape.mark322, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1192)]⟩,
     ⟨(blockIndex 81), (blockIndex 323), ByShape.mark81, ByShape.mark323, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 81), (blockIndex 324), ByShape.mark81, ByShape.mark324, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1193)]⟩,
     ⟨(blockIndex 81), (blockIndex 325), ByShape.mark81, ByShape.mark325, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 81), (blockIndex 326), ByShape.mark81, ByShape.mark326, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 81), (blockIndex 327), ByShape.mark81, ByShape.mark327, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 81), (blockIndex 328), ByShape.mark81, ByShape.mark328, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove525),
       (EN.Certificate.SharedKeys.v42836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1201)]⟩,
     ⟨(blockIndex 81), (blockIndex 329), ByShape.mark81, ByShape.mark329, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 81), (blockIndex 330), ByShape.mark81, ByShape.mark330, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12672
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12704


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 331), ByShape.mark81, ByShape.mark331, ByShape.template137, [
      (EN.Certificate.SharedKeys.v42035,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
      (EN.Certificate.SharedKeys.v42828,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 81), (blockIndex 332), ByShape.mark81, ByShape.mark332, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 81), (blockIndex 333), ByShape.mark81, ByShape.mark333, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 81), (blockIndex 334), ByShape.mark81, ByShape.mark334, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1202)]⟩,
     ⟨(blockIndex 81), (blockIndex 335), ByShape.mark81, ByShape.mark335, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 81), (blockIndex 336), ByShape.mark81, ByShape.mark336, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1203)]⟩,
     ⟨(blockIndex 81), (blockIndex 337), ByShape.mark81, ByShape.mark337, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 81), (blockIndex 338), ByShape.mark81, ByShape.mark338, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 83), (blockIndex 83), ByShape.mark83, ByShape.mark83, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 83), (blockIndex 84), ByShape.mark83, ByShape.mark84, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 83), (blockIndex 85), ByShape.mark83, ByShape.mark85, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 83), (blockIndex 86), ByShape.mark83, ByShape.mark86, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 83), (blockIndex 89), ByShape.mark83, ByShape.mark89, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 83), (blockIndex 90), ByShape.mark83, ByShape.mark90, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 91), ByShape.mark83, ByShape.mark91, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 83), (blockIndex 92), ByShape.mark83, ByShape.mark92, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 93), ByShape.mark83, ByShape.mark93, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 83), (blockIndex 94), ByShape.mark83, ByShape.mark94, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 95), ByShape.mark83, ByShape.mark95, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 83), (blockIndex 96), ByShape.mark83, ByShape.mark96, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 97), ByShape.mark83, ByShape.mark97, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 83), (blockIndex 98), ByShape.mark83, ByShape.mark98, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 99), ByShape.mark83, ByShape.mark99, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 83), (blockIndex 100), ByShape.mark83, ByShape.mark100, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 101), ByShape.mark83, ByShape.mark101, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 83), (blockIndex 102), ByShape.mark83, ByShape.mark102, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 103), ByShape.mark83, ByShape.mark103, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 104), ByShape.mark83, ByShape.mark104, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 83), (blockIndex 105), ByShape.mark83, ByShape.mark105, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 83), (blockIndex 106), ByShape.mark83, ByShape.mark106, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 83), (blockIndex 107), ByShape.mark83, ByShape.mark107, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 83), (blockIndex 108), ByShape.mark83, ByShape.mark108, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12704
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12736


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 109), ByShape.mark83, ByShape.mark109, ByShape.template114, [
      (EN.Certificate.SharedKeys.v28877,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
      (EN.Certificate.SharedKeys.v37455,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 83), (blockIndex 110), ByShape.mark83, ByShape.mark110, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 83), (blockIndex 111), ByShape.mark83, ByShape.mark111, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 83), (blockIndex 112), ByShape.mark83, ByShape.mark112, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 83), (blockIndex 113), ByShape.mark83, ByShape.mark113, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 114), ByShape.mark83, ByShape.mark114, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 115), ByShape.mark83, ByShape.mark115, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 116), ByShape.mark83, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 117), ByShape.mark83, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 118), ByShape.mark83, ByShape.mark118, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 119), ByShape.mark83, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 120), ByShape.mark83, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 121), ByShape.mark83, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 122), ByShape.mark83, ByShape.mark122, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 83), (blockIndex 123), ByShape.mark83, ByShape.mark123, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 83), (blockIndex 124), ByShape.mark83, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 83), (blockIndex 125), ByShape.mark83, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 83), (blockIndex 126), ByShape.mark83, ByShape.mark126, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 83), (blockIndex 127), ByShape.mark83, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 83), (blockIndex 128), ByShape.mark83, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 83), (blockIndex 129), ByShape.mark83, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 83), (blockIndex 130), ByShape.mark83, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 83), (blockIndex 131), ByShape.mark83, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 83), (blockIndex 132), ByShape.mark83, ByShape.mark132, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 83), (blockIndex 133), ByShape.mark83, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 83), (blockIndex 134), ByShape.mark83, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 83), (blockIndex 135), ByShape.mark83, ByShape.mark135, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 83), (blockIndex 136), ByShape.mark83, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 83), (blockIndex 137), ByShape.mark83, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 83), (blockIndex 138), ByShape.mark83, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 83), (blockIndex 139), ByShape.mark83, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 83), (blockIndex 140), ByShape.mark83, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12736
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12768


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 141), ByShape.mark83, ByShape.mark141, ByShape.template118, [
      (EN.Certificate.SharedKeys.v33019,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
      (EN.Certificate.SharedKeys.v39699,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 142), ByShape.mark83, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 143), ByShape.mark83, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 144), ByShape.mark83, ByShape.mark144, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 145), ByShape.mark83, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 146), ByShape.mark83, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 147), ByShape.mark83, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 148), ByShape.mark83, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 149), ByShape.mark83, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 150), ByShape.mark83, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 151), ByShape.mark83, ByShape.mark151, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 152), ByShape.mark83, ByShape.mark152, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 153), ByShape.mark83, ByShape.mark153, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 154), ByShape.mark83, ByShape.mark154, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 155), ByShape.mark83, ByShape.mark155, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 156), ByShape.mark83, ByShape.mark156, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 157), ByShape.mark83, ByShape.mark157, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 158), ByShape.mark83, ByShape.mark158, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 159), ByShape.mark83, ByShape.mark159, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 160), ByShape.mark83, ByShape.mark160, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 83), (blockIndex 161), ByShape.mark83, ByShape.mark161, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 83), (blockIndex 162), ByShape.mark83, ByShape.mark162, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 83), (blockIndex 163), ByShape.mark83, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 83), (blockIndex 164), ByShape.mark83, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 83), (blockIndex 165), ByShape.mark83, ByShape.mark165, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 83), (blockIndex 166), ByShape.mark83, ByShape.mark166, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 83), (blockIndex 167), ByShape.mark83, ByShape.mark167, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 83), (blockIndex 168), ByShape.mark83, ByShape.mark168, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 83), (blockIndex 169), ByShape.mark83, ByShape.mark169, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 83), (blockIndex 170), ByShape.mark83, ByShape.mark170, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 83), (blockIndex 171), ByShape.mark83, ByShape.mark171, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 83), (blockIndex 255), ByShape.mark83, ByShape.mark255, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12768
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1280


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 103), ByShape.mark7, ByShape.mark103, ByShape.template140, [
      (EN.Certificate.SharedKeys.v08773,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 104), ByShape.mark7, ByShape.mark104, ByShape.template141, [
       (EN.Certificate.SharedKeys.v10057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 105), ByShape.mark7, ByShape.mark105, ByShape.template141, [
       (EN.Certificate.SharedKeys.v10069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 106), ByShape.mark7, ByShape.mark106, ByShape.template141, [
       (EN.Certificate.SharedKeys.v10062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 107), ByShape.mark7, ByShape.mark107, ByShape.template141, [
       (EN.Certificate.SharedKeys.v10083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 108), ByShape.mark7, ByShape.mark108, ByShape.template141, [
       (EN.Certificate.SharedKeys.v10076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 109), ByShape.mark7, ByShape.mark109, ByShape.template141, [
       (EN.Certificate.SharedKeys.v10090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 110), ByShape.mark7, ByShape.mark110, ByShape.template141, [
       (EN.Certificate.SharedKeys.v10097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 111), ByShape.mark7, ByShape.mark111, ByShape.template141, [
       (EN.Certificate.SharedKeys.v10104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 112), ByShape.mark7, ByShape.mark112, ByShape.template141, [
       (EN.Certificate.SharedKeys.v10111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 7), (blockIndex 113), ByShape.mark7, ByShape.mark113, ByShape.template142, [
       (EN.Certificate.SharedKeys.v10416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 114), ByShape.mark7, ByShape.mark114, ByShape.template142, [
       (EN.Certificate.SharedKeys.v10451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 115), ByShape.mark7, ByShape.mark115, ByShape.template142, [
       (EN.Certificate.SharedKeys.v10444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 116), ByShape.mark7, ByShape.mark116, ByShape.template142, [
       (EN.Certificate.SharedKeys.v10458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 117), ByShape.mark7, ByShape.mark117, ByShape.template142, [
       (EN.Certificate.SharedKeys.v10423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 118), ByShape.mark7, ByShape.mark118, ByShape.template142, [
       (EN.Certificate.SharedKeys.v10437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 119), ByShape.mark7, ByShape.mark119, ByShape.template142, [
       (EN.Certificate.SharedKeys.v10430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 120), ByShape.mark7, ByShape.mark120, ByShape.template142, [
       (EN.Certificate.SharedKeys.v10465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 121), ByShape.mark7, ByShape.mark121, ByShape.template142, [
       (EN.Certificate.SharedKeys.v10472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 122), ByShape.mark7, ByShape.mark122, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 123), ByShape.mark7, ByShape.mark123, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 124), ByShape.mark7, ByShape.mark124, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 125), ByShape.mark7, ByShape.mark125, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 126), ByShape.mark7, ByShape.mark126, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 127), ByShape.mark7, ByShape.mark127, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 128), ByShape.mark7, ByShape.mark128, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 129), ByShape.mark7, ByShape.mark129, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 130), ByShape.mark7, ByShape.mark130, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 131), ByShape.mark7, ByShape.mark131, ByShape.template143, [
       (EN.Certificate.SharedKeys.v11300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 132), ByShape.mark7, ByShape.mark132, ByShape.template144, [
       (EN.Certificate.SharedKeys.v12592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 7), (blockIndex 133), ByShape.mark7, ByShape.mark133, ByShape.template144, [
       (EN.Certificate.SharedKeys.v12599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 7), (blockIndex 134), ByShape.mark7, ByShape.mark134, ByShape.template144, [
       (EN.Certificate.SharedKeys.v12606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1280
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12800


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 257), ByShape.mark83, ByShape.mark257, ByShape.template130, [
      (EN.Certificate.SharedKeys.v40925,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
      (EN.Certificate.SharedKeys.v42237,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 83), (blockIndex 259), ByShape.mark83, ByShape.mark259, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 83), (blockIndex 260), ByShape.mark83, ByShape.mark260, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 83), (blockIndex 262), ByShape.mark83, ByShape.mark262, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 83), (blockIndex 264), ByShape.mark83, ByShape.mark264, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 83), (blockIndex 266), ByShape.mark83, ByShape.mark266, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 83), (blockIndex 268), ByShape.mark83, ByShape.mark268, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 83), (blockIndex 269), ByShape.mark83, ByShape.mark269, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 83), (blockIndex 270), ByShape.mark83, ByShape.mark270, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 83), (blockIndex 272), ByShape.mark83, ByShape.mark272, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 83), (blockIndex 274), ByShape.mark83, ByShape.mark274, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 275), ByShape.mark83, ByShape.mark275, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 276), ByShape.mark83, ByShape.mark276, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 277), ByShape.mark83, ByShape.mark277, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 278), ByShape.mark83, ByShape.mark278, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 279), ByShape.mark83, ByShape.mark279, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 280), ByShape.mark83, ByShape.mark280, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 281), ByShape.mark83, ByShape.mark281, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 282), ByShape.mark83, ByShape.mark282, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 283), ByShape.mark83, ByShape.mark283, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 83), (blockIndex 284), ByShape.mark83, ByShape.mark284, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 285), ByShape.mark83, ByShape.mark285, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 286), ByShape.mark83, ByShape.mark286, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 287), ByShape.mark83, ByShape.mark287, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 288), ByShape.mark83, ByShape.mark288, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 289), ByShape.mark83, ByShape.mark289, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 290), ByShape.mark83, ByShape.mark290, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 291), ByShape.mark83, ByShape.mark291, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 292), ByShape.mark83, ByShape.mark292, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 293), ByShape.mark83, ByShape.mark293, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 294), ByShape.mark83, ByShape.mark294, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 83), (blockIndex 316), ByShape.mark83, ByShape.mark316, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12800
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12832


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 318), ByShape.mark83, ByShape.mark318, ByShape.template136, [
      (EN.Certificate.SharedKeys.v41991,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
      (EN.Certificate.SharedKeys.v42801,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 83), (blockIndex 320), ByShape.mark83, ByShape.mark320, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 83), (blockIndex 321), ByShape.mark83, ByShape.mark321, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 83), (blockIndex 322), ByShape.mark83, ByShape.mark322, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1192)]⟩,
     ⟨(blockIndex 83), (blockIndex 325), ByShape.mark83, ByShape.mark325, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 83), (blockIndex 327), ByShape.mark83, ByShape.mark327, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 83), (blockIndex 329), ByShape.mark83, ByShape.mark329, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 83), (blockIndex 331), ByShape.mark83, ByShape.mark331, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
       (EN.Certificate.SharedKeys.v42827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 83), (blockIndex 332), ByShape.mark83, ByShape.mark332, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
       (EN.Certificate.SharedKeys.v42851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 83), (blockIndex 333), ByShape.mark83, ByShape.mark333, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
       (EN.Certificate.SharedKeys.v42853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 83), (blockIndex 334), ByShape.mark83, ByShape.mark334, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
       (EN.Certificate.SharedKeys.v42839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1202)]⟩,
     ⟨(blockIndex 83), (blockIndex 337), ByShape.mark83, ByShape.mark337, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
       (EN.Certificate.SharedKeys.v42850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 84), (blockIndex 84), ByShape.mark84, ByShape.mark84, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 84), (blockIndex 85), ByShape.mark84, ByShape.mark85, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 84), (blockIndex 86), ByShape.mark84, ByShape.mark86, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v32018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 84), (blockIndex 89), ByShape.mark84, ByShape.mark89, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 84), (blockIndex 90), ByShape.mark84, ByShape.mark90, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 84), (blockIndex 91), ByShape.mark84, ByShape.mark91, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 84), (blockIndex 92), ByShape.mark84, ByShape.mark92, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 84), (blockIndex 93), ByShape.mark84, ByShape.mark93, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 84), (blockIndex 94), ByShape.mark84, ByShape.mark94, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 84), (blockIndex 95), ByShape.mark84, ByShape.mark95, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 84), (blockIndex 96), ByShape.mark84, ByShape.mark96, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 84), (blockIndex 97), ByShape.mark84, ByShape.mark97, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 84), (blockIndex 98), ByShape.mark84, ByShape.mark98, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 84), (blockIndex 99), ByShape.mark84, ByShape.mark99, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 84), (blockIndex 100), ByShape.mark84, ByShape.mark100, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 84), (blockIndex 101), ByShape.mark84, ByShape.mark101, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 84), (blockIndex 102), ByShape.mark84, ByShape.mark102, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 84), (blockIndex 103), ByShape.mark84, ByShape.mark103, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 84), (blockIndex 104), ByShape.mark84, ByShape.mark104, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 84), (blockIndex 105), ByShape.mark84, ByShape.mark105, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12832
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12864


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 106), ByShape.mark84, ByShape.mark106, ByShape.template114, [
      (EN.Certificate.SharedKeys.v28858,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
      (EN.Certificate.SharedKeys.v37465,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 84), (blockIndex 107), ByShape.mark84, ByShape.mark107, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 84), (blockIndex 108), ByShape.mark84, ByShape.mark108, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 84), (blockIndex 109), ByShape.mark84, ByShape.mark109, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 84), (blockIndex 110), ByShape.mark84, ByShape.mark110, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 84), (blockIndex 111), ByShape.mark84, ByShape.mark111, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 84), (blockIndex 112), ByShape.mark84, ByShape.mark112, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 84), (blockIndex 113), ByShape.mark84, ByShape.mark113, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 84), (blockIndex 114), ByShape.mark84, ByShape.mark114, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 84), (blockIndex 115), ByShape.mark84, ByShape.mark115, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 84), (blockIndex 116), ByShape.mark84, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 84), (blockIndex 117), ByShape.mark84, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 84), (blockIndex 118), ByShape.mark84, ByShape.mark118, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 84), (blockIndex 119), ByShape.mark84, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 84), (blockIndex 120), ByShape.mark84, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 84), (blockIndex 121), ByShape.mark84, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 84), (blockIndex 122), ByShape.mark84, ByShape.mark122, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 84), (blockIndex 123), ByShape.mark84, ByShape.mark123, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 84), (blockIndex 124), ByShape.mark84, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 84), (blockIndex 125), ByShape.mark84, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 84), (blockIndex 126), ByShape.mark84, ByShape.mark126, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 84), (blockIndex 127), ByShape.mark84, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 84), (blockIndex 128), ByShape.mark84, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 84), (blockIndex 129), ByShape.mark84, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 84), (blockIndex 130), ByShape.mark84, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 84), (blockIndex 131), ByShape.mark84, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 84), (blockIndex 132), ByShape.mark84, ByShape.mark132, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 84), (blockIndex 133), ByShape.mark84, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 84), (blockIndex 134), ByShape.mark84, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 84), (blockIndex 135), ByShape.mark84, ByShape.mark135, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 84), (blockIndex 136), ByShape.mark84, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 84), (blockIndex 137), ByShape.mark84, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12864
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12896


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 138), ByShape.mark84, ByShape.mark138, ByShape.template117, [
      (EN.Certificate.SharedKeys.v32827,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
      (EN.Certificate.SharedKeys.v39405,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 84), (blockIndex 139), ByShape.mark84, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 84), (blockIndex 140), ByShape.mark84, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 84), (blockIndex 141), ByShape.mark84, ByShape.mark141, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 142), ByShape.mark84, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 143), ByShape.mark84, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 144), ByShape.mark84, ByShape.mark144, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 145), ByShape.mark84, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 146), ByShape.mark84, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 147), ByShape.mark84, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 148), ByShape.mark84, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 149), ByShape.mark84, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 150), ByShape.mark84, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 151), ByShape.mark84, ByShape.mark151, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 152), ByShape.mark84, ByShape.mark152, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 153), ByShape.mark84, ByShape.mark153, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 154), ByShape.mark84, ByShape.mark154, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 155), ByShape.mark84, ByShape.mark155, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 156), ByShape.mark84, ByShape.mark156, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 157), ByShape.mark84, ByShape.mark157, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 158), ByShape.mark84, ByShape.mark158, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 159), ByShape.mark84, ByShape.mark159, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 160), ByShape.mark84, ByShape.mark160, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 84), (blockIndex 161), ByShape.mark84, ByShape.mark161, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 84), (blockIndex 162), ByShape.mark84, ByShape.mark162, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 84), (blockIndex 163), ByShape.mark84, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 84), (blockIndex 164), ByShape.mark84, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 84), (blockIndex 165), ByShape.mark84, ByShape.mark165, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 84), (blockIndex 166), ByShape.mark84, ByShape.mark166, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 84), (blockIndex 167), ByShape.mark84, ByShape.mark167, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 84), (blockIndex 168), ByShape.mark84, ByShape.mark168, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 84), (blockIndex 169), ByShape.mark84, ByShape.mark169, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12896
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12928


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 170), ByShape.mark84, ByShape.mark170, ByShape.template120, [
      (EN.Certificate.SharedKeys.v34359,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
      (EN.Certificate.SharedKeys.v40318,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 84), (blockIndex 171), ByShape.mark84, ByShape.mark171, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 84), (blockIndex 255), ByShape.mark84, ByShape.mark255, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 84), (blockIndex 257), ByShape.mark84, ByShape.mark257, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 84), (blockIndex 259), ByShape.mark84, ByShape.mark259, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 84), (blockIndex 260), ByShape.mark84, ByShape.mark260, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 84), (blockIndex 262), ByShape.mark84, ByShape.mark262, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 84), (blockIndex 264), ByShape.mark84, ByShape.mark264, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 84), (blockIndex 266), ByShape.mark84, ByShape.mark266, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 84), (blockIndex 268), ByShape.mark84, ByShape.mark268, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 84), (blockIndex 269), ByShape.mark84, ByShape.mark269, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 84), (blockIndex 270), ByShape.mark84, ByShape.mark270, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 84), (blockIndex 272), ByShape.mark84, ByShape.mark272, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 84), (blockIndex 274), ByShape.mark84, ByShape.mark274, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 275), ByShape.mark84, ByShape.mark275, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 276), ByShape.mark84, ByShape.mark276, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 277), ByShape.mark84, ByShape.mark277, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 278), ByShape.mark84, ByShape.mark278, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 279), ByShape.mark84, ByShape.mark279, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 280), ByShape.mark84, ByShape.mark280, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 281), ByShape.mark84, ByShape.mark281, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 282), ByShape.mark84, ByShape.mark282, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 283), ByShape.mark84, ByShape.mark283, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 84), (blockIndex 284), ByShape.mark84, ByShape.mark284, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 285), ByShape.mark84, ByShape.mark285, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 286), ByShape.mark84, ByShape.mark286, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 287), ByShape.mark84, ByShape.mark287, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 288), ByShape.mark84, ByShape.mark288, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 289), ByShape.mark84, ByShape.mark289, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 290), ByShape.mark84, ByShape.mark290, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 291), ByShape.mark84, ByShape.mark291, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 292), ByShape.mark84, ByShape.mark292, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12928
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12960


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 293), ByShape.mark84, ByShape.mark293, ByShape.template133, [
      (EN.Certificate.SharedKeys.v41447,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
      (EN.Certificate.SharedKeys.v42759,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 294), ByShape.mark84, ByShape.mark294, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 84), (blockIndex 316), ByShape.mark84, ByShape.mark316, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 84), (blockIndex 318), ByShape.mark84, ByShape.mark318, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 84), (blockIndex 320), ByShape.mark84, ByShape.mark320, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 84), (blockIndex 321), ByShape.mark84, ByShape.mark321, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 84), (blockIndex 322), ByShape.mark84, ByShape.mark322, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1192)]⟩,
     ⟨(blockIndex 84), (blockIndex 325), ByShape.mark84, ByShape.mark325, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1192)]⟩,
     ⟨(blockIndex 84), (blockIndex 327), ByShape.mark84, ByShape.mark327, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 84), (blockIndex 329), ByShape.mark84, ByShape.mark329, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 84), (blockIndex 331), ByShape.mark84, ByShape.mark331, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
       (EN.Certificate.SharedKeys.v42829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 84), (blockIndex 332), ByShape.mark84, ByShape.mark332, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 84), (blockIndex 333), ByShape.mark84, ByShape.mark333, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 84), (blockIndex 334), ByShape.mark84, ByShape.mark334, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1202)]⟩,
     ⟨(blockIndex 84), (blockIndex 337), ByShape.mark84, ByShape.mark337, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1202)]⟩,
     ⟨(blockIndex 85), (blockIndex 85), ByShape.mark85, ByShape.mark85, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 85), (blockIndex 86), ByShape.mark85, ByShape.mark86, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v32023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 85), (blockIndex 87), ByShape.mark85, ByShape.mark87, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 85), (blockIndex 88), ByShape.mark85, ByShape.mark88, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v32026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 85), (blockIndex 89), ByShape.mark85, ByShape.mark89, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 90), ByShape.mark85, ByShape.mark90, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 85), (blockIndex 91), ByShape.mark85, ByShape.mark91, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 85), (blockIndex 92), ByShape.mark85, ByShape.mark92, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 85), (blockIndex 93), ByShape.mark85, ByShape.mark93, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 94), ByShape.mark85, ByShape.mark94, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 85), (blockIndex 95), ByShape.mark85, ByShape.mark95, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 85), (blockIndex 96), ByShape.mark85, ByShape.mark96, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 85), (blockIndex 97), ByShape.mark85, ByShape.mark97, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 98), ByShape.mark85, ByShape.mark98, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 85), (blockIndex 99), ByShape.mark85, ByShape.mark99, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 100), ByShape.mark85, ByShape.mark100, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 85), (blockIndex 101), ByShape.mark85, ByShape.mark101, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12960
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12992


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 102), ByShape.mark85, ByShape.mark102, ByShape.template113, [
      (EN.Certificate.SharedKeys.v28247,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
      (EN.Certificate.SharedKeys.v37193,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 85), (blockIndex 103), ByShape.mark85, ByShape.mark103, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 85), (blockIndex 104), ByShape.mark85, ByShape.mark104, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 85), (blockIndex 105), ByShape.mark85, ByShape.mark105, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 85), (blockIndex 106), ByShape.mark85, ByShape.mark106, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 85), (blockIndex 107), ByShape.mark85, ByShape.mark107, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 85), (blockIndex 108), ByShape.mark85, ByShape.mark108, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 85), (blockIndex 109), ByShape.mark85, ByShape.mark109, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 85), (blockIndex 110), ByShape.mark85, ByShape.mark110, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 85), (blockIndex 111), ByShape.mark85, ByShape.mark111, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 85), (blockIndex 112), ByShape.mark85, ByShape.mark112, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 85), (blockIndex 113), ByShape.mark85, ByShape.mark113, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 85), (blockIndex 114), ByShape.mark85, ByShape.mark114, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 85), (blockIndex 115), ByShape.mark85, ByShape.mark115, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 85), (blockIndex 116), ByShape.mark85, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 85), (blockIndex 117), ByShape.mark85, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 85), (blockIndex 118), ByShape.mark85, ByShape.mark118, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 85), (blockIndex 119), ByShape.mark85, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 85), (blockIndex 120), ByShape.mark85, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 85), (blockIndex 121), ByShape.mark85, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 85), (blockIndex 122), ByShape.mark85, ByShape.mark122, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 85), (blockIndex 123), ByShape.mark85, ByShape.mark123, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 85), (blockIndex 124), ByShape.mark85, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 85), (blockIndex 125), ByShape.mark85, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 85), (blockIndex 126), ByShape.mark85, ByShape.mark126, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 85), (blockIndex 127), ByShape.mark85, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 85), (blockIndex 128), ByShape.mark85, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 85), (blockIndex 129), ByShape.mark85, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 85), (blockIndex 130), ByShape.mark85, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 85), (blockIndex 131), ByShape.mark85, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 85), (blockIndex 132), ByShape.mark85, ByShape.mark132, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 85), (blockIndex 133), ByShape.mark85, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12992
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13024


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 134), ByShape.mark85, ByShape.mark134, ByShape.template117, [
      (EN.Certificate.SharedKeys.v32802,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
      (EN.Certificate.SharedKeys.v39385,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 85), (blockIndex 135), ByShape.mark85, ByShape.mark135, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 85), (blockIndex 136), ByShape.mark85, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 85), (blockIndex 137), ByShape.mark85, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 85), (blockIndex 138), ByShape.mark85, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 85), (blockIndex 139), ByShape.mark85, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 85), (blockIndex 140), ByShape.mark85, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 85), (blockIndex 141), ByShape.mark85, ByShape.mark141, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 142), ByShape.mark85, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 143), ByShape.mark85, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 144), ByShape.mark85, ByShape.mark144, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 145), ByShape.mark85, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 146), ByShape.mark85, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 147), ByShape.mark85, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 148), ByShape.mark85, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 149), ByShape.mark85, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v39781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 150), ByShape.mark85, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v39785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 85), (blockIndex 151), ByShape.mark85, ByShape.mark151, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 152), ByShape.mark85, ByShape.mark152, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 153), ByShape.mark85, ByShape.mark153, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 154), ByShape.mark85, ByShape.mark154, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v40149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 155), ByShape.mark85, ByShape.mark155, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 156), ByShape.mark85, ByShape.mark156, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 157), ByShape.mark85, ByShape.mark157, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 158), ByShape.mark85, ByShape.mark158, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 159), ByShape.mark85, ByShape.mark159, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 160), ByShape.mark85, ByShape.mark160, ByShape.template119, [
       (EN.Certificate.SharedKeys.v34018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v40184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 161), ByShape.mark85, ByShape.mark161, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 85), (blockIndex 162), ByShape.mark85, ByShape.mark162, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 85), (blockIndex 163), ByShape.mark85, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 85), (blockIndex 164), ByShape.mark85, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 85), (blockIndex 165), ByShape.mark85, ByShape.mark165, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13024
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13056


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 166), ByShape.mark85, ByShape.mark166, ByShape.template120, [
      (EN.Certificate.SharedKeys.v34358,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
      (EN.Certificate.SharedKeys.v40317,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 85), (blockIndex 167), ByShape.mark85, ByShape.mark167, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 85), (blockIndex 168), ByShape.mark85, ByShape.mark168, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 85), (blockIndex 169), ByShape.mark85, ByShape.mark169, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 85), (blockIndex 170), ByShape.mark85, ByShape.mark170, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 85), (blockIndex 171), ByShape.mark85, ByShape.mark171, ByShape.template120, [
       (EN.Certificate.SharedKeys.v34380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v40331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 85), (blockIndex 172), ByShape.mark85, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 173), ByShape.mark85, ByShape.mark173, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 85), (blockIndex 174), ByShape.mark85, ByShape.mark174, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 85), (blockIndex 175), ByShape.mark85, ByShape.mark175, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 85), (blockIndex 176), ByShape.mark85, ByShape.mark176, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 177), ByShape.mark85, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 85), (blockIndex 178), ByShape.mark85, ByShape.mark178, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 85), (blockIndex 179), ByShape.mark85, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 85), (blockIndex 180), ByShape.mark85, ByShape.mark180, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 181), ByShape.mark85, ByShape.mark181, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 85), (blockIndex 182), ByShape.mark85, ByShape.mark182, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 183), ByShape.mark85, ByShape.mark183, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 85), (blockIndex 184), ByShape.mark85, ByShape.mark184, ByShape.template121, [
       (EN.Certificate.SharedKeys.v10925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 185), ByShape.mark85, ByShape.mark185, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 85), (blockIndex 186), ByShape.mark85, ByShape.mark186, ByShape.template122, [
       (EN.Certificate.SharedKeys.v28251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v37203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 85), (blockIndex 187), ByShape.mark85, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 85), (blockIndex 188), ByShape.mark85, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 85), (blockIndex 189), ByShape.mark85, ByShape.mark189, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 85), (blockIndex 190), ByShape.mark85, ByShape.mark190, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove936)]⟩,
     ⟨(blockIndex 85), (blockIndex 191), ByShape.mark85, ByShape.mark191, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 85), (blockIndex 192), ByShape.mark85, ByShape.mark192, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 85), (blockIndex 193), ByShape.mark85, ByShape.mark193, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 85), (blockIndex 194), ByShape.mark85, ByShape.mark194, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 85), (blockIndex 195), ByShape.mark85, ByShape.mark195, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v37493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 85), (blockIndex 196), ByShape.mark85, ByShape.mark196, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 85), (blockIndex 197), ByShape.mark85, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13056
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13088


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 198), ByShape.mark85, ByShape.mark198, ByShape.template124, [
      (EN.Certificate.SharedKeys.v32820,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
      (EN.Certificate.SharedKeys.v39397,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 85), (blockIndex 199), ByShape.mark85, ByShape.mark199, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 85), (blockIndex 200), ByShape.mark85, ByShape.mark200, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 85), (blockIndex 201), ByShape.mark85, ByShape.mark201, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 85), (blockIndex 202), ByShape.mark85, ByShape.mark202, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 85), (blockIndex 203), ByShape.mark85, ByShape.mark203, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 85), (blockIndex 204), ByShape.mark85, ByShape.mark204, ByShape.template124, [
       (EN.Certificate.SharedKeys.v32845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v39432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 85), (blockIndex 205), ByShape.mark85, ByShape.mark205, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 206), ByShape.mark85, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 207), ByShape.mark85, ByShape.mark207, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 208), ByShape.mark85, ByShape.mark208, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 209), ByShape.mark85, ByShape.mark209, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v39732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 210), ByShape.mark85, ByShape.mark210, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 211), ByShape.mark85, ByShape.mark211, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 212), ByShape.mark85, ByShape.mark212, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 213), ByShape.mark85, ByShape.mark213, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 214), ByShape.mark85, ByShape.mark214, ByShape.template125, [
       (EN.Certificate.SharedKeys.v33081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v39797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 85), (blockIndex 215), ByShape.mark85, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 85), (blockIndex 216), ByShape.mark85, ByShape.mark216, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 85), (blockIndex 217), ByShape.mark85, ByShape.mark217, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 85), (blockIndex 218), ByShape.mark85, ByShape.mark218, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 85), (blockIndex 219), ByShape.mark85, ByShape.mark219, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 85), (blockIndex 220), ByShape.mark85, ByShape.mark220, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 85), (blockIndex 221), ByShape.mark85, ByShape.mark221, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 85), (blockIndex 222), ByShape.mark85, ByShape.mark222, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 85), (blockIndex 223), ByShape.mark85, ByShape.mark223, ByShape.template126, [
       (EN.Certificate.SharedKeys.v29486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v37694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 85), (blockIndex 224), ByShape.mark85, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 85), (blockIndex 225), ByShape.mark85, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 85), (blockIndex 226), ByShape.mark85, ByShape.mark226, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 85), (blockIndex 227), ByShape.mark85, ByShape.mark227, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 85), (blockIndex 228), ByShape.mark85, ByShape.mark228, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 229), ByShape.mark85, ByShape.mark229, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13088
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1312


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 135), ByShape.mark7, ByShape.mark135, ByShape.template144, [
      (EN.Certificate.SharedKeys.v12613,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), ByShape.mark7, ByShape.mark136, ByShape.template144, [
       (EN.Certificate.SharedKeys.v12620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 7), (blockIndex 137), ByShape.mark7, ByShape.mark137, ByShape.template144, [
       (EN.Certificate.SharedKeys.v12627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 7), (blockIndex 138), ByShape.mark7, ByShape.mark138, ByShape.template144, [
       (EN.Certificate.SharedKeys.v12631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 7), (blockIndex 139), ByShape.mark7, ByShape.mark139, ByShape.template144, [
       (EN.Certificate.SharedKeys.v12638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 7), (blockIndex 140), ByShape.mark7, ByShape.mark140, ByShape.template144, [
       (EN.Certificate.SharedKeys.v12645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 7), (blockIndex 141), ByShape.mark7, ByShape.mark141, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), ByShape.mark7, ByShape.mark142, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 7), (blockIndex 143), ByShape.mark7, ByShape.mark143, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 7), (blockIndex 144), ByShape.mark7, ByShape.mark144, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), ByShape.mark7, ByShape.mark145, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), ByShape.mark7, ByShape.mark146, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 7), (blockIndex 147), ByShape.mark7, ByShape.mark147, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 7), (blockIndex 148), ByShape.mark7, ByShape.mark148, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), ByShape.mark7, ByShape.mark149, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 7), (blockIndex 150), ByShape.mark7, ByShape.mark150, ByShape.template145, [
       (EN.Certificate.SharedKeys.v13188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 7), (blockIndex 151), ByShape.mark7, ByShape.mark151, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 152), ByShape.mark7, ByShape.mark152, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 7), (blockIndex 153), ByShape.mark7, ByShape.mark153, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 7), (blockIndex 154), ByShape.mark7, ByShape.mark154, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 7), (blockIndex 155), ByShape.mark7, ByShape.mark155, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 156), ByShape.mark7, ByShape.mark156, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 157), ByShape.mark7, ByShape.mark157, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 158), ByShape.mark7, ByShape.mark158, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 159), ByShape.mark7, ByShape.mark159, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 7), (blockIndex 160), ByShape.mark7, ByShape.mark160, ByShape.template146, [
       (EN.Certificate.SharedKeys.v13660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 7), (blockIndex 161), ByShape.mark7, ByShape.mark161, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 7), (blockIndex 162), ByShape.mark7, ByShape.mark162, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 7), (blockIndex 163), ByShape.mark7, ByShape.mark163, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 7), (blockIndex 164), ByShape.mark7, ByShape.mark164, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 7), (blockIndex 165), ByShape.mark7, ByShape.mark165, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 166), ByShape.mark7, ByShape.mark166, ByShape.template147, [
       (EN.Certificate.SharedKeys.v14082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1312
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13120


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 230), ByShape.mark85, ByShape.mark230, ByShape.template127, [
      (EN.Certificate.SharedKeys.v30230,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
      (EN.Certificate.SharedKeys.v37814,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 85), (blockIndex 231), ByShape.mark85, ByShape.mark231, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 85), (blockIndex 232), ByShape.mark85, ByShape.mark232, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 233), ByShape.mark85, ByShape.mark233, ByShape.template127, [
       (EN.Certificate.SharedKeys.v30232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v37815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 85), (blockIndex 234), ByShape.mark85, ByShape.mark234, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 235), ByShape.mark85, ByShape.mark235, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 236), ByShape.mark85, ByShape.mark236, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 237), ByShape.mark85, ByShape.mark237, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 238), ByShape.mark85, ByShape.mark238, ByShape.template128, [
       (EN.Certificate.SharedKeys.v33991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 239), ByShape.mark85, ByShape.mark239, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 240), ByShape.mark85, ByShape.mark240, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v40187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 241), ByShape.mark85, ByShape.mark241, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 242), ByShape.mark85, ByShape.mark242, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 243), ByShape.mark85, ByShape.mark243, ByShape.template128, [
       (EN.Certificate.SharedKeys.v34022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v40196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 85), (blockIndex 244), ByShape.mark85, ByShape.mark244, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 85), (blockIndex 245), ByShape.mark85, ByShape.mark245, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 85), (blockIndex 246), ByShape.mark85, ByShape.mark246, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 85), (blockIndex 247), ByShape.mark85, ByShape.mark247, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 85), (blockIndex 248), ByShape.mark85, ByShape.mark248, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 249), ByShape.mark85, ByShape.mark249, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 85), (blockIndex 250), ByShape.mark85, ByShape.mark250, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 85), (blockIndex 251), ByShape.mark85, ByShape.mark251, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 85), (blockIndex 252), ByShape.mark85, ByShape.mark252, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 85), (blockIndex 253), ByShape.mark85, ByShape.mark253, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 254), ByShape.mark85, ByShape.mark254, ByShape.template129, [
       (EN.Certificate.SharedKeys.v34387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 85), (blockIndex 255), ByShape.mark85, ByShape.mark255, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 85), (blockIndex 256), ByShape.mark85, ByShape.mark256, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove481),
       (EN.Certificate.SharedKeys.v42235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1145)]⟩,
     ⟨(blockIndex 85), (blockIndex 257), ByShape.mark85, ByShape.mark257, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 85), (blockIndex 258), ByShape.mark85, ByShape.mark258, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove481),
       (EN.Certificate.SharedKeys.v42252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1145)]⟩,
     ⟨(blockIndex 85), (blockIndex 259), ByShape.mark85, ByShape.mark259, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 85), (blockIndex 260), ByShape.mark85, ByShape.mark260, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 85), (blockIndex 261), ByShape.mark85, ByShape.mark261, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13120
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13152


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 262), ByShape.mark85, ByShape.mark262, ByShape.template130, [
      (EN.Certificate.SharedKeys.v40946,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
      (EN.Certificate.SharedKeys.v42262,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1144)]⟩,
     ⟨(blockIndex 85), (blockIndex 263), ByShape.mark85, ByShape.mark263, ByShape.template130, [
       (EN.Certificate.SharedKeys.v40947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v42264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1145)]⟩,
     ⟨(blockIndex 85), (blockIndex 264), ByShape.mark85, ByShape.mark264, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 85), (blockIndex 265), ByShape.mark85, ByShape.mark265, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove485),
       (EN.Certificate.SharedKeys.v42295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1149)]⟩,
     ⟨(blockIndex 85), (blockIndex 266), ByShape.mark85, ByShape.mark266, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 85), (blockIndex 267), ByShape.mark85, ByShape.mark267, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove485),
       (EN.Certificate.SharedKeys.v42312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1149)]⟩,
     ⟨(blockIndex 85), (blockIndex 268), ByShape.mark85, ByShape.mark268, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 85), (blockIndex 269), ByShape.mark85, ByShape.mark269, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 85), (blockIndex 270), ByShape.mark85, ByShape.mark270, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 85), (blockIndex 271), ByShape.mark85, ByShape.mark271, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 85), (blockIndex 272), ByShape.mark85, ByShape.mark272, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1148)]⟩,
     ⟨(blockIndex 85), (blockIndex 273), ByShape.mark85, ByShape.mark273, ByShape.template131, [
       (EN.Certificate.SharedKeys.v41114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove484),
       (EN.Certificate.SharedKeys.v42324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1149)]⟩,
     ⟨(blockIndex 85), (blockIndex 274), ByShape.mark85, ByShape.mark274, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 275), ByShape.mark85, ByShape.mark275, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 276), ByShape.mark85, ByShape.mark276, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 277), ByShape.mark85, ByShape.mark277, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 278), ByShape.mark85, ByShape.mark278, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 279), ByShape.mark85, ByShape.mark279, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 280), ByShape.mark85, ByShape.mark280, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 281), ByShape.mark85, ByShape.mark281, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 282), ByShape.mark85, ByShape.mark282, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 283), ByShape.mark85, ByShape.mark283, ByShape.template132, [
       (EN.Certificate.SharedKeys.v41339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove487),
       (EN.Certificate.SharedKeys.v42647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1152)]⟩,
     ⟨(blockIndex 85), (blockIndex 284), ByShape.mark85, ByShape.mark284, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 285), ByShape.mark85, ByShape.mark285, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 286), ByShape.mark85, ByShape.mark286, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 287), ByShape.mark85, ByShape.mark287, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 288), ByShape.mark85, ByShape.mark288, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 289), ByShape.mark85, ByShape.mark289, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 290), ByShape.mark85, ByShape.mark290, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 291), ByShape.mark85, ByShape.mark291, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove490),
       (EN.Certificate.SharedKeys.v42746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 292), ByShape.mark85, ByShape.mark292, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 293), ByShape.mark85, ByShape.mark293, ByShape.template133, [
       (EN.Certificate.SharedKeys.v41453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
       (EN.Certificate.SharedKeys.v42761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13152
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13184


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 294), ByShape.mark85, ByShape.mark294, ByShape.template133, [
      (EN.Certificate.SharedKeys.v41454,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove489),
      (EN.Certificate.SharedKeys.v42767,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1155)]⟩,
     ⟨(blockIndex 85), (blockIndex 295), ByShape.mark85, ByShape.mark295, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 296), ByShape.mark85, ByShape.mark296, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 297), ByShape.mark85, ByShape.mark297, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 298), ByShape.mark85, ByShape.mark298, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 299), ByShape.mark85, ByShape.mark299, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 300), ByShape.mark85, ByShape.mark300, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 301), ByShape.mark85, ByShape.mark301, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 302), ByShape.mark85, ByShape.mark302, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 303), ByShape.mark85, ByShape.mark303, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 304), ByShape.mark85, ByShape.mark304, ByShape.template134, [
       (EN.Certificate.SharedKeys.v41347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v42643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1184)]⟩,
     ⟨(blockIndex 85), (blockIndex 305), ByShape.mark85, ByShape.mark305, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 306), ByShape.mark85, ByShape.mark306, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 307), ByShape.mark85, ByShape.mark307, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 308), ByShape.mark85, ByShape.mark308, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 309), ByShape.mark85, ByShape.mark309, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v42679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 310), ByShape.mark85, ByShape.mark310, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 311), ByShape.mark85, ByShape.mark311, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 312), ByShape.mark85, ByShape.mark312, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 313), ByShape.mark85, ByShape.mark313, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v42748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 314), ByShape.mark85, ByShape.mark314, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 315), ByShape.mark85, ByShape.mark315, ByShape.template135, [
       (EN.Certificate.SharedKeys.v41457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v42763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1187)]⟩,
     ⟨(blockIndex 85), (blockIndex 316), ByShape.mark85, ByShape.mark316, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 85), (blockIndex 317), ByShape.mark85, ByShape.mark317, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove518),
       (EN.Certificate.SharedKeys.v42799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1191)]⟩,
     ⟨(blockIndex 85), (blockIndex 318), ByShape.mark85, ByShape.mark318, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 85), (blockIndex 319), ByShape.mark85, ByShape.mark319, ByShape.template136, [
       (EN.Certificate.SharedKeys.v41997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove518),
       (EN.Certificate.SharedKeys.v42815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1191)]⟩,
     ⟨(blockIndex 85), (blockIndex 320), ByShape.mark85, ByShape.mark320, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 85), (blockIndex 321), ByShape.mark85, ByShape.mark321, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 85), (blockIndex 322), ByShape.mark85, ByShape.mark322, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1192)]⟩,
     ⟨(blockIndex 85), (blockIndex 323), ByShape.mark85, ByShape.mark323, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1190)]⟩,
     ⟨(blockIndex 85), (blockIndex 324), ByShape.mark85, ByShape.mark324, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove518),
       (EN.Certificate.SharedKeys.v42799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1193)]⟩,
     ⟨(blockIndex 85), (blockIndex 325), ByShape.mark85, ByShape.mark325, ByShape.template136, [
       (EN.Certificate.SharedKeys.v42024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
       (EN.Certificate.SharedKeys.v42813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1192)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13184
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13216


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 326), ByShape.mark85, ByShape.mark326, ByShape.template136, [
      (EN.Certificate.SharedKeys.v42025,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove517),
      (EN.Certificate.SharedKeys.v42815,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1193)]⟩,
     ⟨(blockIndex 85), (blockIndex 327), ByShape.mark85, ByShape.mark327, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 85), (blockIndex 328), ByShape.mark85, ByShape.mark328, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove525),
       (EN.Certificate.SharedKeys.v42846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1201)]⟩,
     ⟨(blockIndex 85), (blockIndex 329), ByShape.mark85, ByShape.mark329, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 85), (blockIndex 330), ByShape.mark85, ByShape.mark330, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove525),
       (EN.Certificate.SharedKeys.v42862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1201)]⟩,
     ⟨(blockIndex 85), (blockIndex 331), ByShape.mark85, ByShape.mark331, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
       (EN.Certificate.SharedKeys.v42831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 85), (blockIndex 332), ByShape.mark85, ByShape.mark332, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 85), (blockIndex 333), ByShape.mark85, ByShape.mark333, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 85), (blockIndex 334), ByShape.mark85, ByShape.mark334, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove524),
       (EN.Certificate.SharedKeys.v42844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1202)]⟩,
     ⟨(blockIndex 85), (blockIndex 335), ByShape.mark85, ByShape.mark335, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1200)]⟩,
     ⟨(blockIndex 85), (blockIndex 336), ByShape.mark85, ByShape.mark336, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove527),
       (EN.Certificate.SharedKeys.v42846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1203)]⟩,
     ⟨(blockIndex 85), (blockIndex 337), ByShape.mark85, ByShape.mark337, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove526),
       (EN.Certificate.SharedKeys.v42860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1202)]⟩,
     ⟨(blockIndex 85), (blockIndex 338), ByShape.mark85, ByShape.mark338, ByShape.template137, [
       (EN.Certificate.SharedKeys.v42057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove523),
       (EN.Certificate.SharedKeys.v42862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1203)]⟩,
     ⟨(blockIndex 86), (blockIndex 86), ByShape.mark86, ByShape.mark86, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 86), (blockIndex 87), ByShape.mark86, ByShape.mark87, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 86), (blockIndex 88), ByShape.mark86, ByShape.mark88, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v32025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 86), (blockIndex 89), ByShape.mark86, ByShape.mark89, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 90), ByShape.mark86, ByShape.mark90, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 86), (blockIndex 91), ByShape.mark86, ByShape.mark91, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 86), (blockIndex 92), ByShape.mark86, ByShape.mark92, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 86), (blockIndex 93), ByShape.mark86, ByShape.mark93, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 94), ByShape.mark86, ByShape.mark94, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 86), (blockIndex 95), ByShape.mark86, ByShape.mark95, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 86), (blockIndex 96), ByShape.mark86, ByShape.mark96, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 86), (blockIndex 97), ByShape.mark86, ByShape.mark97, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 98), ByShape.mark86, ByShape.mark98, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 86), (blockIndex 99), ByShape.mark86, ByShape.mark99, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 100), ByShape.mark86, ByShape.mark100, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 86), (blockIndex 101), ByShape.mark86, ByShape.mark101, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 86), (blockIndex 102), ByShape.mark86, ByShape.mark102, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 86), (blockIndex 103), ByShape.mark86, ByShape.mark103, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 86), (blockIndex 104), ByShape.mark86, ByShape.mark104, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13216
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives13248


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 105), ByShape.mark86, ByShape.mark105, ByShape.template114, [
      (EN.Certificate.SharedKeys.v28869,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
      (EN.Certificate.SharedKeys.v37455,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 86), (blockIndex 106), ByShape.mark86, ByShape.mark106, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 86), (blockIndex 107), ByShape.mark86, ByShape.mark107, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 86), (blockIndex 108), ByShape.mark86, ByShape.mark108, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 86), (blockIndex 109), ByShape.mark86, ByShape.mark109, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 86), (blockIndex 110), ByShape.mark86, ByShape.mark110, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 86), (blockIndex 111), ByShape.mark86, ByShape.mark111, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 86), (blockIndex 112), ByShape.mark86, ByShape.mark112, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 86), (blockIndex 113), ByShape.mark86, ByShape.mark113, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 86), (blockIndex 114), ByShape.mark86, ByShape.mark114, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 86), (blockIndex 115), ByShape.mark86, ByShape.mark115, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 86), (blockIndex 116), ByShape.mark86, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 86), (blockIndex 117), ByShape.mark86, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 86), (blockIndex 118), ByShape.mark86, ByShape.mark118, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 86), (blockIndex 119), ByShape.mark86, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 86), (blockIndex 120), ByShape.mark86, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 86), (blockIndex 121), ByShape.mark86, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v29444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 86), (blockIndex 122), ByShape.mark86, ByShape.mark122, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 86), (blockIndex 123), ByShape.mark86, ByShape.mark123, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 86), (blockIndex 124), ByShape.mark86, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 86), (blockIndex 125), ByShape.mark86, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 86), (blockIndex 126), ByShape.mark86, ByShape.mark126, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 86), (blockIndex 127), ByShape.mark86, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 86), (blockIndex 128), ByShape.mark86, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 86), (blockIndex 129), ByShape.mark86, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 86), (blockIndex 130), ByShape.mark86, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 86), (blockIndex 131), ByShape.mark86, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v30225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 86), (blockIndex 132), ByShape.mark86, ByShape.mark132, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 86), (blockIndex 133), ByShape.mark86, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 86), (blockIndex 134), ByShape.mark86, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 86), (blockIndex 135), ByShape.mark86, ByShape.mark135, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 86), (blockIndex 136), ByShape.mark86, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v32825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v39401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove825)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives13248
end
end
end
