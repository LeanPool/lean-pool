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
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P060

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock344.B0090 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8192


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 117), ByShape.mark49, ByShape.mark117, ByShape.template457, [
      (EN.Certificate.SharedKeys.v22215,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
      (EN.Certificate.SharedKeys.v32208,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 49), (blockIndex 118), ByShape.mark49, ByShape.mark118, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 49), (blockIndex 119), ByShape.mark49, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 49), (blockIndex 120), ByShape.mark49, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 49), (blockIndex 121), ByShape.mark49, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 49), (blockIndex 122), ByShape.mark49, ByShape.mark122, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 49), (blockIndex 123), ByShape.mark49, ByShape.mark123, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 49), (blockIndex 124), ByShape.mark49, ByShape.mark124, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 49), (blockIndex 125), ByShape.mark49, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 49), (blockIndex 126), ByShape.mark49, ByShape.mark126, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 49), (blockIndex 127), ByShape.mark49, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v32686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 49), (blockIndex 128), ByShape.mark49, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 49), (blockIndex 129), ByShape.mark49, ByShape.mark129, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 49), (blockIndex 130), ByShape.mark49, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 49), (blockIndex 131), ByShape.mark49, ByShape.mark131, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v32652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 49), (blockIndex 132), ByShape.mark49, ByShape.mark132, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 49), (blockIndex 133), ByShape.mark49, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 49), (blockIndex 134), ByShape.mark49, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 49), (blockIndex 135), ByShape.mark49, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 49), (blockIndex 136), ByShape.mark49, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25871,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 49), (blockIndex 137), ByShape.mark49, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25910,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 49), (blockIndex 138), ByShape.mark49, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25906,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 49), (blockIndex 139), ByShape.mark49, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25880,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 49), (blockIndex 140), ByShape.mark49, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25888,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 49), (blockIndex 141), ByShape.mark49, ByShape.mark141, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 49), (blockIndex 142), ByShape.mark49, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26882,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 143), ByShape.mark49, ByShape.mark143, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26893,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 144), ByShape.mark49, ByShape.mark144, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26897,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 145), ByShape.mark49, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26888,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 146), ByShape.mark49, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 147), ByShape.mark49, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26902,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 148), ByShape.mark49, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26900,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8192
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8224


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 149), ByShape.mark49, ByShape.mark149, ByShape.template460, [
      (EN.Certificate.SharedKeys.v26867,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
      (EN.Certificate.SharedKeys.v33289,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 150), ByShape.mark49, ByShape.mark150, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26858,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 151), ByShape.mark49, ByShape.mark151, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26903,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 152), ByShape.mark49, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 49), (blockIndex 153), ByShape.mark49, ByShape.mark153, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 154), ByShape.mark49, ByShape.mark154, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 49), (blockIndex 155), ByShape.mark49, ByShape.mark155, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 156), ByShape.mark49, ByShape.mark156, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 49), (blockIndex 157), ByShape.mark49, ByShape.mark157, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 158), ByShape.mark49, ByShape.mark158, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 49), (blockIndex 159), ByShape.mark49, ByShape.mark159, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 160), ByShape.mark49, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 49), (blockIndex 161), ByShape.mark49, ByShape.mark161, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 162), ByShape.mark49, ByShape.mark162, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 49), (blockIndex 163), ByShape.mark49, ByShape.mark163, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 164), ByShape.mark49, ByShape.mark164, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 165), ByShape.mark49, ByShape.mark165, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 49), (blockIndex 166), ByShape.mark49, ByShape.mark166, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 49), (blockIndex 167), ByShape.mark49, ByShape.mark167, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 49), (blockIndex 168), ByShape.mark49, ByShape.mark168, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 49), (blockIndex 169), ByShape.mark49, ByShape.mark169, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 49), (blockIndex 170), ByShape.mark49, ByShape.mark170, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 49), (blockIndex 171), ByShape.mark49, ByShape.mark171, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 49), (blockIndex 172), ByShape.mark49, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 49), (blockIndex 173), ByShape.mark49, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 49), (blockIndex 174), ByShape.mark49, ByShape.mark174, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 49), (blockIndex 175), ByShape.mark49, ByShape.mark175, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 49), (blockIndex 176), ByShape.mark49, ByShape.mark176, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 49), (blockIndex 177), ByShape.mark49, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 49), (blockIndex 178), ByShape.mark49, ByShape.mark178, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 49), (blockIndex 179), ByShape.mark49, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 49), (blockIndex 180), ByShape.mark49, ByShape.mark180, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8224
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8256


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 181), ByShape.mark49, ByShape.mark181, ByShape.template465, [
      (EN.Certificate.SharedKeys.v23265,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
      (EN.Certificate.SharedKeys.v31759,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 49), (blockIndex 182), ByShape.mark49, ByShape.mark182, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 49), (blockIndex 183), ByShape.mark49, ByShape.mark183, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 49), (blockIndex 184), ByShape.mark49, ByShape.mark184, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v31752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 49), (blockIndex 185), ByShape.mark49, ByShape.mark185, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 49), (blockIndex 186), ByShape.mark49, ByShape.mark186, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 49), (blockIndex 187), ByShape.mark49, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23277,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 49), (blockIndex 188), ByShape.mark49, ByShape.mark188, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 49), (blockIndex 189), ByShape.mark49, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 49), (blockIndex 190), ByShape.mark49, ByShape.mark190, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v28577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 49), (blockIndex 191), ByShape.mark49, ByShape.mark191, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 49), (blockIndex 192), ByShape.mark49, ByShape.mark192, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 49), (blockIndex 193), ByShape.mark49, ByShape.mark193, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 49), (blockIndex 194), ByShape.mark49, ByShape.mark194, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 49), (blockIndex 195), ByShape.mark49, ByShape.mark195, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 49), (blockIndex 196), ByShape.mark49, ByShape.mark196, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v28542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 49), (blockIndex 197), ByShape.mark49, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 49), (blockIndex 198), ByShape.mark49, ByShape.mark198, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19754,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 199), ByShape.mark49, ByShape.mark199, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 200), ByShape.mark49, ByShape.mark200, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 201), ByShape.mark49, ByShape.mark201, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v29247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 202), ByShape.mark49, ByShape.mark202, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 203), ByShape.mark49, ByShape.mark203, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 204), ByShape.mark49, ByShape.mark204, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 205), ByShape.mark49, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v29213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 206), ByShape.mark49, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 207), ByShape.mark49, ByShape.mark207, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 49), (blockIndex 208), ByShape.mark49, ByShape.mark208, ByShape.template468, [
       (EN.Certificate.SharedKeys.v23001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 49), (blockIndex 209), ByShape.mark49, ByShape.mark209, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 49), (blockIndex 210), ByShape.mark49, ByShape.mark210, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 49), (blockIndex 211), ByShape.mark49, ByShape.mark211, ByShape.template468, [
       (EN.Certificate.SharedKeys.v23004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 49), (blockIndex 212), ByShape.mark49, ByShape.mark212, ByShape.template468, [
       (EN.Certificate.SharedKeys.v23005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8256
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8288


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 213), ByShape.mark49, ByShape.mark213, ByShape.template468, [
      (EN.Certificate.SharedKeys.v22979,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
      (EN.Certificate.SharedKeys.v31436,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 49), (blockIndex 214), ByShape.mark49, ByShape.mark214, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 49), (blockIndex 215), ByShape.mark49, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v23006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 49), (blockIndex 216), ByShape.mark49, ByShape.mark216, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 217), ByShape.mark49, ByShape.mark217, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 218), ByShape.mark49, ByShape.mark218, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 219), ByShape.mark49, ByShape.mark219, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v31818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 220), ByShape.mark49, ByShape.mark220, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 221), ByShape.mark49, ByShape.mark221, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 222), ByShape.mark49, ByShape.mark222, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 223), ByShape.mark49, ByShape.mark223, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 224), ByShape.mark49, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v31780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 225), ByShape.mark49, ByShape.mark225, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 49), (blockIndex 226), ByShape.mark49, ByShape.mark226, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove985)]⟩,
     ⟨(blockIndex 49), (blockIndex 227), ByShape.mark49, ByShape.mark227, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 49), (blockIndex 228), ByShape.mark49, ByShape.mark228, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 49), (blockIndex 229), ByShape.mark49, ByShape.mark229, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 49), (blockIndex 230), ByShape.mark49, ByShape.mark230, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 49), (blockIndex 231), ByShape.mark49, ByShape.mark231, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 49), (blockIndex 232), ByShape.mark49, ByShape.mark232, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove985)]⟩,
     ⟨(blockIndex 49), (blockIndex 233), ByShape.mark49, ByShape.mark233, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove985)]⟩,
     ⟨(blockIndex 49), (blockIndex 234), ByShape.mark49, ByShape.mark234, ByShape.template471, [
       (EN.Certificate.SharedKeys.v27009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove387),
       (EN.Certificate.SharedKeys.v33433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 49), (blockIndex 235), ByShape.mark49, ByShape.mark235, ByShape.template471, [
       (EN.Certificate.SharedKeys.v27008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 49), (blockIndex 236), ByShape.mark49, ByShape.mark236, ByShape.template471, [
       (EN.Certificate.SharedKeys.v27003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 49), (blockIndex 237), ByShape.mark49, ByShape.mark237, ByShape.template471, [
       (EN.Certificate.SharedKeys.v27004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove387),
       (EN.Certificate.SharedKeys.v33384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 49), (blockIndex 238), ByShape.mark49, ByShape.mark238, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove387),
       (EN.Certificate.SharedKeys.v33418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 49), (blockIndex 239), ByShape.mark49, ByShape.mark239, ByShape.template471, [
       (EN.Certificate.SharedKeys.v27012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 49), (blockIndex 240), ByShape.mark49, ByShape.mark240, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 49), (blockIndex 241), ByShape.mark49, ByShape.mark241, ByShape.template471, [
       (EN.Certificate.SharedKeys.v27013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 49), (blockIndex 242), ByShape.mark49, ByShape.mark242, ByShape.template471, [
       (EN.Certificate.SharedKeys.v27011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 49), (blockIndex 243), ByShape.mark49, ByShape.mark243, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 49), (blockIndex 244), ByShape.mark49, ByShape.mark244, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8288
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8320


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 245), ByShape.mark49, ByShape.mark245, ByShape.template472, [
      (EN.Certificate.SharedKeys.v30514,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
      (EN.Certificate.SharedKeys.v33580,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 49), (blockIndex 246), ByShape.mark49, ByShape.mark246, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 49), (blockIndex 247), ByShape.mark49, ByShape.mark247, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 49), (blockIndex 248), ByShape.mark49, ByShape.mark248, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v33528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 49), (blockIndex 249), ByShape.mark49, ByShape.mark249, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 49), (blockIndex 250), ByShape.mark49, ByShape.mark250, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v33547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 49), (blockIndex 251), ByShape.mark49, ByShape.mark251, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v33538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 49), (blockIndex 252), ByShape.mark49, ByShape.mark252, ByShape.template473, [
       (EN.Certificate.SharedKeys.v31007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 253), ByShape.mark49, ByShape.mark253, ByShape.template473, [
       (EN.Certificate.SharedKeys.v31015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 254), ByShape.mark49, ByShape.mark254, ByShape.template473, [
       (EN.Certificate.SharedKeys.v31012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 255), ByShape.mark49, ByShape.mark255, ByShape.template473, [
       (EN.Certificate.SharedKeys.v31000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 256), ByShape.mark49, ByShape.mark256, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 257), ByShape.mark49, ByShape.mark257, ByShape.template473, [
       (EN.Certificate.SharedKeys.v31016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 258), ByShape.mark49, ByShape.mark258, ByShape.template473, [
       (EN.Certificate.SharedKeys.v31007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v33684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 259), ByShape.mark49, ByShape.mark259, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 260), ByShape.mark49, ByShape.mark260, ByShape.template473, [
       (EN.Certificate.SharedKeys.v31015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v33703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 261), ByShape.mark49, ByShape.mark261, ByShape.template473, [
       (EN.Certificate.SharedKeys.v31012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v33694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 49), (blockIndex 262), ByShape.mark49, ByShape.mark262, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1037)]⟩,
     ⟨(blockIndex 49), (blockIndex 263), ByShape.mark49, ByShape.mark263, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 49), (blockIndex 264), ByShape.mark49, ByShape.mark264, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 49), (blockIndex 265), ByShape.mark49, ByShape.mark265, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 49), (blockIndex 266), ByShape.mark49, ByShape.mark266, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 49), (blockIndex 267), ByShape.mark49, ByShape.mark267, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 49), (blockIndex 268), ByShape.mark49, ByShape.mark268, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 49), (blockIndex 269), ByShape.mark49, ByShape.mark269, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1037)]⟩,
     ⟨(blockIndex 49), (blockIndex 270), ByShape.mark49, ByShape.mark270, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1037)]⟩,
     ⟨(blockIndex 49), (blockIndex 271), ByShape.mark49, ByShape.mark271, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 49), (blockIndex 272), ByShape.mark49, ByShape.mark272, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 49), (blockIndex 273), ByShape.mark49, ByShape.mark273, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 49), (blockIndex 274), ByShape.mark49, ByShape.mark274, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 49), (blockIndex 275), ByShape.mark49, ByShape.mark275, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 49), (blockIndex 276), ByShape.mark49, ByShape.mark276, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8320
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8352


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 277), ByShape.mark49, ByShape.mark277, ByShape.template475, [
      (EN.Certificate.SharedKeys.v27081,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
      (EN.Certificate.SharedKeys.v33502,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 49), (blockIndex 278), ByShape.mark49, ByShape.mark278, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 49), (blockIndex 279), ByShape.mark49, ByShape.mark279, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 49), (blockIndex 280), ByShape.mark49, ByShape.mark280, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 49), (blockIndex 281), ByShape.mark49, ByShape.mark281, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 282), ByShape.mark49, ByShape.mark282, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 283), ByShape.mark49, ByShape.mark283, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 284), ByShape.mark49, ByShape.mark284, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 285), ByShape.mark49, ByShape.mark285, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 286), ByShape.mark49, ByShape.mark286, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 287), ByShape.mark49, ByShape.mark287, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 288), ByShape.mark49, ByShape.mark288, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 289), ByShape.mark49, ByShape.mark289, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 290), ByShape.mark49, ByShape.mark290, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 49), (blockIndex 291), ByShape.mark49, ByShape.mark291, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 292), ByShape.mark49, ByShape.mark292, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 293), ByShape.mark49, ByShape.mark293, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 294), ByShape.mark49, ByShape.mark294, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 295), ByShape.mark49, ByShape.mark295, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 296), ByShape.mark49, ByShape.mark296, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 297), ByShape.mark49, ByShape.mark297, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 298), ByShape.mark49, ByShape.mark298, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 299), ByShape.mark49, ByShape.mark299, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 300), ByShape.mark49, ByShape.mark300, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 49), (blockIndex 301), ByShape.mark49, ByShape.mark301, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 50), (blockIndex 50), ByShape.mark50, ByShape.mark50, ByShape.template416, [
       (EN.Certificate.SharedKeys.v02777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 50), (blockIndex 51), ByShape.mark50, ByShape.mark51, ByShape.template417, [
       (EN.Certificate.SharedKeys.v06262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 50), (blockIndex 52), ByShape.mark50, ByShape.mark52, ByShape.template417, [
       (EN.Certificate.SharedKeys.v06269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 50), (blockIndex 53), ByShape.mark50, ByShape.mark53, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 50), (blockIndex 54), ByShape.mark50, ByShape.mark54, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 50), (blockIndex 55), ByShape.mark50, ByShape.mark55, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 50), (blockIndex 56), ByShape.mark50, ByShape.mark56, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8352
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8384


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 57), ByShape.mark50, ByShape.mark57, ByShape.template418, [
      (EN.Certificate.SharedKeys.v07833,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 50), (blockIndex 58), ByShape.mark50, ByShape.mark58, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07859,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 50), (blockIndex 59), ByShape.mark50, ByShape.mark59, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 50), (blockIndex 60), ByShape.mark50, ByShape.mark60, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07852,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 50), (blockIndex 61), ByShape.mark50, ByShape.mark61, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 50), (blockIndex 62), ByShape.mark50, ByShape.mark62, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 50), (blockIndex 63), ByShape.mark50, ByShape.mark63, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 50), (blockIndex 64), ByShape.mark50, ByShape.mark64, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 50), (blockIndex 65), ByShape.mark50, ByShape.mark65, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 50), (blockIndex 66), ByShape.mark50, ByShape.mark66, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 50), (blockIndex 67), ByShape.mark50, ByShape.mark67, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 50), (blockIndex 68), ByShape.mark50, ByShape.mark68, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 50), (blockIndex 69), ByShape.mark50, ByShape.mark69, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 50), (blockIndex 70), ByShape.mark50, ByShape.mark70, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 50), (blockIndex 71), ByShape.mark50, ByShape.mark71, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 50), (blockIndex 72), ByShape.mark50, ByShape.mark72, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 50), (blockIndex 73), ByShape.mark50, ByShape.mark73, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 50), (blockIndex 74), ByShape.mark50, ByShape.mark74, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 50), (blockIndex 75), ByShape.mark50, ByShape.mark75, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 50), (blockIndex 76), ByShape.mark50, ByShape.mark76, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 50), (blockIndex 77), ByShape.mark50, ByShape.mark77, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 50), (blockIndex 78), ByShape.mark50, ByShape.mark78, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 50), (blockIndex 79), ByShape.mark50, ByShape.mark79, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 50), (blockIndex 80), ByShape.mark50, ByShape.mark80, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 50), (blockIndex 81), ByShape.mark50, ByShape.mark81, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 50), (blockIndex 82), ByShape.mark50, ByShape.mark82, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 50), (blockIndex 83), ByShape.mark50, ByShape.mark83, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 50), (blockIndex 84), ByShape.mark50, ByShape.mark84, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 50), (blockIndex 85), ByShape.mark50, ByShape.mark85, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 50), (blockIndex 86), ByShape.mark50, ByShape.mark86, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 50), (blockIndex 87), ByShape.mark50, ByShape.mark87, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 50), (blockIndex 88), ByShape.mark50, ByShape.mark88, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8384
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8416


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 89), ByShape.mark50, ByShape.mark89, ByShape.template422, [
      (EN.Certificate.SharedKeys.v06258,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 50), (blockIndex 90), ByShape.mark50, ByShape.mark90, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 50), (blockIndex 91), ByShape.mark50, ByShape.mark91, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 50), (blockIndex 92), ByShape.mark50, ByShape.mark92, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 50), (blockIndex 93), ByShape.mark50, ByShape.mark93, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 50), (blockIndex 94), ByShape.mark50, ByShape.mark94, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 50), (blockIndex 95), ByShape.mark50, ByShape.mark95, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 50), (blockIndex 96), ByShape.mark50, ByShape.mark96, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 50), (blockIndex 97), ByShape.mark50, ByShape.mark97, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 50), (blockIndex 98), ByShape.mark50, ByShape.mark98, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 50), (blockIndex 99), ByShape.mark50, ByShape.mark99, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 50), (blockIndex 100), ByShape.mark50, ByShape.mark100, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 50), (blockIndex 101), ByShape.mark50, ByShape.mark101, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 50), (blockIndex 102), ByShape.mark50, ByShape.mark102, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 50), (blockIndex 103), ByShape.mark50, ByShape.mark103, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 50), (blockIndex 104), ByShape.mark50, ByShape.mark104, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 50), (blockIndex 105), ByShape.mark50, ByShape.mark105, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 50), (blockIndex 106), ByShape.mark50, ByShape.mark106, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 50), (blockIndex 107), ByShape.mark50, ByShape.mark107, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 50), (blockIndex 108), ByShape.mark50, ByShape.mark108, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 50), (blockIndex 109), ByShape.mark50, ByShape.mark109, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 50), (blockIndex 110), ByShape.mark50, ByShape.mark110, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 50), (blockIndex 111), ByShape.mark50, ByShape.mark111, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 50), (blockIndex 112), ByShape.mark50, ByShape.mark112, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 50), (blockIndex 113), ByShape.mark50, ByShape.mark113, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 50), (blockIndex 114), ByShape.mark50, ByShape.mark114, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 50), (blockIndex 115), ByShape.mark50, ByShape.mark115, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 50), (blockIndex 116), ByShape.mark50, ByShape.mark116, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 50), (blockIndex 117), ByShape.mark50, ByShape.mark117, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 50), (blockIndex 118), ByShape.mark50, ByShape.mark118, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 50), (blockIndex 119), ByShape.mark50, ByShape.mark119, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 50), (blockIndex 120), ByShape.mark50, ByShape.mark120, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8416
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8448


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 121), ByShape.mark50, ByShape.mark121, ByShape.template426, [
      (EN.Certificate.SharedKeys.v12520,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 50), (blockIndex 122), ByShape.mark50, ByShape.mark122, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 50), (blockIndex 123), ByShape.mark50, ByShape.mark123, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 50), (blockIndex 124), ByShape.mark50, ByShape.mark124, ByShape.template427, [
       (EN.Certificate.SharedKeys.v12865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 50), (blockIndex 125), ByShape.mark50, ByShape.mark125, ByShape.template427, [
       (EN.Certificate.SharedKeys.v12912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 50), (blockIndex 126), ByShape.mark50, ByShape.mark126, ByShape.template427, [
       (EN.Certificate.SharedKeys.v12951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 50), (blockIndex 127), ByShape.mark50, ByShape.mark127, ByShape.template427, [
       (EN.Certificate.SharedKeys.v12919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 50), (blockIndex 128), ByShape.mark50, ByShape.mark128, ByShape.template427, [
       (EN.Certificate.SharedKeys.v12976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 50), (blockIndex 129), ByShape.mark50, ByShape.mark129, ByShape.template427, [
       (EN.Certificate.SharedKeys.v12995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 50), (blockIndex 130), ByShape.mark50, ByShape.mark130, ByShape.template427, [
       (EN.Certificate.SharedKeys.v13008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 50), (blockIndex 131), ByShape.mark50, ByShape.mark131, ByShape.template427, [
       (EN.Certificate.SharedKeys.v13014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 50), (blockIndex 132), ByShape.mark50, ByShape.mark132, ByShape.template427, [
       (EN.Certificate.SharedKeys.v13021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 50), (blockIndex 133), ByShape.mark50, ByShape.mark133, ByShape.template428, [
       (EN.Certificate.SharedKeys.v12864,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 50), (blockIndex 134), ByShape.mark50, ByShape.mark134, ByShape.template428, [
       (EN.Certificate.SharedKeys.v12975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 50), (blockIndex 135), ByShape.mark50, ByShape.mark135, ByShape.template428, [
       (EN.Certificate.SharedKeys.v12994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 50), (blockIndex 136), ByShape.mark50, ByShape.mark136, ByShape.template428, [
       (EN.Certificate.SharedKeys.v12911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 50), (blockIndex 137), ByShape.mark50, ByShape.mark137, ByShape.template428, [
       (EN.Certificate.SharedKeys.v12950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 50), (blockIndex 138), ByShape.mark50, ByShape.mark138, ByShape.template428, [
       (EN.Certificate.SharedKeys.v12917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 50), (blockIndex 139), ByShape.mark50, ByShape.mark139, ByShape.template428, [
       (EN.Certificate.SharedKeys.v13007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 50), (blockIndex 140), ByShape.mark50, ByShape.mark140, ByShape.template428, [
       (EN.Certificate.SharedKeys.v13020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 50), (blockIndex 141), ByShape.mark50, ByShape.mark141, ByShape.template428, [
       (EN.Certificate.SharedKeys.v13013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 50), (blockIndex 142), ByShape.mark50, ByShape.mark142, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 50), (blockIndex 143), ByShape.mark50, ByShape.mark143, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 144), ByShape.mark50, ByShape.mark144, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 145), ByShape.mark50, ByShape.mark145, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 146), ByShape.mark50, ByShape.mark146, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 50), (blockIndex 147), ByShape.mark50, ByShape.mark147, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 50), (blockIndex 148), ByShape.mark50, ByShape.mark148, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 50), (blockIndex 149), ByShape.mark50, ByShape.mark149, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 50), (blockIndex 150), ByShape.mark50, ByShape.mark150, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 151), ByShape.mark50, ByShape.mark151, ByShape.template429, [
       (EN.Certificate.SharedKeys.v13816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 50), (blockIndex 152), ByShape.mark50, ByShape.mark152, ByShape.template430, [
       (EN.Certificate.SharedKeys.v02611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8448
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8480


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 153), ByShape.mark50, ByShape.mark153, ByShape.template431, [
      (EN.Certificate.SharedKeys.v08310,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 50), (blockIndex 154), ByShape.mark50, ByShape.mark154, ByShape.template430, [
       (EN.Certificate.SharedKeys.v02703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 50), (blockIndex 155), ByShape.mark50, ByShape.mark155, ByShape.template431, [
       (EN.Certificate.SharedKeys.v08329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 50), (blockIndex 156), ByShape.mark50, ByShape.mark156, ByShape.template430, [
       (EN.Certificate.SharedKeys.v02758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 50), (blockIndex 157), ByShape.mark50, ByShape.mark157, ByShape.template431, [
       (EN.Certificate.SharedKeys.v08271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 50), (blockIndex 158), ByShape.mark50, ByShape.mark158, ByShape.template430, [
       (EN.Certificate.SharedKeys.v02700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 50), (blockIndex 159), ByShape.mark50, ByShape.mark159, ByShape.template431, [
       (EN.Certificate.SharedKeys.v08327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 50), (blockIndex 160), ByShape.mark50, ByShape.mark160, ByShape.template430, [
       (EN.Certificate.SharedKeys.v02755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 50), (blockIndex 161), ByShape.mark50, ByShape.mark161, ByShape.template431, [
       (EN.Certificate.SharedKeys.v08269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 50), (blockIndex 162), ByShape.mark50, ByShape.mark162, ByShape.template430, [
       (EN.Certificate.SharedKeys.v02776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 50), (blockIndex 163), ByShape.mark50, ByShape.mark163, ByShape.template431, [
       (EN.Certificate.SharedKeys.v08334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 50), (blockIndex 164), ByShape.mark50, ByShape.mark164, ByShape.template431, [
       (EN.Certificate.SharedKeys.v08293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 50), (blockIndex 165), ByShape.mark50, ByShape.mark165, ByShape.template432, [
       (EN.Certificate.SharedKeys.v09901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 166), ByShape.mark50, ByShape.mark166, ByShape.template432, [
       (EN.Certificate.SharedKeys.v09943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 167), ByShape.mark50, ByShape.mark167, ByShape.template432, [
       (EN.Certificate.SharedKeys.v09852,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 168), ByShape.mark50, ByShape.mark168, ByShape.template432, [
       (EN.Certificate.SharedKeys.v09978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 169), ByShape.mark50, ByShape.mark169, ByShape.template432, [
       (EN.Certificate.SharedKeys.v10041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 170), ByShape.mark50, ByShape.mark170, ByShape.template432, [
       (EN.Certificate.SharedKeys.v10006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 171), ByShape.mark50, ByShape.mark171, ByShape.template432, [
       (EN.Certificate.SharedKeys.v10048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 172), ByShape.mark50, ByShape.mark172, ByShape.template432, [
       (EN.Certificate.SharedKeys.v10027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 173), ByShape.mark50, ByShape.mark173, ByShape.template433, [
       (EN.Certificate.SharedKeys.v09899,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 50), (blockIndex 174), ByShape.mark50, ByShape.mark174, ByShape.template433, [
       (EN.Certificate.SharedKeys.v10039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 50), (blockIndex 175), ByShape.mark50, ByShape.mark175, ByShape.template433, [
       (EN.Certificate.SharedKeys.v10004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 50), (blockIndex 176), ByShape.mark50, ByShape.mark176, ByShape.template433, [
       (EN.Certificate.SharedKeys.v09941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 50), (blockIndex 177), ByShape.mark50, ByShape.mark177, ByShape.template433, [
       (EN.Certificate.SharedKeys.v09850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 50), (blockIndex 178), ByShape.mark50, ByShape.mark178, ByShape.template433, [
       (EN.Certificate.SharedKeys.v09976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 50), (blockIndex 179), ByShape.mark50, ByShape.mark179, ByShape.template433, [
       (EN.Certificate.SharedKeys.v10046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 50), (blockIndex 180), ByShape.mark50, ByShape.mark180, ByShape.template433, [
       (EN.Certificate.SharedKeys.v10025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 50), (blockIndex 181), ByShape.mark50, ByShape.mark181, ByShape.template434, [
       (EN.Certificate.SharedKeys.v13048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 182), ByShape.mark50, ByShape.mark182, ByShape.template434, [
       (EN.Certificate.SharedKeys.v13119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 50), (blockIndex 183), ByShape.mark50, ByShape.mark183, ByShape.template434, [
       (EN.Certificate.SharedKeys.v13087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 50), (blockIndex 184), ByShape.mark50, ByShape.mark184, ByShape.template434, [
       (EN.Certificate.SharedKeys.v13087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove35)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8480
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8512


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 185), ByShape.mark50, ByShape.mark185, ByShape.template434, [
      (EN.Certificate.SharedKeys.v13116,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 186), ByShape.mark50, ByShape.mark186, ByShape.template434, [
       (EN.Certificate.SharedKeys.v13083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 187), ByShape.mark50, ByShape.mark187, ByShape.template434, [
       (EN.Certificate.SharedKeys.v13083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 50), (blockIndex 188), ByShape.mark50, ByShape.mark188, ByShape.template434, [
       (EN.Certificate.SharedKeys.v13128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 189), ByShape.mark50, ByShape.mark189, ByShape.template434, [
       (EN.Certificate.SharedKeys.v13132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 190), ByShape.mark50, ByShape.mark190, ByShape.template435, [
       (EN.Certificate.SharedKeys.v10346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 191), ByShape.mark50, ByShape.mark191, ByShape.template435, [
       (EN.Certificate.SharedKeys.v10353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 192), ByShape.mark50, ByShape.mark192, ByShape.template435, [
       (EN.Certificate.SharedKeys.v10325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 193), ByShape.mark50, ByShape.mark193, ByShape.template435, [
       (EN.Certificate.SharedKeys.v10287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 194), ByShape.mark50, ByShape.mark194, ByShape.template435, [
       (EN.Certificate.SharedKeys.v10332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 195), ByShape.mark50, ByShape.mark195, ByShape.template435, [
       (EN.Certificate.SharedKeys.v10313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 196), ByShape.mark50, ByShape.mark196, ByShape.template435, [
       (EN.Certificate.SharedKeys.v10318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 50), (blockIndex 197), ByShape.mark50, ByShape.mark197, ByShape.template435, [
       (EN.Certificate.SharedKeys.v10339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 198), ByShape.mark50, ByShape.mark198, ByShape.template436, [
       (EN.Certificate.SharedKeys.v11154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 50), (blockIndex 199), ByShape.mark50, ByShape.mark199, ByShape.template436, [
       (EN.Certificate.SharedKeys.v11187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 50), (blockIndex 200), ByShape.mark50, ByShape.mark200, ByShape.template436, [
       (EN.Certificate.SharedKeys.v11106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 50), (blockIndex 201), ByShape.mark50, ByShape.mark201, ByShape.template436, [
       (EN.Certificate.SharedKeys.v11154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 50), (blockIndex 202), ByShape.mark50, ByShape.mark202, ByShape.template436, [
       (EN.Certificate.SharedKeys.v11214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 50), (blockIndex 203), ByShape.mark50, ByShape.mark203, ByShape.template436, [
       (EN.Certificate.SharedKeys.v11241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 50), (blockIndex 204), ByShape.mark50, ByShape.mark204, ByShape.template436, [
       (EN.Certificate.SharedKeys.v11234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 50), (blockIndex 205), ByShape.mark50, ByShape.mark205, ByShape.template436, [
       (EN.Certificate.SharedKeys.v11214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 50), (blockIndex 206), ByShape.mark50, ByShape.mark206, ByShape.template436, [
       (EN.Certificate.SharedKeys.v11241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 50), (blockIndex 207), ByShape.mark50, ByShape.mark207, ByShape.template437, [
       (EN.Certificate.SharedKeys.v13496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 50), (blockIndex 208), ByShape.mark50, ByShape.mark208, ByShape.template437, [
       (EN.Certificate.SharedKeys.v13577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 50), (blockIndex 209), ByShape.mark50, ByShape.mark209, ByShape.template437, [
       (EN.Certificate.SharedKeys.v13543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 50), (blockIndex 210), ByShape.mark50, ByShape.mark210, ByShape.template437, [
       (EN.Certificate.SharedKeys.v13478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 50), (blockIndex 211), ByShape.mark50, ByShape.mark211, ByShape.template437, [
       (EN.Certificate.SharedKeys.v13584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 50), (blockIndex 212), ByShape.mark50, ByShape.mark212, ByShape.template437, [
       (EN.Certificate.SharedKeys.v13591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 50), (blockIndex 213), ByShape.mark50, ByShape.mark213, ByShape.template437, [
       (EN.Certificate.SharedKeys.v13572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 50), (blockIndex 214), ByShape.mark50, ByShape.mark214, ByShape.template437, [
       (EN.Certificate.SharedKeys.v13532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 50), (blockIndex 215), ByShape.mark50, ByShape.mark215, ByShape.template437, [
       (EN.Certificate.SharedKeys.v13598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 50), (blockIndex 216), ByShape.mark50, ByShape.mark216, ByShape.template438, [
       (EN.Certificate.SharedKeys.v13872,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8512
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8544


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 217), ByShape.mark50, ByShape.mark217, ByShape.template438, [
      (EN.Certificate.SharedKeys.v13950,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 50), (blockIndex 218), ByShape.mark50, ByShape.mark218, ByShape.template438, [
       (EN.Certificate.SharedKeys.v13918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 50), (blockIndex 219), ByShape.mark50, ByShape.mark219, ByShape.template438, [
       (EN.Certificate.SharedKeys.v13872,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 50), (blockIndex 220), ByShape.mark50, ByShape.mark220, ByShape.template438, [
       (EN.Certificate.SharedKeys.v13983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 50), (blockIndex 221), ByShape.mark50, ByShape.mark221, ByShape.template438, [
       (EN.Certificate.SharedKeys.v14023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 50), (blockIndex 222), ByShape.mark50, ByShape.mark222, ByShape.template438, [
       (EN.Certificate.SharedKeys.v14016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 50), (blockIndex 223), ByShape.mark50, ByShape.mark223, ByShape.template438, [
       (EN.Certificate.SharedKeys.v14010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 50), (blockIndex 224), ByShape.mark50, ByShape.mark224, ByShape.template438, [
       (EN.Certificate.SharedKeys.v13983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 50), (blockIndex 225), ByShape.mark50, ByShape.mark225, ByShape.template438, [
       (EN.Certificate.SharedKeys.v14023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 50), (blockIndex 226), ByShape.mark50, ByShape.mark226, ByShape.template439, [
       (EN.Certificate.SharedKeys.v10342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 227), ByShape.mark50, ByShape.mark227, ByShape.template439, [
       (EN.Certificate.SharedKeys.v10283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 228), ByShape.mark50, ByShape.mark228, ByShape.template439, [
       (EN.Certificate.SharedKeys.v10328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 229), ByShape.mark50, ByShape.mark229, ByShape.template439, [
       (EN.Certificate.SharedKeys.v10349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 230), ByShape.mark50, ByShape.mark230, ByShape.template439, [
       (EN.Certificate.SharedKeys.v10321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 231), ByShape.mark50, ByShape.mark231, ByShape.template439, [
       (EN.Certificate.SharedKeys.v10309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 232), ByShape.mark50, ByShape.mark232, ByShape.template439, [
       (EN.Certificate.SharedKeys.v10315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 50), (blockIndex 233), ByShape.mark50, ByShape.mark233, ByShape.template439, [
       (EN.Certificate.SharedKeys.v10335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 234), ByShape.mark50, ByShape.mark234, ByShape.template440, [
       (EN.Certificate.SharedKeys.v13492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 50), (blockIndex 235), ByShape.mark50, ByShape.mark235, ByShape.template440, [
       (EN.Certificate.SharedKeys.v13473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 236), ByShape.mark50, ByShape.mark236, ByShape.template440, [
       (EN.Certificate.SharedKeys.v13579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 237), ByShape.mark50, ByShape.mark237, ByShape.template440, [
       (EN.Certificate.SharedKeys.v13586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 238), ByShape.mark50, ByShape.mark238, ByShape.template440, [
       (EN.Certificate.SharedKeys.v13574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 50), (blockIndex 239), ByShape.mark50, ByShape.mark239, ByShape.template440, [
       (EN.Certificate.SharedKeys.v13539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 50), (blockIndex 240), ByShape.mark50, ByShape.mark240, ByShape.template440, [
       (EN.Certificate.SharedKeys.v13567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 241), ByShape.mark50, ByShape.mark241, ByShape.template440, [
       (EN.Certificate.SharedKeys.v13527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 242), ByShape.mark50, ByShape.mark242, ByShape.template440, [
       (EN.Certificate.SharedKeys.v13593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 243), ByShape.mark50, ByShape.mark243, ByShape.template441, [
       (EN.Certificate.SharedKeys.v11150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 50), (blockIndex 244), ByShape.mark50, ByShape.mark244, ByShape.template441, [
       (EN.Certificate.SharedKeys.v11210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 50), (blockIndex 245), ByShape.mark50, ByShape.mark245, ByShape.template441, [
       (EN.Certificate.SharedKeys.v11237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 50), (blockIndex 246), ByShape.mark50, ByShape.mark246, ByShape.template441, [
       (EN.Certificate.SharedKeys.v11184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 50), (blockIndex 247), ByShape.mark50, ByShape.mark247, ByShape.template441, [
       (EN.Certificate.SharedKeys.v11103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 50), (blockIndex 248), ByShape.mark50, ByShape.mark248, ByShape.template441, [
       (EN.Certificate.SharedKeys.v11150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8544
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8576


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 249), ByShape.mark50, ByShape.mark249, ByShape.template441, [
      (EN.Certificate.SharedKeys.v11231,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 50), (blockIndex 250), ByShape.mark50, ByShape.mark250, ByShape.template441, [
       (EN.Certificate.SharedKeys.v11210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 50), (blockIndex 251), ByShape.mark50, ByShape.mark251, ByShape.template441, [
       (EN.Certificate.SharedKeys.v11237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 50), (blockIndex 252), ByShape.mark50, ByShape.mark252, ByShape.template442, [
       (EN.Certificate.SharedKeys.v13868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 253), ByShape.mark50, ByShape.mark253, ByShape.template442, [
       (EN.Certificate.SharedKeys.v13979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 254), ByShape.mark50, ByShape.mark254, ByShape.template442, [
       (EN.Certificate.SharedKeys.v14019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 255), ByShape.mark50, ByShape.mark255, ByShape.template442, [
       (EN.Certificate.SharedKeys.v14013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 256), ByShape.mark50, ByShape.mark256, ByShape.template442, [
       (EN.Certificate.SharedKeys.v13947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 257), ByShape.mark50, ByShape.mark257, ByShape.template442, [
       (EN.Certificate.SharedKeys.v13915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 258), ByShape.mark50, ByShape.mark258, ByShape.template442, [
       (EN.Certificate.SharedKeys.v13868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 50), (blockIndex 259), ByShape.mark50, ByShape.mark259, ByShape.template442, [
       (EN.Certificate.SharedKeys.v14007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 260), ByShape.mark50, ByShape.mark260, ByShape.template442, [
       (EN.Certificate.SharedKeys.v13979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 50), (blockIndex 261), ByShape.mark50, ByShape.mark261, ByShape.template442, [
       (EN.Certificate.SharedKeys.v14019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 50), (blockIndex 262), ByShape.mark50, ByShape.mark262, ByShape.template443, [
       (EN.Certificate.SharedKeys.v14676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 50), (blockIndex 263), ByShape.mark50, ByShape.mark263, ByShape.template443, [
       (EN.Certificate.SharedKeys.v14662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 50), (blockIndex 264), ByShape.mark50, ByShape.mark264, ByShape.template443, [
       (EN.Certificate.SharedKeys.v14669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 50), (blockIndex 265), ByShape.mark50, ByShape.mark265, ByShape.template443, [
       (EN.Certificate.SharedKeys.v14665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 50), (blockIndex 266), ByShape.mark50, ByShape.mark266, ByShape.template443, [
       (EN.Certificate.SharedKeys.v14668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 50), (blockIndex 267), ByShape.mark50, ByShape.mark267, ByShape.template443, [
       (EN.Certificate.SharedKeys.v14652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 50), (blockIndex 268), ByShape.mark50, ByShape.mark268, ByShape.template443, [
       (EN.Certificate.SharedKeys.v14658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 50), (blockIndex 269), ByShape.mark50, ByShape.mark269, ByShape.template443, [
       (EN.Certificate.SharedKeys.v14656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 270), ByShape.mark50, ByShape.mark270, ByShape.template443, [
       (EN.Certificate.SharedKeys.v14673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 50), (blockIndex 271), ByShape.mark50, ByShape.mark271, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 272), ByShape.mark50, ByShape.mark272, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 273), ByShape.mark50, ByShape.mark273, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 274), ByShape.mark50, ByShape.mark274, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 275), ByShape.mark50, ByShape.mark275, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 276), ByShape.mark50, ByShape.mark276, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14878,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 50), (blockIndex 277), ByShape.mark50, ByShape.mark277, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14873,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 278), ByShape.mark50, ByShape.mark278, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 50), (blockIndex 279), ByShape.mark50, ByShape.mark279, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 50), (blockIndex 280), ByShape.mark50, ByShape.mark280, ByShape.template444, [
       (EN.Certificate.SharedKeys.v14854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8576
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8608


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 281), ByShape.mark50, ByShape.mark281, ByShape.template445, [
      (EN.Certificate.SharedKeys.v14767,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 282), ByShape.mark50, ByShape.mark282, ByShape.template445, [
       (EN.Certificate.SharedKeys.v14863,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 283), ByShape.mark50, ByShape.mark283, ByShape.template445, [
       (EN.Certificate.SharedKeys.v14877,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 284), ByShape.mark50, ByShape.mark284, ByShape.template445, [
       (EN.Certificate.SharedKeys.v14845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 285), ByShape.mark50, ByShape.mark285, ByShape.template445, [
       (EN.Certificate.SharedKeys.v14813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 286), ByShape.mark50, ByShape.mark286, ByShape.template445, [
       (EN.Certificate.SharedKeys.v14714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 287), ByShape.mark50, ByShape.mark287, ByShape.template445, [
       (EN.Certificate.SharedKeys.v14870,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 288), ByShape.mark50, ByShape.mark288, ByShape.template445, [
       (EN.Certificate.SharedKeys.v14821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 50), (blockIndex 289), ByShape.mark50, ByShape.mark289, ByShape.template445, [
       (EN.Certificate.SharedKeys.v14775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 50), (blockIndex 290), ByShape.mark50, ByShape.mark290, ByShape.template445, [
       (EN.Certificate.SharedKeys.v14853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 50), (blockIndex 291), ByShape.mark50, ByShape.mark291, ByShape.template446, [
       (EN.Certificate.SharedKeys.v15066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 50), (blockIndex 292), ByShape.mark50, ByShape.mark292, ByShape.template446, [
       (EN.Certificate.SharedKeys.v15098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 293), ByShape.mark50, ByShape.mark293, ByShape.template446, [
       (EN.Certificate.SharedKeys.v15117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 294), ByShape.mark50, ByShape.mark294, ByShape.template446, [
       (EN.Certificate.SharedKeys.v14951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 295), ByShape.mark50, ByShape.mark295, ByShape.template446, [
       (EN.Certificate.SharedKeys.v15097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 50), (blockIndex 296), ByShape.mark50, ByShape.mark296, ByShape.template446, [
       (EN.Certificate.SharedKeys.v15116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 50), (blockIndex 297), ByShape.mark50, ByShape.mark297, ByShape.template446, [
       (EN.Certificate.SharedKeys.v14950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 50), (blockIndex 298), ByShape.mark50, ByShape.mark298, ByShape.template446, [
       (EN.Certificate.SharedKeys.v15123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 50), (blockIndex 299), ByShape.mark50, ByShape.mark299, ByShape.template446, [
       (EN.Certificate.SharedKeys.v15012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 300), ByShape.mark50, ByShape.mark300, ByShape.template446, [
       (EN.Certificate.SharedKeys.v15011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 50), (blockIndex 301), ByShape.mark50, ByShape.mark301, ByShape.template446, [
       (EN.Certificate.SharedKeys.v15042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 51), (blockIndex 51), ByShape.mark51, ByShape.mark51, ByShape.template447, [
       (EN.Certificate.SharedKeys.v16557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v25171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 51), (blockIndex 52), ByShape.mark51, ByShape.mark52, ByShape.template447, [
       (EN.Certificate.SharedKeys.v16558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 51), (blockIndex 53), ByShape.mark51, ByShape.mark53, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 54), ByShape.mark51, ByShape.mark54, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 51), (blockIndex 55), ByShape.mark51, ByShape.mark55, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 56), ByShape.mark51, ByShape.mark56, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 57), ByShape.mark51, ByShape.mark57, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 51), (blockIndex 58), ByShape.mark51, ByShape.mark58, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 51), (blockIndex 59), ByShape.mark51, ByShape.mark59, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 51), (blockIndex 60), ByShape.mark51, ByShape.mark60, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 51), (blockIndex 61), ByShape.mark51, ByShape.mark61, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8608
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8640


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 62), ByShape.mark51, ByShape.mark62, ByShape.template450, [
      (EN.Certificate.SharedKeys.v18649,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
      (EN.Certificate.SharedKeys.v28342,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 51), (blockIndex 63), ByShape.mark51, ByShape.mark63, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 51), (blockIndex 64), ByShape.mark51, ByShape.mark64, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 51), (blockIndex 65), ByShape.mark51, ByShape.mark65, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 51), (blockIndex 66), ByShape.mark51, ByShape.mark66, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 51), (blockIndex 67), ByShape.mark51, ByShape.mark67, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 51), (blockIndex 68), ByShape.mark51, ByShape.mark68, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 51), (blockIndex 69), ByShape.mark51, ByShape.mark69, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 51), (blockIndex 70), ByShape.mark51, ByShape.mark70, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 51), (blockIndex 71), ByShape.mark51, ByShape.mark71, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 51), (blockIndex 72), ByShape.mark51, ByShape.mark72, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 51), (blockIndex 73), ByShape.mark51, ByShape.mark73, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 51), (blockIndex 74), ByShape.mark51, ByShape.mark74, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 51), (blockIndex 75), ByShape.mark51, ByShape.mark75, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 51), (blockIndex 76), ByShape.mark51, ByShape.mark76, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 51), (blockIndex 77), ByShape.mark51, ByShape.mark77, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 51), (blockIndex 78), ByShape.mark51, ByShape.mark78, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 79), ByShape.mark51, ByShape.mark79, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 51), (blockIndex 80), ByShape.mark51, ByShape.mark80, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 81), ByShape.mark51, ByShape.mark81, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v32129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 51), (blockIndex 82), ByShape.mark51, ByShape.mark82, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 83), ByShape.mark51, ByShape.mark83, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 51), (blockIndex 84), ByShape.mark51, ByShape.mark84, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 85), ByShape.mark51, ByShape.mark85, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 51), (blockIndex 86), ByShape.mark51, ByShape.mark86, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 87), ByShape.mark51, ByShape.mark87, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v32141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 51), (blockIndex 88), ByShape.mark51, ByShape.mark88, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 89), ByShape.mark51, ByShape.mark89, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 51), (blockIndex 90), ByShape.mark51, ByShape.mark90, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v32138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 51), (blockIndex 91), ByShape.mark51, ByShape.mark91, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 51), (blockIndex 92), ByShape.mark51, ByShape.mark92, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 51), (blockIndex 93), ByShape.mark51, ByShape.mark93, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8640
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8672


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 94), ByShape.mark51, ByShape.mark94, ByShape.template454, [
      (EN.Certificate.SharedKeys.v24218,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
      (EN.Certificate.SharedKeys.v32599,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 51), (blockIndex 95), ByShape.mark51, ByShape.mark95, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v32588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 51), (blockIndex 96), ByShape.mark51, ByShape.mark96, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 51), (blockIndex 97), ByShape.mark51, ByShape.mark97, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 51), (blockIndex 98), ByShape.mark51, ByShape.mark98, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 51), (blockIndex 99), ByShape.mark51, ByShape.mark99, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 51), (blockIndex 100), ByShape.mark51, ByShape.mark100, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 51), (blockIndex 101), ByShape.mark51, ByShape.mark101, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 51), (blockIndex 102), ByShape.mark51, ByShape.mark102, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 51), (blockIndex 103), ByShape.mark51, ByShape.mark103, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 51), (blockIndex 104), ByShape.mark51, ByShape.mark104, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 51), (blockIndex 105), ByShape.mark51, ByShape.mark105, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 51), (blockIndex 106), ByShape.mark51, ByShape.mark106, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 51), (blockIndex 107), ByShape.mark51, ByShape.mark107, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 51), (blockIndex 108), ByShape.mark51, ByShape.mark108, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 51), (blockIndex 109), ByShape.mark51, ByShape.mark109, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 51), (blockIndex 110), ByShape.mark51, ByShape.mark110, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 51), (blockIndex 111), ByShape.mark51, ByShape.mark111, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 51), (blockIndex 112), ByShape.mark51, ByShape.mark112, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 51), (blockIndex 113), ByShape.mark51, ByShape.mark113, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 51), (blockIndex 114), ByShape.mark51, ByShape.mark114, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 51), (blockIndex 115), ByShape.mark51, ByShape.mark115, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 51), (blockIndex 116), ByShape.mark51, ByShape.mark116, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 51), (blockIndex 117), ByShape.mark51, ByShape.mark117, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 51), (blockIndex 118), ByShape.mark51, ByShape.mark118, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 51), (blockIndex 119), ByShape.mark51, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 51), (blockIndex 120), ByShape.mark51, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 51), (blockIndex 121), ByShape.mark51, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 51), (blockIndex 122), ByShape.mark51, ByShape.mark122, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 51), (blockIndex 123), ByShape.mark51, ByShape.mark123, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 51), (blockIndex 124), ByShape.mark51, ByShape.mark124, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 51), (blockIndex 125), ByShape.mark51, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8672
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8704


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 126), ByShape.mark51, ByShape.mark126, ByShape.template458, [
      (EN.Certificate.SharedKeys.v24339,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
      (EN.Certificate.SharedKeys.v32669,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 51), (blockIndex 127), ByShape.mark51, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 51), (blockIndex 128), ByShape.mark51, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 51), (blockIndex 129), ByShape.mark51, ByShape.mark129, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 51), (blockIndex 130), ByShape.mark51, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 51), (blockIndex 131), ByShape.mark51, ByShape.mark131, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 51), (blockIndex 132), ByShape.mark51, ByShape.mark132, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 51), (blockIndex 133), ByShape.mark51, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25878,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 51), (blockIndex 134), ByShape.mark51, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25881,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 51), (blockIndex 135), ByShape.mark51, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25882,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 51), (blockIndex 136), ByShape.mark51, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 51), (blockIndex 137), ByShape.mark51, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25880,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 51), (blockIndex 138), ByShape.mark51, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25879,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 51), (blockIndex 139), ByShape.mark51, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 51), (blockIndex 140), ByShape.mark51, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25876,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 51), (blockIndex 141), ByShape.mark51, ByShape.mark141, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25883,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 51), (blockIndex 142), ByShape.mark51, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26862,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 143), ByShape.mark51, ByShape.mark143, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26864,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 144), ByShape.mark51, ByShape.mark144, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 145), ByShape.mark51, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26863,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 146), ByShape.mark51, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 147), ByShape.mark51, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 148), ByShape.mark51, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 149), ByShape.mark51, ByShape.mark149, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 150), ByShape.mark51, ByShape.mark150, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 151), ByShape.mark51, ByShape.mark151, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 152), ByShape.mark51, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 153), ByShape.mark51, ByShape.mark153, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 51), (blockIndex 154), ByShape.mark51, ByShape.mark154, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 155), ByShape.mark51, ByShape.mark155, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 51), (blockIndex 156), ByShape.mark51, ByShape.mark156, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 157), ByShape.mark51, ByShape.mark157, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8704
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8736


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 158), ByShape.mark51, ByShape.mark158, ByShape.template461, [
      (EN.Certificate.SharedKeys.v06217,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 159), ByShape.mark51, ByShape.mark159, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 51), (blockIndex 160), ByShape.mark51, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 161), ByShape.mark51, ByShape.mark161, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 51), (blockIndex 162), ByShape.mark51, ByShape.mark162, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 51), (blockIndex 163), ByShape.mark51, ByShape.mark163, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 51), (blockIndex 164), ByShape.mark51, ByShape.mark164, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 51), (blockIndex 165), ByShape.mark51, ByShape.mark165, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 51), (blockIndex 166), ByShape.mark51, ByShape.mark166, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 51), (blockIndex 167), ByShape.mark51, ByShape.mark167, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 51), (blockIndex 168), ByShape.mark51, ByShape.mark168, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 51), (blockIndex 169), ByShape.mark51, ByShape.mark169, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 51), (blockIndex 170), ByShape.mark51, ByShape.mark170, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 51), (blockIndex 171), ByShape.mark51, ByShape.mark171, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 51), (blockIndex 172), ByShape.mark51, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 51), (blockIndex 173), ByShape.mark51, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 51), (blockIndex 174), ByShape.mark51, ByShape.mark174, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 51), (blockIndex 175), ByShape.mark51, ByShape.mark175, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 51), (blockIndex 176), ByShape.mark51, ByShape.mark176, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 51), (blockIndex 177), ByShape.mark51, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 51), (blockIndex 178), ByShape.mark51, ByShape.mark178, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 51), (blockIndex 179), ByShape.mark51, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 51), (blockIndex 180), ByShape.mark51, ByShape.mark180, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 51), (blockIndex 181), ByShape.mark51, ByShape.mark181, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 51), (blockIndex 182), ByShape.mark51, ByShape.mark182, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 51), (blockIndex 183), ByShape.mark51, ByShape.mark183, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 51), (blockIndex 184), ByShape.mark51, ByShape.mark184, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v31740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 51), (blockIndex 185), ByShape.mark51, ByShape.mark185, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 51), (blockIndex 186), ByShape.mark51, ByShape.mark186, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 51), (blockIndex 187), ByShape.mark51, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v31741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 51), (blockIndex 188), ByShape.mark51, ByShape.mark188, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 51), (blockIndex 189), ByShape.mark51, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove873)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8736
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8768


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 190), ByShape.mark51, ByShape.mark190, ByShape.template466, [
      (EN.Certificate.SharedKeys.v18721,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
      (EN.Certificate.SharedKeys.v28562,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 51), (blockIndex 191), ByShape.mark51, ByShape.mark191, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 51), (blockIndex 192), ByShape.mark51, ByShape.mark192, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 51), (blockIndex 193), ByShape.mark51, ByShape.mark193, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 51), (blockIndex 194), ByShape.mark51, ByShape.mark194, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 51), (blockIndex 195), ByShape.mark51, ByShape.mark195, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 51), (blockIndex 196), ByShape.mark51, ByShape.mark196, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v28536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 51), (blockIndex 197), ByShape.mark51, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 51), (blockIndex 198), ByShape.mark51, ByShape.mark198, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 51), (blockIndex 199), ByShape.mark51, ByShape.mark199, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 51), (blockIndex 200), ByShape.mark51, ByShape.mark200, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 51), (blockIndex 201), ByShape.mark51, ByShape.mark201, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 51), (blockIndex 202), ByShape.mark51, ByShape.mark202, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 51), (blockIndex 203), ByShape.mark51, ByShape.mark203, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 51), (blockIndex 204), ByShape.mark51, ByShape.mark204, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 51), (blockIndex 205), ByShape.mark51, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 51), (blockIndex 206), ByShape.mark51, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v29238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 51), (blockIndex 207), ByShape.mark51, ByShape.mark207, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 51), (blockIndex 208), ByShape.mark51, ByShape.mark208, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 51), (blockIndex 209), ByShape.mark51, ByShape.mark209, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 51), (blockIndex 210), ByShape.mark51, ByShape.mark210, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 51), (blockIndex 211), ByShape.mark51, ByShape.mark211, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 51), (blockIndex 212), ByShape.mark51, ByShape.mark212, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 51), (blockIndex 213), ByShape.mark51, ByShape.mark213, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 51), (blockIndex 214), ByShape.mark51, ByShape.mark214, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 51), (blockIndex 215), ByShape.mark51, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 51), (blockIndex 216), ByShape.mark51, ByShape.mark216, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 51), (blockIndex 217), ByShape.mark51, ByShape.mark217, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 51), (blockIndex 218), ByShape.mark51, ByShape.mark218, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 51), (blockIndex 219), ByShape.mark51, ByShape.mark219, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v31794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 51), (blockIndex 220), ByShape.mark51, ByShape.mark220, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 51), (blockIndex 221), ByShape.mark51, ByShape.mark221, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8768
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8800


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 222), ByShape.mark51, ByShape.mark222, ByShape.template469, [
      (EN.Certificate.SharedKeys.v23344,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
      (EN.Certificate.SharedKeys.v31795,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 51), (blockIndex 223), ByShape.mark51, ByShape.mark223, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 51), (blockIndex 224), ByShape.mark51, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v31771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 51), (blockIndex 225), ByShape.mark51, ByShape.mark225, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v31796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 51), (blockIndex 226), ByShape.mark51, ByShape.mark226, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 51), (blockIndex 227), ByShape.mark51, ByShape.mark227, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 51), (blockIndex 228), ByShape.mark51, ByShape.mark228, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 51), (blockIndex 229), ByShape.mark51, ByShape.mark229, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 51), (blockIndex 230), ByShape.mark51, ByShape.mark230, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 51), (blockIndex 231), ByShape.mark51, ByShape.mark231, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 51), (blockIndex 232), ByShape.mark51, ByShape.mark232, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 51), (blockIndex 233), ByShape.mark51, ByShape.mark233, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove985)]⟩,
     ⟨(blockIndex 51), (blockIndex 234), ByShape.mark51, ByShape.mark234, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 51), (blockIndex 235), ByShape.mark51, ByShape.mark235, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 51), (blockIndex 236), ByShape.mark51, ByShape.mark236, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 51), (blockIndex 237), ByShape.mark51, ByShape.mark237, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 51), (blockIndex 238), ByShape.mark51, ByShape.mark238, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 51), (blockIndex 239), ByShape.mark51, ByShape.mark239, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 51), (blockIndex 240), ByShape.mark51, ByShape.mark240, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 51), (blockIndex 241), ByShape.mark51, ByShape.mark241, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 51), (blockIndex 242), ByShape.mark51, ByShape.mark242, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 51), (blockIndex 243), ByShape.mark51, ByShape.mark243, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 51), (blockIndex 244), ByShape.mark51, ByShape.mark244, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 51), (blockIndex 245), ByShape.mark51, ByShape.mark245, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 51), (blockIndex 246), ByShape.mark51, ByShape.mark246, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 51), (blockIndex 247), ByShape.mark51, ByShape.mark247, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 51), (blockIndex 248), ByShape.mark51, ByShape.mark248, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v33523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 51), (blockIndex 249), ByShape.mark51, ByShape.mark249, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 51), (blockIndex 250), ByShape.mark51, ByShape.mark250, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v33542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 51), (blockIndex 251), ByShape.mark51, ByShape.mark251, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v33533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 51), (blockIndex 252), ByShape.mark51, ByShape.mark252, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 51), (blockIndex 253), ByShape.mark51, ByShape.mark253, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8800
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8832


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 254), ByShape.mark51, ByShape.mark254, ByShape.template473, [
      (EN.Certificate.SharedKeys.v30987,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
      (EN.Certificate.SharedKeys.v33722,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 51), (blockIndex 255), ByShape.mark51, ByShape.mark255, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 51), (blockIndex 256), ByShape.mark51, ByShape.mark256, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 51), (blockIndex 257), ByShape.mark51, ByShape.mark257, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 51), (blockIndex 258), ByShape.mark51, ByShape.mark258, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v33679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 51), (blockIndex 259), ByShape.mark51, ByShape.mark259, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 51), (blockIndex 260), ByShape.mark51, ByShape.mark260, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v33698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 51), (blockIndex 261), ByShape.mark51, ByShape.mark261, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v33689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 51), (blockIndex 262), ByShape.mark51, ByShape.mark262, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 51), (blockIndex 263), ByShape.mark51, ByShape.mark263, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 51), (blockIndex 264), ByShape.mark51, ByShape.mark264, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 51), (blockIndex 265), ByShape.mark51, ByShape.mark265, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 51), (blockIndex 266), ByShape.mark51, ByShape.mark266, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 51), (blockIndex 267), ByShape.mark51, ByShape.mark267, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 51), (blockIndex 268), ByShape.mark51, ByShape.mark268, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 51), (blockIndex 269), ByShape.mark51, ByShape.mark269, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 51), (blockIndex 270), ByShape.mark51, ByShape.mark270, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1037)]⟩,
     ⟨(blockIndex 51), (blockIndex 271), ByShape.mark51, ByShape.mark271, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 272), ByShape.mark51, ByShape.mark272, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 273), ByShape.mark51, ByShape.mark273, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 274), ByShape.mark51, ByShape.mark274, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 275), ByShape.mark51, ByShape.mark275, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 276), ByShape.mark51, ByShape.mark276, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 277), ByShape.mark51, ByShape.mark277, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 278), ByShape.mark51, ByShape.mark278, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 279), ByShape.mark51, ByShape.mark279, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 280), ByShape.mark51, ByShape.mark280, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 51), (blockIndex 281), ByShape.mark51, ByShape.mark281, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 51), (blockIndex 282), ByShape.mark51, ByShape.mark282, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 51), (blockIndex 283), ByShape.mark51, ByShape.mark283, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 51), (blockIndex 284), ByShape.mark51, ByShape.mark284, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 51), (blockIndex 285), ByShape.mark51, ByShape.mark285, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8832
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8864


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 286), ByShape.mark51, ByShape.mark286, ByShape.template476, [
      (EN.Certificate.SharedKeys.v30542,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
      (EN.Certificate.SharedKeys.v33601,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 51), (blockIndex 287), ByShape.mark51, ByShape.mark287, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 51), (blockIndex 288), ByShape.mark51, ByShape.mark288, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 51), (blockIndex 289), ByShape.mark51, ByShape.mark289, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 51), (blockIndex 290), ByShape.mark51, ByShape.mark290, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 51), (blockIndex 291), ByShape.mark51, ByShape.mark291, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 292), ByShape.mark51, ByShape.mark292, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 293), ByShape.mark51, ByShape.mark293, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 294), ByShape.mark51, ByShape.mark294, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 295), ByShape.mark51, ByShape.mark295, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 296), ByShape.mark51, ByShape.mark296, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 297), ByShape.mark51, ByShape.mark297, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 298), ByShape.mark51, ByShape.mark298, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 299), ByShape.mark51, ByShape.mark299, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 300), ByShape.mark51, ByShape.mark300, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 51), (blockIndex 301), ByShape.mark51, ByShape.mark301, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 52), ByShape.mark52, ByShape.mark52, ByShape.template447, [
       (EN.Certificate.SharedKeys.v16564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v25157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 52), (blockIndex 53), ByShape.mark52, ByShape.mark53, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 52), (blockIndex 54), ByShape.mark52, ByShape.mark54, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 52), (blockIndex 55), ByShape.mark52, ByShape.mark55, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 52), (blockIndex 56), ByShape.mark52, ByShape.mark56, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v25376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 52), (blockIndex 57), ByShape.mark52, ByShape.mark57, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 52), (blockIndex 58), ByShape.mark52, ByShape.mark58, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 52), (blockIndex 59), ByShape.mark52, ByShape.mark59, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 52), (blockIndex 60), ByShape.mark52, ByShape.mark60, ByShape.template449, [
       (EN.Certificate.SharedKeys.v17330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v25364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 52), (blockIndex 61), ByShape.mark52, ByShape.mark61, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 62), ByShape.mark52, ByShape.mark62, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 63), ByShape.mark52, ByShape.mark63, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 64), ByShape.mark52, ByShape.mark64, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 65), ByShape.mark52, ByShape.mark65, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 66), ByShape.mark52, ByShape.mark66, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 67), ByShape.mark52, ByShape.mark67, ByShape.template450, [
       (EN.Certificate.SharedKeys.v18644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v28332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8864
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8896


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 68), ByShape.mark52, ByShape.mark68, ByShape.template450, [
      (EN.Certificate.SharedKeys.v18651,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove113),
      (EN.Certificate.SharedKeys.v28314,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 69), ByShape.mark52, ByShape.mark69, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 52), (blockIndex 70), ByShape.mark52, ByShape.mark70, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 52), (blockIndex 71), ByShape.mark52, ByShape.mark71, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 52), (blockIndex 72), ByShape.mark52, ByShape.mark72, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 52), (blockIndex 73), ByShape.mark52, ByShape.mark73, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 52), (blockIndex 74), ByShape.mark52, ByShape.mark74, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 52), (blockIndex 75), ByShape.mark52, ByShape.mark75, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 52), (blockIndex 76), ByShape.mark52, ByShape.mark76, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 52), (blockIndex 77), ByShape.mark52, ByShape.mark77, ByShape.template451, [
       (EN.Certificate.SharedKeys.v19617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 52), (blockIndex 78), ByShape.mark52, ByShape.mark78, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 79), ByShape.mark52, ByShape.mark79, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 52), (blockIndex 80), ByShape.mark52, ByShape.mark80, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 81), ByShape.mark52, ByShape.mark81, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v32131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 52), (blockIndex 82), ByShape.mark52, ByShape.mark82, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 83), ByShape.mark52, ByShape.mark83, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 52), (blockIndex 84), ByShape.mark52, ByShape.mark84, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 85), ByShape.mark52, ByShape.mark85, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 52), (blockIndex 86), ByShape.mark52, ByShape.mark86, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 87), ByShape.mark52, ByShape.mark87, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 52), (blockIndex 88), ByShape.mark52, ByShape.mark88, ByShape.template452, [
       (EN.Certificate.SharedKeys.v06265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 89), ByShape.mark52, ByShape.mark89, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 52), (blockIndex 90), ByShape.mark52, ByShape.mark90, ByShape.template453, [
       (EN.Certificate.SharedKeys.v21814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v32143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 52), (blockIndex 91), ByShape.mark52, ByShape.mark91, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v32610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 52), (blockIndex 92), ByShape.mark52, ByShape.mark92, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 52), (blockIndex 93), ByShape.mark52, ByShape.mark93, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 52), (blockIndex 94), ByShape.mark52, ByShape.mark94, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v32607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 52), (blockIndex 95), ByShape.mark52, ByShape.mark95, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v32589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 52), (blockIndex 96), ByShape.mark52, ByShape.mark96, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v32613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 52), (blockIndex 97), ByShape.mark52, ByShape.mark97, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 52), (blockIndex 98), ByShape.mark52, ByShape.mark98, ByShape.template454, [
       (EN.Certificate.SharedKeys.v24224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v32608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 52), (blockIndex 99), ByShape.mark52, ByShape.mark99, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8896
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8928


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 100), ByShape.mark52, ByShape.mark100, ByShape.template455, [
      (EN.Certificate.SharedKeys.v24793,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
      (EN.Certificate.SharedKeys.v33107,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 52), (blockIndex 101), ByShape.mark52, ByShape.mark101, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 52), (blockIndex 102), ByShape.mark52, ByShape.mark102, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 52), (blockIndex 103), ByShape.mark52, ByShape.mark103, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 52), (blockIndex 104), ByShape.mark52, ByShape.mark104, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 52), (blockIndex 105), ByShape.mark52, ByShape.mark105, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 52), (blockIndex 106), ByShape.mark52, ByShape.mark106, ByShape.template455, [
       (EN.Certificate.SharedKeys.v24796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v33098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 52), (blockIndex 107), ByShape.mark52, ByShape.mark107, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 52), (blockIndex 108), ByShape.mark52, ByShape.mark108, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 52), (blockIndex 109), ByShape.mark52, ByShape.mark109, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 52), (blockIndex 110), ByShape.mark52, ByShape.mark110, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 52), (blockIndex 111), ByShape.mark52, ByShape.mark111, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 52), (blockIndex 112), ByShape.mark52, ByShape.mark112, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 52), (blockIndex 113), ByShape.mark52, ByShape.mark113, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 52), (blockIndex 114), ByShape.mark52, ByShape.mark114, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 52), (blockIndex 115), ByShape.mark52, ByShape.mark115, ByShape.template456, [
       (EN.Certificate.SharedKeys.v26623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v33186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 52), (blockIndex 116), ByShape.mark52, ByShape.mark116, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 52), (blockIndex 117), ByShape.mark52, ByShape.mark117, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 52), (blockIndex 118), ByShape.mark52, ByShape.mark118, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 52), (blockIndex 119), ByShape.mark52, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 52), (blockIndex 120), ByShape.mark52, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 52), (blockIndex 121), ByShape.mark52, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 52), (blockIndex 122), ByShape.mark52, ByShape.mark122, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 52), (blockIndex 123), ByShape.mark52, ByShape.mark123, ByShape.template457, [
       (EN.Certificate.SharedKeys.v22207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v32183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 52), (blockIndex 124), ByShape.mark52, ByShape.mark124, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 52), (blockIndex 125), ByShape.mark52, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 52), (blockIndex 126), ByShape.mark52, ByShape.mark126, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 52), (blockIndex 127), ByShape.mark52, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v32673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 52), (blockIndex 128), ByShape.mark52, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 52), (blockIndex 129), ByShape.mark52, ByShape.mark129, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 52), (blockIndex 130), ByShape.mark52, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v32664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 52), (blockIndex 131), ByShape.mark52, ByShape.mark131, ByShape.template458, [
       (EN.Certificate.SharedKeys.v24335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v32645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8928
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0093 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8960


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 132), ByShape.mark52, ByShape.mark132, ByShape.template458, [
      (EN.Certificate.SharedKeys.v24347,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove192),
      (EN.Certificate.SharedKeys.v32674,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove777)]⟩,
     ⟨(blockIndex 52), (blockIndex 133), ByShape.mark52, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25893,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 52), (blockIndex 134), ByShape.mark52, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25896,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 52), (blockIndex 135), ByShape.mark52, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25897,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 52), (blockIndex 136), ByShape.mark52, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 52), (blockIndex 137), ByShape.mark52, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25895,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 52), (blockIndex 138), ByShape.mark52, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25894,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 52), (blockIndex 139), ByShape.mark52, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25877,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 52), (blockIndex 140), ByShape.mark52, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25885,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 52), (blockIndex 141), ByShape.mark52, ByShape.mark141, ByShape.template459, [
       (EN.Certificate.SharedKeys.v25898,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v33140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 52), (blockIndex 142), ByShape.mark52, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26870,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 143), ByShape.mark52, ByShape.mark143, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26872,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 144), ByShape.mark52, ByShape.mark144, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26873,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 145), ByShape.mark52, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26871,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 146), ByShape.mark52, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 147), ByShape.mark52, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 148), ByShape.mark52, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26874,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 149), ByShape.mark52, ByShape.mark149, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 150), ByShape.mark52, ByShape.mark150, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26852,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 151), ByShape.mark52, ByShape.mark151, ByShape.template460, [
       (EN.Certificate.SharedKeys.v26876,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v33264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 52), (blockIndex 152), ByShape.mark52, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 153), ByShape.mark52, ByShape.mark153, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 52), (blockIndex 154), ByShape.mark52, ByShape.mark154, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 155), ByShape.mark52, ByShape.mark155, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 52), (blockIndex 156), ByShape.mark52, ByShape.mark156, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 157), ByShape.mark52, ByShape.mark157, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 52), (blockIndex 158), ByShape.mark52, ByShape.mark158, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 159), ByShape.mark52, ByShape.mark159, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 52), (blockIndex 160), ByShape.mark52, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 161), ByShape.mark52, ByShape.mark161, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 52), (blockIndex 162), ByShape.mark52, ByShape.mark162, ByShape.template461, [
       (EN.Certificate.SharedKeys.v06266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 52), (blockIndex 163), ByShape.mark52, ByShape.mark163, ByShape.template462, [
       (EN.Certificate.SharedKeys.v18440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v28443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8960
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives8992


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 164), ByShape.mark52, ByShape.mark164, ByShape.template462, [
      (EN.Certificate.SharedKeys.v18449,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove258),
      (EN.Certificate.SharedKeys.v28447,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 52), (blockIndex 165), ByShape.mark52, ByShape.mark165, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 52), (blockIndex 166), ByShape.mark52, ByShape.mark166, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 52), (blockIndex 167), ByShape.mark52, ByShape.mark167, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 52), (blockIndex 168), ByShape.mark52, ByShape.mark168, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 52), (blockIndex 169), ByShape.mark52, ByShape.mark169, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 52), (blockIndex 170), ByShape.mark52, ByShape.mark170, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 52), (blockIndex 171), ByShape.mark52, ByShape.mark171, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 52), (blockIndex 172), ByShape.mark52, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v19528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 52), (blockIndex 173), ByShape.mark52, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 52), (blockIndex 174), ByShape.mark52, ByShape.mark174, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 52), (blockIndex 175), ByShape.mark52, ByShape.mark175, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 52), (blockIndex 176), ByShape.mark52, ByShape.mark176, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 52), (blockIndex 177), ByShape.mark52, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 52), (blockIndex 178), ByShape.mark52, ByShape.mark178, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 52), (blockIndex 179), ByShape.mark52, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 52), (blockIndex 180), ByShape.mark52, ByShape.mark180, ByShape.template464, [
       (EN.Certificate.SharedKeys.v22732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v31388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 52), (blockIndex 181), ByShape.mark52, ByShape.mark181, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 52), (blockIndex 182), ByShape.mark52, ByShape.mark182, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 52), (blockIndex 183), ByShape.mark52, ByShape.mark183, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 52), (blockIndex 184), ByShape.mark52, ByShape.mark184, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v31740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 52), (blockIndex 185), ByShape.mark52, ByShape.mark185, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 52), (blockIndex 186), ByShape.mark52, ByShape.mark186, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 52), (blockIndex 187), ByShape.mark52, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v31744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 52), (blockIndex 188), ByShape.mark52, ByShape.mark188, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 52), (blockIndex 189), ByShape.mark52, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v23261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v31745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 52), (blockIndex 190), ByShape.mark52, ByShape.mark190, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v28555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 52), (blockIndex 191), ByShape.mark52, ByShape.mark191, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v28556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 52), (blockIndex 192), ByShape.mark52, ByShape.mark192, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v28554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 52), (blockIndex 193), ByShape.mark52, ByShape.mark193, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v28544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 52), (blockIndex 194), ByShape.mark52, ByShape.mark194, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 52), (blockIndex 195), ByShape.mark52, ByShape.mark195, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives8992
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9024


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 196), ByShape.mark52, ByShape.mark196, ByShape.template466, [
      (EN.Certificate.SharedKeys.v18717,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove293),
      (EN.Certificate.SharedKeys.v28535,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 52), (blockIndex 197), ByShape.mark52, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v18726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v28557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 52), (blockIndex 198), ByShape.mark52, ByShape.mark198, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 199), ByShape.mark52, ByShape.mark199, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 200), ByShape.mark52, ByShape.mark200, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 201), ByShape.mark52, ByShape.mark201, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 202), ByShape.mark52, ByShape.mark202, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 203), ByShape.mark52, ByShape.mark203, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 204), ByShape.mark52, ByShape.mark204, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 205), ByShape.mark52, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 206), ByShape.mark52, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v19746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 207), ByShape.mark52, ByShape.mark207, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 52), (blockIndex 208), ByShape.mark52, ByShape.mark208, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 52), (blockIndex 209), ByShape.mark52, ByShape.mark209, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 52), (blockIndex 210), ByShape.mark52, ByShape.mark210, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 52), (blockIndex 211), ByShape.mark52, ByShape.mark211, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 52), (blockIndex 212), ByShape.mark52, ByShape.mark212, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 52), (blockIndex 213), ByShape.mark52, ByShape.mark213, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 52), (blockIndex 214), ByShape.mark52, ByShape.mark214, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 52), (blockIndex 215), ByShape.mark52, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v22988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v31439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 52), (blockIndex 216), ByShape.mark52, ByShape.mark216, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 217), ByShape.mark52, ByShape.mark217, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 218), ByShape.mark52, ByShape.mark218, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 219), ByShape.mark52, ByShape.mark219, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v31803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 220), ByShape.mark52, ByShape.mark220, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 221), ByShape.mark52, ByShape.mark221, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 222), ByShape.mark52, ByShape.mark222, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 223), ByShape.mark52, ByShape.mark223, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v31793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 224), ByShape.mark52, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v31772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 225), ByShape.mark52, ByShape.mark225, ByShape.template469, [
       (EN.Certificate.SharedKeys.v23351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v31805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 52), (blockIndex 226), ByShape.mark52, ByShape.mark226, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 52), (blockIndex 227), ByShape.mark52, ByShape.mark227, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9024
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9056


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 228), ByShape.mark52, ByShape.mark228, ByShape.template470, [
      (EN.Certificate.SharedKeys.v26079,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
      (EN.Certificate.SharedKeys.v33325,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 52), (blockIndex 229), ByShape.mark52, ByShape.mark229, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 52), (blockIndex 230), ByShape.mark52, ByShape.mark230, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 52), (blockIndex 231), ByShape.mark52, ByShape.mark231, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 52), (blockIndex 232), ByShape.mark52, ByShape.mark232, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove985)]⟩,
     ⟨(blockIndex 52), (blockIndex 233), ByShape.mark52, ByShape.mark233, ByShape.template470, [
       (EN.Certificate.SharedKeys.v26080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove385),
       (EN.Certificate.SharedKeys.v33310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove985)]⟩,
     ⟨(blockIndex 52), (blockIndex 234), ByShape.mark52, ByShape.mark234, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove387),
       (EN.Certificate.SharedKeys.v33426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 52), (blockIndex 235), ByShape.mark52, ByShape.mark235, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 52), (blockIndex 236), ByShape.mark52, ByShape.mark236, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 52), (blockIndex 237), ByShape.mark52, ByShape.mark237, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove387),
       (EN.Certificate.SharedKeys.v33380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 52), (blockIndex 238), ByShape.mark52, ByShape.mark238, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove387),
       (EN.Certificate.SharedKeys.v33414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 52), (blockIndex 239), ByShape.mark52, ByShape.mark239, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 52), (blockIndex 240), ByShape.mark52, ByShape.mark240, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 52), (blockIndex 241), ByShape.mark52, ByShape.mark241, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove387),
       (EN.Certificate.SharedKeys.v33399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 52), (blockIndex 242), ByShape.mark52, ByShape.mark242, ByShape.template471, [
       (EN.Certificate.SharedKeys.v26996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove388),
       (EN.Certificate.SharedKeys.v33390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove991)]⟩,
     ⟨(blockIndex 52), (blockIndex 243), ByShape.mark52, ByShape.mark243, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 52), (blockIndex 244), ByShape.mark52, ByShape.mark244, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 52), (blockIndex 245), ByShape.mark52, ByShape.mark245, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 52), (blockIndex 246), ByShape.mark52, ByShape.mark246, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 52), (blockIndex 247), ByShape.mark52, ByShape.mark247, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 52), (blockIndex 248), ByShape.mark52, ByShape.mark248, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v33524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 52), (blockIndex 249), ByShape.mark52, ByShape.mark249, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v33564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 52), (blockIndex 250), ByShape.mark52, ByShape.mark250, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v33543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 52), (blockIndex 251), ByShape.mark52, ByShape.mark251, ByShape.template472, [
       (EN.Certificate.SharedKeys.v30500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v33534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 52), (blockIndex 252), ByShape.mark52, ByShape.mark252, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 52), (blockIndex 253), ByShape.mark52, ByShape.mark253, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 52), (blockIndex 254), ByShape.mark52, ByShape.mark254, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 52), (blockIndex 255), ByShape.mark52, ByShape.mark255, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 52), (blockIndex 256), ByShape.mark52, ByShape.mark256, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 52), (blockIndex 257), ByShape.mark52, ByShape.mark257, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 52), (blockIndex 258), ByShape.mark52, ByShape.mark258, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v33680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 52), (blockIndex 259), ByShape.mark52, ByShape.mark259, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v33720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9056
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9088


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 260), ByShape.mark52, ByShape.mark260, ByShape.template473, [
      (EN.Certificate.SharedKeys.v30994,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove399),
      (EN.Certificate.SharedKeys.v33699,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 52), (blockIndex 261), ByShape.mark52, ByShape.mark261, ByShape.template473, [
       (EN.Certificate.SharedKeys.v30993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v33690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 52), (blockIndex 262), ByShape.mark52, ByShape.mark262, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 52), (blockIndex 263), ByShape.mark52, ByShape.mark263, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 52), (blockIndex 264), ByShape.mark52, ByShape.mark264, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 52), (blockIndex 265), ByShape.mark52, ByShape.mark265, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 52), (blockIndex 266), ByShape.mark52, ByShape.mark266, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 52), (blockIndex 267), ByShape.mark52, ByShape.mark267, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 52), (blockIndex 268), ByShape.mark52, ByShape.mark268, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1038)]⟩,
     ⟨(blockIndex 52), (blockIndex 269), ByShape.mark52, ByShape.mark269, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v33356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1037)]⟩,
     ⟨(blockIndex 52), (blockIndex 270), ByShape.mark52, ByShape.mark270, ByShape.template474, [
       (EN.Certificate.SharedKeys.v26300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v33348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1037)]⟩,
     ⟨(blockIndex 52), (blockIndex 271), ByShape.mark52, ByShape.mark271, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 272), ByShape.mark52, ByShape.mark272, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 273), ByShape.mark52, ByShape.mark273, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 274), ByShape.mark52, ByShape.mark274, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 275), ByShape.mark52, ByShape.mark275, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 276), ByShape.mark52, ByShape.mark276, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 277), ByShape.mark52, ByShape.mark277, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 278), ByShape.mark52, ByShape.mark278, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 279), ByShape.mark52, ByShape.mark279, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 280), ByShape.mark52, ByShape.mark280, ByShape.template475, [
       (EN.Certificate.SharedKeys.v27087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v33468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1043)]⟩,
     ⟨(blockIndex 52), (blockIndex 281), ByShape.mark52, ByShape.mark281, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 282), ByShape.mark52, ByShape.mark282, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 283), ByShape.mark52, ByShape.mark283, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 284), ByShape.mark52, ByShape.mark284, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 285), ByShape.mark52, ByShape.mark285, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 286), ByShape.mark52, ByShape.mark286, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 287), ByShape.mark52, ByShape.mark287, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 288), ByShape.mark52, ByShape.mark288, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 289), ByShape.mark52, ByShape.mark289, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 290), ByShape.mark52, ByShape.mark290, ByShape.template476, [
       (EN.Certificate.SharedKeys.v30551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v33612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1053)]⟩,
     ⟨(blockIndex 52), (blockIndex 291), ByShape.mark52, ByShape.mark291, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9088
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9120


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 292), ByShape.mark52, ByShape.mark292, ByShape.template477, [
      (EN.Certificate.SharedKeys.v31057,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
      (EN.Certificate.SharedKeys.v33819,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 293), ByShape.mark52, ByShape.mark293, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 294), ByShape.mark52, ByShape.mark294, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 295), ByShape.mark52, ByShape.mark295, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 296), ByShape.mark52, ByShape.mark296, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 297), ByShape.mark52, ByShape.mark297, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 298), ByShape.mark52, ByShape.mark298, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 299), ByShape.mark52, ByShape.mark299, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 300), ByShape.mark52, ByShape.mark300, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 52), (blockIndex 301), ByShape.mark52, ByShape.mark301, ByShape.template477, [
       (EN.Certificate.SharedKeys.v31053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v33781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1056)]⟩,
     ⟨(blockIndex 53), (blockIndex 53), ByShape.mark53, ByShape.mark53, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 53), (blockIndex 54), ByShape.mark53, ByShape.mark54, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 53), (blockIndex 55), ByShape.mark53, ByShape.mark55, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 53), (blockIndex 56), ByShape.mark53, ByShape.mark56, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 53), (blockIndex 57), ByShape.mark53, ByShape.mark57, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 53), (blockIndex 58), ByShape.mark53, ByShape.mark58, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 53), (blockIndex 59), ByShape.mark53, ByShape.mark59, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 53), (blockIndex 60), ByShape.mark53, ByShape.mark60, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v25485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 53), (blockIndex 61), ByShape.mark53, ByShape.mark61, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 53), (blockIndex 62), ByShape.mark53, ByShape.mark62, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 53), (blockIndex 63), ByShape.mark53, ByShape.mark63, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 53), (blockIndex 64), ByShape.mark53, ByShape.mark64, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 53), (blockIndex 65), ByShape.mark53, ByShape.mark65, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 53), (blockIndex 66), ByShape.mark53, ByShape.mark66, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 53), (blockIndex 67), ByShape.mark53, ByShape.mark67, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 53), (blockIndex 68), ByShape.mark53, ByShape.mark68, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 53), (blockIndex 69), ByShape.mark53, ByShape.mark69, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 53), (blockIndex 70), ByShape.mark53, ByShape.mark70, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 53), (blockIndex 71), ByShape.mark53, ByShape.mark71, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 53), (blockIndex 72), ByShape.mark53, ByShape.mark72, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 53), (blockIndex 73), ByShape.mark53, ByShape.mark73, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 53), (blockIndex 74), ByShape.mark53, ByShape.mark74, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9120
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9152


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 75), ByShape.mark53, ByShape.mark75, ByShape.template65, [
      (EN.Certificate.SharedKeys.v20557,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
      (EN.Certificate.SharedKeys.v29500,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 53), (blockIndex 76), ByShape.mark53, ByShape.mark76, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 53), (blockIndex 77), ByShape.mark53, ByShape.mark77, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 53), (blockIndex 78), ByShape.mark53, ByShape.mark78, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 53), (blockIndex 79), ByShape.mark53, ByShape.mark79, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 53), (blockIndex 80), ByShape.mark53, ByShape.mark80, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 53), (blockIndex 81), ByShape.mark53, ByShape.mark81, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 53), (blockIndex 82), ByShape.mark53, ByShape.mark82, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 53), (blockIndex 83), ByShape.mark53, ByShape.mark83, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 53), (blockIndex 84), ByShape.mark53, ByShape.mark84, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 53), (blockIndex 85), ByShape.mark53, ByShape.mark85, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 53), (blockIndex 86), ByShape.mark53, ByShape.mark86, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 53), (blockIndex 87), ByShape.mark53, ByShape.mark87, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 53), (blockIndex 88), ByShape.mark53, ByShape.mark88, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 53), (blockIndex 89), ByShape.mark53, ByShape.mark89, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 53), (blockIndex 90), ByShape.mark53, ByShape.mark90, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 53), (blockIndex 91), ByShape.mark53, ByShape.mark91, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 53), (blockIndex 92), ByShape.mark53, ByShape.mark92, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 53), (blockIndex 93), ByShape.mark53, ByShape.mark93, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 53), (blockIndex 94), ByShape.mark53, ByShape.mark94, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 53), (blockIndex 95), ByShape.mark53, ByShape.mark95, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 53), (blockIndex 96), ByShape.mark53, ByShape.mark96, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 53), (blockIndex 97), ByShape.mark53, ByShape.mark97, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 53), (blockIndex 98), ByShape.mark53, ByShape.mark98, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 53), (blockIndex 99), ByShape.mark53, ByShape.mark99, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 53), (blockIndex 100), ByShape.mark53, ByShape.mark100, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 53), (blockIndex 101), ByShape.mark53, ByShape.mark101, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 53), (blockIndex 102), ByShape.mark53, ByShape.mark102, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 53), (blockIndex 103), ByShape.mark53, ByShape.mark103, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 53), (blockIndex 104), ByShape.mark53, ByShape.mark104, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 53), (blockIndex 105), ByShape.mark53, ByShape.mark105, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 53), (blockIndex 106), ByShape.mark53, ByShape.mark106, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove752)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9152
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9184


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 107), ByShape.mark53, ByShape.mark107, ByShape.template70, [
      (EN.Certificate.SharedKeys.v27965,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
      (EN.Certificate.SharedKeys.v35783,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 53), (blockIndex 108), ByShape.mark53, ByShape.mark108, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 53), (blockIndex 109), ByShape.mark53, ByShape.mark109, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 53), (blockIndex 110), ByShape.mark53, ByShape.mark110, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 53), (blockIndex 111), ByShape.mark53, ByShape.mark111, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 53), (blockIndex 112), ByShape.mark53, ByShape.mark112, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 53), (blockIndex 113), ByShape.mark53, ByShape.mark113, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 53), (blockIndex 114), ByShape.mark53, ByShape.mark114, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 53), (blockIndex 115), ByShape.mark53, ByShape.mark115, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 53), (blockIndex 116), ByShape.mark53, ByShape.mark116, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 117), ByShape.mark53, ByShape.mark117, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 118), ByShape.mark53, ByShape.mark118, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 119), ByShape.mark53, ByShape.mark119, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 120), ByShape.mark53, ByShape.mark120, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 121), ByShape.mark53, ByShape.mark121, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 122), ByShape.mark53, ByShape.mark122, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 123), ByShape.mark53, ByShape.mark123, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 124), ByShape.mark53, ByShape.mark124, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 53), (blockIndex 125), ByShape.mark53, ByShape.mark125, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 53), (blockIndex 126), ByShape.mark53, ByShape.mark126, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 53), (blockIndex 127), ByShape.mark53, ByShape.mark127, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 53), (blockIndex 128), ByShape.mark53, ByShape.mark128, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 53), (blockIndex 129), ByShape.mark53, ByShape.mark129, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 53), (blockIndex 130), ByShape.mark53, ByShape.mark130, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 53), (blockIndex 131), ByShape.mark53, ByShape.mark131, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 53), (blockIndex 132), ByShape.mark53, ByShape.mark132, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 53), (blockIndex 133), ByShape.mark53, ByShape.mark133, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v35998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 53), (blockIndex 134), ByShape.mark53, ByShape.mark134, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 53), (blockIndex 135), ByShape.mark53, ByShape.mark135, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v35999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 53), (blockIndex 136), ByShape.mark53, ByShape.mark136, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 53), (blockIndex 137), ByShape.mark53, ByShape.mark137, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 53), (blockIndex 138), ByShape.mark53, ByShape.mark138, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove789)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9184
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9216


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 139), ByShape.mark53, ByShape.mark139, ByShape.template73, [
      (EN.Certificate.SharedKeys.v29209,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
      (EN.Certificate.SharedKeys.v36003,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 53), (blockIndex 140), ByShape.mark53, ByShape.mark140, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 53), (blockIndex 141), ByShape.mark53, ByShape.mark141, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 53), (blockIndex 142), ByShape.mark53, ByShape.mark142, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 143), ByShape.mark53, ByShape.mark143, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 144), ByShape.mark53, ByShape.mark144, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 145), ByShape.mark53, ByShape.mark145, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 146), ByShape.mark53, ByShape.mark146, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 147), ByShape.mark53, ByShape.mark147, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 148), ByShape.mark53, ByShape.mark148, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 149), ByShape.mark53, ByShape.mark149, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 150), ByShape.mark53, ByShape.mark150, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 151), ByShape.mark53, ByShape.mark151, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 152), ByShape.mark53, ByShape.mark152, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 53), (blockIndex 153), ByShape.mark53, ByShape.mark153, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 53), (blockIndex 154), ByShape.mark53, ByShape.mark154, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 53), (blockIndex 155), ByShape.mark53, ByShape.mark155, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 53), (blockIndex 156), ByShape.mark53, ByShape.mark156, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 53), (blockIndex 157), ByShape.mark53, ByShape.mark157, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 53), (blockIndex 158), ByShape.mark53, ByShape.mark158, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 53), (blockIndex 159), ByShape.mark53, ByShape.mark159, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 53), (blockIndex 160), ByShape.mark53, ByShape.mark160, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 53), (blockIndex 161), ByShape.mark53, ByShape.mark161, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 53), (blockIndex 162), ByShape.mark53, ByShape.mark162, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 53), (blockIndex 163), ByShape.mark53, ByShape.mark163, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 53), (blockIndex 164), ByShape.mark53, ByShape.mark164, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 53), (blockIndex 165), ByShape.mark53, ByShape.mark165, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 166), ByShape.mark53, ByShape.mark166, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 167), ByShape.mark53, ByShape.mark167, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 53), (blockIndex 168), ByShape.mark53, ByShape.mark168, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 169), ByShape.mark53, ByShape.mark169, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 170), ByShape.mark53, ByShape.mark170, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9216
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9248


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 171), ByShape.mark53, ByShape.mark171, ByShape.template77, [
      (EN.Certificate.SharedKeys.v20287,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
      (EN.Certificate.SharedKeys.v29836,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 172), ByShape.mark53, ByShape.mark172, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 173), ByShape.mark53, ByShape.mark173, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 53), (blockIndex 174), ByShape.mark53, ByShape.mark174, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 53), (blockIndex 175), ByShape.mark53, ByShape.mark175, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 53), (blockIndex 176), ByShape.mark53, ByShape.mark176, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 53), (blockIndex 177), ByShape.mark53, ByShape.mark177, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 53), (blockIndex 178), ByShape.mark53, ByShape.mark178, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 53), (blockIndex 179), ByShape.mark53, ByShape.mark179, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 53), (blockIndex 180), ByShape.mark53, ByShape.mark180, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 53), (blockIndex 181), ByShape.mark53, ByShape.mark181, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 53), (blockIndex 182), ByShape.mark53, ByShape.mark182, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 53), (blockIndex 183), ByShape.mark53, ByShape.mark183, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 53), (blockIndex 184), ByShape.mark53, ByShape.mark184, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v33663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 53), (blockIndex 185), ByShape.mark53, ByShape.mark185, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 53), (blockIndex 186), ByShape.mark53, ByShape.mark186, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 53), (blockIndex 187), ByShape.mark53, ByShape.mark187, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v33681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 53), (blockIndex 188), ByShape.mark53, ByShape.mark188, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 53), (blockIndex 189), ByShape.mark53, ByShape.mark189, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 53), (blockIndex 190), ByShape.mark53, ByShape.mark190, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 53), (blockIndex 191), ByShape.mark53, ByShape.mark191, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 53), (blockIndex 192), ByShape.mark53, ByShape.mark192, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 53), (blockIndex 193), ByShape.mark53, ByShape.mark193, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 53), (blockIndex 194), ByShape.mark53, ByShape.mark194, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 53), (blockIndex 195), ByShape.mark53, ByShape.mark195, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 53), (blockIndex 196), ByShape.mark53, ByShape.mark196, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 53), (blockIndex 197), ByShape.mark53, ByShape.mark197, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 53), (blockIndex 198), ByShape.mark53, ByShape.mark198, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 53), (blockIndex 199), ByShape.mark53, ByShape.mark199, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 53), (blockIndex 200), ByShape.mark53, ByShape.mark200, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 53), (blockIndex 201), ByShape.mark53, ByShape.mark201, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 53), (blockIndex 202), ByShape.mark53, ByShape.mark202, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9248
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9280


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 203), ByShape.mark53, ByShape.mark203, ByShape.template52, [
      (EN.Certificate.SharedKeys.v20702,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
      (EN.Certificate.SharedKeys.v30099,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 53), (blockIndex 204), ByShape.mark53, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 53), (blockIndex 205), ByShape.mark53, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 53), (blockIndex 206), ByShape.mark53, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 53), (blockIndex 207), ByShape.mark53, ByShape.mark207, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 53), (blockIndex 208), ByShape.mark53, ByShape.mark208, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 53), (blockIndex 209), ByShape.mark53, ByShape.mark209, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 53), (blockIndex 210), ByShape.mark53, ByShape.mark210, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 53), (blockIndex 211), ByShape.mark53, ByShape.mark211, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 53), (blockIndex 212), ByShape.mark53, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 53), (blockIndex 213), ByShape.mark53, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 53), (blockIndex 214), ByShape.mark53, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 53), (blockIndex 215), ByShape.mark53, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 53), (blockIndex 216), ByShape.mark53, ByShape.mark216, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 217), ByShape.mark53, ByShape.mark217, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 218), ByShape.mark53, ByShape.mark218, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 219), ByShape.mark53, ByShape.mark219, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 220), ByShape.mark53, ByShape.mark220, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 221), ByShape.mark53, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 222), ByShape.mark53, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 223), ByShape.mark53, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 224), ByShape.mark53, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 225), ByShape.mark53, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 53), (blockIndex 226), ByShape.mark53, ByShape.mark226, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 53), (blockIndex 227), ByShape.mark53, ByShape.mark227, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 53), (blockIndex 228), ByShape.mark53, ByShape.mark228, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 53), (blockIndex 229), ByShape.mark53, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 53), (blockIndex 230), ByShape.mark53, ByShape.mark230, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 53), (blockIndex 231), ByShape.mark53, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 53), (blockIndex 232), ByShape.mark53, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 53), (blockIndex 233), ByShape.mark53, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 53), (blockIndex 234), ByShape.mark53, ByShape.mark234, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9280
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9312


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 235), ByShape.mark53, ByShape.mark235, ByShape.template56, [
      (EN.Certificate.SharedKeys.v29832,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
      (EN.Certificate.SharedKeys.v36176,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 53), (blockIndex 236), ByShape.mark53, ByShape.mark236, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 53), (blockIndex 237), ByShape.mark53, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 53), (blockIndex 238), ByShape.mark53, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 53), (blockIndex 239), ByShape.mark53, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 53), (blockIndex 240), ByShape.mark53, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 53), (blockIndex 241), ByShape.mark53, ByShape.mark241, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 53), (blockIndex 242), ByShape.mark53, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 53), (blockIndex 243), ByShape.mark53, ByShape.mark243, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 53), (blockIndex 244), ByShape.mark53, ByShape.mark244, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 53), (blockIndex 245), ByShape.mark53, ByShape.mark245, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 53), (blockIndex 246), ByShape.mark53, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 53), (blockIndex 247), ByShape.mark53, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 53), (blockIndex 248), ByShape.mark53, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 53), (blockIndex 249), ByShape.mark53, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 53), (blockIndex 250), ByShape.mark53, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 53), (blockIndex 251), ByShape.mark53, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 53), (blockIndex 252), ByShape.mark53, ByShape.mark252, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 253), ByShape.mark53, ByShape.mark253, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 254), ByShape.mark53, ByShape.mark254, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 255), ByShape.mark53, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 256), ByShape.mark53, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 257), ByShape.mark53, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 258), ByShape.mark53, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 259), ByShape.mark53, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 260), ByShape.mark53, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 261), ByShape.mark53, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 53), (blockIndex 262), ByShape.mark53, ByShape.mark262, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 53), (blockIndex 263), ByShape.mark53, ByShape.mark263, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 53), (blockIndex 264), ByShape.mark53, ByShape.mark264, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 53), (blockIndex 265), ByShape.mark53, ByShape.mark265, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 53), (blockIndex 266), ByShape.mark53, ByShape.mark266, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9312
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9344


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 267), ByShape.mark53, ByShape.mark267, ByShape.template59, [
      (EN.Certificate.SharedKeys.v30003,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
      (EN.Certificate.SharedKeys.v36258,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 53), (blockIndex 268), ByShape.mark53, ByShape.mark268, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 53), (blockIndex 269), ByShape.mark53, ByShape.mark269, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 53), (blockIndex 270), ByShape.mark53, ByShape.mark270, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 53), (blockIndex 271), ByShape.mark53, ByShape.mark271, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 272), ByShape.mark53, ByShape.mark272, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 273), ByShape.mark53, ByShape.mark273, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 274), ByShape.mark53, ByShape.mark274, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 275), ByShape.mark53, ByShape.mark275, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 276), ByShape.mark53, ByShape.mark276, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 277), ByShape.mark53, ByShape.mark277, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 278), ByShape.mark53, ByShape.mark278, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 279), ByShape.mark53, ByShape.mark279, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 280), ByShape.mark53, ByShape.mark280, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 53), (blockIndex 281), ByShape.mark53, ByShape.mark281, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 282), ByShape.mark53, ByShape.mark282, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 283), ByShape.mark53, ByShape.mark283, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 284), ByShape.mark53, ByShape.mark284, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 285), ByShape.mark53, ByShape.mark285, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 286), ByShape.mark53, ByShape.mark286, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 287), ByShape.mark53, ByShape.mark287, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 288), ByShape.mark53, ByShape.mark288, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 289), ByShape.mark53, ByShape.mark289, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 290), ByShape.mark53, ByShape.mark290, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 53), (blockIndex 291), ByShape.mark53, ByShape.mark291, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 53), (blockIndex 292), ByShape.mark53, ByShape.mark292, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 53), (blockIndex 293), ByShape.mark53, ByShape.mark293, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 53), (blockIndex 294), ByShape.mark53, ByShape.mark294, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 53), (blockIndex 295), ByShape.mark53, ByShape.mark295, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 53), (blockIndex 296), ByShape.mark53, ByShape.mark296, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 53), (blockIndex 297), ByShape.mark53, ByShape.mark297, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 53), (blockIndex 298), ByShape.mark53, ByShape.mark298, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9344
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9376


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 299), ByShape.mark53, ByShape.mark299, ByShape.template62, [
      (EN.Certificate.SharedKeys.v34212,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
      (EN.Certificate.SharedKeys.v36530,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 53), (blockIndex 300), ByShape.mark53, ByShape.mark300, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 53), (blockIndex 301), ByShape.mark53, ByShape.mark301, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 54), ByShape.mark54, ByShape.mark54, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 54), (blockIndex 55), ByShape.mark54, ByShape.mark55, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 54), (blockIndex 56), ByShape.mark54, ByShape.mark56, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 54), (blockIndex 57), ByShape.mark54, ByShape.mark57, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 54), (blockIndex 58), ByShape.mark54, ByShape.mark58, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 54), (blockIndex 59), ByShape.mark54, ByShape.mark59, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 54), (blockIndex 60), ByShape.mark54, ByShape.mark60, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v25508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 54), (blockIndex 61), ByShape.mark54, ByShape.mark61, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 54), (blockIndex 62), ByShape.mark54, ByShape.mark62, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 54), (blockIndex 63), ByShape.mark54, ByShape.mark63, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 54), (blockIndex 64), ByShape.mark54, ByShape.mark64, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 54), (blockIndex 65), ByShape.mark54, ByShape.mark65, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 54), (blockIndex 66), ByShape.mark54, ByShape.mark66, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 54), (blockIndex 67), ByShape.mark54, ByShape.mark67, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 54), (blockIndex 68), ByShape.mark54, ByShape.mark68, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 54), (blockIndex 69), ByShape.mark54, ByShape.mark69, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 54), (blockIndex 70), ByShape.mark54, ByShape.mark70, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 54), (blockIndex 71), ByShape.mark54, ByShape.mark71, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 54), (blockIndex 72), ByShape.mark54, ByShape.mark72, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 54), (blockIndex 73), ByShape.mark54, ByShape.mark73, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 54), (blockIndex 74), ByShape.mark54, ByShape.mark74, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 54), (blockIndex 75), ByShape.mark54, ByShape.mark75, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 54), (blockIndex 76), ByShape.mark54, ByShape.mark76, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 54), (blockIndex 77), ByShape.mark54, ByShape.mark77, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 54), (blockIndex 78), ByShape.mark54, ByShape.mark78, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 79), ByShape.mark54, ByShape.mark79, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 54), (blockIndex 80), ByShape.mark54, ByShape.mark80, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 81), ByShape.mark54, ByShape.mark81, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24756,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 54), (blockIndex 82), ByShape.mark54, ByShape.mark82, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9376
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9408


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 83), ByShape.mark54, ByShape.mark83, ByShape.template67, [
      (EN.Certificate.SharedKeys.v24758,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
      (EN.Certificate.SharedKeys.v33094,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 54), (blockIndex 84), ByShape.mark54, ByShape.mark84, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 85), ByShape.mark54, ByShape.mark85, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 54), (blockIndex 86), ByShape.mark54, ByShape.mark86, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 87), ByShape.mark54, ByShape.mark87, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 54), (blockIndex 88), ByShape.mark54, ByShape.mark88, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 89), ByShape.mark54, ByShape.mark89, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 54), (blockIndex 90), ByShape.mark54, ByShape.mark90, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 54), (blockIndex 91), ByShape.mark54, ByShape.mark91, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 54), (blockIndex 92), ByShape.mark54, ByShape.mark92, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 54), (blockIndex 93), ByShape.mark54, ByShape.mark93, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 54), (blockIndex 94), ByShape.mark54, ByShape.mark94, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 54), (blockIndex 95), ByShape.mark54, ByShape.mark95, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 54), (blockIndex 96), ByShape.mark54, ByShape.mark96, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 54), (blockIndex 97), ByShape.mark54, ByShape.mark97, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 54), (blockIndex 98), ByShape.mark54, ByShape.mark98, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 54), (blockIndex 99), ByShape.mark54, ByShape.mark99, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 54), (blockIndex 100), ByShape.mark54, ByShape.mark100, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 54), (blockIndex 101), ByShape.mark54, ByShape.mark101, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 54), (blockIndex 102), ByShape.mark54, ByShape.mark102, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 54), (blockIndex 103), ByShape.mark54, ByShape.mark103, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 54), (blockIndex 104), ByShape.mark54, ByShape.mark104, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 54), (blockIndex 105), ByShape.mark54, ByShape.mark105, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 54), (blockIndex 106), ByShape.mark54, ByShape.mark106, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 54), (blockIndex 107), ByShape.mark54, ByShape.mark107, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 54), (blockIndex 108), ByShape.mark54, ByShape.mark108, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 54), (blockIndex 109), ByShape.mark54, ByShape.mark109, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 54), (blockIndex 110), ByShape.mark54, ByShape.mark110, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 54), (blockIndex 111), ByShape.mark54, ByShape.mark111, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 54), (blockIndex 112), ByShape.mark54, ByShape.mark112, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 54), (blockIndex 113), ByShape.mark54, ByShape.mark113, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 54), (blockIndex 114), ByShape.mark54, ByShape.mark114, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9408
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9440


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 115), ByShape.mark54, ByShape.mark115, ByShape.template70, [
      (EN.Certificate.SharedKeys.v27985,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
      (EN.Certificate.SharedKeys.v35801,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 54), (blockIndex 116), ByShape.mark54, ByShape.mark116, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 117), ByShape.mark54, ByShape.mark117, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 118), ByShape.mark54, ByShape.mark118, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 119), ByShape.mark54, ByShape.mark119, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 120), ByShape.mark54, ByShape.mark120, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 121), ByShape.mark54, ByShape.mark121, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 122), ByShape.mark54, ByShape.mark122, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 123), ByShape.mark54, ByShape.mark123, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 124), ByShape.mark54, ByShape.mark124, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 54), (blockIndex 125), ByShape.mark54, ByShape.mark125, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 54), (blockIndex 126), ByShape.mark54, ByShape.mark126, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 54), (blockIndex 127), ByShape.mark54, ByShape.mark127, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 54), (blockIndex 128), ByShape.mark54, ByShape.mark128, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 54), (blockIndex 129), ByShape.mark54, ByShape.mark129, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 54), (blockIndex 130), ByShape.mark54, ByShape.mark130, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 54), (blockIndex 131), ByShape.mark54, ByShape.mark131, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 54), (blockIndex 132), ByShape.mark54, ByShape.mark132, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 54), (blockIndex 133), ByShape.mark54, ByShape.mark133, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 54), (blockIndex 134), ByShape.mark54, ByShape.mark134, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 54), (blockIndex 135), ByShape.mark54, ByShape.mark135, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 54), (blockIndex 136), ByShape.mark54, ByShape.mark136, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 54), (blockIndex 137), ByShape.mark54, ByShape.mark137, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 54), (blockIndex 138), ByShape.mark54, ByShape.mark138, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 54), (blockIndex 139), ByShape.mark54, ByShape.mark139, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 54), (blockIndex 140), ByShape.mark54, ByShape.mark140, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 54), (blockIndex 141), ByShape.mark54, ByShape.mark141, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 54), (blockIndex 142), ByShape.mark54, ByShape.mark142, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 54), (blockIndex 143), ByShape.mark54, ByShape.mark143, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 54), (blockIndex 144), ByShape.mark54, ByShape.mark144, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 54), (blockIndex 145), ByShape.mark54, ByShape.mark145, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 54), (blockIndex 146), ByShape.mark54, ByShape.mark146, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9440
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9472


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 147), ByShape.mark54, ByShape.mark147, ByShape.template74, [
      (EN.Certificate.SharedKeys.v29522,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
      (EN.Certificate.SharedKeys.v36069,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 54), (blockIndex 148), ByShape.mark54, ByShape.mark148, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 54), (blockIndex 149), ByShape.mark54, ByShape.mark149, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 54), (blockIndex 150), ByShape.mark54, ByShape.mark150, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 54), (blockIndex 151), ByShape.mark54, ByShape.mark151, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 54), (blockIndex 152), ByShape.mark54, ByShape.mark152, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 153), ByShape.mark54, ByShape.mark153, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 54), (blockIndex 154), ByShape.mark54, ByShape.mark154, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 155), ByShape.mark54, ByShape.mark155, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 54), (blockIndex 156), ByShape.mark54, ByShape.mark156, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 157), ByShape.mark54, ByShape.mark157, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 54), (blockIndex 158), ByShape.mark54, ByShape.mark158, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 159), ByShape.mark54, ByShape.mark159, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 54), (blockIndex 160), ByShape.mark54, ByShape.mark160, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 161), ByShape.mark54, ByShape.mark161, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 54), (blockIndex 162), ByShape.mark54, ByShape.mark162, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 54), (blockIndex 163), ByShape.mark54, ByShape.mark163, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 54), (blockIndex 164), ByShape.mark54, ByShape.mark164, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 54), (blockIndex 165), ByShape.mark54, ByShape.mark165, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 166), ByShape.mark54, ByShape.mark166, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 54), (blockIndex 167), ByShape.mark54, ByShape.mark167, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 54), (blockIndex 168), ByShape.mark54, ByShape.mark168, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 169), ByShape.mark54, ByShape.mark169, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 170), ByShape.mark54, ByShape.mark170, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 54), (blockIndex 171), ByShape.mark54, ByShape.mark171, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 54), (blockIndex 172), ByShape.mark54, ByShape.mark172, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 54), (blockIndex 173), ByShape.mark54, ByShape.mark173, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 54), (blockIndex 174), ByShape.mark54, ByShape.mark174, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 54), (blockIndex 175), ByShape.mark54, ByShape.mark175, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 54), (blockIndex 176), ByShape.mark54, ByShape.mark176, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 54), (blockIndex 177), ByShape.mark54, ByShape.mark177, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 54), (blockIndex 178), ByShape.mark54, ByShape.mark178, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9472
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9504


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 179), ByShape.mark54, ByShape.mark179, ByShape.template78, [
      (EN.Certificate.SharedKeys.v23707,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
      (EN.Certificate.SharedKeys.v33551,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 54), (blockIndex 180), ByShape.mark54, ByShape.mark180, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 54), (blockIndex 181), ByShape.mark54, ByShape.mark181, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 54), (blockIndex 182), ByShape.mark54, ByShape.mark182, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23852,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 54), (blockIndex 183), ByShape.mark54, ByShape.mark183, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 54), (blockIndex 184), ByShape.mark54, ByShape.mark184, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v33666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 54), (blockIndex 185), ByShape.mark54, ByShape.mark185, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 54), (blockIndex 186), ByShape.mark54, ByShape.mark186, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23857,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 54), (blockIndex 187), ByShape.mark54, ByShape.mark187, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23857,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v33708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 54), (blockIndex 188), ByShape.mark54, ByShape.mark188, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 54), (blockIndex 189), ByShape.mark54, ByShape.mark189, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23858,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 54), (blockIndex 190), ByShape.mark54, ByShape.mark190, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 54), (blockIndex 191), ByShape.mark54, ByShape.mark191, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 54), (blockIndex 192), ByShape.mark54, ByShape.mark192, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 54), (blockIndex 193), ByShape.mark54, ByShape.mark193, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 54), (blockIndex 194), ByShape.mark54, ByShape.mark194, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 54), (blockIndex 195), ByShape.mark54, ByShape.mark195, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 54), (blockIndex 196), ByShape.mark54, ByShape.mark196, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 54), (blockIndex 197), ByShape.mark54, ByShape.mark197, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 54), (blockIndex 198), ByShape.mark54, ByShape.mark198, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 54), (blockIndex 199), ByShape.mark54, ByShape.mark199, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 54), (blockIndex 200), ByShape.mark54, ByShape.mark200, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 54), (blockIndex 201), ByShape.mark54, ByShape.mark201, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 54), (blockIndex 202), ByShape.mark54, ByShape.mark202, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 54), (blockIndex 203), ByShape.mark54, ByShape.mark203, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 54), (blockIndex 204), ByShape.mark54, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 54), (blockIndex 205), ByShape.mark54, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 54), (blockIndex 206), ByShape.mark54, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 54), (blockIndex 207), ByShape.mark54, ByShape.mark207, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 54), (blockIndex 208), ByShape.mark54, ByShape.mark208, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 54), (blockIndex 209), ByShape.mark54, ByShape.mark209, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 54), (blockIndex 210), ByShape.mark54, ByShape.mark210, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9504
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9536


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 211), ByShape.mark54, ByShape.mark211, ByShape.template53, [
      (EN.Certificate.SharedKeys.v23977,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v34067,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 54), (blockIndex 212), ByShape.mark54, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 54), (blockIndex 213), ByShape.mark54, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 54), (blockIndex 214), ByShape.mark54, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 54), (blockIndex 215), ByShape.mark54, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 54), (blockIndex 216), ByShape.mark54, ByShape.mark216, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 217), ByShape.mark54, ByShape.mark217, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 218), ByShape.mark54, ByShape.mark218, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 219), ByShape.mark54, ByShape.mark219, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 220), ByShape.mark54, ByShape.mark220, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 221), ByShape.mark54, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 222), ByShape.mark54, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 223), ByShape.mark54, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 224), ByShape.mark54, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 225), ByShape.mark54, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 54), (blockIndex 226), ByShape.mark54, ByShape.mark226, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 54), (blockIndex 227), ByShape.mark54, ByShape.mark227, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 54), (blockIndex 228), ByShape.mark54, ByShape.mark228, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 54), (blockIndex 229), ByShape.mark54, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 54), (blockIndex 230), ByShape.mark54, ByShape.mark230, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 54), (blockIndex 231), ByShape.mark54, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 54), (blockIndex 232), ByShape.mark54, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 54), (blockIndex 233), ByShape.mark54, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 54), (blockIndex 234), ByShape.mark54, ByShape.mark234, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 54), (blockIndex 235), ByShape.mark54, ByShape.mark235, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 54), (blockIndex 236), ByShape.mark54, ByShape.mark236, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 54), (blockIndex 237), ByShape.mark54, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 54), (blockIndex 238), ByShape.mark54, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 54), (blockIndex 239), ByShape.mark54, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 54), (blockIndex 240), ByShape.mark54, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 54), (blockIndex 241), ByShape.mark54, ByShape.mark241, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 54), (blockIndex 242), ByShape.mark54, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9536
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9568


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 243), ByShape.mark54, ByShape.mark243, ByShape.template57, [
      (EN.Certificate.SharedKeys.v33520,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
      (EN.Certificate.SharedKeys.v36387,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 54), (blockIndex 244), ByShape.mark54, ByShape.mark244, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 54), (blockIndex 245), ByShape.mark54, ByShape.mark245, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 54), (blockIndex 246), ByShape.mark54, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 54), (blockIndex 247), ByShape.mark54, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 54), (blockIndex 248), ByShape.mark54, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 54), (blockIndex 249), ByShape.mark54, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 54), (blockIndex 250), ByShape.mark54, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 54), (blockIndex 251), ByShape.mark54, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 54), (blockIndex 252), ByShape.mark54, ByShape.mark252, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 54), (blockIndex 253), ByShape.mark54, ByShape.mark253, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 54), (blockIndex 254), ByShape.mark54, ByShape.mark254, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 54), (blockIndex 255), ByShape.mark54, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 54), (blockIndex 256), ByShape.mark54, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 54), (blockIndex 257), ByShape.mark54, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 54), (blockIndex 258), ByShape.mark54, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 54), (blockIndex 259), ByShape.mark54, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 54), (blockIndex 260), ByShape.mark54, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 54), (blockIndex 261), ByShape.mark54, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 54), (blockIndex 262), ByShape.mark54, ByShape.mark262, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 54), (blockIndex 263), ByShape.mark54, ByShape.mark263, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 54), (blockIndex 264), ByShape.mark54, ByShape.mark264, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 54), (blockIndex 265), ByShape.mark54, ByShape.mark265, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 54), (blockIndex 266), ByShape.mark54, ByShape.mark266, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 54), (blockIndex 267), ByShape.mark54, ByShape.mark267, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 54), (blockIndex 268), ByShape.mark54, ByShape.mark268, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 54), (blockIndex 269), ByShape.mark54, ByShape.mark269, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 54), (blockIndex 270), ByShape.mark54, ByShape.mark270, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 54), (blockIndex 271), ByShape.mark54, ByShape.mark271, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 54), (blockIndex 272), ByShape.mark54, ByShape.mark272, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 54), (blockIndex 273), ByShape.mark54, ByShape.mark273, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 54), (blockIndex 274), ByShape.mark54, ByShape.mark274, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9568
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9600


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 275), ByShape.mark54, ByShape.mark275, ByShape.template60, [
      (EN.Certificate.SharedKeys.v30103,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
      (EN.Certificate.SharedKeys.v36315,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 54), (blockIndex 276), ByShape.mark54, ByShape.mark276, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 54), (blockIndex 277), ByShape.mark54, ByShape.mark277, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 54), (blockIndex 278), ByShape.mark54, ByShape.mark278, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 54), (blockIndex 279), ByShape.mark54, ByShape.mark279, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 54), (blockIndex 280), ByShape.mark54, ByShape.mark280, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 54), (blockIndex 281), ByShape.mark54, ByShape.mark281, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 282), ByShape.mark54, ByShape.mark282, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 283), ByShape.mark54, ByShape.mark283, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 284), ByShape.mark54, ByShape.mark284, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 285), ByShape.mark54, ByShape.mark285, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 286), ByShape.mark54, ByShape.mark286, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 287), ByShape.mark54, ByShape.mark287, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 288), ByShape.mark54, ByShape.mark288, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 289), ByShape.mark54, ByShape.mark289, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 290), ByShape.mark54, ByShape.mark290, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 54), (blockIndex 291), ByShape.mark54, ByShape.mark291, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 292), ByShape.mark54, ByShape.mark292, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 293), ByShape.mark54, ByShape.mark293, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 294), ByShape.mark54, ByShape.mark294, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 295), ByShape.mark54, ByShape.mark295, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 296), ByShape.mark54, ByShape.mark296, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 297), ByShape.mark54, ByShape.mark297, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 298), ByShape.mark54, ByShape.mark298, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 299), ByShape.mark54, ByShape.mark299, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 300), ByShape.mark54, ByShape.mark300, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 54), (blockIndex 301), ByShape.mark54, ByShape.mark301, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 55), ByShape.mark55, ByShape.mark55, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 55), (blockIndex 56), ByShape.mark55, ByShape.mark56, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 55), (blockIndex 57), ByShape.mark55, ByShape.mark57, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 55), (blockIndex 58), ByShape.mark55, ByShape.mark58, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 55), (blockIndex 59), ByShape.mark55, ByShape.mark59, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9600
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9632


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 60), ByShape.mark55, ByShape.mark60, ByShape.template63, [
      (EN.Certificate.SharedKeys.v17577,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove110),
      (EN.Certificate.SharedKeys.v25502,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 55), (blockIndex 61), ByShape.mark55, ByShape.mark61, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 55), (blockIndex 62), ByShape.mark55, ByShape.mark62, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 55), (blockIndex 63), ByShape.mark55, ByShape.mark63, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 55), (blockIndex 64), ByShape.mark55, ByShape.mark64, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 55), (blockIndex 65), ByShape.mark55, ByShape.mark65, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 55), (blockIndex 66), ByShape.mark55, ByShape.mark66, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 55), (blockIndex 67), ByShape.mark55, ByShape.mark67, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 55), (blockIndex 68), ByShape.mark55, ByShape.mark68, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 55), (blockIndex 69), ByShape.mark55, ByShape.mark69, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 55), (blockIndex 70), ByShape.mark55, ByShape.mark70, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 55), (blockIndex 71), ByShape.mark55, ByShape.mark71, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 55), (blockIndex 72), ByShape.mark55, ByShape.mark72, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 55), (blockIndex 73), ByShape.mark55, ByShape.mark73, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 55), (blockIndex 74), ByShape.mark55, ByShape.mark74, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 55), (blockIndex 75), ByShape.mark55, ByShape.mark75, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 55), (blockIndex 76), ByShape.mark55, ByShape.mark76, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 55), (blockIndex 77), ByShape.mark55, ByShape.mark77, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 55), (blockIndex 78), ByShape.mark55, ByShape.mark78, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 55), (blockIndex 79), ByShape.mark55, ByShape.mark79, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 55), (blockIndex 80), ByShape.mark55, ByShape.mark80, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 55), (blockIndex 81), ByShape.mark55, ByShape.mark81, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 55), (blockIndex 82), ByShape.mark55, ByShape.mark82, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 55), (blockIndex 83), ByShape.mark55, ByShape.mark83, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 55), (blockIndex 84), ByShape.mark55, ByShape.mark84, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 55), (blockIndex 85), ByShape.mark55, ByShape.mark85, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 55), (blockIndex 86), ByShape.mark55, ByShape.mark86, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 55), (blockIndex 87), ByShape.mark55, ByShape.mark87, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 55), (blockIndex 88), ByShape.mark55, ByShape.mark88, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 55), (blockIndex 89), ByShape.mark55, ByShape.mark89, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 55), (blockIndex 90), ByShape.mark55, ByShape.mark90, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 55), (blockIndex 91), ByShape.mark55, ByShape.mark91, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9632
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9664


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 92), ByShape.mark55, ByShape.mark92, ByShape.template68, [
      (EN.Certificate.SharedKeys.v24988,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
      (EN.Certificate.SharedKeys.v35061,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 55), (blockIndex 93), ByShape.mark55, ByShape.mark93, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 55), (blockIndex 94), ByShape.mark55, ByShape.mark94, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 55), (blockIndex 95), ByShape.mark55, ByShape.mark95, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 55), (blockIndex 96), ByShape.mark55, ByShape.mark96, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 55), (blockIndex 97), ByShape.mark55, ByShape.mark97, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 55), (blockIndex 98), ByShape.mark55, ByShape.mark98, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 55), (blockIndex 99), ByShape.mark55, ByShape.mark99, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 55), (blockIndex 100), ByShape.mark55, ByShape.mark100, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 55), (blockIndex 101), ByShape.mark55, ByShape.mark101, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 55), (blockIndex 102), ByShape.mark55, ByShape.mark102, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 55), (blockIndex 103), ByShape.mark55, ByShape.mark103, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 55), (blockIndex 104), ByShape.mark55, ByShape.mark104, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 55), (blockIndex 105), ByShape.mark55, ByShape.mark105, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 55), (blockIndex 106), ByShape.mark55, ByShape.mark106, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 55), (blockIndex 107), ByShape.mark55, ByShape.mark107, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 55), (blockIndex 108), ByShape.mark55, ByShape.mark108, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 55), (blockIndex 109), ByShape.mark55, ByShape.mark109, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 55), (blockIndex 110), ByShape.mark55, ByShape.mark110, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 55), (blockIndex 111), ByShape.mark55, ByShape.mark111, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 55), (blockIndex 112), ByShape.mark55, ByShape.mark112, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 55), (blockIndex 113), ByShape.mark55, ByShape.mark113, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 55), (blockIndex 114), ByShape.mark55, ByShape.mark114, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 55), (blockIndex 115), ByShape.mark55, ByShape.mark115, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 55), (blockIndex 116), ByShape.mark55, ByShape.mark116, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 55), (blockIndex 117), ByShape.mark55, ByShape.mark117, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 55), (blockIndex 118), ByShape.mark55, ByShape.mark118, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 55), (blockIndex 119), ByShape.mark55, ByShape.mark119, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 55), (blockIndex 120), ByShape.mark55, ByShape.mark120, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 55), (blockIndex 121), ByShape.mark55, ByShape.mark121, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 55), (blockIndex 122), ByShape.mark55, ByShape.mark122, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 55), (blockIndex 123), ByShape.mark55, ByShape.mark123, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9664
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9696


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 124), ByShape.mark55, ByShape.mark124, ByShape.template72, [
      (EN.Certificate.SharedKeys.v25482,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
      (EN.Certificate.SharedKeys.v35353,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 55), (blockIndex 125), ByShape.mark55, ByShape.mark125, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 55), (blockIndex 126), ByShape.mark55, ByShape.mark126, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 55), (blockIndex 127), ByShape.mark55, ByShape.mark127, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 55), (blockIndex 128), ByShape.mark55, ByShape.mark128, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 55), (blockIndex 129), ByShape.mark55, ByShape.mark129, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 55), (blockIndex 130), ByShape.mark55, ByShape.mark130, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 55), (blockIndex 131), ByShape.mark55, ByShape.mark131, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 55), (blockIndex 132), ByShape.mark55, ByShape.mark132, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 55), (blockIndex 133), ByShape.mark55, ByShape.mark133, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v35999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 55), (blockIndex 134), ByShape.mark55, ByShape.mark134, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 55), (blockIndex 135), ByShape.mark55, ByShape.mark135, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 55), (blockIndex 136), ByShape.mark55, ByShape.mark136, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 55), (blockIndex 137), ByShape.mark55, ByShape.mark137, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 55), (blockIndex 138), ByShape.mark55, ByShape.mark138, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 55), (blockIndex 139), ByShape.mark55, ByShape.mark139, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 55), (blockIndex 140), ByShape.mark55, ByShape.mark140, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 55), (blockIndex 141), ByShape.mark55, ByShape.mark141, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 55), (blockIndex 142), ByShape.mark55, ByShape.mark142, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 143), ByShape.mark55, ByShape.mark143, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 144), ByShape.mark55, ByShape.mark144, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 145), ByShape.mark55, ByShape.mark145, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 146), ByShape.mark55, ByShape.mark146, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 147), ByShape.mark55, ByShape.mark147, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 148), ByShape.mark55, ByShape.mark148, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 149), ByShape.mark55, ByShape.mark149, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 150), ByShape.mark55, ByShape.mark150, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 151), ByShape.mark55, ByShape.mark151, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 55), (blockIndex 152), ByShape.mark55, ByShape.mark152, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 55), (blockIndex 153), ByShape.mark55, ByShape.mark153, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 55), (blockIndex 154), ByShape.mark55, ByShape.mark154, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 55), (blockIndex 155), ByShape.mark55, ByShape.mark155, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9696
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0096 -/
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9728


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 156), ByShape.mark55, ByShape.mark156, ByShape.template75, [
      (EN.Certificate.SharedKeys.v07751,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 55), (blockIndex 157), ByShape.mark55, ByShape.mark157, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 55), (blockIndex 158), ByShape.mark55, ByShape.mark158, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 55), (blockIndex 159), ByShape.mark55, ByShape.mark159, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 55), (blockIndex 160), ByShape.mark55, ByShape.mark160, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 55), (blockIndex 161), ByShape.mark55, ByShape.mark161, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 55), (blockIndex 162), ByShape.mark55, ByShape.mark162, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 55), (blockIndex 163), ByShape.mark55, ByShape.mark163, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 55), (blockIndex 164), ByShape.mark55, ByShape.mark164, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 55), (blockIndex 165), ByShape.mark55, ByShape.mark165, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 166), ByShape.mark55, ByShape.mark166, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 167), ByShape.mark55, ByShape.mark167, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 168), ByShape.mark55, ByShape.mark168, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20277,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 169), ByShape.mark55, ByShape.mark169, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 170), ByShape.mark55, ByShape.mark170, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 171), ByShape.mark55, ByShape.mark171, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 172), ByShape.mark55, ByShape.mark172, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 173), ByShape.mark55, ByShape.mark173, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 55), (blockIndex 174), ByShape.mark55, ByShape.mark174, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 55), (blockIndex 175), ByShape.mark55, ByShape.mark175, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 55), (blockIndex 176), ByShape.mark55, ByShape.mark176, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 55), (blockIndex 177), ByShape.mark55, ByShape.mark177, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 55), (blockIndex 178), ByShape.mark55, ByShape.mark178, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 55), (blockIndex 179), ByShape.mark55, ByShape.mark179, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 55), (blockIndex 180), ByShape.mark55, ByShape.mark180, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 55), (blockIndex 181), ByShape.mark55, ByShape.mark181, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 55), (blockIndex 182), ByShape.mark55, ByShape.mark182, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 55), (blockIndex 183), ByShape.mark55, ByShape.mark183, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 55), (blockIndex 184), ByShape.mark55, ByShape.mark184, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 55), (blockIndex 185), ByShape.mark55, ByShape.mark185, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 55), (blockIndex 186), ByShape.mark55, ByShape.mark186, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 55), (blockIndex 187), ByShape.mark55, ByShape.mark187, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9728
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9760


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 188), ByShape.mark55, ByShape.mark188, ByShape.template82, [
      (EN.Certificate.SharedKeys.v23848,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
      (EN.Certificate.SharedKeys.v33690,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 55), (blockIndex 189), ByShape.mark55, ByShape.mark189, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 55), (blockIndex 190), ByShape.mark55, ByShape.mark190, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 55), (blockIndex 191), ByShape.mark55, ByShape.mark191, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 55), (blockIndex 192), ByShape.mark55, ByShape.mark192, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 55), (blockIndex 193), ByShape.mark55, ByShape.mark193, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 55), (blockIndex 194), ByShape.mark55, ByShape.mark194, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 55), (blockIndex 195), ByShape.mark55, ByShape.mark195, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 55), (blockIndex 196), ByShape.mark55, ByShape.mark196, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 55), (blockIndex 197), ByShape.mark55, ByShape.mark197, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 55), (blockIndex 198), ByShape.mark55, ByShape.mark198, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 199), ByShape.mark55, ByShape.mark199, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 200), ByShape.mark55, ByShape.mark200, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 201), ByShape.mark55, ByShape.mark201, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 202), ByShape.mark55, ByShape.mark202, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 203), ByShape.mark55, ByShape.mark203, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 204), ByShape.mark55, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 205), ByShape.mark55, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 206), ByShape.mark55, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 207), ByShape.mark55, ByShape.mark207, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 55), (blockIndex 208), ByShape.mark55, ByShape.mark208, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 55), (blockIndex 209), ByShape.mark55, ByShape.mark209, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 55), (blockIndex 210), ByShape.mark55, ByShape.mark210, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 55), (blockIndex 211), ByShape.mark55, ByShape.mark211, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 55), (blockIndex 212), ByShape.mark55, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 55), (blockIndex 213), ByShape.mark55, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 55), (blockIndex 214), ByShape.mark55, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 55), (blockIndex 215), ByShape.mark55, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 55), (blockIndex 216), ByShape.mark55, ByShape.mark216, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 55), (blockIndex 217), ByShape.mark55, ByShape.mark217, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 55), (blockIndex 218), ByShape.mark55, ByShape.mark218, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 55), (blockIndex 219), ByShape.mark55, ByShape.mark219, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9760
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9792


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 220), ByShape.mark55, ByShape.mark220, ByShape.template54, [
      (EN.Certificate.SharedKeys.v24028,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
      (EN.Certificate.SharedKeys.v34224,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 55), (blockIndex 221), ByShape.mark55, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 55), (blockIndex 222), ByShape.mark55, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 55), (blockIndex 223), ByShape.mark55, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 55), (blockIndex 224), ByShape.mark55, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 55), (blockIndex 225), ByShape.mark55, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 55), (blockIndex 226), ByShape.mark55, ByShape.mark226, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 55), (blockIndex 227), ByShape.mark55, ByShape.mark227, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 55), (blockIndex 228), ByShape.mark55, ByShape.mark228, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 55), (blockIndex 229), ByShape.mark55, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 55), (blockIndex 230), ByShape.mark55, ByShape.mark230, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 55), (blockIndex 231), ByShape.mark55, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 55), (blockIndex 232), ByShape.mark55, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 55), (blockIndex 233), ByShape.mark55, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 55), (blockIndex 234), ByShape.mark55, ByShape.mark234, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 55), (blockIndex 235), ByShape.mark55, ByShape.mark235, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 55), (blockIndex 236), ByShape.mark55, ByShape.mark236, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 55), (blockIndex 237), ByShape.mark55, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 55), (blockIndex 238), ByShape.mark55, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 55), (blockIndex 239), ByShape.mark55, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 55), (blockIndex 240), ByShape.mark55, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 55), (blockIndex 241), ByShape.mark55, ByShape.mark241, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 55), (blockIndex 242), ByShape.mark55, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 55), (blockIndex 243), ByShape.mark55, ByShape.mark243, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 55), (blockIndex 244), ByShape.mark55, ByShape.mark244, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 55), (blockIndex 245), ByShape.mark55, ByShape.mark245, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 55), (blockIndex 246), ByShape.mark55, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 55), (blockIndex 247), ByShape.mark55, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 55), (blockIndex 248), ByShape.mark55, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 55), (blockIndex 249), ByShape.mark55, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 55), (blockIndex 250), ByShape.mark55, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 55), (blockIndex 251), ByShape.mark55, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9792
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9824


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 252), ByShape.mark55, ByShape.mark252, ByShape.template58, [
      (EN.Certificate.SharedKeys.v33675,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
      (EN.Certificate.SharedKeys.v36424,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 55), (blockIndex 253), ByShape.mark55, ByShape.mark253, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 55), (blockIndex 254), ByShape.mark55, ByShape.mark254, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 55), (blockIndex 255), ByShape.mark55, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 55), (blockIndex 256), ByShape.mark55, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 55), (blockIndex 257), ByShape.mark55, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 55), (blockIndex 258), ByShape.mark55, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 55), (blockIndex 259), ByShape.mark55, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 55), (blockIndex 260), ByShape.mark55, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 55), (blockIndex 261), ByShape.mark55, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 55), (blockIndex 262), ByShape.mark55, ByShape.mark262, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 55), (blockIndex 263), ByShape.mark55, ByShape.mark263, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 55), (blockIndex 264), ByShape.mark55, ByShape.mark264, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 55), (blockIndex 265), ByShape.mark55, ByShape.mark265, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 55), (blockIndex 266), ByShape.mark55, ByShape.mark266, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 55), (blockIndex 267), ByShape.mark55, ByShape.mark267, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 55), (blockIndex 268), ByShape.mark55, ByShape.mark268, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 55), (blockIndex 269), ByShape.mark55, ByShape.mark269, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 55), (blockIndex 270), ByShape.mark55, ByShape.mark270, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 55), (blockIndex 271), ByShape.mark55, ByShape.mark271, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 272), ByShape.mark55, ByShape.mark272, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 273), ByShape.mark55, ByShape.mark273, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 274), ByShape.mark55, ByShape.mark274, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 275), ByShape.mark55, ByShape.mark275, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 276), ByShape.mark55, ByShape.mark276, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 277), ByShape.mark55, ByShape.mark277, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 278), ByShape.mark55, ByShape.mark278, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 279), ByShape.mark55, ByShape.mark279, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 280), ByShape.mark55, ByShape.mark280, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 55), (blockIndex 281), ByShape.mark55, ByShape.mark281, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 55), (blockIndex 282), ByShape.mark55, ByShape.mark282, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 55), (blockIndex 283), ByShape.mark55, ByShape.mark283, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9824
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9856


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 284), ByShape.mark55, ByShape.mark284, ByShape.template61, [
      (EN.Certificate.SharedKeys.v34042,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
      (EN.Certificate.SharedKeys.v36499,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 55), (blockIndex 285), ByShape.mark55, ByShape.mark285, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 55), (blockIndex 286), ByShape.mark55, ByShape.mark286, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 55), (blockIndex 287), ByShape.mark55, ByShape.mark287, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 55), (blockIndex 288), ByShape.mark55, ByShape.mark288, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 55), (blockIndex 289), ByShape.mark55, ByShape.mark289, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 55), (blockIndex 290), ByShape.mark55, ByShape.mark290, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 55), (blockIndex 291), ByShape.mark55, ByShape.mark291, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 292), ByShape.mark55, ByShape.mark292, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 293), ByShape.mark55, ByShape.mark293, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 294), ByShape.mark55, ByShape.mark294, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 295), ByShape.mark55, ByShape.mark295, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 296), ByShape.mark55, ByShape.mark296, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 297), ByShape.mark55, ByShape.mark297, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 298), ByShape.mark55, ByShape.mark298, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 299), ByShape.mark55, ByShape.mark299, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 300), ByShape.mark55, ByShape.mark300, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 55), (blockIndex 301), ByShape.mark55, ByShape.mark301, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 56), (blockIndex 56), ByShape.mark56, ByShape.mark56, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v25490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 56), (blockIndex 57), ByShape.mark56, ByShape.mark57, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 56), (blockIndex 58), ByShape.mark56, ByShape.mark58, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 56), (blockIndex 59), ByShape.mark56, ByShape.mark59, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v25496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 56), (blockIndex 60), ByShape.mark56, ByShape.mark60, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v25495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 56), (blockIndex 61), ByShape.mark56, ByShape.mark61, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 56), (blockIndex 62), ByShape.mark56, ByShape.mark62, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 56), (blockIndex 63), ByShape.mark56, ByShape.mark63, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 56), (blockIndex 64), ByShape.mark56, ByShape.mark64, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 56), (blockIndex 65), ByShape.mark56, ByShape.mark65, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 56), (blockIndex 66), ByShape.mark56, ByShape.mark66, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 56), (blockIndex 67), ByShape.mark56, ByShape.mark67, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 56), (blockIndex 68), ByShape.mark56, ByShape.mark68, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 56), (blockIndex 69), ByShape.mark56, ByShape.mark69, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9856
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9888


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 70), ByShape.mark56, ByShape.mark70, ByShape.template65, [
      (EN.Certificate.SharedKeys.v20575,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
      (EN.Certificate.SharedKeys.v29516,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 56), (blockIndex 71), ByShape.mark56, ByShape.mark71, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 56), (blockIndex 72), ByShape.mark56, ByShape.mark72, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 56), (blockIndex 73), ByShape.mark56, ByShape.mark73, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 56), (blockIndex 74), ByShape.mark56, ByShape.mark74, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 56), (blockIndex 75), ByShape.mark56, ByShape.mark75, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 56), (blockIndex 76), ByShape.mark56, ByShape.mark76, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 56), (blockIndex 77), ByShape.mark56, ByShape.mark77, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 56), (blockIndex 78), ByShape.mark56, ByShape.mark78, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 79), ByShape.mark56, ByShape.mark79, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 56), (blockIndex 80), ByShape.mark56, ByShape.mark80, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 81), ByShape.mark56, ByShape.mark81, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 56), (blockIndex 82), ByShape.mark56, ByShape.mark82, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07756,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 83), ByShape.mark56, ByShape.mark83, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 56), (blockIndex 84), ByShape.mark56, ByShape.mark84, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 85), ByShape.mark56, ByShape.mark85, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 56), (blockIndex 86), ByShape.mark56, ByShape.mark86, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 87), ByShape.mark56, ByShape.mark87, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 56), (blockIndex 88), ByShape.mark56, ByShape.mark88, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 89), ByShape.mark56, ByShape.mark89, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 56), (blockIndex 90), ByShape.mark56, ByShape.mark90, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 56), (blockIndex 91), ByShape.mark56, ByShape.mark91, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 56), (blockIndex 92), ByShape.mark56, ByShape.mark92, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 56), (blockIndex 93), ByShape.mark56, ByShape.mark93, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 56), (blockIndex 94), ByShape.mark56, ByShape.mark94, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 56), (blockIndex 95), ByShape.mark56, ByShape.mark95, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 56), (blockIndex 96), ByShape.mark56, ByShape.mark96, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 56), (blockIndex 97), ByShape.mark56, ByShape.mark97, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 56), (blockIndex 98), ByShape.mark56, ByShape.mark98, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 56), (blockIndex 99), ByShape.mark56, ByShape.mark99, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 56), (blockIndex 100), ByShape.mark56, ByShape.mark100, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 56), (blockIndex 101), ByShape.mark56, ByShape.mark101, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove749)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9888
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9920


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 102), ByShape.mark56, ByShape.mark102, ByShape.template69, [
      (EN.Certificate.SharedKeys.v27792,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
      (EN.Certificate.SharedKeys.v35768,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 56), (blockIndex 103), ByShape.mark56, ByShape.mark103, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 56), (blockIndex 104), ByShape.mark56, ByShape.mark104, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 56), (blockIndex 105), ByShape.mark56, ByShape.mark105, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 56), (blockIndex 106), ByShape.mark56, ByShape.mark106, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 56), (blockIndex 107), ByShape.mark56, ByShape.mark107, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 56), (blockIndex 108), ByShape.mark56, ByShape.mark108, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 56), (blockIndex 109), ByShape.mark56, ByShape.mark109, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 56), (blockIndex 110), ByShape.mark56, ByShape.mark110, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 56), (blockIndex 111), ByShape.mark56, ByShape.mark111, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 56), (blockIndex 112), ByShape.mark56, ByShape.mark112, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 56), (blockIndex 113), ByShape.mark56, ByShape.mark113, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 56), (blockIndex 114), ByShape.mark56, ByShape.mark114, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 56), (blockIndex 115), ByShape.mark56, ByShape.mark115, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 56), (blockIndex 116), ByShape.mark56, ByShape.mark116, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 56), (blockIndex 117), ByShape.mark56, ByShape.mark117, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 56), (blockIndex 118), ByShape.mark56, ByShape.mark118, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 56), (blockIndex 119), ByShape.mark56, ByShape.mark119, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 56), (blockIndex 120), ByShape.mark56, ByShape.mark120, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 56), (blockIndex 121), ByShape.mark56, ByShape.mark121, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 56), (blockIndex 122), ByShape.mark56, ByShape.mark122, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 56), (blockIndex 123), ByShape.mark56, ByShape.mark123, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 56), (blockIndex 124), ByShape.mark56, ByShape.mark124, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 56), (blockIndex 125), ByShape.mark56, ByShape.mark125, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 56), (blockIndex 126), ByShape.mark56, ByShape.mark126, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 56), (blockIndex 127), ByShape.mark56, ByShape.mark127, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 56), (blockIndex 128), ByShape.mark56, ByShape.mark128, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 56), (blockIndex 129), ByShape.mark56, ByShape.mark129, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 56), (blockIndex 130), ByShape.mark56, ByShape.mark130, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 56), (blockIndex 131), ByShape.mark56, ByShape.mark131, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 56), (blockIndex 132), ByShape.mark56, ByShape.mark132, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 56), (blockIndex 133), ByShape.mark56, ByShape.mark133, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9920
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives9952


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 134), ByShape.mark56, ByShape.mark134, ByShape.template73, [
      (EN.Certificate.SharedKeys.v29216,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
      (EN.Certificate.SharedKeys.v36012,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 56), (blockIndex 135), ByShape.mark56, ByShape.mark135, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 56), (blockIndex 136), ByShape.mark56, ByShape.mark136, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 56), (blockIndex 137), ByShape.mark56, ByShape.mark137, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 56), (blockIndex 138), ByShape.mark56, ByShape.mark138, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 56), (blockIndex 139), ByShape.mark56, ByShape.mark139, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 56), (blockIndex 140), ByShape.mark56, ByShape.mark140, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 56), (blockIndex 141), ByShape.mark56, ByShape.mark141, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 56), (blockIndex 142), ByShape.mark56, ByShape.mark142, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 56), (blockIndex 143), ByShape.mark56, ByShape.mark143, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 56), (blockIndex 144), ByShape.mark56, ByShape.mark144, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 56), (blockIndex 145), ByShape.mark56, ByShape.mark145, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 56), (blockIndex 146), ByShape.mark56, ByShape.mark146, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 56), (blockIndex 147), ByShape.mark56, ByShape.mark147, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 56), (blockIndex 148), ByShape.mark56, ByShape.mark148, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 56), (blockIndex 149), ByShape.mark56, ByShape.mark149, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 56), (blockIndex 150), ByShape.mark56, ByShape.mark150, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 56), (blockIndex 151), ByShape.mark56, ByShape.mark151, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 56), (blockIndex 152), ByShape.mark56, ByShape.mark152, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 153), ByShape.mark56, ByShape.mark153, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 56), (blockIndex 154), ByShape.mark56, ByShape.mark154, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 56), (blockIndex 155), ByShape.mark56, ByShape.mark155, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 56), (blockIndex 156), ByShape.mark56, ByShape.mark156, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 157), ByShape.mark56, ByShape.mark157, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 56), (blockIndex 158), ByShape.mark56, ByShape.mark158, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 159), ByShape.mark56, ByShape.mark159, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 56), (blockIndex 160), ByShape.mark56, ByShape.mark160, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 161), ByShape.mark56, ByShape.mark161, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 56), (blockIndex 162), ByShape.mark56, ByShape.mark162, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 56), (blockIndex 163), ByShape.mark56, ByShape.mark163, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 56), (blockIndex 164), ByShape.mark56, ByShape.mark164, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 56), (blockIndex 165), ByShape.mark56, ByShape.mark165, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v29832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives9952
end
end
