/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P068

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock345.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0000


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), ByShape.mark0, ByShape.mark0, ByShape.template0, [
      (EN.Certificate.SharedKeys.v02785,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), ByShape.mark0, ByShape.mark1, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 2), ByShape.mark0, ByShape.mark2, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), ByShape.mark0, ByShape.mark3, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), ByShape.mark0, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), ByShape.mark0, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), ByShape.mark0, ByShape.mark6, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), ByShape.mark0, ByShape.mark7, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), ByShape.mark0, ByShape.mark8, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), ByShape.mark0, ByShape.mark9, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), ByShape.mark0, ByShape.mark10, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 11), ByShape.mark0, ByShape.mark11, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), ByShape.mark0, ByShape.mark12, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), ByShape.mark0, ByShape.mark13, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), ByShape.mark0, ByShape.mark14, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), ByShape.mark0, ByShape.mark15, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), ByShape.mark0, ByShape.mark16, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), ByShape.mark0, ByShape.mark17, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 18), ByShape.mark0, ByShape.mark18, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), ByShape.mark0, ByShape.mark19, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), ByShape.mark0, ByShape.mark20, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), ByShape.mark0, ByShape.mark21, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), ByShape.mark0, ByShape.mark22, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 23), ByShape.mark0, ByShape.mark23, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 24), ByShape.mark0, ByShape.mark24, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), ByShape.mark0, ByShape.mark25, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), ByShape.mark0, ByShape.mark26, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), ByShape.mark0, ByShape.mark27, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), ByShape.mark0, ByShape.mark28, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), ByShape.mark0, ByShape.mark29, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 30), ByShape.mark0, ByShape.mark30, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), ByShape.mark0, ByShape.mark31, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩] (by
       checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0032


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 32), ByShape.mark0, ByShape.mark32, ByShape.template3, [
      (EN.Certificate.SharedKeys.v02892,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), ByShape.mark0, ByShape.mark33, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 34), ByShape.mark0, ByShape.mark34, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), ByShape.mark0, ByShape.mark35, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), ByShape.mark0, ByShape.mark36, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), ByShape.mark0, ByShape.mark37, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 38), ByShape.mark0, ByShape.mark38, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), ByShape.mark0, ByShape.mark39, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), ByShape.mark0, ByShape.mark40, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), ByShape.mark0, ByShape.mark41, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), ByShape.mark0, ByShape.mark42, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), ByShape.mark0, ByShape.mark43, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 44), ByShape.mark0, ByShape.mark44, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), ByShape.mark0, ByShape.mark45, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), ByShape.mark0, ByShape.mark46, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), ByShape.mark0, ByShape.mark47, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), ByShape.mark0, ByShape.mark48, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), ByShape.mark0, ByShape.mark49, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), ByShape.mark0, ByShape.mark50, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), ByShape.mark0, ByShape.mark51, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), ByShape.mark0, ByShape.mark52, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), ByShape.mark0, ByShape.mark53, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), ByShape.mark0, ByShape.mark54, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), ByShape.mark0, ByShape.mark55, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), ByShape.mark0, ByShape.mark56, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), ByShape.mark0, ByShape.mark57, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), ByShape.mark0, ByShape.mark58, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), ByShape.mark0, ByShape.mark59, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), ByShape.mark0, ByShape.mark60, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), ByShape.mark0, ByShape.mark61, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), ByShape.mark0, ByShape.mark62, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), ByShape.mark0, ByShape.mark63, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0032
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0064


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 64), ByShape.mark0, ByShape.mark64, ByShape.template8, [
      (EN.Certificate.SharedKeys.v07917,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), ByShape.mark0, ByShape.mark65, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), ByShape.mark0, ByShape.mark66, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), ByShape.mark0, ByShape.mark67, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), ByShape.mark0, ByShape.mark68, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), ByShape.mark0, ByShape.mark69, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), ByShape.mark0, ByShape.mark70, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), ByShape.mark0, ByShape.mark71, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), ByShape.mark0, ByShape.mark72, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), ByShape.mark0, ByShape.mark73, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), ByShape.mark0, ByShape.mark74, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 75), ByShape.mark0, ByShape.mark75, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 76), ByShape.mark0, ByShape.mark76, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), ByShape.mark0, ByShape.mark77, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 78), ByShape.mark0, ByShape.mark78, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), ByShape.mark0, ByShape.mark79, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), ByShape.mark0, ByShape.mark80, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 81), ByShape.mark0, ByShape.mark81, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 82), ByShape.mark0, ByShape.mark82, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 83), ByShape.mark0, ByShape.mark83, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 84), ByShape.mark0, ByShape.mark84, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 85), ByShape.mark0, ByShape.mark85, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 86), ByShape.mark0, ByShape.mark86, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 87), ByShape.mark0, ByShape.mark87, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 88), ByShape.mark0, ByShape.mark88, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 89), ByShape.mark0, ByShape.mark89, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 90), ByShape.mark0, ByShape.mark90, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 91), ByShape.mark0, ByShape.mark91, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 92), ByShape.mark0, ByShape.mark92, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 93), ByShape.mark0, ByShape.mark93, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 94), ByShape.mark0, ByShape.mark94, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 95), ByShape.mark0, ByShape.mark95, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0064
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0096


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 96), ByShape.mark0, ByShape.mark96, ByShape.template12, [
      (EN.Certificate.SharedKeys.v08817,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 97), ByShape.mark0, ByShape.mark97, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 98), ByShape.mark0, ByShape.mark98, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 99), ByShape.mark0, ByShape.mark99, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 100), ByShape.mark0, ByShape.mark100, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 101), ByShape.mark0, ByShape.mark101, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 102), ByShape.mark0, ByShape.mark102, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 103), ByShape.mark0, ByShape.mark103, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 104), ByShape.mark0, ByShape.mark104, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 105), ByShape.mark0, ByShape.mark105, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 106), ByShape.mark0, ByShape.mark106, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 107), ByShape.mark0, ByShape.mark107, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 108), ByShape.mark0, ByShape.mark108, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 109), ByShape.mark0, ByShape.mark109, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 110), ByShape.mark0, ByShape.mark110, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 111), ByShape.mark0, ByShape.mark111, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 112), ByShape.mark0, ByShape.mark112, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 113), ByShape.mark0, ByShape.mark113, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 114), ByShape.mark0, ByShape.mark114, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 115), ByShape.mark0, ByShape.mark115, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), ByShape.mark0, ByShape.mark116, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), ByShape.mark0, ByShape.mark117, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 118), ByShape.mark0, ByShape.mark118, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 119), ByShape.mark0, ByShape.mark119, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 120), ByShape.mark0, ByShape.mark120, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 121), ByShape.mark0, ByShape.mark121, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 122), ByShape.mark0, ByShape.mark122, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 123), ByShape.mark0, ByShape.mark123, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), ByShape.mark0, ByShape.mark124, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), ByShape.mark0, ByShape.mark125, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 126), ByShape.mark0, ByShape.mark126, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), ByShape.mark0, ByShape.mark127, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0096
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0128


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 128), ByShape.mark0, ByShape.mark128, ByShape.template15, [
      (EN.Certificate.SharedKeys.v11288,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 129), ByShape.mark0, ByShape.mark129, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 130), ByShape.mark0, ByShape.mark130, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), ByShape.mark0, ByShape.mark131, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 132), ByShape.mark0, ByShape.mark132, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 133), ByShape.mark0, ByShape.mark133, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 134), ByShape.mark0, ByShape.mark134, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 135), ByShape.mark0, ByShape.mark135, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 136), ByShape.mark0, ByShape.mark136, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 137), ByShape.mark0, ByShape.mark137, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 138), ByShape.mark0, ByShape.mark138, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 139), ByShape.mark0, ByShape.mark139, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 140), ByShape.mark0, ByShape.mark140, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 141), ByShape.mark0, ByShape.mark141, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 142), ByShape.mark0, ByShape.mark142, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 143), ByShape.mark0, ByShape.mark143, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 144), ByShape.mark0, ByShape.mark144, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 145), ByShape.mark0, ByShape.mark145, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 146), ByShape.mark0, ByShape.mark146, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 147), ByShape.mark0, ByShape.mark147, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 148), ByShape.mark0, ByShape.mark148, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 149), ByShape.mark0, ByShape.mark149, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 150), ByShape.mark0, ByShape.mark150, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 151), ByShape.mark0, ByShape.mark151, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 152), ByShape.mark0, ByShape.mark152, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 153), ByShape.mark0, ByShape.mark153, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 154), ByShape.mark0, ByShape.mark154, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 155), ByShape.mark0, ByShape.mark155, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 156), ByShape.mark0, ByShape.mark156, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 157), ByShape.mark0, ByShape.mark157, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 158), ByShape.mark0, ByShape.mark158, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 159), ByShape.mark0, ByShape.mark159, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0128
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0160


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 160), ByShape.mark0, ByShape.mark160, ByShape.template18, [
      (EN.Certificate.SharedKeys.v13656,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 161), ByShape.mark0, ByShape.mark161, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 162), ByShape.mark0, ByShape.mark162, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 163), ByShape.mark0, ByShape.mark163, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 164), ByShape.mark0, ByShape.mark164, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 165), ByShape.mark0, ByShape.mark165, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 166), ByShape.mark0, ByShape.mark166, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 167), ByShape.mark0, ByShape.mark167, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 168), ByShape.mark0, ByShape.mark168, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 169), ByShape.mark0, ByShape.mark169, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 170), ByShape.mark0, ByShape.mark170, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 171), ByShape.mark0, ByShape.mark171, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 172), ByShape.mark0, ByShape.mark172, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 173), ByShape.mark0, ByShape.mark173, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 174), ByShape.mark0, ByShape.mark174, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 175), ByShape.mark0, ByShape.mark175, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 176), ByShape.mark0, ByShape.mark176, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 177), ByShape.mark0, ByShape.mark177, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 178), ByShape.mark0, ByShape.mark178, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 179), ByShape.mark0, ByShape.mark179, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 180), ByShape.mark0, ByShape.mark180, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 181), ByShape.mark0, ByShape.mark181, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 182), ByShape.mark0, ByShape.mark182, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 183), ByShape.mark0, ByShape.mark183, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 184), ByShape.mark0, ByShape.mark184, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 185), ByShape.mark0, ByShape.mark185, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 186), ByShape.mark0, ByShape.mark186, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 187), ByShape.mark0, ByShape.mark187, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 188), ByShape.mark0, ByShape.mark188, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 189), ByShape.mark0, ByShape.mark189, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 190), ByShape.mark0, ByShape.mark190, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 191), ByShape.mark0, ByShape.mark191, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0160
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0192


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 192), ByShape.mark0, ByShape.mark192, ByShape.template22, [
      (EN.Certificate.SharedKeys.v10124,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 193), ByShape.mark0, ByShape.mark193, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 194), ByShape.mark0, ByShape.mark194, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 195), ByShape.mark0, ByShape.mark195, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 196), ByShape.mark0, ByShape.mark196, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 197), ByShape.mark0, ByShape.mark197, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 198), ByShape.mark0, ByShape.mark198, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 199), ByShape.mark0, ByShape.mark199, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 200), ByShape.mark0, ByShape.mark200, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 201), ByShape.mark0, ByShape.mark201, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 202), ByShape.mark0, ByShape.mark202, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 203), ByShape.mark0, ByShape.mark203, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 204), ByShape.mark0, ByShape.mark204, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 205), ByShape.mark0, ByShape.mark205, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 206), ByShape.mark0, ByShape.mark206, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 207), ByShape.mark0, ByShape.mark207, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 208), ByShape.mark0, ByShape.mark208, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 209), ByShape.mark0, ByShape.mark209, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 210), ByShape.mark0, ByShape.mark210, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 211), ByShape.mark0, ByShape.mark211, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 212), ByShape.mark0, ByShape.mark212, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 213), ByShape.mark0, ByShape.mark213, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 214), ByShape.mark0, ByShape.mark214, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 215), ByShape.mark0, ByShape.mark215, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 216), ByShape.mark0, ByShape.mark216, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 217), ByShape.mark0, ByShape.mark217, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 218), ByShape.mark0, ByShape.mark218, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 219), ByShape.mark0, ByShape.mark219, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 220), ByShape.mark0, ByShape.mark220, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 221), ByShape.mark0, ByShape.mark221, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 222), ByShape.mark0, ByShape.mark222, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 223), ByShape.mark0, ByShape.mark223, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0192
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0224


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 224), ByShape.mark0, ByShape.mark224, ByShape.template26, [
      (EN.Certificate.SharedKeys.v11340,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 225), ByShape.mark0, ByShape.mark225, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 226), ByShape.mark0, ByShape.mark226, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 227), ByShape.mark0, ByShape.mark227, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 228), ByShape.mark0, ByShape.mark228, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 229), ByShape.mark0, ByShape.mark229, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 230), ByShape.mark0, ByShape.mark230, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 231), ByShape.mark0, ByShape.mark231, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 232), ByShape.mark0, ByShape.mark232, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 233), ByShape.mark0, ByShape.mark233, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 234), ByShape.mark0, ByShape.mark234, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 235), ByShape.mark0, ByShape.mark235, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 236), ByShape.mark0, ByShape.mark236, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 237), ByShape.mark0, ByShape.mark237, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 238), ByShape.mark0, ByShape.mark238, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 239), ByShape.mark0, ByShape.mark239, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 240), ByShape.mark0, ByShape.mark240, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 241), ByShape.mark0, ByShape.mark241, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 242), ByShape.mark0, ByShape.mark242, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 243), ByShape.mark0, ByShape.mark243, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 244), ByShape.mark0, ByShape.mark244, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 245), ByShape.mark0, ByShape.mark245, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 246), ByShape.mark0, ByShape.mark246, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 247), ByShape.mark0, ByShape.mark247, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 248), ByShape.mark0, ByShape.mark248, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 249), ByShape.mark0, ByShape.mark249, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 250), ByShape.mark0, ByShape.mark250, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 251), ByShape.mark0, ByShape.mark251, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 252), ByShape.mark0, ByShape.mark252, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 253), ByShape.mark0, ByShape.mark253, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 254), ByShape.mark0, ByShape.mark254, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 255), ByShape.mark0, ByShape.mark255, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0224
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0256


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 256), ByShape.mark0, ByShape.mark256, ByShape.template29, [
      (EN.Certificate.SharedKeys.v13606,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 257), ByShape.mark0, ByShape.mark257, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 258), ByShape.mark0, ByShape.mark258, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 259), ByShape.mark0, ByShape.mark259, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 260), ByShape.mark0, ByShape.mark260, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 261), ByShape.mark0, ByShape.mark261, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 262), ByShape.mark0, ByShape.mark262, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 263), ByShape.mark0, ByShape.mark263, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 264), ByShape.mark0, ByShape.mark264, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 265), ByShape.mark0, ByShape.mark265, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 266), ByShape.mark0, ByShape.mark266, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 267), ByShape.mark0, ByShape.mark267, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 0), (blockIndex 268), ByShape.mark0, ByShape.mark268, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 269), ByShape.mark0, ByShape.mark269, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 270), ByShape.mark0, ByShape.mark270, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 271), ByShape.mark0, ByShape.mark271, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 272), ByShape.mark0, ByShape.mark272, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 273), ByShape.mark0, ByShape.mark273, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 274), ByShape.mark0, ByShape.mark274, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 275), ByShape.mark0, ByShape.mark275, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 276), ByShape.mark0, ByShape.mark276, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 277), ByShape.mark0, ByShape.mark277, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 278), ByShape.mark0, ByShape.mark278, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 279), ByShape.mark0, ByShape.mark279, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 280), ByShape.mark0, ByShape.mark280, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 281), ByShape.mark0, ByShape.mark281, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 282), ByShape.mark0, ByShape.mark282, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 283), ByShape.mark0, ByShape.mark283, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 284), ByShape.mark0, ByShape.mark284, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 285), ByShape.mark0, ByShape.mark285, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 286), ByShape.mark0, ByShape.mark286, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 287), ByShape.mark0, ByShape.mark287, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0256
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0288


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 288), ByShape.mark0, ByShape.mark288, ByShape.template32, [
      (EN.Certificate.SharedKeys.v14887,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 289), ByShape.mark0, ByShape.mark289, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 290), ByShape.mark0, ByShape.mark290, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 291), ByShape.mark0, ByShape.mark291, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 292), ByShape.mark0, ByShape.mark292, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 293), ByShape.mark0, ByShape.mark293, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 294), ByShape.mark0, ByShape.mark294, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 295), ByShape.mark0, ByShape.mark295, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 296), ByShape.mark0, ByShape.mark296, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 297), ByShape.mark0, ByShape.mark297, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 298), ByShape.mark0, ByShape.mark298, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 299), ByShape.mark0, ByShape.mark299, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 300), ByShape.mark0, ByShape.mark300, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 301), ByShape.mark0, ByShape.mark301, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 302), ByShape.mark0, ByShape.mark302, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 303), ByShape.mark0, ByShape.mark303, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 304), ByShape.mark0, ByShape.mark304, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 305), ByShape.mark0, ByShape.mark305, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 306), ByShape.mark0, ByShape.mark306, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 307), ByShape.mark0, ByShape.mark307, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 308), ByShape.mark0, ByShape.mark308, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 309), ByShape.mark0, ByShape.mark309, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 310), ByShape.mark0, ByShape.mark310, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 311), ByShape.mark0, ByShape.mark311, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 312), ByShape.mark0, ByShape.mark312, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 313), ByShape.mark0, ByShape.mark313, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 314), ByShape.mark0, ByShape.mark314, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 315), ByShape.mark0, ByShape.mark315, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 316), ByShape.mark0, ByShape.mark316, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 317), ByShape.mark0, ByShape.mark317, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 318), ByShape.mark0, ByShape.mark318, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 319), ByShape.mark0, ByShape.mark319, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0288
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0320


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 320), ByShape.mark0, ByShape.mark320, ByShape.template35, [
      (EN.Certificate.SharedKeys.v15176,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 321), ByShape.mark0, ByShape.mark321, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 322), ByShape.mark0, ByShape.mark322, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 323), ByShape.mark0, ByShape.mark323, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 324), ByShape.mark0, ByShape.mark324, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 325), ByShape.mark0, ByShape.mark325, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 326), ByShape.mark0, ByShape.mark326, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 327), ByShape.mark0, ByShape.mark327, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 328), ByShape.mark0, ByShape.mark328, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 329), ByShape.mark0, ByShape.mark329, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 330), ByShape.mark0, ByShape.mark330, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 331), ByShape.mark0, ByShape.mark331, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 332), ByShape.mark0, ByShape.mark332, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 333), ByShape.mark0, ByShape.mark333, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 334), ByShape.mark0, ByShape.mark334, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 335), ByShape.mark0, ByShape.mark335, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 336), ByShape.mark0, ByShape.mark336, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 337), ByShape.mark0, ByShape.mark337, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 338), ByShape.mark0, ByShape.mark338, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 2), ByShape.mark2, ByShape.mark2, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 3), ByShape.mark2, ByShape.mark3, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 4), ByShape.mark2, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 5), ByShape.mark2, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 6), ByShape.mark2, ByShape.mark6, ByShape.template0, [
       (EN.Certificate.SharedKeys.v03000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 7), ByShape.mark2, ByShape.mark7, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 8), ByShape.mark2, ByShape.mark8, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 9), ByShape.mark2, ByShape.mark9, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 10), ByShape.mark2, ByShape.mark10, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 11), ByShape.mark2, ByShape.mark11, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 12), ByShape.mark2, ByShape.mark12, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 13), ByShape.mark2, ByShape.mark13, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 14), ByShape.mark2, ByShape.mark14, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0320
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0352


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 15), ByShape.mark2, ByShape.mark15, ByShape.template2, [
      (EN.Certificate.SharedKeys.v05752,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 16), ByShape.mark2, ByShape.mark16, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 17), ByShape.mark2, ByShape.mark17, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 18), ByShape.mark2, ByShape.mark18, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 19), ByShape.mark2, ByShape.mark19, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 20), ByShape.mark2, ByShape.mark20, ByShape.template1, [
       (EN.Certificate.SharedKeys.v03015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 21), ByShape.mark2, ByShape.mark21, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 22), ByShape.mark2, ByShape.mark22, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 23), ByShape.mark2, ByShape.mark23, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 24), ByShape.mark2, ByShape.mark24, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 25), ByShape.mark2, ByShape.mark25, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 26), ByShape.mark2, ByShape.mark26, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 27), ByShape.mark2, ByShape.mark27, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 28), ByShape.mark2, ByShape.mark28, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 29), ByShape.mark2, ByShape.mark29, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 30), ByShape.mark2, ByShape.mark30, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 31), ByShape.mark2, ByShape.mark31, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 32), ByShape.mark2, ByShape.mark32, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 33), ByShape.mark2, ByShape.mark33, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 34), ByShape.mark2, ByShape.mark34, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 35), ByShape.mark2, ByShape.mark35, ByShape.template3, [
       (EN.Certificate.SharedKeys.v03010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 36), ByShape.mark2, ByShape.mark36, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 37), ByShape.mark2, ByShape.mark37, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 2), (blockIndex 38), ByShape.mark2, ByShape.mark38, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 2), (blockIndex 39), ByShape.mark2, ByShape.mark39, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 2), (blockIndex 40), ByShape.mark2, ByShape.mark40, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 2), (blockIndex 41), ByShape.mark2, ByShape.mark41, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 42), ByShape.mark2, ByShape.mark42, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 2), (blockIndex 43), ByShape.mark2, ByShape.mark43, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 2), (blockIndex 44), ByShape.mark2, ByShape.mark44, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 45), ByShape.mark2, ByShape.mark45, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 2), (blockIndex 46), ByShape.mark2, ByShape.mark46, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0352
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0384


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 47), ByShape.mark2, ByShape.mark47, ByShape.template7, [
      (EN.Certificate.SharedKeys.v06599,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 48), ByShape.mark2, ByShape.mark48, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 49), ByShape.mark2, ByShape.mark49, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 50), ByShape.mark2, ByShape.mark50, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 51), ByShape.mark2, ByShape.mark51, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 52), ByShape.mark2, ByShape.mark52, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 53), ByShape.mark2, ByShape.mark53, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 54), ByShape.mark2, ByShape.mark54, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 55), ByShape.mark2, ByShape.mark55, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 56), ByShape.mark2, ByShape.mark56, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 57), ByShape.mark2, ByShape.mark57, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 58), ByShape.mark2, ByShape.mark58, ByShape.template6, [
       (EN.Certificate.SharedKeys.v03006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 59), ByShape.mark2, ByShape.mark59, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 60), ByShape.mark2, ByShape.mark60, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 61), ByShape.mark2, ByShape.mark61, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 62), ByShape.mark2, ByShape.mark62, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 63), ByShape.mark2, ByShape.mark63, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 64), ByShape.mark2, ByShape.mark64, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 65), ByShape.mark2, ByShape.mark65, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 66), ByShape.mark2, ByShape.mark66, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 67), ByShape.mark2, ByShape.mark67, ByShape.template8, [
       (EN.Certificate.SharedKeys.v08015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 68), ByShape.mark2, ByShape.mark68, ByShape.template8, [
       (EN.Certificate.SharedKeys.v08001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 69), ByShape.mark2, ByShape.mark69, ByShape.template8, [
       (EN.Certificate.SharedKeys.v08008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 70), ByShape.mark2, ByShape.mark70, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 71), ByShape.mark2, ByShape.mark71, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 2), (blockIndex 72), ByShape.mark2, ByShape.mark72, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 73), ByShape.mark2, ByShape.mark73, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 74), ByShape.mark2, ByShape.mark74, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 75), ByShape.mark2, ByShape.mark75, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 76), ByShape.mark2, ByShape.mark76, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 77), ByShape.mark2, ByShape.mark77, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 78), ByShape.mark2, ByShape.mark78, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0384
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0416


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 79), ByShape.mark2, ByShape.mark79, ByShape.template10, [
      (EN.Certificate.SharedKeys.v10745,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 80), ByShape.mark2, ByShape.mark80, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 2), (blockIndex 81), ByShape.mark2, ByShape.mark81, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 82), ByShape.mark2, ByShape.mark82, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 83), ByShape.mark2, ByShape.mark83, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 84), ByShape.mark2, ByShape.mark84, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 85), ByShape.mark2, ByShape.mark85, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 86), ByShape.mark2, ByShape.mark86, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 87), ByShape.mark2, ByShape.mark87, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 88), ByShape.mark2, ByShape.mark88, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 89), ByShape.mark2, ByShape.mark89, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 90), ByShape.mark2, ByShape.mark90, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 91), ByShape.mark2, ByShape.mark91, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 92), ByShape.mark2, ByShape.mark92, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 93), ByShape.mark2, ByShape.mark93, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 94), ByShape.mark2, ByShape.mark94, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 95), ByShape.mark2, ByShape.mark95, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 96), ByShape.mark2, ByShape.mark96, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 97), ByShape.mark2, ByShape.mark97, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 98), ByShape.mark2, ByShape.mark98, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 99), ByShape.mark2, ByShape.mark99, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 100), ByShape.mark2, ByShape.mark100, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 101), ByShape.mark2, ByShape.mark101, ByShape.template11, [
       (EN.Certificate.SharedKeys.v03003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 102), ByShape.mark2, ByShape.mark102, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 103), ByShape.mark2, ByShape.mark103, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 104), ByShape.mark2, ByShape.mark104, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 2), (blockIndex 105), ByShape.mark2, ByShape.mark105, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 106), ByShape.mark2, ByShape.mark106, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 107), ByShape.mark2, ByShape.mark107, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 108), ByShape.mark2, ByShape.mark108, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 109), ByShape.mark2, ByShape.mark109, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 110), ByShape.mark2, ByShape.mark110, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0416
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0448


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 111), ByShape.mark2, ByShape.mark111, ByShape.template13, [
      (EN.Certificate.SharedKeys.v10084,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 112), ByShape.mark2, ByShape.mark112, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 113), ByShape.mark2, ByShape.mark113, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 114), ByShape.mark2, ByShape.mark114, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 115), ByShape.mark2, ByShape.mark115, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 116), ByShape.mark2, ByShape.mark116, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 117), ByShape.mark2, ByShape.mark117, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 118), ByShape.mark2, ByShape.mark118, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 119), ByShape.mark2, ByShape.mark119, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 120), ByShape.mark2, ByShape.mark120, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 121), ByShape.mark2, ByShape.mark121, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 122), ByShape.mark2, ByShape.mark122, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 123), ByShape.mark2, ByShape.mark123, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 124), ByShape.mark2, ByShape.mark124, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 125), ByShape.mark2, ByShape.mark125, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 126), ByShape.mark2, ByShape.mark126, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 127), ByShape.mark2, ByShape.mark127, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 128), ByShape.mark2, ByShape.mark128, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 129), ByShape.mark2, ByShape.mark129, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 130), ByShape.mark2, ByShape.mark130, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 131), ByShape.mark2, ByShape.mark131, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 132), ByShape.mark2, ByShape.mark132, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 133), ByShape.mark2, ByShape.mark133, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 134), ByShape.mark2, ByShape.mark134, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 135), ByShape.mark2, ByShape.mark135, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 136), ByShape.mark2, ByShape.mark136, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 137), ByShape.mark2, ByShape.mark137, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 138), ByShape.mark2, ByShape.mark138, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 2), (blockIndex 139), ByShape.mark2, ByShape.mark139, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 140), ByShape.mark2, ByShape.mark140, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 141), ByShape.mark2, ByShape.mark141, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 142), ByShape.mark2, ByShape.mark142, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0448
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0480


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 143), ByShape.mark2, ByShape.mark143, ByShape.template17, [
      (EN.Certificate.SharedKeys.v13233,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 144), ByShape.mark2, ByShape.mark144, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 145), ByShape.mark2, ByShape.mark145, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 146), ByShape.mark2, ByShape.mark146, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 147), ByShape.mark2, ByShape.mark147, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 148), ByShape.mark2, ByShape.mark148, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 149), ByShape.mark2, ByShape.mark149, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 150), ByShape.mark2, ByShape.mark150, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 151), ByShape.mark2, ByShape.mark151, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 152), ByShape.mark2, ByShape.mark152, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 153), ByShape.mark2, ByShape.mark153, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 154), ByShape.mark2, ByShape.mark154, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 155), ByShape.mark2, ByShape.mark155, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 2), (blockIndex 156), ByShape.mark2, ByShape.mark156, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 157), ByShape.mark2, ByShape.mark157, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 158), ByShape.mark2, ByShape.mark158, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 159), ByShape.mark2, ByShape.mark159, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 160), ByShape.mark2, ByShape.mark160, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 161), ByShape.mark2, ByShape.mark161, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 162), ByShape.mark2, ByShape.mark162, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 163), ByShape.mark2, ByShape.mark163, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 164), ByShape.mark2, ByShape.mark164, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 165), ByShape.mark2, ByShape.mark165, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 2), (blockIndex 166), ByShape.mark2, ByShape.mark166, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 167), ByShape.mark2, ByShape.mark167, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 168), ByShape.mark2, ByShape.mark168, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 2), (blockIndex 169), ByShape.mark2, ByShape.mark169, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 170), ByShape.mark2, ByShape.mark170, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 171), ByShape.mark2, ByShape.mark171, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 2), (blockIndex 172), ByShape.mark2, ByShape.mark172, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 173), ByShape.mark2, ByShape.mark173, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 174), ByShape.mark2, ByShape.mark174, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0480
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0512


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 175), ByShape.mark2, ByShape.mark175, ByShape.template21, [
      (EN.Certificate.SharedKeys.v08817,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 176), ByShape.mark2, ByShape.mark176, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 177), ByShape.mark2, ByShape.mark177, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 178), ByShape.mark2, ByShape.mark178, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 179), ByShape.mark2, ByShape.mark179, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 180), ByShape.mark2, ByShape.mark180, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 181), ByShape.mark2, ByShape.mark181, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 182), ByShape.mark2, ByShape.mark182, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 183), ByShape.mark2, ByShape.mark183, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 184), ByShape.mark2, ByShape.mark184, ByShape.template20, [
       (EN.Certificate.SharedKeys.v03001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 185), ByShape.mark2, ByShape.mark185, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 186), ByShape.mark2, ByShape.mark186, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 187), ByShape.mark2, ByShape.mark187, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 188), ByShape.mark2, ByShape.mark188, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 189), ByShape.mark2, ByShape.mark189, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 190), ByShape.mark2, ByShape.mark190, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 191), ByShape.mark2, ByShape.mark191, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 192), ByShape.mark2, ByShape.mark192, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 193), ByShape.mark2, ByShape.mark193, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 194), ByShape.mark2, ByShape.mark194, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 195), ByShape.mark2, ByShape.mark195, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 196), ByShape.mark2, ByShape.mark196, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 2), (blockIndex 197), ByShape.mark2, ByShape.mark197, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 2), (blockIndex 198), ByShape.mark2, ByShape.mark198, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 2), (blockIndex 199), ByShape.mark2, ByShape.mark199, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 2), (blockIndex 200), ByShape.mark2, ByShape.mark200, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 2), (blockIndex 201), ByShape.mark2, ByShape.mark201, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 2), (blockIndex 202), ByShape.mark2, ByShape.mark202, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 2), (blockIndex 203), ByShape.mark2, ByShape.mark203, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 2), (blockIndex 204), ByShape.mark2, ByShape.mark204, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 2), (blockIndex 205), ByShape.mark2, ByShape.mark205, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 206), ByShape.mark2, ByShape.mark206, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0512
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0544


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 207), ByShape.mark2, ByShape.mark207, ByShape.template24, [
      (EN.Certificate.SharedKeys.v13288,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 208), ByShape.mark2, ByShape.mark208, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 209), ByShape.mark2, ByShape.mark209, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 210), ByShape.mark2, ByShape.mark210, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 211), ByShape.mark2, ByShape.mark211, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 212), ByShape.mark2, ByShape.mark212, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 213), ByShape.mark2, ByShape.mark213, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 214), ByShape.mark2, ByShape.mark214, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 215), ByShape.mark2, ByShape.mark215, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 216), ByShape.mark2, ByShape.mark216, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 217), ByShape.mark2, ByShape.mark217, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 218), ByShape.mark2, ByShape.mark218, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 219), ByShape.mark2, ByShape.mark219, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 220), ByShape.mark2, ByShape.mark220, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 221), ByShape.mark2, ByShape.mark221, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 222), ByShape.mark2, ByShape.mark222, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 223), ByShape.mark2, ByShape.mark223, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 224), ByShape.mark2, ByShape.mark224, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 225), ByShape.mark2, ByShape.mark225, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 226), ByShape.mark2, ByShape.mark226, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 227), ByShape.mark2, ByShape.mark227, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 228), ByShape.mark2, ByShape.mark228, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 2), (blockIndex 229), ByShape.mark2, ByShape.mark229, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 230), ByShape.mark2, ByShape.mark230, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 231), ByShape.mark2, ByShape.mark231, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 232), ByShape.mark2, ByShape.mark232, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 2), (blockIndex 233), ByShape.mark2, ByShape.mark233, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 2), (blockIndex 234), ByShape.mark2, ByShape.mark234, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 235), ByShape.mark2, ByShape.mark235, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 236), ByShape.mark2, ByShape.mark236, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 237), ByShape.mark2, ByShape.mark237, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 238), ByShape.mark2, ByShape.mark238, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0544
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0576


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 239), ByShape.mark2, ByShape.mark239, ByShape.template27, [
      (EN.Certificate.SharedKeys.v13788,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 240), ByShape.mark2, ByShape.mark240, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 241), ByShape.mark2, ByShape.mark241, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 242), ByShape.mark2, ByShape.mark242, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 2), (blockIndex 243), ByShape.mark2, ByShape.mark243, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 244), ByShape.mark2, ByShape.mark244, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 245), ByShape.mark2, ByShape.mark245, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 246), ByShape.mark2, ByShape.mark246, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 247), ByShape.mark2, ByShape.mark247, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 248), ByShape.mark2, ByShape.mark248, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 249), ByShape.mark2, ByShape.mark249, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 250), ByShape.mark2, ByShape.mark250, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 251), ByShape.mark2, ByShape.mark251, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 252), ByShape.mark2, ByShape.mark252, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 253), ByShape.mark2, ByShape.mark253, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 254), ByShape.mark2, ByShape.mark254, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 255), ByShape.mark2, ByShape.mark255, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 256), ByShape.mark2, ByShape.mark256, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 257), ByShape.mark2, ByShape.mark257, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 258), ByShape.mark2, ByShape.mark258, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 259), ByShape.mark2, ByShape.mark259, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 260), ByShape.mark2, ByShape.mark260, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 261), ByShape.mark2, ByShape.mark261, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 262), ByShape.mark2, ByShape.mark262, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 263), ByShape.mark2, ByShape.mark263, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 264), ByShape.mark2, ByShape.mark264, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 2), (blockIndex 265), ByShape.mark2, ByShape.mark265, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 2), (blockIndex 266), ByShape.mark2, ByShape.mark266, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 2), (blockIndex 267), ByShape.mark2, ByShape.mark267, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 2), (blockIndex 268), ByShape.mark2, ByShape.mark268, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 2), (blockIndex 269), ByShape.mark2, ByShape.mark269, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 2), (blockIndex 270), ByShape.mark2, ByShape.mark270, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0576
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0608


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 271), ByShape.mark2, ByShape.mark271, ByShape.template30, [
      (EN.Certificate.SharedKeys.v14615,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 2), (blockIndex 272), ByShape.mark2, ByShape.mark272, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 2), (blockIndex 273), ByShape.mark2, ByShape.mark273, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 2), (blockIndex 274), ByShape.mark2, ByShape.mark274, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 275), ByShape.mark2, ByShape.mark275, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 276), ByShape.mark2, ByShape.mark276, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 277), ByShape.mark2, ByShape.mark277, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 278), ByShape.mark2, ByShape.mark278, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 279), ByShape.mark2, ByShape.mark279, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 280), ByShape.mark2, ByShape.mark280, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 281), ByShape.mark2, ByShape.mark281, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 282), ByShape.mark2, ByShape.mark282, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 283), ByShape.mark2, ByShape.mark283, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 284), ByShape.mark2, ByShape.mark284, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 285), ByShape.mark2, ByShape.mark285, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 286), ByShape.mark2, ByShape.mark286, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 287), ByShape.mark2, ByShape.mark287, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 288), ByShape.mark2, ByShape.mark288, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 2), (blockIndex 289), ByShape.mark2, ByShape.mark289, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 290), ByShape.mark2, ByShape.mark290, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 291), ByShape.mark2, ByShape.mark291, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 292), ByShape.mark2, ByShape.mark292, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 293), ByShape.mark2, ByShape.mark293, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 294), ByShape.mark2, ByShape.mark294, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 295), ByShape.mark2, ByShape.mark295, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 296), ByShape.mark2, ByShape.mark296, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 297), ByShape.mark2, ByShape.mark297, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 298), ByShape.mark2, ByShape.mark298, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 299), ByShape.mark2, ByShape.mark299, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 300), ByShape.mark2, ByShape.mark300, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 301), ByShape.mark2, ByShape.mark301, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 2), (blockIndex 302), ByShape.mark2, ByShape.mark302, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0608
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0640


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 303), ByShape.mark2, ByShape.mark303, ByShape.template33, [
      (EN.Certificate.SharedKeys.v14844,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 304), ByShape.mark2, ByShape.mark304, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 305), ByShape.mark2, ByShape.mark305, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 2), (blockIndex 306), ByShape.mark2, ByShape.mark306, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 307), ByShape.mark2, ByShape.mark307, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 308), ByShape.mark2, ByShape.mark308, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 309), ByShape.mark2, ByShape.mark309, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 2), (blockIndex 310), ByShape.mark2, ByShape.mark310, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 311), ByShape.mark2, ByShape.mark311, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 312), ByShape.mark2, ByShape.mark312, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 313), ByShape.mark2, ByShape.mark313, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 314), ByShape.mark2, ByShape.mark314, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 2), (blockIndex 315), ByShape.mark2, ByShape.mark315, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 2), (blockIndex 316), ByShape.mark2, ByShape.mark316, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 317), ByShape.mark2, ByShape.mark317, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 2), (blockIndex 318), ByShape.mark2, ByShape.mark318, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 319), ByShape.mark2, ByShape.mark319, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 320), ByShape.mark2, ByShape.mark320, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 321), ByShape.mark2, ByShape.mark321, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 322), ByShape.mark2, ByShape.mark322, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 323), ByShape.mark2, ByShape.mark323, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 324), ByShape.mark2, ByShape.mark324, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 2), (blockIndex 325), ByShape.mark2, ByShape.mark325, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 326), ByShape.mark2, ByShape.mark326, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 327), ByShape.mark2, ByShape.mark327, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 328), ByShape.mark2, ByShape.mark328, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 329), ByShape.mark2, ByShape.mark329, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 330), ByShape.mark2, ByShape.mark330, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 331), ByShape.mark2, ByShape.mark331, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 332), ByShape.mark2, ByShape.mark332, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 333), ByShape.mark2, ByShape.mark333, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 334), ByShape.mark2, ByShape.mark334, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0640
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0672


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 335), ByShape.mark2, ByShape.mark335, ByShape.template36, [
      (EN.Certificate.SharedKeys.v15395,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 336), ByShape.mark2, ByShape.mark336, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 2), (blockIndex 337), ByShape.mark2, ByShape.mark337, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 338), ByShape.mark2, ByShape.mark338, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 4), ByShape.mark4, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v03021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 5), ByShape.mark4, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v03034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 7), ByShape.mark4, ByShape.mark7, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 8), ByShape.mark4, ByShape.mark8, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 11), ByShape.mark4, ByShape.mark11, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 12), ByShape.mark4, ByShape.mark12, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 15), ByShape.mark4, ByShape.mark15, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 16), ByShape.mark4, ByShape.mark16, ByShape.template1, [
       (EN.Certificate.SharedKeys.v03030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 17), ByShape.mark4, ByShape.mark17, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 18), ByShape.mark4, ByShape.mark18, ByShape.template1, [
       (EN.Certificate.SharedKeys.v03049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 19), ByShape.mark4, ByShape.mark19, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 22), ByShape.mark4, ByShape.mark22, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 23), ByShape.mark4, ByShape.mark23, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 24), ByShape.mark4, ByShape.mark24, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 25), ByShape.mark4, ByShape.mark25, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 26), ByShape.mark4, ByShape.mark26, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 27), ByShape.mark4, ByShape.mark27, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 28), ByShape.mark4, ByShape.mark28, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 29), ByShape.mark4, ByShape.mark29, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 30), ByShape.mark4, ByShape.mark30, ByShape.template3, [
       (EN.Certificate.SharedKeys.v03025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 31), ByShape.mark4, ByShape.mark31, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 32), ByShape.mark4, ByShape.mark32, ByShape.template3, [
       (EN.Certificate.SharedKeys.v03044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 33), ByShape.mark4, ByShape.mark33, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 34), ByShape.mark4, ByShape.mark34, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 35), ByShape.mark4, ByShape.mark35, ByShape.template3, [
       (EN.Certificate.SharedKeys.v03040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 36), ByShape.mark4, ByShape.mark36, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 37), ByShape.mark4, ByShape.mark37, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 4), (blockIndex 38), ByShape.mark4, ByShape.mark38, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0672
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0704


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 39), ByShape.mark4, ByShape.mark39, ByShape.template5, [
      (EN.Certificate.SharedKeys.v07962,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 4), (blockIndex 40), ByShape.mark4, ByShape.mark40, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 4), (blockIndex 41), ByShape.mark4, ByShape.mark41, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 42), ByShape.mark4, ByShape.mark42, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 4), (blockIndex 43), ByShape.mark4, ByShape.mark43, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 4), (blockIndex 44), ByShape.mark4, ByShape.mark44, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 45), ByShape.mark4, ByShape.mark45, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 4), (blockIndex 70), ByShape.mark4, ByShape.mark70, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 4), (blockIndex 72), ByShape.mark4, ByShape.mark72, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 74), ByShape.mark4, ByShape.mark74, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 4), (blockIndex 75), ByShape.mark4, ByShape.mark75, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 76), ByShape.mark4, ByShape.mark76, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 79), ByShape.mark4, ByShape.mark79, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 81), ByShape.mark4, ByShape.mark81, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 83), ByShape.mark4, ByShape.mark83, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 84), ByShape.mark4, ByShape.mark84, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 85), ByShape.mark4, ByShape.mark85, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 86), ByShape.mark4, ByShape.mark86, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 89), ByShape.mark4, ByShape.mark89, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 90), ByShape.mark4, ByShape.mark90, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 91), ByShape.mark4, ByShape.mark91, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 92), ByShape.mark4, ByShape.mark92, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 93), ByShape.mark4, ByShape.mark93, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 94), ByShape.mark4, ByShape.mark94, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 95), ByShape.mark4, ByShape.mark95, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 96), ByShape.mark4, ByShape.mark96, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 97), ByShape.mark4, ByShape.mark97, ByShape.template11, [
       (EN.Certificate.SharedKeys.v03022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 98), ByShape.mark4, ByShape.mark98, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 99), ByShape.mark4, ByShape.mark99, ByShape.template11, [
       (EN.Certificate.SharedKeys.v03037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 100), ByShape.mark4, ByShape.mark100, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 101), ByShape.mark4, ByShape.mark101, ByShape.template11, [
       (EN.Certificate.SharedKeys.v03035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 102), ByShape.mark4, ByShape.mark102, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0704
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0736


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 103), ByShape.mark4, ByShape.mark103, ByShape.template12, [
      (EN.Certificate.SharedKeys.v08789,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 104), ByShape.mark4, ByShape.mark104, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 105), ByShape.mark4, ByShape.mark105, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 106), ByShape.mark4, ByShape.mark106, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 107), ByShape.mark4, ByShape.mark107, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 108), ByShape.mark4, ByShape.mark108, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 109), ByShape.mark4, ByShape.mark109, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 110), ByShape.mark4, ByShape.mark110, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 111), ByShape.mark4, ByShape.mark111, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 112), ByShape.mark4, ByShape.mark112, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 113), ByShape.mark4, ByShape.mark113, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 114), ByShape.mark4, ByShape.mark114, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 115), ByShape.mark4, ByShape.mark115, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 116), ByShape.mark4, ByShape.mark116, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 117), ByShape.mark4, ByShape.mark117, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 118), ByShape.mark4, ByShape.mark118, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 119), ByShape.mark4, ByShape.mark119, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 120), ByShape.mark4, ByShape.mark120, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10516,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 121), ByShape.mark4, ByShape.mark121, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 122), ByShape.mark4, ByShape.mark122, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 123), ByShape.mark4, ByShape.mark123, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 124), ByShape.mark4, ByShape.mark124, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 125), ByShape.mark4, ByShape.mark125, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 126), ByShape.mark4, ByShape.mark126, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 127), ByShape.mark4, ByShape.mark127, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 128), ByShape.mark4, ByShape.mark128, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 129), ByShape.mark4, ByShape.mark129, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 130), ByShape.mark4, ByShape.mark130, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 131), ByShape.mark4, ByShape.mark131, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 132), ByShape.mark4, ByShape.mark132, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 133), ByShape.mark4, ByShape.mark133, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 134), ByShape.mark4, ByShape.mark134, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0736
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0003 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0768


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 135), ByShape.mark4, ByShape.mark135, ByShape.template16, [
      (EN.Certificate.SharedKeys.v12696,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 136), ByShape.mark4, ByShape.mark136, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 137), ByShape.mark4, ByShape.mark137, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 138), ByShape.mark4, ByShape.mark138, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 139), ByShape.mark4, ByShape.mark139, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 140), ByShape.mark4, ByShape.mark140, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 141), ByShape.mark4, ByShape.mark141, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 142), ByShape.mark4, ByShape.mark142, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 143), ByShape.mark4, ByShape.mark143, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 144), ByShape.mark4, ByShape.mark144, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 145), ByShape.mark4, ByShape.mark145, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 4), (blockIndex 146), ByShape.mark4, ByShape.mark146, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 147), ByShape.mark4, ByShape.mark147, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 148), ByShape.mark4, ByShape.mark148, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 149), ByShape.mark4, ByShape.mark149, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 4), (blockIndex 150), ByShape.mark4, ByShape.mark150, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 151), ByShape.mark4, ByShape.mark151, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 152), ByShape.mark4, ByShape.mark152, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 153), ByShape.mark4, ByShape.mark153, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 154), ByShape.mark4, ByShape.mark154, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 155), ByShape.mark4, ByShape.mark155, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 156), ByShape.mark4, ByShape.mark156, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 157), ByShape.mark4, ByShape.mark157, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 158), ByShape.mark4, ByShape.mark158, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 159), ByShape.mark4, ByShape.mark159, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 160), ByShape.mark4, ByShape.mark160, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 161), ByShape.mark4, ByShape.mark161, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 162), ByShape.mark4, ByShape.mark162, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 163), ByShape.mark4, ByShape.mark163, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 164), ByShape.mark4, ByShape.mark164, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 165), ByShape.mark4, ByShape.mark165, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 4), (blockIndex 166), ByShape.mark4, ByShape.mark166, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0768
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0800


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 167), ByShape.mark4, ByShape.mark167, ByShape.template19, [
      (EN.Certificate.SharedKeys.v14254,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 168), ByShape.mark4, ByShape.mark168, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 169), ByShape.mark4, ByShape.mark169, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 170), ByShape.mark4, ByShape.mark170, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 171), ByShape.mark4, ByShape.mark171, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 255), ByShape.mark4, ByShape.mark255, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 257), ByShape.mark4, ByShape.mark257, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 259), ByShape.mark4, ByShape.mark259, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 260), ByShape.mark4, ByShape.mark260, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 262), ByShape.mark4, ByShape.mark262, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 264), ByShape.mark4, ByShape.mark264, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 4), (blockIndex 266), ByShape.mark4, ByShape.mark266, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 4), (blockIndex 268), ByShape.mark4, ByShape.mark268, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 4), (blockIndex 269), ByShape.mark4, ByShape.mark269, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 4), (blockIndex 270), ByShape.mark4, ByShape.mark270, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 272), ByShape.mark4, ByShape.mark272, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 4), (blockIndex 274), ByShape.mark4, ByShape.mark274, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 275), ByShape.mark4, ByShape.mark275, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 276), ByShape.mark4, ByShape.mark276, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 277), ByShape.mark4, ByShape.mark277, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 278), ByShape.mark4, ByShape.mark278, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 279), ByShape.mark4, ByShape.mark279, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 280), ByShape.mark4, ByShape.mark280, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 281), ByShape.mark4, ByShape.mark281, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 282), ByShape.mark4, ByShape.mark282, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 283), ByShape.mark4, ByShape.mark283, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 284), ByShape.mark4, ByShape.mark284, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 285), ByShape.mark4, ByShape.mark285, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 286), ByShape.mark4, ByShape.mark286, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 287), ByShape.mark4, ByShape.mark287, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 288), ByShape.mark4, ByShape.mark288, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 289), ByShape.mark4, ByShape.mark289, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0800
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0832


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 290), ByShape.mark4, ByShape.mark290, ByShape.template32, [
      (EN.Certificate.SharedKeys.v15076,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 291), ByShape.mark4, ByShape.mark291, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 292), ByShape.mark4, ByShape.mark292, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 293), ByShape.mark4, ByShape.mark293, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 294), ByShape.mark4, ByShape.mark294, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 316), ByShape.mark4, ByShape.mark316, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 318), ByShape.mark4, ByShape.mark318, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 320), ByShape.mark4, ByShape.mark320, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 321), ByShape.mark4, ByShape.mark321, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 322), ByShape.mark4, ByShape.mark322, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 325), ByShape.mark4, ByShape.mark325, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 327), ByShape.mark4, ByShape.mark327, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 329), ByShape.mark4, ByShape.mark329, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 331), ByShape.mark4, ByShape.mark331, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 332), ByShape.mark4, ByShape.mark332, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 333), ByShape.mark4, ByShape.mark333, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 334), ByShape.mark4, ByShape.mark334, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 337), ByShape.mark4, ByShape.mark337, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 5), (blockIndex 5), ByShape.mark5, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v03055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 6), ByShape.mark5, ByShape.mark6, ByShape.template0, [
       (EN.Certificate.SharedKeys.v03076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 7), ByShape.mark5, ByShape.mark7, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 8), ByShape.mark5, ByShape.mark8, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 9), ByShape.mark5, ByShape.mark9, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 10), ByShape.mark5, ByShape.mark10, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 5), (blockIndex 11), ByShape.mark5, ByShape.mark11, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 12), ByShape.mark5, ByShape.mark12, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 13), ByShape.mark5, ByShape.mark13, ByShape.template1, [
       (EN.Certificate.SharedKeys.v03015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 14), ByShape.mark5, ByShape.mark14, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 5), (blockIndex 15), ByShape.mark5, ByShape.mark15, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 16), ByShape.mark5, ByShape.mark16, ByShape.template1, [
       (EN.Certificate.SharedKeys.v03049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 17), ByShape.mark5, ByShape.mark17, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 18), ByShape.mark5, ByShape.mark18, ByShape.template1, [
       (EN.Certificate.SharedKeys.v03070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0832
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0864


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 19), ByShape.mark5, ByShape.mark19, ByShape.template2, [
      (EN.Certificate.SharedKeys.v05809,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 20), ByShape.mark5, ByShape.mark20, ByShape.template1, [
       (EN.Certificate.SharedKeys.v03085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 21), ByShape.mark5, ByShape.mark21, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 22), ByShape.mark5, ByShape.mark22, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 23), ByShape.mark5, ByShape.mark23, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 24), ByShape.mark5, ByShape.mark24, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 25), ByShape.mark5, ByShape.mark25, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 26), ByShape.mark5, ByShape.mark26, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 27), ByShape.mark5, ByShape.mark27, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 28), ByShape.mark5, ByShape.mark28, ByShape.template3, [
       (EN.Certificate.SharedKeys.v03006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 29), ByShape.mark5, ByShape.mark29, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 30), ByShape.mark5, ByShape.mark30, ByShape.template3, [
       (EN.Certificate.SharedKeys.v03044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 31), ByShape.mark5, ByShape.mark31, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 32), ByShape.mark5, ByShape.mark32, ByShape.template3, [
       (EN.Certificate.SharedKeys.v03065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 33), ByShape.mark5, ByShape.mark33, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 34), ByShape.mark5, ByShape.mark34, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 35), ByShape.mark5, ByShape.mark35, ByShape.template3, [
       (EN.Certificate.SharedKeys.v03080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 36), ByShape.mark5, ByShape.mark36, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 37), ByShape.mark5, ByShape.mark37, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 38), ByShape.mark5, ByShape.mark38, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 39), ByShape.mark5, ByShape.mark39, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 40), ByShape.mark5, ByShape.mark40, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 41), ByShape.mark5, ByShape.mark41, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 42), ByShape.mark5, ByShape.mark42, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 43), ByShape.mark5, ByShape.mark43, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 44), ByShape.mark5, ByShape.mark44, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 45), ByShape.mark5, ByShape.mark45, ByShape.template5, [
       (EN.Certificate.SharedKeys.v08054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 46), ByShape.mark5, ByShape.mark46, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 47), ByShape.mark5, ByShape.mark47, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 48), ByShape.mark5, ByShape.mark48, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 49), ByShape.mark5, ByShape.mark49, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 50), ByShape.mark5, ByShape.mark50, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0864
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0896


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 51), ByShape.mark5, ByShape.mark51, ByShape.template7, [
      (EN.Certificate.SharedKeys.v06641,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 52), ByShape.mark5, ByShape.mark52, ByShape.template6, [
       (EN.Certificate.SharedKeys.v03010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 53), ByShape.mark5, ByShape.mark53, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 54), ByShape.mark5, ByShape.mark54, ByShape.template6, [
       (EN.Certificate.SharedKeys.v03040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 55), ByShape.mark5, ByShape.mark55, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 56), ByShape.mark5, ByShape.mark56, ByShape.template6, [
       (EN.Certificate.SharedKeys.v03061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 57), ByShape.mark5, ByShape.mark57, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 58), ByShape.mark5, ByShape.mark58, ByShape.template6, [
       (EN.Certificate.SharedKeys.v03080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 59), ByShape.mark5, ByShape.mark59, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 60), ByShape.mark5, ByShape.mark60, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 61), ByShape.mark5, ByShape.mark61, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 62), ByShape.mark5, ByShape.mark62, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 63), ByShape.mark5, ByShape.mark63, ByShape.template8, [
       (EN.Certificate.SharedKeys.v08015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 64), ByShape.mark5, ByShape.mark64, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 65), ByShape.mark5, ByShape.mark65, ByShape.template8, [
       (EN.Certificate.SharedKeys.v08015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 5), (blockIndex 66), ByShape.mark5, ByShape.mark66, ByShape.template8, [
       (EN.Certificate.SharedKeys.v08035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 67), ByShape.mark5, ByShape.mark67, ByShape.template8, [
       (EN.Certificate.SharedKeys.v08061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 68), ByShape.mark5, ByShape.mark68, ByShape.template8, [
       (EN.Certificate.SharedKeys.v08054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 69), ByShape.mark5, ByShape.mark69, ByShape.template8, [
       (EN.Certificate.SharedKeys.v08054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 5), (blockIndex 70), ByShape.mark5, ByShape.mark70, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 71), ByShape.mark5, ByShape.mark71, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 72), ByShape.mark5, ByShape.mark72, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 73), ByShape.mark5, ByShape.mark73, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 5), (blockIndex 74), ByShape.mark5, ByShape.mark74, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 75), ByShape.mark5, ByShape.mark75, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 76), ByShape.mark5, ByShape.mark76, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 77), ByShape.mark5, ByShape.mark77, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 5), (blockIndex 78), ByShape.mark5, ByShape.mark78, ByShape.template9, [
       (EN.Certificate.SharedKeys.v10264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 79), ByShape.mark5, ByShape.mark79, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 5), (blockIndex 80), ByShape.mark5, ByShape.mark80, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 5), (blockIndex 81), ByShape.mark5, ByShape.mark81, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 5), (blockIndex 82), ByShape.mark5, ByShape.mark82, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0896
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0928


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 83), ByShape.mark5, ByShape.mark83, ByShape.template10, [
      (EN.Certificate.SharedKeys.v10818,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 5), (blockIndex 84), ByShape.mark5, ByShape.mark84, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 5), (blockIndex 85), ByShape.mark5, ByShape.mark85, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 5), (blockIndex 86), ByShape.mark5, ByShape.mark86, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 5), (blockIndex 87), ByShape.mark5, ByShape.mark87, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 5), (blockIndex 88), ByShape.mark5, ByShape.mark88, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 5), (blockIndex 89), ByShape.mark5, ByShape.mark89, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 90), ByShape.mark5, ByShape.mark90, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 91), ByShape.mark5, ByShape.mark91, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 92), ByShape.mark5, ByShape.mark92, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 93), ByShape.mark5, ByShape.mark93, ByShape.template11, [
       (EN.Certificate.SharedKeys.v02982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 94), ByShape.mark5, ByShape.mark94, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 95), ByShape.mark5, ByShape.mark95, ByShape.template11, [
       (EN.Certificate.SharedKeys.v03001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 96), ByShape.mark5, ByShape.mark96, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 97), ByShape.mark5, ByShape.mark97, ByShape.template11, [
       (EN.Certificate.SharedKeys.v03037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 98), ByShape.mark5, ByShape.mark98, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 99), ByShape.mark5, ByShape.mark99, ByShape.template11, [
       (EN.Certificate.SharedKeys.v03058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 100), ByShape.mark5, ByShape.mark100, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 101), ByShape.mark5, ByShape.mark101, ByShape.template11, [
       (EN.Certificate.SharedKeys.v03077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 102), ByShape.mark5, ByShape.mark102, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 103), ByShape.mark5, ByShape.mark103, ByShape.template12, [
       (EN.Certificate.SharedKeys.v08796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 104), ByShape.mark5, ByShape.mark104, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 105), ByShape.mark5, ByShape.mark105, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 106), ByShape.mark5, ByShape.mark106, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 107), ByShape.mark5, ByShape.mark107, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 108), ByShape.mark5, ByShape.mark108, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 109), ByShape.mark5, ByShape.mark109, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 110), ByShape.mark5, ByShape.mark110, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 111), ByShape.mark5, ByShape.mark111, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 112), ByShape.mark5, ByShape.mark112, ByShape.template13, [
       (EN.Certificate.SharedKeys.v10211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 113), ByShape.mark5, ByShape.mark113, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 114), ByShape.mark5, ByShape.mark114, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0928
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0960


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 115), ByShape.mark5, ByShape.mark115, ByShape.template14, [
      (EN.Certificate.SharedKeys.v10586,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 116), ByShape.mark5, ByShape.mark116, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 117), ByShape.mark5, ByShape.mark117, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 118), ByShape.mark5, ByShape.mark118, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 119), ByShape.mark5, ByShape.mark119, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 120), ByShape.mark5, ByShape.mark120, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 121), ByShape.mark5, ByShape.mark121, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 122), ByShape.mark5, ByShape.mark122, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 123), ByShape.mark5, ByShape.mark123, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 124), ByShape.mark5, ByShape.mark124, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 125), ByShape.mark5, ByShape.mark125, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 126), ByShape.mark5, ByShape.mark126, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 5), (blockIndex 127), ByShape.mark5, ByShape.mark127, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 128), ByShape.mark5, ByShape.mark128, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 129), ByShape.mark5, ByShape.mark129, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 5), (blockIndex 130), ByShape.mark5, ByShape.mark130, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 131), ByShape.mark5, ByShape.mark131, ByShape.template15, [
       (EN.Certificate.SharedKeys.v11461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 5), (blockIndex 132), ByShape.mark5, ByShape.mark132, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 133), ByShape.mark5, ByShape.mark133, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 134), ByShape.mark5, ByShape.mark134, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 135), ByShape.mark5, ByShape.mark135, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 136), ByShape.mark5, ByShape.mark136, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 5), (blockIndex 137), ByShape.mark5, ByShape.mark137, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 138), ByShape.mark5, ByShape.mark138, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 5), (blockIndex 139), ByShape.mark5, ByShape.mark139, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 5), (blockIndex 140), ByShape.mark5, ByShape.mark140, ByShape.template16, [
       (EN.Certificate.SharedKeys.v12742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 141), ByShape.mark5, ByShape.mark141, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 142), ByShape.mark5, ByShape.mark142, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 143), ByShape.mark5, ByShape.mark143, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 144), ByShape.mark5, ByShape.mark144, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 145), ByShape.mark5, ByShape.mark145, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 5), (blockIndex 146), ByShape.mark5, ByShape.mark146, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0960
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives0992


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 147), ByShape.mark5, ByShape.mark147, ByShape.template17, [
      (EN.Certificate.SharedKeys.v13344,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 148), ByShape.mark5, ByShape.mark148, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 149), ByShape.mark5, ByShape.mark149, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 5), (blockIndex 150), ByShape.mark5, ByShape.mark150, ByShape.template17, [
       (EN.Certificate.SharedKeys.v13357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 151), ByShape.mark5, ByShape.mark151, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 152), ByShape.mark5, ByShape.mark152, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 153), ByShape.mark5, ByShape.mark153, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 154), ByShape.mark5, ByShape.mark154, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 155), ByShape.mark5, ByShape.mark155, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 156), ByShape.mark5, ByShape.mark156, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 157), ByShape.mark5, ByShape.mark157, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 158), ByShape.mark5, ByShape.mark158, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 159), ByShape.mark5, ByShape.mark159, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 160), ByShape.mark5, ByShape.mark160, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 161), ByShape.mark5, ByShape.mark161, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 162), ByShape.mark5, ByShape.mark162, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 163), ByShape.mark5, ByShape.mark163, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 164), ByShape.mark5, ByShape.mark164, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 165), ByShape.mark5, ByShape.mark165, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 5), (blockIndex 166), ByShape.mark5, ByShape.mark166, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 167), ByShape.mark5, ByShape.mark167, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 168), ByShape.mark5, ByShape.mark168, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 5), (blockIndex 169), ByShape.mark5, ByShape.mark169, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 170), ByShape.mark5, ByShape.mark170, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 171), ByShape.mark5, ByShape.mark171, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 5), (blockIndex 172), ByShape.mark5, ByShape.mark172, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 173), ByShape.mark5, ByShape.mark173, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 174), ByShape.mark5, ByShape.mark174, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 175), ByShape.mark5, ByShape.mark175, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 176), ByShape.mark5, ByShape.mark176, ByShape.template20, [
       (EN.Certificate.SharedKeys.v02980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 177), ByShape.mark5, ByShape.mark177, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 178), ByShape.mark5, ByShape.mark178, ByShape.template20, [
       (EN.Certificate.SharedKeys.v03003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives0992
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10016


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 264), ByShape.mark42, ByShape.mark264, ByShape.template37, [
      (EN.Certificate.SharedKeys.v29862,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
      (EN.Certificate.SharedKeys.v36221,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 42), (blockIndex 265), ByShape.mark42, ByShape.mark265, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 42), (blockIndex 266), ByShape.mark42, ByShape.mark266, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 42), (blockIndex 267), ByShape.mark42, ByShape.mark267, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 42), (blockIndex 268), ByShape.mark42, ByShape.mark268, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 42), (blockIndex 269), ByShape.mark42, ByShape.mark269, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 42), (blockIndex 270), ByShape.mark42, ByShape.mark270, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 42), (blockIndex 271), ByShape.mark42, ByShape.mark271, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 42), (blockIndex 272), ByShape.mark42, ByShape.mark272, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 42), (blockIndex 273), ByShape.mark42, ByShape.mark273, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 42), (blockIndex 274), ByShape.mark42, ByShape.mark274, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 275), ByShape.mark42, ByShape.mark275, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 276), ByShape.mark42, ByShape.mark276, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 277), ByShape.mark42, ByShape.mark277, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 278), ByShape.mark42, ByShape.mark278, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 279), ByShape.mark42, ByShape.mark279, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 280), ByShape.mark42, ByShape.mark280, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 281), ByShape.mark42, ByShape.mark281, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 282), ByShape.mark42, ByShape.mark282, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 283), ByShape.mark42, ByShape.mark283, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 42), (blockIndex 284), ByShape.mark42, ByShape.mark284, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 285), ByShape.mark42, ByShape.mark285, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 42), (blockIndex 286), ByShape.mark42, ByShape.mark286, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 287), ByShape.mark42, ByShape.mark287, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 288), ByShape.mark42, ByShape.mark288, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 42), (blockIndex 289), ByShape.mark42, ByShape.mark289, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 290), ByShape.mark42, ByShape.mark290, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 291), ByShape.mark42, ByShape.mark291, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 292), ByShape.mark42, ByShape.mark292, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 293), ByShape.mark42, ByShape.mark293, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 294), ByShape.mark42, ByShape.mark294, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 42), (blockIndex 295), ByShape.mark42, ByShape.mark295, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10016
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10048


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 296), ByShape.mark42, ByShape.mark296, ByShape.template40, [
      (EN.Certificate.SharedKeys.v33600,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
      (EN.Certificate.SharedKeys.v36470,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 42), (blockIndex 297), ByShape.mark42, ByShape.mark297, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 42), (blockIndex 298), ByShape.mark42, ByShape.mark298, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 42), (blockIndex 299), ByShape.mark42, ByShape.mark299, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 42), (blockIndex 300), ByShape.mark42, ByShape.mark300, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 42), (blockIndex 301), ByShape.mark42, ByShape.mark301, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 42), (blockIndex 302), ByShape.mark42, ByShape.mark302, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 42), (blockIndex 303), ByShape.mark42, ByShape.mark303, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 42), (blockIndex 304), ByShape.mark42, ByShape.mark304, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 42), (blockIndex 305), ByShape.mark42, ByShape.mark305, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 306), ByShape.mark42, ByShape.mark306, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 307), ByShape.mark42, ByShape.mark307, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 308), ByShape.mark42, ByShape.mark308, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 309), ByShape.mark42, ByShape.mark309, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 310), ByShape.mark42, ByShape.mark310, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 311), ByShape.mark42, ByShape.mark311, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 312), ByShape.mark42, ByShape.mark312, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 313), ByShape.mark42, ByShape.mark313, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 314), ByShape.mark42, ByShape.mark314, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 315), ByShape.mark42, ByShape.mark315, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 42), (blockIndex 316), ByShape.mark42, ByShape.mark316, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 42), (blockIndex 317), ByShape.mark42, ByShape.mark317, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 42), (blockIndex 318), ByShape.mark42, ByShape.mark318, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 42), (blockIndex 319), ByShape.mark42, ByShape.mark319, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 42), (blockIndex 320), ByShape.mark42, ByShape.mark320, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 42), (blockIndex 321), ByShape.mark42, ByShape.mark321, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 42), (blockIndex 322), ByShape.mark42, ByShape.mark322, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 42), (blockIndex 323), ByShape.mark42, ByShape.mark323, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 42), (blockIndex 324), ByShape.mark42, ByShape.mark324, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 42), (blockIndex 325), ByShape.mark42, ByShape.mark325, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 42), (blockIndex 326), ByShape.mark42, ByShape.mark326, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 42), (blockIndex 327), ByShape.mark42, ByShape.mark327, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10048
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10080


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 328), ByShape.mark42, ByShape.mark328, ByShape.template43, [
      (EN.Certificate.SharedKeys.v34318,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
      (EN.Certificate.SharedKeys.v36654,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 42), (blockIndex 329), ByShape.mark42, ByShape.mark329, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 42), (blockIndex 330), ByShape.mark42, ByShape.mark330, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 42), (blockIndex 331), ByShape.mark42, ByShape.mark331, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 42), (blockIndex 332), ByShape.mark42, ByShape.mark332, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 42), (blockIndex 333), ByShape.mark42, ByShape.mark333, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 42), (blockIndex 334), ByShape.mark42, ByShape.mark334, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 42), (blockIndex 335), ByShape.mark42, ByShape.mark335, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 42), (blockIndex 336), ByShape.mark42, ByShape.mark336, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 42), (blockIndex 337), ByShape.mark42, ByShape.mark337, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 42), (blockIndex 338), ByShape.mark42, ByShape.mark338, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 43), (blockIndex 43), ByShape.mark43, ByShape.mark43, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 43), (blockIndex 44), ByShape.mark43, ByShape.mark44, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove84),
       (EN.Certificate.SharedKeys.v25577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 43), (blockIndex 45), ByShape.mark43, ByShape.mark45, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 43), (blockIndex 46), ByShape.mark43, ByShape.mark46, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 47), ByShape.mark43, ByShape.mark47, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 43), (blockIndex 48), ByShape.mark43, ByShape.mark48, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 49), ByShape.mark43, ByShape.mark49, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 43), (blockIndex 50), ByShape.mark43, ByShape.mark50, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 51), ByShape.mark43, ByShape.mark51, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 43), (blockIndex 52), ByShape.mark43, ByShape.mark52, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 53), ByShape.mark43, ByShape.mark53, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 43), (blockIndex 54), ByShape.mark43, ByShape.mark54, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 55), ByShape.mark43, ByShape.mark55, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 43), (blockIndex 56), ByShape.mark43, ByShape.mark56, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 57), ByShape.mark43, ByShape.mark57, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 43), (blockIndex 58), ByShape.mark43, ByShape.mark58, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 59), ByShape.mark43, ByShape.mark59, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 43), (blockIndex 60), ByShape.mark43, ByShape.mark60, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 43), (blockIndex 61), ByShape.mark43, ByShape.mark61, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 43), (blockIndex 62), ByShape.mark43, ByShape.mark62, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 43), (blockIndex 63), ByShape.mark43, ByShape.mark63, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10080
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10112


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 64), ByShape.mark43, ByShape.mark64, ByShape.template47, [
      (EN.Certificate.SharedKeys.v19991,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
      (EN.Certificate.SharedKeys.v28059,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 43), (blockIndex 65), ByShape.mark43, ByShape.mark65, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 43), (blockIndex 66), ByShape.mark43, ByShape.mark66, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 43), (blockIndex 67), ByShape.mark43, ByShape.mark67, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 43), (blockIndex 68), ByShape.mark43, ByShape.mark68, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 43), (blockIndex 69), ByShape.mark43, ByShape.mark69, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v28068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 43), (blockIndex 70), ByShape.mark43, ByShape.mark70, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 43), (blockIndex 71), ByShape.mark43, ByShape.mark71, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 43), (blockIndex 72), ByShape.mark43, ByShape.mark72, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 43), (blockIndex 73), ByShape.mark43, ByShape.mark73, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 43), (blockIndex 74), ByShape.mark43, ByShape.mark74, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 43), (blockIndex 75), ByShape.mark43, ByShape.mark75, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 43), (blockIndex 76), ByShape.mark43, ByShape.mark76, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 43), (blockIndex 77), ByShape.mark43, ByShape.mark77, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 43), (blockIndex 78), ByShape.mark43, ByShape.mark78, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 43), (blockIndex 79), ByShape.mark43, ByShape.mark79, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 80), ByShape.mark43, ByShape.mark80, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 81), ByShape.mark43, ByShape.mark81, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 82), ByShape.mark43, ByShape.mark82, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 83), ByShape.mark43, ByShape.mark83, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 84), ByShape.mark43, ByShape.mark84, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 85), ByShape.mark43, ByShape.mark85, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 86), ByShape.mark43, ByShape.mark86, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 87), ByShape.mark43, ByShape.mark87, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 88), ByShape.mark43, ByShape.mark88, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 89), ByShape.mark43, ByShape.mark89, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 90), ByShape.mark43, ByShape.mark90, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 43), (blockIndex 91), ByShape.mark43, ByShape.mark91, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 92), ByShape.mark43, ByShape.mark92, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 43), (blockIndex 93), ByShape.mark43, ByShape.mark93, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 94), ByShape.mark43, ByShape.mark94, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 43), (blockIndex 95), ByShape.mark43, ByShape.mark95, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10112
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10144


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 96), ByShape.mark43, ByShape.mark96, ByShape.template51, [
      (EN.Certificate.SharedKeys.v20088,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
      (EN.Certificate.SharedKeys.v29795,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 43), (blockIndex 97), ByShape.mark43, ByShape.mark97, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 98), ByShape.mark43, ByShape.mark98, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 43), (blockIndex 99), ByShape.mark43, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 100), ByShape.mark43, ByShape.mark100, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 43), (blockIndex 101), ByShape.mark43, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 102), ByShape.mark43, ByShape.mark102, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 43), (blockIndex 103), ByShape.mark43, ByShape.mark103, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 43), (blockIndex 104), ByShape.mark43, ByShape.mark104, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 43), (blockIndex 105), ByShape.mark43, ByShape.mark105, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 43), (blockIndex 106), ByShape.mark43, ByShape.mark106, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 43), (blockIndex 107), ByShape.mark43, ByShape.mark107, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 43), (blockIndex 108), ByShape.mark43, ByShape.mark108, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 43), (blockIndex 109), ByShape.mark43, ByShape.mark109, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 43), (blockIndex 110), ByShape.mark43, ByShape.mark110, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 43), (blockIndex 111), ByShape.mark43, ByShape.mark111, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 43), (blockIndex 112), ByShape.mark43, ByShape.mark112, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 43), (blockIndex 113), ByShape.mark43, ByShape.mark113, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 43), (blockIndex 114), ByShape.mark43, ByShape.mark114, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 43), (blockIndex 115), ByShape.mark43, ByShape.mark115, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 43), (blockIndex 116), ByShape.mark43, ByShape.mark116, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 43), (blockIndex 117), ByShape.mark43, ByShape.mark117, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 43), (blockIndex 118), ByShape.mark43, ByShape.mark118, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 43), (blockIndex 119), ByShape.mark43, ByShape.mark119, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 43), (blockIndex 120), ByShape.mark43, ByShape.mark120, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 43), (blockIndex 121), ByShape.mark43, ByShape.mark121, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 43), (blockIndex 122), ByShape.mark43, ByShape.mark122, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 43), (blockIndex 123), ByShape.mark43, ByShape.mark123, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 43), (blockIndex 124), ByShape.mark43, ByShape.mark124, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 43), (blockIndex 125), ByShape.mark43, ByShape.mark125, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 43), (blockIndex 126), ByShape.mark43, ByShape.mark126, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 43), (blockIndex 127), ByShape.mark43, ByShape.mark127, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10144
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10176


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 128), ByShape.mark43, ByShape.mark128, ByShape.template54, [
      (EN.Certificate.SharedKeys.v20752,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
      (EN.Certificate.SharedKeys.v30226,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 43), (blockIndex 129), ByShape.mark43, ByShape.mark129, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 43), (blockIndex 130), ByShape.mark43, ByShape.mark130, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 43), (blockIndex 131), ByShape.mark43, ByShape.mark131, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 43), (blockIndex 132), ByShape.mark43, ByShape.mark132, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 43), (blockIndex 133), ByShape.mark43, ByShape.mark133, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 43), (blockIndex 134), ByShape.mark43, ByShape.mark134, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 43), (blockIndex 135), ByShape.mark43, ByShape.mark135, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 43), (blockIndex 136), ByShape.mark43, ByShape.mark136, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 43), (blockIndex 137), ByShape.mark43, ByShape.mark137, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 43), (blockIndex 138), ByShape.mark43, ByShape.mark138, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 43), (blockIndex 139), ByShape.mark43, ByShape.mark139, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 43), (blockIndex 140), ByShape.mark43, ByShape.mark140, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 43), (blockIndex 141), ByShape.mark43, ByShape.mark141, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 142), ByShape.mark43, ByShape.mark142, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 143), ByShape.mark43, ByShape.mark143, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 144), ByShape.mark43, ByShape.mark144, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 145), ByShape.mark43, ByShape.mark145, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 146), ByShape.mark43, ByShape.mark146, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 147), ByShape.mark43, ByShape.mark147, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 148), ByShape.mark43, ByShape.mark148, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 149), ByShape.mark43, ByShape.mark149, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 150), ByShape.mark43, ByShape.mark150, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 43), (blockIndex 151), ByShape.mark43, ByShape.mark151, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 43), (blockIndex 152), ByShape.mark43, ByShape.mark152, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 43), (blockIndex 153), ByShape.mark43, ByShape.mark153, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 43), (blockIndex 154), ByShape.mark43, ByShape.mark154, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 43), (blockIndex 155), ByShape.mark43, ByShape.mark155, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 43), (blockIndex 156), ByShape.mark43, ByShape.mark156, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 43), (blockIndex 157), ByShape.mark43, ByShape.mark157, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 43), (blockIndex 158), ByShape.mark43, ByShape.mark158, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 43), (blockIndex 159), ByShape.mark43, ByShape.mark159, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10176
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10208


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 160), ByShape.mark43, ByShape.mark160, ByShape.template57, [
      (EN.Certificate.SharedKeys.v24011,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
      (EN.Certificate.SharedKeys.v34182,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 43), (blockIndex 161), ByShape.mark43, ByShape.mark161, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 162), ByShape.mark43, ByShape.mark162, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 163), ByShape.mark43, ByShape.mark163, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 164), ByShape.mark43, ByShape.mark164, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 165), ByShape.mark43, ByShape.mark165, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 166), ByShape.mark43, ByShape.mark166, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 167), ByShape.mark43, ByShape.mark167, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 168), ByShape.mark43, ByShape.mark168, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 169), ByShape.mark43, ByShape.mark169, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 170), ByShape.mark43, ByShape.mark170, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 171), ByShape.mark43, ByShape.mark171, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 43), (blockIndex 172), ByShape.mark43, ByShape.mark172, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 173), ByShape.mark43, ByShape.mark173, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 43), (blockIndex 174), ByShape.mark43, ByShape.mark174, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 175), ByShape.mark43, ByShape.mark175, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 43), (blockIndex 176), ByShape.mark43, ByShape.mark176, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 177), ByShape.mark43, ByShape.mark177, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 43), (blockIndex 178), ByShape.mark43, ByShape.mark178, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 179), ByShape.mark43, ByShape.mark179, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 43), (blockIndex 180), ByShape.mark43, ByShape.mark180, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 181), ByShape.mark43, ByShape.mark181, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 43), (blockIndex 182), ByShape.mark43, ByShape.mark182, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 183), ByShape.mark43, ByShape.mark183, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 43), (blockIndex 184), ByShape.mark43, ByShape.mark184, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 43), (blockIndex 185), ByShape.mark43, ByShape.mark185, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 43), (blockIndex 186), ByShape.mark43, ByShape.mark186, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 43), (blockIndex 187), ByShape.mark43, ByShape.mark187, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 43), (blockIndex 188), ByShape.mark43, ByShape.mark188, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 43), (blockIndex 189), ByShape.mark43, ByShape.mark189, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 43), (blockIndex 190), ByShape.mark43, ByShape.mark190, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 43), (blockIndex 191), ByShape.mark43, ByShape.mark191, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10208
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1024


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 179), ByShape.mark5, ByShape.mark179, ByShape.template21, [
      (EN.Certificate.SharedKeys.v08663,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 180), ByShape.mark5, ByShape.mark180, ByShape.template20, [
       (EN.Certificate.SharedKeys.v03035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 181), ByShape.mark5, ByShape.mark181, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 182), ByShape.mark5, ByShape.mark182, ByShape.template20, [
       (EN.Certificate.SharedKeys.v03056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 183), ByShape.mark5, ByShape.mark183, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 184), ByShape.mark5, ByShape.mark184, ByShape.template20, [
       (EN.Certificate.SharedKeys.v03077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 185), ByShape.mark5, ByShape.mark185, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 186), ByShape.mark5, ByShape.mark186, ByShape.template21, [
       (EN.Certificate.SharedKeys.v08719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 187), ByShape.mark5, ByShape.mark187, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 188), ByShape.mark5, ByShape.mark188, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 5), (blockIndex 189), ByShape.mark5, ByShape.mark189, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 190), ByShape.mark5, ByShape.mark190, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 191), ByShape.mark5, ByShape.mark191, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 5), (blockIndex 192), ByShape.mark5, ByShape.mark192, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 5), (blockIndex 193), ByShape.mark5, ByShape.mark193, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 194), ByShape.mark5, ByShape.mark194, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 195), ByShape.mark5, ByShape.mark195, ByShape.template22, [
       (EN.Certificate.SharedKeys.v10185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 196), ByShape.mark5, ByShape.mark196, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 197), ByShape.mark5, ByShape.mark197, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 5), (blockIndex 198), ByShape.mark5, ByShape.mark198, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 199), ByShape.mark5, ByShape.mark199, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 200), ByShape.mark5, ByShape.mark200, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 201), ByShape.mark5, ByShape.mark201, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 202), ByShape.mark5, ByShape.mark202, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 203), ByShape.mark5, ByShape.mark203, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 204), ByShape.mark5, ByShape.mark204, ByShape.template23, [
       (EN.Certificate.SharedKeys.v12621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 205), ByShape.mark5, ByShape.mark205, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 206), ByShape.mark5, ByShape.mark206, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 207), ByShape.mark5, ByShape.mark207, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 208), ByShape.mark5, ByShape.mark208, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 209), ByShape.mark5, ByShape.mark209, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 210), ByShape.mark5, ByShape.mark210, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1024
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10240


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 192), ByShape.mark43, ByShape.mark192, ByShape.template61, [
      (EN.Certificate.SharedKeys.v25047,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
      (EN.Certificate.SharedKeys.v35126,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 43), (blockIndex 193), ByShape.mark43, ByShape.mark193, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 43), (blockIndex 194), ByShape.mark43, ByShape.mark194, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 43), (blockIndex 195), ByShape.mark43, ByShape.mark195, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 43), (blockIndex 196), ByShape.mark43, ByShape.mark196, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 43), (blockIndex 197), ByShape.mark43, ByShape.mark197, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 43), (blockIndex 198), ByShape.mark43, ByShape.mark198, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 43), (blockIndex 199), ByShape.mark43, ByShape.mark199, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 43), (blockIndex 200), ByShape.mark43, ByShape.mark200, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 43), (blockIndex 201), ByShape.mark43, ByShape.mark201, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 43), (blockIndex 202), ByShape.mark43, ByShape.mark202, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 43), (blockIndex 203), ByShape.mark43, ByShape.mark203, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 43), (blockIndex 204), ByShape.mark43, ByShape.mark204, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 43), (blockIndex 205), ByShape.mark43, ByShape.mark205, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 206), ByShape.mark43, ByShape.mark206, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 207), ByShape.mark43, ByShape.mark207, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 208), ByShape.mark43, ByShape.mark208, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 209), ByShape.mark43, ByShape.mark209, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25553,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 210), ByShape.mark43, ByShape.mark210, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 211), ByShape.mark43, ByShape.mark211, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 212), ByShape.mark43, ByShape.mark212, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 213), ByShape.mark43, ByShape.mark213, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 214), ByShape.mark43, ByShape.mark214, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 43), (blockIndex 215), ByShape.mark43, ByShape.mark215, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 43), (blockIndex 216), ByShape.mark43, ByShape.mark216, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 43), (blockIndex 217), ByShape.mark43, ByShape.mark217, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 43), (blockIndex 218), ByShape.mark43, ByShape.mark218, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 43), (blockIndex 219), ByShape.mark43, ByShape.mark219, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 43), (blockIndex 220), ByShape.mark43, ByShape.mark220, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 43), (blockIndex 221), ByShape.mark43, ByShape.mark221, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 43), (blockIndex 222), ByShape.mark43, ByShape.mark222, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 43), (blockIndex 223), ByShape.mark43, ByShape.mark223, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10240
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10272


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 224), ByShape.mark43, ByShape.mark224, ByShape.template65, [
      (EN.Certificate.SharedKeys.v28038,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
      (EN.Certificate.SharedKeys.v35831,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 43), (blockIndex 225), ByShape.mark43, ByShape.mark225, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 43), (blockIndex 226), ByShape.mark43, ByShape.mark226, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 43), (blockIndex 227), ByShape.mark43, ByShape.mark227, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 43), (blockIndex 228), ByShape.mark43, ByShape.mark228, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 43), (blockIndex 229), ByShape.mark43, ByShape.mark229, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 43), (blockIndex 230), ByShape.mark43, ByShape.mark230, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 43), (blockIndex 231), ByShape.mark43, ByShape.mark231, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 43), (blockIndex 232), ByShape.mark43, ByShape.mark232, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 43), (blockIndex 233), ByShape.mark43, ByShape.mark233, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 43), (blockIndex 234), ByShape.mark43, ByShape.mark234, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 235), ByShape.mark43, ByShape.mark235, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 236), ByShape.mark43, ByShape.mark236, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 237), ByShape.mark43, ByShape.mark237, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 238), ByShape.mark43, ByShape.mark238, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 239), ByShape.mark43, ByShape.mark239, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 240), ByShape.mark43, ByShape.mark240, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 241), ByShape.mark43, ByShape.mark241, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 242), ByShape.mark43, ByShape.mark242, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 243), ByShape.mark43, ByShape.mark243, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 43), (blockIndex 244), ByShape.mark43, ByShape.mark244, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 43), (blockIndex 245), ByShape.mark43, ByShape.mark245, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 43), (blockIndex 246), ByShape.mark43, ByShape.mark246, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 43), (blockIndex 247), ByShape.mark43, ByShape.mark247, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 43), (blockIndex 248), ByShape.mark43, ByShape.mark248, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 43), (blockIndex 249), ByShape.mark43, ByShape.mark249, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 43), (blockIndex 250), ByShape.mark43, ByShape.mark250, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 43), (blockIndex 251), ByShape.mark43, ByShape.mark251, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 43), (blockIndex 252), ByShape.mark43, ByShape.mark252, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 43), (blockIndex 253), ByShape.mark43, ByShape.mark253, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 43), (blockIndex 254), ByShape.mark43, ByShape.mark254, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 43), (blockIndex 255), ByShape.mark43, ByShape.mark255, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10272
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10304


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 256), ByShape.mark43, ByShape.mark256, ByShape.template68, [
      (EN.Certificate.SharedKeys.v29786,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
      (EN.Certificate.SharedKeys.v36185,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 43), (blockIndex 257), ByShape.mark43, ByShape.mark257, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 43), (blockIndex 258), ByShape.mark43, ByShape.mark258, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 43), (blockIndex 259), ByShape.mark43, ByShape.mark259, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 43), (blockIndex 260), ByShape.mark43, ByShape.mark260, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 43), (blockIndex 261), ByShape.mark43, ByShape.mark261, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 43), (blockIndex 262), ByShape.mark43, ByShape.mark262, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 43), (blockIndex 263), ByShape.mark43, ByShape.mark263, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 43), (blockIndex 264), ByShape.mark43, ByShape.mark264, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 43), (blockIndex 265), ByShape.mark43, ByShape.mark265, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 43), (blockIndex 266), ByShape.mark43, ByShape.mark266, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 43), (blockIndex 267), ByShape.mark43, ByShape.mark267, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 43), (blockIndex 268), ByShape.mark43, ByShape.mark268, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 43), (blockIndex 269), ByShape.mark43, ByShape.mark269, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 43), (blockIndex 270), ByShape.mark43, ByShape.mark270, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 43), (blockIndex 271), ByShape.mark43, ByShape.mark271, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 43), (blockIndex 272), ByShape.mark43, ByShape.mark272, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 43), (blockIndex 273), ByShape.mark43, ByShape.mark273, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 43), (blockIndex 274), ByShape.mark43, ByShape.mark274, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 275), ByShape.mark43, ByShape.mark275, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 276), ByShape.mark43, ByShape.mark276, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 277), ByShape.mark43, ByShape.mark277, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 278), ByShape.mark43, ByShape.mark278, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 279), ByShape.mark43, ByShape.mark279, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 280), ByShape.mark43, ByShape.mark280, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 281), ByShape.mark43, ByShape.mark281, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 282), ByShape.mark43, ByShape.mark282, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 283), ByShape.mark43, ByShape.mark283, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 43), (blockIndex 284), ByShape.mark43, ByShape.mark284, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 43), (blockIndex 285), ByShape.mark43, ByShape.mark285, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 43), (blockIndex 286), ByShape.mark43, ByShape.mark286, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 43), (blockIndex 287), ByShape.mark43, ByShape.mark287, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10304
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10336


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 288), ByShape.mark43, ByShape.mark288, ByShape.template39, [
      (EN.Certificate.SharedKeys.v30165,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
      (EN.Certificate.SharedKeys.v36352,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 43), (blockIndex 289), ByShape.mark43, ByShape.mark289, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 43), (blockIndex 290), ByShape.mark43, ByShape.mark290, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 43), (blockIndex 291), ByShape.mark43, ByShape.mark291, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 43), (blockIndex 292), ByShape.mark43, ByShape.mark292, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 43), (blockIndex 293), ByShape.mark43, ByShape.mark293, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 43), (blockIndex 294), ByShape.mark43, ByShape.mark294, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 43), (blockIndex 295), ByShape.mark43, ByShape.mark295, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 296), ByShape.mark43, ByShape.mark296, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 297), ByShape.mark43, ByShape.mark297, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 298), ByShape.mark43, ByShape.mark298, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 299), ByShape.mark43, ByShape.mark299, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 300), ByShape.mark43, ByShape.mark300, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 301), ByShape.mark43, ByShape.mark301, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 302), ByShape.mark43, ByShape.mark302, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 303), ByShape.mark43, ByShape.mark303, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 304), ByShape.mark43, ByShape.mark304, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 43), (blockIndex 305), ByShape.mark43, ByShape.mark305, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 306), ByShape.mark43, ByShape.mark306, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 307), ByShape.mark43, ByShape.mark307, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 308), ByShape.mark43, ByShape.mark308, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 309), ByShape.mark43, ByShape.mark309, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 310), ByShape.mark43, ByShape.mark310, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 311), ByShape.mark43, ByShape.mark311, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 312), ByShape.mark43, ByShape.mark312, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 313), ByShape.mark43, ByShape.mark313, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 314), ByShape.mark43, ByShape.mark314, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 315), ByShape.mark43, ByShape.mark315, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 43), (blockIndex 316), ByShape.mark43, ByShape.mark316, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 43), (blockIndex 317), ByShape.mark43, ByShape.mark317, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 43), (blockIndex 318), ByShape.mark43, ByShape.mark318, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 43), (blockIndex 319), ByShape.mark43, ByShape.mark319, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10336
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10368


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 320), ByShape.mark43, ByShape.mark320, ByShape.template42, [
      (EN.Certificate.SharedKeys.v34168,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
      (EN.Certificate.SharedKeys.v36623,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 43), (blockIndex 321), ByShape.mark43, ByShape.mark321, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 43), (blockIndex 322), ByShape.mark43, ByShape.mark322, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 43), (blockIndex 323), ByShape.mark43, ByShape.mark323, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 43), (blockIndex 324), ByShape.mark43, ByShape.mark324, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 43), (blockIndex 325), ByShape.mark43, ByShape.mark325, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 43), (blockIndex 326), ByShape.mark43, ByShape.mark326, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 43), (blockIndex 327), ByShape.mark43, ByShape.mark327, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 43), (blockIndex 328), ByShape.mark43, ByShape.mark328, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 43), (blockIndex 329), ByShape.mark43, ByShape.mark329, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 43), (blockIndex 330), ByShape.mark43, ByShape.mark330, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 43), (blockIndex 331), ByShape.mark43, ByShape.mark331, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 43), (blockIndex 332), ByShape.mark43, ByShape.mark332, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 43), (blockIndex 333), ByShape.mark43, ByShape.mark333, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 43), (blockIndex 334), ByShape.mark43, ByShape.mark334, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 43), (blockIndex 335), ByShape.mark43, ByShape.mark335, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 43), (blockIndex 336), ByShape.mark43, ByShape.mark336, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 43), (blockIndex 337), ByShape.mark43, ByShape.mark337, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 43), (blockIndex 338), ByShape.mark43, ByShape.mark338, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 44), (blockIndex 44), ByShape.mark44, ByShape.mark44, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v25576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 44), (blockIndex 45), ByShape.mark44, ByShape.mark45, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove85),
       (EN.Certificate.SharedKeys.v25578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 44), (blockIndex 46), ByShape.mark44, ByShape.mark46, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 47), ByShape.mark44, ByShape.mark47, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 44), (blockIndex 48), ByShape.mark44, ByShape.mark48, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 49), ByShape.mark44, ByShape.mark49, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 44), (blockIndex 50), ByShape.mark44, ByShape.mark50, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 51), ByShape.mark44, ByShape.mark51, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 44), (blockIndex 52), ByShape.mark44, ByShape.mark52, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 44), (blockIndex 53), ByShape.mark44, ByShape.mark53, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 44), (blockIndex 54), ByShape.mark44, ByShape.mark54, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 55), ByShape.mark44, ByShape.mark55, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 44), (blockIndex 56), ByShape.mark44, ByShape.mark56, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10368
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10400


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 57), ByShape.mark44, ByShape.mark57, ByShape.template46, [
      (EN.Certificate.SharedKeys.v19504,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
      (EN.Certificate.SharedKeys.v27929,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 44), (blockIndex 58), ByShape.mark44, ByShape.mark58, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 59), ByShape.mark44, ByShape.mark59, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 44), (blockIndex 60), ByShape.mark44, ByShape.mark60, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 44), (blockIndex 61), ByShape.mark44, ByShape.mark61, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v28038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 44), (blockIndex 62), ByShape.mark44, ByShape.mark62, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v28040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 44), (blockIndex 63), ByShape.mark44, ByShape.mark63, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v28056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 44), (blockIndex 64), ByShape.mark44, ByShape.mark64, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 44), (blockIndex 65), ByShape.mark44, ByShape.mark65, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v28048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 44), (blockIndex 66), ByShape.mark44, ByShape.mark66, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v28062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 44), (blockIndex 67), ByShape.mark44, ByShape.mark67, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 44), (blockIndex 68), ByShape.mark44, ByShape.mark68, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v28068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 44), (blockIndex 69), ByShape.mark44, ByShape.mark69, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v28067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 44), (blockIndex 70), ByShape.mark44, ByShape.mark70, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 44), (blockIndex 71), ByShape.mark44, ByShape.mark71, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v29287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 44), (blockIndex 72), ByShape.mark44, ByShape.mark72, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v29306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 44), (blockIndex 73), ByShape.mark44, ByShape.mark73, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 44), (blockIndex 74), ByShape.mark44, ByShape.mark74, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 44), (blockIndex 75), ByShape.mark44, ByShape.mark75, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 44), (blockIndex 76), ByShape.mark44, ByShape.mark76, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 44), (blockIndex 77), ByShape.mark44, ByShape.mark77, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 44), (blockIndex 78), ByShape.mark44, ByShape.mark78, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 44), (blockIndex 79), ByShape.mark44, ByShape.mark79, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 80), ByShape.mark44, ByShape.mark80, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 81), ByShape.mark44, ByShape.mark81, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 82), ByShape.mark44, ByShape.mark82, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 83), ByShape.mark44, ByShape.mark83, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 84), ByShape.mark44, ByShape.mark84, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 85), ByShape.mark44, ByShape.mark85, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 86), ByShape.mark44, ByShape.mark86, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 87), ByShape.mark44, ByShape.mark87, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 88), ByShape.mark44, ByShape.mark88, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10400
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10432


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 89), ByShape.mark44, ByShape.mark89, ByShape.template50, [
      (EN.Certificate.SharedKeys.v07901,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 90), ByShape.mark44, ByShape.mark90, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 44), (blockIndex 91), ByShape.mark44, ByShape.mark91, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 92), ByShape.mark44, ByShape.mark92, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 44), (blockIndex 93), ByShape.mark44, ByShape.mark93, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 94), ByShape.mark44, ByShape.mark94, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 44), (blockIndex 95), ByShape.mark44, ByShape.mark95, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 44), (blockIndex 96), ByShape.mark44, ByShape.mark96, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 44), (blockIndex 97), ByShape.mark44, ByShape.mark97, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 98), ByShape.mark44, ByShape.mark98, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 44), (blockIndex 99), ByShape.mark44, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 44), (blockIndex 100), ByShape.mark44, ByShape.mark100, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 44), (blockIndex 101), ByShape.mark44, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 102), ByShape.mark44, ByShape.mark102, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 44), (blockIndex 103), ByShape.mark44, ByShape.mark103, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 44), (blockIndex 104), ByShape.mark44, ByShape.mark104, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 44), (blockIndex 105), ByShape.mark44, ByShape.mark105, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 44), (blockIndex 106), ByShape.mark44, ByShape.mark106, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 44), (blockIndex 107), ByShape.mark44, ByShape.mark107, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 44), (blockIndex 108), ByShape.mark44, ByShape.mark108, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 44), (blockIndex 109), ByShape.mark44, ByShape.mark109, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 44), (blockIndex 110), ByShape.mark44, ByShape.mark110, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 44), (blockIndex 111), ByShape.mark44, ByShape.mark111, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 44), (blockIndex 112), ByShape.mark44, ByShape.mark112, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 44), (blockIndex 113), ByShape.mark44, ByShape.mark113, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 44), (blockIndex 114), ByShape.mark44, ByShape.mark114, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 44), (blockIndex 115), ByShape.mark44, ByShape.mark115, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 44), (blockIndex 116), ByShape.mark44, ByShape.mark116, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 44), (blockIndex 117), ByShape.mark44, ByShape.mark117, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 44), (blockIndex 118), ByShape.mark44, ByShape.mark118, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 44), (blockIndex 119), ByShape.mark44, ByShape.mark119, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 44), (blockIndex 120), ByShape.mark44, ByShape.mark120, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10432
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10464


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 121), ByShape.mark44, ByShape.mark121, ByShape.template53, [
      (EN.Certificate.SharedKeys.v20533,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
      (EN.Certificate.SharedKeys.v30048,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 44), (blockIndex 122), ByShape.mark44, ByShape.mark122, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 123), ByShape.mark44, ByShape.mark123, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 124), ByShape.mark44, ByShape.mark124, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 125), ByShape.mark44, ByShape.mark125, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 126), ByShape.mark44, ByShape.mark126, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v30165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 127), ByShape.mark44, ByShape.mark127, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 128), ByShape.mark44, ByShape.mark128, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 129), ByShape.mark44, ByShape.mark129, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v30210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 130), ByShape.mark44, ByShape.mark130, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 131), ByShape.mark44, ByShape.mark131, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v30223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 44), (blockIndex 132), ByShape.mark44, ByShape.mark132, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 133), ByShape.mark44, ByShape.mark133, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 134), ByShape.mark44, ByShape.mark134, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 135), ByShape.mark44, ByShape.mark135, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 136), ByShape.mark44, ByShape.mark136, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 137), ByShape.mark44, ByShape.mark137, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 138), ByShape.mark44, ByShape.mark138, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 139), ByShape.mark44, ByShape.mark139, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 140), ByShape.mark44, ByShape.mark140, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 141), ByShape.mark44, ByShape.mark141, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 142), ByShape.mark44, ByShape.mark142, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 143), ByShape.mark44, ByShape.mark143, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 144), ByShape.mark44, ByShape.mark144, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 145), ByShape.mark44, ByShape.mark145, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v33759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 146), ByShape.mark44, ByShape.mark146, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 147), ByShape.mark44, ByShape.mark147, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 148), ByShape.mark44, ByShape.mark148, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 149), ByShape.mark44, ByShape.mark149, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v33812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 150), ByShape.mark44, ByShape.mark150, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 44), (blockIndex 151), ByShape.mark44, ByShape.mark151, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 44), (blockIndex 152), ByShape.mark44, ByShape.mark152, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v34123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10464
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0006 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10496


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 153), ByShape.mark44, ByShape.mark153, ByShape.template57, [
      (EN.Certificate.SharedKeys.v24001,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove184),
      (EN.Certificate.SharedKeys.v34134,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 44), (blockIndex 154), ByShape.mark44, ByShape.mark154, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 44), (blockIndex 155), ByShape.mark44, ByShape.mark155, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 44), (blockIndex 156), ByShape.mark44, ByShape.mark156, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 44), (blockIndex 157), ByShape.mark44, ByShape.mark157, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 44), (blockIndex 158), ByShape.mark44, ByShape.mark158, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 44), (blockIndex 159), ByShape.mark44, ByShape.mark159, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 44), (blockIndex 160), ByShape.mark44, ByShape.mark160, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 44), (blockIndex 161), ByShape.mark44, ByShape.mark161, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 162), ByShape.mark44, ByShape.mark162, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 163), ByShape.mark44, ByShape.mark163, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 164), ByShape.mark44, ByShape.mark164, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 165), ByShape.mark44, ByShape.mark165, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v34307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 166), ByShape.mark44, ByShape.mark166, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 167), ByShape.mark44, ByShape.mark167, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 168), ByShape.mark44, ByShape.mark168, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v34357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 169), ByShape.mark44, ByShape.mark169, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 170), ByShape.mark44, ByShape.mark170, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 171), ByShape.mark44, ByShape.mark171, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v34373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 44), (blockIndex 172), ByShape.mark44, ByShape.mark172, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 173), ByShape.mark44, ByShape.mark173, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 44), (blockIndex 174), ByShape.mark44, ByShape.mark174, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 175), ByShape.mark44, ByShape.mark175, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 44), (blockIndex 176), ByShape.mark44, ByShape.mark176, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 177), ByShape.mark44, ByShape.mark177, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 44), (blockIndex 178), ByShape.mark44, ByShape.mark178, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 44), (blockIndex 179), ByShape.mark44, ByShape.mark179, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 44), (blockIndex 180), ByShape.mark44, ByShape.mark180, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 181), ByShape.mark44, ByShape.mark181, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 44), (blockIndex 182), ByShape.mark44, ByShape.mark182, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 44), (blockIndex 183), ByShape.mark44, ByShape.mark183, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 44), (blockIndex 184), ByShape.mark44, ByShape.mark184, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10496
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10528


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 185), ByShape.mark44, ByShape.mark185, ByShape.template60, [
      (EN.Certificate.SharedKeys.v24852,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
      (EN.Certificate.SharedKeys.v35040,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 44), (blockIndex 186), ByShape.mark44, ByShape.mark186, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 44), (blockIndex 187), ByShape.mark44, ByShape.mark187, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 44), (blockIndex 188), ByShape.mark44, ByShape.mark188, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 44), (blockIndex 189), ByShape.mark44, ByShape.mark189, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 44), (blockIndex 190), ByShape.mark44, ByShape.mark190, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 44), (blockIndex 191), ByShape.mark44, ByShape.mark191, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 44), (blockIndex 192), ByShape.mark44, ByShape.mark192, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 44), (blockIndex 193), ByShape.mark44, ByShape.mark193, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 44), (blockIndex 194), ByShape.mark44, ByShape.mark194, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 44), (blockIndex 195), ByShape.mark44, ByShape.mark195, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 44), (blockIndex 196), ByShape.mark44, ByShape.mark196, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 44), (blockIndex 197), ByShape.mark44, ByShape.mark197, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 44), (blockIndex 198), ByShape.mark44, ByShape.mark198, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 44), (blockIndex 199), ByShape.mark44, ByShape.mark199, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 44), (blockIndex 200), ByShape.mark44, ByShape.mark200, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 44), (blockIndex 201), ByShape.mark44, ByShape.mark201, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 44), (blockIndex 202), ByShape.mark44, ByShape.mark202, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 44), (blockIndex 203), ByShape.mark44, ByShape.mark203, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 44), (blockIndex 204), ByShape.mark44, ByShape.mark204, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 44), (blockIndex 205), ByShape.mark44, ByShape.mark205, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 44), (blockIndex 206), ByShape.mark44, ByShape.mark206, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 44), (blockIndex 207), ByShape.mark44, ByShape.mark207, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 44), (blockIndex 208), ByShape.mark44, ByShape.mark208, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 44), (blockIndex 209), ByShape.mark44, ByShape.mark209, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 44), (blockIndex 210), ByShape.mark44, ByShape.mark210, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 44), (blockIndex 211), ByShape.mark44, ByShape.mark211, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 44), (blockIndex 212), ByShape.mark44, ByShape.mark212, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 44), (blockIndex 213), ByShape.mark44, ByShape.mark213, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 44), (blockIndex 214), ByShape.mark44, ByShape.mark214, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 44), (blockIndex 215), ByShape.mark44, ByShape.mark215, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 44), (blockIndex 216), ByShape.mark44, ByShape.mark216, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10528
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1056


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 211), ByShape.mark5, ByShape.mark211, ByShape.template24, [
      (EN.Certificate.SharedKeys.v13363,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 212), ByShape.mark5, ByShape.mark212, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 213), ByShape.mark5, ByShape.mark213, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 214), ByShape.mark5, ByShape.mark214, ByShape.template24, [
       (EN.Certificate.SharedKeys.v13376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 215), ByShape.mark5, ByShape.mark215, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 216), ByShape.mark5, ByShape.mark216, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 217), ByShape.mark5, ByShape.mark217, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 218), ByShape.mark5, ByShape.mark218, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 219), ByShape.mark5, ByShape.mark219, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10516,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 220), ByShape.mark5, ByShape.mark220, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 221), ByShape.mark5, ByShape.mark221, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 222), ByShape.mark5, ByShape.mark222, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 223), ByShape.mark5, ByShape.mark223, ByShape.template25, [
       (EN.Certificate.SharedKeys.v10712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 224), ByShape.mark5, ByShape.mark224, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 225), ByShape.mark5, ByShape.mark225, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 226), ByShape.mark5, ByShape.mark226, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 227), ByShape.mark5, ByShape.mark227, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 228), ByShape.mark5, ByShape.mark228, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 5), (blockIndex 229), ByShape.mark5, ByShape.mark229, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 230), ByShape.mark5, ByShape.mark230, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 231), ByShape.mark5, ByShape.mark231, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 232), ByShape.mark5, ByShape.mark232, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 5), (blockIndex 233), ByShape.mark5, ByShape.mark233, ByShape.template26, [
       (EN.Certificate.SharedKeys.v11475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 234), ByShape.mark5, ByShape.mark234, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 235), ByShape.mark5, ByShape.mark235, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 236), ByShape.mark5, ByShape.mark236, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 237), ByShape.mark5, ByShape.mark237, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 238), ByShape.mark5, ByShape.mark238, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 239), ByShape.mark5, ByShape.mark239, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 240), ByShape.mark5, ByShape.mark240, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 241), ByShape.mark5, ByShape.mark241, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 242), ByShape.mark5, ByShape.mark242, ByShape.template27, [
       (EN.Certificate.SharedKeys.v13748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1056
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10560


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 217), ByShape.mark44, ByShape.mark217, ByShape.template64, [
      (EN.Certificate.SharedKeys.v27911,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
      (EN.Certificate.SharedKeys.v35794,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 44), (blockIndex 218), ByShape.mark44, ByShape.mark218, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 44), (blockIndex 219), ByShape.mark44, ByShape.mark219, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 44), (blockIndex 220), ByShape.mark44, ByShape.mark220, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 44), (blockIndex 221), ByShape.mark44, ByShape.mark221, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 44), (blockIndex 222), ByShape.mark44, ByShape.mark222, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 44), (blockIndex 223), ByShape.mark44, ByShape.mark223, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 44), (blockIndex 224), ByShape.mark44, ByShape.mark224, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 44), (blockIndex 225), ByShape.mark44, ByShape.mark225, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 44), (blockIndex 226), ByShape.mark44, ByShape.mark226, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 44), (blockIndex 227), ByShape.mark44, ByShape.mark227, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 44), (blockIndex 228), ByShape.mark44, ByShape.mark228, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 44), (blockIndex 229), ByShape.mark44, ByShape.mark229, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 44), (blockIndex 230), ByShape.mark44, ByShape.mark230, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 44), (blockIndex 231), ByShape.mark44, ByShape.mark231, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 44), (blockIndex 232), ByShape.mark44, ByShape.mark232, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 44), (blockIndex 233), ByShape.mark44, ByShape.mark233, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 44), (blockIndex 234), ByShape.mark44, ByShape.mark234, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 44), (blockIndex 235), ByShape.mark44, ByShape.mark235, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 44), (blockIndex 236), ByShape.mark44, ByShape.mark236, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 44), (blockIndex 237), ByShape.mark44, ByShape.mark237, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 44), (blockIndex 238), ByShape.mark44, ByShape.mark238, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 44), (blockIndex 239), ByShape.mark44, ByShape.mark239, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 44), (blockIndex 240), ByShape.mark44, ByShape.mark240, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 44), (blockIndex 241), ByShape.mark44, ByShape.mark241, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 44), (blockIndex 242), ByShape.mark44, ByShape.mark242, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 44), (blockIndex 243), ByShape.mark44, ByShape.mark243, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 44), (blockIndex 244), ByShape.mark44, ByShape.mark244, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 44), (blockIndex 245), ByShape.mark44, ByShape.mark245, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 44), (blockIndex 246), ByShape.mark44, ByShape.mark246, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 44), (blockIndex 247), ByShape.mark44, ByShape.mark247, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 44), (blockIndex 248), ByShape.mark44, ByShape.mark248, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove964)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10560
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10592


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 249), ByShape.mark44, ByShape.mark249, ByShape.template67, [
      (EN.Certificate.SharedKeys.v29635,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
      (EN.Certificate.SharedKeys.v36130,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 44), (blockIndex 250), ByShape.mark44, ByShape.mark250, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 44), (blockIndex 251), ByShape.mark44, ByShape.mark251, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 44), (blockIndex 252), ByShape.mark44, ByShape.mark252, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 44), (blockIndex 253), ByShape.mark44, ByShape.mark253, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 44), (blockIndex 254), ByShape.mark44, ByShape.mark254, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 44), (blockIndex 255), ByShape.mark44, ByShape.mark255, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 44), (blockIndex 256), ByShape.mark44, ByShape.mark256, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 44), (blockIndex 257), ByShape.mark44, ByShape.mark257, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 44), (blockIndex 258), ByShape.mark44, ByShape.mark258, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 44), (blockIndex 259), ByShape.mark44, ByShape.mark259, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 44), (blockIndex 260), ByShape.mark44, ByShape.mark260, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 44), (blockIndex 261), ByShape.mark44, ByShape.mark261, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 44), (blockIndex 262), ByShape.mark44, ByShape.mark262, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 44), (blockIndex 263), ByShape.mark44, ByShape.mark263, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 44), (blockIndex 264), ByShape.mark44, ByShape.mark264, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 44), (blockIndex 265), ByShape.mark44, ByShape.mark265, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1126)]⟩,
     ⟨(blockIndex 44), (blockIndex 266), ByShape.mark44, ByShape.mark266, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 44), (blockIndex 267), ByShape.mark44, ByShape.mark267, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 44), (blockIndex 268), ByShape.mark44, ByShape.mark268, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1126)]⟩,
     ⟨(blockIndex 44), (blockIndex 269), ByShape.mark44, ByShape.mark269, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 44), (blockIndex 270), ByShape.mark44, ByShape.mark270, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 44), (blockIndex 271), ByShape.mark44, ByShape.mark271, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 44), (blockIndex 272), ByShape.mark44, ByShape.mark272, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1126)]⟩,
     ⟨(blockIndex 44), (blockIndex 273), ByShape.mark44, ByShape.mark273, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 44), (blockIndex 274), ByShape.mark44, ByShape.mark274, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 44), (blockIndex 275), ByShape.mark44, ByShape.mark275, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 44), (blockIndex 276), ByShape.mark44, ByShape.mark276, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 44), (blockIndex 277), ByShape.mark44, ByShape.mark277, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 44), (blockIndex 278), ByShape.mark44, ByShape.mark278, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 44), (blockIndex 279), ByShape.mark44, ByShape.mark279, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 44), (blockIndex 280), ByShape.mark44, ByShape.mark280, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10592
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10624


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 281), ByShape.mark44, ByShape.mark281, ByShape.template38, [
      (EN.Certificate.SharedKeys.v30061,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
      (EN.Certificate.SharedKeys.v36335,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 44), (blockIndex 282), ByShape.mark44, ByShape.mark282, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 44), (blockIndex 283), ByShape.mark44, ByShape.mark283, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 44), (blockIndex 284), ByShape.mark44, ByShape.mark284, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 44), (blockIndex 285), ByShape.mark44, ByShape.mark285, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1137)]⟩,
     ⟨(blockIndex 44), (blockIndex 286), ByShape.mark44, ByShape.mark286, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 44), (blockIndex 287), ByShape.mark44, ByShape.mark287, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 44), (blockIndex 288), ByShape.mark44, ByShape.mark288, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1137)]⟩,
     ⟨(blockIndex 44), (blockIndex 289), ByShape.mark44, ByShape.mark289, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 44), (blockIndex 290), ByShape.mark44, ByShape.mark290, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 44), (blockIndex 291), ByShape.mark44, ByShape.mark291, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 44), (blockIndex 292), ByShape.mark44, ByShape.mark292, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 44), (blockIndex 293), ByShape.mark44, ByShape.mark293, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1137)]⟩,
     ⟨(blockIndex 44), (blockIndex 294), ByShape.mark44, ByShape.mark294, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 44), (blockIndex 295), ByShape.mark44, ByShape.mark295, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 44), (blockIndex 296), ByShape.mark44, ByShape.mark296, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 44), (blockIndex 297), ByShape.mark44, ByShape.mark297, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 44), (blockIndex 298), ByShape.mark44, ByShape.mark298, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 44), (blockIndex 299), ByShape.mark44, ByShape.mark299, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 44), (blockIndex 300), ByShape.mark44, ByShape.mark300, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 44), (blockIndex 301), ByShape.mark44, ByShape.mark301, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 44), (blockIndex 302), ByShape.mark44, ByShape.mark302, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 44), (blockIndex 303), ByShape.mark44, ByShape.mark303, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 44), (blockIndex 304), ByShape.mark44, ByShape.mark304, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 44), (blockIndex 305), ByShape.mark44, ByShape.mark305, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 44), (blockIndex 306), ByShape.mark44, ByShape.mark306, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 44), (blockIndex 307), ByShape.mark44, ByShape.mark307, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 44), (blockIndex 308), ByShape.mark44, ByShape.mark308, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 44), (blockIndex 309), ByShape.mark44, ByShape.mark309, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 44), (blockIndex 310), ByShape.mark44, ByShape.mark310, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 44), (blockIndex 311), ByShape.mark44, ByShape.mark311, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 44), (blockIndex 312), ByShape.mark44, ByShape.mark312, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10624
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10656


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 313), ByShape.mark44, ByShape.mark313, ByShape.template41, [
      (EN.Certificate.SharedKeys.v33817,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
      (EN.Certificate.SharedKeys.v36567,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 44), (blockIndex 314), ByShape.mark44, ByShape.mark314, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 44), (blockIndex 315), ByShape.mark44, ByShape.mark315, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 44), (blockIndex 316), ByShape.mark44, ByShape.mark316, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 44), (blockIndex 317), ByShape.mark44, ByShape.mark317, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 44), (blockIndex 318), ByShape.mark44, ByShape.mark318, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 44), (blockIndex 319), ByShape.mark44, ByShape.mark319, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 44), (blockIndex 320), ByShape.mark44, ByShape.mark320, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 44), (blockIndex 321), ByShape.mark44, ByShape.mark321, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 44), (blockIndex 322), ByShape.mark44, ByShape.mark322, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1176)]⟩,
     ⟨(blockIndex 44), (blockIndex 323), ByShape.mark44, ByShape.mark323, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 44), (blockIndex 324), ByShape.mark44, ByShape.mark324, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1176)]⟩,
     ⟨(blockIndex 44), (blockIndex 325), ByShape.mark44, ByShape.mark325, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1176)]⟩,
     ⟨(blockIndex 44), (blockIndex 326), ByShape.mark44, ByShape.mark326, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 44), (blockIndex 327), ByShape.mark44, ByShape.mark327, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 44), (blockIndex 328), ByShape.mark44, ByShape.mark328, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 44), (blockIndex 329), ByShape.mark44, ByShape.mark329, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 44), (blockIndex 330), ByShape.mark44, ByShape.mark330, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 44), (blockIndex 331), ByShape.mark44, ByShape.mark331, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 44), (blockIndex 332), ByShape.mark44, ByShape.mark332, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 44), (blockIndex 333), ByShape.mark44, ByShape.mark333, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 44), (blockIndex 334), ByShape.mark44, ByShape.mark334, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1181)]⟩,
     ⟨(blockIndex 44), (blockIndex 335), ByShape.mark44, ByShape.mark335, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 44), (blockIndex 336), ByShape.mark44, ByShape.mark336, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1181)]⟩,
     ⟨(blockIndex 44), (blockIndex 337), ByShape.mark44, ByShape.mark337, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1181)]⟩,
     ⟨(blockIndex 44), (blockIndex 338), ByShape.mark44, ByShape.mark338, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 45), (blockIndex 45), ByShape.mark45, ByShape.mark45, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 45), (blockIndex 46), ByShape.mark45, ByShape.mark46, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 47), ByShape.mark45, ByShape.mark47, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 45), (blockIndex 48), ByShape.mark45, ByShape.mark48, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 49), ByShape.mark45, ByShape.mark49, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 45), (blockIndex 50), ByShape.mark45, ByShape.mark50, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10656
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10688


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 51), ByShape.mark45, ByShape.mark51, ByShape.template46, [
      (EN.Certificate.SharedKeys.v19485,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
      (EN.Certificate.SharedKeys.v27909,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 45), (blockIndex 52), ByShape.mark45, ByShape.mark52, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 53), ByShape.mark45, ByShape.mark53, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 45), (blockIndex 54), ByShape.mark45, ByShape.mark54, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 55), ByShape.mark45, ByShape.mark55, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 45), (blockIndex 56), ByShape.mark45, ByShape.mark56, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 57), ByShape.mark45, ByShape.mark57, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 45), (blockIndex 58), ByShape.mark45, ByShape.mark58, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 59), ByShape.mark45, ByShape.mark59, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 45), (blockIndex 60), ByShape.mark45, ByShape.mark60, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 45), (blockIndex 61), ByShape.mark45, ByShape.mark61, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 45), (blockIndex 62), ByShape.mark45, ByShape.mark62, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 45), (blockIndex 63), ByShape.mark45, ByShape.mark63, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 45), (blockIndex 64), ByShape.mark45, ByShape.mark64, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 45), (blockIndex 65), ByShape.mark45, ByShape.mark65, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v28051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 45), (blockIndex 66), ByShape.mark45, ByShape.mark66, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 45), (blockIndex 67), ByShape.mark45, ByShape.mark67, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 45), (blockIndex 68), ByShape.mark45, ByShape.mark68, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 45), (blockIndex 69), ByShape.mark45, ByShape.mark69, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 45), (blockIndex 70), ByShape.mark45, ByShape.mark70, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 45), (blockIndex 71), ByShape.mark45, ByShape.mark71, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 45), (blockIndex 72), ByShape.mark45, ByShape.mark72, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 45), (blockIndex 73), ByShape.mark45, ByShape.mark73, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 45), (blockIndex 74), ByShape.mark45, ByShape.mark74, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 45), (blockIndex 75), ByShape.mark45, ByShape.mark75, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 45), (blockIndex 76), ByShape.mark45, ByShape.mark76, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 45), (blockIndex 77), ByShape.mark45, ByShape.mark77, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 45), (blockIndex 78), ByShape.mark45, ByShape.mark78, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 45), (blockIndex 79), ByShape.mark45, ByShape.mark79, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 80), ByShape.mark45, ByShape.mark80, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 81), ByShape.mark45, ByShape.mark81, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 82), ByShape.mark45, ByShape.mark82, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10688
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10720


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 83), ByShape.mark45, ByShape.mark83, ByShape.template49, [
      (EN.Certificate.SharedKeys.v20624,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
      (EN.Certificate.SharedKeys.v29603,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 84), ByShape.mark45, ByShape.mark84, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 85), ByShape.mark45, ByShape.mark85, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 86), ByShape.mark45, ByShape.mark86, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 87), ByShape.mark45, ByShape.mark87, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 88), ByShape.mark45, ByShape.mark88, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 89), ByShape.mark45, ByShape.mark89, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 90), ByShape.mark45, ByShape.mark90, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 45), (blockIndex 91), ByShape.mark45, ByShape.mark91, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 92), ByShape.mark45, ByShape.mark92, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 45), (blockIndex 93), ByShape.mark45, ByShape.mark93, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 94), ByShape.mark45, ByShape.mark94, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 45), (blockIndex 95), ByShape.mark45, ByShape.mark95, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 96), ByShape.mark45, ByShape.mark96, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 45), (blockIndex 97), ByShape.mark45, ByShape.mark97, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 98), ByShape.mark45, ByShape.mark98, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 45), (blockIndex 99), ByShape.mark45, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 100), ByShape.mark45, ByShape.mark100, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 45), (blockIndex 101), ByShape.mark45, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 102), ByShape.mark45, ByShape.mark102, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 45), (blockIndex 103), ByShape.mark45, ByShape.mark103, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 45), (blockIndex 104), ByShape.mark45, ByShape.mark104, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 45), (blockIndex 105), ByShape.mark45, ByShape.mark105, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 45), (blockIndex 106), ByShape.mark45, ByShape.mark106, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 45), (blockIndex 107), ByShape.mark45, ByShape.mark107, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 45), (blockIndex 108), ByShape.mark45, ByShape.mark108, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 45), (blockIndex 109), ByShape.mark45, ByShape.mark109, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 45), (blockIndex 110), ByShape.mark45, ByShape.mark110, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 45), (blockIndex 111), ByShape.mark45, ByShape.mark111, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 45), (blockIndex 112), ByShape.mark45, ByShape.mark112, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 45), (blockIndex 113), ByShape.mark45, ByShape.mark113, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 45), (blockIndex 114), ByShape.mark45, ByShape.mark114, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20541,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10720
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10752


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 115), ByShape.mark45, ByShape.mark115, ByShape.template53, [
      (EN.Certificate.SharedKeys.v20537,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
      (EN.Certificate.SharedKeys.v30041,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 45), (blockIndex 116), ByShape.mark45, ByShape.mark116, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 45), (blockIndex 117), ByShape.mark45, ByShape.mark117, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 45), (blockIndex 118), ByShape.mark45, ByShape.mark118, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 45), (blockIndex 119), ByShape.mark45, ByShape.mark119, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 45), (blockIndex 120), ByShape.mark45, ByShape.mark120, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 45), (blockIndex 121), ByShape.mark45, ByShape.mark121, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 45), (blockIndex 122), ByShape.mark45, ByShape.mark122, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 123), ByShape.mark45, ByShape.mark123, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 124), ByShape.mark45, ByShape.mark124, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 125), ByShape.mark45, ByShape.mark125, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 126), ByShape.mark45, ByShape.mark126, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 127), ByShape.mark45, ByShape.mark127, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 128), ByShape.mark45, ByShape.mark128, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 129), ByShape.mark45, ByShape.mark129, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 130), ByShape.mark45, ByShape.mark130, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 131), ByShape.mark45, ByShape.mark131, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 45), (blockIndex 132), ByShape.mark45, ByShape.mark132, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 45), (blockIndex 133), ByShape.mark45, ByShape.mark133, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 45), (blockIndex 134), ByShape.mark45, ByShape.mark134, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 45), (blockIndex 135), ByShape.mark45, ByShape.mark135, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 45), (blockIndex 136), ByShape.mark45, ByShape.mark136, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 45), (blockIndex 137), ByShape.mark45, ByShape.mark137, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 45), (blockIndex 138), ByShape.mark45, ByShape.mark138, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 45), (blockIndex 139), ByShape.mark45, ByShape.mark139, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 45), (blockIndex 140), ByShape.mark45, ByShape.mark140, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 45), (blockIndex 141), ByShape.mark45, ByShape.mark141, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 45), (blockIndex 142), ByShape.mark45, ByShape.mark142, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 45), (blockIndex 143), ByShape.mark45, ByShape.mark143, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 45), (blockIndex 144), ByShape.mark45, ByShape.mark144, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 45), (blockIndex 145), ByShape.mark45, ByShape.mark145, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 45), (blockIndex 146), ByShape.mark45, ByShape.mark146, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10752
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10784


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 147), ByShape.mark45, ByShape.mark147, ByShape.template56, [
      (EN.Certificate.SharedKeys.v23907,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
      (EN.Certificate.SharedKeys.v33820,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 45), (blockIndex 148), ByShape.mark45, ByShape.mark148, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 45), (blockIndex 149), ByShape.mark45, ByShape.mark149, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 45), (blockIndex 150), ByShape.mark45, ByShape.mark150, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 45), (blockIndex 151), ByShape.mark45, ByShape.mark151, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 152), ByShape.mark45, ByShape.mark152, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 153), ByShape.mark45, ByShape.mark153, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 154), ByShape.mark45, ByShape.mark154, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 155), ByShape.mark45, ByShape.mark155, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 156), ByShape.mark45, ByShape.mark156, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 157), ByShape.mark45, ByShape.mark157, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 158), ByShape.mark45, ByShape.mark158, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 159), ByShape.mark45, ByShape.mark159, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 160), ByShape.mark45, ByShape.mark160, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 45), (blockIndex 161), ByShape.mark45, ByShape.mark161, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 162), ByShape.mark45, ByShape.mark162, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 163), ByShape.mark45, ByShape.mark163, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 164), ByShape.mark45, ByShape.mark164, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 165), ByShape.mark45, ByShape.mark165, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 166), ByShape.mark45, ByShape.mark166, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 167), ByShape.mark45, ByShape.mark167, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 168), ByShape.mark45, ByShape.mark168, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 169), ByShape.mark45, ByShape.mark169, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 170), ByShape.mark45, ByShape.mark170, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 171), ByShape.mark45, ByShape.mark171, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 45), (blockIndex 172), ByShape.mark45, ByShape.mark172, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 45), (blockIndex 173), ByShape.mark45, ByShape.mark173, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 45), (blockIndex 174), ByShape.mark45, ByShape.mark174, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 45), (blockIndex 175), ByShape.mark45, ByShape.mark175, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 45), (blockIndex 176), ByShape.mark45, ByShape.mark176, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 45), (blockIndex 177), ByShape.mark45, ByShape.mark177, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 45), (blockIndex 178), ByShape.mark45, ByShape.mark178, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10784
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10816


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 179), ByShape.mark45, ByShape.mark179, ByShape.template60, [
      (EN.Certificate.SharedKeys.v24819,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
      (EN.Certificate.SharedKeys.v35031,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 45), (blockIndex 180), ByShape.mark45, ByShape.mark180, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 45), (blockIndex 181), ByShape.mark45, ByShape.mark181, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 45), (blockIndex 182), ByShape.mark45, ByShape.mark182, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 45), (blockIndex 183), ByShape.mark45, ByShape.mark183, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 45), (blockIndex 184), ByShape.mark45, ByShape.mark184, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 45), (blockIndex 185), ByShape.mark45, ByShape.mark185, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 45), (blockIndex 186), ByShape.mark45, ByShape.mark186, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 45), (blockIndex 187), ByShape.mark45, ByShape.mark187, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 45), (blockIndex 188), ByShape.mark45, ByShape.mark188, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 45), (blockIndex 189), ByShape.mark45, ByShape.mark189, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 45), (blockIndex 190), ByShape.mark45, ByShape.mark190, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 45), (blockIndex 191), ByShape.mark45, ByShape.mark191, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 45), (blockIndex 192), ByShape.mark45, ByShape.mark192, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 45), (blockIndex 193), ByShape.mark45, ByShape.mark193, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 45), (blockIndex 194), ByShape.mark45, ByShape.mark194, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 45), (blockIndex 195), ByShape.mark45, ByShape.mark195, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 45), (blockIndex 196), ByShape.mark45, ByShape.mark196, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 45), (blockIndex 197), ByShape.mark45, ByShape.mark197, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 45), (blockIndex 198), ByShape.mark45, ByShape.mark198, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 45), (blockIndex 199), ByShape.mark45, ByShape.mark199, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 45), (blockIndex 200), ByShape.mark45, ByShape.mark200, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 45), (blockIndex 201), ByShape.mark45, ByShape.mark201, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 45), (blockIndex 202), ByShape.mark45, ByShape.mark202, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 45), (blockIndex 203), ByShape.mark45, ByShape.mark203, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 45), (blockIndex 204), ByShape.mark45, ByShape.mark204, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 45), (blockIndex 205), ByShape.mark45, ByShape.mark205, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 45), (blockIndex 206), ByShape.mark45, ByShape.mark206, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 45), (blockIndex 207), ByShape.mark45, ByShape.mark207, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 45), (blockIndex 208), ByShape.mark45, ByShape.mark208, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 45), (blockIndex 209), ByShape.mark45, ByShape.mark209, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 45), (blockIndex 210), ByShape.mark45, ByShape.mark210, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10816
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10848


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 211), ByShape.mark45, ByShape.mark211, ByShape.template63, [
      (EN.Certificate.SharedKeys.v25578,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
      (EN.Certificate.SharedKeys.v35450,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 45), (blockIndex 212), ByShape.mark45, ByShape.mark212, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 45), (blockIndex 213), ByShape.mark45, ByShape.mark213, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 45), (blockIndex 214), ByShape.mark45, ByShape.mark214, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 45), (blockIndex 215), ByShape.mark45, ByShape.mark215, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 45), (blockIndex 216), ByShape.mark45, ByShape.mark216, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 45), (blockIndex 217), ByShape.mark45, ByShape.mark217, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 45), (blockIndex 218), ByShape.mark45, ByShape.mark218, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 45), (blockIndex 219), ByShape.mark45, ByShape.mark219, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 45), (blockIndex 220), ByShape.mark45, ByShape.mark220, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 45), (blockIndex 221), ByShape.mark45, ByShape.mark221, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 45), (blockIndex 222), ByShape.mark45, ByShape.mark222, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 45), (blockIndex 223), ByShape.mark45, ByShape.mark223, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 45), (blockIndex 224), ByShape.mark45, ByShape.mark224, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 45), (blockIndex 225), ByShape.mark45, ByShape.mark225, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 45), (blockIndex 226), ByShape.mark45, ByShape.mark226, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 45), (blockIndex 227), ByShape.mark45, ByShape.mark227, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 45), (blockIndex 228), ByShape.mark45, ByShape.mark228, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 45), (blockIndex 229), ByShape.mark45, ByShape.mark229, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 45), (blockIndex 230), ByShape.mark45, ByShape.mark230, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 45), (blockIndex 231), ByShape.mark45, ByShape.mark231, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 45), (blockIndex 232), ByShape.mark45, ByShape.mark232, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 45), (blockIndex 233), ByShape.mark45, ByShape.mark233, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 45), (blockIndex 234), ByShape.mark45, ByShape.mark234, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 45), (blockIndex 235), ByShape.mark45, ByShape.mark235, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 45), (blockIndex 236), ByShape.mark45, ByShape.mark236, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 45), (blockIndex 237), ByShape.mark45, ByShape.mark237, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 45), (blockIndex 238), ByShape.mark45, ByShape.mark238, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 45), (blockIndex 239), ByShape.mark45, ByShape.mark239, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 45), (blockIndex 240), ByShape.mark45, ByShape.mark240, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 45), (blockIndex 241), ByShape.mark45, ByShape.mark241, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 45), (blockIndex 242), ByShape.mark45, ByShape.mark242, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10848
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1088


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 243), ByShape.mark5, ByShape.mark243, ByShape.template27, [
      (EN.Certificate.SharedKeys.v13814,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 244), ByShape.mark5, ByShape.mark244, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 245), ByShape.mark5, ByShape.mark245, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 246), ByShape.mark5, ByShape.mark246, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 247), ByShape.mark5, ByShape.mark247, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 248), ByShape.mark5, ByShape.mark248, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 249), ByShape.mark5, ByShape.mark249, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 250), ByShape.mark5, ByShape.mark250, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 251), ByShape.mark5, ByShape.mark251, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 252), ByShape.mark5, ByShape.mark252, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 253), ByShape.mark5, ByShape.mark253, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 254), ByShape.mark5, ByShape.mark254, ByShape.template28, [
       (EN.Certificate.SharedKeys.v14321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 255), ByShape.mark5, ByShape.mark255, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 256), ByShape.mark5, ByShape.mark256, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 257), ByShape.mark5, ByShape.mark257, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 258), ByShape.mark5, ByShape.mark258, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 259), ByShape.mark5, ByShape.mark259, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 260), ByShape.mark5, ByShape.mark260, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 261), ByShape.mark5, ByShape.mark261, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 262), ByShape.mark5, ByShape.mark262, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 263), ByShape.mark5, ByShape.mark263, ByShape.template29, [
       (EN.Certificate.SharedKeys.v13526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 264), ByShape.mark5, ByShape.mark264, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 265), ByShape.mark5, ByShape.mark265, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 266), ByShape.mark5, ByShape.mark266, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 5), (blockIndex 267), ByShape.mark5, ByShape.mark267, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 5), (blockIndex 268), ByShape.mark5, ByShape.mark268, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 5), (blockIndex 269), ByShape.mark5, ByShape.mark269, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 270), ByShape.mark5, ByShape.mark270, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 5), (blockIndex 271), ByShape.mark5, ByShape.mark271, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 5), (blockIndex 272), ByShape.mark5, ByShape.mark272, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 5), (blockIndex 273), ByShape.mark5, ByShape.mark273, ByShape.template30, [
       (EN.Certificate.SharedKeys.v14639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 5), (blockIndex 274), ByShape.mark5, ByShape.mark274, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1088
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10880


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 243), ByShape.mark45, ByShape.mark243, ByShape.template66, [
      (EN.Certificate.SharedKeys.v29345,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
      (EN.Certificate.SharedKeys.v36092,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 45), (blockIndex 244), ByShape.mark45, ByShape.mark244, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 45), (blockIndex 245), ByShape.mark45, ByShape.mark245, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 45), (blockIndex 246), ByShape.mark45, ByShape.mark246, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 45), (blockIndex 247), ByShape.mark45, ByShape.mark247, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 45), (blockIndex 248), ByShape.mark45, ByShape.mark248, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 45), (blockIndex 249), ByShape.mark45, ByShape.mark249, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 45), (blockIndex 250), ByShape.mark45, ByShape.mark250, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 45), (blockIndex 251), ByShape.mark45, ByShape.mark251, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 45), (blockIndex 252), ByShape.mark45, ByShape.mark252, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 45), (blockIndex 253), ByShape.mark45, ByShape.mark253, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 45), (blockIndex 254), ByShape.mark45, ByShape.mark254, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 45), (blockIndex 255), ByShape.mark45, ByShape.mark255, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 45), (blockIndex 256), ByShape.mark45, ByShape.mark256, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 45), (blockIndex 257), ByShape.mark45, ByShape.mark257, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 45), (blockIndex 258), ByShape.mark45, ByShape.mark258, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 45), (blockIndex 259), ByShape.mark45, ByShape.mark259, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 45), (blockIndex 260), ByShape.mark45, ByShape.mark260, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 45), (blockIndex 261), ByShape.mark45, ByShape.mark261, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 45), (blockIndex 262), ByShape.mark45, ByShape.mark262, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 45), (blockIndex 263), ByShape.mark45, ByShape.mark263, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 45), (blockIndex 264), ByShape.mark45, ByShape.mark264, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 45), (blockIndex 265), ByShape.mark45, ByShape.mark265, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 45), (blockIndex 266), ByShape.mark45, ByShape.mark266, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 45), (blockIndex 267), ByShape.mark45, ByShape.mark267, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 45), (blockIndex 268), ByShape.mark45, ByShape.mark268, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 45), (blockIndex 269), ByShape.mark45, ByShape.mark269, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 45), (blockIndex 270), ByShape.mark45, ByShape.mark270, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 45), (blockIndex 271), ByShape.mark45, ByShape.mark271, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 45), (blockIndex 272), ByShape.mark45, ByShape.mark272, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 45), (blockIndex 273), ByShape.mark45, ByShape.mark273, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 45), (blockIndex 274), ByShape.mark45, ByShape.mark274, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10880
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10912


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 275), ByShape.mark45, ByShape.mark275, ByShape.template38, [
      (EN.Certificate.SharedKeys.v30050,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
      (EN.Certificate.SharedKeys.v36308,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 45), (blockIndex 276), ByShape.mark45, ByShape.mark276, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 45), (blockIndex 277), ByShape.mark45, ByShape.mark277, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 45), (blockIndex 278), ByShape.mark45, ByShape.mark278, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 45), (blockIndex 279), ByShape.mark45, ByShape.mark279, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 45), (blockIndex 280), ByShape.mark45, ByShape.mark280, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 45), (blockIndex 281), ByShape.mark45, ByShape.mark281, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 45), (blockIndex 282), ByShape.mark45, ByShape.mark282, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 45), (blockIndex 283), ByShape.mark45, ByShape.mark283, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 45), (blockIndex 284), ByShape.mark45, ByShape.mark284, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 45), (blockIndex 285), ByShape.mark45, ByShape.mark285, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 45), (blockIndex 286), ByShape.mark45, ByShape.mark286, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 45), (blockIndex 287), ByShape.mark45, ByShape.mark287, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 45), (blockIndex 288), ByShape.mark45, ByShape.mark288, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 45), (blockIndex 289), ByShape.mark45, ByShape.mark289, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 45), (blockIndex 290), ByShape.mark45, ByShape.mark290, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 45), (blockIndex 291), ByShape.mark45, ByShape.mark291, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 45), (blockIndex 292), ByShape.mark45, ByShape.mark292, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 45), (blockIndex 293), ByShape.mark45, ByShape.mark293, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 45), (blockIndex 294), ByShape.mark45, ByShape.mark294, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 45), (blockIndex 295), ByShape.mark45, ByShape.mark295, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 296), ByShape.mark45, ByShape.mark296, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 297), ByShape.mark45, ByShape.mark297, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 298), ByShape.mark45, ByShape.mark298, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 299), ByShape.mark45, ByShape.mark299, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 300), ByShape.mark45, ByShape.mark300, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 301), ByShape.mark45, ByShape.mark301, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 302), ByShape.mark45, ByShape.mark302, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 303), ByShape.mark45, ByShape.mark303, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 304), ByShape.mark45, ByShape.mark304, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 45), (blockIndex 305), ByShape.mark45, ByShape.mark305, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 306), ByShape.mark45, ByShape.mark306, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10912
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10944


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 307), ByShape.mark45, ByShape.mark307, ByShape.template41, [
      (EN.Certificate.SharedKeys.v33785,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
      (EN.Certificate.SharedKeys.v36552,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 308), ByShape.mark45, ByShape.mark308, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 309), ByShape.mark45, ByShape.mark309, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 310), ByShape.mark45, ByShape.mark310, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 311), ByShape.mark45, ByShape.mark311, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 312), ByShape.mark45, ByShape.mark312, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 313), ByShape.mark45, ByShape.mark313, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 314), ByShape.mark45, ByShape.mark314, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 315), ByShape.mark45, ByShape.mark315, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 45), (blockIndex 316), ByShape.mark45, ByShape.mark316, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 45), (blockIndex 317), ByShape.mark45, ByShape.mark317, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 45), (blockIndex 318), ByShape.mark45, ByShape.mark318, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 45), (blockIndex 319), ByShape.mark45, ByShape.mark319, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 45), (blockIndex 320), ByShape.mark45, ByShape.mark320, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 45), (blockIndex 321), ByShape.mark45, ByShape.mark321, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 45), (blockIndex 322), ByShape.mark45, ByShape.mark322, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 45), (blockIndex 323), ByShape.mark45, ByShape.mark323, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 45), (blockIndex 324), ByShape.mark45, ByShape.mark324, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 45), (blockIndex 325), ByShape.mark45, ByShape.mark325, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 45), (blockIndex 326), ByShape.mark45, ByShape.mark326, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 45), (blockIndex 327), ByShape.mark45, ByShape.mark327, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 45), (blockIndex 328), ByShape.mark45, ByShape.mark328, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 45), (blockIndex 329), ByShape.mark45, ByShape.mark329, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 45), (blockIndex 330), ByShape.mark45, ByShape.mark330, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 45), (blockIndex 331), ByShape.mark45, ByShape.mark331, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 45), (blockIndex 332), ByShape.mark45, ByShape.mark332, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 45), (blockIndex 333), ByShape.mark45, ByShape.mark333, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 45), (blockIndex 334), ByShape.mark45, ByShape.mark334, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 45), (blockIndex 335), ByShape.mark45, ByShape.mark335, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 45), (blockIndex 336), ByShape.mark45, ByShape.mark336, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 45), (blockIndex 337), ByShape.mark45, ByShape.mark337, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 45), (blockIndex 338), ByShape.mark45, ByShape.mark338, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10944
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives10976


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 46), (blockIndex 48), ByShape.mark46, ByShape.mark48, ByShape.template69, [
      (EN.Certificate.SharedKeys.v02813,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 46), (blockIndex 49), ByShape.mark46, ByShape.mark49, ByShape.template70, [
       (EN.Certificate.SharedKeys.v06437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 47), (blockIndex 48), ByShape.mark47, ByShape.mark48, ByShape.template71, [
       (EN.Certificate.SharedKeys.v06437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 47), (blockIndex 49), ByShape.mark47, ByShape.mark49, ByShape.template72, [
       (EN.Certificate.SharedKeys.v16583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v25196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 50), (blockIndex 52), ByShape.mark50, ByShape.mark52, ByShape.template69, [
       (EN.Certificate.SharedKeys.v02952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 50), (blockIndex 53), ByShape.mark50, ByShape.mark53, ByShape.template70, [
       (EN.Certificate.SharedKeys.v06626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 51), (blockIndex 52), ByShape.mark51, ByShape.mark52, ByShape.template71, [
       (EN.Certificate.SharedKeys.v06626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 51), (blockIndex 53), ByShape.mark51, ByShape.mark53, ByShape.template72, [
       (EN.Certificate.SharedKeys.v16611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v25229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 56), (blockIndex 58), ByShape.mark56, ByShape.mark58, ByShape.template69, [
       (EN.Certificate.SharedKeys.v03083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 56), (blockIndex 59), ByShape.mark56, ByShape.mark59, ByShape.template70, [
       (EN.Certificate.SharedKeys.v06549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 56), (blockIndex 60), ByShape.mark56, ByShape.mark60, ByShape.template70, [
       (EN.Certificate.SharedKeys.v06584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 57), (blockIndex 58), ByShape.mark57, ByShape.mark58, ByShape.template71, [
       (EN.Certificate.SharedKeys.v06549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 57), (blockIndex 59), ByShape.mark57, ByShape.mark59, ByShape.template72, [
       (EN.Certificate.SharedKeys.v16599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v25222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 57), (blockIndex 60), ByShape.mark57, ByShape.mark60, ByShape.template72, [
       (EN.Certificate.SharedKeys.v16605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v25209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), ByShape.mark61, ByShape.mark62, ByShape.template73, [
       (EN.Certificate.SharedKeys.v17593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v25529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), ByShape.mark63, ByShape.mark64, ByShape.template73, [
       (EN.Certificate.SharedKeys.v17606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v25558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 67), (blockIndex 68), ByShape.mark67, ByShape.mark68, ByShape.template73, [
       (EN.Certificate.SharedKeys.v17621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v25581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 67), (blockIndex 69), ByShape.mark67, ByShape.mark69, ByShape.template73, [
       (EN.Certificate.SharedKeys.v17621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 70), (blockIndex 70), ByShape.mark70, ByShape.mark70, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 71), ByShape.mark70, ByShape.mark71, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 72), ByShape.mark70, ByShape.mark72, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 73), ByShape.mark70, ByShape.mark73, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 74), ByShape.mark70, ByShape.mark74, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 75), ByShape.mark70, ByShape.mark75, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 76), ByShape.mark70, ByShape.mark76, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 70), (blockIndex 77), ByShape.mark70, ByShape.mark77, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 78), ByShape.mark70, ByShape.mark78, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 70), (blockIndex 79), ByShape.mark70, ByShape.mark79, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 70), (blockIndex 80), ByShape.mark70, ByShape.mark80, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 70), (blockIndex 81), ByShape.mark70, ByShape.mark81, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 70), (blockIndex 82), ByShape.mark70, ByShape.mark82, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 70), (blockIndex 83), ByShape.mark70, ByShape.mark83, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives10976
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11008


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 84), ByShape.mark70, ByShape.mark84, ByShape.template75, [
      (EN.Certificate.SharedKeys.v21259,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
      (EN.Certificate.SharedKeys.v31852,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 70), (blockIndex 85), ByShape.mark70, ByShape.mark85, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 70), (blockIndex 86), ByShape.mark70, ByShape.mark86, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 70), (blockIndex 87), ByShape.mark70, ByShape.mark87, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 70), (blockIndex 88), ByShape.mark70, ByShape.mark88, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 70), (blockIndex 89), ByShape.mark70, ByShape.mark89, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 70), (blockIndex 90), ByShape.mark70, ByShape.mark90, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 70), (blockIndex 91), ByShape.mark70, ByShape.mark91, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 70), (blockIndex 92), ByShape.mark70, ByShape.mark92, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 70), (blockIndex 93), ByShape.mark70, ByShape.mark93, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 70), (blockIndex 94), ByShape.mark70, ByShape.mark94, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 70), (blockIndex 95), ByShape.mark70, ByShape.mark95, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 70), (blockIndex 96), ByShape.mark70, ByShape.mark96, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 70), (blockIndex 97), ByShape.mark70, ByShape.mark97, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 70), (blockIndex 98), ByShape.mark70, ByShape.mark98, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 70), (blockIndex 99), ByShape.mark70, ByShape.mark99, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 70), (blockIndex 100), ByShape.mark70, ByShape.mark100, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 70), (blockIndex 101), ByShape.mark70, ByShape.mark101, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 70), (blockIndex 102), ByShape.mark70, ByShape.mark102, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 70), (blockIndex 103), ByShape.mark70, ByShape.mark103, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 70), (blockIndex 104), ByShape.mark70, ByShape.mark104, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 105), ByShape.mark70, ByShape.mark105, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 106), ByShape.mark70, ByShape.mark106, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 107), ByShape.mark70, ByShape.mark107, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 108), ByShape.mark70, ByShape.mark108, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 109), ByShape.mark70, ByShape.mark109, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 110), ByShape.mark70, ByShape.mark110, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 111), ByShape.mark70, ByShape.mark111, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 112), ByShape.mark70, ByShape.mark112, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 113), ByShape.mark70, ByShape.mark113, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 114), ByShape.mark70, ByShape.mark114, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 115), ByShape.mark70, ByShape.mark115, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11008
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11040


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 116), ByShape.mark70, ByShape.mark116, ByShape.template79, [
      (EN.Certificate.SharedKeys.v27343,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
      (EN.Certificate.SharedKeys.v37323,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 117), ByShape.mark70, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 118), ByShape.mark70, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 119), ByShape.mark70, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 120), ByShape.mark70, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 121), ByShape.mark70, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 122), ByShape.mark70, ByShape.mark122, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 123), ByShape.mark70, ByShape.mark123, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 124), ByShape.mark70, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 125), ByShape.mark70, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 126), ByShape.mark70, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 70), (blockIndex 127), ByShape.mark70, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 70), (blockIndex 128), ByShape.mark70, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 70), (blockIndex 129), ByShape.mark70, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 130), ByShape.mark70, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 70), (blockIndex 131), ByShape.mark70, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 132), ByShape.mark70, ByShape.mark132, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 70), (blockIndex 133), ByShape.mark70, ByShape.mark133, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 70), (blockIndex 134), ByShape.mark70, ByShape.mark134, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 70), (blockIndex 135), ByShape.mark70, ByShape.mark135, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 70), (blockIndex 136), ByShape.mark70, ByShape.mark136, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 70), (blockIndex 137), ByShape.mark70, ByShape.mark137, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 70), (blockIndex 138), ByShape.mark70, ByShape.mark138, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 70), (blockIndex 139), ByShape.mark70, ByShape.mark139, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 70), (blockIndex 140), ByShape.mark70, ByShape.mark140, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 70), (blockIndex 141), ByShape.mark70, ByShape.mark141, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 70), (blockIndex 142), ByShape.mark70, ByShape.mark142, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 70), (blockIndex 143), ByShape.mark70, ByShape.mark143, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 70), (blockIndex 144), ByShape.mark70, ByShape.mark144, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 70), (blockIndex 145), ByShape.mark70, ByShape.mark145, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v39034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 70), (blockIndex 146), ByShape.mark70, ByShape.mark146, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 70), (blockIndex 147), ByShape.mark70, ByShape.mark147, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11040
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11072


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 148), ByShape.mark70, ByShape.mark148, ByShape.template82, [
      (EN.Certificate.SharedKeys.v31705,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
      (EN.Certificate.SharedKeys.v39042,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 70), (blockIndex 149), ByShape.mark70, ByShape.mark149, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v39040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 70), (blockIndex 150), ByShape.mark70, ByShape.mark150, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 70), (blockIndex 151), ByShape.mark70, ByShape.mark151, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 152), ByShape.mark70, ByShape.mark152, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 153), ByShape.mark70, ByShape.mark153, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 154), ByShape.mark70, ByShape.mark154, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 155), ByShape.mark70, ByShape.mark155, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 156), ByShape.mark70, ByShape.mark156, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 157), ByShape.mark70, ByShape.mark157, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 158), ByShape.mark70, ByShape.mark158, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 159), ByShape.mark70, ByShape.mark159, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 160), ByShape.mark70, ByShape.mark160, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 70), (blockIndex 161), ByShape.mark70, ByShape.mark161, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 70), (blockIndex 162), ByShape.mark70, ByShape.mark162, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 70), (blockIndex 163), ByShape.mark70, ByShape.mark163, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 70), (blockIndex 164), ByShape.mark70, ByShape.mark164, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 70), (blockIndex 165), ByShape.mark70, ByShape.mark165, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 70), (blockIndex 166), ByShape.mark70, ByShape.mark166, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 70), (blockIndex 167), ByShape.mark70, ByShape.mark167, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 70), (blockIndex 168), ByShape.mark70, ByShape.mark168, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 70), (blockIndex 169), ByShape.mark70, ByShape.mark169, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 70), (blockIndex 170), ByShape.mark70, ByShape.mark170, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 70), (blockIndex 171), ByShape.mark70, ByShape.mark171, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 70), (blockIndex 172), ByShape.mark70, ByShape.mark172, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 70), (blockIndex 173), ByShape.mark70, ByShape.mark173, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 70), (blockIndex 174), ByShape.mark70, ByShape.mark174, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 70), (blockIndex 175), ByShape.mark70, ByShape.mark175, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 70), (blockIndex 176), ByShape.mark70, ByShape.mark176, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 70), (blockIndex 177), ByShape.mark70, ByShape.mark177, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 70), (blockIndex 178), ByShape.mark70, ByShape.mark178, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 70), (blockIndex 179), ByShape.mark70, ByShape.mark179, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11072
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11104


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 180), ByShape.mark70, ByShape.mark180, ByShape.template85, [
      (EN.Certificate.SharedKeys.v10222,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 70), (blockIndex 181), ByShape.mark70, ByShape.mark181, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 70), (blockIndex 182), ByShape.mark70, ByShape.mark182, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 70), (blockIndex 183), ByShape.mark70, ByShape.mark183, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 70), (blockIndex 184), ByShape.mark70, ByShape.mark184, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 70), (blockIndex 185), ByShape.mark70, ByShape.mark185, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 70), (blockIndex 186), ByShape.mark70, ByShape.mark186, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 70), (blockIndex 187), ByShape.mark70, ByShape.mark187, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 188), ByShape.mark70, ByShape.mark188, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 189), ByShape.mark70, ByShape.mark189, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 190), ByShape.mark70, ByShape.mark190, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 191), ByShape.mark70, ByShape.mark191, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 192), ByShape.mark70, ByShape.mark192, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 193), ByShape.mark70, ByShape.mark193, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 194), ByShape.mark70, ByShape.mark194, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 195), ByShape.mark70, ByShape.mark195, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 196), ByShape.mark70, ByShape.mark196, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 197), ByShape.mark70, ByShape.mark197, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 198), ByShape.mark70, ByShape.mark198, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 199), ByShape.mark70, ByShape.mark199, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 200), ByShape.mark70, ByShape.mark200, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 201), ByShape.mark70, ByShape.mark201, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 202), ByShape.mark70, ByShape.mark202, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 203), ByShape.mark70, ByShape.mark203, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 204), ByShape.mark70, ByShape.mark204, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 205), ByShape.mark70, ByShape.mark205, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 206), ByShape.mark70, ByShape.mark206, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 207), ByShape.mark70, ByShape.mark207, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 208), ByShape.mark70, ByShape.mark208, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 209), ByShape.mark70, ByShape.mark209, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v39046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 210), ByShape.mark70, ByShape.mark210, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 211), ByShape.mark70, ByShape.mark211, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11104
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11136


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 212), ByShape.mark70, ByShape.mark212, ByShape.template89, [
      (EN.Certificate.SharedKeys.v31717,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove299),
      (EN.Certificate.SharedKeys.v39052,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 213), ByShape.mark70, ByShape.mark213, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 214), ByShape.mark70, ByShape.mark214, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 215), ByShape.mark70, ByShape.mark215, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 70), (blockIndex 216), ByShape.mark70, ByShape.mark216, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 70), (blockIndex 217), ByShape.mark70, ByShape.mark217, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 70), (blockIndex 218), ByShape.mark70, ByShape.mark218, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 70), (blockIndex 219), ByShape.mark70, ByShape.mark219, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 70), (blockIndex 220), ByShape.mark70, ByShape.mark220, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 70), (blockIndex 221), ByShape.mark70, ByShape.mark221, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 70), (blockIndex 222), ByShape.mark70, ByShape.mark222, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 70), (blockIndex 223), ByShape.mark70, ByShape.mark223, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 70), (blockIndex 224), ByShape.mark70, ByShape.mark224, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 225), ByShape.mark70, ByShape.mark225, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 226), ByShape.mark70, ByShape.mark226, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 227), ByShape.mark70, ByShape.mark227, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 228), ByShape.mark70, ByShape.mark228, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 229), ByShape.mark70, ByShape.mark229, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 230), ByShape.mark70, ByShape.mark230, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 231), ByShape.mark70, ByShape.mark231, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 232), ByShape.mark70, ByShape.mark232, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 233), ByShape.mark70, ByShape.mark233, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 70), (blockIndex 234), ByShape.mark70, ByShape.mark234, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 70), (blockIndex 235), ByShape.mark70, ByShape.mark235, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 70), (blockIndex 236), ByShape.mark70, ByShape.mark236, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 70), (blockIndex 237), ByShape.mark70, ByShape.mark237, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 70), (blockIndex 238), ByShape.mark70, ByShape.mark238, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 70), (blockIndex 239), ByShape.mark70, ByShape.mark239, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 70), (blockIndex 240), ByShape.mark70, ByShape.mark240, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 70), (blockIndex 241), ByShape.mark70, ByShape.mark241, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 70), (blockIndex 242), ByShape.mark70, ByShape.mark242, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 70), (blockIndex 243), ByShape.mark70, ByShape.mark243, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11136
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11168


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 244), ByShape.mark70, ByShape.mark244, ByShape.template93, [
      (EN.Certificate.SharedKeys.v31877,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
      (EN.Certificate.SharedKeys.v39861,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 245), ByShape.mark70, ByShape.mark245, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 246), ByShape.mark70, ByShape.mark246, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 247), ByShape.mark70, ByShape.mark247, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 248), ByShape.mark70, ByShape.mark248, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 249), ByShape.mark70, ByShape.mark249, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 250), ByShape.mark70, ByShape.mark250, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 251), ByShape.mark70, ByShape.mark251, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 252), ByShape.mark70, ByShape.mark252, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 253), ByShape.mark70, ByShape.mark253, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 254), ByShape.mark70, ByShape.mark254, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 70), (blockIndex 255), ByShape.mark70, ByShape.mark255, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 70), (blockIndex 256), ByShape.mark70, ByShape.mark256, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 70), (blockIndex 257), ByShape.mark70, ByShape.mark257, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 70), (blockIndex 258), ByShape.mark70, ByShape.mark258, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 70), (blockIndex 259), ByShape.mark70, ByShape.mark259, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 70), (blockIndex 260), ByShape.mark70, ByShape.mark260, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 70), (blockIndex 261), ByShape.mark70, ByShape.mark261, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v41918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 70), (blockIndex 262), ByShape.mark70, ByShape.mark262, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 70), (blockIndex 263), ByShape.mark70, ByShape.mark263, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1141)]⟩,
     ⟨(blockIndex 70), (blockIndex 264), ByShape.mark70, ByShape.mark264, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 70), (blockIndex 265), ByShape.mark70, ByShape.mark265, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 70), (blockIndex 266), ByShape.mark70, ByShape.mark266, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 70), (blockIndex 267), ByShape.mark70, ByShape.mark267, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 70), (blockIndex 268), ByShape.mark70, ByShape.mark268, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 70), (blockIndex 269), ByShape.mark70, ByShape.mark269, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 70), (blockIndex 270), ByShape.mark70, ByShape.mark270, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 70), (blockIndex 271), ByShape.mark70, ByShape.mark271, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 70), (blockIndex 272), ByShape.mark70, ByShape.mark272, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 70), (blockIndex 273), ByShape.mark70, ByShape.mark273, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1147)]⟩,
     ⟨(blockIndex 70), (blockIndex 274), ByShape.mark70, ByShape.mark274, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 275), ByShape.mark70, ByShape.mark275, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11168
end
end
end
